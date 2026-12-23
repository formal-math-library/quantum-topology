import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples
import Canon.Other.Proofs.Manifold.Surgery.FullTwist
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# An unknotted component in standard position

A component of a framed link that is an unknot is moved onto the horizontal unit circle, and a
vertical stretching then takes the other components off the wall of the twist around it.

## Main results

* `Canon.SpatialFramedLink.exists_isIsotopicVia_horizontalUnitCircle`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The stretching of space along the vertical axis, by the factor `exp a` at time `1`. -/
def AmbientIsotopy.verticalStretching (a : ℝ) : AmbientIsotopy where
  toFun u p := !₂[p 0, p 1, Real.exp (u * a) * p 2]
  invFun u p := !₂[p 0, p 1, Real.exp (-(u * a)) * p 2]
  smooth := contDiff_euclidean.2 fun j => by fin_cases j <;> simp [Function.uncurry] <;> fun_prop
  smooth_inv := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [Function.uncurry] <;> fun_prop
  left_inv u x := by
    ext j
    fin_cases j <;> simp [← mul_assoc, ← Real.exp_add]
  right_inv u x := by
    ext j
    fin_cases j <;> simp [← mul_assoc, ← Real.exp_add]
  map_zero x := by ext j; fin_cases j <;> simp

lemma range_unitCircleAt_zero : range (Link.unitCircleAt 0) = horizontalUnitCircle := by
  rw [show Link.unitCircleAt 0 = HopfPair.horizontalCircle from funext fun t => by
    simp [Link.unitCircleAt, HopfPair.horizontalCircle]]
  exact SurgeryExamples.range_horizontalCircle

namespace SpatialFramedLink

/-- An unknotted component is carried onto the horizontal unit circle by an isotopy which keeps
the other components off the wall of the twist around that circle. -/
theorem exists_isIsotopicVia_horizontalUnitCircle (L : SpatialFramedLink)
    (i : Fin L.numComponents) (h : (L.toLink.componentKnot i).1.IsIsotopic (Link.unlink 1)) :
    ∃ (B : SpatialFramedLink) (f : Fin L.numComponents ≃ Fin B.numComponents),
      L.IsIsotopicVia B f ∧ range (B.curve (f i)) = horizontalUnitCircle ∧
      ∀ k, k ≠ f i → ∀ t, B.curve k t ∉ twistWall := by
  obtain ⟨e, ψ, g, hψ⟩ := h
  have hj : ∀ j, e j = (0 : Fin 1) := fun j => @Subsingleton.elim (Fin 1) _ _ _
  have hcircle : ψ.toFun 1 '' range (L.curve i) = horizontalUnitCircle := by
    have j := e.symm (0 : Fin 1)
    have hc : ∀ t, ψ.toFun 1 (L.curve i t) = Link.unitCircleAt 0 ((g j).toFun t) := fun t => by
      have := hψ j t
      rw [hj] at this
      exact this.trans (by simp [Link.unlink])
    rw [← range_comp, ← range_unitCircleAt_zero,
      ← (g j).surjective.range_comp (Link.unitCircleAt 0)]
    exact congrArg range (funext hc)
  set T := ⋃ k ∈ {k | k ≠ i}, ψ.toFun 1 '' range (L.curve k) with hT
  have hTc : IsCompact T := (Set.toFinite _).isCompact_biUnion fun k _ =>
    (L.toLink.isCompact_range_curve k).image (ψ.smooth_at 1).continuous
  have hpos : ∀ p ∈ T, 0 < |p 0 ^ 2 + p 1 ^ 2 - 1| + |p 2| := by
    rintro p hp
    refine lt_of_le_of_ne (by positivity) fun h0 => ?_
    obtain ⟨k, hk, q, ⟨t, rfl⟩, rfl⟩ := by
      simpa only [hT, mem_iUnion, mem_ofPred_eq, mem_image, exists_prop] using hp
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).1 h0.symm
    obtain ⟨-, ⟨s, rfl⟩, hs⟩ := hcircle.ge
      (show ψ.toFun 1 (L.curve k t) ∈ horizontalUnitCircle from
        ⟨by linarith [abs_eq_zero.1 h1], abs_eq_zero.1 h2⟩)
    exact hk (L.eq_imp k i t s (ψ.injective_at 1 hs).symm).1
  obtain ⟨δ, hδ, hδT⟩ :=
    hTc.exists_forall_le' (f := fun p : E => |p 0 ^ 2 + p 1 ^ 2 - 1| + |p 2|) (by fun_prop) hpos
  let Φ := ψ.trans (AmbientIsotopy.verticalStretching (Real.log (2 / δ)))
  have hΦ : ∀ p, Φ.toFun 1 p = !₂[ψ.toFun 1 p 0, ψ.toFun 1 p 1, 2 / δ * ψ.toFun 1 p 2] :=
    fun p => by
      show (AmbientIsotopy.verticalStretching _).toFun 1 (ψ.toFun 1 p) = _
      simp [AmbientIsotopy.verticalStretching, Real.exp_log (div_pos two_pos hδ)]
  refine ⟨L.stage Φ 1, Equiv.refl _,
    ⟨Φ, fun _ => .id, fun _ _ => rfl, fun k => ((L.stage Φ 1).isFraming k).homotopic_refl⟩,
    ?_, fun k hk t hw => ?_⟩
  · show range (fun t => Φ.toFun 1 (L.curve i t)) = _
    have : ∀ q ∈ horizontalUnitCircle, (!₂[q 0, q 1, 2 / δ * q 2] : E) = q := fun q hq => by
      ext j
      fin_cases j <;> simp [hq.2]
    refine Eq.trans (congrArg range (funext fun t => ?_)) ((range_comp _ _).trans hcircle)
    rw [hΦ]
    exact this _ (hcircle ▸ mem_image_of_mem _ (mem_range_self t))
  · change Φ.toFun 1 (L.curve k t) ∈ twistWall at hw
    rw [hΦ] at hw
    obtain ⟨h1, h2⟩ := hw
    simp at h1 h2
    have := hδT _ (mem_biUnion (show k ∈ {k | k ≠ i} from hk)
      (mem_image_of_mem _ (mem_range_self t)))
    simp only [h1, sub_self, abs_zero, zero_add] at this
    rw [abs_of_pos (div_pos two_pos hδ), div_mul_eq_mul_div, div_le_one hδ] at h2
    linarith [abs_nonneg (ψ.toFun 1 (L.curve k t) 2)]

end SpatialFramedLink

end Canon
