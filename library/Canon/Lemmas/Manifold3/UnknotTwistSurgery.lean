/-
The 3-sphere as the surgery on the great circle with framing minus one.
-/
import Canon.Manifold3.SurgeryMap
import Canon.Lemmas.Knot.SphereTorusField
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# Surgery on the unknot with framing minus one

The surgery on the great circle along its `-1` times twisted tube gives the 3-sphere back: the
complement of the circle is put back by the twist `(z, w) ↦ (z w / |w|, w)` and the new solid
torus is the standard tube, run backwards.

## Main results

* `Manifold3.UnknotSurgery.unknotTwist`: the twist, extended by the identity on the great circle.
* `Manifold3.UnknotSurgery.isSurgeryMap_unknotTwist`: it is a surgery map with coefficient `0 / 1`.
* `Manifold3.UnknotSurgery.mfderiv_unknotTwist_torusField`: its differential on torus-invariant
  fields.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Manifold3.UnknotSurgery

open Knot.SphereTube

open scoped Classical in
/-- The twist of the complement of the great circle, extended by the identity on the circle. -/
def unknotTwist (x : S3) : S3 :=
  if h : x ∈ greatCircle.complement then twistMap (-1) ⟨x, h⟩ else x

/-- Off the great circle `unknotTwist` is the twist. -/
theorem unknotTwist_coe (y : greatCircle.complement) : unknotTwist y = twistMap (-1) y :=
  dif_pos y.2

/-- On the complement of the great circle `unknotTwist` is the twist, as functions. -/
theorem unknotTwist_comp_coe :
    (fun y : greatCircle.complement => unknotTwist y) = twistMap (-1) :=
  funext unknotTwist_coe

/-- Off the great circle `unknotTwist` is smooth. -/
theorem mdifferentiableAt_unknotTwist {x : S3} (hx : x ∈ greatCircle.complement) :
    MDifferentiableAt (𝓡 3) (𝓡 3) unknotTwist x := by
  have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y : greatCircle.complement => unknotTwist y) ⟨x, hx⟩ := by
    rw [unknotTwist_comp_coe]
    exact (contMDiff_twistMap (-1)).contMDiffAt
  exact (contMDiffAt_subtype_iff.1 h).mdifferentiableAt (by simp)

/-- A point of the `-1` times twisted tube off the core is sent by the twist to a point of the
standard tube: `(t - θ, exp (a + t i))` goes to `(t, exp (a + θ i))`. -/
theorem unknotTwist_tube (t a θ : ℝ) :
    unknotTwist (tube (-1) 0 (-θ + t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))) =
      tube 0 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) := by
  have hm := (tube (-1)).mem_complement 0 (-θ + t)
    (Complex.exp_ne_zero ((a : ℂ) + (t : ℂ) * Complex.I))
  rw [unknotTwist_coe ⟨_, hm⟩]
  refine twistMap_eq_tubeMap (-1) _ t a θ ?_
  change (tube (-1)) 0 _ = tubeMap 0 _
  rw [show tube (-1) = (tube 0).twist fun _ => -1 from tube_eq_twist (-1),
    Knot.Tube.twist_apply_exp]
  change tubeMap 0 _ = tubeMap 0 _
  congr 1
  push_cast
  refine Prod.ext (by ring) (congrArg Complex.exp (by ring))

/-- The standard tube, run backwards, is glued in by the twist along the `-1` times twisted tube
with coefficient `0 / 1`. -/
theorem isSurgeryMap_unknotTwist :
    IsSurgeryMap (Manifold.sphereOrientation 3) (tube (-1)) 0 1 (Manifold.sphereOrientation 3)
      unknotTwist := by
  refine ⟨inferInstance, fun i => preserves_sphereOrientation (-1) i, fun i => (tube 0).rev i,
    fun _ => -1, fun _ => -1, ?_, ?_, ⟨(Manifold.sphereOrientation 3).restrictOpens _,
      Manifold.Orientation.restrictOpens_preserves _ _, ?_⟩, fun i => (tube 0).rev.contMDiff_self i,
    fun i => Knot.Tube.rev_preserves (preserves_sphereOrientation 0 i), ?_, fun i => by simp, ?_,
    fun i j t t' w w' h => (tube 0).rev.injective h, ?_⟩
  · rw [unknotTwist_comp_coe]
    exact isOpenEmbedding_twistMap (-1)
  · rw [unknotTwist_comp_coe]
    exact contMDiff_twistMap (-1)
  · rw [unknotTwist_comp_coe]
    exact twistMap_preserves (-1) _
  · rw [unknotTwist_comp_coe]
    refine Set.eq_univ_of_forall fun x => ?_
    have hx := Set.mem_univ x
    rw [← range_twistMap_union_range_tubeMap (-1)] at hx
    rcases hx with h | ⟨p, hp⟩
    · exact Or.inl h
    · refine Or.inr (Set.mem_iUnion.2 ⟨0, (-p.1, starRingEnd ℂ p.2), ?_⟩)
      change tubeMap 0 (- -p.1, starRingEnd ℂ (starRingEnd ℂ p.2)) = x
      rw [neg_neg, Complex.conj_conj]
      exact hp
  · intro i y t u θ hy
    obtain rfl := Subsingleton.elim i 0
    change _ = (tube 0).rev 0 (t, _)
    rw [Knot.Tube.rev_apply]
    have e : starRingEnd ℂ (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        Complex.exp ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    rw [e, ← unknotTwist_tube (-t) u (-θ)]
    refine congrArg unknotTwist (hy.trans ?_)
    simp only [Pi.one_apply, Pi.zero_apply]
    congr 1
    push_cast
    refine Prod.ext (by ring) (congrArg Complex.exp (by ring))
  · rintro i t ⟨y, hy⟩
    have hy' : twistMap (-1) y = (tube 0).rev i (t, 0) := (unknotTwist_coe y).symm.trans hy
    have hm := twistMap_mem_complement (-1) y
    rw [hy', Knot.Tube.rev.eq_def] at hm
    exact (Knot.Link.mem_complement _ _).1 hm i (-t) (by simpa using ((tube 0).core' i (-t)).symm)

/-- The twist adds the profile along the second rotation to that along the first. -/
theorem mfderiv_unknotTwist_torusField (A B C : ℝ → ℝ) {x : S3} (hx : x ∈ greatCircle.complement) :
    mfderiv (𝓡 3) (𝓡 3) unknotTwist x (torusField A B C x) =
      torusField (A + C) B C (unknotTwist x) := by
  obtain ⟨p, hp⟩ := surjective_complMap ⟨x, hx⟩
  have hxp : Kirby.swapDiffeomorph (tube 0 0 p) = x := by
    refine (?_ : _ = ((complMap p : greatCircle.complement) : S3)).trans (congrArg Subtype.val hp)
    refine Subtype.ext ?_
    change Manifold.swapPairs (tubeFun 0 p) = swapFun (tubeFun 0 p)
    rw [Manifold.swapPairs_apply]
    ext i
    fin_cases i <;> simp [swapFun, ofCoords, zCoord, wCoord]
  subst hxp
  set σ := Kirby.swapDiffeomorph
  have hcomp : unknotTwist ∘ σ ∘ (tube 0 0) = σ ∘ (tube 1 0) := by
    funext q
    have hq : σ (tube 0 0 q) = ((complMap q : greatCircle.complement) : S3) := by
      refine Subtype.ext ?_
      change Manifold.swapPairs (tubeFun 0 q) = swapFun (tubeFun 0 q)
      rw [Manifold.swapPairs_apply]
      ext i
      fin_cases i <;> simp [swapFun, ofCoords, zCoord, wCoord]
    change unknotTwist (σ (tube 0 0 q)) = σ (tube 1 0 q)
    rw [hq, unknotTwist_coe]
    refine Subtype.ext ?_
    change twistFun (-1) (swapFun (tubeFun 0 q)) = Manifold.swapPairs (tubeFun 1 q)
    have hρ : (0 : ℝ) < (rho q)⁻¹ := inv_pos.2 (rho_pos q)
    have hs : Manifold.swapPairs (tubeFun 1 q) = ofCoords (wCoord (tubeFun 1 q))
        (zCoord (tubeFun 1 q)) := by
      rw [Manifold.swapPairs_apply]
      ext i
      fin_cases i <;> simp [ofCoords, zCoord, wCoord]
    rw [hs, twistFun, swapFun, zCoord_ofCoords, wCoord_ofCoords, neg_neg, zpow_one]
    simp only [zCoord_tubeFun, wCoord_tubeFun, phase_real_mul hρ]
    congr 1
    simp [phase, Knot.SphereTube.twist, Complex.norm_exp_ofReal_mul_I]
    ring
  set A₀ : ℝ → ℝ := fun q => C (1 - q)
  set B₀ : ℝ → ℝ := fun q => -B (1 - q)
  set C₀ : ℝ → ℝ := fun q => A (1 - q)
  have e1 : torusField A B C (σ (tube 0 0 p)) =
      mfderiv (𝓡 3) (𝓡 3) σ (tube 0 0 p) (torusField A₀ B₀ C₀ (tube 0 0 p)) := by
    rw [mfderiv_swap_torusField]
    simp only [A₀, B₀, C₀, sub_sub_cancel, neg_neg]
    rfl
  have hσ : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) σ y := σ.mdifferentiable (by simp)
  have htd : ∀ k : ℤ, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube k 0) p := fun k =>
    ((tube k).contMDiff 0).mdifferentiableAt (by simp)
  have hu := mdifferentiableAt_unknotTwist hx
  set v : ℝ × ℂ := (A₀ (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)),
    ((B₀ (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) : ℂ) +
      (C₀ (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) : ℂ) * Complex.I) * p.2)
  have e2 : torusField A₀ B₀ C₀ (tube 0 0 p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) p v := by
    rw [torusField_tube]
    simp [v]
  have e3 : torusField A₀ B₀ (A₀ + C₀) (tube 1 0 p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 1 0) p v := by
    rw [torusField_tube]
    simp [v]
  have c1 := mfderiv_comp_apply p hu ((hσ _).comp p (htd 0)) v
  have c2 := mfderiv_comp_apply p (hσ _) (htd 0) v
  have c3 := mfderiv_comp_apply p (hσ _) (htd 1) v
  rw [e1, e2]
  refine (congrArg _ c2.symm).trans (c1.symm.trans ?_)
  rw [hcomp]
  refine c3.trans ?_
  rw [← e3, mfderiv_swap_torusField]
  have hpt : σ (tube 1 0 p) = unknotTwist (σ (tube 0 0 p)) := (congrFun hcomp p).symm
  change torusField _ _ _ (σ (tube 1 0 p)) = _
  rw [hpt]
  congr 1
  · funext q
    simp [A₀, C₀, add_comm]
  · funext q
    simp [B₀]
  · funext q
    simp [A₀]

end Manifold3.UnknotSurgery
