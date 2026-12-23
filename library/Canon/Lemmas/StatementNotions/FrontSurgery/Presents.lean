/-
Kirby tangles present what surgery and digging give.
-/
import Canon.Lemmas.StatementNotions.FrontSurgery.DugFrom
import Canon.Lemmas.StatementNotions.FrontSurgery.Exterior
import Canon.Lemmas.StatementNotions.FrontSurgery.Front
import Canon.Lemmas.StatementNotions.Tubes.EvidentDig

/-!
# The front boundary by surgery and digging

The front boundary of the relative 2-handlebody of a Kirby tangle is what surgery on its closed
components and digging along its arcs make of the cube.

## Main results

* `StatementNotions.FrontSurgery.isFrontBoundaryOf`: what is dug is the front boundary.
* `StatementNotions.presentsCobordism_iff_surgery`: what a diagram presents, by surgery and digging.
-/

open Set Topology FiniteTypeFoundations FiniteTypeFoundations.BottomTopTangle Metric Kirby
open StatementNotions.RelativeHandlebody StatementNotions.Tubes
open scoped unitInterval Real

noncomputable section

namespace StatementNotions

namespace FrontSurgery

variable {s t k : ℕ} {S : FramedTangleB (t + s) k} {K : ArcIndex t s → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space} {B : BottomTopTangle t s} {M : Cobordism t s}
  {τ : (ArcIndex t s ⊕ Fin k) × Circle × closedBall (0 : ℂ) 1 → baseHandlebody s t}

/-- The model surface without handles is the boundary of the cube. -/
theorem model_mem (p : modelSurface 0 0) : (p : Space) ∈ standardCube ∧ (p : Space) ∉ openCube := by
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨c0, c1, c2⟩ := coe_modelTop (f := 0) x
    rw [standardSurface_zero_height x.2, zero_add] at c2
    refine ⟨⟨c0 ▸ x.2.1, c1 ▸ x.2.2.1, by rw [c2, abs_one]⟩, fun h => ?_⟩
    exact absurd h.2.2 (by rw [c2, abs_one]; exact lt_irrefl 1)
  · exact ⟨⟨(le_max_left _ _).trans y.2.1.le, (le_max_right _ _).trans y.2.1.le, y.2.2⟩,
      fun h => (max_lt h.1 h.2.1).ne y.2.1⟩
  · obtain ⟨c0, c1, c2⟩ := coe_modelBottom (g := 0) x
    rw [standardSurface_zero_height x.2, zero_sub] at c2
    refine ⟨⟨c0 ▸ x.2.1, c1 ▸ x.2.2.1, by rw [c2, abs_neg, abs_one]⟩, fun h => ?_⟩
    exact absurd h.2.2 (by rw [c2, abs_neg, abs_one]; exact lt_irrefl 1)

/-- The exterior of the tangle that surgery leaves is the front boundary.  The horizontal and
vertical faces correspond, and the side of a tunnel goes to the handle over it. -/
theorem exists_homeomorph_exterior (hT : AreTubesOf S K J) (hB : IsFilledBy K J B)
    (h : Attaches K J τ) : ∃ e : B.exterior ≃ₜ frontBoundary τ,
      (∀ (x : B.exterior) (p : modelSurface 0 0) (q : baseHandlebody s t), (q : Space) = p →
        (x : B.carrier) = B.param p → (e x : RelativeHandlebody τ) = front τ q) ∧
      ∀ (x : B.exterior) a (u : I) (ζ : Circle) (q : baseHandlebody s t),
        (q : Space) = overArc a u ζ → (x : B.carrier) = B.tube a (sideParam u ζ) →
          (e x : RelativeHandlebody τ) = front τ q := by
  obtain ⟨f, ν, hf, hν, hall, hoff, hpar, htube, htor⟩ := hB
  have := compactSpace_offTubes hT
  have := h.t2Space hT
  obtain ⟨e, he, he'⟩ := (isPieced_exterior hT hf hν hoff htube htor).exists_homeomorph
    (isPieced_front h hT) (range_exterior hT hf hall hoff htube htor) (range_front h hT)
  refine ⟨e, fun x p q hq hx => ?_, fun x a u ζ q hq hx => ?_⟩
  · obtain ⟨hc, ho⟩ := model_mem p
    have hJ := hT.boundary_mem_cubeExterior hc ho
    have hfp : f ⟨p, hJ⟩ = B.param p := hpar _ _ rfl
    by_cases hK : (⟨p, hJ⟩ : cubeExterior J) ∈ offTubes K J
    · exact (he x ⟨_, hK⟩ (hx.trans hfp.symm)).trans (congrArg (front τ) (Subtype.ext hq.symm))
    simp only [offTubes, mem_ofPred_eq, not_forall, not_not] at hK
    obtain ⟨a, r, -, hr⟩ := hK
    have hxr := hx.trans (hfp.symm.trans (htube _ a r hr))
    obtain ⟨z, b, rfl⟩ := exists_marginPoint ((B.tube_mem_exterior_iff a r).1 (hxr ▸ x.2))
    have hz1 := one_le_two.trans z.2.2.1
    have hend : halfTurns z = 0 ∨ halfTurns z = 1 := by
      by_contra hn
      push Not at hn
      have hm := halfTurns_mem z
      exact ho (hr ▸ hT.2.2.2.1 a _ ⟨lt_of_le_of_ne hm.1 hn.1.symm, lt_of_le_of_ne hm.2 hn.2⟩ _
        (mem_closedBall_zero_iff.1 (marginPoint z b).2.2))
    have hfold := fold_of_im_eq_zero ((halfTurns_end_iff (ne_zero_of_one_le hz1)).1 hend) z.2.2.1
    refine (he' x (a, ⟨z, z.2.2.2, Or.inl z.2.1⟩, b) (hxr.trans (congrArg
      (fun z => B.tube a (marginPoint z b)) (Subtype.ext hfold.symm)))).trans ?_
    rw [frontRing_of_ge h hT hz1]
    exact congrArg (front τ) (Subtype.ext ((closedTube_of_im_nonneg a z.2.1 _).trans
      (hr.symm.trans hq.symm)))
  · have hn := norm_mul_exp two_pos (-(π * u))
    have hs : 0 ≤ Real.sin (π * u) := Real.sin_nonneg_of_nonneg_of_le_pi (pi_mul_mem u.2).1
      (pi_mul_mem u.2).2
    have him : (((2 : ℝ) : ℂ) * Circle.exp (-(π * u))).im ≤ 0 := by
      rw [Complex.im_ofReal_mul, im_exp, Real.sin_neg]
      linarith
    have hfold : fold (((2 : ℝ) : ℂ) * Circle.exp (-(π * u))) =
        ((2 : ℝ) : ℂ) * Circle.exp (π * u) := by
      rw [fold_of_norm_eq_two hn him, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
        Circle.exp_neg, inv_inv]
    have hz : ((2 : ℝ) : ℂ) * Circle.exp (-(π * u)) ∈ pluggedRing :=
      ⟨by rw [hn]; norm_num, Or.inr hn.le⟩
    have hhalf : ∀ θ : ℝ, ((‖((2 : ℝ) : ℂ) * Circle.exp θ‖ / 2 : ℝ) : ℂ) * ζ = ζ := fun θ => by
      rw [norm_mul_exp two_pos, div_self two_ne_zero, Complex.ofReal_one, one_mul]
    have hm : marginPoint ⟨_, fold_mem hz⟩ ζ = sideParam u ζ := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show halfTurns (fold _) = u
        rw [hfold, halfTurns_mul_exp two_pos u.2]
      · show ((‖fold _‖ / 2 : ℝ) : ℂ) * ζ = ζ
        rw [hfold, hhalf]
    refine (he' x (a, ⟨_, hz⟩, ζ) (hx.trans (congrArg (B.tube a) hm.symm))).trans ?_
    have h1 : 1 ≤ ‖((2 : ℝ) : ℂ) * Circle.exp (-(π * u))‖ := by rw [hn]; norm_num
    rw [frontRing_of_ge h hT h1]
    refine congrArg (front τ) (Subtype.ext ?_)
    rw [hq]
    show closedTube K a (((2 : ℝ) : ℂ) * Circle.exp (-(π * u)))
      (((‖((2 : ℝ) : ℂ) * Circle.exp (-(π * u))‖ / 2 : ℝ) : ℂ) * ζ) = _
    rw [hhalf, closedTube_of_im_nonpos hT a h1 him (ζ.norm_coe.trans_le one_le_two),
      halfTurns_mul_exp_neg two_pos u.2]

/-- **What is dug from the tangle that surgery leaves is the front boundary.** -/
theorem isFrontBoundaryOf (hT : AreTubesOf S K J) (hB : IsFilledBy K J B) (hM : IsDugFrom M B)
    (h : Attaches K J τ) : IsFrontBoundaryOf τ M := by
  obtain ⟨j, hj⟩ := hM
  replace hj := isEvidentDig_iff.2 hj
  obtain ⟨e, he, he'⟩ := exists_homeomorph_exterior hT hB h
  let E : M.carrier ≃ₜ B.exterior :=
    hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hj.range_eq)
  refine ⟨E.trans e, fun p q hq => he (E _) (modelSide 0 0 p) q hq (hj.side_eq p),
    fun p q hq => ?_, fun p q hq => ?_⟩
  · rcases (range_handleTube_union_flatPart t).ge (mem_univ p) with ⟨⟨i, x, ζ⟩, rfl⟩ | hp
    · refine he' (E _) (.inl i) (σ x) ζ q (hq.trans ?_) (hj.top_tube i x ζ)
      show solidHandlePoint i x ζ + vertical = solidHandlePoint i (1 - (1 - x)) ζ + vertical
      rw [sub_sub_cancel]
    · refine he (E _) (faceUnder true p) q (hq.trans ?_) (hj.top_flat p hp)
      have h2 : (p : Space) 2 = 0 := hp
      rw [coe_faceUnder]
      exact eq_iff_coord.2 (by simp [vertical, faceHeight, h2])
  · rcases (range_handleTube_union_flatPart s).ge (mem_univ p) with ⟨⟨i, x, ζ⟩, rfl⟩ | hp
    · exact he' (E _) (.inr i) x ζ q hq (hj.bottom_tube i x ζ)
    · refine he (E _) (faceUnder false p) q (hq.trans ?_) (hj.bottom_flat p hp)
      have h2 : (p : Space) 2 = 0 := hp
      rw [coe_faceUnder]
      exact eq_iff_coord.2 (by simp [vertical, mirrored, faceHeight, h2])

/-- A handlebody has one front boundary. -/
theorem equivalent_of_isFrontBoundaryOf {N : Cobordism t s} (hM : IsFrontBoundaryOf τ M)
    (hN : IsFrontBoundaryOf τ N) : M.Equivalent N := by
  obtain ⟨e, hs, ht, hb⟩ := hM
  obtain ⟨d, hs', ht', hb'⟩ := hN
  refine Cobordism.equivalent_of_homeomorph (e.trans d.symm) fun p =>
    d.symm_apply_eq.2 (Subtype.ext ?_)
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
  · let q : baseHandlebody s t :=
      ⟨x + vertical, Or.inl ⟨x, standardSurface_subset_standardHandlebody t x.2, rfl⟩⟩
    exact (ht x q rfl).trans (ht' x q rfl).symm
  · let q : baseHandlebody s t := ⟨y, mem_baseHandlebody_iff.2 (Or.inl
      ⟨(le_max_left _ _).trans y.2.1.le, (le_max_right _ _).trans y.2.1.le, y.2.2⟩)⟩
    exact (hs y q rfl).trans (hs' y q rfl).symm
  · let q : baseHandlebody s t :=
      ⟨mirrored x - vertical, Or.inr ⟨x, standardSurface_subset_standardHandlebody s x.2, rfl⟩⟩
    exact (hb x q rfl).trans (hb' x q rfl).symm

end FrontSurgery

open FrontSurgery in
/-- **A diagram presents what surgery and digging give**: surgery on the closed components of the
tangle without its dots, and digging along its arcs. -/
theorem presentsCobordism_iff_surgery {s t : ℕ} {D : KirbyDiagram (2 * s) (2 * t)}
    {x : CobordismClass t s} : PresentsCobordism D x ↔
      ∃ (c m : ℕ) (K : KirbyTangle (t + s) c m) (S : FramedTangleB (t + s) (c + m))
        (B : BottomTopTangle t s) (M : Cobordism t s), Draws D K ∧ K.eraseDots.FreeEndIsotopic S ∧
          IsSurgeryOn S B ∧ IsDugFrom M B ∧ CobordismClass.mk M = x := by
  refine exists_congr fun c => exists_congr fun m => exists_congr fun K => exists_congr fun S => ?_
  constructor
  · rintro ⟨τ, M, hD, hK, hτ, hM, hx⟩
    obtain ⟨K', J, hT, h⟩ := areAttachingMaps_iff.1 hτ
    obtain ⟨B, hB⟩ := hT.exists_isFilledBy
    obtain ⟨N, hN⟩ := exists_digging B
    exact ⟨B, N, hD, hK, ⟨K', J, hT, hB⟩, hN, (Quot.sound
      (equivalent_of_isFrontBoundaryOf (isFrontBoundaryOf hT hB hN h) hM)).trans hx⟩
  · rintro ⟨B, M, hD, hK, ⟨K', J, hT, hB⟩, hM, hx⟩
    obtain ⟨τ, h⟩ := exists_attaches hT
    exact ⟨τ, M, hD, hK, areAttachingMaps_iff.2 ⟨K', J, hT, h⟩, isFrontBoundaryOf hT hB hM h, hx⟩

end StatementNotions

end
