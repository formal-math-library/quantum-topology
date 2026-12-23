/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SquareArc
import Canon.Lemmas.Skein.MullerBasisProof.Class.Closing
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Closure

/-!
# A drawing without crossings in the fans closes the curves and arcs of the surface

Let curves and arcs of the glued space of a labelling be an input of fans
(`Surface.ClosurePattern.IsFanInput`), with the parameters `σ` of their ends, and let `Y` be a
drawing without crossings in the fans (`Surface.ClosurePattern.IsFanDrawing`) whose strands join
the ends of their chords.  A curve system of the closure which covers exactly the curves, the
arcs and the strands then closes the curves and arcs in the sense of
`Surface.ClosurePattern.IsClosing`, by the strands read in the model triangle: over a point of
the closure lie at most two points of the cut closure, so a point over an end of a strand is that
end or the end glued to it.

## Main definitions

* `Surface.ClosurePattern.strandCurve`: a strand as a curve of the model triangle.

## Main statements

* `Surface.ClosurePattern.IsFanDrawing.isLoopArcSystem_strandCurve`: the strands in one triangle
  are disjoint regular arcs.
* `Surface.ClosurePattern.IsFanDrawing.isClosing`: a curve system along the drawing closes.
* `Surface.ClosurePattern.IsFanInput.exists_isClosing`: every input of fans is closed by a curve
  system.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface

/-- **A regular curve of a face.**  A curve of the ideal triangle which is smooth on `[0, 1]`
with a nonzero velocity within `[0, 1]` at the time `x` gives a curve of the glued space with
the same properties. -/
theorem IdealRealization.mfderivWithin_faceCurve_Icc_ne_zero {F E : Type*} {side : F → Fin 3 → E}
    [Fact (SideLeTwo side)] (f : F) {y : ℝ → Fin 3 → ℝ} (hy : ContDiffOn ℝ ∞ y (Icc 0 1))
    (hmem : ∀ x ∈ Icc (0 : ℝ) 1, y x ∈ idealTriangle) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hd : derivWithin y (Icc 0 1) x ≠ 0) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (IdealRealization.faceCurve side f y) (Icc 0 1) x ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (IdealRealization.faceCurve side f y) (Icc 0 1) x ≠ 0 := by
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => !₂[y τ 1, y τ 2]
  have hc : ContDiffOn ℝ ∞ c (Icc 0 1) := by
    rw [contDiffOn_piLp]
    intro i
    fin_cases i
    · exact contDiffOn_pi.1 hy 1
    · exact contDiffOn_pi.1 hy 2
  have hpc : ∀ τ ∈ Icc (0 : ℝ) 1, planeToTriangle (c τ) = y τ := by
    intro τ hτ
    have hs := idealTriangle_sum (hmem τ hτ) 0
    funext i
    fin_cases i
    · change 1 - y τ 1 - y τ 2 = y τ 0
      simp only [zero_add] at hs
      linarith
    · rfl
    · rfl
  have hmaps : Icc (0 : ℝ) 1 ⊆ c ⁻¹' (planeToTriangle ⁻¹' idealTriangle) := fun τ hτ => by
    change planeToTriangle (c τ) ∈ idealTriangle
    rw [hpc τ hτ]
    exact hmem τ hτ
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) x := uniqueDiffOn_Icc zero_lt_one x hx
  have hcd : DifferentiableWithinAt ℝ c (Icc 0 1) x :=
    (hc x hx).differentiableWithinAt (by simp)
  have hc' : derivWithin c (Icc 0 1) x ≠ 0 := by
    intro h0
    have hc0 : HasDerivWithinAt c 0 (Icc 0 1) x := h0 ▸ hcd.hasDerivWithinAt
    have h1 : ∀ i : Fin 2, HasDerivWithinAt (fun τ => c τ i) 0 (Icc 0 1) x := fun i =>
      ((EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivWithinAt x hc0).congr_deriv
        (by simp)
    have h2 : HasDerivWithinAt y 0 (Icc 0 1) x := by
      refine hasDerivWithinAt_pi.2 fun i => ?_
      have e : ∀ τ ∈ Icc (0 : ℝ) 1, y τ i = planeToTriangle (c τ) i := fun τ hτ => by
        rw [hpc τ hτ]
      refine HasDerivWithinAt.congr ?_ e (e x hx)
      fin_cases i
      · exact (((h1 0).const_sub 1).sub (h1 1)).congr_deriv (by simp)
      · exact h1 0
      · exact h1 1
    exact hd (h2.derivWithin hu)
  have hsm : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
      (IdealRealization.planeFace side f) (planeToTriangle ⁻¹' idealTriangle) (c x) :=
    IdealRealization.contMDiffOn_planeFace f (c x) (hmaps hx)
  have hcm : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ c (Icc 0 1) x :=
    (hc x hx).contMDiffWithinAt
  have he : EqOn (IdealRealization.faceCurve side f y)
      (IdealRealization.planeFace side f ∘ c) (Icc 0 1) := fun τ hτ => by
    change IdealRealization.mkOfPlane side f (y τ) =
      IdealRealization.mkOfPlane side f (planeToTriangle (c τ))
    rw [hpc τ hτ]
  refine ⟨(hsm.comp x hcm hmaps).congr he (he hx), fun h0 => ?_⟩
  have hmu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) x :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu
  rw [mfderivWithin_congr he (he hx), mfderivWithin_comp x (hsm.mdifferentiableWithinAt (by simp))
    (hcm.mdifferentiableWithinAt (by simp)) hmaps hmu] at h0
  have h1 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (IdealRealization.planeFace side f) (planeToTriangle ⁻¹' idealTriangle) (c x)
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) c (Icc 0 1) x (1 : ℝ)) = 0 :=
    DFunLike.congr_fun h0 (1 : ℝ)
  obtain ⟨b, hb, -⟩ :=
    IdealRealization.exists_basis_mfderivWithin_planeFace (side := side) f (hmaps hx)
  have h2 := injective_of_single_eq_basis
    (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (IdealRealization.planeFace side f)
      (planeToTriangle ⁻¹' idealTriangle) (c x) : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap
    b hb (h1.trans (map_zero _).symm)
  rw [mfderivWithin_eq_fderivWithin] at h2
  exact hc' h2

namespace ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

/-- A strand of a drawing, read as a curve of the model triangle. -/
def strandCurve (Y : P.StrandArc → ℝ → Fin 3 → ℝ) (s : P.StrandArc) : ℝ → ModelTriangle.{u} :=
  faceCurve modelTriangleSide.{u} PUnit.unit (Y s)

variable {P} [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {n m N : ℕ} {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}
  {e : Fin m × Bool ≃ P.End} {Y : P.StrandArc → ℝ → Fin 3 → ℝ} {σ : P.End → ℝ}

omit [Finite F] hs₀ in
theorem strandCurve_eq (s : P.StrandArc) {x : ℝ} (h : Y s x ∈ idealTriangle) :
    P.strandCurve Y s x = IdealRealization.mk modelTriangleSide PUnit.unit ⟨Y s x, h⟩ :=
  faceCurve_of_mem PUnit.unit h

omit [Finite F] hs₀ in
/-- A point of a strand in the closure. -/
theorem proj_earMap_strandCurve (s : P.StrandArc) {x : ℝ} (h : Y s x ∈ idealTriangle) :
    P.proj (P.earMap s.1 (P.strandCurve Y s x)) =
      IdealRealization.mk P.side (Sum.inr s.1) ⟨Y s x, h⟩ := by
  rw [strandCurve_eq s h]
  rfl

/-- The curves and arcs of an input of fans are a system of curves and arcs. -/
theorem IsFanInput.isLoopArcSystem (h : P.IsFanInput hsurj c γ e) : IsLoopArcSystem c γ :=
  ⟨h.isCurveSystem, h.contMDiffOn, h.mfderivWithin_ne_zero, h.mem_boundary_iff, h.eq_imp,
    h.ne_curve⟩

omit [Finite F] hs₀ in
/-- **The strands in one triangle of a fan are a system of disjoint regular arcs** of the model
triangle. -/
theorem IsFanDrawing.isLoopArcSystem_strandCurve (hY : P.IsFanDrawing Y) (y : P.Ear) :
    IsLoopArcSystem (fun i : Fin 0 => i.elim0)
      fun k => P.strandCurve Y ⟨y, P.strandEquiv y k⟩ := by
  have hd := fun (s : P.StrandArc) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) =>
    mfderivWithin_faceCurve_Icc_ne_zero (side := modelTriangleSide.{u}) PUnit.unit
      (hY.contDiffOn s) (hY.mem s) hx (hY.derivWithin_ne_zero s x hx)
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun k x hx => (hd _ x hx).1, fun k x hx => (hd _ x hx).2,
    fun k x hx => ?_, fun k k' x hx x' hx' he => ?_, fun k i => i.elim0⟩
  · rw [strandCurve_eq _ (hY.mem _ x hx), mk_mem_boundary_iff]
    constructor
    · rintro ⟨j, hj, -⟩
      exact hY.eq_zero_or_one _ hx hj
    · rintro (rfl | rfl)
      · exact ⟨2, hY.start _, ModelTriangle.isBoundarySide_modelTriangleSide 2⟩
      · refine ⟨(if (y.2 : ℕ) < ((P.strandEquiv y k).1 : ℕ) then 2 else 0) - 2, ?_,
          ModelTriangle.isBoundarySide_modelTriangleSide _⟩
        rw [sub_add_cancel]
        exact hY.finish ⟨y, P.strandEquiv y k⟩
  · rw [strandCurve_eq _ (hY.mem _ x hx), strandCurve_eq _ (hY.mem _ x' hx'),
      mk_eq_mk_iff_of_isBoundarySide sideLeTwo_modelTriangleSide
        fun j _ => ModelTriangle.isBoundarySide_modelTriangleSide j] at he
    have he' : Y ⟨y, P.strandEquiv y k⟩ x = Y ⟨y, P.strandEquiv y k'⟩ x' :=
      congrArg Subtype.val he.2
    by_cases hk : k = k'
    · subst hk
      exact ⟨rfl, hY.injOn _ hx hx' he'⟩
    · refine absurd he' fun he' => disjoint_left.1
        (hY.disjoint ⟨y, P.strandEquiv y k⟩ ⟨y, P.strandEquiv y k'⟩ rfl fun h => hk ?_)
        ⟨x, hx, rfl⟩ ⟨x', hx', he'.symm⟩
      exact (P.strandEquiv y).injective (eq_of_heq (Sigma.mk.inj h).2)

/-- The point of a side with a given parameter, in coordinates. -/
theorem exists_eq_mk_sideAt {f : F ⊕ P.Ear} {k : Fin 3} {τ : ℝ} {p : IdealRealization P.side}
    (h : (P.triangulation hsurj).IsSidePoint f k τ p) :
    ∃ hmem : sideAt k τ ∈ idealTriangle, p = IdealRealization.mk P.side f ⟨sideAt k τ, hmem⟩ := by
  obtain ⟨X, hX, rfl, rfl⟩ := h
  refine ⟨by rw [← eq_sideAt X.2 hX]; exact X.2, ?_⟩
  change IdealRealization.mk P.side f X = _
  exact congrArg _ (Subtype.ext (eq_sideAt X.2 hX))

/-- **The strands are glued as the crossings of the closure are.**  Two ends of the arcs and the
strands with one crossing lie over one point of the closure. -/
theorem IsFanDrawing.proj_endBase_eq (hσ : P.IsEndParam hsurj γ e σ) (hY : P.IsFanDrawing Y)
    (h0 : ∀ s, Y s 0 = P.strandPt σ (s, false)) (h1 : ∀ s, Y s 1 = P.strandPt σ (s, true))
    {q q' : (Fin m ⊕ P.StrandArc) × Bool} (h : P.endCrossing e q = P.endCrossing e q') :
    P.proj (P.endBase γ (P.strandCurve Y) q) = P.proj (P.endBase γ (P.strandCurve Y) q') := by
  have hval : ∀ (s : P.StrandArc) (b : Bool), P.proj (P.endBase γ (P.strandCurve Y)
      (Sum.inr s, b)) = IdealRealization.mk P.side (Sum.inr s.1)
        ⟨P.strandPt σ (s, b), hσ.strandPt_mem (s, b)⟩ := by
    intro s b
    have hx : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
    refine (proj_earMap_strandCurve s (hY.mem s _ hx)).trans (congrArg _ (Subtype.ext ?_))
    cases b
    · exact h0 s
    · exact h1 s
  refine P.eq_of_endCrossing_eq e (fun q => P.proj (P.endBase γ (P.strandCurve Y) q))
    (fun z => ?_) (fun w => ?_) (fun x => ?_) h
  · refine (P.proj_cutIncl _).trans ?_
    rw [hval]
    have hp : (P.triangulation hsurj).IsSidePoint (Sum.inr ⟨z.1, 0⟩) 2 (1 - σ z)
        (P.incl (IdealTriangulation.arcEnd γ (e.symm z) 0)) :=
      (hσ.isSidePoint z).opposite (by simp) (P.earSide_zero_two z.1).symm
    obtain ⟨_, h2⟩ := exists_eq_mk_sideAt hp
    have e1 : IdealTriangulation.arcEnd γ (e.symm z) 0 =
        γ (e.symm z).1 (endParam (e.symm z).2) := by
      generalize e.symm z = q
      obtain ⟨k, b⟩ := q
      cases b <;> simp [IdealTriangulation.arcEnd, endParam]
    rw [← e1, h2]
    exact congrArg _ (Subtype.ext (by simp [strandPt, strandSide, strandParam]))
  · rw [hval, hval]
    obtain ⟨h2, h3⟩ := hσ.mem_Ioo ⟨w.1.1, w.2.1⟩
    have hp : (P.triangulation hsurj).IsSidePoint (Sum.inr (P.earOf w.1)) 0 (σ ⟨w.1.1, w.2.1⟩)
        (IdealRealization.mk P.side (Sum.inr (P.earOf w.1)) ⟨_, sideAt_mem 0 h2 h3⟩) :=
      ⟨⟨_, sideAt_mem 0 h2 h3⟩, sideAt_add_two 0 (σ ⟨w.1.1, w.2.1⟩),
        sideAt_add_one 0 (σ ⟨w.1.1, w.2.1⟩), rfl⟩
    have hp' := hp.opposite (f' := Sum.inr (P.earNext w.1)) (l := 2) (by simp)
      ((P.earSide_earOf_zero w.1).trans (P.earSide_earNext_two w.1).symm)
    obtain ⟨_, h4⟩ := exists_eq_mk_sideAt hp'
    refine Eq.trans (congrArg _ (Subtype.ext ?_))
      (h4.trans (congrArg _ (Subtype.ext ?_)))
    · simp [strandPt, strandSide, strandParam, w.2.2]
    · simp [strandPt, strandSide, strandParam]
  · rw [hval, hval]
    have hne : (Sum.inr (P.earOf x) : F ⊕ P.Ear) ≠ Sum.inr (P.earOf (P.partner x)) := fun h1 =>
      P.partner_ne x (end_ext (congrArg Sigma.fst (Sum.inr.inj h1)).symm
        (congrArg (fun y : P.Ear => (y.2 : ℕ)) (Sum.inr.inj h1)).symm)
    have h2 : (0 : ℝ) < 1 / 2 := by norm_num
    have h3 : (1 / 2 : ℝ) < 1 := by norm_num
    have hp : (P.triangulation hsurj).IsSidePoint (Sum.inr (P.earOf x)) 1 (1 / 2)
        (IdealRealization.mk P.side (Sum.inr (P.earOf x)) ⟨_, sideAt_mem 1 h2 h3⟩) :=
      ⟨⟨_, sideAt_mem 1 h2 h3⟩, sideAt_add_two 1 (1 / 2), sideAt_add_one 1 (1 / 2), rfl⟩
    have hp' := hp.opposite (f' := Sum.inr (P.earOf (P.partner x))) (l := 1)
      (fun h1 => hne (congrArg Prod.fst h1))
      (by simp [IdealTriangulation.ofSide, P.pair_partner])
    obtain ⟨_, h4⟩ := exists_eq_mk_sideAt hp'
    refine Eq.trans (congrArg _ (Subtype.ext ?_))
      (h4.trans (congrArg _ (Subtype.ext ?_)))
    · simp [strandPt, strandSide, strandParam]
    · norm_num [strandPt, strandSide, strandParam]

/-- A point of the cut closure over an end of the arcs and the strands is an end. -/
theorem IsFanDrawing.mem_range_endBase (hin : P.IsFanInput hsurj c γ e)
    (hσ : P.IsEndParam hsurj γ e σ) (hY : P.IsFanDrawing Y)
    (h0 : ∀ s, Y s 0 = P.strandPt σ (s, false)) (h1 : ∀ s, Y s 1 = P.strandPt σ (s, true))
    {a : IdealRealization P.cutSide} {q : (Fin m ⊕ P.StrandArc) × Bool}
    (h : P.proj a = P.proj (P.endBase γ (P.strandCurve Y) q)) :
    a ∈ range (P.endBase γ (P.strandCurve Y)) := by
  obtain ⟨qA, qB, hne, hA, hB, hu⟩ := P.exists_endCrossing_eq e (P.endCrossing e q)
  obtain ⟨q₁, hq₁, hne₁⟩ : ∃ q₁, P.endCrossing e q₁ = P.endCrossing e q ∧ q₁ ≠ q := by
    rcases hu q rfl with e' | e'
    · exact ⟨qB, hB, e' ▸ hne.symm⟩
    · exact ⟨qA, hA, e' ▸ hne⟩
  rcases (P.isWallCut hsurj).isCutMap.fibre_le_two _ _ _ h
    (hY.proj_endBase_eq hσ h0 h1 hq₁.symm) with h2 | h2 | h2
  · exact ⟨q, h2.symm⟩
  · exact absurd (endBase_injective hin.isLoopArcSystem hY.isLoopArcSystem_strandCurve h2)
      hne₁.symm
  · exact ⟨q₁, h2.symm⟩

/-- A point of the cut closure over a point of a strand is a point of the strand or an end. -/
theorem IsFanDrawing.eq_or_mem_range_endBase (hin : P.IsFanInput hsurj c γ e)
    (hσ : P.IsEndParam hsurj γ e σ) (hY : P.IsFanDrawing Y)
    (h0 : ∀ s, Y s 0 = P.strandPt σ (s, false)) (h1 : ∀ s, Y s 1 = P.strandPt σ (s, true))
    {a : IdealRealization P.cutSide} (h : P.proj a ∈ P.fanArcSet Y) :
    a ∈ range (P.endBase γ (P.strandCurve Y)) ∨
      ∃ (s : P.StrandArc) (x : ℝ), x ∈ Icc (0 : ℝ) 1 ∧
        a = P.earMap s.1 (P.strandCurve Y s x) := by
  obtain ⟨s, x, hx, hm, he⟩ := h
  by_cases hend : x = 0 ∨ x = 1
  · obtain ⟨b, rfl⟩ : ∃ b : Bool, endParam b = x := by
      rcases hend with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    exact Or.inl (hY.mem_range_endBase hin hσ h0 h1 (q := (Sum.inr s, b))
      (he.symm.trans (proj_earMap_strandCurve s hm).symm))
  · refine Or.inr ⟨s, x, hx, ?_⟩
    obtain ⟨f, X, rfl⟩ := exists_rep a
    change IdealRealization.mk P.side (Sum.inr s.1) ⟨Y s x, hm⟩ =
      IdealRealization.mk P.side f X at he
    rcases (mk_eq_mk_iff (P.sideLeTwo_side hs₀.out)).1 he with
      ⟨rfl, rfl⟩ | ⟨k, l, -, -, hk, hl, -, -⟩
    · rw [strandCurve_eq s hm]
      rfl
    · exact absurd (hY.eq_zero_or_one s hx hk) hend

/-- **A curve system along a drawing without crossings closes the curves and arcs.** -/
theorem IsFanDrawing.isClosing (hin : P.IsFanInput hsurj c γ e)
    (hσ : P.IsEndParam hsurj γ e σ) (hY : P.IsFanDrawing Y)
    (h0 : ∀ s, Y s 0 = P.strandPt σ (s, false)) (h1 : ∀ s, Y s 1 = P.strandPt σ (s, true))
    {U : Fin N → ℝ → IdealRealization P.side} (hU : IsCurveSystem U)
    (hrange : ⋃ i, range (U i) =
      P.incl '' ((⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1) ∪ P.fanArcSet Y) :
    P.IsClosing e c γ U (P.strandCurve Y) := by
  have hIcc : ∀ b : Bool, endParam b ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp [endParam]
  refine ⟨hin.isLoopArcSystem, hU, hY.isLoopArcSystem_strandCurve, ?_, fun y => ?_, fun q => ?_,
    fun s b => ?_, fun z => ?_, fun w => ?_, fun x => ?_⟩
  · refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · rw [mem_preimage, hrange] at hz
      rcases hz with ⟨z', hz', he⟩ | hz
      · rwa [← P.incl_injective he]
      · rcases hY.eq_or_mem_range_endBase hin hσ h0 h1 (a := P.cutIncl z)
          (by rwa [P.proj_cutIncl]) with ⟨⟨k | s, b⟩, hq⟩ | ⟨s, x, -, hq⟩
        · obtain ⟨r₀, hr₀⟩ := P.exists_isSummand_cutIncl
          exact Or.inr (mem_iUnion.2 ⟨k, endParam b, hIcc b,
            Function.LeftInverse.injective hr₀.leftInverse hq⟩)
        · exact absurd ⟨_, hq⟩ (disjoint_left.1 (P.disjoint_range_cutIncl_earMap s.1) ⟨z, rfl⟩)
        · exact absurd ⟨_, hq.symm⟩
            (disjoint_left.1 (P.disjoint_range_cutIncl_earMap s.1) ⟨z, rfl⟩)
    · rw [mem_preimage, hrange]
      exact Or.inl ⟨z, hz, rfl⟩
  · refine Subset.antisymm (fun p hp => ?_) fun p hp => ?_
    · rw [mem_preimage, hrange] at hp
      have main : (P.earMap y p ∈ range (P.endBase γ (P.strandCurve Y)) ∨
          ∃ (s : P.StrandArc) (x : ℝ), x ∈ Icc (0 : ℝ) 1 ∧
            P.earMap y p = P.earMap s.1 (P.strandCurve Y s x)) := by
        rcases hp with ⟨z, hz, he⟩ | hp
        · -- a point of the surface under a triangle of a fan is an end of an arc
          have hzb : z ∈ (𝓡∂ 2).boundary (IdealRealization side₀) := by
            refine P.mem_boundary_of_incl_mem_wall ?_
            obtain ⟨f, X, rfl⟩ := exists_rep z
            obtain ⟨g, X', rfl⟩ := exists_rep p
            change IdealRealization.mk P.side (Sum.inl f) X =
              IdealRealization.mk P.side (Sum.inr y) X' at he
            rcases (mk_eq_mk_iff (P.sideLeTwo_side hs₀.out)).1 he with
              ⟨h2, -⟩ | ⟨k, l, -, -, hk, hl, -, -⟩
            · exact absurd h2 (by simp)
            · exact ⟨y, X', l + 2, hl, he.symm⟩
          rcases hz with hz | hz
          · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
            obtain ⟨u, rfl⟩ := hi
            exact absurd hzb ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
              (hin.isCurveSystem.isInteriorPoint i u))
          · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
            obtain ⟨x, hx, rfl⟩ := hk
            obtain ⟨b, rfl⟩ : ∃ b : Bool, endParam b = x := by
              rcases (hin.mem_boundary_iff k x hx).1 hzb with rfl | rfl
              · exact ⟨false, rfl⟩
              · exact ⟨true, rfl⟩
            exact Or.inl (hY.mem_range_endBase hin hσ h0 h1 (q := (Sum.inl k, b))
              (he.symm.trans (P.proj_cutIncl _).symm))
        · exact hY.eq_or_mem_range_endBase hin hσ h0 h1 hp
      obtain ⟨s, x, hx, hps⟩ : ∃ (s : P.StrandArc) (x : ℝ), x ∈ Icc (0 : ℝ) 1 ∧
          P.earMap y p = P.earMap s.1 (P.strandCurve Y s x) := by
        rcases main with ⟨⟨k | s, b⟩, hq⟩ | h
        · exact absurd ⟨_, hq.symm⟩
            (disjoint_left.1 (P.disjoint_range_cutIncl_earMap y) ⟨γ k (endParam b), rfl⟩)
        · exact ⟨s, endParam b, hIcc b, hq.symm⟩
        · exact h
      obtain ⟨y', i⟩ := s
      by_cases hy : y = y'
      · subst hy
        obtain ⟨r, hr⟩ := P.exists_isSummand_earMap y
        refine mem_iUnion.2 ⟨(P.strandEquiv y).symm i, x, hx, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact (Function.LeftInverse.injective hr.leftInverse hps).symm
      · exact absurd ⟨_, hps.symm⟩ (disjoint_left.1 (P.disjoint_range_earMap hy) ⟨p, rfl⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      obtain ⟨x, hx, rfl⟩ := hk
      rw [mem_preimage, hrange]
      exact Or.inr ⟨⟨y, P.strandEquiv y k⟩, x, hx, hY.mem _ x hx,
        (proj_earMap_strandCurve ⟨y, P.strandEquiv y k⟩ _).symm⟩
  · have h2 := hin.mem_sideSet q
    obtain ⟨k, b⟩ := q
    cases b <;> simpa [IdealTriangulation.arcEnd, endParam] using h2
  · rw [strandCurve_eq s (hY.mem s _ (hIcc b))]
    refine (IdealTriangulation.faceMap_mem_edgeSet_side_iff ModelTriangle.triangulation.{u} ()
      (IdealTriangulation.side_unit_injective _) _ _).2 ?_
    cases b
    · exact hY.start s
    · change Y s 1 (P.strandSide (s, true) + 2) = 0
      rw [h1 s]
      exact sideAt_add_two _ _
  · exact (P.proj_cutIncl _).symm.trans (hY.proj_endBase_eq hσ h0 h1
      (q := (Sum.inl (e.symm z).1, (e.symm z).2))
      (q' := (Sum.inr ⟨⟨z.1, 0⟩, ⟨z.2, Nat.zero_le _⟩⟩, false))
      (((P.endCrossing_eq_inl_iff e _ z).2 (Or.inl rfl)).trans
        ((P.endCrossing_eq_inl_iff e _ z).2 (Or.inr rfl)).symm))
  · exact hY.proj_endBase_eq hσ h0 h1
      (q := (Sum.inr ⟨P.earOf w.1, ⟨w.2.1, Fin.le_def.1 w.2.2.le⟩⟩, true))
      (q' := (Sum.inr ⟨P.earNext w.1, ⟨w.2.1, Fin.lt_def.1 w.2.2⟩⟩, false))
      (((P.endCrossing_eq_thread_iff e _ w).2 (Or.inl rfl)).trans
        ((P.endCrossing_eq_thread_iff e _ w).2 (Or.inr rfl)).symm)
  · exact hY.proj_endBase_eq hσ h0 h1
      (q := (Sum.inr ⟨P.earOf x, ⟨x.2, le_rfl⟩⟩, true))
      (q' := (Sum.inr ⟨P.earOf (P.partner x), ⟨(P.partner x).2, le_rfl⟩⟩, true))
      (((P.endCrossing_eq_pair_iff e _ (P.pair x)).2 ⟨x, rfl, rfl⟩).trans
        ((P.endCrossing_eq_pair_iff e _ (P.pair x)).2
          ⟨P.partner x, P.pair_partner x, rfl⟩).symm)

/-- **Every input of fans is closed by a curve system.**  The curves of the system cross the
edges transversally at the sides of the triangles of the fans, and everywhere as soon as the
curves and arcs cross the interior edges transversally. -/
theorem IsFanInput.exists_isClosing (h : P.IsFanInput hsurj c γ e) :
    ∃ (A : P.StrandArc → ℝ → Fin 3 → ℝ) (N : ℕ) (U : Fin N → ℝ → IdealRealization P.side),
      P.IsFanDrawing A ∧ P.IsClosing e c γ U (P.strandCurve A) ∧
      ⋃ i, range (U i) =
        P.incl '' ((⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1) ∪ P.fanArcSet A ∧
      (∀ i t e', U i t ∈ (P.triangulation hsurj).edgeSet e' → U i t ∈ P.wall →
        Skein.IsTransverseAtB (𝓡∂ 2) ((P.triangulation hsurj).edgeSet e') (U i) t) ∧
      ((∀ i, (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsEdgeTransverse (c i)) →
        (∀ k, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ e₀,
          γ k x ∈ (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e₀ →
          Skein.IsTransverseAtB (𝓡∂ 2)
            ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e₀) (γ k) x) →
        ∀ i, (P.triangulation hsurj).IsEdgeTransverse (U i)) := by
  obtain ⟨A, N, U, hA, ⟨σ, hσ, h0, h1⟩, hU, hrange, -, hwall, htr⟩ := h.exists_isCurveSystem
  exact ⟨A, N, U, hA, hA.isClosing h hσ h0 h1 hU hrange, hrange, hwall, htr⟩

end ClosurePattern

end Surface
