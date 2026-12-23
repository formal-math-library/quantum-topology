/-
Tangential conditions on a product of two manifolds with boundary.
-/
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Lemmas.Manifold.Integral.TangentialStokes
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.Manifold.LocalCohomology.PoincareLefschetz

/-!
# Tangential conditions on a product

Let `R` and `S` be parts of the boundaries of `X` and `Y`.  A form on `X × Y` satisfies the
condition of `R` and `S` if it vanishes over `R × Y` on the vectors whose first component is
tangent to `R`, and over `X × S` on those whose second component is tangent to `S`: its pull-backs
to `R × Y` and `X × S` are zero.

## Main definitions and results

* `Manifold.LocalCohomology.productTangentialZero`: the condition.
* `Manifold.LocalCohomology.externalWedge_mem_productTangentialZero`
* `Manifold.LocalCohomology.isStableUnderExtDeriv_productTangentialZero`
* `Manifold.LocalCohomology.isStokesPair_productTangentialZero`
-/

open Set Filter Module ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

/-- A form, differentiable within a set, which on half-lines of the set in the directions of given
vectors, up to sign, vanishes on the others of them has exterior derivative zero on these
vectors. -/
theorem extDerivWithin_apply_eq_zero_of_halfLines {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {q : ℕ} {β : V → V [⋀^Fin q]→L[ℝ] ℝ} {s : Set V} {z : V}
    (hd : DifferentiableWithinAt ℝ β s z) (hu : UniqueDiffWithinAt ℝ s z)
    (v : Fin (q + 1) → V)
    (h0 : ∀ i : Fin (q + 1), ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ t : ℝ in 𝓝[≥] 0,
      z + t • c • v i ∈ s ∧ β (z + t • c • v i) (i.removeNth v) = 0) :
    extDerivWithin β s z v = 0 := by
  rw [extDerivWithin_apply hd hu]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, hc, h⟩ := h0 i
  set g : V → ℝ := fun y => β y (i.removeNth v) with hg_def
  have hg : DifferentiableWithinAt ℝ g s z :=
    (ContinuousAlternatingMap.apply ℝ V ℝ (i.removeNth v)).differentiableAt
      |>.comp_differentiableWithinAt _ hd
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h
  have hline : HasDerivWithinAt (fun t : ℝ => z + t • c • v i) (c • v i) (Ico 0 ε) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (c • v i)).const_add z).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun t : ℝ => g (z + t • c • v i))
      (fderivWithin ℝ g s z (c • v i)) (Ico 0 ε) 0 :=
    hg.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0 hline (fun t ht => (hsub ht).1) (by simp)
  have hconst : HasDerivWithinAt (fun t : ℝ => g (z + t • c • v i)) 0 (Ico 0 ε) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ico 0 ε) (0 : ℝ)).congr (fun t ht => (hsub ht).2)
      (hsub ⟨le_rfl, hε⟩).2
  have h1 := (uniqueDiffOn_Ico 0 ε 0 ⟨le_rfl, hε⟩).eq_deriv _ hcomp hconst
  rw [map_smul, smul_eq_mul] at h1
  rw [(mul_eq_zero.1 h1).resolve_left hc, smul_zero]

variable {a b : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (a + 1)) X] [IsManifold (𝓡∂ (a + 1)) ∞ X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (b + 1)) Y]
  [IsManifold (𝓡∂ (b + 1)) ∞ Y] {R R' : Set X} {S S' : Set Y}

/-- Over `R × Y` the forms which vanish on the vectors with first component tangent to the
boundary, and over `X × S` on those with second component tangent to the boundary. -/
def productTangentialZero (R : Set X) (S : Set Y) (q : ℕ) (z : X × Y) :
    Submodule ℝ (TangentSpace ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) z [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {η |
    (z.1 ∈ R → ∀ v : Fin q → EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)),
      (∀ i, (v i).1 0 = 0) → η v = 0) ∧
    (z.2 ∈ S → ∀ v : Fin q → EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)),
      (∀ i, (v i).2 0 = 0) → η v = 0)}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' {η η'} h h' :=
    ⟨fun hz v hv => show η v + η' v = 0 by rw [h.1 hz v hv, h'.1 hz v hv, add_zero],
      fun hz v hv => show η v + η' v = 0 by rw [h.2 hz v hv, h'.2 hz v hv, add_zero]⟩
  smul_mem' c η h :=
    ⟨fun hz v hv => show c • η v = 0 by rw [h.1 hz v hv, smul_zero],
      fun hz v hv => show c • η v = 0 by rw [h.2 hz v hv, smul_zero]⟩

omit [IsManifold (𝓡∂ (a + 1)) ∞ X] [IsManifold (𝓡∂ (b + 1)) ∞ Y] in
/-- The external product of forms with the two tangential conditions has the condition of the
product. -/
theorem externalWedge_mem_productTangentialZero {i j : ℕ}
    (θ : (x : X) → TangentSpace (𝓡∂ (a + 1)) x [⋀^Fin i]→L[ℝ] ℝ)
    (φ : (y : Y) → TangentSpace (𝓡∂ (b + 1)) y [⋀^Fin j]→L[ℝ] ℝ) (z : X × Y)
    (hθ : θ z.1 ∈ tangentialZero R i z.1) (hφ : φ z.2 ∈ tangentialZero S j z.2) :
    externalWedge θ φ z ∈ productTangentialZero R S (i + j) z := by
  refine ⟨fun hz v hv => ?_, fun hz v hv => ?_⟩
  · refine wedgeAt_eq_zero_of_mem
      (E := EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)))
      (S := {u | u.1 0 = 0}) (Or.inl fun u hu => ?_) hv
    refine (pullback_apply (I := (𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) (I' := 𝓡∂ (a + 1))
      (Prod.fst : X × Y → X) θ z u).trans ?_
    rw [mfderiv_fst]
    exact hθ hz _ hu
  · refine wedgeAt_eq_zero_of_mem
      (E := EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)))
      (S := {u | u.2 0 = 0}) (Or.inr fun u hu => ?_) hv
    refine (pullback_apply (I := (𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) (I' := 𝓡∂ (b + 1))
      (Prod.snd : X × Y → Y) φ z u).trans ?_
    rw [mfderiv_snd]
    exact hφ hz _ hu

/-- A form on a product read in a product chart. -/
theorem formInChartB_prod_apply {q : ℕ}
    (η : (z : X × Y) → TangentSpace ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) z [⋀^Fin q]→L[ℝ] ℝ)
    {x : X} {y : Y} {z : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1))}
    (hz₁ : z.1 ∈ (extChartAt (𝓡∂ (a + 1)) x).target)
    (hz₂ : z.2 ∈ (extChartAt (𝓡∂ (b + 1)) y).target)
    (v : Fin q → EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1))) :
    formInChartB ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) (x, y) η z v =
      η ((extChartAt (𝓡∂ (a + 1)) x).symm z.1, (extChartAt (𝓡∂ (b + 1)) y).symm z.2) fun i =>
        ((tangentCoordChange (𝓡∂ (a + 1)) x ((extChartAt (𝓡∂ (a + 1)) x).symm z.1)
            ((extChartAt (𝓡∂ (a + 1)) x).symm z.1) (v i).1,
          tangentCoordChange (𝓡∂ (b + 1)) y ((extChartAt (𝓡∂ (b + 1)) y).symm z.2)
            ((extChartAt (𝓡∂ (b + 1)) y).symm z.2) (v i).2) :
          EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1))) := by
  rw [formInChartB, show (extChartAt ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) (x, y)).symm z =
    ((extChartAt (𝓡∂ (a + 1)) x).symm z.1, (extChartAt (𝓡∂ (b + 1)) y).symm z.2) by
      rw [extChartAt_prod]; rfl]
  refine congrArg (η _) (funext fun i => ?_)
  have h := congrArg (fun T : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)) => T (v i))
    (tangentCoordChange_prod (I := 𝓡∂ (a + 1)) (J := 𝓡∂ (b + 1)) (p := (x, y))
      (q := ((extChartAt (𝓡∂ (a + 1)) x).symm z.1, (extChartAt (𝓡∂ (b + 1)) y).symm z.2))
      (z := ((extChartAt (𝓡∂ (a + 1)) x).symm z.1, (extChartAt (𝓡∂ (b + 1)) y).symm z.2))
      ⟨(extChartAt (𝓡∂ (a + 1)) x).map_target hz₁, mem_extChartAt_source _⟩
      ⟨(extChartAt (𝓡∂ (b + 1)) y).map_target hz₂, mem_extChartAt_source _⟩)
  exact h

/-- If the parts are open in the boundaries, the exterior derivative keeps the condition. -/
theorem isStableUnderExtDeriv_productTangentialZero (hRb : R ⊆ (𝓡∂ (a + 1)).boundary X)
    (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (a + 1)).boundary X → y ∈ R)
    (hSb : S ⊆ (𝓡∂ (b + 1)).boundary Y)
    (hSo : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (b + 1)).boundary Y → y ∈ S) :
    IsStableUnderExtDeriv (I := (𝓡∂ (a + 1)).prod (𝓡∂ (b + 1)))
      (productTangentialZero R S) := by
  intro q U hU η hη z hzU
  let J₂ := (𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))
  set e := extChartAt (𝓡∂ (a + 1)) z.1
  set e' := extChartAt (𝓡∂ (b + 1)) z.2
  set β := formInChartB J₂ z η
  set z₀ : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)) :=
    (e z.1, e' z.2) with hz₀
  have hch : extChartAt J₂ z z = z₀ := by rw [extChartAt_prod]; rfl
  have hd : DifferentiableWithinAt ℝ β (range J₂) z₀ :=
    by have h := differentiableWithinAt_of_mem hη hzU; rwa [hch] at h
  have hu : UniqueDiffWithinAt ℝ (range J₂) z₀ :=
    J₂.uniqueDiffOn _ (hch ▸ mem_range_self _)
  have hr : range J₂ = range (𝓡∂ (a + 1)) ×ˢ range (𝓡∂ (b + 1)) :=
    ModelWithCorners.range_prod
  have hext : ∀ v, Manifold.extDeriv ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) η z v =
      extDerivWithin β (range J₂) z₀ v := fun v => by
    show extDerivWithin β (range J₂) (extChartAt J₂ z z) v = _
    rw [hch]
  -- half-lines of the range, followed from the point
  have hline : ∀ w : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)),
      (∀ t : ℝ, 0 ≤ t → z₀ + t • w ∈ range J₂) → ∀ᶠ t : ℝ in 𝓝[≥] 0,
        z₀ + t • w ∈ range J₂ ∧ (z₀ + t • w).1 ∈ e.target ∧ (z₀ + t • w).2 ∈ e'.target ∧
          (e.symm (z₀ + t • w).1, e'.symm (z₀ + t • w).2) ∈ U := fun w hw => by
    have h0 : Tendsto (fun t : ℝ => z₀ + t • w) (𝓝 0) (𝓝 z₀) := by
      simpa using ((continuous_id.smul continuous_const).const_add z₀).tendsto
        (f := fun t : ℝ => z₀ + t • w) 0
    have hc : Tendsto (fun t : ℝ => z₀ + t • w) (𝓝[≥] 0) (𝓝[range J₂] z₀) :=
      tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin hw⟩
    have h1 := hc.eventually (hch ▸ extChartAt_target_mem_nhdsWithin (I := J₂) z)
    have h2 : ∀ᶠ t : ℝ in 𝓝[≥] 0, (extChartAt J₂ z).symm (z₀ + t • w) ∈ U := by
      have hs := (continuousAt_extChartAt_symm (I := J₂) z).tendsto
      rw [extChartAt_to_inv, hch] at hs
      exact ((hs.mono_left nhdsWithin_le_nhds).comp hc).eventually (hU.mem_nhds hzU)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with t h h' ht
    rw [extChartAt_prod] at h h'
    exact ⟨hw t ht, h.1, h.2, h'⟩
  have hsign : ∀ {m : ℕ} [NeZero m] (x u : EuclideanSpace ℝ (Fin m)), 0 ≤ x 0 → ∃ c : ℝ, c ≠ 0 ∧
      ∀ t : ℝ, 0 ≤ t → 0 ≤ (x + t • c • u) 0 := fun {m} _ x u hx => by
    rcases le_total 0 (u 0) with h | h
    · exact ⟨1, one_ne_zero, fun t ht => by simp; positivity⟩
    · refine ⟨-1, by norm_num, fun t ht => ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
  have hx : 0 ≤ (e z.1) 0 := zero_le_extChartAt_apply_zero z.1 z.1
  have hy : 0 ≤ (e' z.2) 0 := zero_le_extChartAt_apply_zero z.2 z.2
  refine ⟨fun hzR v hv => ?_, fun hzS v hv => ?_⟩ <;> refine (hext v).trans ?_
  · have hx0 : (e z.1) 0 = 0 :=
      (isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source _)).1 (hRb hzR)
    refine extDerivWithin_apply_eq_zero_of_halfLines hd hu v fun i => ?_
    obtain ⟨c, hc, hpos⟩ := hsign (e' z.2) (v i).2 hy
    have hw : ∀ t : ℝ, 0 ≤ t → z₀ + t • c • v i ∈ range J₂ := fun t ht => by
      rw [hr, range_modelWithCornersEuclideanHalfSpace, range_modelWithCornersEuclideanHalfSpace]
      exact ⟨show (0 : ℝ) ≤ (z₀ + t • c • v i).1 0 by simp [hz₀, hx0, hv i], hpos t ht⟩
    have hsymm : Tendsto (fun t : ℝ => e.symm (z₀ + t • c • v i).1) (𝓝[≥] 0) (𝓝 z.1) := by
      have hs := (continuousAt_extChartAt_symm (I := 𝓡∂ (a + 1)) z.1).tendsto
      rw [extChartAt_to_inv] at hs
      refine hs.comp (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      show Tendsto _ (𝓝 0) (𝓝 (e z.1))
      simpa [hz₀] using (continuous_fst.comp
        ((continuous_id.smul continuous_const).const_add z₀)).tendsto
          (f := fun t : ℝ => (z₀ + t • c • v i).1) 0
    refine ⟨c, hc, ?_⟩
    filter_upwards [hline _ hw, hsymm.eventually (hRo z.1 hzR)] with t ⟨htr, ht₁, ht₂, htU⟩ htR
    have hb : (𝓡∂ (a + 1)).IsBoundaryPoint (e.symm (z₀ + t • c • v i).1) := by
      rw [isBoundaryPoint_iff_extChartAt_apply_zero (e.map_target ht₁), e.right_inv ht₁]
      simp [hz₀, hx0, hv i]
    refine ⟨htr, (formInChartB_prod_apply η (x := z.1) (y := z.2) ht₁ ht₂ _).trans ?_⟩
    exact (hη _ htU).2.1 (htR hb) _ fun l =>
      Circle.tangentCoordChange_symm_apply_zero (e.map_target ht₁) hb (hv _)
  · have hy0 : (e' z.2) 0 = 0 :=
      (isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source _)).1 (hSb hzS)
    refine extDerivWithin_apply_eq_zero_of_halfLines hd hu v fun i => ?_
    obtain ⟨c, hc, hpos⟩ := hsign (e z.1) (v i).1 hx
    have hw : ∀ t : ℝ, 0 ≤ t → z₀ + t • c • v i ∈ range J₂ := fun t ht => by
      rw [hr, range_modelWithCornersEuclideanHalfSpace, range_modelWithCornersEuclideanHalfSpace]
      exact ⟨hpos t ht, show (0 : ℝ) ≤ (z₀ + t • c • v i).2 0 by simp [hz₀, hy0, hv i]⟩
    have hsymm : Tendsto (fun t : ℝ => e'.symm (z₀ + t • c • v i).2) (𝓝[≥] 0) (𝓝 z.2) := by
      have hs := (continuousAt_extChartAt_symm (I := 𝓡∂ (b + 1)) z.2).tendsto
      rw [extChartAt_to_inv] at hs
      refine hs.comp (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      show Tendsto _ (𝓝 0) (𝓝 (e' z.2))
      simpa [hz₀] using (continuous_snd.comp
        ((continuous_id.smul continuous_const).const_add z₀)).tendsto
          (f := fun t : ℝ => (z₀ + t • c • v i).2) 0
    refine ⟨c, hc, ?_⟩
    filter_upwards [hline _ hw, hsymm.eventually (hSo z.2 hzS)] with t ⟨htr, ht₁, ht₂, htU⟩ htS
    have hb : (𝓡∂ (b + 1)).IsBoundaryPoint (e'.symm (z₀ + t • c • v i).2) := by
      rw [isBoundaryPoint_iff_extChartAt_apply_zero (e'.map_target ht₂), e'.right_inv ht₂]
      simp [hz₀, hy0, hv i]
    refine ⟨htr, (formInChartB_prod_apply η (x := z.1) (y := z.2) ht₁ ht₂ _).trans ?_⟩
    exact (hη _ htU).2.2 (htS hb) _ fun l =>
      Circle.tangentCoordChange_symm_apply_zero (e'.map_target ht₂) hb (hv _)

variable [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]
  (oX : Orientation (𝓡∂ (a + 1)) X) (oY : Orientation (𝓡∂ (b + 1)) Y)

omit [T2Space Y] [CompactSpace Y] in
/-- The integral of the zero form is zero. -/
theorem integral_zero_form {m : ℕ} (hm : m = finrank ℝ (EuclideanSpace ℝ (Fin (a + 1)))) :
    integral (𝓡∂ (a + 1)) oX
      (0 : (x : X) → TangentSpace (𝓡∂ (a + 1)) x [⋀^Fin m]→L[ℝ] ℝ) = 0 := by
  rw [← zero_smul ℝ (0 : (x : X) → TangentSpace (𝓡∂ (a + 1)) x [⋀^Fin m]→L[ℝ] ℝ),
    integral_smul_top oX hm, zero_smul]

/-- **Stokes' theorem on the product.**  The conditions of complementary parts of the boundaries
form a Stokes pair. -/
theorem isStokesPair_productTangentialZero (hX : (𝓡∂ (a + 1)).boundary X ⊆ R ∪ R')
    (hY : (𝓡∂ (b + 1)).boundary Y ⊆ S ∪ S') :
    IsStokesPair (productTangentialZero R S) (productTangentialZero R' S') (oX.prod oY) := by
  intro p q hpq α hα β hβ
  have hfa : a + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (a + 1))) := finrank_euclideanSpace_fin.symm
  have hfb : b + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (b + 1))) := finrank_euclideanSpace_fin.symm
  have hsum : a + 1 + (b + 1) = p + q + 1 := by rw [hpq, finrank_prod, ← hfa, ← hfb]
  have hkl : a + (b + 1) = p + q := by omega
  have hlk : a + 1 + b = p + q := by omega
  set Θ := wedgeForms α β with hΘ_def
  have hΘ : IsSmoothForm ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) Θ :=
    WedgeAlgebra.isSmoothForm_wedgeForms
      (isSmoothForm_of_forall_contDiffWithinAt fun x => (hα x (mem_univ x)).1)
      (isSmoothForm_of_forall_contDiffWithinAt fun x => (hβ x (mem_univ x)).1)
  obtain ⟨γ₁, γ₂, hc₁, hc₂, hadd, hγ⟩ := exists_extDeriv_eq_add hfa hfb hsum hkl hlk hΘ
  have hdim : p + q + 1 = finrank ℝ
      (EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1))) := hpq
  rw [hadd, integral_add_of_continuousInCharts _ _ hc₁ hc₂ hdim]
  -- the slices vanish on the vectors tangent to the boundaries
  have hleft : ∀ (y : Y) (w : Fin (b + 1) → TangentSpace (𝓡∂ (b + 1)) y),
      integral (𝓡∂ (a + 1)) oX (extDeriv (𝓡∂ (a + 1)) (sliceLeft Θ hkl y w)) = 0 := fun y w => by
    refine integral_extDeriv_eq_zero_of_tangential oX (isSmoothForm_sliceLeft hΘ hkl y w)
      fun x hx v hv => ?_
    refine (sliceLeft_apply (I := 𝓡∂ (a + 1)) (J := 𝓡∂ (b + 1)) (Θ := Θ) hkl x y v w).trans ?_
    refine wedgeAt_eq_zero_of_mem
      (E := EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)))
      (S := {u | u.1 0 = 0}) ?_ fun i => ?_
    · rcases hX hx with h | h
      · exact Or.inl ((hα (x, y) (mem_univ _)).2.1 h)
      · exact Or.inr ((hβ (x, y) (mem_univ _)).2.1 h)
    · show (show EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)) from
        elimVectors hkl v w i).1 0 = 0
      simp only [elimVectors]
      rcases (appendSlots hkl).symm i with l | l
      · exact hv l
      · rfl
  have hright : ∀ (x : X) (v : Fin (a + 1) → TangentSpace (𝓡∂ (a + 1)) x),
      integral (𝓡∂ (b + 1)) oY (extDeriv (𝓡∂ (b + 1)) (sliceRight Θ hlk x v)) = 0 := fun x v => by
    refine integral_extDeriv_eq_zero_of_tangential oY (isSmoothForm_sliceRight hΘ hlk x v)
      fun y hy w hw => ?_
    refine (sliceRight_apply (I := 𝓡∂ (a + 1)) (J := 𝓡∂ (b + 1)) (Θ := Θ) hlk x y v w).trans ?_
    refine wedgeAt_eq_zero_of_mem
      (E := EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)))
      (S := {u | u.2 0 = 0}) ?_ fun i => ?_
    · rcases hY hy with h | h
      · exact Or.inl ((hα (x, y) (mem_univ _)).2.2 h)
      · exact Or.inr ((hβ (x, y) (mem_univ _)).2.2 h)
    · show (show EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)) from
        elimVectors hlk v w i).2 0 = 0
      simp only [elimVectors]
      rcases (appendSlots hlk).symm i with l | l
      · rfl
      · exact hw l
  have e₁ := integral_prod_eq_integral_integral_swap oX oY hfa hfb hdim hc₁
    (α := 0)
    (β := fun y w => extDeriv (𝓡∂ (a + 1)) (sliceLeft Θ hkl y fun l => w (Fin.cast hfb l)))
    (fun x y v w => by
      rw [concatFrame_eq_elimVectors v w hsum hfa hfb hdim, (hγ _ _ _ _).1])
    fun y w => (hleft y _).symm
  have e₂ := integral_prod_eq_integral_integral oX oY hfa hfb hdim hc₂
    (α := 0)
    (β := fun x v => (-1 : ℝ) ^ (a + 1) •
      extDeriv (𝓡∂ (b + 1)) (sliceRight Θ hlk x fun l => v (Fin.cast hfa l)))
    (fun x y v w => by
      rw [concatFrame_eq_elimVectors v w hsum hfa hfb hdim, (hγ _ _ _ _).2]; rfl)
    fun x v => by rw [integral_smul_top oY hfb, hright, smul_zero]; rfl
  rw [e₁, e₂, integral_zero_form oY hfb, integral_zero_form oX hfa, add_zero]

end Manifold.LocalCohomology
