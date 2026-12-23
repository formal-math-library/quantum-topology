/-
Seam families of forms smooth off the diagonal.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.BaseReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.OffSeamReading
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.PairFamilies

/-!
# Forms smooth on two points

A form smooth on two points, read without width and taken zero on the diagonal, has flat parts at
every pair which has not collapsed on the seam: at a pair of one place off the seam they are the
base parts of `hasFlatParts_offSeamReading`, and every other pair has distinct points, where the
form is continuous.  So flat parts at the collapsed pairs give a seam family.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasSeamFamily_offDiagonal`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Metric Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m q N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {K : SeamCentring P seam W t c e s} {z : ConfigurationVector (n + 1) k m}

/-- **A pair is collapsed, of one place off the seam, or of two distinct points.** -/
theorem SeamCentring.pair_cases (hz : z ∈ K.coords '' s) {p p' : Fin k ⊕ Fin m} (hne : p ≠ p') :
    (∃ a b, p = Sum.inl a ∧ p' = Sum.inl b ∧
        (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z) ∨
      (K.base p = K.base p' ∧ (∀ v, p = Sum.inl v → v ∉ seamSet (coordsHeight n) z) ∧
        ∀ v, p' = Sum.inl v → v ∉ seamSet (coordsHeight n) z) ∨
      (extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm ((K.patch p).symm (patchPosition p z)) ≠
        (extChartAt (𝓡∂ (n + 2)) (K.centre p')).symm ((K.patch p').symm (patchPosition p' z)) := by
  classical
  obtain ⟨u, hu, rfl⟩ := hz
  have hpt : ∀ r, (extChartAt (𝓡∂ (n + 2)) (K.centre r)).symm
      ((K.patch r).symm (patchPosition r (K.coords u))) = chartPoint P c e u r := fun r => by
    rw [SeamCentring.patchPosition_coords hu, (K.patch r).left_inv (K.mem_patch u hu r)]
    exact (extChartAt (𝓡∂ (n + 2)) _).left_inv (K.source_mem u hu r)
  rw [hpt, hpt]
  by_cases hb : K.base p = K.base p'
  swap
  · exact Or.inr (Or.inr (K.separated_base u hu p p' hb))
  by_cases hoff : (∀ v, p = Sum.inl v → v ∉ seamSet (coordsHeight n) (K.coords u)) ∧
      ∀ v, p' = Sum.inl v → v ∉ seamSet (coordsHeight n) (K.coords u)
  · exact Or.inr (Or.inl ⟨hb, hoff.1, hoff.2⟩)
  obtain ⟨hcen, hpat⟩ := K.patch_congr p p' hb
  have hmem : ∀ v, v ∈ seamSet (coordsHeight n) (K.coords u) ↔
      coordsHeight n (patchPosition (Sum.inl v) (K.coords u)) = 0 := fun v => by
    simp [seamSet, patchPosition, configurationPosition]
  have hheight : ∀ r, K.base r ∉ seam → coordsHeight n (patchPosition r (K.coords u)) ≠ 0 :=
    fun r hr => by
      rw [SeamCentring.patchPosition_coords hu]
      exact ((K.shift_patch r hr).2 u hu).2
  by_cases heq : patchPosition p (K.coords u) = patchPosition p' (K.coords u)
  swap
  · refine Or.inr (Or.inr fun h => heq ?_)
    rw [SeamCentring.patchPosition_coords hu, SeamCentring.patchPosition_coords hu, hpat, hcen, h]
  refine Or.inl ?_
  rcases p with a | a <;> rcases p' with b | b
  · have hab : coordsHeight n (patchPosition (Sum.inl a) (K.coords u)) =
        coordsHeight n (patchPosition (Sum.inl b) (K.coords u)) := congrArg _ heq
    have h0 : coordsHeight n (patchPosition (Sum.inl a) (K.coords u)) = 0 := by
      by_contra h
      simp only [Sum.inl.injEq, forall_eq', hmem] at hoff
      exact hoff ⟨h, fun h1 => h (hab.trans h1)⟩
    exact ⟨a, b, rfl, rfl, mem_collapsedPairs.2 ⟨fun h => hne (congrArg Sum.inl h),
      (hmem a).2 h0, (hmem b).2 (hab ▸ h0), hb, heq⟩⟩
  · exfalso
    refine hoff ⟨fun v hv => ?_, fun v hv => (nomatch hv)⟩
    rw [hmem, ← hv, heq]
    exact hheight _ (K.boundary_notMem b)
  · exfalso
    refine hoff ⟨fun v hv => (nomatch hv), fun v hv => ?_⟩
    rw [hmem, ← hv, ← heq]
    exact hheight _ (K.boundary_notMem a)
  · exact absurd ⟨fun v hv => (nomatch hv), fun v hv => (nomatch hv)⟩ hoff

/-- The slices of a form not seeing the width and zero on the diagonal. -/
theorem pullback_slice_offDiagonal (η₀ : P.PairForm q)
    {σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : ∀ x, x.1.1 ≠ x.1.2 → σ x = Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst η₀ x)
    (hσ₀ : ∀ x, x.1.1 = x.1.2 → σ x = 0) (h : ℝ) (y : P.M × P.M) :
    Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) (fun y : P.M × P.M => (y, h)) σ y =
      open Classical in if y.1 = y.2 then 0 else η₀ y := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply]
  split_ifs with hy
  · rw [hσ₀ _ hy]
    rfl
  · rw [hσ _ hy, Manifold.pullback_apply]
    refine congrArg (η₀ y) (funext fun i => ?_)
    have hg := hasMFDerivAt_id (I := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) y |>.prodMk
      (hasMFDerivAt_const (I := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (I' := 𝓘(ℝ)) h y)
    rw [mfderiv_fst, show (fun y : P.M × P.M => (y, h)) = fun y => (id y, h) from rfl, hg.mfderiv]
    rfl

variable {es : P.M → Coord N} {ν : Coord N}

/-- **A seam family of a form smooth on two points** from flat parts at the collapsed pairs. -/
theorem SeamCentring.hasSeamFamily_offDiagonal (hW : IsSeamHeight P seam W t) (hs : IsCompact s)
    {η₀ : P.PairForm q} (hη : IsSmoothOnTwoPoints P η₀)
    {σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : ∀ x, x.1.1 ≠ x.1.2 → σ x = Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst η₀ x)
    (hσ₀ : ∀ x, x.1.1 = x.1.2 → σ x = 0) {p p' : Fin k ⊕ Fin m} (hne : p ≠ p')
    {f : ℝ → P.PairForm q} (hf : ∀ᶠ h in 𝓝[>] 0, ∀ y, f h y =
      open Classical in if y.1 = y.2 then 0 else η₀ y)
    (ends : Fin k × Fin k)
    (hcol : ∀ z ∈ K.coords '' s, ∀ a b, p = Sum.inl a → p' = Sum.inl b →
      (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z →
      ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
        (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
        (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z) ends
        (K.pairReading σ p p')) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' q f) ends := by
  classical
  refine K.hasSeamFamily_pairSlice σ p p' ?_ fun z hz _ => ?_
  · filter_upwards [hf] with h hh
    funext y
    rw [pullback_slice_offDiagonal η₀ hσ hσ₀, hh]
  rcases K.pair_cases hz hne with ⟨a, b, ha, hb, hab⟩ | ⟨hb, hp, hp'⟩ | hd
  · exact hcol z hz a b ha hb hab
  · exact K.hasFlatParts_offSeamReading hs hη hσ hσ₀ hb hp hp' _ _ _ _ ends
  set za := (K.patch p).symm (patchPosition p z)
  set zb := (K.patch p').symm (patchPosition p' z)
  set x₀ : P.M × P.M := (K.centre p, K.centre p')
  set θ := extChartAt (𝓡∂ (n + 2)) (K.centre p)
  set θ' := extChartAt (𝓡∂ (n + 2)) (K.centre p')
  set T := θ.target ×ˢ θ'.target
  have hT : (za, zb) ∈ T := ⟨K.symm_patchPosition_mem hz p, K.symm_patchPosition_mem hz p'⟩
  have hev : ∀ᶠ x in 𝓝[T] (za, zb),
      θ.symm x.1 ≠ θ'.symm x.2 :=
    ((((continuousOn_extChartAt_symm _).comp continuousOn_fst fun x hx => hx.1).prodMk
      ((continuousOn_extChartAt_symm _).comp continuousOn_snd fun x hx => hx.2)) _ hT).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hd)
  obtain ⟨O, hO, hOT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  refine K.hasFlatParts_pairReading_of_continuousOn hW hs hz p p' hO one_pos ?_
  have hsymm : ∀ (x : Coord (n + 2) × Coord (n + 2)) (τ : ℝ),
      (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) (x₀, (0 : ℝ))).symm (x, τ) =
        ((θ.symm x.1, θ'.symm x.2), τ) :=
    fun x τ => by
      rw [extChartAt_prod, extChartAt_prod, PartialEquiv.prod_coe_symm, PartialEquiv.prod_coe_symm]
      simp [chartAt_self_eq, x₀, θ, θ']
  have hcont : ContinuousOn (fun x : (Coord (n + 2) × Coord (n + 2)) × ℝ =>
      (Manifold.formInChartB ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) x₀ η₀ x.1).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ (Coord (n + 2) × Coord (n + 2)) ℝ))
      ((O ∩ T) ×ˢ Icc 0 1) := by
    refine (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.fst ℝ (Coord (n + 2) × Coord (n + 2)) ℝ)).continuous.comp_continuousOn
        (((hη.1 x₀).continuousOn).comp continuousOn_fst fun x hx => ?_)
    have h1 : x.1 ∈ (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) x₀).target := by
      rw [extChartAt_prod]; exact hx.1.2
    refine ⟨h1, ?_⟩
    rw [extChartAt_prod]
    exact hOT ⟨hx.1.1, hx.1.2⟩
  refine hcont.congr fun x hx => ?_
  obtain ⟨x, τ⟩ := x
  refine Eq.trans ?_ (formInChartB_pullback_fst η₀ x₀ (0 : ℝ) (J := 𝓘(ℝ)) (z := x)
    (by rw [extChartAt_prod]; exact hx.1.2) (y := τ) (by simp [chartAt_self_eq]))
  unfold Manifold.formInChartB
  rw [hsymm, hσ _ (show ((_, _), τ).1.1 ≠ ((_, _), τ).1.2 from hOT ⟨hx.1.1, hx.1.2⟩)]

end QuantisationTheory.BVBFV.ClusterLimit

end
