/-
Families of forms with flat limits at a stratum, and the integrability which follows.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatIntegrable
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumBound
import Mathlib.Data.Countable.Defs

/-!
# Families with a flat limit at a stratum

A flat family at a projection is bounded on velocities which respect the scales, homogeneous
under the change of radius and measurable.  A family of forms has it as its limit when, read at
radius `r`, it tends to it uniformly on these velocities.  A product of families with flat limits
then has bounded mass near the stratum, uniformly in the width, and the products of flat families
on motions of the stratum and a frame of relative positions are integrable.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.IsFlatFamily`, `IsFlatLimit`: the conditions.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_tube_bound`
* `QuantisationTheory.BVBFV.ClusterLimit.ae_integrable_flatProduct`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Filter Set Metric Function BVBFV
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ} {J K : Type*} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
  {R : Z →L[ℝ] Z} {H : J → Z →L[ℝ] ℝ} {D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
  {S : Set Z}

/-- **A flat family** at the projection `R` over the part `S` of its kernel. -/
structure IsFlatFamily [MeasurableSpace Z] (R : Z →L[ℝ] Z) (H : J → Z →L[ℝ] ℝ)
    (D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (S : Set Z)
    (flat : ℝ → Z → (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ) : Prop where
  bound : ∀ C, ∃ M, 0 ≤ M ∧ ∀ w, w - R w ∈ S → ‖R w‖ ≤ 1 → ∀ σ ∈ Ioc (0 : ℝ) 1,
    ∀ u : Fin k → Z × ℝ, (∀ j, IsSeamTame H D C w σ (u j)) → |flat σ w u| ≤ M
  homogeneous : ∀ c : ℝ, 0 < c → ∀ w, w - R w ∈ S → ∀ σ, 0 < σ →
    (flat (c * σ) (radiusScale R c w)).compContinuousLinearMap (scaleVelocity R c) = flat σ w
  measurable : ∀ u, Measurable fun w => flat 1 w u

/-- The family `η` tends to the flat family `flat` as the radius tends to zero. -/
def IsFlatLimit (R : Z →L[ℝ] Z) (H : J → Z →L[ℝ] ℝ)
    (D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (S : Set Z)
    (η flat : ℝ → Z → (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ C, ∃ r₀, 0 < r₀ ∧ ∃ κ : ℝ → ℝ, Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
    ∀ w, w - R w ∈ S → ‖R w‖ ≤ 1 → ∀ σ ∈ Ioc (0 : ℝ) 1,
      ∀ u : Fin k → Z × ℝ, (∀ j, IsSeamTame H D C w σ (u j)) → ∀ r ∈ Ioc (0 : ℝ) r₀,
        |(η (r * σ) (radiusScale R r w)).compContinuousLinearMap (scaleVelocity R r) u -
          flat σ w u| ≤ κ r

/-- The zero family is flat. -/
theorem isFlatFamily_zero [MeasurableSpace Z] :
    IsFlatFamily R H D S (0 : ℝ → Z → (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ) where
  bound _ := ⟨0, le_rfl, fun w _ _ σ _ u _ => by simp⟩
  homogeneous _ _ _ _ _ _ := ContinuousAlternatingMap.ext fun u => rfl
  measurable _ := measurable_const

/-- Flat families add. -/
theorem IsFlatFamily.add [MeasurableSpace Z] {f g : ℝ → Z → (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ}
    (hf : IsFlatFamily R H D S f) (hg : IsFlatFamily R H D S g) :
    IsFlatFamily R H D S (f + g) where
  bound C := by
    obtain ⟨A, hA0, hA⟩ := hf.bound C
    obtain ⟨B, hB0, hB⟩ := hg.bound C
    refine ⟨A + B, by positivity, fun w hw hw1 σ hσ u hu => ?_⟩
    simpa using (abs_add_le _ _).trans (add_le_add (hA w hw hw1 σ hσ u hu) (hB w hw hw1 σ hσ u hu))
  homogeneous c hc w hw σ hσ := ContinuousAlternatingMap.ext fun u => by
    simpa using congrArg₂ (· + ·) (DFunLike.congr_fun (hf.homogeneous c hc w hw σ hσ) u)
      (DFunLike.congr_fun (hg.homogeneous c hc w hw σ hσ) u)
  measurable u := (hf.measurable u).add (hg.measurable u)

/-- Finite sums of flat families are flat. -/
theorem IsFlatFamily.sum [MeasurableSpace Z] {α : Type*} (s : Finset α)
    (f : α → ℝ → Z → (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ) (hf : ∀ a ∈ s, IsFlatFamily R H D S (f a)) :
    IsFlatFamily R H D S (∑ a ∈ s, f a) :=
  Finset.sum_induction f _ (fun _ _ h₁ h₂ => h₁.add h₂) isFlatFamily_zero hf

/-- Limits add. -/
theorem IsFlatLimit.add {η η' f f' : ℝ → Z → (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ}
    (h : IsFlatLimit R H D S η f) (h' : IsFlatLimit R H D S η' f') :
    IsFlatLimit R H D S (η + η') (f + f') := fun C => by
  obtain ⟨r₁, hr₁, κ₁, hκ₁, h1⟩ := h C
  obtain ⟨r₂, hr₂, κ₂, hκ₂, h2⟩ := h' C
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r => κ₁ r + κ₂ r, by simpa using hκ₁.add hκ₂,
    fun w hw hw1 σ hσ u hu r hr => ?_⟩
  have ha := h1 w hw hw1 σ hσ u hu r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  have hb := h2 w hw hw1 σ hσ u hu r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  simp only [Pi.add_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.add_apply] at ha hb ⊢
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

variable [MeasurableSpace Z] {ι : Type} {q : ι → ℕ}
  {η flat : ∀ i, ℝ → Z → (Z × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ}

/-- Finitely many limits have a common modulus and a common bound. -/
theorem exists_uniform_flatLimit (C : ℝ) (L : List ι)
    (hflat : ∀ i ∈ L, IsFlatFamily R H D S (flat i))
    (hlim : ∀ i ∈ L, IsFlatLimit R H D S (η i) (flat i)) :
    ∃ M, 0 ≤ M ∧ ∃ r₀, 0 < r₀ ∧ ∃ κ : ℝ → ℝ, Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
      ∀ w, w - R w ∈ S → ‖R w‖ ≤ 1 → ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ i ∈ L,
        ∀ u : Fin (q i) → Z × ℝ, (∀ j, IsSeamTame H D C w σ (u j)) →
          |flat i σ w u| ≤ M ∧ ∀ r ∈ Ioc (0 : ℝ) r₀,
            |(η i (r * σ) (radiusScale R r w)).compContinuousLinearMap (scaleVelocity R r) u -
              flat i σ w u| ≤ κ r := by
  induction L with
  | nil => exact ⟨0, le_rfl, 1, one_pos, 0, tendsto_const_nhds, by simp⟩
  | cons i L ih =>
    obtain ⟨M, hM, r₀, hr₀, κ, hκ, h⟩ := ih (fun j hj => hflat j (List.mem_cons_of_mem i hj))
      fun j hj => hlim j (List.mem_cons_of_mem i hj)
    obtain ⟨M', hM', hb⟩ := (hflat i (List.mem_cons_self ..)).bound C
    obtain ⟨r₁, hr₁, κ₁, hκ₁, hl⟩ := hlim i (List.mem_cons_self ..) C
    refine ⟨max M M', le_max_of_le_left hM, min r₀ r₁, lt_min hr₀ hr₁,
      fun r => |κ r| + |κ₁ r|, by simpa using hκ.abs.add hκ₁.abs,
      fun w hw hw1 σ hσ j hj u hu => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨(hb w hw hw1 σ hσ u hu).trans (le_max_right _ _), fun r hr =>
        (hl w hw hw1 σ hσ u hu r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).trans
          ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
    · obtain ⟨h1, h2⟩ := h w hw hw1 σ hσ j hj u hu
      exact ⟨h1.trans (le_max_left _ _), fun r hr =>
        (h2 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).trans
          ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩

variable [FiniteDimensional ℝ Z] [BorelSpace Z] [Fintype J] [Fintype K]

/-- **Bounded mass on a tube** around the stratum, uniformly in small widths. -/
theorem exists_tube_bound (hR : ∀ w, R (R w) = R w) (μ : Measure Z) [μ.IsAddHaarMeasure]
    (b : Basis (Fin N) ℝ Z) (hH : ∀ j, H j ≠ 0) (hD : ∀ a, D a ≠ 0) (hS : IsCompact S)
    (L : List ι) (hflat : ∀ i ∈ L, IsFlatFamily R H D S (flat i))
    (hlim : ∀ i ∈ L, IsFlatLimit R H D S (η i) (flat i))
    (hm : ∀ᶠ h in 𝓝[>] 0, AEStronglyMeasurable (factorValue L q η b h) μ) :
    ∃ r, 0 < r ∧ ∃ C', ∀ᶠ h in 𝓝[>] 0,
      IntegrableOn (factorValue L q η b h) (radiusTube R S r) μ ∧
        ∫ w in radiusTube R S r, |factorValue L q η b h w| ∂μ ≤ C' := by
  obtain ⟨C, hC⟩ := exists_factorValue_bound hR μ b hH hD
  obtain ⟨M, hM, r₀, hr₀, κ, hκ, h⟩ := exists_uniform_flatLimit C L hflat hlim
  obtain ⟨r, hκr, hr⟩ := ((hκ.eventually (ge_mem_nhds one_pos)).and (Ioc_mem_nhdsGT hr₀)).exists
  obtain ⟨C', hC'⟩ := hC S hS r hr.1 L q η (M + 1) (by positivity)
    fun w hw σ hσ i hi u hu => by
      obtain ⟨h1, h2⟩ := h w hw.1 hw.2 σ hσ i hi u hu
      have h3 := (abs_sub_abs_le_abs_sub _ _).trans ((h2 r hr).trans hκr)
      linarith
  refine ⟨r, hr.1, C', ?_⟩
  filter_upwards [hm, Ioc_mem_nhdsGT hr.1] with t ht ht'
  exact hC' t ht' ht

/-- **Products of flat families are integrable** on motions of the stratum and a frame of the
image of a projection `P` of relative coordinates, for almost every point of the stratum. -/
theorem ae_integrable_flatProduct {P : Z →L[ℝ] Z} (hRP : ∀ w, R (P w) = P w)
    (μ₁ : Measure (LinearMap.ker (R : Z →ₗ[ℝ] Z))) [μ₁.IsAddHaarMeasure]
    (ν₁ : Measure (LinearMap.range (P : Z →ₗ[ℝ] Z))) [ν₁.IsAddHaarMeasure] {d : ℕ}
    (b₁ : Basis (Fin d) ℝ (LinearMap.range (P : Z →ₗ[ℝ] Z))) (hS : IsCompact S) (L : List ι)
    (hflat : ∀ i ∈ L, IsFlatFamily R H D S (flat i)) :
    ∀ᵐ x ∂μ₁, x.1 ∈ S → ∀ L' : List ι, (∀ i ∈ L', i ∈ L) → ∀ (m : ℕ)
      (c : Fin m → LinearMap.ker (R : Z →ₗ[ℝ] Z)),
        Integrable (fun y => factorValue L' q flat
          (Fin.append (fun l => (c l).1) fun j => (b₁ j).1) 1 (x.1 + y.1)) ν₁ := by
  classical
  let W := LinearMap.ker (R : Z →ₗ[ℝ] Z)
  let Y := LinearMap.range (P : Z →ₗ[ℝ] Z)
  set T : W × Y →L[ℝ] Z := (W.subtypeL.comp (ContinuousLinearMap.fst ℝ W Y)) +
    Y.subtypeL.comp (ContinuousLinearMap.snd ℝ W Y)
  have hT : ∀ x y, T (x, y) = (x : Z) + y := fun x y => rfl
  have hRT : ∀ x y, R (T (x, y)) = y := fun x y => by
    obtain ⟨w, hw⟩ := y.2
    have hx : R (x : Z) = 0 := x.2
    rw [hT, map_add, hx, zero_add, ← hw]
    exact hRP w
  obtain ⟨C, hC⟩ := exists_integrable_flatCluster (H := fun j : {j // (H j).comp T ≠ 0} =>
      (H j.1).comp T) (D := fun a : {a // (D a).comp T ≠ 0} => (D a.1).comp T) μ₁ ν₁ b₁
    (fun j => j.2) fun a => a.2
  set C₂ := max C (‖T‖ * C)
  set T₂ := T.prodMap (ContinuousLinearMap.id ℝ ℝ)
  have htame : ∀ {p : W × Y} {σ : ℝ} {u : (W × Y) × ℝ}, 0 ≤ σ →
      IsSeamTame (fun j : {j // (H j).comp T ≠ 0} => (H j.1).comp T)
        (fun a : {a // (D a).comp T ≠ 0} => (D a.1).comp T) C p σ u →
      IsSeamTame H D C₂ (T p) σ (T₂ u) := fun {p σ u} hσ hu => by
    obtain ⟨h1, h2, t, lam, hlam, ht, hsq, hlow, hhigh, hH', hD'⟩ := hu.mono hσ (le_max_left C (‖T‖ * C))
    refine ⟨?_, h2, t, lam, hlam, ht, hsq, hlow, hhigh, fun j => ?_, fun a => ?_⟩
    · exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hu.1 (norm_nonneg _)).trans
        (le_max_right _ _))
    · by_cases hj : (H j).comp T = 0
      · have h0 : ∀ x, H j (T x) = 0 := fun x => DFunLike.congr_fun hj x
        refine ⟨fun _ => ?_, fun hneg => ⟨?_, ?_⟩⟩
        · simp [T₂, h0]
        · simp [T₂, h0]
        · rw [h0, abs_zero] at hneg ⊢
          rw [mul_zero]
          exact mul_nonpos_of_nonneg_of_nonpos hlam hneg.le
      · exact hH' ⟨j, hj⟩
    · by_cases ha : (D a).comp T = 0
      · have h0 : ∀ x, D a (T x) = 0 := fun x => DFunLike.congr_fun ha x
        have hn : coordinateNorm (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 :=
          le_antisymm (coordinateNorm_le fun i => by simp) (norm_nonneg _)
        refine ⟨fun _ => ?_, fun hneg => ⟨?_, ?_⟩⟩
        · simp [T₂, h0]
        · simp [T₂, h0, hn]
        · rw [h0, hn] at hneg ⊢
          rw [mul_zero]
          exact mul_nonpos_of_nonneg_of_nonpos hlam hneg.le
      · exact hD' ⟨a, ha⟩
  set S₁ : Set W := Subtype.val ⁻¹' S
  have hS₁ : IsCompact S₁ :=
    (Submodule.closed_of_finiteDimensional _).isClosedEmbedding_subtypeVal.isCompact_preimage hS
  have hfst : ∀ x y, T (x, y) - R (T (x, y)) = (x : Z) := fun x y => by
    rw [hRT, hT, add_sub_cancel_right]
  choose! M hM0 hM using fun i (hi : i ∈ L) => (hflat i hi).bound C₂
  have := (List.finite_toSet L).countable.to_subtype
  have key : ∀ L'' : List {i // i ∈ L}, ∀ᵐ x ∂μ₁, x.1 ∈ S → ∀ (m : ℕ) (c : Fin m → W),
      Integrable (fun y => factorValue (L''.map Subtype.val) q flat
        (Fin.append (fun l => (c l).1) fun j => (b₁ j).1) 1 (x.1 + y.1)) ν₁ := fun L'' => by
    set L' := L''.map Subtype.val
    have hL' : ∀ i ∈ L', i ∈ L := fun i hi => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      exact j.2
    set R₀ := (L'.map fun i => |M i|).sum
    have hR₀ : ∀ i ∈ L', M i ≤ R₀ := fun i hi => (le_abs_self _).trans
      (List.single_le_sum (fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact abs_nonneg _) _ (List.mem_map.2 ⟨i, hi, rfl⟩))
    have h := hC S₁ hS₁ L' q (fun p i => (flat i p.2 (T p.1)).compContinuousLinearMap T₂) R₀
      (List.sum_nonneg fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact abs_nonneg _)
      (fun x hx y hy σ hσ i hi u hu => ?_) (fun x hx y c σ hc hσ i hi u => ?_)
      fun i hi u => ((((hflat i (hL' i hi)).measurable (T₂ ∘ u)).comp
        T.continuous.measurable).aestronglyMeasurable)
    · filter_upwards [(ae_restrict_iff' hS₁.measurableSet).1 h] with x hx hxS m c
      refine (hx hxS m c).congr (Eventually.of_forall fun y => ?_)
      show wedgeValue _ _ = _
      rw [show (L'.map fun i => (⟨q i, (flat i 1 (T (x, y))).compContinuousLinearMap T₂⟩ :
          HomForm ((W × Y) × ℝ))) = (L'.map fun i => (⟨q i, flat i 1 (T (x, y))⟩ :
          HomForm (Z × ℝ))).map (fun m : HomForm (Z × ℝ) => m.comp T₂) by
        rw [List.map_map (l := L')]; rfl, wedgeValue_map_comp]
      refine congrArg (wedgeValue _) (funext fun l => ?_)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp [T₂, T]
    · refine ((hM i (hL' i hi)) (T (x, y)) (by rw [hfst]; exact hx) ?_ σ hσ _ fun j =>
        htame hσ.1.le (hu j)).trans (hR₀ i hi)
      rw [hRT]
      exact mem_closedBall_zero_iff.1 hy
    · have h1 := DFunLike.congr_fun ((hflat i (hL' i hi)).homogeneous c hc (T (x, y))
        (by rw [hfst]; exact hx) σ hσ) (T₂ ∘ u)
      have hscale : ∀ (a : W) (y : Y), radiusScale R c (T (a, y)) = T (a, c • y) := fun a y => by
        rw [radiusScale_apply, hfst, hRT, hT, Submodule.coe_smul]
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hscale] at h1
      refine Eq.trans ?_ h1
      show flat i (c * σ) (T (x, c • y)) _ = flat i (c * σ) (T (x, c • y)) _
      refine congrArg _ (funext fun l => Prod.ext ?_ ?_)
      · exact (hscale (u l).1.1 (u l).1.2).symm
      · simp [scaleVelocity, T₂]
  filter_upwards [ae_all_iff.2 key] with x hx hxS L' hL'
  have h := hx (L'.attach.map fun i => ⟨i.1, hL' i.1 i.2⟩) hxS
  rwa [List.map_map, show (Subtype.val ∘ fun i : {i // i ∈ L'} => (⟨i.1, hL' i.1 i.2⟩ :
    {i // i ∈ L})) = Subtype.val from rfl, List.attach_map_subtype_val] at h

end QuantisationTheory.BVBFV.ClusterLimit

end
