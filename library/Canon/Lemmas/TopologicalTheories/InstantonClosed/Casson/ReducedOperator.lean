/-
Lemmas only: a finite determinant that detects the eigenvalues of an operator in a window.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.DetCrossing
import Canon.Lemmas.SpectralFlow.SpectralGap.Flow

/-!
# The reduced operator of a bordering

Let the self-adjoint operator `T - c j` be bordered by maps `U`, `V`, `N` of a finite-dimensional
space `W`, so that `(x, w) ↦ (T x - c j x + U w, V x + N w)` is invertible.  The reduced operator
on `W` takes `η` to the second component of the solution for `(0, η)`; where `T - c j` is
invertible it is the inverse of the Schur complement.  Its kernel is that of `T - c j`, and as `c`
moves along a window its determinant changes sign by the parity of the number of eigenvalues
passed.

## Main results

* `FarTopology.InstantonClosed.Casson.finrank_ker_reducedOperator`: the kernels agree.
* `FarTopology.InstantonClosed.Casson.det_reducedOperator_mul_pos`: the sign rule in a window.
-/

open Module Filter Topology Set SpectralFlow
open SpectralFlow.CompactResolvent (toPMap)
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {X 𝓗 W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The operator `T - c j` bordered by `U`, `V` and `N`. -/
def bordering (j T : X →L[ℝ] 𝓗) (U : W →L[ℝ] 𝓗) (V : X →L[ℝ] W) (N : W →L[ℝ] W) (c : ℝ) :
    X × W →L[ℝ] 𝓗 × W :=
  ((T - c • j) ∘L ContinuousLinearMap.fst ℝ X W + U ∘L ContinuousLinearMap.snd ℝ X W).prod
    (V ∘L ContinuousLinearMap.fst ℝ X W + N ∘L ContinuousLinearMap.snd ℝ X W)

/-- The second component of the solution of the bordered equation for `(0, η)`. -/
def reducedOperator (j T : X →L[ℝ] 𝓗) (U : W →L[ℝ] 𝓗) (V : X →L[ℝ] W) (N : W →L[ℝ] W)
    (c : ℝ) : W →L[ℝ] W :=
  ContinuousLinearMap.snd ℝ X W ∘L (bordering j T U V N c).inverse ∘L
    ContinuousLinearMap.inr ℝ 𝓗 W

variable {j T : X →L[ℝ] 𝓗} {U : W →L[ℝ] 𝓗} {V : X →L[ℝ] W} {N : W →L[ℝ] W} {c : ℝ}

/-- The value of the bordered operator. -/
theorem bordering_apply (x : X) (w : W) :
    bordering j T U V N c (x, w) = ((T - c • j) x + U w, V x + N w) :=
  rfl

/-- The value of the reduced operator. -/
theorem reducedOperator_apply (η : W) :
    reducedOperator j T U V N c η = ((bordering j T U V N c).inverse (0, η)).2 :=
  rfl

/-- The solution behind a value of the reduced operator. -/
theorem exists_bordering_apply_eq (hR : (bordering j T U V N c).IsInvertible) (η : W) :
    ∃ x, bordering j T U V N c (x, reducedOperator j T U V N c η) = (0, η) :=
  ⟨_, hR.self_apply_inverse (0, η)⟩

/-- A solution of the bordered equation for `(0, η)` gives the value of the reduced operator. -/
theorem reducedOperator_eq_of_bordering (hR : (bordering j T U V N c).IsInvertible) {x : X}
    {w η : W} (h : bordering j T U V N c (x, w) = (0, η)) : reducedOperator j T U V N c η = w := by
  rw [reducedOperator_apply, ← h, hR.inverse_apply_self]

/-- **The kernels agree.** -/
theorem finrank_ker_reducedOperator (hR : (bordering j T U V N c).IsInvertible) :
    finrank ℝ (LinearMap.ker (reducedOperator j T U V N c : W →ₗ[ℝ] W)) =
      finrank ℝ (LinearMap.ker ((T : X →ₗ[ℝ] 𝓗) - c • (j : X →ₗ[ℝ] 𝓗))) := by
  set f : LinearMap.ker ((T : X →ₗ[ℝ] 𝓗) - c • (j : X →ₗ[ℝ] 𝓗)) →ₗ[ℝ]
      LinearMap.ker (reducedOperator j T U V N c : W →ₗ[ℝ] W) :=
    ((V : X →ₗ[ℝ] W).comp (Submodule.subtype _)).codRestrict _ fun x => by
      have hx : (T - c • j) (x : X) = 0 := x.2
      exact reducedOperator_eq_of_bordering hR (x := x) (w := 0)
        (by simp [bordering_apply, hx]) with hf
  refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_,
    fun η => ?_⟩).finrank_eq.symm
  · have hx' : (T - c • j) (x : X) = 0 := x.2
    have hV : V (x : X) = 0 := congrArg Subtype.val hx
    have h := hR.injective (a₁ := ((x : X), (0 : W))) (a₂ := 0)
      (by simp [bordering_apply, hx', hV])
    exact congrArg Prod.fst h
  · obtain ⟨x, hx⟩ := exists_bordering_apply_eq hR (η : W)
    have h0 : reducedOperator j T U V N c η = 0 := η.2
    rw [h0, bordering_apply, map_zero, map_zero, add_zero, add_zero, Prod.mk_inj] at hx
    exact ⟨⟨x, hx.1⟩, Subtype.ext hx.2⟩

/-- The reduced operator is injective where the shifted operator is. -/
theorem det_reducedOperator_ne_zero [FiniteDimensional ℝ W]
    (hR : (bordering j T U V N c).IsInvertible) (hc : Function.Injective (T - c • j)) :
    (reducedOperator j T U V N c).det ≠ 0 := by
  refine fun h => LinearMap.det_eq_zero_iff_ker_ne_bot.1 h (LinearMap.ker_eq_bot'.2 fun η hη => ?_)
  obtain ⟨x, hx⟩ := exists_bordering_apply_eq hR η
  rw [show reducedOperator j T U V N c η = 0 from hη, bordering_apply, map_zero, map_zero,
    add_zero, add_zero, Prod.mk_inj] at hx
  rw [← hx.2, hc (hx.1.trans (map_zero _).symm), map_zero]

/-- The change of the reduced operator with the shift. -/
theorem reducedOperator_eq_add_smul {μ : ℝ} (hR : (bordering j T U V N c).IsInvertible)
    (hμ : (bordering j T U V N μ).IsInvertible) :
    reducedOperator j T U V N c = reducedOperator j T U V N μ + (c - μ) •
      (ContinuousLinearMap.snd ℝ X W ∘L (bordering j T U V N c).inverse ∘L
        ContinuousLinearMap.inl ℝ 𝓗 W ∘L j ∘L ContinuousLinearMap.fst ℝ X W ∘L
          (bordering j T U V N μ).inverse ∘L ContinuousLinearMap.inr ℝ 𝓗 W) := by
  refine ContinuousLinearMap.ext fun η => ?_
  obtain ⟨⟨x, w⟩, hp⟩ : ∃ p, (bordering j T U V N μ).inverse (0, η) = p := ⟨_, rfl⟩
  have h0 := hμ.self_apply_inverse ((0 : 𝓗), η)
  rw [hp, bordering_apply, Prod.mk_inj] at h0
  obtain ⟨h1, h2⟩ := h0
  have h : ((0 : 𝓗), η) = bordering j T U V N c (x, w) + (c - μ) • (j x, (0 : W)) := by
    rw [bordering_apply, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, h2]
    refine congrArg (·, η) ?_
    rw [← h1]
    simp only [sub_apply, smul_apply]
    module
  change ((bordering j T U V N c).inverse (0, η)).2 =
    ((bordering j T U V N μ).inverse (0, η)).2 + (c - μ) •
      ((bordering j T U V N c).inverse (j ((bordering j T U V N μ).inverse (0, η)).1, 0)).2
  rw [hp, h, map_add, map_smul, hR.inverse_apply_self]
  rfl

/-- **Transversality**: the change maps the kernel to a complement of the range. -/
theorem eq_zero_of_transversal (hj : Function.Injective j)
    (hsymm : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫) {μ : ℝ} (hμ : (bordering j T U V N μ).IsInvertible)
    {η η' : W} (hη : reducedOperator j T U V N μ η = 0)
    (hη' : (ContinuousLinearMap.snd ℝ X W ∘L (bordering j T U V N μ).inverse ∘L
        ContinuousLinearMap.inl ℝ 𝓗 W ∘L j ∘L ContinuousLinearMap.fst ℝ X W ∘L
          (bordering j T U V N μ).inverse ∘L ContinuousLinearMap.inr ℝ 𝓗 W) η =
      reducedOperator j T U V N μ η') : η = 0 := by
  obtain ⟨⟨x, w⟩, hp⟩ : ∃ p, (bordering j T U V N μ).inverse (0, η) = p := ⟨_, rfl⟩
  have h0 := hμ.self_apply_inverse ((0 : 𝓗), η)
  rw [reducedOperator_apply, hp] at hη
  obtain rfl : w = 0 := hη
  rw [hp, bordering_apply, map_zero, map_zero, add_zero, add_zero, Prod.mk_inj] at h0
  obtain ⟨hx, hVx⟩ := h0
  change ((bordering j T U V N μ).inverse
      (j ((bordering j T U V N μ).inverse (0, η)).1, 0)).2 =
    ((bordering j T U V N μ).inverse (0, η')).2 at hη'
  rw [hp, ← sub_eq_zero, ← Prod.snd_sub, ← map_sub, Prod.mk_sub_mk, sub_zero, zero_sub] at hη'
  obtain ⟨u, hu⟩ : ∃ u, (bordering j T U V N μ).inverse (j x, -η') = (u, 0) :=
    ⟨_, Prod.ext rfl hη'⟩
  have h3 := hμ.self_apply_inverse (j x, -η')
  rw [hu, bordering_apply, map_zero, map_zero, add_zero, add_zero, Prod.mk_inj] at h3
  have h4 : ⟪(T - μ • j) u, j x⟫ = ⟪j u, (T - μ • j) x⟫ := by
    simp only [sub_apply, smul_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hsymm]
  rw [h3.1, hx, inner_zero_right, inner_self_eq_zero] at h4
  rw [← hVx, hj (h4.trans (map_zero j).symm), map_zero]

/-- The bordered operator depends continuously on its entries and the shift. -/
theorem continuousWithinAt_bordering {Y : Type*} [TopologicalSpace Y] {T : Y → X →L[ℝ] 𝓗}
    {U : Y → W →L[ℝ] 𝓗} {V : Y → X →L[ℝ] W} {N : Y → W →L[ℝ] W} {c : Y → ℝ} {s : Set Y} {y : Y}
    (hT : ContinuousWithinAt T s y) (hU : ContinuousWithinAt U s y)
    (hV : ContinuousWithinAt V s y) (hN : ContinuousWithinAt N s y)
    (hc : ContinuousWithinAt c s y) :
    ContinuousWithinAt (fun y => bordering j (T y) (U y) (V y) (N y) (c y)) s y := by
  have hpair : Continuous fun p : (X × W →L[ℝ] 𝓗) × (X × W →L[ℝ] W) => p.1.prod p.2 :=
    (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := X × W) (F := 𝓗) (G := W) (S := ℝ)).continuous
  have h1 : Continuous fun p : (X →L[ℝ] 𝓗) × ℝ × (W →L[ℝ] 𝓗) =>
      (p.1 - p.2.1 • j) ∘L ContinuousLinearMap.fst ℝ X W +
        p.2.2 ∘L ContinuousLinearMap.snd ℝ X W :=
    ((continuous_fst.sub ((continuous_fst.comp continuous_snd).smul continuous_const)).clm_comp
      continuous_const).add ((continuous_snd.comp continuous_snd).clm_comp continuous_const)
  have h2 : Continuous fun p : (X →L[ℝ] W) × (W →L[ℝ] W) =>
      p.1 ∘L ContinuousLinearMap.fst ℝ X W + p.2 ∘L ContinuousLinearMap.snd ℝ X W :=
    (continuous_fst.clm_comp continuous_const).add (continuous_snd.clm_comp continuous_const)
  exact hpair.continuousAt.comp_continuousWithinAt
    ((h1.continuousAt.comp_continuousWithinAt (hT.prodMk (hc.prodMk hU))).prodMk
      (h2.continuousAt.comp_continuousWithinAt (hV.prodMk hN)))

/-- The reduced operators move continuously with the bordering. -/
theorem continuousWithinAt_reducedOperator [CompleteSpace X] [CompleteSpace W] {Y : Type*}
    [TopologicalSpace Y] {T : Y → X →L[ℝ] 𝓗} {U : Y → W →L[ℝ] 𝓗} {V : Y → X →L[ℝ] W}
    {N : Y → W →L[ℝ] W} {c : Y → ℝ} {s : Set Y} {y : Y}
    (hT : ContinuousWithinAt T s y) (hU : ContinuousWithinAt U s y)
    (hV : ContinuousWithinAt V s y) (hN : ContinuousWithinAt N s y)
    (hc : ContinuousWithinAt c s y)
    (hR : (bordering j (T y) (U y) (V y) (N y) (c y)).IsInvertible) :
    ContinuousWithinAt (fun y => reducedOperator j (T y) (U y) (V y) (N y) (c y)) s y := by
  have hout : Continuous fun P : 𝓗 × W →L[ℝ] X × W =>
      ContinuousLinearMap.snd ℝ X W ∘L P ∘L ContinuousLinearMap.inr ℝ 𝓗 W :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  exact hout.continuousAt.comp_continuousWithinAt
    ((hR.contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
      (f := fun y => bordering j (T y) (U y) (V y) (N y) (c y))
      (continuousWithinAt_bordering hT hU hV hN hc))

/-- Values of a continuous function without zero on an interval have one sign. -/
theorem mul_pos_of_continuousOn_ne_zero {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hf : ContinuousOn f (Icc x y)) (h0 : ∀ s ∈ Icc x y, f s ≠ 0) : 0 < f x * f y := by
  by_contra hle
  have h0x := h0 x (left_mem_Icc.2 hxy)
  have hmem : (0 : ℝ) ∈ uIcc (f x) (f y) := by
    rcases lt_or_gt_of_ne h0x with h | h
    · exact Icc_subset_uIcc ⟨h.le, by nlinarith [not_lt.1 hle]⟩
    · exact Icc_subset_uIcc' ⟨by nlinarith [not_lt.1 hle], h.le⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hxy]) hmem
  exact h0 s (by rwa [uIcc_of_le hxy] at hs) hs0

/-- A window splits at a number that is no eigenvalue. -/
theorem eigenCount_Icc_add [CompleteSpace X] [CompleteSpace 𝓗] {g x z y : ℝ}
    (h : GapResolvent j T g) (hx : -g < x) (hxz : x ≤ z) (hzy : z ≤ y) (hy : y < g)
    (hz : Function.Injective (T - z • j)) :
    eigenCount (toPMap j T) (Icc x y) =
      eigenCount (toPMap j T) (Icc x z) + eigenCount (toPMap j T) (Icc z y) := by
  have h1 := h.finiteDimensional_spectralSubspace hx (hzy.trans_lt hy)
  have h2 : spectralSubspace (toPMap j T) (Icc z y) = spectralSubspace (toPMap j T) (Ioc z y) :=
    spectralSubspace_eq_of_subset _ Ioc_subset_Icc_self fun μ hμ hμ' => by
      have hμz : μ = z := le_antisymm (not_lt.1 fun hlt => hμ' ⟨hlt, hμ.2⟩) hμ.1
      rw [hμz]
      exact (CompactResolvent.eigenspace_toPMap_eq_bot_iff h.injective).2 hz
  have h3 : FiniteDimensional ℝ (spectralSubspace (toPMap j T) (Ioc z y)) :=
    h2 ▸ h.finiteDimensional_spectralSubspace (hx.trans_le hxz) hy
  rw [← Icc_union_Ioc_eq_Icc hxz hzy, eigenCount_union (toPMap j T)
    (Set.disjoint_left.2 fun μ hμ hμ' => absurd hμ'.1 (not_lt.2 hμ.2))]
  congr 1
  exact (congrArg (fun U : Submodule ℝ 𝓗 => finrank ℝ U) h2).symm

variable [CompleteSpace X] [CompleteSpace 𝓗] [FiniteDimensional ℝ W]

/-- **The sign rule in a window**: between two shifts that are no eigenvalues the determinant of
the reduced operator changes sign by the parity of the number of eigenvalues between them. -/
theorem det_reducedOperator_mul_pos {g x y : ℝ} (h : GapResolvent j T g) (hx : -g < x)
    (hxy : x ≤ y) (hy : y < g) (hR : ∀ s ∈ Icc x y, (bordering j T U V N s).IsInvertible)
    (hinx : Function.Injective (T - x • j)) (hiny : Function.Injective (T - y • j)) :
    0 < (-1 : ℝ) ^ eigenCount (toPMap j T) (Icc x y) *
      ((reducedOperator j T U V N x).det * (reducedOperator j T U V N y).det) := by
  obtain ⟨m, hm⟩ : ∃ m, (h.finite_eigenvalues_Icc hx hy).toFinset.card ≤ m := ⟨_, le_rfl⟩
  induction m using Nat.strong_induction_on generalizing y with
  | _ m ih =>
  by_cases hE : ∀ s ∈ Icc x y, Function.Injective (T - s • j)
  · -- no eigenvalue
    have h0 : spectralSubspace (toPMap j T) (Icc x y) = ⊥ := le_bot_iff.1 (iSup₂_le fun μ hμ =>
      ((CompactResolvent.eigenspace_toPMap_eq_bot_iff h.injective).2 (hE μ hμ)).le)
    rw [eigenCount, h0, finrank_bot, pow_zero, one_mul]
    refine mul_pos_of_continuousOn_ne_zero hxy (fun s hs => ?_)
      fun s hs => det_reducedOperator_ne_zero (hR s hs) (hE s hs)
    exact ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_reducedOperator (c := fun s => s) continuousWithinAt_const
        continuousWithinAt_const continuousWithinAt_const continuousWithinAt_const
        continuousWithinAt_id (hR s hs))
  · push Not at hE
    obtain ⟨s₀, hs₀, hs₀'⟩ := hE
    set E := (h.finite_eigenvalues_Icc hx hy).toFinset with hEdef
    have hne : E.Nonempty := ⟨s₀, (Finite.mem_toFinset _).2 ⟨hs₀, hs₀'⟩⟩
    obtain ⟨μ, hmem, hmax⟩ : ∃ μ ∈ E, ∀ s ∈ E, s ≤ μ :=
      ⟨_, E.max'_mem hne, fun s => E.le_max' s⟩
    obtain ⟨hμ, hμ'⟩ := (Finite.mem_toFinset _).1 hmem
    have hxμ : x < μ := lt_of_le_of_ne hμ.1 fun e => hμ' (e ▸ hinx)
    have hμy : μ < y := lt_of_le_of_ne hμ.2 fun e => hμ' (e.symm ▸ hiny)
    -- no eigenvalue near `μ`
    have hnear : ∀ᶠ s in 𝓝 μ, s ∈ Icc x y ∧ (s ≠ μ → Function.Injective (T - s • j)) := by
      have h1 : Icc x y ∈ 𝓝 μ := Icc_mem_nhds hxμ hμy
      have h2 : ((E.erase μ : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 μ :=
        (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [h1, h2] with s hs hs'
      exact ⟨hs, fun hne => by_contra fun hn =>
        hs' (Finset.mem_erase.2 ⟨hne, (Finite.mem_toFinset _).2 ⟨hs, hn⟩⟩)⟩
    set C : ℝ → W →L[ℝ] W := fun s => ContinuousLinearMap.snd ℝ X W ∘L
      (bordering j T U V N s).inverse ∘L ContinuousLinearMap.inl ℝ 𝓗 W ∘L j ∘L
        ContinuousLinearMap.fst ℝ X W ∘L (bordering j T U V N μ).inverse ∘L
          ContinuousLinearMap.inr ℝ 𝓗 W with hCdef
    have hF : ∀ᶠ s in 𝓝 μ, reducedOperator j T U V N s =
        reducedOperator j T U V N μ + (s - μ) • C s :=
      hnear.mono fun s hs => reducedOperator_eq_add_smul (hR s hs.1) (hR μ hμ)
    have hC : ContinuousAt C μ := by
      have hout : Continuous fun P : 𝓗 × W →L[ℝ] X × W => ContinuousLinearMap.snd ℝ X W ∘L P ∘L
          ContinuousLinearMap.inl ℝ 𝓗 W ∘L j ∘L ContinuousLinearMap.fst ℝ X W ∘L
            (bordering j T U V N μ).inverse ∘L ContinuousLinearMap.inr ℝ 𝓗 W :=
        continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
      refine hout.continuousAt.comp (((hR μ hμ).contDiffAt_map_inverse (n := 0)).continuousAt.comp
        (f := fun s : ℝ => bordering j T U V N s) ?_)
      exact (continuousWithinAt_univ _ _).1 (continuousWithinAt_bordering (c := fun s => s)
        continuousWithinAt_const continuousWithinAt_const continuousWithinAt_const
        continuousWithinAt_const continuousWithinAt_id)
    have hcross := eventually_det_mul_det_pos hC
      (fun η η' => eq_zero_of_transversal h.injective h.symm (hR μ hμ)) hF
    have hboth : ∀ᶠ d : ℝ in 𝓝[>] 0, (∀ s, |s - μ| ≤ d → s ∈ Icc x y ∧
        (s ≠ μ → Function.Injective (T - s • j))) := by
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε)] with d hd s hs
      exact hball (by rw [Real.dist_eq]; exact hs.trans_lt hd)
    obtain ⟨d, ⟨hdcross, hdnear⟩, hd⟩ :=
      ((hcross.and hboth).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    replace hd : 0 < d := hd
    have hlo := hdnear (μ - d) (by simp [abs_of_pos hd])
    have hhi := hdnear (μ + d) (by simp [abs_of_pos hd])
    have hilo := hlo.2 (by linarith)
    have hihi := hhi.2 (by linarith)
    -- below
    have hylo : μ - d < g := by linarith
    have hlt : (h.finite_eigenvalues_Icc hx hylo).toFinset.card < m := by
      refine lt_of_lt_of_le (Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩) hm
      · obtain ⟨hs, hs'⟩ := (Finite.mem_toFinset _).1 hs
        exact (Finite.mem_toFinset _).2 ⟨⟨hs.1, by linarith [hs.2, hμ.2]⟩, hs'⟩
      · have := ((Finite.mem_toFinset _).1 (hsub hmem)).1.2
        linarith
    have p1 := ih _ hlt hlo.1.1 hylo (fun s hs => hR s ⟨hs.1, by linarith [hs.2, hμ.2]⟩) hilo le_rfl
    -- the crossing
    have p2 : 0 < (-1 : ℝ) ^ eigenCount (toPMap j T) (Icc (μ - d) (μ + d)) *
        ((reducedOperator j T U V N (μ - d)).det * (reducedOperator j T U V N (μ + d)).det) := by
      convert hdcross using 3
      unfold eigenCount
      rw [spectralSubspace_eq_of_subset (toPMap j T) (s := Icc μ μ)
          (Icc_subset_Icc (by linarith) (by linarith)) fun s hs hs' =>
            (CompactResolvent.eigenspace_toPMap_eq_bot_iff h.injective).2
              ((hdnear s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).2
                fun e => hs' (by simp [e])),
        spectralSubspace_Icc_self, CompactResolvent.eigenspace_toPMap h.injective,
        finrank_ker_reducedOperator (hR μ hμ)]
      exact (Submodule.equivMapOfInjective _ h.injective _).finrank_eq.symm
    -- above
    have hab : ∀ s ∈ Icc (μ + d) y, Function.Injective (T - s • j) := fun s hs => by
      by_contra hn
      have := hmax s ((Finite.mem_toFinset _).2 ⟨⟨by linarith [hs.1], hs.2⟩, hn⟩)
      linarith [hs.1]
    have p3 := mul_pos_of_continuousOn_ne_zero (f := fun s => (reducedOperator j T U V N s).det)
      hhi.1.2 (fun s hs => ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_reducedOperator (c := fun s => s) continuousWithinAt_const
          continuousWithinAt_const continuousWithinAt_const continuousWithinAt_const
          continuousWithinAt_id (hR s ⟨by linarith [hs.1], hs.2⟩)))
      fun s hs => det_reducedOperator_ne_zero (hR s ⟨by linarith [hs.1], hs.2⟩) (hab s hs)
    have c3 : eigenCount (toPMap j T) (Icc (μ + d) y) = 0 := by
      have h0 : spectralSubspace (toPMap j T) (Icc (μ + d) y) = ⊥ :=
        le_bot_iff.1 (iSup₂_le fun s hs =>
          ((CompactResolvent.eigenspace_toPMap_eq_bot_iff h.injective).2 (hab s hs)).le)
      rw [eigenCount, h0, finrank_bot]
    rw [eigenCount_Icc_add h hx hhi.1.1 hhi.1.2 hy hihi, c3, add_zero,
      eigenCount_Icc_add h hx hlo.1.1 (by linarith) (hhi.1.2.trans_lt hy) hilo, pow_add]
    set D₁ := (reducedOperator j T U V N (μ - d)).det
    set D₂ := (reducedOperator j T U V N (μ + d)).det
    refine pos_of_mul_pos_left ?_ (mul_self_nonneg (D₁ * D₂))
    have := mul_pos p1 (mul_pos p2 p3)
    linarith

end FarTopology.InstantonClosed.Casson
