/-
Spectral flows of operators with a large part that anticommutes with the rest.
-/
import Canon.Lemmas.SpectralFlow.AffineFamily

/-!
# Stretched families

Let `P + t • B` and `K + t • L` be orthogonal on every vector, as are two anticommuting symmetric
operators. Then `ε⁻¹ • (P + t • B) + (K + t • L)` has for `ε ≤ 1` at least the lower bound it has at
`ε = 1`, so for small `ε` a bounded correction `ε • R` changes nothing: without common kernels there
is no flow, and a crossing of one common kernel is counted by the signs of `B` on it.

## Main results

* `SpectralFlow.exists_pos_isSpectralFlow_stretched_zero`: no common kernel, no flow.
* `SpectralFlow.exists_pos_isSpectralFlow_stretched_crossing`: a crossing of one common kernel.
-/

open Module Filter Topology AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A spectral flow passes to a family whose eigenspaces are the images under an injective linear
map. -/
theorem IsSpectralFlow.map_of_eigenspace_eq (c : S →ₗ[ℝ] V) (hc : Function.Injective c)
    {D : ℝ → (V →ₗ.[ℝ] V)} {T : ℝ → (S →ₗ.[ℝ] S)}
    (h : ∀ t μ, eigenspace (D t) μ = (eigenspace (T t) μ).map c) {α β : ℝ} {n : ℤ}
    (hn : IsSpectralFlow T α β n) : IsSpectralFlow D α β n := by
  obtain ⟨k, t, a, h0, hk, hgap, hsum⟩ := hn.isPartitionCount
  refine IsPartitionCount.isSpectralFlow ⟨k, t, a, h0, hk, fun i hi => ⟨(hgap i hi).1,
    (hgap i hi).2.of_eigenspace_eq_map c hc fun s _ μ _ => h s μ⟩, ?_⟩
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [eigenCount_eq_of_forall_eigenspace c hc fun μ _ => h (t (i + 1)) μ,
      eigenCount_eq_of_forall_eigenspace c hc fun μ _ => h (t i) μ]

/-- The operator `ε⁻¹ (P + t B) + (K + t L) + s ε R`. -/
def stretched (P B K L R : End ℝ S) (ε t s : ℝ) : End ℝ S :=
  ε⁻¹ • (P + t • B) + (K + t • L) + (s * ε) • R

variable {P B K L R : End ℝ S}

/-- Stretching does not lower the norm where the two parts are orthogonal. -/
theorem norm_stretched_one_le {t ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {v : S}
    (h : ⟪(P + t • B) v, (K + t • L) v⟫ = 0) :
    ‖stretched P B K L R 1 t 0 v‖ ≤ ‖stretched P B K L R ε t 0 v‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  simp only [stretched, inv_one, one_smul, zero_mul, zero_smul, add_zero]
  have e1 : ‖((P + t • B) + (K + t • L)) v‖ ^ 2 =
      ‖(P + t • B) v‖ ^ 2 + ‖(K + t • L) v‖ ^ 2 := by
    rw [LinearMap.add_apply, norm_add_sq_real, h]
    ring
  have e2 : ‖(ε⁻¹ • (P + t • B) + (K + t • L)) v‖ ^ 2 =
      ε⁻¹ ^ 2 * ‖(P + t • B) v‖ ^ 2 + ‖(K + t • L) v‖ ^ 2 := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, norm_add_sq_real, real_inner_smul_left, h,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  rw [e1, e2]
  have h1 : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε1
  nlinarith [sq_nonneg ‖(P + t • B) v‖, mul_le_mul h1 h1 zero_le_one (by positivity)]

/-- The kernel of a stretched operator without correction is the common kernel. -/
theorem eq_zero_and_eq_zero_of_stretched {t ε : ℝ} (hε : 0 < ε) {v : S}
    (h : ⟪(P + t • B) v, (K + t • L) v⟫ = 0) (h0 : stretched P B K L R ε t 0 v = 0) :
    (P + t • B) v = 0 ∧ (K + t • L) v = 0 := by
  simp only [stretched, zero_mul, zero_smul, add_zero, LinearMap.add_apply (ε⁻¹ • (P + t • B)),
    LinearMap.smul_apply] at h0
  have e : ⟪ε⁻¹ • (P + t • B) v + (K + t • L) v, (K + t • L) v⟫ = 0 := by
    rw [h0, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left, h, mul_zero, zero_add, inner_self_eq_zero] at e
  rw [e, add_zero, smul_eq_zero] at h0
  exact ⟨h0.resolve_left (inv_ne_zero hε.ne'), e⟩

/-- Over a compact interval without common kernels the stretched operators stay injective for
small `ε`, with any correction up to the full one. -/
theorem exists_pos_stretched_injective {α β C : ℝ}
    (hBL : ∀ v, ‖(B + L) v‖ ≤ C * ‖v‖) (hR : ∀ v, ‖R v‖ ≤ C * ‖v‖)
    (hreg : ∀ t ∈ Set.Icc α β, RegularOperator (stretched P B K L R 1 t 0))
    (horth : ∀ t ∈ Set.Icc α β, ∀ v, ⟪(P + t • B) v, (K + t • L) v⟫ = 0)
    (hker : ∀ t ∈ Set.Icc α β, ∀ v, (P + t • B) v = 0 → (K + t • L) v = 0 → v = 0) :
    ∃ ε₀, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc 0 ε₀, ∀ t ∈ Set.Icc α β, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v,
      stretched P B K L R ε t s v = 0 → v = 0 := by
  have key : ∀ t ∈ Set.Icc α β, ∃ m, 0 < m ∧ ∀ᶠ u in 𝓝[Set.Icc α β] t,
      ∀ v, m * ‖v‖ ≤ ‖stretched P B K L R 1 u 0 v‖ := by
    intro t ht
    obtain ⟨m, hm, hb⟩ := (hreg t ht).exists_pos_le_norm_sub <|
      (Submodule.eq_bot_iff _).mpr fun v hv => by
        rw [mem_eigenspace_toPMap_iff, zero_smul] at hv
        obtain ⟨h1, h2⟩ := eq_zero_and_eq_zero_of_stretched one_pos (horth t ht v) hv
        exact hker t ht v h1 h2
    refine ⟨m / 2, half_pos hm, ?_⟩
    have hev : ∀ᶠ u in 𝓝[Set.Icc α β] t, |u - t| * |C| < m / 2 := by
      refine ((Continuous.tendsto' ?_ _ _ ?_).mono_left nhdsWithin_le_nhds).eventually
        (eventually_lt_nhds (half_pos hm))
      · fun_prop
      · simp
    filter_upwards [hev] with u hu v
    have he : stretched P B K L R 1 u 0 v =
        stretched P B K L R 1 t 0 v + (u - t) • (B + L) v := by
      simp only [stretched, LinearMap.add_apply, LinearMap.smul_apply, inv_one, one_smul, zero_mul,
        zero_smul]
      module
    have h1 := hb v
    rw [zero_smul, sub_zero] at h1
    have h2 := norm_sub_le_norm_add (stretched P B K L R 1 t 0 v) ((u - t) • (B + L) v)
    rw [← he, norm_smul, Real.norm_eq_abs] at h2
    have h3 := mul_le_mul_of_nonneg_left
      ((hBL v).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg v)))
      (abs_nonneg (u - t))
    nlinarith [norm_nonneg v]
  choose m hm hev using key
  obtain ⟨N, hN⟩ := isCompact_Icc.elim_nhdsWithin_subcover'
    (fun t ht => {u | ∀ v, m t ht * ‖v‖ ≤ ‖stretched P B K L R 1 u 0 v‖}) hev
  obtain ⟨c, hc, hle⟩ : ∃ c, 0 < c ∧ ∀ i ∈ N, c ≤ m i.1 i.2 := by
    rcases N.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨i, -, hmin⟩ := N.exists_min_image (fun i => m i.1 i.2) h
      exact ⟨m i.1 i.2, hm _ _, hmin⟩
  refine ⟨min 1 (c / (2 * (|C| + 1))), lt_min one_pos (by positivity),
    fun ε hε t ht s hs v hv => ?_⟩
  obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp (hN ht)
  have h1 : c * ‖v‖ ≤ ‖stretched P B K L R ε t 0 v‖ :=
    ((mul_le_mul_of_nonneg_right (hle i hi) (norm_nonneg v)).trans (hti v)).trans
      (norm_stretched_one_le hε.1 (hε.2.trans (min_le_left _ _)) (horth t ht v))
  have he : stretched P B K L R ε t 0 v = -((s * ε) • R v) := by
    rw [eq_neg_iff_add_eq_zero, ← hv]
    simp [stretched]
  have hsε : |s * ε| * (|C| + 1) ≤ c / 2 := by
    have h2 := hε.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    rw [abs_mul, abs_of_nonneg hs.1, abs_of_pos hε.1]
    nlinarith [mul_le_mul_of_nonneg_right hs.2
      (show 0 ≤ ε * (|C| + 1) by nlinarith [hε.1, abs_nonneg C])]
  rw [he, norm_neg, norm_smul, Real.norm_eq_abs] at h1
  have h3 := mul_le_mul_of_nonneg_left
    ((hR v).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg v)))
    (abs_nonneg (s * ε))
  have h4 : ‖v‖ ≤ 0 := by
    by_contra h
    nlinarith [abs_nonneg (s * ε), mul_le_mul_of_nonneg_right hsε (norm_nonneg v)]
  exact norm_le_zero_iff.mp h4

variable (P B K L R) in
/-- The stretched operators of one `ε` as an affine family in the two parameters. -/
def stretchedFamily (ε C : ℝ) (hreg : ∀ t s, RegularOperator (stretched P B K L R ε t s))
    (hB : ∀ v, ‖B v‖ ≤ C * ‖v‖) (hL : ∀ v, ‖L v‖ ≤ C * ‖v‖) (hR : ∀ v, ‖R v‖ ≤ C * ‖v‖) :
    AffineFamily (ℝ × ℝ) S S where
  operator q := (stretched P B K L R ε q.1 q.2).toPMap ⊤
  model :=
    { toFun := fun q => stretched P B K L R ε q.1 q.2
      linear :=
        (LinearMap.fst ℝ ℝ ℝ).smulRight (ε⁻¹ • B + L) + (LinearMap.snd ℝ ℝ ℝ).smulRight (ε • R)
      map_vadd' := fun p v => by
        simp only [stretched, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, vadd_eq_add, Prod.fst_add, Prod.snd_add]
        module }
  embed := LinearMap.id
  embed_injective := Function.injective_id
  eigenspace_eq _ _ := (Submodule.map_id _).symm
  regular q := hreg q.1 q.2
  bounded x y := by
    refine ⟨|y.1 - x.1| * (|ε⁻¹| * C + C) + |(y.2 - x.2) * ε| * C, fun v => ?_⟩
    have he : stretched P B K L R ε y.1 y.2 v - stretched P B K L R ε x.1 x.2 v =
        (y.1 - x.1) • (ε⁻¹ • B v + L v) + ((y.2 - x.2) * ε) • R v := by
      simp only [stretched, LinearMap.add_apply, LinearMap.smul_apply]
      module
    change ‖stretched P B K L R ε y.1 y.2 v - stretched P B K L R ε x.1 x.2 v‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : ‖ε⁻¹ • B v + L v‖ ≤ |ε⁻¹| * (C * ‖v‖) + C * ‖v‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (hL v))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB v) (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (y.1 - x.1)),
      mul_le_mul_of_nonneg_left (hR v) (abs_nonneg ((y.2 - x.2) * ε))]

/-- **No common kernel, no flow.** Without common kernels on `[0, 1]` a family with the
eigenspaces of the stretched operators has no flow for small `ε`. -/
theorem exists_pos_isSpectralFlow_stretched_zero {C : ℝ}
    (hB : ∀ v, ‖B v‖ ≤ C * ‖v‖) (hL : ∀ v, ‖L v‖ ≤ C * ‖v‖) (hR : ∀ v, ‖R v‖ ≤ C * ‖v‖)
    (hreg : ∀ ε > 0, ∀ t s, RegularOperator (stretched P B K L R ε t s))
    (horth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, ⟪(P + t • B) v, (K + t • L) v⟫ = 0)
    (hker : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, (P + t • B) v = 0 → (K + t • L) v = 0 → v = 0) :
    ∃ ε₀, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc 0 ε₀, ∀ (D : ℝ → (V →ₗ.[ℝ] V)) (c : S →ₗ[ℝ] V),
      Function.Injective c →
      (∀ t μ, eigenspace (D t) μ =
        (eigenspace ((stretched P B K L R ε t 1).toPMap ⊤) μ).map c) →
      IsSpectralFlow D 0 1 0 := by
  obtain ⟨ε₀, hε₀, hinj⟩ := exists_pos_stretched_injective (C := 2 * |C|)
    (fun v => (norm_add_le _ _).trans (by
      nlinarith [hB v, hL v, mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg v)]))
    (fun v => (hR v).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C, abs_nonneg C])
      (norm_nonneg v)))
    (fun t _ => hreg 1 one_pos t 0) horth hker
  refine ⟨ε₀, hε₀, fun ε hε D c hc hD => ?_⟩
  let G := stretchedFamily P B K L R ε C (hreg ε hε.1) hB hL hR
  have hline : ∀ t : ℝ, lineMap ((0 : ℝ), (1 : ℝ)) (1, 1) t = (t, 1) := fun t => by
    ext <;> simp [lineMap_apply_module']
  have h0 : G.flow (0, 1) (1, 1) = 0 :=
    G.flow_eq_zero_of_injective fun t ht => (Submodule.eq_bot_iff _).mpr fun v hv => by
      rw [hline, mem_eigenspace_toPMap_iff, zero_smul] at hv
      exact hinj ε hε t ht 1 ⟨zero_le_one, le_rfl⟩ v hv
  refine IsSpectralFlow.map_of_eigenspace_eq c hc hD ?_
  rw [← h0]
  refine (G.isSpectralFlow_flow (0, 1) (1, 1)).congr_family fun t _ => ?_
  rw [AffineFamily.segment, hline]
  rfl

/-- **A crossing of one common kernel.** Let `K` and `P + t • B` have a common kernel for
`t ∈ [-1, 1]` only at `t = 0`, spanned by the subspaces on which `B` is `k` and `-k`. For small
`ε` a family with the eigenspaces of the stretched operators at `2 t - 1` has as flow over
`[0, 1]` the difference of their dimensions. -/
theorem exists_pos_isSpectralFlow_stretched_crossing {C : ℝ}
    (hB : ∀ v, ‖B v‖ ≤ C * ‖v‖) (hR : ∀ v, ‖R v‖ ≤ C * ‖v‖)
    (hreg : ∀ ε > 0, ∀ t s, RegularOperator (stretched P B K 0 R ε t s))
    (horth : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ v, ⟪(P + t • B) v, K v⟫ = 0)
    {U W : Submodule ℝ S} [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] {k : ℝ} (hk : 0 < k)
    (hU : ∀ v ∈ U, P v = 0 ∧ K v = 0 ∧ B v = k • v)
    (hW : ∀ v ∈ W, P v = 0 ∧ K v = 0 ∧ B v = -k • v)
    (hker : ∀ v, P v = 0 → K v = 0 → v ∈ U ⊔ W)
    (hne : ∀ t ∈ Set.Icc (-1 : ℝ) 1, t ≠ 0 → ∀ v, (P + t • B) v = 0 → K v = 0 → v = 0) :
    ∃ ε₀, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc 0 ε₀, ∀ (D : ℝ → (V →ₗ.[ℝ] V)) (c : S →ₗ[ℝ] V),
      Function.Injective c →
      (∀ t μ, eigenspace (D t) μ =
        (eigenspace ((stretched P B K 0 R ε (2 * t - 1) 1).toPMap ⊤) μ).map c) →
      IsSpectralFlow D 0 1 ((finrank ℝ U : ℤ) - finrank ℝ W) := by
  have hC : ∀ v : S, C * ‖v‖ ≤ |C| * ‖v‖ := fun v =>
    mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg v)
  have horth' : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ v,
      ⟪(P + t • B) v, (K + t • (0 : End ℝ S)) v⟫ = 0 := fun t ht v => by
    simpa using horth t ht v
  have hend : ∀ a : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → a ≠ 0 → ∃ ε₀, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc 0 ε₀,
      ∀ t ∈ Set.Icc a a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v,
        stretched P B K 0 R ε t s v = 0 → v = 0 := fun a ha ha0 =>
    exists_pos_stretched_injective (C := |C|)
      (fun v => by simpa using (hB v).trans (hC v)) (fun v => (hR v).trans (hC v))
      (fun t _ => hreg 1 one_pos t 0)
      (fun t ht v => horth' t (le_antisymm ht.2 ht.1 ▸ ha) v)
      (fun t ht v h1 h2 => hne t (le_antisymm ht.2 ht.1 ▸ ha) (le_antisymm ht.2 ht.1 ▸ ha0) v h1
        (by simpa using h2))
  obtain ⟨ε₁, hε₁, h₁⟩ := hend 1 (by norm_num) one_ne_zero
  obtain ⟨ε₂, hε₂, h₂⟩ := hend (-1) (by norm_num) (by norm_num)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε D c hc hD => ?_⟩
  let G := stretchedFamily P B K 0 R ε |C| (hreg ε hε.1) (fun v => (hB v).trans (hC v))
    (fun v => by simp [mul_nonneg (abs_nonneg C) (norm_nonneg v)]) (fun v => (hR v).trans (hC v))
  have hsum : ∀ a : ℝ × ℝ, G.model a = stretched P B K 0 R ε a.1 a.2 := fun a => rfl
  have hlin : G.model.linear ((1 : ℝ), (0 : ℝ)) = ε⁻¹ • B := by
    simp [G, stretchedFamily]
  have hmid : G.flow ((0, 0) - (1, 0)) ((0, 0) + (1, 0)) =
      (finrank ℝ U : ℤ) - finrank ℝ W := by
    refine G.flow_crossing (k := ε⁻¹ * k) (mul_pos (inv_pos.mpr hε.1) hk) (fun v hv => ?_)
      (fun v hv => ?_) (fun v hv => ?_) fun t ht ht0 v hv => ?_
    · obtain ⟨h1, h2, h3⟩ := hU v hv
      refine ⟨by simp [hsum, stretched, h1, h2], ?_⟩
      rw [hlin, LinearMap.smul_apply, h3, smul_smul]
    · obtain ⟨h1, h2, h3⟩ := hW v hv
      refine ⟨by simp [hsum, stretched, h1, h2], ?_⟩
      rw [hlin, LinearMap.smul_apply, h3, smul_smul, mul_neg]
    · obtain ⟨h1, h2⟩ := eq_zero_and_eq_zero_of_stretched hε.1
        (horth' 0 (by norm_num) v) (show stretched P B K 0 R ε 0 0 v = 0 from hv)
      exact hker v (by simpa using h1) (by simpa using h2)
    · have he : ((0 : ℝ), (0 : ℝ)) + t • ((1 : ℝ), (0 : ℝ)) = (t, 0) := by simp
      rw [he, hsum] at hv
      obtain ⟨h1, h2⟩ := eq_zero_and_eq_zero_of_stretched hε.1 (horth' t ht v) hv
      exact hne t ht ht0 v h1 (by simpa using h2)
  have hside : ∀ a : ℝ, (a = 1 ∨ a = -1) → G.flow (a, 0) (a, 1) = 0 := fun a ha =>
    G.flow_eq_zero_of_injective fun t ht => (Submodule.eq_bot_iff _).mpr fun v hv => by
      have hl : lineMap (a, (0 : ℝ)) (a, (1 : ℝ)) t = (a, t) := by
        ext <;> simp [lineMap_apply_module']
      rw [hl, mem_eigenspace_toPMap_iff, zero_smul] at hv
      rcases ha with rfl | rfl
      · exact h₁ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ 1 (by simp) t ht v hv
      · exact h₂ ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ (-1) (by simp) t ht v hv
  simp only [Prod.mk_sub_mk, Prod.mk_add_mk, zero_sub, zero_add, neg_zero] at hmid
  have htop : G.flow (-1, 1) (1, 1) = (finrank ℝ U : ℤ) - finrank ℝ W := by
    have e1 := G.flow_add_flow (-1, 0) (-1, 1) (1, 1)
    have e2 := G.flow_add_flow (-1, 0) (1, 0) (1, 1)
    rw [hside (-1) (Or.inr rfl)] at e1
    rw [hside 1 (Or.inl rfl), hmid] at e2
    linarith
  refine IsSpectralFlow.map_of_eigenspace_eq c hc hD ?_
  rw [← htop]
  refine (G.isSpectralFlow_flow (-1, 1) (1, 1)).congr_family fun t _ => ?_
  have hl : lineMap ((-1 : ℝ), (1 : ℝ)) (1, 1) t = (2 * t - 1, 1) := by
    ext
    · simp [lineMap_apply_module']; ring
    · simp [lineMap_apply_module']
  rw [AffineFamily.segment, hl]
  rfl

end SpectralFlow
