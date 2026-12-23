/-
Deformations of finite families of functions in local parametrisations.
-/
import Canon.Lemmas.Manifold.Largest.Growth
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Deformations of finite families of functions in local parametrisations

Growth along a vector, independence of the largest functions, deformations and exchanges are defined
with the preferred charts of a manifold.  They may be checked in any local parametrisation.

## Main results

* `Manifold.exists_growsAt_of_comp`: growth of Lipschitz functions.
* `Manifold.isIndependentAt_of_comp`: independence of the largest functions.
* `Manifold.AreJoined.of_comp`: families joined by deformations and exchanges.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff NNReal

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}

/-- Functions which are Lipschitz near a point stay so when a strictly differentiable map goes
first. -/
theorem exists_lipschitzOnWith_of_eventuallyEq {G : Type*} [PseudoEMetricSpace G] {F F' : E → G}
    {k : E → E} {B : E →L[ℝ] E} (hk : HasStrictFDerivAt k B z)
    (hF : ∃ C, ∃ s ∈ 𝓝 (k z), LipschitzOnWith C F s) (h : F' =ᶠ[𝓝 z] F ∘ k) :
    ∃ C, ∃ s ∈ 𝓝 z, LipschitzOnWith C F' s := by
  obtain ⟨C, s, hs, hC⟩ := hF
  obtain ⟨D, t, ht, hD⟩ := hk.exists_lipschitzOnWith
  refine ⟨C * D, _, inter_mem (inter_mem ht (hk.continuousAt hs)) h, fun x hx y hy => ?_⟩
  rw [hx.2, hy.2]
  exact (hC.comp (hD.mono inter_subset_left) inter_subset_right) hx.1 hy.1

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : ℕ} {g : E → M}

theorem IsLipschitzAt.add {G : Type*} [SeminormedAddCommGroup G] {F F' : M → G} {x : M}
    (h : IsLipschitzAt I F x) (h' : IsLipschitzAt I F' x) : IsLipschitzAt I (F + F') x := by
  obtain ⟨C, s, hs, hC⟩ := h
  obtain ⟨C', s', hs', hC'⟩ := h'
  exact ⟨C + C', s ∩ s', inter_mem hs hs',
    (hC.mono inter_subset_left).add (hC'.mono inter_subset_right)⟩

theorem _root_.LipschitzWith.isLipschitzAt_comp {G G' : Type*} [PseudoEMetricSpace G]
    [PseudoEMetricSpace G'] {F : M → G} {L : G → G'} {C : ℝ≥0} {x : M} (hL : LipschitzWith C L)
    (h : IsLipschitzAt I F x) : IsLipschitzAt I (L ∘ F) x := by
  obtain ⟨D, s, hs, hD⟩ := h
  exact ⟨C * D, s, hs, hL.comp_lipschitzOnWith hD⟩

theorem eventually_symm_apply_eq (hg : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ g z) :
    ∀ᶠ p in 𝓝 z, (extChartAt I (g z)).symm (extChartAt I (g z) (g p)) = g p :=
  (hg.contMDiffAt.continuousAt.eventually (extChartAt_source_mem_nhds _)).mono fun _ hp =>
    (extChartAt I (g z)).left_inv hp

variable [FiniteDimensional ℝ E]

theorem exists_hasStrictFDerivAt (hg : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ g z) :
    ∃ (A : E ≃L[ℝ] E) (k : E → E),
      HasStrictFDerivAt (extChartAt I (g z) ∘ g) (A : E →L[ℝ] E) z ∧
      HasStrictFDerivAt k (A.symm : E →L[ℝ] E) (extChartAt I (g z) (g z)) ∧
      k (extChartAt I (g z) (g z)) = z ∧
      ∀ᶠ q in 𝓝 (extChartAt I (g z) (g z)), (extChartAt I (g z)).symm q = g (k q) := by
  have h := (contMDiffAt_iff_target.1 hg.contMDiffAt).2.contDiffAt.hasStrictFDerivAt (by simp)
  have e : mfderiv 𝓘(ℝ, E) I g z = fderiv ℝ (extChartAt I (g z) ∘ g) z := by
    rw [(hg.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, CompTriple.comp_eq, modelWithCornersSelf_coe, range_id, id_eq,
      fderivWithin_univ]
    rfl
  obtain ⟨A, hA⟩ : ∃ A : E ≃L[ℝ] E, (A : E →L[ℝ] E) = fderiv ℝ (extChartAt I (g z) ∘ g) z :=
    ⟨hg.mfderivToContinuousLinearEquiv (by simp), e⟩
  rw [← hA] at h
  refine ⟨A, h.localInverse _ _ _, h, h.to_localInverse, h.localInverse_apply_image, ?_⟩
  filter_upwards [h.eventually_right_inverse,
    h.localInverse_tendsto.eventually (eventually_symm_apply_eq hg)] with q hq hq'
  exact (congrArg _ hq.symm).trans hq'

/-- A function which is Lipschitz near a point is Lipschitz in each local parametrisation. -/
theorem isLipschitzAt_comp_iff {G : Type*} [PseudoEMetricSpace G] {F : M → G}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ g z) :
    IsLipschitzAt 𝓘(ℝ, E) (F ∘ g) z ↔ IsLipschitzAt I F (g z) := by
  obtain ⟨A, k, hA, hk, hkz, hgk⟩ := exists_hasStrictFDerivAt hg
  refine ⟨fun h => ?_, fun h => exists_lipschitzOnWith_of_eventuallyEq hA h ?_⟩
  · exact exists_lipschitzOnWith_of_eventuallyEq hk (by rw [hkz]; exact h)
      (hgk.mono fun q => congrArg F)
  · exact (eventually_symm_apply_eq hg).mono fun p hp => congrArg F hp.symm

/-- A Lipschitz function which grows along a vector in a local parametrisation grows along a vector
in the chart. -/
theorem exists_growsAt_of_comp {f : M → ℝ} (hg : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ g z)
    (hf : IsLipschitzAt I f (g z)) {u : E} (h : GrowsAt 𝓘(ℝ, E) (f ∘ g) z u) :
    ∃ u', GrowsAt I f (g z) u' := by
  obtain ⟨A, k, hA, hk, hkz, hgk⟩ := exists_hasStrictFDerivAt hg
  obtain ⟨κ, hκ, h⟩ := h
  obtain ⟨C, s, hs, hC⟩ := (isLipschitzAt_comp_iff hg).2 hf
  have h' : ∀ᶠ q : E × ℝ in 𝓝 (k (extChartAt I (g z) (g z))) ×ˢ 𝓝[>] 0,
      κ * q.2 ≤ (f ∘ g) (q.1 + q.2 • A.symm (A u)) - (f ∘ g) q.1 := by
    rw [hkz, A.symm_apply_apply]
    exact h
  have := eventually_le_sub_comp (p₀ := (0 : ℝ)) (Φ := fun p : ℝ × E => k p.2)
    (A := (A.symm : E →L[ℝ] E).comp (.snd ℝ ℝ E)) h' (half_lt_self hκ)
    (hk.comp ((0 : ℝ), extChartAt I (g z) (g z)) hasStrictFDerivAt_snd) (by rw [hkz]; exact hs) hC
  refine ⟨A u, κ / 2, half_pos hκ, ?_⟩
  filter_upwards [this.curry.self_of_nhds, (tendsto_add_smul _ _).eventually hgk,
    tendsto_fst.eventually hgk] with p hp h1 h2
  rwa [h1, h2]

/-- Independence may be checked in a local parametrisation. -/
theorem isIndependentAt_of_comp {F : M → Fin N → ℝ} {Ψ : E → Fin N → ℝ} {d : ℝ} (hd : 0 < d)
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ g z) (hΨ : IsLipschitzAt 𝓘(ℝ, E) Ψ z)
    (h : IsIndependentAt 𝓘(ℝ, E) Ψ z) (hF : F ∘ g =ᶠ[𝓝 z] d • Ψ) : IsIndependentAt I F (g z) := by
  intro c hc hc0 hl
  have hz : F (g z) = d • Ψ z := hF.eq_of_nhds
  obtain ⟨u, hu⟩ := h c hc hc0 fun i hi j => by
    have := hl i hi j
    rw [hz] at this
    exact le_of_mul_le_mul_left this hd
  have he : (fun y => d * ∑ i, c i * Ψ y i) =ᶠ[𝓝 z] (fun y => ∑ i, c i * F y i) ∘ g := by
    filter_upwards [hF] with y hy
    simp only [comp_apply] at hy ⊢
    simp [hy, Finset.mul_sum, mul_left_comm]
  refine exists_growsAt_of_comp hg ((isLipschitzAt_comp_iff hg).1 ?_) ((hu.const_mul hd).congr he)
  refine ((∑ i, (d * c i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ)
    i).lipschitz.isLipschitzAt_comp hΨ).congr (.trans (.of_eq ?_) he)
  ext y
  simp [Finset.mul_sum, mul_assoc]

variable {V : Set E} {Φ Φ' : E → Fin N → ℝ} {F F' : M → Fin N → ℝ} {d : ℝ} {U : Set M}

theorem IsDeformation.of_comp (hV : IsOpen V)
    (hg : ∀ z ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ g z) (h : IsDeformation 𝓘(ℝ, E) V Φ Φ')
    (hd : 0 < d) (hF : ∀ z ∈ V, F (g z) = d • Φ z) (hF' : ∀ z ∈ V, F' (g z) = d • Φ' z)
    (heq : ∀ y ∉ g '' V, F' y = F y) (hU : g '' V ⊆ U) : IsDeformation I U F F' := by
  obtain ⟨K, hK, hKc, hΦ, h⟩ := h
  refine ⟨g '' K, (image_mono hK).trans hU, hKc.image_of_continuousOn fun z hz =>
    (hg z (hK hz)).contMDiffAt.continuousAt.continuousWithinAt, fun y hy => ?_, ?_⟩
  · by_cases hy' : y ∈ g '' V
    · obtain ⟨z, hz, rfl⟩ := hy'
      rw [hF z hz, hF' z hz, hΦ z fun hz' => hy (mem_image_of_mem g hz')]
    · exact heq y hy'
  · rintro _ ⟨z, hz, rfl⟩
    have hg' := hg z (hK hz)
    obtain ⟨h1, h2, h3⟩ := h z hz
    have e1 : F ∘ g =ᶠ[𝓝 z] d • Φ := by
      filter_upwards [hV.mem_nhds (hK hz)] with z hz using hF z hz
    have e2 : F' ∘ g =ᶠ[𝓝 z] d • Φ' := by
      filter_upwards [hV.mem_nhds (hK hz)] with z hz using hF' z hz
    refine ⟨(isLipschitzAt_comp_iff hg').1
        (((lipschitzWith_smul d).isLipschitzAt_comp h1).congr e1.symm),
      (isLipschitzAt_comp_iff hg').1 (((lipschitzWith_smul d).isLipschitzAt_comp h2).congr e2.symm),
      fun s hs => isIndependentAt_of_comp hd hg' ?_ (h3 s hs) ?_⟩
    · exact ((lipschitzWith_smul (1 - s)).isLipschitzAt_comp h1).add
        ((lipschitzWith_smul s).isLipschitzAt_comp h2)
    · filter_upwards [e1, e2] with y h1 h2
      simp only [comp_apply, Pi.smul_apply, Pi.add_apply] at h1 h2 ⊢
      rw [h1, h2, smul_add, smul_comm d, smul_comm d]

theorem extend_domRestrict_apply {α β γ : Type*} {g : α → β} {V : Set α} (h : InjOn g V)
    (Ψ : α → γ) (e : β → γ) {z : α} (hz : z ∈ V) :
    extend (V.domRestrict g) (V.domRestrict Ψ) e (g z) = Ψ z :=
  h.injective.extend_apply (V.domRestrict Ψ) e ⟨z, hz⟩

theorem IsExchange.of_comp [T2Space M] (hV : IsOpen V)
    (hg : ∀ z ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ g z) (hgi : InjOn g V)
    (h : IsExchange 𝓘(ℝ, E) V Φ Φ') (hd : 0 < d) (hF : ∀ z ∈ V, F (g z) = d • Φ z)
    (hF' : ∀ z ∈ V, F' (g z) = d • Φ' z) (heq : ∀ y ∉ g '' V, F' y = F y) (hU : g '' V ⊆ U) :
    IsExchange I U F F' := by
  obtain ⟨x, g₀, Q, c, a, χ, s₀, h⟩ := h
  have hx := h.mem
  have hnhds {z : E} (hz : z ∈ V) {P : M → Prop} (hP : ∀ᶠ y in 𝓝 z, P (g y)) :
      ∀ᶠ y in 𝓝 (g z), P y := by
    have h1 := (hg z hz).localInverse_eventuallyEq_right
    have h2 := (hg z hz).localInverse_contMDiffAt.continuousAt
    have h3 := (hg z hz).localInverse_left_inv (hg z hz).localInverse_mem_target
    rw [ContinuousAt, h3] at h2
    filter_upwards [h2.eventually hP, h1] with y hy hy'
    rwa [show g _ = y from hy'] at hy
  have hV' {z : E} (hz : z ∈ V) := hV.mem_nhds hz
  set χ' : M → ℝ := extend (V.domRestrict g) (V.domRestrict χ) 0 with hχ'
  set g' : M → E := extend (V.domRestrict g) (V.domRestrict g₀) 0 with hg'
  have hχ {z : E} (hz : z ∈ V) : χ' (g z) = χ z := extend_domRestrict_apply hgi χ 0 hz
  have hg₀ {z : E} (hz : z ∈ V) : g' (g z) = g₀ z := extend_domRestrict_apply hgi g₀ 0 hz
  have hχ0 {y : M} (hy : y ∉ g '' V) : χ' y = 0 :=
    extend_apply' _ _ _ fun ⟨z, hz⟩ => hy ⟨z, z.2, hz⟩
  have hc : IsCompact (g '' tsupport χ) := h.isCompact.image_of_continuousOn fun z hz =>
    (hg z (h.subset hz)).contMDiffAt.continuousAt.continuousWithinAt
  have hsupp : tsupport χ' ⊆ g '' tsupport χ := by
    refine closure_minimal (fun y hy => ?_) hc.isClosed
    by_cases hy' : y ∈ g '' V
    · obtain ⟨z, hz, rfl⟩ := hy'
      refine mem_image_of_mem g (subset_tsupport _ ?_)
      rwa [mem_support, hχ hz] at hy
    · exact absurd (hχ0 hy') hy
  have e1 {z : E} (hz : z ∈ V) : F ∘ g =ᶠ[𝓝 z] d • Φ := by
    filter_upwards [hV' hz] with z hz using hF z hz
  exact ⟨g x, g', Q, d • c, d • a, χ', s₀,
    { mem := hU (mem_image_of_mem g hx)
      isLocalDiffeomorphAt := isLocalDiffeomorphAt_of_eventually_comp_eq (hg x hx)
        h.isLocalDiffeomorphAt (by filter_upwards [hV' hx] with z hz using hg₀ hz)
      card_eq := h.card_eq
      ne_zero_iff := fun i => by simpa [hd.ne'] using h.ne_zero_iff i
      sum_eq_zero := by simp [← Finset.mul_sum, h.sum_eq_zero]
      sum_smul_eq_zero := by
        have (i : Fin N) : (d • c) i • (d • a) i = (d * d) • c i • a i := by
          simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
          ring_nf
        rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.smul_sum, h.sum_smul_eq_zero,
          smul_zero]
      affineIndependent := fun i hi =>
        (h.affineIndependent i hi).smul (a := Units.mk0 d hd.ne')
      eventually_eq := hnhds hx (by
        filter_upwards [hV' hx, h.eventually_eq] with z hz h i hi
        rw [hF z hz, hF x hx, hg₀ hz, hg₀ hx]
        simp [h i hi, mul_add])
      contMDiff := contMDiff_of_tsupport fun y hy => by
        obtain ⟨z, hz, rfl⟩ := hsupp hy
        have hz' := h.subset hz
        refine (h.contMDiff.contMDiffAt.comp _
          (hg z hz').localInverse_contMDiffAt).congr_of_eventuallyEq (hnhds hz' ?_)
        filter_upwards [hV' hz', (hg z hz').localInverse_eventuallyEq_left] with w hw hw'
        rw [hχ hw, comp_apply]
        exact congrArg χ hw'.symm
      eventually_one := hnhds hx (by
        filter_upwards [hV' hx, h.eventually_one] with z hz h using (hχ hz).trans h)
      isCompact := hc.of_isClosed_subset (isClosed_tsupport _) hsupp
      subset := hsupp.trans ((image_mono h.subset).trans hU)
      eq_add := by
        funext y
        by_cases hy : y ∈ g '' V
        · obtain ⟨z, hz, rfl⟩ := hy
          rw [hF' z hz, hF z hz, hχ hz, h.eq_add, smul_add, smul_comm d]
        · rw [heq y hy, hχ0 hy, zero_smul, add_zero]
      mem_Ioo := h.mem_Ioo
      largest := fun i hi j => by
        have := mul_le_mul_of_nonneg_left (h.largest i hi j) hd.le
        rw [hF x hx]
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith
      lt_of_notMem := fun i hi j hj => by
        have := mul_lt_mul_of_pos_left (h.lt_of_notMem i hi j hj) hd
        rw [hF x hx]
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith
      isLipschitzAt := fun y hy => by
        obtain ⟨z, hz, rfl⟩ := hsupp hy
        exact (isLipschitzAt_comp_iff (hg z (h.subset hz))).1
          (((lipschitzWith_smul d).isLipschitzAt_comp (h.isLipschitzAt z hz)).congr
            (e1 (h.subset hz)).symm)
      isIndependentAt := fun y hy s hs hs' => by
        obtain ⟨z, hz, rfl⟩ := hsupp hy
        refine isIndependentAt_of_comp hd (hg z (h.subset hz)) ?_ (h.isIndependentAt z hz s hs
          (hs'.imp_left fun hz' e => hz' (congrArg g e))) ?_
        · refine (h.isLipschitzAt z hz).add ?_
          have : ContDiff ℝ 1 fun y => (s * χ y) • c :=
            ((contDiff_const.mul (h.contMDiff.contDiff.of_le (by simp))).smul contDiff_const)
          exact this.contDiffAt.exists_lipschitzOnWith
        · filter_upwards [hV' (h.subset hz)] with w hw
          simp only [comp_apply, Pi.smul_apply]
          rw [hF w hw, hχ hw, smul_add, smul_comm d] }⟩

theorem AreJoined.of_comp [T2Space M] (hV : IsOpen V)
    (hg : ∀ z ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ g z) (hgi : InjOn g V)
    (h : AreJoined 𝓘(ℝ, E) V Φ Φ') (hd : 0 < d) (hF : ∀ z ∈ V, F (g z) = d • Φ z)
    (hF' : ∀ z ∈ V, F' (g z) = d • Φ' z) (heq : ∀ y ∉ g '' V, F' y = F y) (hU : g '' V ⊆ U) :
    AreJoined I U F F' := by
  set ε : (E → Fin N → ℝ) → M → Fin N → ℝ :=
    fun Ψ => extend (V.domRestrict g) (V.domRestrict (d • Ψ)) F
  have hε (Ψ : E → Fin N → ℝ) (z : E) (hz : z ∈ V) : ε Ψ (g z) = d • Ψ z :=
    hgi.injective.extend_apply _ _ ⟨z, hz⟩
  have hε' (Ψ : E → Fin N → ℝ) (y : M) (hy : y ∉ g '' V) : ε Ψ y = F y :=
    extend_apply' _ _ _ fun ⟨z, hz⟩ => hy ⟨z, z.2, hz⟩
  have e : ε Φ = F := by
    funext y
    by_cases hy : y ∈ g '' V
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hε Φ z hz, hF z hz]
    · exact hε' Φ y hy
  have e' : ε Φ' = F' := by
    funext y
    by_cases hy : y ∈ g '' V
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hε Φ' z hz, hF' z hz]
    · rw [hε' Φ' y hy, heq y hy]
  rw [← e, ← e']
  clear hF hF' e e'
  induction h with
  | rel Ψ Ψ' h =>
    refine .rel _ _ (h.imp (fun h => ?_) fun h => ?_)
    · exact h.of_comp hV hg hd (hε Ψ) (hε Ψ') (fun y hy => by rw [hε' Ψ y hy, hε' Ψ' y hy]) hU
    · exact h.of_comp hV hg hgi hd (hε Ψ) (hε Ψ')
        (fun y hy => by rw [hε' Ψ y hy, hε' Ψ' y hy]) hU
  | refl Ψ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end Manifold
