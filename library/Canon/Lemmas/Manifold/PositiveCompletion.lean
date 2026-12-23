/-
Positive coordinates whose first two entries are given.
-/
import Canon.Lemmas.Manifold.PositiveCoordinates
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.UrysohnsLemma

/-!
# Completing two covector fields to positive coordinates

On an oriented 3-manifold two covector fields that are independent along a compact set are the
first two entries of positive coordinates near it.  Near each point a third entry exists, and the
determinant is linear in it, so a partition of unity adds them up.

## Main results

* `Manifold.exists_isPositiveCoordinates_of_pair`: the completion.
* `Manifold.exists_isPositiveCoordinates_of_isPreconnected`: invertible coordinates near a
  connected set are positive up to one sign.
-/

open Module Set Filter Bundle Matrix
open scoped Manifold Topology

noncomputable section

namespace Manifold

/-- A linear map of `ℝ³` that keeps the first two coordinates has as determinant the last
coordinate of the image of the last basis vector. -/
theorem det_pi_proj (η : (Fin 3 → ℝ) →L[ℝ] ℝ) :
    (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, η] :
      (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det = η (Pi.single 2 1) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply]

/-- Two independent linear forms on `ℝ³` have a third making the determinant positive. -/
theorem exists_det_pi_pos (a b : (Fin 3 → ℝ) →L[ℝ] ℝ)
    (h : Function.Surjective fun v => (a v, b v)) :
    ∃ η : (Fin 3 → ℝ) →L[ℝ] ℝ,
      0 < (ContinuousLinearMap.pi ![a, b, η] : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det := by
  set a' : Fin 3 → ℝ := fun i => a (Pi.single i 1) with ha'
  set b' : Fin 3 → ℝ := fun i => b (Pi.single i 1) with hb'
  set n : Fin 3 → ℝ := a' ⨯₃ b' with hn
  have hval : ∀ (g : (Fin 3 → ℝ) →L[ℝ] ℝ) v, g v = ∑ i, v i * g (Pi.single i 1) := fun g v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum]
  have hne : n ≠ 0 := by
    rw [hn, crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
    intro s t hst
    have key : ∀ v, s * a v + t * b v = 0 := fun v => by
      rw [hval a v, hval b v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : s * a' i + t * b' i = 0 := congrFun hst i
      linear_combination v i * hi
    obtain ⟨v₁, h₁⟩ := h (1, 0)
    obtain ⟨v₂, h₂⟩ := h (0, 1)
    simp only [Prod.mk.injEq] at h₁ h₂
    exact ⟨by simpa [h₁.1, h₁.2] using key v₁, by simpa [h₂.1, h₂.2] using key v₂⟩
  refine ⟨∑ i, n i • ContinuousLinearMap.proj i, ?_⟩
  have hpos : 0 < n 0 * n 0 + n 1 * n 1 + n 2 * n 2 := by
    by_contra hle
    exact hne (funext fun i => by
      refine mul_self_eq_zero.1 ?_
      match i with
      | 0 => nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1), mul_self_nonneg (n 2)]
      | 1 => nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1), mul_self_nonneg (n 2)]
      | 2 => nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1), mul_self_nonneg (n 2)])
  refine hpos.trans_eq ?_
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, Fin.sum_univ_three, hn, cross_apply, ha', hb']
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {hE : finrank ℝ E = 3} {o : Orientation I M} {U : Set M}
  {a b : ∀ q : M, TangentSpace I q →L[ℝ] ℝ}

/-- Near a point where two covector fields are independent a third completes them to positive
coordinates. -/
theorem exists_isPositiveCoordinates_local (hU : IsOpen U)
    (ha : ContinuousOn (fun p : TangentBundle I M => a p.1 p.2) (TotalSpace.proj ⁻¹' U))
    (hb : ContinuousOn (fun p : TangentBundle I M => b p.1 p.2) (TotalSpace.proj ⁻¹' U)) {q₀ : M}
    (hq₀ : q₀ ∈ U) (hind : Function.Surjective fun v => (a q₀ v, b q₀ v)) :
    ∃ (O : Set M) (η : ∀ q : M, TangentSpace I q →L[ℝ] ℝ), q₀ ∈ O ∧ O ⊆ U ∧
      ContinuousOn (fun p : TangentBundle I M => η p.1 p.2) (TotalSpace.proj ⁻¹' O) ∧
      IsPositiveCoordinates hE o O fun q => ContinuousLinearMap.pi ![a q, b q, η q] := by
  let e := trivializationAt E (TangentSpace I) q₀
  have heq₀ : q₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q₀
  let χ : E ≃L[ℝ] Fin 3 → ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let D : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ := fun q =>
    (χ : E →L[ℝ] Fin 3 → ℝ).comp (e.continuousLinearMapAt ℝ q)
  have hD : (D q₀).IsInvertible := ⟨(e.continuousLinearEquivAt ℝ q₀ heq₀).trans χ,
    ContinuousLinearMap.ext fun v => by
      simp [D, Trivialization.continuousLinearMapAt_apply,
        Trivialization.coe_linearMapAt_of_mem _ heq₀]⟩
  have hDc : ContinuousOn (fun p : TangentBundle I M => D p.1 p.2)
      (TotalSpace.proj ⁻¹' e.baseSet) := by
    refine (χ.continuous.comp_continuousOn (continuous_snd.comp_continuousOn
      (e.continuousOn.mono fun p hp => e.mem_source.2 hp))).congr fun p hp => ?_
    show χ (e.continuousLinearMapAt ℝ p.1 p.2) = χ (e p).2
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hp]
  obtain ⟨σ, hpos⟩ : ∃ σ : ℝ, IsPositiveCoordAt hE o q₀ (σ • D q₀) := by
    rcases isPositiveCoordAt_or_neg (hE := hE) (o := o) hD with h | h
    · exact ⟨1, by rwa [one_smul]⟩
    · refine ⟨-1, ?_⟩
      convert h using 1
      exact ContinuousLinearMap.ext fun v => by simp
  obtain ⟨P, hP, hPT⟩ := hpos
  obtain ⟨η₀, hη₀⟩ := exists_det_pi_pos ((a q₀).comp (P : (Fin 3 → ℝ) →L[ℝ] E))
    ((b q₀).comp (P : (Fin 3 → ℝ) →L[ℝ] E)) fun y => by
      obtain ⟨v, hv⟩ := hind y
      exact ⟨P.symm v, hv ▸ Prod.ext (congrArg (a q₀) (P.apply_symm_apply v))
        (congrArg (b q₀) (P.apply_symm_apply v))⟩
  let η : ∀ q : M, TangentSpace I q →L[ℝ] ℝ := fun q => η₀.comp (σ • D q)
  let T : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ := fun q =>
    ContinuousLinearMap.pi ![a q, b q, η q]
  have hηc : ContinuousOn (fun p : TangentBundle I M => η p.1 p.2)
      (TotalSpace.proj ⁻¹' e.baseSet) := η₀.continuous.comp_continuousOn (hDc.const_smul σ)
  have hS : IsOpen (U ∩ e.baseSet) := hU.inter e.open_baseSet
  have hTc : ContinuousOn (fun p : TangentBundle I M => T p.1 p.2)
      (TotalSpace.proj ⁻¹' (U ∩ e.baseSet)) := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    exacts [ha.mono (preimage_mono inter_subset_left), hb.mono (preimage_mono inter_subset_left),
      hηc.mono (preimage_mono inter_subset_right)]
  have hpos₀ : IsPositiveCoordAt hE o q₀ (σ • D q₀) := ⟨P, hP, hPT⟩
  have hT : IsPositiveCoordAt hE o q₀ (T q₀) := by
    refine hpos₀.of_det_pos (hη₀.trans_eq (congrArg ContinuousLinearMap.det ?_))
    refine ContinuousLinearMap.ext fun v => ?_
    have hinv : (σ • D q₀).inverse v = P v :=
      hpos₀.isInvertible.inverse_apply_eq.2 (hPT v).symm
    refine funext fun i => ?_
    show _ = T q₀ ((σ • D q₀).inverse v) i
    rw [hinv]
    fin_cases i
    · rfl
    · rfl
    · show η₀ v = η₀ ((σ • D q₀) (P v))
      rw [hPT v]
  obtain ⟨O, hO, hOo, hq₀O⟩ := mem_nhds_iff.1 (inter_mem (hS.mem_nhds ⟨hq₀, heq₀⟩)
    (eventually_isPositiveCoordAt_iff (hE := hE) (o := o) hS hTc ⟨hq₀, heq₀⟩ hT.isInvertible))
  refine ⟨O, η, hq₀O, fun q hq => (hO hq).1.1, hηc.mono (preimage_mono fun q hq => (hO hq).1.2),
    hOo, hTc.mono (preimage_mono fun q hq => (hO hq).1), fun q hq => (hO hq).2.2.2 hT⟩

/-- Near a connected set coordinates that are invertible along it are positive up to one sign. -/
theorem exists_isPositiveCoordinates_of_isPreconnected
    {D : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ} (hU : IsOpen U)
    (hD : ContinuousOn (fun p : TangentBundle I M => D p.1 p.2) (TotalSpace.proj ⁻¹' U)) {R : Set M}
    (hR : IsPreconnected R) (hRU : R ⊆ U) (hinv : ∀ q ∈ R, (D q).IsInvertible) :
    ∃ (V : Set M) (L : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ),
      R ⊆ V ∧ IsPositiveCoordinates hE o V L := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨∅, D, subset_rfl, isOpen_empty, ?_, fun q hq => absurd hq (notMem_empty q)⟩
    simp
  let P : ℝ → Set M := fun σ =>
    interior {q | q ∈ U ∧ IsPositiveCoordAt hE o q (σ • D q)}
  have key : ∀ σ : ℝ, ∀ q ∈ R, IsPositiveCoordAt hE o q (σ • D q) → q ∈ P σ := fun σ q hq h => by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hU.mem_nhds (hRU hq), eventually_isPositiveCoordAt_iff (hE := hE) (o := o) hU
      (L := fun q => σ • D q) (hD.const_smul σ) (hRU hq) h.isInvertible] with r hr hr'
    exact ⟨hr, hr'.2.2 h⟩
  have hcov : R ⊆ P 1 ∪ P (-1) := fun q hq => by
    rcases isPositiveCoordAt_or_neg (hE := hE) (o := o) (hinv q hq) with h | h
    · exact Or.inl (key 1 q hq (by rwa [one_smul]))
    · refine Or.inr (key (-1) q hq ?_)
      convert h using 1
      exact ContinuousLinearMap.ext fun v => by simp
  have hdisj : Disjoint (P 1) (P (-1)) := by
    refine disjoint_left.2 fun q h1 h2 => ?_
    have h := (interior_subset h1).2.det_comp_inverse_pos (interior_subset h2).2
    rw [show ((-1 : ℝ) • D q).comp ((1 : ℝ) • D q).inverse =
      -(ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) from ContinuousLinearMap.ext fun v => by
        obtain ⟨P', -, hP'⟩ := (interior_subset h1).2
        have := (interior_subset h1).2.isInvertible.inverse_apply_eq.2 (hP' v).symm
        have h3 := hP' v
        simp only [one_smul] at this h3
        simp [this, h3]] at h
    simp [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three] at h
    linarith
  have hsub : ∀ σ : ℝ, R ⊆ P σ → ∃ (V : Set M) (L : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ),
      R ⊆ V ∧ IsPositiveCoordinates hE o V L := fun σ h =>
    ⟨P σ, fun q => σ • D q, h, isOpen_interior,
      (hD.const_smul σ).mono (preimage_mono fun q hq => (interior_subset hq).1),
      fun q hq => (interior_subset hq).2⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hR _ _ isOpen_interior isOpen_interior hcov
    (by rw [hdisj.inter_eq, inter_empty]) with h | h
  · exact hsub 1 h
  · exact hsub (-1) h

variable [T2Space M] [CompactSpace M]

/-- **Completion to positive coordinates.**  Two covector fields that are independent along a
compact set are the first two entries of positive coordinates near it. -/
theorem exists_isPositiveCoordinates_of_pair (hU : IsOpen U) {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ U)
    (ha : ContinuousOn (fun p : TangentBundle I M => a p.1 p.2) (TotalSpace.proj ⁻¹' U))
    (hb : ContinuousOn (fun p : TangentBundle I M => b p.1 p.2) (TotalSpace.proj ⁻¹' U))
    (hind : ∀ q ∈ K, Function.Surjective fun v => (a q v, b q v)) :
    ∃ (N : Set M) (L : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ), K ⊆ N ∧ N ⊆ U ∧
      IsPositiveCoordinates hE o N L ∧ ∀ q v, L q v 0 = a q v ∧ L q v 1 = b q v := by
  classical
  choose! O η hqO hOU hηc hpos using fun q (hq : q ∈ K) =>
    exists_isPositiveCoordinates_local (hE := hE) (o := o) hU ha hb (hKU hq) (hind q hq)
  choose! O' hO'o hqO' hO'O using fun q (hq : q ∈ K) =>
    normal_exists_closure_subset (isClosed_singleton (x := q)) (hpos q hq).1
      (singleton_subset_iff.2 (hqO q hq))
  choose! W hWo hqW hWO' using fun q (hq : q ∈ K) =>
    normal_exists_closure_subset (isClosed_singleton (x := q)) (hO'o q hq) (hqO' q hq)
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover W
    fun q hq => (hWo q hq).mem_nhds (singleton_subset_iff.1 (hqW q hq))
  have hφex : ∀ i : t, ∃ φ : C(M, ℝ), EqOn φ 0 (O' i.1)ᶜ ∧ EqOn φ 1 (closure (W i.1)) ∧
      ∀ q, φ q ∈ Icc (0 : ℝ) 1 := fun i => exists_continuous_zero_one_of_isClosed
    (hO'o _ (htK _ i.2)).isClosed_compl isClosed_closure
    (disjoint_left.2 fun q hq hq' => hq (hWO' _ (htK _ i.2) hq'))
  choose φ hφ0 hφ1 hφI using hφex
  set N : Set M := U ∩ ⋃ i : t, W i.1
  have hN : IsOpen N := hU.inter (isOpen_iUnion fun i => hWo _ (htK _ i.2))
  let L : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ := fun q =>
    ContinuousLinearMap.pi ![a q, b q, ∑ i : t, φ i q • η i.1 q]
  have hsupp : ∀ (i : t) q, φ i q ≠ 0 → q ∈ O i.1 := fun i q h =>
    hO'O _ (htK _ i.2) (subset_closure (by_contra fun h' => h (hφ0 i h')))
  refine ⟨N, L, fun q hq => ⟨hKU hq, ?_⟩, inter_subset_left, ⟨hN, ?_, fun q hq => ?_⟩,
    fun q v => ⟨rfl, rfl⟩⟩
  · obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hKt hq)
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hqx⟩
  · refine continuousOn_pi.2 fun j => ?_
    fin_cases j
    · exact ha.mono (preimage_mono inter_subset_left)
    · exact hb.mono (preimage_mono inter_subset_left)
    · show ContinuousOn (fun p : TangentBundle I M => (∑ i : t, φ i p.1 • η i.1 p.1) p.2) _
      simp only [_root_.sum_apply, _root_.smul_apply]
      refine continuousOn_finsetSum _ fun i _ => ?_
      intro p _
      by_cases hp : p.1 ∈ O i.1
      · have hπ := FiberBundle.continuous_proj E (TangentSpace I (M := M))
        exact (((φ i).continuous.comp hπ).continuousAt.smul ((hηc _ (htK _ i.2)).continuousAt
          (((hpos _ (htK _ i.2)).1.preimage hπ).mem_nhds hp))).continuousWithinAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_ |>.continuousWithinAt
        filter_upwards [(isClosed_closure.isOpen_compl.preimage
          (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds
          (show p.1 ∈ (closure (O' i.1))ᶜ from fun h => hp (hO'O _ (htK _ i.2) h))] with p' hp'
        rw [hφ0 i (fun h => hp' (subset_closure h)), Pi.zero_apply, zero_smul]
  · obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hq.2
    have h1 : φ i₀ q = 1 := hφ1 i₀ (subset_closure hi₀)
    have h₀ := (hpos _ (htK _ i₀.2)).2.2 q (hsupp i₀ q (by rw [h1]; norm_num))
    set T₀ : TangentSpace I q →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi ![a q, b q, η i₀.1 q]
    have hTi : ∀ g : TangentSpace I q →L[ℝ] ℝ,
        (ContinuousLinearMap.pi ![a q, b q, g] : TangentSpace I q →L[ℝ] Fin 3 → ℝ).comp T₀.inverse =
          ContinuousLinearMap.pi
            ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, g.comp T₀.inverse] :=
      fun g => ContinuousLinearMap.ext fun v => funext fun j => by
        obtain ⟨u, rfl⟩ : ∃ u, T₀ u = v := by
          obtain ⟨P, -, hP⟩ := h₀
          exact ⟨P v, hP v⟩
        have hinv : T₀.inverse (T₀ u) = u := h₀.isInvertible.inverse_apply_eq.2 rfl
        show ![a q, b q, g] j (T₀.inverse (T₀ u)) = _
        rw [hinv]
        fin_cases j <;> first | rfl | exact (congrArg g hinv).symm
    refine h₀.of_det_pos ?_
    rw [show L q = ContinuousLinearMap.pi ![a q, b q, ∑ i : t, φ i q • η i.1 q] from rfl, hTi,
      det_pi_proj]
    simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    have hterm : ∀ i : t, φ i q ≠ 0 → 0 < η i.1 q (T₀.inverse (Pi.single 2 1)) := fun i hi => by
      have h2 := h₀.det_comp_inverse_pos ((hpos _ (htK _ i.2)).2.2 q (hsupp i q hi))
      rw [hTi, det_pi_proj] at h2
      exact h2
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · by_cases hi : φ i q = 0
      · simp [hi]
      · exact mul_nonneg (hφI i q).1 (hterm i hi).le
    · rw [h1, one_mul]
      exact hterm i₀ (by rw [h1]; norm_num)

end Manifold
