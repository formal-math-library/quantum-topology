/-
Slices of operators on a tensor product.
-/
import Canon.Lemmas.VonNeumann.SpatialTensor.Centre
import Canon.Lemmas.VonNeumann.SpatialTensor.StandardForm
import Canon.Lemmas.VonNeumann.SpatialTensor.Swap

/-!
# Slices of operators on a tensor product

Two vectors of `K` cut an operator on `H ⊗ K` down to one on `H`. Slices take `M ⊗̄ N` into `M`
and commute with normal homomorphisms of the first factor, both sides being normal linear maps
that agree on the `x ⊗ y`. So, on simple tensors, a homomorphism of the form `φ ⊗ 1` differs from
`φ' ⊗ 1` by no more than `φ` from `φ'`.

## Main definitions

* `VonNeumannAlgebra.leftSlice`: the slice.

## Main results

* `VonNeumannAlgebra.eq_zero_of_tensor`: normal linear maps of `M ⊗̄ N` are fixed by their
  values on the `x ⊗ y`.
* `VonNeumannAlgebra.leftSlice_map_tensor`: slices commute with `φ ⊗ 1`.
* `VonNeumannAlgebra.norm_inner_map_sub_left_le`, `norm_inner_map_sub_right_le`: the estimates.
* `VonNeumannAlgebra.tendsto_tensor_uniform`: tensor products of homomorphisms that converge
  weakly, uniformly on the unit ball, do so too.
-/

open Filter Topology
open scoped InnerProductSpace

universe u

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H K L H' K' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {M' : VonNeumannAlgebra H'}
  {N' : VonNeumannAlgebra K'}

section Span

variable {R : VonNeumannAlgebra H} (A : StarSubalgebra ℂ (H →L[ℂ] H))

/-- A self-adjoint contraction in the bicommutant of a `*`-algebra is strongly approximated by
contractions in its norm closure. -/
theorem exists_approx_closure {x : H →L[ℂ] H}
    (hx : x ∈ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H)))) (hxa : IsSelfAdjoint x)
    (hx1 : ‖x‖ ≤ 1) (v : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ closure (A : Set (H →L[ℂ] H)), ‖b‖ ≤ 1 ∧ ∀ u ∈ v, ‖b u - x u‖ < ε := by
  let E := A.topologicalClosure
  have hE : IsClosed (E : Set (H →L[ℂ] H)) := A.isClosed_topologicalClosure
  let _ : CStarAlgebra E := StarSubalgebra.cstarAlgebra E
  obtain ⟨b, -, hb1, hb⟩ := E.subtype.exists_isSelfAdjoint_norm_le_one_forall_norm_apply_sub_lt
    (x := x) (fun z hz => hx z fun w hw => hz w ⟨⟨w, A.le_topologicalClosure hw⟩, rfl⟩)
    hxa hx1 (fun u : v => (u : H)) hε
  exact ⟨b.1, b.2, hb1, fun u hu => hb ⟨u, hu⟩⟩

/-- A normal linear map that vanishes on a dense `*`-algebra vanishes. -/
theorem eq_zero_of_dense (hle : ∀ a ∈ A, a ∈ R)
    (hdense : (R : Set (H →L[ℂ] H)) ⊆ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))))
    (f : R.toStarSubalgebra →ₗ[ℂ] (L →L[ℂ] L)) (hf : IsNormalMap fun z => f z)
    (h : ∀ a (ha : a ∈ A), f ⟨a, hle a ha⟩ = 0) (z : R.toStarSubalgebra) : f z = 0 := by
  classical
  have hfc : Continuous f :=
    AddMonoidHomClass.continuous_of_bound f 1 fun x => by simpa using hf.1 x
  have hcl : ∀ w : R.toStarSubalgebra, w.1 ∈ closure (A : Set (H →L[ℂ] H)) → f w = 0 :=
    fun w hw => by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hw
    have : Tendsto (fun n => (⟨u n, hle _ (hu n)⟩ : R.toStarSubalgebra)) atTop (𝓝 w) :=
      tendsto_subtype_rng.2 hlim
    exact tendsto_nhds_unique ((hfc.tendsto w).comp this)
      (tendsto_const_nhds.congr fun n => (h _ (hu n)).symm)
  have key : ∀ x : R.toStarSubalgebra, IsSelfAdjoint x → ‖(x : H →L[ℂ] H)‖ ≤ 1 → f x = 0 := by
    intro x hxa hx1
    choose b hbE hb1 hb using fun a : Finset H × ℕ =>
      exists_approx_closure A (hdense x.2) (hxa.map R.toStarSubalgebra.subtype) hx1 a.1
        (show (0 : ℝ) < 1 / ((a.2 : ℝ) + 1) by positivity)
    let c : Finset H × ℕ → R.toStarSubalgebra := fun a =>
      ⟨b a, closure_minimal hle R.isClosed_toStarSubalgebra (hbE a)⟩
    have hlim : Tendsto (fun a => toWOT (c a)) atTop (𝓝 (toWOT x)) := by
      rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
      intro v w
      refine Tendsto.inner tendsto_const_nhds ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      refine ⟨({v}, n), fun a ha => ?_⟩
      rw [dist_eq_norm]
      refine (hb a v (ha.1 (Finset.mem_singleton_self v))).trans_le ?_
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hn
      have : (n : ℝ) ≤ a.2 := Nat.cast_le.2 ha.2
      nlinarith
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    refine tendsto_nhds_unique
      (IsNormalMap.tendsto (g := c) f hf (.of_forall hb1) hlim v w) ?_
    exact tendsto_const_nhds.congr fun a =>
      (congrArg (fun T : L →L[ℂ] L => ⟪w, T v⟫_ℂ) (hcl (c a) (hbE a))).symm
  have key' : ∀ x : R.toStarSubalgebra, IsSelfAdjoint x → f x = 0 := by
    intro x hxa
    set c : ℝ := (‖(x : H →L[ℂ] H)‖ + 1)⁻¹
    have hc : 0 < c := by positivity
    have hk := key ((c : ℂ) • x) ((show IsSelfAdjoint (c : ℂ) from Complex.conj_ofReal c).smul hxa)
      (by
        show ‖(c : ℂ) • (x : H →L[ℂ] H)‖ ≤ 1
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, inv_mul_le_iff₀]
        · linarith
        · positivity)
    rw [map_smul] at hk
    exact (smul_eq_zero.1 hk).resolve_left (Complex.ofReal_ne_zero.2 hc.ne')
  rw [← realPart_add_I_smul_imaginaryPart z, map_add, map_smul, key' _ (realPart z).2,
    key' _ (imaginaryPart z).2, smul_zero, add_zero]

end Span

/-- A normal linear map of `M ⊗̄ N` that vanishes on the `x ⊗ y` vanishes. -/
theorem eq_zero_of_tensor (f : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] (L →L[ℂ] L))
    (hf : IsNormalMap fun z => f z)
    (h : ∀ x y (hz : HilbertTensor.map x y ∈ spatialTensor M N), x ∈ M → y ∈ N →
      f ⟨_, hz⟩ = 0) (z : (spatialTensor M N).toStarSubalgebra) : f z = 0 := by
  have hle : ∀ w ∈ tensorSpan M N, w ∈ spatialTensor M N := fun w hw => by
    refine Submodule.span_le
      (p := (Subalgebra.toSubmodule (spatialTensor M N).toStarSubalgebra.toSubalgebra)).2 ?_ hw
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact map_mem_spatialTensor hx hy
  refine eq_zero_of_dense (tensorSpan M N) hle spatialTensor_subset_centralizer_tensorSpan f hf
    (fun v hv => ?_) z
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hv
    exact h x y _ hx hy
  | zero => exact map_zero f
  | add a b ha hb iha ihb =>
    exact (map_add f ⟨a, hle a ha⟩ ⟨b, hle b hb⟩).trans (by rw [iha, ihb, add_zero])
  | smul c a ha iha => exact (map_smul f c ⟨a, hle a ha⟩).trans (by rw [iha, smul_zero])

/-- The slice of an operator on `H ⊗ K` by two vectors of `K`. -/
def leftSlice (η' η : K) (z : HilbertTensor H K →L[ℂ] HilbertTensor H K) : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint ((tensorCLM (H := H) (K := K)).flip η') ∘L z ∘L tensorCLM.flip η

omit [CompleteSpace K] in
/-- The matrix elements of a slice. -/
theorem inner_leftSlice (η' η : K) (z : HilbertTensor H K →L[ℂ] HilbertTensor H K) (a b : H) :
    ⟪a, leftSlice η' η z b⟫_ℂ = ⟪tensorVector a η', z (tensorVector b η)⟫_ℂ := by
  show ⟪a, ContinuousLinearMap.adjoint ((tensorCLM (H := H) (K := K)).flip η')
    (z (tensorCLM.flip η b))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

omit [CompleteSpace K] in
/-- The slice of `x ⊗ y`. -/
theorem leftSlice_map (η' η : K) (x : H →L[ℂ] H) (y : K →L[ℂ] K) :
    leftSlice η' η (HilbertTensor.map x y) = ⟪η', y η⟫_ℂ • x := by
  refine ContinuousLinearMap.ext fun b => ext_inner_left ℂ fun a => ?_
  rw [inner_leftSlice, map_tensorVector, inner_tensorVector, smul_apply, inner_smul_right,
    mul_comm]

omit [CompleteSpace K] in
/-- A slice is no larger than the operator and the vectors. -/
theorem norm_leftSlice_le (η' η : K) (z : HilbertTensor H K →L[ℂ] HilbertTensor H K) :
    ‖leftSlice η' η z‖ ≤ ‖η'‖ * ‖η‖ * ‖z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  by_cases h0 : leftSlice η' η z b = 0
  · rw [h0, norm_zero]; positivity
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 h0)
  calc ‖leftSlice η' η z b‖ * ‖leftSlice η' η z b‖
    _ = ‖⟪leftSlice η' η z b, leftSlice η' η z b⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
    _ ≤ ‖tensorVector (leftSlice η' η z b) η'‖ * ‖z (tensorVector b η)‖ := by
      rw [inner_leftSlice]; exact norm_inner_le_norm _ _
    _ ≤ ‖tensorVector (leftSlice η' η z b) η'‖ * (‖z‖ * ‖tensorVector b η‖) := by
      gcongr; exact z.le_opNorm _
    _ = ‖leftSlice η' η z b‖ * (‖η'‖ * ‖η‖ * ‖z‖ * ‖b‖) := by
      rw [norm_tensorVector, norm_tensorVector]; ring

/-- **The slices of `M ⊗̄ N` lie in `M`.** -/
theorem leftSlice_mem (η' η : K) {z : HilbertTensor H K →L[ℂ] HilbertTensor H K}
    (hz : z ∈ spatialTensor M N) : leftSlice η' η z ∈ M := by
  rw [← commutant_commutant M]
  refine mem_commutant_iff.2 fun x hx => adjoint_comp_comp_comm
    (leftAmp_comp_flip_tensorCLM x η) ?_ ?_
  · rw [leftAmp_eq_map, star_map, star_one, ← leftAmp_eq_map]
    exact leftAmp_comp_flip_tensorCLM _ η'
  · have h := mem_commutant_iff.1 (map_mem_commutant_spatialTensor (N := N) hx
      (one_mem N.commutant)) z hz
    rw [← leftAmp_eq_map] at h
    exact h.symm

/-- The slice as a linear map into the algebra. -/
def leftSliceHom (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) (η' η : K) :
    (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra where
  toFun z := ⟨leftSlice η' η z.1, leftSlice_mem η' η z.2⟩
  map_add' z w := Subtype.ext (ContinuousLinearMap.ext fun b => by
    show _ = leftSlice η' η z.1 b + leftSlice η' η w.1 b
    simp [leftSlice])
  map_smul' c z := Subtype.ext (ContinuousLinearMap.ext fun b => by
    show _ = c • leftSlice η' η z.1 b
    simp [leftSlice])

/-- **Slices commute with a homomorphism of the first factor.** -/
theorem leftSlice_map_tensor (φ : NormalStarAlgHom M M')
    (Φ : NormalStarAlgHom (spatialTensor M N) (spatialTensor M' N))
    (hl : ∀ x, Φ (leftFactor N x) = leftFactor N (φ x))
    (hr : ∀ y, Φ (rightFactor M y) = rightFactor M' y) (η' η : K)
    (z : (spatialTensor M N).toStarSubalgebra) :
    leftSlice η' η (Φ z).1 = (φ (leftSliceHom M N η' η z)).1 := by
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 0 < c ∧ c * (‖η'‖ * ‖η‖) ≤ 1 / 2 := by
    refine ⟨1 / (2 * (‖η'‖ * ‖η‖) + 2), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (norm_nonneg η') (norm_nonneg η)]
  let φ₀ : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] (H' →L[ℂ] H') :=
    M'.toStarSubalgebra.toSubalgebra.toSubmodule.subtype ∘ₗ
      φ.toStarAlgHom.toAlgHom.toLinearMap ∘ₗ leftSliceHom M N η' η
  let g₀ : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] (H' →L[ℂ] H') :=
    M'.toStarSubalgebra.toSubalgebra.toSubmodule.subtype ∘ₗ
      leftSliceHom M' N η' η ∘ₗ Φ.toStarAlgHom.toAlgHom.toLinearMap
  have hb₁ : ∀ z, ‖g₀ z‖ ≤ ‖η'‖ * ‖η‖ * ‖z.1‖ := fun z =>
    (norm_leftSlice_le η' η _).trans
      (mul_le_mul_of_nonneg_left (Φ.isNormalMap_rep.1 z) (by positivity))
  have hb₂ : ∀ z, ‖φ₀ z‖ ≤ ‖η'‖ * ‖η‖ * ‖z.1‖ := fun z =>
    (φ.isNormalMap_rep.1 _).trans (norm_leftSlice_le η' η _)
  have hn : IsNormalMap fun z => ((c : ℂ) • (g₀ - φ₀)) z := by
    refine ⟨fun z => ?_, fun x hx => ?_⟩
    · show ‖(c : ℂ) • (g₀ z - φ₀ z)‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      calc c * ‖g₀ z - φ₀ z‖ ≤ c * (2 * (‖η'‖ * ‖η‖) * ‖z.1‖) := by
            refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hc.le
            linarith [hb₁ z, hb₂ z]
        _ = (c * (‖η'‖ * ‖η‖)) * 2 * ‖z.1‖ := by ring
        _ ≤ 1 * ‖z.1‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = ‖z.1‖ := one_mul _
    · rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
      intro v w
      set l := comap toWOT (𝓝 (toWOT x)) ⊓
        𝓟 {y : (spatialTensor M N).toStarSubalgebra | ‖y.1‖ ≤ 1}
      have hball : ∀ᶠ y : (spatialTensor M N).toStarSubalgebra in l, ‖y.1‖ ≤ 1 :=
        mem_inf_of_right (mem_principal.2 fun y hy => hy)
      have hlim : Tendsto (fun y => toWOT y) l (𝓝 (toWOT x)) :=
        tendsto_comap.mono_left inf_le_left
      have h₁ := IsNormalMap.tendsto (g := id) Φ.rep Φ.isNormalMap_rep hball hlim
        (tensorVector v η) (tensorVector w η')
      have hs : Tendsto (fun y => toWOT (leftSliceHom M N η' η y)) l
          (𝓝 (toWOT (leftSliceHom M N η' η x))) := by
        rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
        intro p q
        show Tendsto (fun y => ⟪q, leftSlice η' η y.1 p⟫_ℂ) l (𝓝 ⟪q, leftSlice η' η x.1 p⟫_ℂ)
        simp only [inner_leftSlice]
        exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hlim _ _
      have h₂ := IsNormalMap.tendsto (g := fun y => leftSliceHom M N η' η y) φ.rep
        φ.isNormalMap_rep (r := ‖η'‖ * ‖η‖) (hball.mono fun y hy =>
          (norm_leftSlice_le η' η _).trans (mul_le_of_le_one_right (by positivity) hy)) hs v w
      have h₁' : Tendsto (fun y => ⟪w, g₀ y v⟫_ℂ) l (𝓝 ⟪w, g₀ x v⟫_ℂ) := by
        show Tendsto (fun y => ⟪w, leftSlice η' η (Φ y).1 v⟫_ℂ) l
          (𝓝 ⟪w, leftSlice η' η (Φ x).1 v⟫_ℂ)
        simp only [inner_leftSlice]
        exact h₁
      have := (h₁'.sub (h₂ : Tendsto (fun y => ⟪w, φ₀ y v⟫_ℂ) l (𝓝 ⟪w, φ₀ x v⟫_ℂ))).const_mul
        (c : ℂ)
      show Tendsto (fun a => ⟪w, (c : ℂ) • (g₀ a v - φ₀ a v)⟫_ℂ) l
        (𝓝 ⟪w, (c : ℂ) • (g₀ x v - φ₀ x v)⟫_ℂ)
      simp only [inner_smul_right, inner_sub_right]
      exact this
  have h := eq_zero_of_tensor ((c : ℂ) • (g₀ - φ₀)) hn (fun x y hz hx hy => ?_) z
  · exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hc.ne'))
  · show (c : ℂ) • (leftSlice η' η (Φ ⟨_, hz⟩).1 -
      (φ ⟨leftSlice η' η (HilbertTensor.map x y), _⟩).1) = 0
    have hz' : (⟨_, hz⟩ : (spatialTensor M N).toStarSubalgebra) =
        leftFactor N ⟨x, hx⟩ * rightFactor M ⟨y, hy⟩ := Subtype.ext (map_eq_mul x y)
    have hs' : (⟨leftSlice η' η (HilbertTensor.map x y), leftSlice_mem η' η hz⟩ :
        M.toStarSubalgebra) = ⟪η', y η⟫_ℂ • ⟨x, hx⟩ := Subtype.ext (leftSlice_map η' η x y)
    rw [hs', _root_.map_smul φ.toStarAlgHom, hz', _root_.map_mul Φ.toStarAlgHom, hl, hr]
    show (c : ℂ) • (leftSlice η' η (leftAmp (φ ⟨x, hx⟩).1 * rightAmp y) -
      ⟪η', y η⟫_ℂ • (φ ⟨x, hx⟩).1) = 0
    rw [← map_eq_mul, leftSlice_map, sub_self, smul_zero]

/-- **Two homomorphisms of the first factor differ on simple tensors no more than on vectors.** -/
theorem norm_inner_map_sub_left_le (φ φ' : NormalStarAlgHom M M')
    (Φ Φ' : NormalStarAlgHom (spatialTensor M N) (spatialTensor M' N))
    (hl : ∀ x, Φ (leftFactor N x) = leftFactor N (φ x))
    (hr : ∀ y, Φ (rightFactor M y) = rightFactor M' y)
    (hl' : ∀ x, Φ' (leftFactor N x) = leftFactor N (φ' x))
    (hr' : ∀ y, Φ' (rightFactor M y) = rightFactor M' y) {a b : H'} {ε : ℝ}
    (h : ∀ x : M.toStarSubalgebra, ‖x.1‖ ≤ 1 → ‖⟪a, (φ x).1 b⟫_ℂ - ⟪a, (φ' x).1 b⟫_ℂ‖ ≤ ε)
    (η' η : K) (z : (spatialTensor M N).toStarSubalgebra) (hz : ‖z.1‖ ≤ 1) :
    ‖⟪tensorVector a η', (Φ z).1 (tensorVector b η)⟫_ℂ -
      ⟪tensorVector a η', (Φ' z).1 (tensorVector b η)⟫_ℂ‖ ≤ ε * (‖η'‖ * ‖η‖ + 1) := by
  rw [← inner_leftSlice, ← inner_leftSlice, leftSlice_map_tensor φ Φ hl hr,
    leftSlice_map_tensor φ' Φ' hl' hr']
  set x := leftSliceHom M N η' η z
  set c : ℝ := ‖η'‖ * ‖η‖ + 1
  have hc : 0 < c := by positivity
  have hx : ‖x.1‖ ≤ c := ((norm_leftSlice_le η' η _).trans
    (mul_le_of_le_one_right (by positivity) hz)).trans (by linarith)
  have h1 := h (((c : ℂ)⁻¹) • x) (by
    show ‖(c : ℂ)⁻¹ • x.1‖ ≤ 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      inv_mul_le_iff₀ hc, mul_one]
    exact hx)
  rw [_root_.map_smul φ.toStarAlgHom, _root_.map_smul φ'.toStarAlgHom] at h1
  change ‖⟪a, ((c : ℂ)⁻¹ • (φ x).1) b⟫_ℂ - ⟪a, ((c : ℂ)⁻¹ • (φ' x).1) b⟫_ℂ‖ ≤ ε at h1
  rw [smul_apply, smul_apply, inner_smul_right, inner_smul_right, ← mul_sub, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, inv_mul_le_iff₀ hc] at h1
  linarith

/-- **The same for the second factor.** -/
theorem norm_inner_map_sub_right_le (ψ ψ' : NormalStarAlgHom N N')
    (Φ Φ' : NormalStarAlgHom (spatialTensor M N) (spatialTensor M N'))
    (hl : ∀ x, Φ (leftFactor N x) = leftFactor N' x)
    (hr : ∀ y, Φ (rightFactor M y) = rightFactor M (ψ y))
    (hl' : ∀ x, Φ' (leftFactor N x) = leftFactor N' x)
    (hr' : ∀ y, Φ' (rightFactor M y) = rightFactor M (ψ' y)) {a b : K'} {ε : ℝ}
    (h : ∀ y : N.toStarSubalgebra, ‖y.1‖ ≤ 1 → ‖⟪a, (ψ y).1 b⟫_ℂ - ⟪a, (ψ' y).1 b⟫_ℂ‖ ≤ ε)
    (η' η : H) (z : (spatialTensor M N).toStarSubalgebra) (hz : ‖z.1‖ ≤ 1) :
    ‖⟪tensorVector η' a, (Φ z).1 (tensorVector η b)⟫_ℂ -
      ⟪tensorVector η' a, (Φ' z).1 (tensorVector η b)⟫_ℂ‖ ≤ ε * (‖η'‖ * ‖η‖ + 1) := by
  let Ψ := (exchangeHom M N').comp (Φ.comp (exchangeHom N M))
  let Ψ' := (exchangeHom M N').comp (Φ'.comp (exchangeHom N M))
  have hex : ∀ z, exchangeHom N M (exchangeHom M N z) = z := fun z => by
    refine congrArg (fun f : NormalStarAlgHom _ _ => f z)
      (spatialTensor_hom_ext (Φ := (exchangeHom N M).comp (exchangeHom M N))
        (Ψ := .id _) (fun x => ?_) fun y => ?_)
    · exact (congrArg _ (exchangeHom_leftFactor x)).trans (exchangeHom_rightFactor x)
    · exact (congrArg _ (exchangeHom_rightFactor y)).trans (exchangeHom_leftFactor y)
  have hv : ∀ (X : (spatialTensor M N').toStarSubalgebra) (p : H) (q : K'),
      (exchangeHom M N' X).1 (tensorVector q p) = comm H K' (X.1 (tensorVector p q)) := by
    intro X p q
    show comm H K' (X.1 ((comm H K').symm (tensorVector q p))) = _
    rw [show (comm H K').symm (tensorVector q p) = tensorVector p q from
      (comm H K').injective (by rw [LinearIsometryEquiv.apply_symm_apply, comm_tensorVector])]
  have key := norm_inner_map_sub_left_le ψ ψ' Ψ Ψ'
    (fun y => by
      show exchangeHom M N' (Φ (exchangeHom N M (leftFactor M y))) = _
      rw [exchangeHom_leftFactor, hr, exchangeHom_rightFactor])
    (fun x => by
      show exchangeHom M N' (Φ (exchangeHom N M (rightFactor N x))) = _
      rw [exchangeHom_rightFactor, hl, exchangeHom_leftFactor])
    (fun y => by
      show exchangeHom M N' (Φ' (exchangeHom N M (leftFactor M y))) = _
      rw [exchangeHom_leftFactor, hr', exchangeHom_rightFactor])
    (fun x => by
      show exchangeHom M N' (Φ' (exchangeHom N M (rightFactor N x))) = _
      rw [exchangeHom_rightFactor, hl', exchangeHom_leftFactor])
    h η' η (exchangeHom M N z) (((exchangeHom M N).isNormalMap_rep.1 z).trans hz)
  change ‖⟪tensorVector a η', (exchangeHom M N' (Φ (exchangeHom N M (exchangeHom M N z)))).1
    (tensorVector b η)⟫_ℂ - ⟪tensorVector a η',
    (exchangeHom M N' (Φ' (exchangeHom N M (exchangeHom M N z)))).1 (tensorVector b η)⟫_ℂ‖ ≤ _
    at key
  rw [hex, hv, hv, ← comm_tensorVector η' a, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map] at key
  exact key

omit [CompleteSpace H] in
/-- A bounded family of vectors that tends weakly to zero on a set of dense span does so
everywhere. -/
theorem tendsto_inner_of_dense {X : Type*} {F : Filter X} (v : X → H) (C : ℝ)
    (hv : ∀ p, ‖v p‖ ≤ C) {s : Set H} (hs : Dense (Submodule.span ℂ s : Set H))
    (h : ∀ e ∈ s, Tendsto (fun p => ⟪v p, e⟫_ℂ) F (𝓝 0)) (e : H) :
    Tendsto (fun p => ⟪v p, e⟫_ℂ) F (𝓝 0) := by
  have hspan : ∀ d ∈ Submodule.span ℂ s, Tendsto (fun p => ⟪v p, d⟫_ℂ) F (𝓝 0) := fun d hd => by
    induction hd using Submodule.span_induction with
    | mem d hd => exact h d hd
    | zero => simpa using tendsto_const_nhds
    | add a b _ _ ha hb => simpa [inner_add_right] using ha.add hb
    | smul c a _ ha => simpa [inner_smul_right] using ha.const_mul c
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, hed⟩ := Metric.mem_closure_iff.1 (hs e) (ε / (2 * (|C| + 1))) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (hspan d hd) (ε / 2) (half_pos hε)] with p hp
  rw [dist_zero_right] at hp ⊢
  rw [dist_eq_norm] at hed
  have h1 : ‖⟪v p, e - d⟫_ℂ‖ ≤ (|C| + 1) * ‖e - d‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (by linarith [hv p, le_abs_self C]) (norm_nonneg _))
  have h2 : (|C| + 1) * ‖e - d‖ < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hed
    linarith
  calc ‖⟪v p, e⟫_ℂ‖ = ‖⟪v p, e - d⟫_ℂ + ⟪v p, d⟫_ℂ‖ := by rw [inner_sub_right, sub_add_cancel]
    _ < ε := (norm_add_le _ _).trans_lt (by linarith)

/-- **Tensor products of homomorphisms that converge weakly, uniformly on the unit ball, do so
too.** -/
theorem tendsto_tensor_uniform {ι : Type*} {l : Filter ι} (φ : ι → NormalStarAlgHom M M')
    (φ₀ : NormalStarAlgHom M M') (ψ : ι → NormalStarAlgHom N N') (ψ₀ : NormalStarAlgHom N N')
    (Φ : ι → NormalStarAlgHom (spatialTensor M N) (spatialTensor M' N'))
    (Φ₀ : NormalStarAlgHom (spatialTensor M N) (spatialTensor M' N'))
    (hΦ : ∀ i, (∀ x, Φ i (leftFactor N x) = leftFactor N' (φ i x)) ∧
      ∀ y, Φ i (rightFactor M y) = rightFactor M' (ψ i y))
    (hΦ₀ : (∀ x, Φ₀ (leftFactor N x) = leftFactor N' (φ₀ x)) ∧
      ∀ y, Φ₀ (rightFactor M y) = rightFactor M' (ψ₀ y))
    (hφ : ∀ a b : H', ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x : M.toStarSubalgebra, ‖x.1‖ ≤ 1 →
      ‖⟪a, (φ i x).1 b⟫_ℂ - ⟪a, (φ₀ x).1 b⟫_ℂ‖ ≤ ε)
    (hψ : ∀ a b : K', ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ y : N.toStarSubalgebra, ‖y.1‖ ≤ 1 →
      ‖⟪a, (ψ i y).1 b⟫_ℂ - ⟪a, (ψ₀ y).1 b⟫_ℂ‖ ≤ ε) (ξ η : HilbertTensor H' K') :
    Tendsto (fun p : ι × {z : (spatialTensor M N).toStarSubalgebra // ‖z.1‖ ≤ 1} =>
      ⟪ξ, (Φ p.1 p.2.1).1 η⟫_ℂ - ⟪ξ, (Φ₀ p.2.1).1 η⟫_ℂ) (l ×ˢ ⊤) (𝓝 0) := by
  classical
  choose L hL using fun i => NormalStarAlgHom.exists_tensor (NormalStarAlgHom.id M) (ψ i)
  choose R hR using fun i => NormalStarAlgHom.exists_tensor (φ i) (NormalStarAlgHom.id N')
  choose L' hL' using fun i => NormalStarAlgHom.exists_tensor (NormalStarAlgHom.id M') (ψ i)
  obtain ⟨R₀, hR₀⟩ := NormalStarAlgHom.exists_tensor φ₀ (NormalStarAlgHom.id N')
  obtain ⟨R', hR'⟩ := NormalStarAlgHom.exists_tensor φ₀ (NormalStarAlgHom.id N)
  obtain ⟨L₀, hL₀⟩ := NormalStarAlgHom.exists_tensor (NormalStarAlgHom.id M') ψ₀
  have e₁ : ∀ i, Φ i = (R i).comp (L i) := fun i => spatialTensor_hom_ext
    (fun x => ((hΦ i).1 x).trans ((congrArg (R i) ((hL i).1 x)).trans ((hR i).1 _)).symm)
    fun y => ((hΦ i).2 y).trans ((congrArg (R i) ((hL i).2 y)).trans ((hR i).2 _)).symm
  have e₂ : ∀ i, R₀.comp (L i) = (L' i).comp R' := fun i => spatialTensor_hom_ext
    (fun x => ((congrArg R₀ ((hL i).1 x)).trans (hR₀.1 _)).trans
      ((congrArg (L' i) (hR'.1 x)).trans ((hL' i).1 _)).symm)
    fun y => ((congrArg R₀ ((hL i).2 y)).trans (hR₀.2 _)).trans
      ((congrArg (L' i) (hR'.2 y)).trans ((hL' i).2 _)).symm
  have e₃ : Φ₀ = L₀.comp R' := spatialTensor_hom_ext
    (fun x => (hΦ₀.1 x).trans ((congrArg L₀ (hR'.1 x)).trans (hL₀.1 _)).symm)
    fun y => (hΦ₀.2 y).trans ((congrArg L₀ (hR'.2 y)).trans (hL₀.2 _)).symm
  let v : ι × {z : (spatialTensor M N).toStarSubalgebra // ‖z.1‖ ≤ 1} →
      (HilbertTensor H' K' →L[ℂ] HilbertTensor H' K') :=
    fun p => (Φ p.1 p.2.1).1 - (Φ₀ p.2.1).1
  have hv : ∀ p, ‖v p‖ ≤ 2 := fun p => (norm_sub_le _ _).trans <| by
    have h₁ := ((Φ p.1).isNormalMap_rep.1 p.2.1).trans p.2.2
    have h₂ := (Φ₀.isNormalMap_rep.1 p.2.1).trans p.2.2
    exact (add_le_add h₁ h₂).trans_eq one_add_one_eq_two
  have hsimple : ∀ a a' b b', Tendsto (fun p => ⟪tensorVector a a', v p (tensorVector b b')⟫_ℂ)
      (l ×ˢ ⊤) (𝓝 0) := by
    intro a a' b b'
    rw [Metric.tendsto_nhds]
    intro ε hε
    set c : ℝ := (‖a'‖ * ‖b'‖ + 1) + (‖a‖ * ‖b‖ + 1)
    have hc : 0 < c := by positivity
    refine Eventually.mono (((hφ a b (ε / (2 * c)) (by positivity)).and
      (hψ a' b' (ε / (2 * c)) (by positivity))).prod_inl ⊤) fun p hp => ?_
    obtain ⟨h₁, h₂⟩ := hp
    have n₁ := norm_inner_map_sub_left_le (φ p.1) φ₀ (R p.1) R₀ (hR p.1).1 (hR p.1).2 hR₀.1 hR₀.2
      h₁ a' b' (L p.1 p.2.1) (((L p.1).isNormalMap_rep.1 p.2.1).trans p.2.2)
    have n₂ := norm_inner_map_sub_right_le (ψ p.1) ψ₀ (L' p.1) L₀ (hL' p.1).1 (hL' p.1).2
      hL₀.1 hL₀.2 h₂ a b (R' p.2.1) ((R'.isNormalMap_rep.1 p.2.1).trans p.2.2)
    have q₁ : R p.1 (L p.1 p.2.1) = Φ p.1 p.2.1 :=
      (congrArg (fun f => f p.2.1) (e₁ p.1)).symm
    have q₂ : R₀ (L p.1 p.2.1) = L' p.1 (R' p.2.1) := congrArg (fun f => f p.2.1) (e₂ p.1)
    have q₃ : L₀ (R' p.2.1) = Φ₀ p.2.1 := (congrArg (fun f => f p.2.1) e₃).symm
    rw [q₁, q₂] at n₁
    rw [q₃] at n₂
    rw [dist_zero_right]
    show ‖⟪tensorVector a a', ((Φ p.1 p.2.1).1 - (Φ₀ p.2.1).1) (tensorVector b b')⟫_ℂ‖ < ε
    rw [sub_apply, inner_sub_right]
    refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add n₁ n₂)).trans_lt ?_
    rw [← mul_add, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hd : Dense (Submodule.span ℂ (Set.range fun q : H' × K' => tensorVector q.1 q.2) :
      Set (HilbertTensor H' K')) := dense_span
  have hleft : ∀ b b' (ξ : HilbertTensor H' K'),
      Tendsto (fun p => ⟪v p (tensorVector b b'), ξ⟫_ℂ) (l ×ˢ ⊤) (𝓝 0) := by
    intro b b' ξ
    refine tendsto_inner_of_dense _ (2 * ‖tensorVector b b'‖) (fun p => ((v p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hv p) (norm_nonneg _))) hd ?_ ξ
    rintro _ ⟨⟨a, a'⟩, rfl⟩
    simpa [inner_conj_symm] using (hsimple a a' b b').star
  have hall := tendsto_inner_of_dense (F := l ×ˢ ⊤)
    (fun p => ContinuousLinearMap.adjoint (v p) ξ) (2 * ‖ξ‖) (fun p => by
      refine ((ContinuousLinearMap.adjoint (v p)).le_opNorm ξ).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hv p) (norm_nonneg _)) hd (by
      rintro _ ⟨⟨b, b'⟩, rfl⟩
      simpa [ContinuousLinearMap.adjoint_inner_left, inner_conj_symm] using
        (hleft b b' ξ).star) η
  refine hall.congr fun p => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact inner_sub_right _ _ _

end VonNeumannAlgebra
