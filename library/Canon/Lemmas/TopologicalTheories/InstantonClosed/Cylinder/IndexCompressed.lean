/-
Ends compressed to a space of finite dimension: index and spectral flow.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompactInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexLine
import Canon.Lemmas.SpectralFlow.CompactResolvent.Stabilization

/-!
# Compressed ends

If `D` keeps a space `H₁` of finite dimension and the two ends are terms of `H₁`, the equation on
the cylinder splits into the equation of a compact inverse without kernel and a differential
equation in `H₁`, and the spectral flow is that of a family of `H₁`.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.symmetricTerms`: the symmetric terms of order zero.
* `FarTopology.InstantonClosed.Cylinder.stepPath`: the step between two terms.
* `FarTopology.InstantonClosed.Cylinder.compressed`: a term of `H₁` as a term of `H`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.index_compressed`: the index is minus the flow.
-/

open Module Set Filter Topology AffineMap
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The symmetric operators of order zero. -/
def symmetricTerms : Set (H →L[ℝ] H) :=
  {K | ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫}

omit [CompleteSpace H] in
/-- They form a convex set. -/
theorem convex_symmetricTerms : Convex ℝ (symmetricTerms : Set (H →L[ℝ] H)) := by
  intro K hK K' hK' a c _ _ _ x y
  simp only [add_apply, smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hK x y, hK' x y]

/-- The path that goes linearly from `K₀` to `K₁` in the unit interval. -/
def stepPath (K₀ K₁ : H →L[ℝ] H) : ℝ →ᵇ (H →L[ℝ] H) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => lineMap K₀ K₁ (max 0 (min 1 t)))
    (lineMap_continuous.comp (by fun_prop)) (‖K₀‖ + ‖K₁ - K₀‖) fun t => by
    rw [lineMap_apply_module', add_comm]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))

omit [CompleteSpace H] in
/-- The value of the step. -/
theorem stepPath_apply (K₀ K₁ : H →L[ℝ] H) (t : ℝ) :
    stepPath K₀ K₁ t = lineMap K₀ K₁ (max 0 (min 1 t)) := rfl

omit [CompleteSpace H] in
/-- The limits of the step. -/
theorem tendsto_stepPath (K₀ K₁ : H →L[ℝ] H) :
    Tendsto (stepPath K₀ K₁) atBot (𝓝 K₀) ∧ Tendsto (stepPath K₀ K₁) atTop (𝓝 K₁) := by
  constructor
  · refine tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun t ht => ?_)
    rw [stepPath_apply, min_eq_right (ht.trans zero_le_one), max_eq_left ht, lineMap_apply_zero]
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht => ?_)
    rw [stepPath_apply, min_eq_left ht, max_eq_right zero_le_one, lineMap_apply_one]

variable {D : H →L[ℝ] H} {H₁ : Submodule ℝ H} [FiniteDimensional ℝ H₁]

/-- A term of `H₁` as a term of `H`. -/
def compressed (H₁ : Submodule ℝ H) [FiniteDimensional ℝ H₁] :
    (H₁ →L[ℝ] H₁) →L[ℝ] (H →L[ℝ] H) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Q => H₁.subtypeL ∘L Q ∘L H₁.orthogonalProjectionOnto
      map_add' := fun Q Q' => by ext; simp
      map_smul' := fun c Q => by ext; simp }

omit [CompleteSpace H] in
/-- The value of a compressed term. -/
@[simp]
theorem compressed_apply (Q : H₁ →L[ℝ] H₁) (x : H) :
    compressed H₁ Q x = (Q (H₁.orthogonalProjectionOnto x) : H) := rfl

omit [CompleteSpace H] in
/-- A compressed symmetric term is symmetric. -/
theorem compressed_mem_symmetricTerms {Q : H₁ →L[ℝ] H₁} (hQ : Q ∈ symmetricTerms) :
    compressed H₁ Q ∈ symmetricTerms := fun x y => by
  rw [compressed_apply, compressed_apply, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    hQ, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

omit [CompleteSpace H] in
/-- `D` in `H₁`, with its inverse. -/
theorem exists_restrict_inverse (hs : (D : End ℝ H).IsSymmetric) (hinj : Function.Injective D)
    (hmap : ∀ x ∈ H₁, D x ∈ H₁) :
    ∃ D₁ L₁ : H₁ →L[ℝ] H₁, (∀ x, (D₁ x : H) = D x) ∧ (∀ x, L₁ (D₁ x) = x) ∧
      (∀ x, D₁ (L₁ x) = x) ∧ (D₁ : End ℝ H₁).IsSymmetric ∧ L₁ ∈ symmetricTerms ∧
      ∀ x, H₁.orthogonalProjectionOnto (D x) = D₁ (H₁.orthogonalProjectionOnto x) := by
  set D₁ : H₁ →L[ℝ] H₁ := (D ∘L H₁.subtypeL).codRestrict H₁ fun x => hmap x x.2
  have hinj₁ : Function.Injective D₁ := fun x y h => Subtype.ext (hinj (congrArg Subtype.val h))
  set L := LinearEquiv.ofBijective (D₁ : H₁ →ₗ[ℝ] H₁)
    ⟨hinj₁, (D₁ : H₁ →ₗ[ℝ] H₁).surjective_of_injective hinj₁⟩
  have hs₁ : (D₁ : End ℝ H₁).IsSymmetric := fun x y => hs x y
  have hL' : ∀ x, D₁ (L.symm x) = x := fun x => L.apply_symm_apply x
  refine ⟨D₁, L.symm.toLinearMap.toContinuousLinearMap, fun x => rfl,
    fun x => L.symm_apply_apply x, hL', hs₁, fun x y => ?_, fun x => ext_inner_right ℝ fun y => ?_⟩
  · have h : ⟪D₁ (L.symm x), L.symm y⟫ = ⟪L.symm x, D₁ (L.symm y)⟫ := hs₁ _ _
    rw [hL', hL'] at h
    exact h.symm
  · rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    refine (hs x y).trans ?_
    rw [show ⟪D₁ (H₁.orthogonalProjectionOnto x), y⟫ =
      ⟪H₁.orthogonalProjectionOnto x, D₁ y⟫ from hs₁ _ _,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rfl

section Line

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {D₁ L₁ : V →L[ℝ] V}

/-- In finite dimension the flow counts the change in the number of positive eigenvalues. -/
theorem segmentFlow_line (hs₁ : (D₁ : End ℝ V).IsSymmetric) (hL : ∀ x, L₁ (D₁ x) = x)
    (hL' : ∀ x, D₁ (L₁ x) = x) {Qm Qp : V →L[ℝ] V} (hQm : Qm ∈ symmetricTerms)
    (hQp : Qp ∈ symmetricTerms) (hMm : ((L₁ + Qm : V →L[ℝ] V) : End ℝ V).IsSymmetric)
    (hMp : ((L₁ + Qp : V →L[ℝ] V) : End ℝ V).IsSymmetric)
    (hm0 : ∀ k, hMm.eigenvalues rfl k ≠ 0) (hp0 : ∀ k, hMp.eigenvalues rfl k ≠ 0) :
    SpectralFlow.segmentFlow D₁ (fun Q => ContinuousLinearMap.id ℝ V + Q ∘L D₁) Qm Qp =
      (Nat.card {k // 0 < hMp.eigenvalues rfl k} : ℤ) -
        Nat.card {k // 0 < hMm.eigenvalues rfl k} := by
  have hinj₁ : Function.Injective D₁ := fun x y h => by rw [← hL x, h, hL]
  set E : (V →L[ℝ] V) → V →L[ℝ] V := fun Q => ContinuousLinearMap.id ℝ V + Q ∘L D₁
  have hE : ∀ Q ∈ symmetricTerms, SpectralFlow.CompactResolvent D₁ (E Q) := fun Q hQ =>
    compactResolvent_add_comp (isCompactOperator_of_locallyCompactSpace_dom D₁) hs₁ hinj₁ hQ
  set a := ‖L₁‖ + ‖Qm‖ + ‖Qp‖ + 1 with ha
  have ha0 : 0 < a := by positivity
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ‖L₁ + lineMap Qm Qp t‖ < a := fun t ht => by
    have h1 : ‖lineMap Qm Qp t‖ ≤ ‖Qm‖ + ‖Qp‖ := by
      rw [lineMap_apply_module]
      refine (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.1, ht.2])] <;>
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1, ht.2])
    linarith [norm_add_le L₁ (lineMap Qm Qp t)]
  have hinjt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, |c| = a →
      Function.Injective (E (lineMap Qm Qp t) - c • D₁) := fun t ht c hc =>
    (injective_iff_map_eq_zero _).2 fun x hx => by
      by_contra hne
      have hy : 0 < ‖D₁ x‖ := norm_pos_iff.2 fun h0 => hne (hinj₁ (h0.trans (map_zero D₁).symm))
      have h1 : (L₁ + lineMap Qm Qp t) (D₁ x) = c • D₁ x := by
        simp only [E, sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, sub_eq_zero] at hx
        simp only [add_apply, hL, hx]
      have h2 := (L₁ + lineMap Qm Qp t).le_opNorm (D₁ x)
      rw [h1, norm_smul, Real.norm_eq_abs, hc] at h2
      exact absurd (le_of_mul_le_mul_right h2 hy) (not_le.2 (hnorm t ht))
  have hgap : SpectralFlow.IsGapLevel
      (fun t => SpectralFlow.CompactResolvent.toPMap D₁ (E (lineMap Qm Qp t))) 0 1 a :=
    SpectralFlow.CompactResolvent.isGapLevel ha0 (by fun_prop)
      (fun t ht => hE _ (convex_symmetricTerms.lineMap_mem hQm hQp ht))
      fun t ht => ⟨hinjt t ht a (abs_of_pos ha0), hinjt t ht (-a) (by
        rw [abs_neg, abs_of_pos ha0])⟩
  have hcount : ∀ Q : V →L[ℝ] V, ‖L₁ + Q‖ < a →
      ∀ hM : ((L₁ + Q : V →L[ℝ] V) : End ℝ V).IsSymmetric,
        (∀ k, hM.eigenvalues rfl k ≠ 0) →
      SpectralFlow.eigenCount (SpectralFlow.CompactResolvent.toPMap D₁ (E Q)) (Icc 0 a) =
        Nat.card {k // 0 < hM.eigenvalues rfl k} := fun Q hQ hM h0 => by
    rw [SpectralFlow.eigenCount_eq_of_forall_eigenspace LinearMap.id Function.injective_id
        (D := SpectralFlow.CompactResolvent.toPMap D₁ (E Q))
        (T := ((L₁ + Q : V →L[ℝ] V) : End ℝ V).toPMap ⊤) (fun μ _ => ?_),
      SpectralFlow.eigenCount_diagonal_ofReal (hM.eigenvectorBasis rfl).toBasis _
        (hM.eigenvalues rfl) (fun k => by simpa using hM.apply_eigenvectorBasis rfl k),
      ← Nat.card_coe_set_eq]
    · refine Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_)
      simp only [mem_ofPred_eq, mem_Icc]
      refine ⟨fun h => lt_of_le_of_ne h.1 (h0 k).symm, fun h => ⟨h.le, ?_⟩⟩
      have h1 := (L₁ + Q).le_opNorm (hM.eigenvectorBasis rfl k)
      rw [show (L₁ + Q) (hM.eigenvectorBasis rfl k) = _ from hM.apply_eigenvectorBasis rfl k,
        norm_smul, (hM.eigenvectorBasis rfl).orthonormal.1, mul_one, mul_one, RCLike.norm_ofReal,
        abs_of_pos h] at h1
      linarith
    · rw [Submodule.map_id, SpectralFlow.CompactResolvent.eigenspace_toPMap hinj₁]
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_ker, SpectralFlow.mem_eigenspace_toPMap_iff,
        LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, sub_eq_zero, E,
        add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, hL, hx], fun hy => ⟨L₁ y, by rw [hL', hy], hL' y⟩⟩
  rw [SpectralFlow.segmentFlow_eq (hgap.isSpectralFlow zero_le_one)]
  simp only [lineMap_apply_zero, lineMap_apply_one]
  rw [hcount Qp (by simpa using hnorm 1 (by simp)) hMp hp0,
    hcount Qm (by simpa using hnorm 0 (by simp)) hMm hm0]

/-- A family of terms carried by an isometry has the flow of the family it carries. -/
theorem segmentFlow_carried (hD : IsCompactOperator D) (hs : (D : End ℝ H).IsSymmetric)
    (hinj : Function.Injective D) (hs₁ : (D₁ : End ℝ V).IsSymmetric) (hinj₁ : Function.Injective D₁)
    (ι : V →ₗᵢ[ℝ] H) (π : H →L[ℝ] V) (hπ : ∀ x y, ⟪π x, y⟫ = ⟪x, ι y⟫)
    (hι : ∀ v, D (ι v) = ι (D₁ v)) (hπD : ∀ x, π (D x) = D₁ (π x))
    (R : (V →L[ℝ] V) →L[ℝ] (H →L[ℝ] H)) (hR : ∀ Q x, R Q x = ι (Q (π x)))
    {Qm Qp : V →L[ℝ] V} (hQm : Qm ∈ symmetricTerms) (hQp : Qp ∈ symmetricTerms) :
    SpectralFlow.segmentFlow D (fun K => ContinuousLinearMap.id ℝ H + K ∘L D) (R Qm) (R Qp) =
      SpectralFlow.segmentFlow D₁ (fun Q => ContinuousLinearMap.id ℝ V + Q ∘L D₁) Qm Qp := by
  have hπ' : ∀ x, ContinuousLinearMap.adjoint ι.toContinuousLinearMap x = π x := fun x =>
    ext_inner_right ℝ fun y => by
      rw [ContinuousLinearMap.adjoint_inner_left, hπ]
      rfl
  have hsym : ∀ Q ∈ (symmetricTerms : Set (V →L[ℝ] V)), R Q ∈ symmetricTerms := fun Q hQ x y => by
    rw [hR, hR, real_inner_comm, ← hπ, real_inner_comm, hQ, hπ]
  refine Eq.trans ?_ (SpectralFlow.CompactResolvent.segmentFlow_eq_of_blockDiagonal
    (j := D) (j₁ := D₁)
    (S := fun Q => ContinuousLinearMap.id ℝ H + R Q ∘L D)
    (E := fun Q => ContinuousLinearMap.id ℝ V + Q ∘L D₁) ι ι.toContinuousLinearMap π
    hι (fun a => (hπ' _).trans (hπD a)) convex_symmetricTerms
    (fun Q hQ => compactResolvent_add_comp hD hs hinj (hsym Q hQ)) (by fun_prop)
    (fun Q hQ => compactResolvent_add_comp (isCompactOperator_of_locallyCompactSpace_dom D₁) hs₁
      hinj₁ hQ) (ContinuousLinearMap.id ℝ H) (fun Q _ a => ?_) (fun c hc => (hπ' c).trans hc)
    hQm hQp)
  · unfold SpectralFlow.segmentFlow
    simp only [lineMap_apply_module', map_add, map_smul, map_sub]
  · simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hR, hπD,
      map_add, LinearIsometry.coe_toContinuousLinearMap]
    abel

end Line

variable {D₁ L₁ : H₁ →L[ℝ] H₁}

section Restricted

variable (hD₁ : ∀ x : H₁, (D₁ x : H) = D x) (hL : ∀ x, L₁ (D₁ x) = x)
  (hL' : ∀ x, D₁ (L₁ x) = x) (hsL : L₁ ∈ symmetricTerms)
  (hπD : ∀ x, H₁.orthogonalProjectionOnto (D x) = D₁ (H₁.orthogonalProjectionOnto x))
  {Q : ℝ → H₁ →L[ℝ] H₁} {f v : ℝ → H}

omit [CompleteSpace H] in
include hD₁ hL' hsL in
/-- The projection of a solution solves the equation of `H₁`. -/
theorem isWeak_line_of_isWeak
    (h : IsWeak (D : H →ₗ[ℝ] H) (-LinearMap.id) (fun t => -compressed H₁ (Q t)) f v) :
    IsWeak (LinearMap.id : H₁ →ₗ[ℝ] H₁) 0 (fun t => -(L₁ + Q t))
      (fun t => H₁.orthogonalProjectionOnto (f t))
      fun t => H₁.orthogonalProjectionOnto (v t) := fun φ t => by
  have h1 := h ((L₁ φ : H₁) : H) t
  simp only [ContinuousLinearMap.coe_coe, LinearMap.neg_apply, LinearMap.id_apply,
    inner_neg_right, neg_apply, inner_neg_left, compressed_apply, sub_neg_eq_add, ← hD₁, hL'] at h1
  simp only [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h1
  refine h1.congr_deriv ?_
  simp only [LinearMap.id_apply, LinearMap.zero_apply, inner_zero_right, neg_apply,
    inner_neg_left, add_apply, inner_add_left, sub_zero, sub_neg_eq_add]
  rw [hsL (H₁.orthogonalProjectionOnto (v t)) φ]
  ring

omit [CompleteSpace H] in
include hL hsL hπD in
/-- A solution in `H₁` solves the equation. -/
theorem isWeak_of_isWeak_line {f u : ℝ → H₁}
    (h : IsWeak (LinearMap.id : H₁ →ₗ[ℝ] H₁) 0 (fun t => -(L₁ + Q t)) f u) :
    IsWeak (D : H →ₗ[ℝ] H) (-LinearMap.id) (fun t => -compressed H₁ (Q t))
      (fun t => (f t : H)) fun t => (u t : H) := fun φ t => by
  have h1 := h (D₁ (H₁.orthogonalProjectionOnto φ)) t
  simp only [LinearMap.id_apply, LinearMap.zero_apply, inner_zero_right, neg_apply,
    inner_neg_left, add_apply, inner_add_left, sub_zero, hsL (u t), hL] at h1
  simp only [ContinuousLinearMap.coe_coe, LinearMap.neg_apply, LinearMap.id_apply,
    inner_neg_right, neg_apply, inner_neg_left, compressed_apply,
    ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hπD,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  refine h1.congr_deriv ?_
  ring

omit [CompleteSpace H] in
include hD₁ hL hL' hsL hπD in
/-- The index is that of the equation in `H₁`. -/
theorem index_eq_index_line {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hG : IsEndOperator (D : H →ₗ[ℝ] H) (-LinearMap.id) 0 G) :
    index (D : H →ₗ[ℝ] H) (-LinearMap.id) (fun t => -compressed H₁ (Q t)) =
      index (LinearMap.id : H₁ →ₗ[ℝ] H₁) 0 fun t => -(L₁ + Q t) := by
  set π := H₁.orthogonalProjectionOnto
  set S₁ := solutions (LinearMap.id : H₁ →ₗ[ℝ] H₁) 0 fun t => -(L₁ + Q t)
  set R₁ := rightHandSides (LinearMap.id : H₁ →ₗ[ℝ] H₁) 0 fun t => -(L₁ + Q t)
  set S₀ := solutions (D : H →ₗ[ℝ] H) (-LinearMap.id) fun t => -compressed H₁ (Q t)
  set R₀ := rightHandSides (D : H →ₗ[ℝ] H) (-LinearMap.id) fun t => -compressed H₁ (Q t)
  set πc := π.compLeftContinuousBounded ℝ
  set ιc := H₁.subtypeL.compLeftContinuousBounded ℝ
  have hπ : ∀ y : H₁, π (y : H) = y := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
  have hπι : ∀ u : ℝ →ᵇ H₁, πc (ιc u) = u := fun u => DFunLike.ext _ _ fun t => hπ _
  have hhigh : ∀ {f v : ℝ →ᵇ H}, (∀ t, π (v t) = 0) →
      (IsWeak (D : H →ₗ[ℝ] H) (-LinearMap.id) (fun t => -compressed H₁ (Q t)) f v ↔
        IsWeak (D : H →ₗ[ℝ] H) (-LinearMap.id) (fun _ => 0) f v) := fun {f v} hv => by
    refine forall₂_congr fun φ t => ?_
    simp [hv t, π]
  have hfree : compressed H₁ (0 : H₁ →L[ℝ] H₁) = 0 := map_zero _
  have hhom : ∀ {g : ℝ →ᵇ H}, πc g = 0 → ∀ t, π (G g t) = 0 := fun {g} hg t => by
    have h := isWeak_line_of_isWeak (Q := fun _ => 0) hD₁ hL' hsL (by
      simpa only [hfree, neg_zero] using hG.isWeak g)
    have h' := isWeak_of_isWeak_line hL hsL hπD h
    simp only [hfree, neg_zero] at h'
    have h0 : ∀ r, (π (g r) : H) = 0 := fun r => by
      rw [show π (g r) = 0 from DFunLike.congr_fun hg r, Submodule.coe_zero]
    simp only [π] at h0
    simp only [h0] at h'
    exact Subtype.ext (DFunLike.congr_fun (hG.eq_zero (ιc (πc (G g))) h') t)
  let r : S₀ →ₗ[ℝ] S₁ := LinearMap.codRestrict S₁ (πc.toLinearMap ∘ₗ S₀.subtype) fun v => by
    have h := isWeak_line_of_isWeak hD₁ hL' hsL v.2
    simp only [Pi.zero_apply, map_zero] at h
    exact h
  have hr : Function.Bijective r := by
    refine ⟨(injective_iff_map_eq_zero r).2 fun v hv => ?_, fun u => ?_⟩
    · have hπv : ∀ t, π ((v : ℝ →ᵇ H) t) = 0 := fun t =>
        DFunLike.congr_fun (congrArg Subtype.val hv) t
      exact Subtype.ext (hG.eq_zero _ ((hhigh (f := 0) hπv).1 v.2))
    · refine ⟨⟨ιc u, ?_⟩, Subtype.ext (hπι u)⟩
      have h := isWeak_of_isWeak_line hL hsL hπD u.2
      simp only [Pi.zero_apply, ZeroMemClass.coe_zero] at h
      exact h
  have hR : R₀ = R₁.comap πc.toLinearMap := by
    ext f
    refine ⟨fun ⟨v, hv⟩ => ⟨πc v, isWeak_line_of_isWeak hD₁ hL' hsL hv⟩, fun ⟨u, hu⟩ => ?_⟩
    set g := f - ιc (πc f) with hg
    refine ⟨ιc u + G g, ?_⟩
    have h := (isWeak_of_isWeak_line hL hsL hπD hu).add
      ((hhigh (hhom (by rw [hg, map_sub, hπι, sub_self]))).2 (hG.isWeak g))
    have e : f = ιc (πc f) + g := by rw [hg]; abel
    rw [e]
    exact h
  show (finrank ℝ S₀ : ℤ) - finrank ℝ ((ℝ →ᵇ H) ⧸ R₀) =
    (finrank ℝ S₁ : ℤ) - finrank ℝ ((ℝ →ᵇ H₁) ⧸ R₁)
  rw [(LinearEquiv.ofBijective r hr).finrank_eq, hR]
  have hπc : Function.Surjective πc := fun u => ⟨ιc u, hπι u⟩
  have h := (LinearMap.quotKerEquivOfSurjective (R₁.mkQ ∘ₗ πc.toLinearMap)
    (R₁.mkQ_surjective.comp hπc)).finrank_eq
  rw [LinearMap.ker_comp, R₁.ker_mkQ] at h
  rw [h]

include hD₁ hL hL' hπD in
/-- The flow is that of the operators `L₁ + Q` of `H₁`. -/
theorem segmentFlow_compressed (hD : IsCompactOperator D) (hs : (D : End ℝ H).IsSymmetric)
    (hinj : Function.Injective D) {Qm Qp : H₁ →L[ℝ] H₁} (hQm : Qm ∈ symmetricTerms)
    (hQp : Qp ∈ symmetricTerms) (hMm : ((L₁ + Qm : H₁ →L[ℝ] H₁) : End ℝ H₁).IsSymmetric)
    (hMp : ((L₁ + Qp : H₁ →L[ℝ] H₁) : End ℝ H₁).IsSymmetric)
    (hm0 : ∀ k, hMm.eigenvalues rfl k ≠ 0) (hp0 : ∀ k, hMp.eigenvalues rfl k ≠ 0) :
    SpectralFlow.segmentFlow D (fun K => ContinuousLinearMap.id ℝ H + K ∘L D)
        (compressed H₁ Qm) (compressed H₁ Qp) =
      (Nat.card {k // 0 < hMp.eigenvalues rfl k} : ℤ) -
        Nat.card {k // 0 < hMm.eigenvalues rfl k} := by
  have hs₁ : (D₁ : End ℝ H₁).IsSymmetric := fun x y => by
    show ⟪(D₁ x : H), (y : H)⟫ = ⟪(x : H), (D₁ y : H)⟫
    rw [hD₁, hD₁]
    exact hs x y
  rw [segmentFlow_carried hD hs hinj hs₁ (fun x y h => by rw [← hL x, h, hL]) H₁.subtypeₗᵢ
    H₁.orthogonalProjectionOnto
    (fun x y => Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y x)
    (fun v => (hD₁ v).symm) hπD (compressed H₁) (fun Q x => rfl) hQm hQp]
  exact segmentFlow_line hs₁ hL hL' hQm hQp hMm hMp hm0 hp0

end Restricted

/-- **Compressed ends.**  If `D` keeps a space of finite dimension and the ends are terms of it,
index and flow are read there, so one is minus the other. -/
theorem index_compressed (hD : IsCompactOperator D) (hs : (D : End ℝ H).IsSymmetric)
    (hinj : Function.Injective D) (hmap : ∀ x ∈ H₁, D x ∈ H₁) {Qm Qp : H₁ →L[ℝ] H₁}
    (hQm : Qm ∈ symmetricTerms) (hQp : Qp ∈ symmetricTerms)
    (h0m : Function.Injective (ContinuousLinearMap.id ℝ H + compressed H₁ Qm ∘L D))
    (h0p : Function.Injective (ContinuousLinearMap.id ℝ H + compressed H₁ Qp ∘L D)) :
    index (D : H →ₗ[ℝ] H) (-LinearMap.id)
        (-stepPath (compressed H₁ Qm) (compressed H₁ Qp) : ℝ →ᵇ (H →L[ℝ] H)) =
      -SpectralFlow.segmentFlow D (fun K => ContinuousLinearMap.id ℝ H + K ∘L D)
        (compressed H₁ Qm) (compressed H₁ Qp) := by
  obtain ⟨D₁, L₁, hD₁, hL, hL', hs₁, hsL, hπD⟩ := exists_restrict_inverse hs hinj hmap
  obtain ⟨G, hG⟩ := exists_isEndOperator_inverse hD hs hinj (K := 0) (by simp)
    (by rw [ContinuousLinearMap.zero_comp, add_zero]; exact Function.injective_id)
  rw [neg_zero] at hG
  set p : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hBs : ⇑(-stepPath (compressed H₁ Qm) (compressed H₁ Qp)) =
      fun t => -compressed H₁ (lineMap Qm Qp (p t)) := funext fun t => by
    simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, stepPath_apply,
      lineMap_apply_module', map_add, map_smul, map_sub, p]
  have hend : ∀ Q : H₁ →L[ℝ] H₁, Q ∈ symmetricTerms →
      Function.Injective (ContinuousLinearMap.id ℝ H + compressed H₁ Q ∘L D) →
      ∃ hM : ((L₁ + Q : H₁ →L[ℝ] H₁) : End ℝ H₁).IsSymmetric,
        ∀ k, hM.eigenvalues rfl k ≠ 0 := fun Q hQ h0 => by
    have hM : ((L₁ + Q : H₁ →L[ℝ] H₁) : End ℝ H₁).IsSymmetric := fun x y => by
      simp only [ContinuousLinearMap.coe_coe, add_apply, inner_add_left, inner_add_right, hsL x y,
        hQ x y]
    refine ⟨hM, fun k hk => ?_⟩
    have h := hM.apply_eigenvectorBasis rfl k
    rw [hk, RCLike.ofReal_zero, zero_smul] at h
    have hv : L₁ (hM.eigenvectorBasis rfl k) + Q (hM.eigenvectorBasis rfl k) = 0 := h
    have h1 : ((L₁ (hM.eigenvectorBasis rfl k) : H₁) : H) = 0 := h0 (by
      simp [compressed_apply, ← hD₁, hL', ← Submodule.coe_add, hv])
    refine (hM.eigenvectorBasis rfl).orthonormal.ne_zero k ?_
    rw [← hL' (hM.eigenvectorBasis rfl k),
      show L₁ (hM.eigenvectorBasis rfl k) = 0 from Subtype.ext h1, map_zero]
  obtain ⟨hMm, hμ0⟩ := hend Qm hQm h0m
  obtain ⟨hMp, hν0⟩ := hend Qp hQp h0p
  rw [hBs, index_eq_index_line hD₁ hL hL' hsL hπD hG,
    segmentFlow_compressed hD₁ hL hL' hπD hD hs hinj hQm hQp hMm hMp hμ0 hν0,
    index_line (M := fun t => L₁ + lineMap Qm Qp (p t))
      (continuous_const.add (lineMap_continuous.comp (by fun_prop)))
      (Mm := L₁ + Qm) (Mp := L₁ + Qp)
      (fun t ht => by simp [p, min_eq_right (ht.trans zero_le_one), max_eq_left ht])
      (fun t ht => by simp [p, min_eq_left ht])
      (hMm.eigenvectorBasis rfl) (μ := hMm.eigenvalues rfl)
      (fun k => by simpa using hMm.apply_eigenvectorBasis rfl k) hμ0 (hMp.eigenvectorBasis rfl)
      (ν := hMp.eigenvalues rfl) (fun k => by simpa using hMp.apply_eigenvectorBasis rfl k) hν0]
  ring

end FarTopology.InstantonClosed.Cylinder
