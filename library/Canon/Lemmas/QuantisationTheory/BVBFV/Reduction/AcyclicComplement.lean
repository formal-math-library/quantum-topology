/-
Smaller spaces of residual fields have acyclic complements.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.CriticalSection
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence.Koszul
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HedgehogReduction

/-!
# Acyclic complements of smaller spaces of residual fields

The residual fields of a space are an odd symplectic complex: their differential is the Hamiltonian
vector field of the action.  A matrix exhibits a smaller space of residual fields inside a larger
one exactly if the larger complex is the sum of the image, a copy of the smaller one, and an acyclic
orthogonal complement, and the forms of closed fields keep their classes.

## Main definitions

* `QuantisationTheory.BVBFV.imageComplement`: the orthogonal complement of the image.

## Main results

* `QuantisationTheory.BVBFV.isResidualReduction_iff_exists_acyclic`: smaller spaces of residual fields
  are those with an acyclic complement.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section LinearAlgebra

variable {K X X' : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup X'] [Module K X'] [FiniteDimensional K X'] {d : X →ₗ[K] X} {d' : X' →ₗ[K] X'}
  {f : X' →ₗ[K] X} {C : Submodule K X}

/-- A subspace that a differential keeps is acyclic if and only if its dimension is twice the rank
of the differential on it. -/
theorem forall_exists_eq_iff_finrank (hd : d ∘ₗ d = 0) (hC : ∀ u ∈ C, d u ∈ C) :
    (∀ u ∈ C, d u = 0 → ∃ v ∈ C, d v = u) ↔ finrank K C = 2 * finrank K (C.map d) := by
  let g : C →ₗ[K] C := d.restrict hC
  have hg : LinearMap.range g ≤ LinearMap.ker g := by
    rintro _ ⟨v, rfl⟩
    exact Subtype.ext (LinearMap.congr_fun hd v.1)
  have hr : finrank K (LinearMap.range g) = finrank K (C.map d) := by
    rw [← Submodule.finrank_map_subtype_eq, ← LinearMap.range_comp]
    refine congrArg (fun S : Submodule K X => finrank K S) (Submodule.ext fun u => ⟨?_, ?_⟩)
    · rintro ⟨v, rfl⟩
      exact ⟨v.1, v.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  have hk := g.finrank_range_add_finrank_ker
  have : (∀ u ∈ C, d u = 0 → ∃ v ∈ C, d v = u) ↔ LinearMap.ker g ≤ LinearMap.range g :=
    ⟨fun h u hu => let ⟨v, hv, e⟩ := h u.1 u.2 (congrArg Subtype.val hu)
        ⟨⟨v, hv⟩, Subtype.ext e⟩,
      fun h u hu h0 => let ⟨v, hv⟩ := h (x := ⟨u, hu⟩) (Subtype.ext h0)
        ⟨v.1, v.2, congrArg Subtype.val hv⟩⟩
  rw [this]
  constructor
  · intro h
    have := le_antisymm h hg
    rw [this, hr] at hk
    omega
  · intro h
    exact (Submodule.eq_of_le_of_finrank_le hg (by omega)).ge

/-- The dimensions and ranks of a complex that is the sum of two. -/
theorem finrank_add_of_isCompl (hf : Function.Injective f) (hfd : d ∘ₗ f = f ∘ₗ d')
    (hC : ∀ u ∈ C, d u ∈ C) (h : IsCompl (LinearMap.range f) C) :
    finrank K X = finrank K X' + finrank K C ∧
      finrank K (LinearMap.range d) = finrank K (LinearMap.range d') + finrank K (C.map d) := by
  have h₁ : LinearMap.range d = (LinearMap.range d').map f ⊔ C.map d := by
    rw [← LinearMap.range_comp, ← hfd, LinearMap.range_comp, ← Submodule.map_sup, h.sup_eq_top,
      LinearMap.range_eq_map]
  have h₂ : Disjoint ((LinearMap.range d').map f) (C.map d) :=
    h.disjoint.mono LinearMap.map_le_range (Submodule.map_le_iff_le_comap.2 hC)
  constructor
  · rw [← LinearMap.finrank_range_of_inj hf, Submodule.finrank_add_eq_of_isCompl h]
  · have h₃ := Submodule.finrank_sup_add_finrank_inf_eq ((LinearMap.range d').map f) (C.map d)
    rw [h₂.eq_bot, finrank_bot, add_zero] at h₃
    rw [h₁, h₃, ((LinearMap.range d').equivMapOfInjective f hf).finrank_eq]

end LinearAlgebra

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ}

/-- The orthogonal complement, for the odd symplectic form, of the image of the matrices `M` in the
residual fields of `W`. -/
def imageComplement (W W' : ResidualSpace P) (ι : Type) [Fintype ι]
    (M : Bool → W'.Res → W.Res → ℝ) : Submodule ℝ (Bool × ι × W.Res → ℝ) :=
  (pairingForm W.deg n).orthogonal (LinearMap.range (reductionMatrix W W' ι M).vecMulLinear)

theorem mem_imageComplement_iff {u : Bool × ι × W.Res → ℝ} :
    u ∈ imageComplement W W' ι M ↔
      ∀ x, coordinatePairing n W.deg (x ᵥ* reductionMatrix W W' ι M) u = 0 :=
  ⟨fun h x => h _ ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ => hx ▸ h x⟩

/-- The complement is what the projection kills. -/
theorem mem_imageComplement_iff_vecMul {u : Bool × ι × W.Res → ℝ} :
    u ∈ imageComplement W W' ι M ↔ u ᵥ* projectionMatrix W W' ι M = 0 := by
  rw [mem_imageComplement_iff]
  have h : ∀ x, coordinatePairing n W.deg (x ᵥ* reductionMatrix W W' ι M) u =
      (u ᵥ* (pairingMatrix (ι := ι) n W.deg * (reductionMatrix W W' ι M)ᵀ)) ⬝ᵥ x := fun x => by
    rw [coordinatePairing_symm, coordinatePairing_eq_dotProduct, ← Matrix.mulVec_transpose _ x,
      Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  simp only [h]
  have h' : (u ᵥ* (pairingMatrix (ι := ι) n W.deg * (reductionMatrix W W' ι M)ᵀ)) =
      u ᵥ* projectionMatrix W W' ι M ᵥ* pairingMatrix n W'.deg := by
    rw [Matrix.vecMul_vecMul, projectionMatrix, Matrix.mul_assoc, pairingMatrix_mul_self,
      Matrix.mul_one]
  refine ⟨fun hx => ?_, fun h0 x => by rw [h', h0, Matrix.zero_vecMul, zero_dotProduct]⟩
  have h0 := dotProduct_eq_zero _ hx
  rw [projectionMatrix, ← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]

/-- Every smaller space of residual fields has a homotopy of its complement. -/
theorem exists_isHomotopyTensor (ι : Type) [Fintype ι] (hM : IsResidualReduction W W' M) :
    ∃ c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ, IsHomotopyTensor W W' M c := by
  obtain ⟨m, de, e, f, σ, hdeg, horth, hdual, -, -, -, hdet, -⟩ := exists_frame (ι := ι) hM
  exact ⟨_, isHomotopyTensor_contractionTensor hM σ hdeg horth hdual hdet (fun r s =>
    actionValue_eq_zero W _ _ (fun y => (hdeg r y).1) fun y => (hdeg s y).1) fun _ _ => rfl⟩

/-- The complement of a smaller space of residual fields is acyclic. -/
theorem exists_vecMul_differentialMatrix_eq_of_isResidualReduction (hM : IsResidualReduction W W' M)
    {u : Bool × ι × W.Res → ℝ} (hu : u ∈ imageComplement W W' ι M)
    (h : u ᵥ* differentialMatrix W ι = 0) :
    ∃ v ∈ imageComplement W W' ι M, v ᵥ* differentialMatrix W ι = u := by
  obtain ⟨c, hc⟩ := exists_isHomotopyTensor ι hM
  rw [mem_imageComplement_iff_vecMul] at hu
  have hE : u ᵥ* imageMatrix W W' ι M = 0 := by
    rw [imageMatrix, ← Matrix.vecMul_vecMul, hu, Matrix.zero_vecMul]
  have h₁ := congrArg (u ᵥ* ·) (differentialMatrix_homotopyMatrix hc)
  simp only [Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one, hE, sub_zero,
    ← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul, zero_add] at h₁
  refine ⟨u ᵥ* homotopyMatrix c ᵥ* (1 - imageMatrix W W' ι M), ?_, ?_⟩
  · rw [mem_imageComplement_iff_vecMul, Matrix.vecMul_vecMul, Matrix.sub_mul, Matrix.one_mul,
      imageMatrix, Matrix.mul_assoc, reductionMatrix_mul_projectionMatrix hM, Matrix.mul_one,
      sub_self, Matrix.vecMul_zero]
  · rw [Matrix.vecMul_vecMul, Matrix.sub_mul, Matrix.one_mul, imageMatrix_mul_differentialMatrix hc,
      Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, h₁, hE, sub_zero]

/-- The residual action is graded symmetric. -/
theorem actionValue_vecMul_parityMatrix (v u : Bool × ι × W.Res → ℝ) :
    actionValue W u (v ᵥ* parityMatrix W ι) = actionValue W v u := by
  rw [actionValue_eq_dotProduct, ← Matrix.mulVec_transpose _ v, parityMatrix_transpose,
    Matrix.mulVec_mulVec, ← parityMatrix_mul_actionMatrix, ← actionMatrix_transpose,
    Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, actionValue_eq_dotProduct]

/-- **The differential is the Hamiltonian vector field of the residual action.** -/
theorem coordinatePairing_vecMul_differentialMatrix (v u : Bool × ι × W.Res → ℝ) :
    coordinatePairing n W.deg v (u ᵥ* differentialMatrix W ι) =
      (-1) ^ (n + 1) * actionValue W v u := by
  rw [coordinatePairing_eq_dotProduct, ← Matrix.mulVec_transpose _ u, differentialMatrix_transpose,
    Matrix.mulVec_mulVec, Matrix.mul_smul, ← Matrix.mul_assoc, pairingMatrix_mul_self,
    Matrix.one_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, actionValue_eq_dotProduct]

section Embedding

variable (hdeg : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0)
  (hM : ∀ x y : Bool × ι × W'.Res → ℝ,
    coordinatePairing n W.deg (x ᵥ* reductionMatrix W W' ι M) (y ᵥ* reductionMatrix W W' ι M) =
      coordinatePairing n W'.deg x y)
  (hd : reductionMatrix W W' ι M * differentialMatrix W ι =
    differentialMatrix W' ι * reductionMatrix W W' ι M)

include hM in
/-- The image of a vector that is orthogonal to all images is zero. -/
theorem eq_zero_of_vecMul_mem {x : Bool × ι × W'.Res → ℝ}
    (h : x ᵥ* reductionMatrix W W' ι M ∈ imageComplement W W' ι M) : x = 0 :=
  eq_zero_of_coordinatePairing_eq_zero (n := n) W'.deg fun y => by
    rw [coordinatePairing_symm, ← hM, mem_imageComplement_iff.1 h]

include hM in
/-- An embedding with its odd symplectic form has a complement. -/
theorem isCompl_imageComplement :
    IsCompl (LinearMap.range (reductionMatrix W W' ι M).vecMulLinear)
      (imageComplement W W' ι M) := by
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
    fun v w h => (coordinatePairing_symm W.deg w v).trans h).2 (Submodule.disjoint_def.2 ?_)
  rintro _ ⟨x, rfl⟩ h
  rw [eq_zero_of_vecMul_mem hM h, map_zero]

include hdeg in
/-- An embedding keeps the parities. -/
theorem vecMul_parityMatrix_vecMul (x : Bool × ι × W'.Res → ℝ) :
    x ᵥ* parityMatrix W' ι ᵥ* reductionMatrix W W' ι M =
      x ᵥ* reductionMatrix W W' ι M ᵥ* parityMatrix W ι := by
  funext ⟨k, i, r⟩
  rw [vecMul_reductionMatrix_apply, parityMatrix, parityMatrix, Matrix.vecMul_diagonal,
    vecMul_reductionMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : W.deg r = W'.deg t
  · simp only [Matrix.vecMul_diagonal, coordinateDegree, h]
    ring
  · simp [hdeg k t r h]

include hdeg hd in
/-- The complement is a subcomplex. -/
theorem vecMul_differentialMatrix_mem {u : Bool × ι × W.Res → ℝ}
    (hu : u ∈ imageComplement W W' ι M) :
    u ᵥ* differentialMatrix W ι ∈ imageComplement W W' ι M := by
  rw [mem_imageComplement_iff] at hu ⊢
  intro x
  have h := hu (x ᵥ* parityMatrix W' ι ᵥ* differentialMatrix W' ι)
  rw [Matrix.vecMul_vecMul _ (differentialMatrix W' ι), ← hd, ← Matrix.vecMul_vecMul,
    vecMul_parityMatrix_vecMul hdeg, coordinatePairing_symm,
    coordinatePairing_vecMul_differentialMatrix, actionValue_vecMul_parityMatrix] at h
  rwa [coordinatePairing_vecMul_differentialMatrix]

include hdeg hM hd in
/-- The complement of an embedded complex is acyclic if and only if the dimensions and the ranks of
the differentials match. -/
theorem forall_exists_vecMul_differentialMatrix_eq_iff :
    (∀ u ∈ imageComplement W W' ι M, u ᵥ* differentialMatrix W ι = 0 →
      ∃ v ∈ imageComplement W W' ι M, v ᵥ* differentialMatrix W ι = u) ↔
    Fintype.card (Bool × ι × W.Res) + 2 * (differentialMatrix W' ι).rank =
      Fintype.card (Bool × ι × W'.Res) + 2 * (differentialMatrix W ι).rank := by
  have hC := fun u (hu : u ∈ imageComplement W W' ι M) => vecMul_differentialMatrix_mem hdeg hd hu
  have h₁ := forall_exists_eq_iff_finrank (d := (differentialMatrix W ι).vecMulLinear)
    (LinearMap.ext fun v => by simp [Matrix.vecMul_vecMul, differentialMatrix_mul_self]) hC
  obtain ⟨h₂, h₃⟩ := finrank_add_of_isCompl (d := (differentialMatrix W ι).vecMulLinear)
    (d' := (differentialMatrix W' ι).vecMulLinear) (f := (reductionMatrix W W' ι M).vecMulLinear)
    ((injective_iff_map_eq_zero _).2 fun x hx => eq_zero_of_vecMul_mem hM (by
      rw [← Matrix.vecMulLinear_apply, hx]; exact zero_mem _))
    (LinearMap.ext fun v => by simp [Matrix.vecMul_vecMul, hd]) hC (isCompl_imageComplement hM)
  rw [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at h₂
  rw [range_vecMulLinear, range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row,
    ← Matrix.rank_eq_finrank_span_row] at h₃
  refine h₁.trans ?_
  omega

include hdeg hM hd in
/-- **The complement of an embedded complex is acyclic**: both have the cohomology of the
manifold. -/
theorem exists_vecMul_differentialMatrix_eq {u : Bool × ι × W.Res → ℝ}
    (hu : u ∈ imageComplement W W' ι M) (h : u ᵥ* differentialMatrix W ι = 0) :
    ∃ v ∈ imageComplement W W' ι M, v ᵥ* differentialMatrix W ι = u := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := P)
  obtain ⟨c⟩ := nonempty_residualBases gf
  have key {V : ResidualSpace P} {N} (hN : IsResidualReduction V (ResidualSpace.ofBases c) N) :=
    (forall_exists_vecMul_differentialMatrix_eq_iff (ι := ι) hN.1
      (fun x y => (coordinatePairing_vecMul hN x y).1)
      (componentMatrix_mul_differentialMatrix hN)).1
      fun u hu h => exists_vecMul_differentialMatrix_eq_of_isResidualReduction hN hu h
  obtain ⟨N, hN⟩ := exists_isResidualReduction_ofBases (W := W) c
  obtain ⟨N', hN'⟩ := exists_isResidualReduction_ofBases (W := W') c
  refine (forall_exists_vecMul_differentialMatrix_eq_iff hdeg hM hd).2 ?_ u hu h
  have h₁ := key hN
  have h₂ := key hN'
  omega

end Embedding

/-- **A smaller space of residual fields is one with an acyclic complement**: `M` exhibits `W'`
inside `W` if and only if

* it embeds the residual fields of `W'` into those of `W`, keeping the degrees, the odd symplectic
  form and the differential, which is the Hamiltonian vector field of the action;
* the residual fields of `W` are the sum of the image and of an orthogonal complement that is an
  acyclic complex;
* the forms of closed residual fields of `W'` and of their images have the same classes.

The second condition follows from the first. -/
theorem isResidualReduction_iff_exists_acyclic [Nonempty ι] :
    IsResidualReduction W W' M ↔
      ((∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0) ∧
        (∀ x y : Bool × ι × W'.Res → ℝ, coordinatePairing n W.deg (x ᵥ* reductionMatrix W W' ι M)
          (y ᵥ* reductionMatrix W W' ι M) = coordinatePairing n W'.deg x y) ∧
        reductionMatrix W W' ι M * differentialMatrix W ι =
          differentialMatrix W' ι * reductionMatrix W W' ι M) ∧
      (∃ C : Submodule ℝ (Bool × ι × W.Res → ℝ),
        IsCompl (LinearMap.range (reductionMatrix W W' ι M).vecMulLinear) C ∧
        (∀ u ∈ C, ∀ x, coordinatePairing n W.deg (x ᵥ* reductionMatrix W W' ι M) u = 0) ∧
        (∀ u ∈ C, u ᵥ* differentialMatrix W ι ∈ C) ∧
        ∀ u ∈ C, u ᵥ* differentialMatrix W ι = 0 → ∃ v ∈ C, v ᵥ* differentialMatrix W ι = u) ∧
      ∀ (q : ℕ) (a : W'.Res → ℝ) (α α' : P.closedA q), IsHomogeneous W' q a →
        α.1 = formA W q (fun r => ∑ t, a t * M true t r) → α'.1 = formA W' q a →
          P.classA q α = P.classA q α' := by
  constructor
  · intro hM
    have h₁ := fun x y => (coordinatePairing_vecMul (ι := ι) hM x y).1
    have h₂ := componentMatrix_mul_differentialMatrix (ι := ι) hM
    exact ⟨⟨hM.1, h₁, h₂⟩, ⟨imageComplement W W' ι M, isCompl_imageComplement h₁,
      fun u hu => mem_imageComplement_iff.1 hu,
      fun u hu => vecMul_differentialMatrix_mem hM.1 h₂ hu,
      fun u hu h => exists_vecMul_differentialMatrix_eq hM.1 h₁ h₂ hu h⟩, fun q a α α' ha hα hα' =>
        hM.2.2.2.2.1 q a α' α ha fun x w => ⟨by rw [hα', formA_apply], by rw [hα, formA_apply]⟩⟩
  · rintro ⟨⟨hdeg, h₁, h₂⟩, -, h₃⟩
    refine isResidualReduction_of_fibration (ι := ι) hdeg (fun g x => ?_) (fun g h x w => ?_) h₃
    · refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_coordinatePairing_eq_zero (n := n) W'.deg
        fun y => ?_))
      rw [coordinatePairing_symm, ← pairingForm_apply, map_sub, pairingForm_apply,
        pairingForm_apply, sub_eq_zero, ← h₁ y x.1]
      exact (coordinatePairing_vecMul_left hdeg y _).symm
    · refine mul_left_cancel₀ (pow_ne_zero (n + 1) (neg_ne_zero.2 (one_ne_zero (α := ℝ)))) ?_
      rw [← actionValue_vecMul_parityMatrix, ← vecMul_parityMatrix_vecMul hdeg,
        ← coordinatePairing_vecMul_differentialMatrix,
        Matrix.vecMul_vecMul _ (reductionMatrix _ _ _ _), h₂, ← Matrix.vecMul_vecMul,
        coordinatePairing_symm, coordinatePairing_vecMul_left hdeg, coordinatePairing_symm,
        coordinatePairing_vecMul_differentialMatrix, actionValue_vecMul_parityMatrix]
      rfl

end QuantisationTheory.BVBFV
