import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.SatakeTheory.VacuumChart.Frames
import Canon.Lemmas.SatakeTheory.VacuumChart.Weights

/-!
# Rows of a weight with one line of vectors

Let a torsor be induced from a torsor of a split torus with a section. For a weight of a
representation whose weight space is a line, the rows of this weight are the functions on the base.
An adjoint row of such a weight acts, at the section, through a multiple of the weight vector.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsWeightLine`: a weight vector and the form dual to it.
* `SatakeTheory.CoarseFunctor.rowValue`: the function of a row.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isWeightLine`
* `SatakeTheory.CoarseFunctor.IsWeightLine.eq_zero`,
  `SatakeTheory.CoarseFunctor.IsWeightLine.exists_rowValue_eq`: rows of the weight are functions.
* `SatakeTheory.CoarseFunctor.IsWeightLine.apply_adjointDerivation`
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction WithConv
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact adjointComodule antipode)
open LanglandsSpectral (HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B]

/-- A weight of a torus in a matrix of coefficients whose weight space is a line: `ε` is a vector of
this weight and `l` the linear form that is one on it and zero on the other weights. -/
structure IsWeightLine (π : H →ₐc[k] AddMonoidAlgebra k Λ) {m : ℕ} (d : Fin m → Fin m → H) (α : Λ)
    (ε l : Fin m → k) : Prop where
  /-- The vector has the weight. -/
  sum_vector : ∀ i, ∑ j, ε j • π (d i j) = ε i • AddMonoidAlgebra.single α 1
  /-- The form has the weight. -/
  sum_form : ∀ j, ∑ i, l i • π (d i j) = l j • AddMonoidAlgebra.single α 1
  /-- The projection to the weight is the product of the form and the vector. -/
  coefficient : ∀ i j, characterCoefficient k α (π (d i j)) = ε i * l j
  /-- The form is one on the vector. -/
  sum_mul : ∑ i, l i * ε i = 1

section Comodule

variable {m : ℕ} {M : FDComod k H} {b : Module.Basis (Fin m) k M} {d : Fin m → Fin m → H}
  (hd : ∀ j, M.coact (b j) = ∑ i, b i ⊗ₜ d i j) {π : H →ₐc[k] AddMonoidAlgebra k Λ}

include hd in
omit [AddCommGroup Λ] in
/-- The matrix of a coaction is a matrix of coefficients. -/
theorem isComatrix_of_coact : FDComod.IsComatrix (k := k) d := by
  have h : d = FDComod.coeff M b := by
    refine funext₂ fun i j ↦ ?_
    have h := congrArg (FDComod.coordTensor b H i) (hd j)
    simp only [map_sum, FDComod.coordTensor_basis_tmul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at h
    exact h.symm
  exact h ▸ FDComod.isComatrix_coeff M b

include hd in
/-- A line of weight vectors in a comodule. -/
theorem exists_isWeightLine {α : Λ} {E : M} (hE : E ≠ 0) (hEα : E ∈ FDComod.weightSpace π M α)
    (hα : ∀ ξ ∈ FDComod.weightSpace π M α, ∃ c : k, c • E = ξ) :
    ∃ l, IsWeightLine π d α (b.repr E) l := by
  classical
  have hc := LanglandsSpectral.isComatrix_comp π (isComatrix_of_coact hd)
  choose l hl using fun j ↦ hα _ (FDComod.act_weightFunctional_mem π M α (b j))
  have h₁ (i j) : characterCoefficient k α (π (d i j)) = b.repr E i * l j := by
    have h := congrArg (b.repr · i) (hl j)
    rw [FDComod.act_apply, hd] at h
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, b.repr_self,
      Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [mul_comm, h]
    rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr E i ≠ 0 := by
    by_contra! h
    exact hE (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  have h₂ : ∑ i, l i * b.repr E i = 1 := by
    have h := FDComod.act_weightFunctional_eq π M hEα α
    rw [if_pos rfl, ← b.sum_repr E, map_sum] at h
    simp only [map_smul, ← hl, smul_smul] at h
    rw [← Finset.sum_smul, b.sum_repr] at h
    have h := smul_left_injective k hE (h.trans (one_smul k E).symm)
    simpa only [mul_comm] using h
  obtain ⟨j₀, hj₀⟩ : ∃ j, l j ≠ 0 := by
    by_contra! h
    simp [h] at h₂
  refine ⟨l, fun i ↦ ?_, fun j ↦ ?_, h₁, h₂⟩
  · have h := rid_lTensor_characterCoefficient α (π (d i j₀))
    rw [hc.1, map_sum, map_sum, h₁] at h
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, h₁, mul_comm _ (l j₀), mul_smul] at h
    rw [← Finset.smul_sum] at h
    exact smul_right_injective _ hj₀ h
  · have h := lid_rTensor_characterCoefficient α (π (d i₀ j))
    rw [hc.1, map_sum, map_sum, h₁] at h
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, h₁, mul_smul] at h
    rw [← Finset.smul_sum] at h
    exact smul_right_injective _ hi₀ h

end Comodule

/-- The functions of a weight on a torsor of a split torus with a section are multiples of one that
is one on the section. -/
theorem exists_torusWeight {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} (s : U.A →ₐ[B] B) (χ : Λ) :
    ∃ u ∈ torusWeight U χ, s u = 1 ∧ ∀ v ∈ torusWeight U χ, v = s v • u := by
  obtain ⟨φ, hφ⟩ := AffineTorsor.exists_hom_unit_of_section U s
  have h (v : U) (hv : v ∈ torusWeight U χ) :
      v = s v • φ.toAlgHom (AddMonoidAlgebra.single χ 1) := by
    have h := (DFunLike.congr_fun hφ v).symm
    rw [RightComodule.IsAlgebraCoaction.act_apply, show U.coaction.coact v = _ from hv,
      Algebra.TensorProduct.lift_tmul] at h
    exact h.trans (Algebra.smul_def _ _).symm
  have hu : φ.toAlgHom (AddMonoidAlgebra.single χ 1) ∈ torusWeight U χ := by
    refine (φ.isEquivariant.apply (AddMonoidAlgebra.single χ 1)).symm.trans ?_
    rw [show (AffineTorsor.unit k (AddMonoidAlgebra k Λ)).coaction.coact
      (AddMonoidAlgebra.single χ 1) = AddMonoidAlgebra.single χ 1 ⊗ₜ AddMonoidAlgebra.single χ 1
      from (AddMonoidAlgebra.comul_single χ 1).trans (by simp)]
    rfl
  refine ⟨_, hu, ?_, h⟩
  have h := h _ hu
  have h₁ : IsUnit (φ.toAlgHom (AddMonoidAlgebra.single χ 1)) :=
    (IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-χ) 1) (by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl)).map φ.toAlgHom
  have h₂ : algebraMap B U.A (s (φ.toAlgHom (AddMonoidAlgebra.single χ 1))) = 1 :=
    h₁.mul_right_cancel (by rw [one_mul, ← Algebra.smul_def, ← h])
  simpa using congrArg s h₂

namespace IsWeightLine

variable {π : H →ₐc[k] AddMonoidAlgebra k Λ} {m : ℕ} {d : Fin m → Fin m → H} {α : Λ}
  {ε l : Fin m → k} (h : IsWeightLine π d α ε l) {T : AffineTorsor k H B}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong π (AlgHom.id k B) T U)

/-- The coefficient of a character after the antipode is that of the opposite character. -/
theorem _root_.SatakeTheory.CoarseFunctor.characterCoefficient_antipode (χ : Λ)
    (a : AddMonoidAlgebra k Λ) :
    characterCoefficient k (-χ) (antipode k a) = characterCoefficient k χ a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single ψ c =>
    rw [AddMonoidAlgebra.antipode_single, characterCoefficient_single, characterCoefficient_single]
    by_cases h : ψ = χ <;> simp [h]

/-- Rows of the opposite matrix, on the torsor of the torus. -/
theorem coact_toAlgHom (v : T.rows fun i j ↦ antipode k (d j i)) (j : Fin m) :
    U.coaction.coact (r.toAlgHom ((v : Fin m → T) j)) =
      ∑ i, r.toAlgHom ((v : Fin m → T) i) ⊗ₜ antipode k (π (d j i)) := by
  refine ((RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (r.comp_mem_rows v.2) j).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Hopf.bialgHom_antipode]
  rfl

include h in
/-- The form carries rows to functions of the opposite weight. -/
theorem sum_mem_torusWeight (v : T.rows fun i j ↦ antipode k (d j i)) :
    ∑ i, l i • r.toAlgHom ((v : Fin m → T) i) ∈ torusWeight U (-α) := by
  show U.coaction.coact _ = _
  have h₁ (i) : ∑ j, l j • antipode k (π (d j i)) = l i • AddMonoidAlgebra.single (-α) (1 : k) := by
    have := congrArg (antipode k) (h.sum_form i)
    simpa [AddMonoidAlgebra.antipode_single] using this
  simp only [map_sum, map_smul, coact_toAlgHom r v, Finset.smul_sum]
  rw [Finset.sum_comm, sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← tmul_smul, ← tmul_sum, h₁, smul_tmul]

include h in
/-- Rows of the opposite weight are multiples of the vector. -/
theorem toAlgHom_eq {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r _ (-α))
    (j : Fin m) : r.toAlgHom ((v : Fin m → T) j) =
      ε j • ∑ i, l i • r.toAlgHom ((v : Fin m → T) i) := by
  have h₁ := congrArg (fun z ↦ TensorProduct.rid k _ ((characterCoefficient k (-α)).lTensor _ z))
    ((coact_toAlgHom r v j).symm.trans (hv j))
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, characterCoefficient_antipode,
    h.coefficient, characterCoefficient_single, if_true, one_smul, mul_smul] at h₁
  rw [← h₁, Finset.smul_sum]

include h in
/-- Multiples of the vector by functions of the opposite weight are rows. -/
theorem exists_weightRows (hd : FDComod.IsComatrix (k := k) d) {u : U}
    (hu : u ∈ torusWeight U (-α)) : ∃ v : T.rows fun i j ↦ antipode k (d j i),
      v ∈ weightRows r _ (-α) ∧ ∀ j, r.toAlgHom ((v : Fin m → T) j) = ε j • u := by
  have h₁ (i) : ∑ j, ε j • antipode k (π (d i j)) = ε i • AddMonoidAlgebra.single (-α) (1 : k) := by
    have := congrArg (antipode k) (h.sum_vector i)
    simpa [AddMonoidAlgebra.antipode_single] using this
  have hu : U.coaction.coact u = _ := hu
  obtain ⟨v, hv⟩ := (r.bijective_mapRows hd.transpose_antipode).2 ⟨fun j ↦ ε j • u,
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ by
      simp only [map_smul, hu, Hopf.bialgHom_antipode, smul_tmul, ← tmul_sum, h₁]
      exact (tmul_smul _ _ _).symm⟩
  have hv (j) : r.toAlgHom ((v : Fin m → T) j) = ε j • u := congrFun (congrArg Subtype.val hv) j
  refine ⟨v, fun j ↦ ?_, hv⟩
  rw [hv]
  show U.coaction.coact _ = _
  rw [map_smul, hu, smul_tmul']

end IsWeightLine

section Value

variable {π : H →ₐc[k] AddMonoidAlgebra k Λ} {m : ℕ} {c d : Fin m → Fin m → H} {α : Λ}
  {ε l : Fin m → k} {T : AffineTorsor k H B}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong π (AlgHom.id k B) T U)

/-- The value of a linear form on a row, at a section. -/
def rowValue (s : U.A →ₐ[B] B) (l : Fin m → k) : T.rows c →ₗ[B] B where
  toFun v := s (∑ i, l i • r.toAlgHom ((v : Fin m → T) i))
  map_add' v w := by
    rw [← map_add, ← Finset.sum_add_distrib]
    refine congrArg s (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Submodule.coe_add, Pi.add_apply, map_add, smul_add]
  map_smul' b v := by
    rw [RingHom.id_apply, ← map_smul, Finset.smul_sum]
    refine congrArg s (Finset.sum_congr rfl fun i _ ↦ ?_)
    have h : r.toAlgHom (((b • v : T.rows c) : Fin m → T) i) =
        b • r.toAlgHom ((v : Fin m → T) i) := by
      simp [Algebra.smul_def, r.map_algebraMap]
    rw [h, smul_comm]

/-- The value is that of the form. -/
theorem rowValue_apply (s : U.A →ₐ[B] B) (l : Fin m → k) (v : T.rows c) :
    rowValue r s l v = s (∑ i, l i • r.toAlgHom ((v : Fin m → T) i)) :=
  rfl

/-- Rows of the weight are determined by their values. -/
theorem IsWeightLine.eq_zero (h : IsWeightLine π d α ε l) (hd : FDComod.IsComatrix (k := k) d)
    (s : U.A →ₐ[B] B) {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r _ (-α))
    (h₀ : rowValue r s l v = 0) : v = 0 := by
  obtain ⟨u, -, -, hu⟩ := exists_torusWeight s (-α)
  have h₁ := hu _ (h.sum_mem_torusWeight r v)
  rw [← rowValue_apply, h₀, zero_smul] at h₁
  refine (r.bijective_mapRows hd.transpose_antipode).1 (Subtype.ext (funext fun j ↦ ?_))
  rw [map_zero]
  exact (h.toAlgHom_eq r hv j).trans (by rw [h₁, smul_zero]; rfl)

/-- Every function on the base is the value of a row of the weight. -/
theorem IsWeightLine.exists_rowValue_eq (h : IsWeightLine π d α ε l)
    (hd : FDComod.IsComatrix (k := k) d) (s : U.A →ₐ[B] B) (b : B) :
    ∃ v ∈ weightRows r (fun i j ↦ antipode k (d j i)) (-α), rowValue r s l v = b := by
  obtain ⟨u, hu, hs, -⟩ := exists_torusWeight s (-α)
  obtain ⟨v, hv, hvu⟩ := h.exists_weightRows r hd (Submodule.smul_mem _ b hu)
  refine ⟨v, hv, ?_⟩
  simp only [rowValue_apply, hvu, smul_smul]
  rw [← Finset.sum_smul, h.sum_mul, one_smul, map_smul, hs, smul_eq_mul, mul_one]

end Value

section Derivation

variable [Algebra.FiniteType k H] {π : H →ₐc[k] AddMonoidAlgebra k Λ} {m : ℕ}
  {b : Module.Basis (Fin m) k (PointDerivation k H)} {d : Fin m → Fin m → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {α : Λ} {l : Fin m → k}
  {E : PointDerivation k H} (h : IsWeightLine π d α (b.repr E) l)
  {T : AffineTorsor k H B} {U : AffineTorsor k (AddMonoidAlgebra k Λ) B}
  (r : HomAlong π (AlgHom.id k B) T U)

include h in
/-- At a section, the derivation of a row of the line acts through the tangent vector. -/
theorem IsWeightLine.apply_adjointDerivation (s : U.A →ₐ[B] B)
    {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r _ (-α)) (a : T) :
    s (r.toAlgHom ((adjointDerivation T hd v).1 a)) = rowValue r s l v *
      s (r.toAlgHom (T.coaction.convAction (toConv (PointDerivation.toForm k H E)) a)) := by
  have h₁ (f : H) : r.toAlgHom (formOfRow b (v : Fin m → T) f) = PointDerivation.toForm k H E f •
      ∑ i, l i • r.toAlgHom ((v : Fin m → T) i) := by
    rw [formOfRow_apply, map_sum, ← b.sum_repr E, map_sum, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, h.toAlgHom_eq r hv j, map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul,
      mul_comm]
  rw [adjointDerivation_apply, convAction_apply]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul x f =>
    rw [formPairing_tmul, map_mul, h₁, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
      rowValue_apply, ← map_mul, mul_smul_comm, mul_smul_comm, mul_comm]

end Derivation

end SatakeTheory.CoarseFunctor
