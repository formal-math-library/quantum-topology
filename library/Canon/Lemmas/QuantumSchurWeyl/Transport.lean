import Canon.LinearAlgebra.TensorPowerSite
import Canon.Lemmas.Hopf.TensorPowerRep
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Canon.Lemmas.QuantumSchurWeyl.DoubleCentralizer
import Canon.QuantumGroup.GlVector
import Canon.QuantumGroup.JimboRMatrix
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Tensor powers of the vector representation in the basis of words

In the basis of the words, Jimbo's R-matrix on two neighbouring factors is the exchange operator
and the generators of `U_q(gl_N)` act by the Cartan, raising and lowering operators.

* `QuantumSchurWeyl.wordEquiv`: the coordinates in the basis of words.
* `QuantumSchurWeyl.conj_adjacentOperator`, `QuantumSchurWeyl.conj_tensorPowerRep_E` and its
  companions: the operators in these coordinates.
* `QuantumSchurWeyl.map_range_tensorPowerRep`: the image of the quantum group.
* `QuantumSchurWeyl.wordHecke`: the action of the Hecke algebra on the words.
-/

open scoped TensorProduct

namespace QuantumSchurWeyl

open HeckeAlgebraB HeckeAlgebraB.TensorRep QuantumGroup

variable {K : Type*} [Field K] {N n : ℕ} (q : Kˣ)

/-- The coordinate map: a pure tensor goes to the products of the coordinates of its factors. -/
noncomputable def wordCoords (K : Type*) [Field K] (N n : ℕ) :
    (⨂[K]^n (Fin N → K)) →ₗ[K] ((Fin n → Fin N) →₀ K) :=
  PiTensorProduct.lift (∑ f : Fin n → Fin N,
    ((MultilinearMap.mkPiAlgebra K (Fin n) K).compLinearMap fun j =>
      (LinearMap.proj (f j) : (Fin N → K) →ₗ[K] K)).smulRight (bas f))

/-- The coordinates of a pure tensor. -/
theorem wordCoords_tprod (v : Fin n → Fin N → K) :
    wordCoords K N n (PiTensorProduct.tprod K v) = ∑ f, (∏ j, v j (f j)) • bas f := by
  simp [wordCoords]

/-- The coordinates of the tensor of a word. -/
theorem wordCoords_tprod_basis (f : Fin n → Fin N) :
    wordCoords K N n (PiTensorProduct.tprod K fun j => Pi.basisFun K (Fin N) (f j)) = bas f := by
  classical
  rw [wordCoords_tprod, Finset.sum_eq_single f (fun g _ hg => ?_) (by simp)]
  · simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hg
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_smul]

/-- The coordinates of a tensor in the basis of the words. -/
noncomputable def wordEquiv (K : Type*) [Field K] (N n : ℕ) :
    (⨂[K]^n (Fin N → K)) ≃ₗ[K] ((Fin n → Fin N) →₀ K) :=
  LinearEquiv.ofLinearMap (wordCoords K N n)
    (Finsupp.linearCombination K fun f =>
      PiTensorProduct.tprod K fun j => Pi.basisFun K (Fin N) (f j))
    (hom_ext_bas fun f => by
      rw [LinearMap.comp_apply, bas, Finsupp.linearCombination_single, one_smul,
        wordCoords_tprod_basis]
      rfl)
    (PiTensorProduct.ext (Module.Basis.ext_multilinear (fun _ => Pi.basisFun K (Fin N)) fun f => by
      simp [wordCoords_tprod_basis, bas, -Pi.basisFun_apply]))

/-- The coordinates of the tensor of a word. -/
theorem wordEquiv_tprod (f : Fin n → Fin N) :
    wordEquiv K N n (PiTensorProduct.tprod K fun j => Pi.basisFun K (Fin N) (f j)) = bas f :=
  wordCoords_tprod_basis f

/-- The tensor of a word, as the inverse image. -/
theorem wordEquiv_symm_bas (f : Fin n → Fin N) :
    (wordEquiv K N n).symm (bas f) =
      PiTensorProduct.tprod K fun j => Pi.basisFun K (Fin N) (f j) :=
  (LinearEquiv.symm_apply_eq _).2 (wordEquiv_tprod f).symm

/-- The operators on the tensor power, in the basis of words. -/
noncomputable def toWords (K : Type*) [Field K] (N n : ℕ) :
    Module.End K (⨂[K]^n (Fin N → K)) ≃ₐ[K] Module.End K ((Fin n → Fin N) →₀ K) :=
  (wordEquiv K N n).conjAlgEquiv K

/-- An operator in the basis of words, on a word. -/
theorem toWords_bas (x : Module.End K (⨂[K]^n (Fin N → K))) (f : Fin n → Fin N) :
    toWords K N n x (bas f) =
      wordEquiv K N n (x (PiTensorProduct.tprod K fun j => Pi.basisFun K (Fin N) (f j))) := by
  simp [toWords, LinearEquiv.conjAlgEquiv_apply, wordEquiv_symm_bas]

/-- Jimbo's R-matrix on two basis vectors. -/
theorem jimboRMatrix_basis (a b : Fin N) :
    jimboRMatrix q N (Pi.basisFun K (Fin N) a ⊗ₜ[K] Pi.basisFun K (Fin N) b) =
      if a = b then (q : K) • (Pi.basisFun K (Fin N) a ⊗ₜ[K] Pi.basisFun K (Fin N) b)
      else Pi.basisFun K (Fin N) b ⊗ₜ[K] Pi.basisFun K (Fin N) a +
        if b < a then ((q : K) - ((q⁻¹ : Kˣ) : K)) •
          (Pi.basisFun K (Fin N) a ⊗ₜ[K] Pi.basisFun K (Fin N) b) else 0 := by
  rw [← Module.Basis.tensorProduct_apply, jimboRMatrix, Module.Basis.constr_basis]
  simp [Module.Basis.tensorProduct_apply]

/-- Jimbo's R-matrix on the factors `i`, `i + 1` is the exchange of these positions. -/
theorem conj_adjacentOperator (i : Fin (n - 1)) :
    toWords K N n (TensorPower.adjacentOperator K (Fin N → K) n i (jimboRMatrix q N)) =
      exchange (q : K) (posL i) (posR i) := by
  refine hom_ext_bas fun f => ?_
  set u : Fin n := posL i
  set v : Fin n := posR i
  have hne : u ≠ v := Fin.ne_of_val_ne (by simp [u, v, posL, posR])
  have hput : ∀ x y : Fin N, wordEquiv K N n (TensorPower.insertTwo hne
      (fun j => Pi.basisFun K (Fin N) (f j))
      (Pi.basisFun K (Fin N) x ⊗ₜ[K] Pi.basisFun K (Fin N) y)) = bas (put₂ f u v x y) := by
    intro x y
    rw [TensorPower.insertTwo_tmul, ← wordEquiv_tprod]
    congr 2
    funext j
    rw [put₂, ← Function.comp_def (Pi.basisFun K (Fin N)) f, ← Function.comp_update,
      ← Function.comp_update, Function.comp_apply]
  rw [toWords_bas, TensorPower.adjacentOperator_tprod i hne rfl rfl, jimboRMatrix_basis]
  have hs := put₂_swap f hne (f u) (f v)
  rw [put₂_self] at hs
  rcases lt_trichotomy (f u) (f v) with h | h | h
  · rw [exchange_bas_of_lt q.ne_zero h, if_neg h.ne, if_neg h.not_gt, add_zero, hput, hs]
  · rw [exchange_bas_of_eq q.ne_zero h, if_pos h, map_smul, map_smul, hput, put₂_self]
  · rw [exchange_bas_of_gt q.ne_zero h, if_neg h.ne', if_pos h, map_add, map_smul, map_add,
      map_smul, hput, hput, put₂_self, hs, Units.val_inv_eq_inv_val, add_comm]

section Generators

variable (hq : q ^ 2 ≠ 1)

/-- The vector representation of a Cartan element on a basis vector. -/
theorem glVectorRep_K (μ : Fin N → ℤ) (x : Fin N) :
    glVectorRep q N hq (Uq.K K q (glLattice N) μ) (Pi.basisFun K (Fin N) x) =
      ((q ^ μ x : Kˣ) : K) • Pi.basisFun K (Fin N) x := by
  have h : glVectorRep q N hq (Uq.K K q (glLattice N) μ) =
      Matrix.toLinAlgEquiv' (Matrix.diagonal fun a => ((q ^ μ a : Kˣ) : K)) :=
    congrArg Matrix.toLinAlgEquiv' (Uq.lift_K ..)
  rw [h]
  ext b
  simp [Matrix.toLinAlgEquiv'_apply, Pi.single_apply]

/-- The first letter of a simple root. -/
def rootLeft (i : Fin (N - 1)) : Fin N := ⟨i, by omega⟩

/-- The second letter of a simple root. -/
def rootRight (i : Fin (N - 1)) : Fin N := ⟨i + 1, by omega⟩

/-- The vector representation of a raising generator on a basis vector. -/
theorem glVectorRep_E (i : Fin (N - 1)) (x : Fin N) :
    glVectorRep q N hq (Uq.E K q (glLattice N) i) (Pi.basisFun K (Fin N) x) =
      if x = rootRight i then Pi.basisFun K (Fin N) (rootLeft i) else 0 := by
  have h : glVectorRep q N hq (Uq.E K q (glLattice N) i) =
      Matrix.toLinAlgEquiv' (Matrix.single (rootLeft i) (rootRight i) (1 : K)) :=
    congrArg Matrix.toLinAlgEquiv' (Uq.lift_E ..)
  rw [h]
  ext b
  simp only [Pi.basisFun_apply, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.single_apply]
  rcases eq_or_ne x (rootRight i) with hx | hx
  · subst hx
    simp [Pi.single_apply, eq_comm]
  · simp [hx, hx.symm]

/-- The vector representation of a lowering generator on a basis vector. -/
theorem glVectorRep_F (i : Fin (N - 1)) (x : Fin N) :
    glVectorRep q N hq (Uq.F K q (glLattice N) i) (Pi.basisFun K (Fin N) x) =
      if x = rootLeft i then Pi.basisFun K (Fin N) (rootRight i) else 0 := by
  have h : glVectorRep q N hq (Uq.F K q (glLattice N) i) =
      Matrix.toLinAlgEquiv' (Matrix.single (rootRight i) (rootLeft i) (1 : K)) :=
    congrArg Matrix.toLinAlgEquiv' (Uq.lift_F ..)
  rw [h]
  ext b
  simp only [Pi.basisFun_apply, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.single_apply]
  rcases eq_or_ne x (rootLeft i) with hx | hx
  · subst hx
    simp [Pi.single_apply, eq_comm]
  · simp [hx, hx.symm]

/-- The coproduct and the counit of a Cartan element. -/
theorem comul_counit_K (μ : Fin N → ℤ) :
    Bialgebra.counitAlgHom K (Uq K q (glLattice N)) (Uq.K K q (glLattice N) μ) = 1 ∧
      Bialgebra.comulAlgHom K (Uq K q (glLattice N)) (Uq.K K q (glLattice N) μ) =
        Uq.K K q (glLattice N) μ ⊗ₜ[K] Uq.K K q (glLattice N) μ :=
  have h := (Uq.uniqueHopfAlgebra K q (glLattice N)).default.2.2.1 μ
  ⟨h.2.1, h.1⟩

/-- The coproduct and the counit of the raising and lowering generators. -/
theorem comul_counit_EF (i : Fin (N - 1)) :
    (Bialgebra.counitAlgHom K (Uq K q (glLattice N)) (Uq.E K q (glLattice N) i) = 0 ∧
      Bialgebra.comulAlgHom K (Uq K q (glLattice N)) (Uq.E K q (glLattice N) i) =
        Uq.E K q (glLattice N) i ⊗ₜ[K] Uq.K K q (glLattice N) ((glLattice N).root i) +
          1 ⊗ₜ[K] Uq.E K q (glLattice N) i) ∧
    (Bialgebra.counitAlgHom K (Uq K q (glLattice N)) (Uq.F K q (glLattice N) i) = 0 ∧
      Bialgebra.comulAlgHom K (Uq K q (glLattice N)) (Uq.F K q (glLattice N) i) =
        Uq.F K q (glLattice N) i ⊗ₜ[K] 1 +
          Uq.K K q (glLattice N) (-(glLattice N).root i) ⊗ₜ[K] Uq.F K q (glLattice N) i) :=
  have h := (Uq.uniqueHopfAlgebra K q (glLattice N)).default.2.2.2 i
  ⟨⟨h.2.2.1, h.1⟩, h.2.2.2.1, h.2.1⟩

/-- The product of the eigenvalues of a Cartan element at the letters at some positions. -/
theorem prod_zpow_eq (s : Finset (Fin n)) (e : Fin n → ℤ) :
    ∏ j ∈ s, (q : K) ^ e j = (q : K) ^ ∑ j ∈ s, e j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ q.ne_zero, ih]

/-- The value of a simple root at a letter. -/
theorem root_apply (i : Fin (N - 1)) (x : Fin N) :
    (glLattice N).root i x =
      (if x = rootLeft i then 1 else 0) - if x = rootRight i then 1 else 0 := by
  change (Pi.single (rootLeft i) 1 : Fin N → ℤ) x - (Pi.single (rootRight i) 1 : Fin N → ℤ) x = _
  rw [Pi.single_apply, Pi.single_apply]

/-- The pure tensor with eigenvectors at some positions and a changed letter at one. -/
theorem tprod_scaled (f : Fin n → Fin N) (m : Fin n) (y : Fin N) (s : Finset (Fin n))
    (hm : m ∉ s) (e : Fin n → ℤ) (g : Fin n → (Fin N → K))
    (hg : ∀ j, g j = if j = m then Pi.basisFun K (Fin N) y
      else if j ∈ s then (q : K) ^ e j • Pi.basisFun K (Fin N) (f j)
      else Pi.basisFun K (Fin N) (f j)) :
    wordEquiv K N n (PiTensorProduct.tprod K g) =
      (q : K) ^ (∑ j ∈ s, e j) • bas (Function.update f m y) := by
  classical
  have hg' : g = fun j => (if j ∈ s then (q : K) ^ e j else 1) •
      Pi.basisFun K (Fin N) (Function.update f m y j) := by
    funext j
    rw [hg]
    rcases eq_or_ne j m with rfl | hj
    · simp [hm]
    · rw [if_neg hj, Function.update_of_ne hj]
      split_ifs <;> simp
  rw [hg', MultilinearMap.map_smul_univ, map_smul, wordEquiv_tprod, Fintype.prod_ite_mem,
    prod_zpow_eq]

/-- A Cartan generator in the basis of words. -/
theorem conj_tensorPowerRep_K (a : Fin N) :
    toWords K N n (Hopf.tensorPowerRep (glVectorRep q N hq) n
      (Uq.K K q (glLattice N) (Pi.single a 1))) = cartan (q : K) a := by
  refine hom_ext_bas fun f => ?_
  rw [toWords_bas, Hopf.tensorPowerRep_eq_map _ (comul_counit_K q _).1 (comul_counit_K q _).2,
    PiTensorProduct.map_tprod]
  simp only [glVectorRep_K, Units.val_zpow_eq_zpow_val]
  rw [MultilinearMap.map_smul_univ, map_smul, wordEquiv_tprod, prod_zpow_eq, cartan, diagonal_bas,
    ← zpow_natCast, letterCount, Finset.card_filter, Nat.cast_sum]
  simp [Pi.single_apply]

/-- A raising generator in the basis of words. -/
theorem conj_tensorPowerRep_E (i : Fin (N - 1)) :
    toWords K N n (Hopf.tensorPowerRep (glVectorRep q N hq) n (Uq.E K q (glLattice N) i)) =
      raise (q : K) (rootLeft i) (rootRight i) := by
  refine hom_ext_bas fun f => ?_
  rw [toWords_bas, Hopf.tensorPowerRep_right_tprod _ (comul_counit_EF q i).1.1
    (comul_counit_EF q i).1.2, map_sum, raise_bas]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hf : f m = rootRight i
  · rw [if_pos hf, tprod_scaled q f m (rootLeft i) (Finset.Ioi m) (by simp)
      (fun j => (glLattice N).root i (f j))]
    · rw [excess]
      simp only [root_apply]
    · intro j
      rcases lt_trichotomy j m with h | h | h
      · simp [h, h.ne, h.not_gt]
      · subst h
        simp [glVectorRep_E, hf, -Pi.basisFun_apply]
      · simp [h, h.ne', h.not_gt, glVectorRep_K, Units.val_zpow_eq_zpow_val, -Pi.basisFun_apply]
  · rw [if_neg hf, MultilinearMap.map_coord_zero _ m, map_zero]
    simp [glVectorRep_E, hf, -Pi.basisFun_apply]

/-- A lowering generator in the basis of words. -/
theorem conj_tensorPowerRep_F (i : Fin (N - 1)) :
    toWords K N n (Hopf.tensorPowerRep (glVectorRep q N hq) n (Uq.F K q (glLattice N) i)) =
      lower (q : K) (rootLeft i) (rootRight i) := by
  refine hom_ext_bas fun f => ?_
  rw [toWords_bas, Hopf.tensorPowerRep_left_tprod _ (comul_counit_EF q i).2.1
    (comul_counit_EF q i).2.2 (comul_counit_K q _).1 (comul_counit_K q _).2, map_sum, lower_bas]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hf : f m = rootLeft i
  · rw [if_pos hf, tprod_scaled q f m (rootRight i) (Finset.Iio m) (by simp)
      (fun j => -(glLattice N).root i (f j))]
    · rw [excess, Finset.sum_neg_distrib]
      simp only [root_apply]
    · intro j
      rcases lt_trichotomy j m with h | h | h
      · simp [h, h.ne, glVectorRep_K, Units.val_zpow_eq_zpow_val, -Pi.basisFun_apply]
      · subst h
        simp [glVectorRep_F, hf, -Pi.basisFun_apply]
      · simp [h.ne', h.not_gt]
  · rw [if_neg hf, MultilinearMap.map_coord_zero _ m, map_zero]
    simp [glVectorRep_F, hf, -Pi.basisFun_apply]

/-- An inverse of an element of a finite-dimensional subalgebra lies in it. -/
theorem mem_of_mul_eq_one {A : Type*} [Ring A] [Algebra K A] (S : Subalgebra K A)
    [Module.Finite K S] {x y : A} (hx : x ∈ S) (h : y * x = 1) : y ∈ S := by
  let L : S →ₗ[K] S := LinearMap.mulLeft K ⟨x, hx⟩
  have hinj : Function.Injective L := fun a b hab => Subtype.ext (by
    have := congrArg (fun z : S => y * (z : A)) hab
    simpa [L, ← mul_assoc, h] using this)
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 hinj 1
  have hz' : x * (z : A) = 1 := congrArg Subtype.val hz
  rw [show y = (z : A) by rw [← mul_one y, ← hz', ← mul_assoc, h, one_mul]]
  exact z.2

set_option backward.isDefEq.respectTransparency false in
/-- The image of the quantum group is generated by the images of its generators. -/
theorem range_tensorPowerRep :
    (Hopf.tensorPowerRep (glVectorRep q N hq) n).range =
      Algebra.adjoin K (Hopf.tensorPowerRep (glVectorRep q N hq) n ''
        (Set.range (fun a : Fin N => Uq.K K q (glLattice N) (Pi.single a 1)) ∪
          Set.range (Uq.E K q (glLattice N)) ∪ Set.range (Uq.F K q (glLattice N)))) := by
  set π := Hopf.tensorPowerRep (glVectorRep q N hq) n
  set S := Algebra.adjoin K (π '' (Set.range (fun a : Fin N => Uq.K K q (glLattice N)
    (Pi.single a 1)) ∪ Set.range (Uq.E K q (glLattice N)) ∪ Set.range (Uq.F K q (glLattice N))))
  have hgen : ∀ y ∈ Set.range (fun a : Fin N => Uq.K K q (glLattice N) (Pi.single a 1)) ∪
      Set.range (Uq.E K q (glLattice N)) ∪ Set.range (Uq.F K q (glLattice N)), π y ∈ S :=
    fun y hy => Algebra.subset_adjoin (Set.mem_image_of_mem π hy)
  have := Module.Finite.equiv (wordEquiv K N n).symm
  have : Module.Finite K S := Module.Finite.of_injective S.val.toLinearMap Subtype.val_injective
  let G : AddSubgroup (Fin N → ℤ) :=
    { carrier := {μ | π (Uq.K K q (glLattice N) μ) ∈ S}
      zero_mem' := by simp [one_mem]
      add_mem' := fun {μ ν} h h' => by
        simp only [Set.mem_ofPred_eq] at h h' ⊢
        rw [← Uq.K_mul_K, map_mul]
        exact mul_mem h h'
      neg_mem' := fun {μ} (h : π (Uq.K K q (glLattice N) μ) ∈ S) =>
        mem_of_mul_eq_one S (y := π (Uq.K K q (glLattice N) (-μ))) h
          (by rw [← map_mul, Uq.K_neg_mul_K, map_one]) }
  have hG : ∀ μ, μ ∈ G := fun μ => by
    rw [← Finset.univ_sum_single μ]
    refine AddSubgroup.sum_mem _ fun a _ => ?_
    have : Pi.single a (μ a) = μ a • (Pi.single a 1 : Fin N → ℤ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this]
    exact AddSubgroup.zsmul_mem _ (hgen _ (Or.inl (Or.inl ⟨a, rfl⟩))) _
  refine le_antisymm ?_ (Algebra.adjoin_le fun x ⟨y, _, hy⟩ => ⟨y, hy⟩)
  rintro x ⟨y, rfl⟩
  change π y ∈ S
  refine Uq.induction_on (P := fun y => π y ∈ S) y (fun c => ?_)
    (fun i => hgen _ (Or.inl (Or.inr ⟨i, rfl⟩)))
    (fun i => hgen _ (Or.inr ⟨i, rfl⟩)) hG (fun a b ha hb => ?_) fun a b ha hb => ?_
  · rw [AlgHom.commutes]
    exact S.algebraMap_mem c
  · rw [map_add]
    exact add_mem ha hb
  · rw [map_mul]
    exact mul_mem ha hb

/-- In the basis of words the image of the quantum group is the algebra of the first action. -/
theorem map_range_tensorPowerRep :
    (Hopf.tensorPowerRep (glVectorRep q N hq) n).range.map (toWords K N n).toAlgHom =
      actionAlgebra (q : K) := by
  rw [range_tensorPowerRep, AlgHom.map_adjoin, actionAlgebra]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨y, (⟨a, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inl ⟨a, conj_tensorPowerRep_K q hq a⟩
    · exact Or.inr ⟨_, _, rfl, Or.inl (conj_tensorPowerRep_E q hq i)⟩
    · exact Or.inr ⟨_, _, rfl, Or.inr (conj_tensorPowerRep_F q hq i)⟩
  · rintro (⟨a, rfl⟩ | ⟨a, b, hab, h⟩)
    · exact ⟨_, ⟨_, Or.inl (Or.inl ⟨a, rfl⟩), rfl⟩, conj_tensorPowerRep_K q hq a⟩
    · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin (N - 1), a = rootLeft i ∧ b = rootRight i :=
        ⟨⟨a, by omega⟩, rfl, Fin.ext hab⟩
      rcases h with rfl | rfl
      · exact ⟨_, ⟨_, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩, conj_tensorPowerRep_E q hq i⟩
      · exact ⟨_, ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩, conj_tensorPowerRep_F q hq i⟩

end Generators

/-- The quadratic relation of the exchanges. -/
theorem exchange_mul_self (i : Fin (n - 1)) :
    exchange (N := N) (q : K) (posL i) (posR i) * exchange (q : K) (posL i) (posR i) =
      ((q : K) - ((q⁻¹ : Kˣ) : K)) • exchange (q : K) (posL i) (posR i) +
        algebraMap K _ (1 : K) := by
  have h := gen_quadratic ((q : K) * q) (q : K) (fun _ : Fin N => (q : K) * q) rfl
    (fun _ => Or.inl rfl) i
  simp only [exchange, smul_mul_assoc, mul_smul_comm, h, smul_add, smul_smul, map_one,
    Algebra.algebraMap_eq_smul_one, Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp

/-- The action of the Hecke algebra on the words. -/
noncomputable def wordHecke (N n : ℕ) :
    HeckeAlgebraB K ((q : K) - ((q⁻¹ : Kˣ) : K)) 1 n →ₐ[K]
      Module.End K ((Fin n → Fin N) →₀ K) :=
  lift _ 1 (fun i => exchange (q : K) (posL i) (posR i)) (exchange_mul_self q)
    (fun i j hij => by
      simp only [exchange, smul_mul_assoc, mul_smul_comm]
      rw [gen_braid _ _ _ rfl (fun _ => Or.inl rfl) i j hij])
    fun i j hij => by
      simp only [exchange, smul_mul_assoc, mul_smul_comm]
      rw [gen_comm _ _ _ i j hij]

/-- The generators act by exchanges. -/
theorem wordHecke_T (i : Fin (n - 1)) :
    wordHecke q N n (T _ _ i) = exchange (q : K) (posL i) (posR i) :=
  lift_T _ _ _ _ _ _ i

/-- The image of the Hecke algebra is the exchange algebra. -/
theorem range_wordHecke : (wordHecke q N n).range = exchangeAlgebra (q : K) := by
  rw [← Algebra.map_top, ← adjoin_range_T, AlgHom.map_adjoin, exchangeAlgebra]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, _, rfl, wordHecke_T q i⟩
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨_, ⟨⟨u, by omega⟩, rfl⟩, (wordHecke_T q _).trans ?_⟩
    congr 1
    exact Fin.ext (by simp only [posR]; omega)

end QuantumSchurWeyl
