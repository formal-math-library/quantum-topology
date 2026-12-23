import Canon.VerlindeSL.Category
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The quantum trace on comodules of `O_q(SL_n)`

Supporting lemmas for `VerlindeSL.Ver`: the pivot character and its action on comodules, the
quantum trace of identities and of tensor products, and the first consequences of negligibility.

## Main results

* `VerlindeSL.pivotWeight_eq_zpow`: the diagonal entries of the pivot are `q ^ (n - 1 - 2 i)`.
* `VerlindeSL.pivotMap_tensor`: the pivot acts on a tensor product by the tensor product of its
  actions.
* `VerlindeSL.quantumTrace_tensorHom`: the quantum trace is multiplicative for tensor products.
* `VerlindeSL.quantumTrace_id_vectorComodule`: the quantum dimension of the vector comodule is
  `∑ i, q ^ (n - 1 - 2 i)`.
* `VerlindeSL.tiltingTrace_comp_eq_zero_of_mem`: a negligible morphism `f` satisfies
  `tr_q (f ≫ g) = 0` for all `g`.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The `i`-th diagonal entry of the pivot is `q ^ (n - 1 - 2 i)`. -/
theorem pivotWeight_eq_zpow (i : Fin n) :
    pivotWeight q n i = (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) := by
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  have hi : (i : ℕ) + 1 ≤ n := i.isLt
  unfold pivotWeight
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hq]
  congr 1
  omega

/-- The pivot acts on the unit comodule as the identity. -/
theorem pivotMap_unit : pivotMap (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) = LinearMap.id := by
  ext
  change TensorProduct.rid ℂ ℂ
      ((pivot q n).toLinearMap.lTensor ℂ ((1 : ℂ) ⊗ₜ[ℂ] (1 : (OqSL ℂ q n).1))) = 1
  simp

/-- The pivot acts on a tensor product of comodules by the tensor product of its actions. -/
theorem pivotMap_tensor (X Y : FDComod ℂ (OqSL ℂ q n).1) :
    pivotMap (X ⊗ Y) = TensorProduct.map (pivotMap X) (pivotMap Y) := by
  have key : ∀ (u : X ⊗[ℂ] ℂ) (v : Y ⊗[ℂ] ℂ),
      TensorProduct.rid ℂ (X ⊗[ℂ] Y) (FDComod.mulTensor ℂ X Y ℂ (u ⊗ₜ[ℂ] v)) =
        TensorProduct.rid ℂ X u ⊗ₜ[ℂ] TensorProduct.rid ℂ Y v := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul y b =>
        simp only [FDComod.mulTensor_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul_smul,
          mul_comm a b]
      | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  apply TensorProduct.ext'
  intro x y
  have h := LinearMap.congr_fun
    (FDComod.lTensor_comp_mulTensor (k := ℂ) (M := X) (N := Y) (pivot q n))
    (X.coact x ⊗ₜ[ℂ] Y.coact y)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at h
  change TensorProduct.rid ℂ (X ⊗[ℂ] Y) ((pivot q n).toLinearMap.lTensor (X ⊗[ℂ] Y)
    (FDComod.mulTensor ℂ X Y (OqSL ℂ q n).1 (X.coact x ⊗ₜ[ℂ] Y.coact y))) = _
  rw [h, key]
  rfl

/-- The quantum trace of a tensor product of endomorphisms is the product of the quantum
traces. -/
theorem quantumTrace_tensorHom {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ X) (g : Y ⟶ Y) :
    quantumTraceB (X ⊗ Y) (f ⊗ₘ g) = quantumTraceB X f * quantumTraceB Y g := by
  rw [quantumTrace_apply, quantumTrace_apply, quantumTrace_apply, pivotMap_tensor]
  change LinearMap.trace ℂ (X ⊗[ℂ] Y) (TensorProduct.map (pivotMap X) (pivotMap Y) ∘ₗ
    TensorProduct.map (FDComod.Hom.toLinearMap f) (FDComod.Hom.toLinearMap g)) = _
  rw [← TensorProduct.map_comp, LinearMap.trace_tensorProduct']

/-- The quantum trace of the identity of the unit comodule is `1`. -/
theorem quantumTrace_id_unit :
    quantumTraceB (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) (𝟙 _) = 1 := by
  rw [quantumTrace_apply, pivotMap_unit, FDComod.toLinearMap_id, LinearMap.comp_id]
  change LinearMap.trace ℂ ℂ LinearMap.id = 1
  rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]

/-- The pivot acts on the `j`-th basis vector of the vector comodule by the scalar
`q ^ (n - 1 - 2 j)`. -/
theorem pivotMap_vectorComodule_single (j : Fin n) :
    pivotMap (OqSL.vectorComodule q n) (Pi.single j 1) =
      pivotWeight q n j • (Pi.single j 1 : Fin n → ℂ) := by
  change TensorProduct.rid ℂ (Fin n → ℂ) ((pivot q n).toLinearMap.lTensor (Fin n → ℂ)
    (OqSL.vectorCoact q n (Pi.single j 1))) = _
  rw [OqSL.vectorCoact_single, map_sum, map_sum]
  simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, pivot_x, TensorProduct.rid_tmul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- The trace of an endomorphism of `ℂⁿ` that multiplies the `j`-th standard basis vector by
`w j` is the sum of the `w j`. -/
theorem trace_of_forall_single {m : ℕ} (P : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (w : Fin m → ℂ)
    (h : ∀ j, P (Pi.single j 1) = w j • (Pi.single j 1 : Fin m → ℂ)) :
    LinearMap.trace ℂ (Fin m → ℂ) P = ∑ i, w i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin m)), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, h]
  simp

/-- The quantum dimension of the vector comodule: the quantum trace of its identity is
`∑ i, q ^ (n - 1 - 2 i)`. -/
theorem quantumTrace_id_vectorComodule :
    quantumTraceB (OqSL.vectorComodule q n) (𝟙 _) = ∑ i, pivotWeight q n i := by
  rw [quantumTrace_apply, FDComod.toLinearMap_id, LinearMap.comp_id]
  exact trace_of_forall_single (pivotMap (OqSL.vectorComodule q n)) _
    pivotMap_vectorComodule_single

/-! ### The classical case `q = 1` -/

/-- For `q = 1` the pivot character is the counit. -/
theorem pivot_one (n : ℕ) : pivot (1 : ℂˣ) n = Bialgebra.counitAlgHom ℂ (OqSL ℂ (1 : ℂˣ) n).1 := by
  apply OqSL.hom_ext
  intro i j
  rw [pivot_x, Bialgebra.counitAlgHom_apply, OqSL.coalgebra_counit_x]
  simp [pivotWeight]

/-- For `q = 1` the pivot acts on every comodule as the identity. -/
theorem pivotMap_one {n : ℕ} (X : FDComod ℂ (OqSL ℂ (1 : ℂˣ) n).1) : pivotMap X = LinearMap.id := by
  ext v
  have h := X.counit_apply v
  change TensorProduct.rid ℂ X ((pivot (1 : ℂˣ) n).toLinearMap.lTensor X (X.coact v)) = v
  rw [pivot_one]
  change TensorProduct.rid ℂ X
    ((Coalgebra.counit (R := ℂ) (A := (OqSL ℂ (1 : ℂˣ) n).1)).lTensor X (X.coact v)) = v
  rw [h]
  simp

/-- For `q = 1` the quantum trace is the trace. -/
theorem quantumTrace_one {n : ℕ} {X : FDComod ℂ (OqSL ℂ (1 : ℂˣ) n).1} (f : X ⟶ X) :
    quantumTraceB X f = LinearMap.trace ℂ X (FDComod.Hom.toLinearMap f) := by
  rw [quantumTrace_apply, pivotMap_one, LinearMap.id_comp]

/-! ### Tilting comodules and negligible morphisms -/

/-- The vector comodule is tilting. -/
theorem tilting_vectorComodule (q : ℂˣ) (n : ℕ) : tilting q n (OqSL.vectorComodule q n) :=
  fun _ _ _ _ hV => hV

/-- The unit comodule is tilting. -/
theorem tilting_unit (q : ℂˣ) (n : ℕ) : tilting q n (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) :=
  (tilting q n).prop_unit

/-- The tensor product of two tilting comodules is tilting. -/
theorem tilting_tensor {X Y : FDComod ℂ (OqSL ℂ q n).1} (hX : tilting q n X) (hY : tilting q n Y) :
    tilting q n (X ⊗ Y) :=
  ObjectProperty.prop_tensor hX hY

/-- A retract of a tilting comodule is tilting. -/
theorem tilting_of_retract {X Y : FDComod ℂ (OqSL ℂ q n).1} (r : Retract X Y)
    (hY : tilting q n Y) : tilting q n X :=
  ObjectProperty.prop_of_retract (tilting q n) r hY

/-- The quantum trace of the identity of the unit object is `1`. -/
theorem tiltingTrace_id_unit : tiltingTrace (𝟙_ (tilting q n).FullSubcategory) (𝟙 _) = 1 :=
  quantumTrace_id_unit

/-- A morphism `f` of tilting comodules is negligible exactly when the quantum trace of
`(W ⊗ f ⊗ Z) ≫ g` vanishes for all tilting comodules `W`, `Z` and all `g`. -/
theorem mem_negligibleIdeal_iff {X Y : (tilting q n).FullSubcategory} (f : X ⟶ Y) :
    f ∈ (negligibleIdeal q n).hom X Y ↔
      ∀ (W Z : (tilting q n).FullSubcategory) (g : (W ⊗ Y) ⊗ Z ⟶ (W ⊗ X) ⊗ Z),
        tiltingTrace _ ((W ◁ f) ▷ Z ≫ g) = 0 :=
  Iff.rfl

/-- A negligible morphism `f` is negligible in the usual sense: the quantum trace of `f ≫ g`
vanishes for every `g` in the opposite direction. -/
theorem tiltingTrace_comp_eq_zero_of_mem {X Y : (tilting q n).FullSubcategory} {f : X ⟶ Y}
    (hf : f ∈ (negligibleIdeal q n).hom X Y) (g : Y ⟶ X) : tiltingTrace X (f ≫ g) = 0 := by
  have h := (mem_negligibleIdeal_iff f).1 hf (𝟙_ _) (𝟙_ _)
    (((λ_ Y).hom ▷ 𝟙_ _ ≫ (ρ_ Y).hom) ≫ g ≫ ((ρ_ X).inv ≫ (λ_ X).inv ▷ 𝟙_ _))
  have e : (𝟙_ (tilting q n).FullSubcategory ◁ f) ▷ 𝟙_ (tilting q n).FullSubcategory ≫
      (((λ_ Y).hom ▷ 𝟙_ _ ≫ (ρ_ Y).hom) ≫ g ≫ ((ρ_ X).inv ≫ (λ_ X).inv ▷ 𝟙_ _)) =
      ((λ_ X).hom ▷ 𝟙_ _ ≫ (ρ_ X).hom) ≫ ((f ≫ g) ≫ ((ρ_ X).inv ≫ (λ_ X).inv ▷ 𝟙_ _)) := by
    monoidal
  rw [e, tiltingTrace_comp_comm] at h
  have e' : ((f ≫ g) ≫ ((ρ_ X).inv ≫ (λ_ X).inv ▷ 𝟙_ (tilting q n).FullSubcategory)) ≫
      ((λ_ X).hom ▷ 𝟙_ _ ≫ (ρ_ X).hom) = f ≫ g := by
    monoidal
  rwa [e'] at h

/-- A negligible endomorphism has quantum trace `0`. -/
theorem tiltingTrace_eq_zero_of_mem {X : (tilting q n).FullSubcategory} {f : X ⟶ X}
    (hf : f ∈ (negligibleIdeal q n).hom X X) : tiltingTrace X f = 0 := by
  simpa using tiltingTrace_comp_eq_zero_of_mem hf (𝟙 X)

/-- The identity of the unit object is not negligible. -/
theorem id_unit_notMem_negligibleIdeal :
    𝟙 (𝟙_ (tilting q n).FullSubcategory) ∉ (negligibleIdeal q n).hom _ _ := fun h => by
  have := tiltingTrace_eq_zero_of_mem h
  rw [tiltingTrace_id_unit] at this
  exact one_ne_zero this

/-! ### The Verlinde category

In the statements below the quotient functor `(negligibleIdeal q n).quotientFunctor` from the
category of tilting comodules to the Verlinde category `Ver q n` is the identity on objects and
the passage to classes modulo negligible morphisms.
-/

/-- Every morphism of the Verlinde category is the class of a morphism of tilting comodules. -/
theorem Ver.quotientFunctor_map_surjective (X Y : (tilting q n).FullSubcategory) :
    Function.Surjective ((negligibleIdeal q n).quotientFunctor.map : (X ⟶ Y) → _) :=
  (negligibleIdeal q n).quotientFunctor_map_surjective X Y

/-- A morphism of tilting comodules vanishes in the Verlinde category exactly when it is
negligible. -/
theorem Ver.quotientFunctor_map_eq_zero_iff {X Y : (tilting q n).FullSubcategory} (f : X ⟶ Y) :
    (negligibleIdeal q n).quotientFunctor.map f = 0 ↔ f ∈ (negligibleIdeal q n).hom X Y :=
  (negligibleIdeal q n).quotientFunctor_map_eq_zero_iff f

/-- Two morphisms of tilting comodules agree in the Verlinde category exactly when their
difference is negligible. -/
theorem Ver.quotientFunctor_map_eq_iff {X Y : (tilting q n).FullSubcategory} (f g : X ⟶ Y) :
    (negligibleIdeal q n).quotientFunctor.map f = (negligibleIdeal q n).quotientFunctor.map g ↔
      f - g ∈ (negligibleIdeal q n).hom X Y :=
  (negligibleIdeal q n).quotientFunctor_map_eq_iff f g

/-- The quantum trace of an endomorphism depends only on its class in the Verlinde category. -/
theorem Ver.tiltingTrace_eq_of_map_eq {X : (tilting q n).FullSubcategory} {f g : X ⟶ X}
    (h : (negligibleIdeal q n).quotientFunctor.map f =
      (negligibleIdeal q n).quotientFunctor.map g) :
    tiltingTrace X f = tiltingTrace X g := by
  have h0 := tiltingTrace_eq_zero_of_mem ((Ver.quotientFunctor_map_eq_iff f g).1 h)
  rwa [map_sub, sub_eq_zero] at h0

/-- Objects that are isomorphic in the Verlinde category have the same quantum dimension. -/
theorem Ver.tiltingTrace_id_eq_of_iso {X Y : (tilting q n).FullSubcategory}
    (e : (negligibleIdeal q n).quotientFunctor.obj X ≅
      (negligibleIdeal q n).quotientFunctor.obj Y) :
    tiltingTrace X (𝟙 X) = tiltingTrace Y (𝟙 Y) := by
  obtain ⟨a, ha⟩ := Ver.quotientFunctor_map_surjective X Y e.hom
  obtain ⟨b, hb⟩ := Ver.quotientFunctor_map_surjective Y X e.inv
  have h1 : (negligibleIdeal q n).quotientFunctor.map (a ≫ b) =
      (negligibleIdeal q n).quotientFunctor.map (𝟙 X) := by
    rw [Functor.map_comp, ha, hb, e.hom_inv_id, CategoryTheory.Functor.map_id]
  have h2 : (negligibleIdeal q n).quotientFunctor.map (b ≫ a) =
      (negligibleIdeal q n).quotientFunctor.map (𝟙 Y) := by
    rw [Functor.map_comp, ha, hb, e.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [← Ver.tiltingTrace_eq_of_map_eq h1, ← Ver.tiltingTrace_eq_of_map_eq h2,
    tiltingTrace_comp_comm]

/-- The identity of the unit object of the Verlinde category is not zero. -/
theorem Ver.id_unit_ne_zero : 𝟙 (𝟙_ (Ver q n).1) ≠ 0 := fun h => by
  have h' : (negligibleIdeal q n).quotientFunctor.map
      (𝟙 (𝟙_ (tilting q n).FullSubcategory)) = 0 := by
    rw [CategoryTheory.Functor.map_id]
    exact h
  exact id_unit_notMem_negligibleIdeal ((Ver.quotientFunctor_map_eq_zero_iff _).1 h')

/-- Every endomorphism of the unit object of the Verlinde category is a scalar multiple of the
identity. -/
theorem Ver.exists_eq_smul_id_unit (f : 𝟙_ (Ver q n).1 ⟶ 𝟙_ (Ver q n).1) :
    ∃ c : ℂ, f = c • 𝟙 (𝟙_ (Ver q n).1) := by
  obtain ⟨a, rfl⟩ := Ver.quotientFunctor_map_surjective (𝟙_ (tilting q n).FullSubcategory)
    (𝟙_ (tilting q n).FullSubcategory) f
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = FDComod.Hom.toLinearMap a.hom (1 : ℂ) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have ha : a = c • 𝟙 (𝟙_ (tilting q n).FullSubcategory) := by
    ext
    apply FDComod.hom_ext
    apply LinearMap.ext_ring
    change FDComod.Hom.toLinearMap a.hom (1 : ℂ) = c • (1 : ℂ)
    rw [smul_eq_mul, mul_one, hc]
  conv_lhs => rw [ha]
  exact ((negligibleIdeal q n).quotientFunctor.map_smul _ _).trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _))

/-- An object of the Verlinde category whose quantum dimension is not zero is not a zero
object. -/
theorem Ver.not_isZero_of_tiltingTrace_ne_zero {X : (tilting q n).FullSubcategory}
    (h : tiltingTrace X (𝟙 X) ≠ 0) :
    ¬ Limits.IsZero ((negligibleIdeal q n).quotientFunctor.obj X) := by
  intro hz
  have h0 : (negligibleIdeal q n).quotientFunctor.map (𝟙 X) = 0 := hz.eq_of_src _ _
  exact h (tiltingTrace_eq_zero_of_mem ((Ver.quotientFunctor_map_eq_zero_iff _).1 h0))

/-- The quantum dimension of a tensor product of tilting comodules is the product of the
quantum dimensions. -/
theorem tiltingTrace_id_tensor (X Y : (tilting q n).FullSubcategory) :
    tiltingTrace (X ⊗ Y) (𝟙 _) = tiltingTrace X (𝟙 X) * tiltingTrace Y (𝟙 Y) := by
  have h := quantumTrace_tensorHom (𝟙 X.obj) (𝟙 Y.obj)
  rw [id_tensorHom_id] at h
  exact h

/-- The quantum dimension of the vector comodule, as a tilting comodule. -/
theorem tiltingTrace_id_vector :
    tiltingTrace (⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩ :
      (tilting q n).FullSubcategory) (𝟙 _) = ∑ i, pivotWeight q n i :=
  quantumTrace_id_vectorComodule

/-! ### The grading -/

/-- The centre of `SL_n` acts on the vector comodule through the generating character: the
vector comodule is homogeneous of the degree of the generator of `ℤ/n`. -/
theorem _root_.QuantumGroup.OqSL.centerGrading_component_vectorComodule {k : Type*} [Field k]
    (q : kˣ) (n : ℕ) [NeZero n] :
    (OqSL.centerGrading q n).component (Multiplicative.ofAdd 1) (OqSL.vectorComodule q n) := by
  intro v
  have hx : ∀ i j : Fin n,
      (OqSL.centerMap q n : (OqSL k q n).1 →ₗ[k] MonoidAlgebra k (Multiplicative (ZMod n)))
        (OqSL.x i j) =
        if i = j then MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : k) else 0 :=
    OqSL.centerMap_x q n
  have key : ((OqSL.centerMap q n :
      (OqSL k q n).1 →ₗ[k] MonoidAlgebra k (Multiplicative (ZMod n))).lTensor (Fin n → k)) ∘ₗ
        OqSL.vectorCoact q n =
      (TensorProduct.mk k (Fin n → k) (MonoidAlgebra k (Multiplicative (ZMod n)))).flip
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) 1) := by
    refine (Pi.basisFun k (Fin n)).ext fun j => ?_
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, OqSL.vectorCoact_single, map_sum,
      LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply, hx]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro i _ hij
      rw [if_neg hij, TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  exact LinearMap.congr_fun key v

variable [NeZero n]

/-- The class in the Verlinde category of a tilting comodule on which the centre of `SL_n` acts
through the character `a` is homogeneous of degree `a`. -/
theorem grading_component_obj {a : Multiplicative (ZMod n)} {X : (tilting q n).FullSubcategory}
    (hX : (OqSL.centerGrading q n).component a X.obj) :
    (grading q n).component a ((negligibleIdeal q n).quotientFunctor.obj X) :=
  TensorCat.Grading.quotient_component_obj (tiltingGrading q n) (negligibleIdeal q n) hX

/-- The vector object of the Verlinde category is homogeneous of the degree of the generator
of `ℤ/n`. -/
theorem grading_component_vector :
    (grading q n).component (Multiplicative.ofAdd 1)
      ((negligibleIdeal q n).quotientFunctor.obj
        ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩) :=
  grading_component_obj (OqSL.centerGrading_component_vectorComodule q n)

/-- The unit object of the Verlinde category is homogeneous of degree `a` only for the trivial
character `a = 1`. -/
theorem grading_component_unit_iff (a : Multiplicative (ZMod n)) :
    (grading q n).component a (𝟙_ (Ver q n).1) ↔ a = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ (grading q n).unit_mem⟩
  by_contra ha
  exact Ver.id_unit_ne_zero ((grading q n).eq_zero_of_ne ha h (grading q n).unit_mem _)

/-- For every `k` there is a tilting comodule, the `k`-th tensor power of the vector comodule,
that is homogeneous of degree `k` for the centre and has quantum dimension the `k`-th power of
`∑ i, q ^ (n - 1 - 2 i)`. -/
theorem exists_tilting_component_natCast (k : ℕ) :
    ∃ X : (tilting q n).FullSubcategory,
      (OqSL.centerGrading q n).component (Multiplicative.ofAdd (k : ZMod n)) X.obj ∧
        tiltingTrace X (𝟙 X) = (∑ i, pivotWeight q n i) ^ k := by
  induction k with
  | zero =>
    refine ⟨𝟙_ _, ?_, tiltingTrace_id_unit⟩
    rw [Nat.cast_zero, ofAdd_zero]
    exact (OqSL.centerGrading q n).unit_mem
  | succ k ih =>
    obtain ⟨X, hX, hd⟩ := ih
    refine ⟨X ⊗ ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩, ?_, ?_⟩
    · have h := (OqSL.centerGrading q n).tensor_mem hX
        (OqSL.centerGrading_component_vectorComodule q n)
      rw [← ofAdd_add, ← Nat.cast_succ] at h
      exact h
    · rw [tiltingTrace_id_tensor, hd, tiltingTrace_id_vector, pow_succ]

/-- If the quantum dimension `∑ i, q ^ (n - 1 - 2 i)` of the vector comodule is not zero, the
grading of the Verlinde category is faithful: the class of the `k`-th tensor power of the vector
comodule is a non-zero object of degree `k`. -/
theorem grading_isFaithful (h : ∑ i, pivotWeight q n i ≠ 0) : (grading q n).IsFaithful := by
  intro a
  obtain ⟨X, hX, hd⟩ := exists_tilting_component_natCast (q := q) (n := n)
    (Multiplicative.toAdd a).val
  refine ⟨(negligibleIdeal q n).quotientFunctor.obj X, ?_, ?_⟩
  · have h1 := grading_component_obj hX
    rwa [ZMod.natCast_zmod_val, ofAdd_toAdd] at h1
  · apply Ver.not_isZero_of_tiltingTrace_ne_zero
    rw [hd]
    exact pow_ne_zero _ h

end VerlindeSL
