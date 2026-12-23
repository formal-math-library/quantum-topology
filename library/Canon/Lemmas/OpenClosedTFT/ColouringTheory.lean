/-
The open theory of a finite set of colours.
-/
import Canon.Lemmas.OpenClosedTFT.Colourings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The open theory of a finite set of colours

For a finite set `X` the space of `n` intervals is spanned by the functions from the intervals to
`X`, and the matrix of a cobordism counts its colourings.  This is a symmetric monoidal functor
on purely open cobordisms: the theory of the Frobenius algebra of functions on `X`.

## Main definitions

* `OpenClosedBorderedSurface.colouringOpenTQFT X` and
  `OpenClosedBorderedSurface.colouringPlanarTQFT X`.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace OpenClosedBorderedSurface

open OpenClosedTopologicalFieldTheory OpenClosedCobordismCategory

variable (X : Type) [Fintype X]

/-- The space of `n` intervals. -/
abbrev colouringObj (n : ℕ) : ModuleCat.{0} ℚ := ModuleCat.of ℚ ((Fin n → X) →₀ ℚ)

/-- The matrix which counts the colourings of a surface. -/
def colouringMatrix (S : OpenClosedBorderedSurface.{0} Unit) {m n : ℕ} (inc : Fin m → Fin S.n)
    (out : Fin n → Fin S.n) : ((Fin m → X) →₀ ℚ) →ₗ[ℚ] (Fin n → X) →₀ ℚ :=
  Finsupp.linearCombination ℚ fun a : Fin m → X =>
    ∑ b : Fin n → X, (colouringCount S inc out a b : ℚ) • Finsupp.single b (1 : ℚ)

/-- The morphism of a surface. -/
def colouringMap (S : OpenClosedBorderedSurface.{0} Unit) {m n : ℕ} (inc : Fin m → Fin S.n)
    (out : Fin n → Fin S.n) : colouringObj X m ⟶ colouringObj X n :=
  ModuleCat.ofHom (colouringMatrix X S inc out)

/-- The concatenation of basis vectors. -/
def colouringAppend (m n : ℕ) :
    ((Fin m → X) →₀ ℚ) ⊗[ℚ] ((Fin n → X) →₀ ℚ) ≃ₗ[ℚ] (Fin (m + n) → X) →₀ ℚ :=
  (finsuppTensorFinsupp' ℚ (Fin m → X) (Fin n → X)).trans
    (Finsupp.domLCongr (Fin.appendEquiv m n))

/-- The comparison isomorphism of two sequences of intervals. -/
def colouringTensor (m n : ℕ) : colouringObj X m ⊗ colouringObj X n ≅ colouringObj X (m + n) :=
  (colouringAppend X m n).toModuleIso

/-- The comparison isomorphism of the empty sequence. -/
def colouringUnit : 𝟙_ (ModuleCat.{0} ℚ) ≅ colouringObj X 0 :=
  (Finsupp.uniqueLinearEquiv ℚ ℚ (Fin.elim0 : Fin 0 → X)).symm.toModuleIso

variable {X}

@[simp]
theorem colouringMatrix_single (S : OpenClosedBorderedSurface.{0} Unit) {m n : ℕ}
    (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n) (a : Fin m → X) :
    colouringMatrix X S inc out (Finsupp.single a 1) =
      ∑ b : Fin n → X, (colouringCount S inc out a b : ℚ) • Finsupp.single b (1 : ℚ) :=
  (Finsupp.linearCombination_single ℚ _ _).trans (one_smul ℚ _)

omit [Fintype X] in
@[simp]
theorem colouringAppend_single {m n : ℕ} (a : Fin m → X) (b : Fin n → X) :
    colouringAppend X m n (Finsupp.single a (1 : ℚ) ⊗ₜ[ℚ] Finsupp.single b (1 : ℚ)) =
      Finsupp.single (Fin.append a b) 1 := by
  rw [colouringAppend, LinearEquiv.trans_apply, finsuppTensorFinsupp'_single_tmul_single,
    Finsupp.domLCongr_single, one_mul]
  rfl

omit [Fintype X] in
theorem colouringUnit_one :
    (colouringUnit X).hom.hom (1 : ℚ) = Finsupp.single (Fin.elim0 : Fin 0 → X) 1 := by
  change (Finsupp.uniqueLinearEquiv ℚ ℚ (Fin.elim0 : Fin 0 → X)).symm 1 = _
  exact Finsupp.uniqueLinearEquiv_symm_apply ℚ ℚ _ _

omit [Fintype X] in
/-- Transport along an equality of numbers of intervals renames the intervals. -/
theorem eqToHom_single {m n : ℕ} (h : m = n) (a : Fin m → X) :
    (eqToHom (congrArg (colouringObj X) h)).hom (Finsupp.single a (1 : ℚ)) =
      Finsupp.single (a ∘ Fin.cast h.symm) 1 := by
  subst h
  rfl

/-- The matrices of colourings are a functor. -/
theorem isFunctorial_colouring [DecidableEq X]
    {P : ∀ (S : OpenClosedBorderedSurface.{0} Unit) {m n : ℕ},
      (Fin m → Fin S.n) → (Fin n → Fin S.n) → Prop} :
    IsFunctorial P (colouringObj X) fun S {_ _ inc out} _ => colouringMap X S inc out := by
  refine ⟨?_, ?_, ?_⟩
  · intro S S' m n inc out inc' out' _ _ he
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_)
    change colouringMatrix X S inc out (Finsupp.single a 1) =
      colouringMatrix X S' inc' out' (Finsupp.single a 1)
    simp [colouringCount_of_isEquivalent he]
  · intro S₁ S₂ S m n p inc₁ out₁ inc₂ out₂ inc out _ _ _ hs
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_)
    change colouringMatrix X S inc out (Finsupp.single a 1) =
      colouringMatrix X S₂ inc₂ out₂ (colouringMatrix X S₁ inc₁ out₁ (Finsupp.single a 1))
    simp only [colouringMatrix_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [colouringCount_of_isSewing hs, Nat.cast_sum, Finset.sum_smul]
    simp only [Nat.cast_mul]
  · intro S m inc out _ hS
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_)
    change colouringMatrix X S inc out (Finsupp.single a 1) = Finsupp.single a 1
    simp [colouringCount_of_isIdentity hS, Finset.sum_ite_eq]

/-- The matrices of a free union are the tensor products. -/
theorem mapsUnionsToTensor_colouring
    {P : ∀ (S : OpenClosedBorderedSurface.{0} Unit) {m n : ℕ},
      (Fin m → Fin S.n) → (Fin n → Fin S.n) → Prop} :
    MapsUnionsToTensor P (colouringObj X) (fun S {_ _ inc out} _ => colouringMap X S inc out)
      (colouringTensor X) := by
  intro S₁ S₂ S m₁ n₁ m₂ n₂ inc₁ out₁ inc₂ out₂ inc out _ _ _ hu
  refine ModuleCat.hom_ext (TensorProduct.ext ?_)
  refine Finsupp.lhom_ext' fun a₁ => LinearMap.ext_ring ?_
  refine Finsupp.lhom_ext' fun a₂ => LinearMap.ext_ring ?_
  change colouringMatrix X S inc out
      (colouringAppend X m₁ m₂ (Finsupp.single a₁ (1 : ℚ) ⊗ₜ[ℚ] Finsupp.single a₂ (1 : ℚ))) =
    colouringAppend X n₁ n₂ (colouringMatrix X S₁ inc₁ out₁ (Finsupp.single a₁ 1)
      ⊗ₜ[ℚ] colouringMatrix X S₂ inc₂ out₂ (Finsupp.single a₂ 1))
  rw [colouringAppend_single, colouringMatrix_single, colouringMatrix_single,
    colouringMatrix_single, ← (Fin.appendEquiv n₁ n₂).sum_comp]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_sum, map_smul, colouringAppend_single,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ => ?_
  rw [show Fin.appendEquiv n₁ n₂ (b₁, b₂) = Fin.append b₁ b₂ from rfl,
    colouringCount_of_isFreeUnion hu, Nat.cast_mul]
  simp [mul_comm]

omit [Fintype X] in
/-- The comparison isomorphisms are coherent. -/
theorem isCoherent_colouring :
    IsCoherent (colouringObj X) (colouringTensor X) (colouringUnit X) := by
  refine ⟨fun l m n => ?_, fun n => ?_, fun n => ?_⟩
  · refine ModuleCat.hom_ext (TensorProduct.ext (TensorProduct.ext ?_))
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Finsupp.lhom_ext' fun b =>
      LinearMap.ext_ring (Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_))
    change (eqToHom (congrArg (colouringObj X) (Nat.add_assoc l m n))).hom
        (colouringAppend X (l + m) n
          (colouringAppend X l m (Finsupp.single a (1 : ℚ) ⊗ₜ[ℚ] Finsupp.single b (1 : ℚ))
            ⊗ₜ[ℚ] Finsupp.single c (1 : ℚ))) =
      colouringAppend X l (m + n) (Finsupp.single a (1 : ℚ) ⊗ₜ[ℚ]
        colouringAppend X m n (Finsupp.single b (1 : ℚ) ⊗ₜ[ℚ] Finsupp.single c (1 : ℚ)))
    rw [colouringAppend_single, colouringAppend_single, colouringAppend_single,
      colouringAppend_single, eqToHom_single (Nat.add_assoc l m n)]
    congr 1
    rw [Fin.append_assoc]
    funext i
    simp
  · refine ModuleCat.hom_ext (TensorProduct.ext ?_)
    refine LinearMap.ext_ring (Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_)
    change (eqToHom (congrArg (colouringObj X) (Nat.zero_add n))).hom
        (colouringAppend X 0 n ((colouringUnit X).hom.hom (1 : ℚ) ⊗ₜ[ℚ]
          Finsupp.single a (1 : ℚ))) =
      (λ_ (colouringObj X n)).hom.hom ((1 : ℚ) ⊗ₜ[ℚ] Finsupp.single a (1 : ℚ))
    rw [colouringUnit_one, colouringAppend_single, eqToHom_single (Nat.zero_add n)]
    change _ = TensorProduct.lid ℚ _ ((1 : ℚ) ⊗ₜ[ℚ] Finsupp.single a (1 : ℚ))
    rw [TensorProduct.lid_tmul, one_smul, Fin.elim0_append]
    congr 1
  · refine ModuleCat.hom_ext (TensorProduct.ext ?_)
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring (LinearMap.ext_ring ?_)
    change (eqToHom (congrArg (colouringObj X) (Nat.add_zero n))).hom
        (colouringAppend X n 0 (Finsupp.single a (1 : ℚ) ⊗ₜ[ℚ]
          (colouringUnit X).hom.hom (1 : ℚ))) =
      (ρ_ (colouringObj X n)).hom.hom (Finsupp.single a (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
    rw [colouringUnit_one, colouringAppend_single, eqToHom_single (Nat.add_zero n)]
    change _ = TensorProduct.rid ℚ _ (Finsupp.single a (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
    rw [TensorProduct.rid_tmul, one_smul, Fin.append_elim0]
    congr 1

/-- The symmetry of intervals goes to the exchange of the tensor factors. -/
theorem colouringMap_symm [DecidableEq X] {S : OpenClosedBorderedSurface.{0} Unit} {m n : ℕ}
    {inc : Fin (m + n) → Fin S.n} {out : Fin (n + m) → Fin S.n}
    (hS : IsIdentity S (intervalSectors (m + n)) inc fun i => out (finAddFlip i)) :
    (colouringTensor X m n).hom ≫ colouringMap X S inc out =
      (β_ (colouringObj X m) (colouringObj X n)).hom ≫ (colouringTensor X n m).hom := by
  refine ModuleCat.hom_ext (TensorProduct.ext ?_)
  refine Finsupp.lhom_ext' fun a₁ => LinearMap.ext_ring ?_
  refine Finsupp.lhom_ext' fun a₂ => LinearMap.ext_ring ?_
  change colouringMatrix X S inc out
      (colouringAppend X m n (Finsupp.single a₁ (1 : ℚ) ⊗ₜ[ℚ] Finsupp.single a₂ (1 : ℚ))) =
    colouringAppend X n m (Finsupp.single a₂ (1 : ℚ) ⊗ₜ[ℚ] Finsupp.single a₁ (1 : ℚ))
  rw [colouringAppend_single, colouringAppend_single, colouringMatrix_single]
  have key : ∀ b, colouringCount S inc out (Fin.append a₁ a₂) b =
      if Fin.append a₂ a₁ = b then 1 else 0 := fun b => by
    rw [← colouringCount_comp_out inc out finAddFlip, colouringCount_of_isIdentity hS]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · funext i
      induction i using Fin.addCases with
      | left i => simpa using congrFun h (Fin.natAdd m i)
      | right i => simpa using congrFun h (Fin.castAdd n i)
    · subst h
      funext i
      induction i using Fin.addCases with
      | left i => simp
      | right i => simp
  simp [key]

variable (X)

/-- The open TQFT of a finite set of colours. -/
def colouringOpenTQFT [DecidableEq X] : OpenTQFT.{0} (ModuleCat.{0} ℚ) where
  obj := colouringObj X
  tensor := colouringTensor X
  unit := colouringUnit X
  map S {_ _ inc out} _ := colouringMap X S inc out
  functorial := isFunctorial_colouring
  map_union := mapsUnionsToTensor_colouring
  coherent := isCoherent_colouring
  map_symm _ hS := colouringMap_symm hS

/-- The planar open TQFT of a finite set of colours. -/
def colouringPlanarTQFT [DecidableEq X] : PlanarOpenTQFT.{0} (ModuleCat.{0} ℚ) where
  obj := colouringObj X
  tensor := colouringTensor X
  unit := colouringUnit X
  map S {_ _ inc out} _ := colouringMap X S inc out
  functorial := isFunctorial_colouring
  map_union := mapsUnionsToTensor_colouring
  coherent := isCoherent_colouring

end OpenClosedBorderedSurface

end
