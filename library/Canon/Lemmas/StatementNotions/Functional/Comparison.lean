/-
Two homomorphisms whose values correspond on words have equivalent braided categories.
-/
import Canon.Lemmas.StatementNotions.Functional.Diagonal
import Canon.Lemmas.StatementNotions.Functional.Loops
import Canon.Lemmas.StatementNotions.Functional.Simples

/-!
# Comparison of braided categories by words

Two symmetric monoidal homomorphisms to linear categories take a balanced pseudomonoid to two
balanced multifusion categories.  If the values of words of letters in the two homomorphisms
correspond and the categories have the same rank, then they are equivalent as braided categories
with a twist.

## Main results

* `StatementNotions.Functional.exists_braided_equivalence_of_wordSystem`: the equivalence.
-/

open CategoryTheory Bicategory MonoidalCategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u t

noncomputable section

namespace StatementNotions.Functional

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {Z Z₀ : SymmetricMonoidalHomomorphism B V.toSymMonBicat} {P : BalancedPseudomonoid B}
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A]
  {A₀ : Type u} [Category.{v} A₀] [Preadditive A₀] [Linear k A₀] [MonoidalCategory A₀]
  [BraidedCategory A₀]
  {d : B.monoidal.tensorUnit.unit ⟶
    B.monoidal.tensorObj B.monoidal.tensorUnit.unit B.monoidal.tensorUnit.unit}
  {θ : ext Z (generator Z) (generator Z) ≅ point (linear Z) (generator Z) d}
  {θ₀ : ext Z₀ (generator Z₀) (generator Z₀) ≅ point (linear Z₀) (generator Z₀) d}
  {c : B.carrier} {L : A₀ ⥤ (linear Z).obj c} {L₀ : A₀ ⥤ (linear Z₀).obj c}

omit [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A] in
/-- The action of an endomorphism of an identity 1-cell, in a category with a fully faithful functor
to the image. -/
theorem exists_natTrans_endHom {a : B.carrier} (E : A ⥤ (linear Z).obj a) [E.Full] [E.Faithful]
    (ε : 𝟙 a ⟶ 𝟙 a) : ∃ e : 𝟭 A ⟶ 𝟭 A, ∀ X, E.map (e.app X) = endHom (linear Z) ε (E.obj X) :=
  ⟨{ app := fun X => E.preimage (endHom (linear Z) ε (E.obj X))
     naturality := fun X Y f => E.map_injective (by
      simpa using endHom_naturality (linear Z) ε (E.map f)) }, fun X => by simp⟩

omit [BraidedCategory A] in
/-- Every object of a multifusion category is a sum of objects with scalar endomorphisms. -/
theorem isScalarSum [IsAlgClosed k] [IsMultifusion k A] (R : A) : IsScalarSum k R := by
  obtain ⟨D⟩ := IsSemisimpleObject.nonempty_decomposition (IsSemisimple.isSemisimpleObject R)
  rw [IsScalarSum, ← D.total]
  exact Submodule.sum_mem _ fun n _ => Submodule.subset_span
    ⟨_, _, _, exists_eq_smul_id_out k (D.idx n), rfl⟩

variable [IsAlgClosed k] [RightRigidCategory A] [IsMultifusion k A] [RightRigidCategory A₀]
  [IsMultifusion k A₀]

/-- The categories of two homomorphisms are braided equivalent if their values correspond on words,
by an equivalence that carries an endomorphism of the one identity 1-cell to that of the other. -/
theorem exists_braided_equivalence_of_model (hA : rank A ≤ rank A₀)
    (hA₀ : IsScalarObject k (𝟙_ A₀)) (hA₀' : 𝟙 (𝟙_ A₀) ≠ 0)
    {M : Model Z P A} [M.functor.IsEquivalence] [M.functor.Additive] [M.functor.Linear k]
    {M₀ : Model Z₀ P A₀} [M₀.functor.IsEquivalence] [M₀.functor.Additive] [M₀.functor.Linear k]
    {ξ : union d P.one P.one ≫ P.mul ≅ P.one} (hM : M.IsNormal θ ξ) (hM₀ : M₀.IsNormal θ₀ ξ)
    {t : 𝟭 A ⟶ 𝟭 A} {t₀ : 𝟭 A₀ ⟶ 𝟭 A₀} {τ : 𝟙 P.carrier ⟶ 𝟙 P.carrier}
    (ht : ∀ X, M.functor.map (t.app X) = endHom (linear Z) τ (M.functor.obj X))
    (ht₀ : ∀ X, M₀.functor.map (t₀.app X) = endHom (linear Z₀) τ (M₀.functor.obj X))
    (W : WordSystem.{w₁, v₁, u₁, w, v, u, t} Z Z₀ θ θ₀ L L₀) (hP : IsLeftAdjoint P.mul)
    {h : c ⟶ P.carrier} (hh : IsLeftAdjoint h)
    (ν₀ : L₀ ⋙ (image (linear Z₀) h).functor ≅ M₀.functor)
    {r : P.carrier ⟶ B.monoidal.tensorUnit.unit} (a : Bicategory.Adjunction P.one r)
    (a' : Bicategory.Adjunction r P.one) :
    ∃ F : A₀ ≌ A, F.functor.Additive ∧ F.functor.Linear k ∧ Nonempty F.functor.Braided ∧
      ∀ X, F.functor.map (t₀.app X) = t.app (F.functor.obj X) := by
  obtain ⟨e, he⟩ := exists_natTrans_endHom M.functor (a'.unit ≫ a.counit)
  obtain ⟨e₀, he₀⟩ := exists_natTrans_endHom M₀.functor (a'.unit ≫ a.counit)
  let I := M.functor.asEquivalence
  let G : A₀ ⥤ A := (L ⋙ (image (linear Z) h).functor) ⋙ I.inverse
  let ν : L ⋙ (image (linear Z) h).functor ≅ G ⋙ M.functor :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ I.counitIso.symm ≪≫
      (Functor.associator _ _ _).symm
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A)
  have := IsMultitensor.monoidalLinear (k := k) (C := A)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A₀)
  have := IsMultitensor.monoidalLinear (k := k) (C := A₀)
  have := SimpleClass.finite_of_isFiniteAbelian k A
  let T := W.family hM hM₀ hP hh ν ν₀ (a'.unit ≫ a.counit) he he₀
  obtain ⟨_, _, _⟩ := T.isEquivalence hA
  let T' := W.family hM hM₀ hP hh ν ν₀ τ ht ht₀
  have h₁ : FactorsThroughUnit k e := factorsThroughUnit a'.unit a.counit he
  have h₁₀ : FactorsThroughUnit k e₀ := factorsThroughUnit a'.unit a.counit he₀
  have h₂ : e.app (𝟙_ A) ≠ 0 := fun h₃ => M₀.endHom_unit_ne_zero a a' hA₀ hA₀' <| by
    have h₄ := (T.corr_end (T.of (𝟙_ A₀))).map_comp ((T.map (T.of (𝟙_ A₀))).symm (𝟙 _))
    have h₅ := e.naturality ((T.map (T.of (𝟙_ A₀))).symm (𝟙 _))
    rw [Functor.id_map] at h₅
    rw [← h₅, h₃, Limits.comp_zero, map_zero, LinearEquiv.apply_symm_apply, Category.comp_id] at h₄
    rw [← he₀, ← h₄, M₀.functor.map_zero]
  have hG : Nonempty G.Braided := T.nonempty_braided hA₀ h₁₀ h₁ h₂ isScalarSum
  have : I.functor.Additive := inferInstanceAs M.functor.Additive
  have : I.functor.Linear k := inferInstanceAs (M.functor.Linear k)
  refine ⟨G.asEquivalence, inferInstanceAs G.Additive, inferInstanceAs (G.Linear k), hG,
    fun X => ?_⟩
  have h₃ := T'.corr_letter (t₀.app X)
  have h₄ := T'.corr_end (T'.of X)
  exact h₃.unique h₄

/-- **The braided categories of two homomorphisms are equivalent if their values correspond on
words**, by an equivalence that carries the twist of the one to that of the other. -/
theorem exists_braided_equivalence_of_wordSystem (hA : rank A ≤ rank A₀)
    (hA₀ : IsScalarObject k (𝟙_ A₀)) (hA₀' : 𝟙 (𝟙_ A₀) ≠ 0) {E : A ≌ V.imageObj Z P.carrier}
    (hE : V.IsBraidedEquivalenceOfImage Z P E)
    {E₀ : A₀ ≌ V.imageObj Z₀ P.carrier} (hE₀ : V.IsBraidedEquivalenceOfImage Z₀ P E₀)
    {t : 𝟭 A ⟶ 𝟭 A} {t₀ : 𝟭 A₀ ⟶ 𝟭 A₀} {τ : 𝟙 P.carrier ⟶ 𝟙 P.carrier}
    (ht : ∀ X, E.functor.map (t.app X) = endHom (linear Z) τ (E.functor.obj X))
    (ht₀ : ∀ X, E₀.functor.map (t₀.app X) = endHom (linear Z₀) τ (E₀.functor.obj X))
    (W : WordSystem.{w₁, v₁, u₁, w, v, u, t} Z Z₀ (diagonalIso Z) (diagonalIso Z₀) L L₀)
    (hP : IsLeftAdjoint P.mul) {h : c ⟶ P.carrier} (hh : IsLeftAdjoint h)
    (ν₀ : L₀ ⋙ (image (linear Z₀) h).functor ≅ E₀.functor)
    {r : P.carrier ⟶ B.monoidal.tensorUnit.unit} (a : Bicategory.Adjunction P.one r)
    (a' : Bicategory.Adjunction r P.one) :
    ∃ F : A₀ ≌ A, F.functor.Additive ∧ F.functor.Linear k ∧ Nonempty F.functor.Braided ∧
      ∀ X, F.functor.map (t₀.app X) = t.app (F.functor.obj X) := by
  obtain ⟨ξ⟩ := nonempty_union_one P
  obtain ⟨_, _, -⟩ := id hE
  obtain ⟨_, _, -⟩ := id hE₀
  obtain ⟨M, hM, hMn⟩ : ∃ M : Model Z P A, M.functor = E.functor ∧
      M.IsNormal (diagonalIso Z) ξ := by
    obtain ⟨M, hM⟩ := exists_model Z P hE
    have : M.functor.IsEquivalence := hM ▸ inferInstance
    exact hM ▸ M.exists_isNormal (diagonalIso Z) ξ
  obtain ⟨M₀, hM₀, hMn₀⟩ : ∃ M₀ : Model Z₀ P A₀, M₀.functor = E₀.functor ∧
      M₀.IsNormal (diagonalIso Z₀) ξ := by
    obtain ⟨M, hM⟩ := exists_model Z₀ P hE₀
    have : M.functor.IsEquivalence := hM ▸ inferInstance
    exact hM ▸ M.exists_isNormal (diagonalIso Z₀) ξ
  rw [← hM] at ht
  rw [← hM₀] at ht₀ ν₀
  have : M.functor.IsEquivalence := hM ▸ inferInstance
  have : M.functor.Additive := hM ▸ inferInstance
  have : M.functor.Linear k := hM ▸ ‹E.functor.Linear k›
  have : M₀.functor.IsEquivalence := hM₀ ▸ inferInstance
  have : M₀.functor.Additive := hM₀ ▸ inferInstance
  have : M₀.functor.Linear k := hM₀ ▸ ‹E₀.functor.Linear k›
  exact exists_braided_equivalence_of_model hA hA₀ hA₀' hMn hMn₀ ht ht₀ W hP hh ν₀ a a'

end StatementNotions.Functional
