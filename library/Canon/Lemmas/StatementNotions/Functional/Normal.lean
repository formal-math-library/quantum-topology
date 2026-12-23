/-
Comparisons of the units of a model, and endomorphisms through the unit object.
-/
import Canon.Lemmas.StatementNotions.Functional.Braided
import Canon.Lemmas.StatementNotions.Functional.Evaluated
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Units of models

The comparison of the unit of a model of the image of a pseudomonoid may be chosen to agree with a
given comparison of the product of the unit with itself.  An endomorphism of the identity 1-cell of
the pseudomonoid that factors through the unit object acts by endomorphisms that factor through
finite sums of the unit.

## Main results

* `StatementNotions.Functional.Model.exists_isNormal`: the choice of the comparison.
* `StatementNotions.Functional.factorsThroughUnit`: endomorphisms through the unit object.
-/

open CategoryTheory Bicategory MonoidalCategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u t

noncomputable section

namespace StatementNotions.Functional

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat} {P : BalancedPseudomonoid B}
  {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {d : B.monoidal.tensorUnit.unit ⟶
    B.monoidal.tensorObj B.monoidal.tensorUnit.unit B.monoidal.tensorUnit.unit}

/-- The comparison of the unit may be changed to agree with a given comparison of its square. -/
theorem Model.exists_isNormal (M : Model Z P A) [M.functor.Full] [M.functor.Faithful]
    (θ : ext Z (generator Z) (generator Z) ≅ point (linear Z) (generator Z) d)
    (ξ : union d P.one P.one ≫ P.mul ≅ P.one) :
    ∃ N : Model Z P A, N.functor = M.functor ∧ N.IsNormal θ ξ := by
  let ω := mulUnion Z P θ P.one P.one ≪≫ ⟨cell (linear Z) (generator Z) ξ.hom,
    cell (linear Z) (generator Z) ξ.inv, cell_hom_inv _ _ ξ, cell_inv_hom _ _ ξ⟩
  let r : M.functor.obj (𝟙_ A ⊗ 𝟙_ A) ≅ point (linear Z) (generator Z) P.one :=
    M.tensor (𝟙_ A) (𝟙_ A) ≪≫ (image (linear Z) P.mul).functor.mapIso (extIso Z M.unit M.unit) ≪≫ ω
  let α : 𝟙_ A ≅ 𝟙_ A := M.functor.preimageIso
    (M.unit ≪≫ r.symm ≪≫ M.functor.mapIso (λ_ (𝟙_ A)))
  refine ⟨{ M with unit := M.functor.mapIso α ≪≫ M.unit }, rfl, ?_⟩
  have h₁ : M.functor.map α.hom = M.unit.hom ≫ r.inv ≫ M.functor.map (λ_ (𝟙_ A)).hom := by
    simp [α]
  have h₂ : (α.hom ⊗ₘ α.hom) ≫ (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ A)).hom ≫ α.hom ≫ α.hom := by
    rw [tensorHom_def, Category.assoc, MonoidalCategory.leftUnitor_naturality, ← Category.assoc,
      MonoidalCategory.unitors_equal, MonoidalCategory.rightUnitor_naturality, Category.assoc]
  have h₃ : M.functor.map (λ_ (𝟙_ A)).hom ≫ M.functor.map α.hom ≫ M.unit.hom =
      M.functor.map (α.hom ⊗ₘ α.hom) ≫ r.hom := by
    have h₄ : M.functor.map α.hom ≫ M.functor.map (λ_ (𝟙_ A)).inv ≫ r.hom = M.unit.hom := by
      rw [h₁]
      simp [← Functor.map_comp_assoc]
    rw [← h₄, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, ← h₂,
      ← Functor.map_comp_assoc]
    simp
  have h₄ := M.natural α.hom α.hom
  refine h₃.trans ?_
  simp only [r, ω, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, h₄, extHom_comp]
  simp only [Category.assoc, Functor.map_comp]
  rfl

variable (k) in
/-- The endomorphisms of `X` that factor through finite sums of copies of `S`. -/
abbrev through {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] (S X : C) :
    Submodule k (X ⟶ X) :=
  Submodule.span k {f | ∃ (a : X ⟶ S) (b : S ⟶ X), f = a ≫ b}

/-- The image of an endomorphism that factors through finite sums of an object. -/
theorem map_mem_through {C D : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [Category.{v} D] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k] {S X : C}
    {S' X' : D} (i : F.obj S ≅ S') (p : X' ⟶ F.obj X) (q : F.obj X ⟶ X') {f : X ⟶ X}
    (hf : f ∈ through k S X) : p ≫ F.map f ≫ q ∈ through k S' X' := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, b, rfl⟩ := hf
    exact Submodule.subset_span ⟨p ≫ F.map a ≫ i.hom, i.inv ≫ F.map b ≫ q, by simp⟩
  | zero => simp
  | add f g _ _ hf hg => simpa using add_mem hf hg
  | smul t f _ hf => simpa [F.map_smul] using Submodule.smul_mem _ t hf

/-- An endomorphism whose image factors through finite sums of the image of an object. -/
theorem preimage_mem_through {C D : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [Category.{v} D] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] {S X : C} {f : F.obj X ⟶ F.obj X} (hf : f ∈ through k (F.obj S) (F.obj X)) :
    F.preimage f ∈ through k S X := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, b, rfl⟩ := hf
    exact Submodule.subset_span ⟨F.preimage a, F.preimage b, F.map_injective (by simp)⟩
  | zero =>
    have h : F.preimage (0 : F.obj X ⟶ F.obj X) = 0 := F.map_injective (by simp)
    simp [h]
  | add f g _ _ hf hg =>
    have h : F.preimage (f + g) = F.preimage f + F.preimage g :=
      F.map_injective (by simp [F.map_add])
    exact h ▸ add_mem hf hg
  | smul t f _ hf =>
    have h : F.preimage (t • f) = t • F.preimage f := F.map_injective (by simp [F.map_smul])
    exact h ▸ Submodule.smul_mem _ t hf

/-- The identities of the value of the unit object factor through finite sums of the generator. -/
theorem id_mem_through_generator (y : (linear Z).obj B.monoidal.tensorUnit.unit) :
    𝟙 y ∈ through k (generator Z) y := by
  let E : Bicategory.Equivalence V.monoidal.tensorUnit.unit
    ((linear Z).obj B.monoidal.tensorUnit.unit) := Z.ι
  let z : V.monoidal.tensorUnit.unit := E.inv.functor.obj y
  have h : 𝟙 z ∈ through k V.unitObj z := by
    obtain ⟨n, b, ⟨hb⟩, ⟨i⟩⟩ := V.unitObj_generates z
    have h₁ : 𝟙 z = ∑ j, (i.inv ≫ b.π j) ≫ b.ι j ≫ i.hom := by
      have h₂ := congrArg (fun t => i.inv ≫ t ≫ i.hom) (Limits.IsBilimit.total hb)
      simpa [Preadditive.comp_sum, Preadditive.sum_comp] using h₂.symm
    rw [h₁]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, _, rfl⟩
  let i : E.hom.functor.obj z ≅ y := appIso E.counit y
  have h₁ := map_mem_through E.hom.functor (Iso.refl _) i.inv i.hom h
  simpa using h₁

/-- An endomorphism of the identity 1-cell that factors through the unit object acts on a model by
endomorphisms that factor through finite sums of the unit. -/
theorem factorsThroughUnit [Preadditive A] [Linear k A] {M : Model Z P A} [M.functor.Full]
    [M.functor.Faithful] [M.functor.Additive] [M.functor.Linear k]
    {f : P.carrier ⟶ B.monoidal.tensorUnit.unit} (η : 𝟙 P.carrier ⟶ f ≫ P.one)
    (ζ : f ≫ P.one ⟶ 𝟙 P.carrier) {e : 𝟭 A ⟶ 𝟭 A}
    (he : ∀ X, M.functor.map (e.app X) = endHom (linear Z) (η ≫ ζ) (M.functor.obj X)) :
    FactorsThroughUnit k e := fun X => by
  let x := M.functor.obj X
  have h := map_mem_through (image (linear Z) P.one).functor M.unit.symm
    ((unitIso Z x).inv ≫ cell (linear Z) x η ≫ (pointComp (linear Z) x f P.one).hom)
    ((pointComp (linear Z) x f P.one).inv ≫ cell (linear Z) x ζ ≫ (unitIso Z x).hom)
    (id_mem_through_generator ((image (linear Z) f).functor.obj x))
  have h₁ : M.functor.map (e.app X) ∈ through k (M.functor.obj (𝟙_ A)) (M.functor.obj X) := by
    rw [he]
    simpa [endHom, cell_comp] using h
  simpa using preimage_mem_through M.functor h₁

end StatementNotions.Functional
