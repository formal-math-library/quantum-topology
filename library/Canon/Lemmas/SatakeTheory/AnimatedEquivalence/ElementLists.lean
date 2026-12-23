import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiagramPointsTotal
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Points
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.MemberValues
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Finite lists of elements of a diagram

The elements of a diagram `X` of simplicial sets on polynomial algebras are the chains of algebras
with a simplex of the value at the last one.  If `X` takes finite sums of algebras to products, then
the constant lists of elements give all finite lists: the lists are a bar construction over the
families of algebras, and the sum of a family is left adjoint to the constant families.

## Main definitions and results

* `SatakeTheory.AnimatedEquivalence.familySumAdjunction`: sums of finite families of polynomial
  algebras.
* `SatakeTheory.AnimatedEquivalence.elementsChain X`: the elements and their chains.
* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_diagColumnIncl`: constant lists give all lists.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat CobordismProgram
  InfinityCat InfinityCat.FiniteStages DerivedGeometry

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {k : Type u} [CommRing k]

section Family

variable {N : ℕ} (b : Fin N → PolynomialAlgebraCat k)

/-- The polynomial algebra on the variables of all members of a finite family. -/
abbrev familySum : PolynomialAlgebraCat k :=
  ⟨∑ j, (b j).arity⟩

/-- The inclusion of a member. -/
def familyIncl (j : Fin N) : b j ⟶ familySum b :=
  (MvPolynomial.rename fun i => finSigmaFinEquiv ⟨j, i⟩ :
    (b j).Ring →ₐ[k] (familySum b).Ring)

variable {b} {c : PolynomialAlgebraCat k}

/-- The map out of the sum given by a family of maps. -/
def familyDesc (φ : ∀ j, b j ⟶ c) : familySum b ⟶ c :=
  (MvPolynomial.aeval fun i => polyMap (φ (finSigmaFinEquiv.symm i).1)
    (MvPolynomial.X (finSigmaFinEquiv.symm i).2) : (familySum b).Ring →ₐ[k] c.Ring)

theorem familyIncl_desc (φ : ∀ j, b j ⟶ c) (j : Fin N) : familyIncl b j ≫ familyDesc φ = φ j := by
  refine MvPolynomial.algHom_ext fun i => ?_
  refine (congrArg (polyMap (familyDesc φ)) (MvPolynomial.rename_X _ i)).trans ?_
  refine (MvPolynomial.aeval_X _ _).trans ?_
  rw [Equiv.symm_apply_apply]

theorem familySum_hom_ext {φ ψ : familySum b ⟶ c}
    (h : ∀ j, familyIncl b j ≫ φ = familyIncl b j ≫ ψ) : φ = ψ := by
  refine MvPolynomial.algHom_ext fun i => ?_
  obtain ⟨⟨j, i⟩, rfl⟩ := finSigmaFinEquiv.surjective i
  have e : polyMap (familyIncl b j) (MvPolynomial.X i) =
      MvPolynomial.X (finSigmaFinEquiv ⟨j, i⟩) := MvPolynomial.rename_X _ i
  rw [← e]
  exact AlgHom.congr_fun (φ₁ := polyMap (familyIncl b j ≫ φ)) (φ₂ := polyMap (familyIncl b j ≫ ψ))
    (h j) (MvPolynomial.X i)

end Family

variable (k) in
/-- The constant families. -/
abbrev constantFamily (N : ℕ) : PolynomialAlgebraCat k ⥤ (Fin N → PolynomialAlgebraCat k) :=
  Functor.pi' fun _ => 𝟭 _

/-- Maps out of the sum are families of maps. -/
def familyHomEquiv {N : ℕ} (b : Fin N → PolynomialAlgebraCat k) (c : PolynomialAlgebraCat k) :
    (familySum b ⟶ c) ≃ (b ⟶ (constantFamily k N).obj c) where
  toFun φ j := familyIncl b j ≫ φ
  invFun φ := familyDesc φ
  left_inv _ := familySum_hom_ext fun j => familyIncl_desc _ j
  right_inv φ := funext fun j => familyIncl_desc φ j

theorem familyHomEquiv_comp {N : ℕ} (b : Fin N → PolynomialAlgebraCat k)
    (c c' : PolynomialAlgebraCat k) (g : c ⟶ c') (h : familySum b ⟶ c) :
    familyHomEquiv b c' (h ≫ g) = familyHomEquiv b c h ≫ (constantFamily k N).map g :=
  funext fun j => (Category.assoc (familyIncl b j) h g).symm

variable (k) in
/-- The sum of a finite family, as a functor. -/
def familySumFunctor (N : ℕ) : (Fin N → PolynomialAlgebraCat k) ⥤ PolynomialAlgebraCat k :=
  Adjunction.leftAdjointOfEquiv (G := constantFamily k N) familyHomEquiv familyHomEquiv_comp

variable (k) in
/-- The sum is left adjoint to the constant families. -/
def familySumAdjunction (N : ℕ) : familySumFunctor k N ⊣ constantFamily k N :=
  Adjunction.adjunctionOfEquivLeft (G := constantFamily k N) familyHomEquiv familyHomEquiv_comp

theorem familySumAdjunction_unit_app {N : ℕ} (b : Fin N → PolynomialAlgebraCat k) (j : Fin N) :
    (familySumAdjunction k N).unit.app b j = (familyIncl b j : b j ⟶ familySum b) :=
  Category.comp_id (familyIncl b j)

theorem familyIncl_map {N : ℕ} {b b' : Fin N → PolynomialAlgebraCat k} (f : b ⟶ b') (j : Fin N) :
    familyIncl b j ≫ (familySumFunctor k N).map f = f j ≫ familyIncl b' j := by
  rw [← familySumAdjunction_unit_app, ← familySumAdjunction_unit_app]
  exact (congrFun ((familySumAdjunction k N).unit.naturality f) j).symm

theorem familySumAdjunction_counit_app (N : ℕ) (c : PolynomialAlgebraCat k) (j : Fin N) :
    familyIncl (fun _ => c) j ≫ (familySumAdjunction k N).counit.app c = 𝟙 c :=
  familyIncl_desc (fun _ => 𝟙 c) j

section Elements

variable (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u})

/-- The simplicial set of elements of a diagram: chains of polynomial algebras with a simplex of
the value at the last one. -/
def elements : SSet.{u} :=
  Bisimplicial.diag.obj (coefficientBar X ((Functor.const _).obj PUnit))

/-- The chain of polynomial algebras of an element. -/
def elementsChain : elements X ⟶ nerve (PolynomialAlgebraCat k) where
  app n := ↾fun (σ : BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n) => σ.1.1
  naturality _ _ _ := rfl

/-- The products of the values at the members of a family. -/
def familyValues (N : ℕ) : (Fin N → PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u} where
  obj b :=
    { obj := fun m => ∀ j : Fin N, (X.obj (op (b.unop j))).obj m
      map := fun θ => ↾fun x j => (X.obj (op (b.unop j))).map θ (x j)
      map_id := fun m => by
        refine ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_
        exact Functor.map_id_apply (X.obj (op (b.unop j))) m (x j)
      map_comp := fun θ θ' => by
        refine ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_
        exact Functor.map_comp_apply (X.obj (op (b.unop j))) θ θ' (x j) }
  map f :=
    { app := fun m => ↾fun x j => (X.map (f.unop j).op).app m (x j)
      naturality := fun m l θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_
        exact NatTrans.naturality_apply (X.map (f.unop j).op) θ (x j) }
  map_id b := by
    ext m x j
    exact presheafMap_id_app X (x j) rfl
  map_comp f g := by
    ext m x j
    exact presheafMap_comp_app X (g.unop j) (f.unop j) rfl (x j)

/-- The values at the sum of a family map to the products of the values. -/
def toFamilyValues (N : ℕ) :
    (familySumFunctor k N).op ⋙ X ⟶ (𝟭 (Fin N → PolynomialAlgebraCat k)).op ⋙ familyValues X N where
  app b :=
    { app := fun m => ↾fun x j => (X.map (familyIncl b.unop j).op).app m x
      naturality := fun m l θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_
        exact NatTrans.naturality_apply (X.map (familyIncl b.unop j).op) θ x }
  naturality b b' f := by
    ext m x
    exact funext fun j => (presheafMap_comp_app X (familyIncl b'.unop j)
      ((familySumFunctor k N).map f.unop) rfl x).symm.trans
        (presheafMap_comp_app X (f.unop j) (familyIncl b.unop j) (familyIncl_map f.unop j) x)

variable (G : FormalCoproduct.{u} (PolynomialAlgebraCat k) ⥤ Type u)

/-- The values of a functor on formal coproducts at the members of a family along a map of
lists. -/
def listValues {m N : ℕ} (f : Label.{u} m → Label.{u} N) :
    (Fin N → PolynomialAlgebraCat k) ⥤ Type u where
  obj b := G.obj ⟨Label m, fun i => b (f i).down⟩
  map φ := G.map ⟨id, fun i => φ (f i).down⟩
  map_id _ := G.map_id _
  map_comp {b b' b''} φ ψ := G.map_comp
    (X := ⟨Label m, fun i => b (f i).down⟩) (Y := ⟨Label m, fun i => b' (f i).down⟩)
    (Z := ⟨Label m, fun i => b'' (f i).down⟩) ⟨id, fun i => φ (f i).down⟩
    ⟨id, fun i => ψ (f i).down⟩

variable {r : ℕ} (c : ComposableArrows Arity.{u} r)

/-- The chains of stages over the elements, as a bar construction. -/
def barToColumn : Bisimplicial.diag.obj (coefficientBar (familyValues X (c.obj (Fin.last r)).len)
    (listValues G (firstToLast c))) ⟶ column G (diagramCoproducts (elementsChain X)) c where
  app n := ↾fun (s : BarSimplex (familyValues X (c.obj (Fin.last r)).len)
      (listValues G (firstToLast c)) n.unop.len n) =>
    (⟨fun j => (⟨⟨s.1.1 ⋙ Pi.eval _ j.down, PUnit.unit⟩, s.2 j.down⟩ :
      BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n), s.1.2⟩ :
        ChainData G c ((diagramCoproducts (elementsChain X)).obj n))
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    obtain ⟨⟨C, g⟩, x⟩ := s
    let s' : Label (c.obj (Fin.last r)).len → (elements X).obj n := fun j =>
      (⟨⟨C ⋙ Pi.eval _ j.down, PUnit.unit⟩, x j.down⟩ :
        BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n)
    have e : (⟨id, fun i => firstMap θ C (firstToLast c i).down⟩ :
        restrict ((diagramCoproducts (elementsChain X)).obj n) (s' ∘ firstToLast c) ⟶
          restrict ((diagramCoproducts (elementsChain X)).obj l)
            (((diagramCoproducts (elementsChain X)).map θ).f ∘ s' ∘ firstToLast c)) =
          restrictHom ((diagramCoproducts (elementsChain X)).map θ) (s' ∘ firstToLast c) :=
      FormalCoproduct.hom_ext rfl fun i => rfl
    exact congrArg (fun h => (⟨((diagramCoproducts (elementsChain X)).map θ).f ∘ s', G.map h g⟩ :
      ChainData G c ((diagramCoproducts (elementsChain X)).obj l))) e

instance isIso_barToColumn : IsIso (barToColumn X G c) := by
  have : ∀ n, IsIso ((barToColumn X G c).app n) := fun n => by
    refine (CategoryTheory.isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun (d : ChainData G c ((diagramCoproducts (elementsChain X)).obj n)) =>
        let s (j : Fin (c.obj (Fin.last r)).len) :
          BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n := d.1 ⟨j⟩
        (⟨⟨Functor.pi' fun j => (s j).1.1, d.2⟩, fun j => (s j).2⟩ :
          BarSimplex (familyValues X (c.obj (Fin.last r)).len)
            (listValues G (firstToLast c)) n.unop.len n), fun s => rfl, fun s => rfl⟩)
  exact NatIso.isIso_of_isIso_app _

/-- The chains of stages with one element, as a bar construction. -/
def barToDiagColumn : Bisimplicial.diag.obj (coefficientBar X
    (constantFamily k (c.obj (Fin.last r)).len ⋙ listValues G (firstToLast c))) ⟶
      diagColumn G (diagramCoproducts (elementsChain X)) c where
  app n := ↾fun (s : BarSimplex X (constantFamily k (c.obj (Fin.last r)).len ⋙
      listValues G (firstToLast c)) n.unop.len n) =>
    (⟨(⟨⟨s.1.1, PUnit.unit⟩, s.2⟩ : BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n),
      s.1.2⟩ : Σ σ : ((diagramCoproducts (elementsChain X)).obj n).I,
        G.obj (restrict _ fun _ : Label (c.obj 0).len => σ))
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    obtain ⟨⟨C, g⟩, x⟩ := s
    let σ : (elements X).obj n :=
      (⟨⟨C, PUnit.unit⟩, x⟩ : BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n)
    have e : (⟨id, fun _ => firstMap θ C⟩ :
        restrict ((diagramCoproducts (elementsChain X)).obj n)
            (fun _ : Label (c.obj 0).len => σ) ⟶
          restrict ((diagramCoproducts (elementsChain X)).obj l)
            fun _ => ((diagramCoproducts (elementsChain X)).map θ).f σ) =
          restrictHom ((diagramCoproducts (elementsChain X)).map θ) fun _ => σ :=
      FormalCoproduct.hom_ext rfl fun i => rfl
    exact congrArg (fun h => (⟨((diagramCoproducts (elementsChain X)).map θ).f σ, G.map h g⟩ :
      Σ σ : ((diagramCoproducts (elementsChain X)).obj l).I,
        G.obj (restrict _ fun _ : Label (c.obj 0).len => σ))) e

instance isIso_barToDiagColumn : IsIso (barToDiagColumn X G c) := by
  have : ∀ n, IsIso ((barToDiagColumn X G c).app n) := fun n => by
    refine (CategoryTheory.isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun (d : Σ σ : ((diagramCoproducts (elementsChain X)).obj n).I,
          G.obj (restrict _ fun _ : Label (c.obj 0).len => σ)) =>
        let s : BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n := d.1
        (⟨⟨s.1.1, d.2⟩, s.2⟩ : BarSimplex X (constantFamily k (c.obj (Fin.last r)).len ⋙
          listValues G (firstToLast c)) n.unop.len n), fun s => rfl, fun s => rfl⟩)
  exact NatIso.isIso_of_isIso_app _

/-- **Constant lists of elements give all lists**: if the diagram takes finite sums to products up
to weak equivalence, the chains of stages with one element are weakly equivalent to all. -/
theorem isWeakEquivalence_diagColumnIncl
    (hX : ∀ (N : ℕ) (b : (Fin N → PolynomialAlgebraCat k)ᵒᵖ),
      IsWeakEquivalence ((toFamilyValues X N).app b)) :
    IsWeakEquivalence (diagColumnIncl G (diagramCoproducts (elementsChain X)) c) := by
  let N := (c.obj (Fin.last r)).len
  let Φ := listValues G (firstToLast c)
  have h₁ := isWeakEquivalence_diag_coefficientBarMap_of_adjunction (familySumAdjunction k N) X Φ
  have h₂ := isWeakEquivalence_diag_coefficientBarMap (Φ := Φ) (toFamilyValues X N) (hX N)
  have h := (h₁.comp h₂).comp (isWeakEquivalence_of_isIso (barToColumn X G c))
  refine (isWeakEquivalence_of_isIso (barToDiagColumn X G c)).of_comp_left ?_
  refine Eq.subst (motive := IsWeakEquivalence) ?_ h
  ext n s
  obtain ⟨⟨C, g⟩, x⟩ := s
  have key : (fun j : Fin N => (X.map (familyIncl (fun _ => C.obj (Fin.last _)) j).op).app n
      ((X.map ((familySumAdjunction k N).counit.app (C.obj (Fin.last _))).op).app n x)) =
        fun _ => x := funext fun j =>
    (presheafMap_comp_app X (familyIncl (fun _ => C.obj (Fin.last _)) j)
      ((familySumAdjunction k N).counit.app (C.obj (Fin.last _))) rfl x).symm.trans
        (presheafMap_id_app X x (familySumAdjunction_counit_app N _ j))
  exact congrArg (fun y : Fin N → (X.obj (op (C.obj (Fin.last _)))).obj n =>
    (⟨fun j => (⟨⟨C, PUnit.unit⟩, y j.down⟩ :
      BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n), g⟩ :
        ChainData G c ((diagramCoproducts (elementsChain X)).obj n))) key

end Elements

end SatakeTheory.AnimatedEquivalence

end
