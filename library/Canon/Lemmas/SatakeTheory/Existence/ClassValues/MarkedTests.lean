import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ReducedTests
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.SpanValues

/-!
# Objects over operations as test points at their operations

An object over an operation and an algebra is a test point with a map to its operation, and maps of
objects over a fixed algebra keep the algebras of the test points.

## Main definitions and results

* `SatakeTheory.ReducedTest.mark`: the map of the test point of an object to its operation.
* `SatakeTheory.ReducedTest.keepsAlgebra_map`: maps over a fixed algebra.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry LanglandsTheory
  LanglandsSpectral

namespace SatakeTheory.ReducedTest

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
  {q : C ⥤ Operation π × CommAlgCat.{u} k} {c c' : C} {ρ ρ' : Operation π} {R R' : CommAlgCat.{u} k}

/-- The operation of the test point of an object over an operation. -/
def mark (h : q.obj c = (ρ, R)) : (operation q).obj ((ofObject q).obj c) ⟶ ρ :=
  eqToHom (congrArg Prod.fst h)

/-- Maps of objects are maps over their operations. -/
theorem map_mark {m : c ⟶ c'} {f : ρ ⟶ ρ'} {φ : R ⟶ R'} (h : q.IsHomLift (Prod.mkHom f φ) m)
    (hc : q.obj c = (ρ, R)) (hc' : q.obj c' = (ρ', R')) :
    (operation q).map ((ofObject q).map m) ≫ mark hc' = mark hc ≫ f := by
  have e := congrArg Prod.fst (IsHomLift.fac' q (Prod.mkHom f φ) m)
  simp only [prod_comp, Prod.mkHom] at e
  change (q.map m).1 ≫ eqToHom _ = eqToHom _ ≫ f
  rw [e]
  simp

/-- The resolved algebras of a map of objects are those of the map below. -/
theorem algebras_map {m : c ⟶ c'} {f : ρ ⟶ ρ'} {φ : R ⟶ R'} (h : q.IsHomLift (Prod.mkHom f φ) m) :
    (algebras q).app (op ⦋1⦌) (ComposableArrows.mk₁ ((ofObject q).map m)) =
      (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) := by
  obtain ⟨h₀, h₁, e⟩ := exists_cases_mk₁ (mk₁_map_of_isHomLift h)
  refine congrArg ((resolvedPoints k).app _) ((nerveMap_app_mk₁ _ _).trans
    (ComposableArrows.ext₁ (congrArg Prod.snd h₀) (congrArg Prod.snd h₁) ?_))
  refine (congrArg Prod.snd e).trans ?_
  simp only [prod_comp, eqToHom_snd]
  rfl

/-- Maps of objects over a fixed algebra keep the algebra. -/
theorem keepsAlgebra_map {m : c ⟶ c'} {f : ρ ⟶ ρ'} (h : q.IsHomLift (Prod.mkHom f (𝟙 R)) m) :
    KeepsAlgebra (algebras q) ((ofObject q).map m) := by
  refine (algebras_map h).trans ((congrArg _ (nerve.σ₀_mk₀_eq R).symm).trans
    ((SSet.σ_naturality_apply (resolvedPoints k) 0 _).trans ?_))
  refine congrArg (fun x => (DGAlgebra k).σ 0 ((resolvedPoints k).app _ x))
    (ComposableArrows.ext₀ ?_)
  exact (congrArg Prod.snd (IsHomLift.domain_eq q (Prod.mkHom f (𝟙 R)) m)).symm

omit [CharZero k] in
/-- Composites of maps of objects over a fixed algebra. -/
theorem isHomLift_comp {c'' : C} {ρ'' : Operation π} {m : c ⟶ c'} {m' : c' ⟶ c''} {f : ρ ⟶ ρ'}
    {f' : ρ' ⟶ ρ''} (h : q.IsHomLift (Prod.mkHom f (𝟙 R)) m)
    (h' : q.IsHomLift (Prod.mkHom f' (𝟙 R)) m') :
    q.IsHomLift (Prod.mkHom (f ≫ f') (𝟙 R)) (m ≫ m') := by
  have : q.IsHomLift (Prod.mkHom f (𝟙 R) ≫ Prod.mkHom f' (𝟙 R)) (m ≫ m') := inferInstance
  rwa [show Prod.mkHom f (𝟙 R) ≫ Prod.mkHom f' (𝟙 R) = Prod.mkHom (f ≫ f') (𝟙 R) from
    Prod.ext rfl (Category.comp_id _)] at this

/-! ### Classes at objects over colours -/

section Classes

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (operation q)) ⟶ W} (hG : G ≫ ω = smallNerveMap (Comma.snd _ _))
  (A : SheafHo ω β) {S : O} {a : Fin (π.obj S).card} {c'' : C} {R'' : CommAlgCat.{u} k}

/-- A class of a sheaf at an object over a colour moves along a map of objects. -/
def Moves (m : c ⟶ c') (hc : q.obj c = (operationAt (𝟙 S) a, R))
    (hc' : q.obj c' = (operationAt (𝟙 S) a, R')) (ξ η : ClassTuple k) : Prop :=
  ∃ w, MovesTo hG A ((ofObject q).map m) (g := mark hc) (g' := mark hc') w ξ η

variable {hG A} {m : c ⟶ c'} {m' : c' ⟶ c''} {hc : q.obj c = (operationAt (𝟙 S) a, R)}
  {hc' : q.obj c' = (operationAt (𝟙 S) a, R')} {hc'' : q.obj c'' = (operationAt (𝟙 S) a, R'')}
  {ξ η η' θ : ClassTuple k}

/-- All classes move. -/
theorem exists_moves (h : IsClassAt hG A (mark hc) ξ) {φ : R ⟶ R'}
    (hm : q.IsHomLift (Prod.mkHom (𝟙 (operationAt (𝟙 S) a)) φ) m)
    (hc' : q.obj c' = (operationAt (𝟙 S) a, R')) :
    ∃ η, Moves hG A m hc hc' ξ η := by
  have w := (map_mark hm hc hc').trans (Category.comp_id _)
  obtain ⟨η, h⟩ := h.exists_movesTo ((ofObject q).map m) w
  exact ⟨η, w, h⟩

namespace Moves

theorem source (h : Moves hG A m hc hc' ξ η) : IsClassAt hG A (mark hc) ξ :=
  h.2.source

theorem target (h : Moves hG A m hc hc' ξ η) : IsClassAt hG A (mark hc') η :=
  h.2.target

theorem unique (h : Moves hG A m hc hc' ξ η) (h' : Moves hG A m hc hc' ξ η') : η = η' :=
  h.2.unique h'.2

/-- The identity keeps classes. -/
protected theorem id (h : IsClassAt hG A (mark hc) ξ) : Moves hG A (𝟙 c) hc hc ξ ξ := by
  have key : ∀ {i : (ofObject q).obj c ⟶ (ofObject q).obj c} (_ : i = 𝟙 _),
      ∃ w, MovesTo hG A i (g := mark hc) (g' := mark hc) w ξ ξ := by
    rintro _ rfl
    exact ⟨Functor.map_id_comp _ _, h.movesTo_id _⟩
  exact key ((ofObject q).map_id c)

/-- Signs of classes move. -/
theorem smul (h : Moves hG A m hc hc' ξ η) (n : ℤ) :
    Moves hG A m hc hc' (ξ.smul n.negOnePow) (η.smul n.negOnePow) :=
  ⟨_, h.2.smul n⟩

/-- Classes keep their degrees when they move. -/
theorem degree_iff (h : Moves hG A m hc hc' ξ η) {n : ℤ} :
    (∀ q, (η.cls q).1 = n) ↔ ∀ p, (ξ.cls p).1 = n :=
  h.2.degree_iff

/-- Where a class moves to along the second of two maps is seen along the composite. -/
theorem of_comp (h : Moves hG A m hc hc' ξ η) {x : c ⟶ c''} (h' : Moves hG A x hc hc'' ξ θ)
    (e : m ≫ m' = x) {φ : R' ⟶ R''} (hm : q.IsHomLift (Prod.mkHom (𝟙 (operationAt (𝟙 S) a)) φ) m') :
    Moves hG A m' hc' hc'' η θ :=
  ⟨(map_mark hm hc' hc'').trans (Category.comp_id _), h.2.of_comp h'.2
    (((ofObject q).map_comp m m').symm.trans (congrArg _ e)) _⟩

end Moves

end Classes

end SatakeTheory.ReducedTest
