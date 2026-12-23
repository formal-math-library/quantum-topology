/-
Functions up to the degree as pseudofunctors.
-/
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.StatementNotions.Dicategory.Graded
import Canon.Lemmas.StatementNotions.Tricategory.BicategoryNerve
import Canon.Lemmas.StatementNotions.Trifunctor.OneLabel
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Delooping

/-!
# Functions up to the degree

The elements of a monoid `N` with a homomorphism `d` to a commutative monoid form a monoidal
2-category, with one isomorphism between any two elements of the same degree. A function `φ` from a
commutative monoid to `N` respects the unit and the products in it precisely if `d ∘ φ` is a
homomorphism.

## Main definitions and results

* `StatementNotions.OneLabel.degrees d`: the elements of `N`, with the isomorphisms given by degrees.
* `StatementNotions.OneLabel.elements A`: a commutative monoid as a monoidal 2-category without
  morphisms.
* `StatementNotions.OneLabel.ofFunction d φ`: a function as a pseudofunctor.
* `StatementNotions.OneLabel.respectsProducts_ofFunction_iff`
-/

universe u v

noncomputable section

open CategoryTheory Bicategory HigherCat FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions.OneLabel

instance (C : Dicategory smc.{u, v}) [IsThin (HomotopyTwoCategory C)]
    (a b : (HomotopyTwoCategory.delooping C).Obj) :
    IsThin ((HomotopyTwoCategory.delooping C).Hom a b) :=
  ‹IsThin (HomotopyTwoCategory C)›

variable {N Q : Type} [MulOne N] [CommMonoid Q] (d : N →* Q)

/-- The elements of a monoid, with one 1-morphism between two elements of the same degree. -/
abbrev degrees : Dicategory smc.{0, 0} := Graded.dicategory d (⊤ : Con PUnit.{1})

variable {d}

instance : IsThin (HomotopyTwoCategory (degrees d)) where
  hom_eq {a b} f g := by
    rcases f with ⟨f, hf, hf'⟩
    rcases g with ⟨g, hg, hg'⟩
    obtain rfl : f = g := DegreeCategory.ext (Graded.Arrow.ext
      (congrArg DegreeCategory.val (hf.trans hg.symm))
      (congrArg DegreeCategory.val (hf'.trans hg'.symm)) rfl)
    rfl
  hom₂_eq {a b f g} := Quotient.ind₂ fun η θ => congrArg (Quotient.mk _)
    (Subtype.ext (DegreeCategory.ext (Graded.Cell.ext
      (congrArg DegreeCategory.val (η.2.1.trans θ.2.1.symm)) rfl)))

/-- An element as an object. -/
def ofElement (n : N) : HomotopyTwoCategory (degrees d) := ⟨(⟨n⟩ : DegreeCategory d)⟩

/-- The 1-morphism between two elements of the same degree. -/
def ofDegree {m n : N} (h : d m = d n) :
    (ofElement m : HomotopyTwoCategory (degrees d)) ⟶ ofElement n :=
  ⟨⟨(⟨⟨m, n, ⟨⟩, h⟩⟩ : DegreeCategory _), rfl, rfl⟩⟩

/-- Elements are equivalent precisely if they have the same degree. -/
theorem equivalent_iff {m n : N} :
    Equivalent (HomotopyTwoCategory (degrees d)) (ofElement m) (ofElement n) ↔ d m = d n := by
  constructor
  · rintro ⟨⟨f, hf, hf'⟩, -⟩
    exact (congrArg (fun x => d (DegreeCategory.val x)) hf).symm.trans
      ((DegreeCategory.val f).deg_eq.trans (congrArg (fun x => d (DegreeCategory.val x)) hf'))
  · intro h
    exact ⟨ofDegree h, ofDegree h.symm, ⟨IsThin.iso _ _⟩, ⟨IsThin.iso _ _⟩⟩

variable (A : Type) [AddCommMonoid A]

/-- A commutative monoid as a monoidal 2-category without morphisms, in Segal form. -/
abbrev elements : SegalGamma ⥤ Bicat.{0, 0, 0} :=
  gammaSet.obj (AddCommMonCat.of A) ⋙ typeToCat ⋙ locallyDiscrete

variable {A} (d) (φ : A → N)

/-- A function on a commutative monoid as a pseudofunctor. -/
def ofFunction : (elements A).obj (1 : ℕ) ⥤ᵖ HomotopyTwoCategory (degrees d) :=
  IsThin.pseudofunctor (fun x => ofElement (φ (x.as.as 0)))
    fun g => ofDegree (congrArg (fun x : Fin 1 → A => d (φ (x 0))) (Discrete.eq_of_hom g.as))

/-- **The unit and the products are respected precisely if the degree is a homomorphism.** -/
theorem respectsProducts_ofFunction_iff : RespectsProducts (P := elements A)
      (𝒯 := HomotopyTwoCategory.delooping (degrees d)) (a := ⟨⟩) (ofFunction d φ) ↔
    d (φ 0) = 1 ∧ ∀ a b, d (φ (a + b)) = d (φ a) * d (φ b) := by
  have h (a : Fin 2 → A) : Equivalent (HomotopyTwoCategory (degrees d))
      (ofElement (φ (gammaPush (SegalGamma.segalMorphism 2 0).hom.toFun a 0) *
        φ (gammaPush (SegalGamma.segalMorphism 2 1).hom.toFun a 0)))
      (ofElement (φ (gammaPush gammaFold.hom.toFun a 0))) ↔
      d (φ (a 0 + a 1)) = d (φ (a 0)) * d (φ (a 1)) := by
    obtain ⟨h₁, h₂, h₃⟩ := gammaPush_arrowMap a
    rw [← arrowMap_fst, ← arrowMap_snd, ← arrowMap_fold, h₁, h₂, h₃, equivalent_iff, map_mul,
      eq_comm]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨((equivalent_iff.1 (h₁ ⟨⟨![]⟩⟩)).symm.trans (map_one d)),
      fun a b => (h ![a, b]).1 (h₂ ⟨⟨![a, b]⟩⟩)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun z => equivalent_iff.2 ((map_one d).trans h₁.symm),
      fun z => (h z.as.as).2 (h₂ _ _)⟩

end StatementNotions.OneLabel
