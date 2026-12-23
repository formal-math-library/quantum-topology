import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.Semisimple
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# A projective separator of a finite category

A finite linear category has a projective object `Q` that detects zero morphisms: the sum of
projective objects mapping onto the simple objects, one in each class. Hence a morphism vanishes
as soon as it vanishes on a basis of the morphisms out of `Q`.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 1.8.
-/

open CategoryTheory Limits

namespace Canon

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [IsFiniteCategory k C]

include k in
/-- A finite category has a projective object that detects zero morphisms. -/
theorem exists_projective_separator :
    ∃ Q : C, Projective Q ∧ ∀ {X Y : C} (g : X ⟶ Y), (∀ h : Q ⟶ X, h ≫ g = 0) → g = 0 := by
  classical
  have := IsFiniteCategory.enoughProjectives (k := k) (C := C)
  have := IsFiniteCategory.finite_simpleClass (k := k) (C := C)
  have := Abelian.hasFiniteBiproducts (C := C)
  have hQ : Projective (⨁ fun s : SimpleClass C => Projective.over s.rep) :=
    ⟨fun f e _ => ⟨biproduct.desc fun b => Projective.factorThru 
      (biproduct.ι (fun s : SimpleClass C => Projective.over s.rep) b ≫ f) e,
      biproduct.hom_ext' _ _ fun b => by simp⟩⟩
  refine ⟨⨁ fun s : SimpleClass C => Projective.over s.rep, hQ, fun {X Y} g hg => ?_⟩
  by_contra hne
  have := (IsLocallyFinite.hasFiniteLength (k := k) (Abelian.image g)).1
  have hz : ¬IsZero (Abelian.image g) := fun h => hne (by
    rw [← Abelian.image.fac g, h.eq_of_tgt (Abelian.factorThruImage g) 0, zero_comp])
  obtain ⟨S, hS⟩ := exists_simple_subobject hz
  obtain ⟨e⟩ := SimpleClass.rep_mk (S : C)
  let q : (⨁ fun s : SimpleClass C => Projective.over s.rep) ⟶ (S : C) :=
    biproduct.π _ (SimpleClass.mk (S : C)) ≫ Projective.π _ ≫ e.hom
  have h0 : (q ≫ S.arrow) ≫ Abelian.image.ι g = 0 := by
    have h := hg (Projective.factorThru (q ≫ S.arrow) (Abelian.factorThruImage g))
    calc _ = Projective.factorThru (q ≫ S.arrow) (Abelian.factorThruImage g) ≫
          Abelian.factorThruImage g ≫ Abelian.image.ι g := by
            rw [Projective.factorThru_comp_assoc]
      _ = 0 := (congrArg _ (Abelian.image.fac g)).trans h
  rw [← zero_comp (f := Abelian.image.ι g), cancel_mono, ← zero_comp (f := S.arrow), cancel_mono]
    at h0
  have : Epi q := inferInstanceAs
    (Epi (biproduct.π (fun s : SimpleClass C => Projective.over s.rep) _ ≫ Projective.π _ ≫ e.hom))
  exact id_nonzero (S : C) (by rw [← cancel_epi q, h0, zero_comp, comp_zero])

variable {k C}

omit [IsFiniteCategory k C] in
/-- A morphism that vanishes on a basis of the morphisms out of a separator is zero. -/
theorem eq_zero_of_separator {Q : C}
    (hQ : ∀ {X Y : C} (g : X ⟶ Y), (∀ h : Q ⟶ X, h ≫ g = 0) → g = 0) {X Y : C} (g : X ⟶ Y)
    {ι : Type*} (b : Module.Basis ι k (Q ⟶ X)) (h : ∀ i, b i ≫ g = 0) : g = 0 :=
  hQ g fun f => LinearMap.congr_fun (b.ext (f₁ := Linear.rightComp k Q g) (f₂ := 0) h) f

/-- Every object receives an epimorphism from a finite sum of copies of a separator. -/
theorem exists_epi_copies_of_separator {Q : C}
    (hQ : ∀ {X Y : C} (g : X ⟶ Y), (∀ h : Q ⟶ X, h ≫ g = 0) → g = 0) [HasFiniteBiproducts C]
    (X : C) :
    Epi (biproduct.desc fun i => Module.finBasis k (Q ⟶ X) i) :=
  Preadditive.epi_of_cancel_zero _ fun g hg =>
    eq_zero_of_separator hQ g (Module.finBasis k (Q ⟶ X)) fun i => by
      simpa using congrArg (biproduct.ι _ i ≫ ·) hg

end Canon
