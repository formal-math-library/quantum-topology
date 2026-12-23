import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Free
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreComparison
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.Criterion
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.DualClosure
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Equivalences out of presented symmetric monoidal bicategories

If the generating objects of a presentation have duals, every word has one, and if the generating
1-morphisms have right adjoints, every sentence has one. The criterion for equivalences therefore
applies to homomorphisms out of such presented bicategories.
-/

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

universe u w v t

variable {P : SymmetricMonoidalPresentation.{u}}

/-- If the generating objects have duals, every word has one. -/
theorem nonempty_dualData (h : ∀ x : P.Obj, Nonempty (DualData (Free.mk (P := P) (.of x))))
    (a : Free P) : Nonempty (DualData a) := by
  obtain ⟨a⟩ := a
  induction a with
  | unit => exact nonempty_dualData_unit (Free P)
  | of x => exact h x
  | tensor a b iha ihb => exact nonempty_dualData_tensorObj iha ihb

/-- If the generating 1-morphisms have right adjoints, every sentence has one. -/
theorem isLeftAdjoint
    (h : ∀ {a b : Word P.Obj} (f : P.Hom a b), IsLeftAdjoint (Free.ofHom (P := P) f))
    {a b : Free P} (f : a ⟶ b) : IsLeftAdjoint f := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  change Sentence P.Hom a b at f
  induction f with
  | of f => exact h f
  | id a => exact IsLeftAdjoint.mk (Bicategory.Adjunction.id (Free.mk (P := P) a))
  | idInv a =>
    exact IsLeftAdjoint.mk (BicatAdjunction.ofIsoLeft
      (Bicategory.Adjunction.id (Free.mk (P := P) a))
      (WeakInverse.isoInv
        (⟨cohIso (Coherence.idUnit a), cohIso (Coherence.idCounit a)⟩ :
          WeakInverse (𝟙 (Free.mk (P := P) a)) (Sentence.idInv a))
        (⟨(λ_ _).symm, λ_ _⟩ : WeakInverse (𝟙 (Free.mk (P := P) a)) (𝟙 _))
        (Iso.refl _)).symm)
  | assoc a b c =>
    exact IsLeftAdjoint.mk (Canon.Equivalence.homAdjunction
      (associator (Free.mk (P := P) a) (Free.mk b) (Free.mk c)))
  | assocInv a b c =>
    exact IsLeftAdjoint.mk (Canon.Equivalence.invAdjunction
      (associator (Free.mk (P := P) a) (Free.mk b) (Free.mk c)))
  | leftUnitor a =>
    exact IsLeftAdjoint.mk (Canon.Equivalence.homAdjunction (leftUnitor (Free.mk (P := P) a)))
  | leftUnitorInv a =>
    exact IsLeftAdjoint.mk (Canon.Equivalence.invAdjunction (leftUnitor (Free.mk (P := P) a)))
  | rightUnitor a =>
    exact IsLeftAdjoint.mk (Canon.Equivalence.homAdjunction (rightUnitor (Free.mk (P := P) a)))
  | rightUnitorInv a =>
    exact IsLeftAdjoint.mk (Canon.Equivalence.invAdjunction (rightUnitor (Free.mk (P := P) a)))
  | braiding a b =>
    exact IsLeftAdjoint.mk
      (BicatAdjunction.braiding (Free.mk (P := P) a) (Free.mk b))
  | braidingInv a b =>
    exact IsLeftAdjoint.mk (BicatAdjunction.ofIsoLeft
      (BicatAdjunction.braiding (Free.mk (P := P) b) (Free.mk a))
      (WeakInverse.isoInv
        (⟨cohIso (Coherence.braidingUnit a b), cohIso (Coherence.braidingCounit a b)⟩ :
          WeakInverse (braiding (Free.mk (P := P) a) (Free.mk b)) (Sentence.braidingInv a b))
        (braidingInverse (Free.mk (P := P) a) (Free.mk b)) (Iso.refl _)).symm)
  | @comp a b c f g ihf ihg =>
    obtain ⟨⟨r⟩⟩ := ihf
    obtain ⟨⟨s⟩⟩ := ihg
    exact IsLeftAdjoint.mk (r.adj.comp s.adj)
  | @tensor a a' b b' f g ihf ihg =>
    obtain ⟨⟨r⟩⟩ := ihf
    obtain ⟨⟨s⟩⟩ := ihg
    exact IsLeftAdjoint.mk (BicatAdjunction.tensor r.adj s.adj)

/-- A homomorphism out of a presented bicategory whose generating objects have duals and whose
generating 1-morphisms have right adjoints is an equivalence as soon as it reaches every object and
every 1-morphism out of the unit and is bijective on the 2-morphisms out of the identity of the
unit. -/
theorem isEquivalence_of_dual {C : Type t} [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]
    (H : SymmetricMonoidalHomomorphism P.Free C)
    (hdual : ∀ x : P.Obj, Nonempty (DualData (Free.mk (P := P) (.of x))))
    (hadj : ∀ {a b : Word P.Obj} (f : P.Hom a b), IsLeftAdjoint (Free.ofHom (P := P) f))
    (hobj : ∀ c : C, ∃ a : P.Free, AreEquivalentObjects (H.obj a) c)
    (hhom : ∀ (a : P.Free) (k : H.obj unit ⟶ H.obj a), ∃ g, Nonempty (H.map g ≅ k))
    (hend : ∀ x : (unit : P.Free) ⟶ unit,
      Function.Bijective (H.map₂ : (𝟙 (unit : P.Free) ⟶ x) → _)) : H.IsEquivalence :=
  H.isEquivalence_of_dual (nonempty_dualData hdual) (fun g => isLeftAdjoint (fun f => hadj f) g)
    hobj hhom hend

end Canon.SymmetricMonoidalPresentation.Free
