import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences

/-!
# Pairs along equivalences

Let two morphisms of prestacks in groupoids, with a transformation between their composites to a
third one, make their source the fibre product.  Then it is the fibre product with every prestack
that is equivalent to the first factor.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_pairLift_congr`
* `SatakeTheory.MainEquivalence.isPointEquivalence_pairLift_along`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct FiberProductPoint)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {V W X X' Y Z : ClassicalPrestack k}
  {A : V.toBasedCategory ⥤ᵇ X.toBasedCategory} {B : V.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {p p' : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} {q : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}

/-- Squares after isomorphisms. -/
private theorem comp_eq_iff_of_squares {C : Type*} [Category* C] {a b a' b' c d : C}
    {x : a' ⟶ a} {y : b' ⟶ b} [IsIso x] {m' : a' ⟶ b'} {m : a ⟶ b} (h : x ≫ m = m' ≫ y)
    {s : a ⟶ c} {t : b ⟶ d} {n : c ⟶ d} :
    m' ≫ y ≫ t = (x ≫ s) ≫ n ↔ m ≫ t = s ≫ n := by
  rw [← Category.assoc, ← h, Category.assoc, Category.assoc, cancel_epi]

/-- Pairs over another morphism that is isomorphic. -/
theorem isPointEquivalence_pairLift_congr {θ : A.comp p ⟶ B.comp q}
    (h : IsPointEquivalence (pairLift A B θ)) (ε : p' ⟶ p) :
    IsPointEquivalence (pairLift A B (BasedCategory.whiskerLeft A ε ≫ θ)) := by
  let E (x : X.obj) : p'.obj x ⟶ p.obj x := ε.toNatTrans.app x
  have hE (x : X.obj) : IsIso (E x) := isIso_transformation_app ε x
  have hn {x x' : X.obj} (m : x ⟶ x') : E x ≫ p.map m = p'.map m ≫ E x' :=
    (ε.toNatTrans.naturality m).symm
  refine ⟨fun a b => ⟨fun m m' e => ?_, fun m => ?_⟩, fun w => ?_⟩
  · have e₁ : A.map m = A.map m' := congrArg FiberProductPoint.Hom.fst e
    have e₂ : B.map m = B.map m' := congrArg FiberProductPoint.Hom.snd e
    exact (h.1 a b).1 (FiberProductPoint.Hom.ext e₁ e₂)
  · let m₁ : A.obj a ⟶ A.obj b := FiberProductPoint.Hom.fst m
    let m₂ : B.obj a ⟶ B.obj b := FiberProductPoint.Hom.snd m
    obtain ⟨φ, hφ⟩ := (h.1 a b).2 ⟨m₁, m₂, (comp_eq_iff_of_squares (hn m₁)).1
      (FiberProductPoint.Hom.w m)⟩
    have e₁ : A.map φ = m₁ := congrArg FiberProductPoint.Hom.fst hφ
    have e₂ : B.map φ = m₂ := congrArg FiberProductPoint.Hom.snd hφ
    exact ⟨φ, FiberProductPoint.Hom.ext e₁ e₂⟩
  · obtain ⟨x, y, i, hi⟩ := w
    have h₁ : Z.p.IsHomLift (𝟙 (X.p.obj x)) (inv (E x)) :=
      have := ε.isHomLift' x
      IsHomLift.lift_id_inv_isIso Z.p (X.p.obj x) (E x)
    obtain ⟨a, μ, hμ⟩ := h.2 ⟨x, y, (asIso (E x)).symm.trans i,
      IsHomLift.comp_lift_id_right' Z.p (𝟙 (X.p.obj x)) (inv (E x)) (X.p.obj x) i.hom⟩
    let μ₁ : A.obj a ⟶ x := FiberProductPoint.Hom.fst μ
    let μ₂ : B.obj a ⟶ y := FiberProductPoint.Hom.snd μ
    have hw := (comp_eq_iff_of_squares (hn μ₁)).2 (FiberProductPoint.Hom.w μ)
    refine ⟨a, ⟨μ₁, μ₂, (congrArg (p'.map μ₁ ≫ ·) (IsIso.hom_inv_id_assoc (E x) i.hom).symm).trans
      hw⟩, ?_⟩
    have hμ : (fiberProduct p q).p.IsHomLift (𝟙 (X.p.obj x)) μ := hμ
    exact IsHomLift.of_fac' (fiberProduct p' q).p _ _
      (IsHomLift.domain_eq (fiberProduct p q).p (𝟙 (X.p.obj x)) μ) rfl
      (IsHomLift.fac' (fiberProduct p q).p (𝟙 (X.p.obj x)) μ)

variable {F : ClassicalPrestack k} {C : V.toBasedCategory ⥤ᵇ F.toBasedCategory}
  {U : F.toBasedCategory ⥤ᵇ X.toBasedCategory} {U' : F.toBasedCategory ⥤ᵇ X'.toBasedCategory}
  {r : X'.toBasedCategory ⥤ᵇ Z.toBasedCategory}

/-- **Pairs along equivalences of the first prestacks.** -/
theorem isPointEquivalence_pairLift_along (hU : IsPointEquivalence U) (hU' : IsPointEquivalence U')
    {θ : A.comp p ⟶ B.comp q} (h : IsPointEquivalence (pairLift A B θ)) (α : A ⟶ C.comp U)
    (ε : U'.comp r ⟶ U.comp p) :
    IsPointEquivalence (pairLift (C.comp U') B (q := q) (BasedCategory.whiskerLeft C ε ≫
      BasedCategory.whiskerRight (invTransformation α) p ≫ θ)) := by
  have h₁ := (hU.fiberProductMapFst p q).of_comp_hom h (invTransformation (pairLiftMapFst α θ))
  exact (isPointEquivalence_pairLift_congr h₁ ε).comp (hU'.fiberProductMapFst r q)

end SatakeTheory.MainEquivalence

end
