import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.ApartPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartGrassmannian
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.GluedChains

/-!
# Labels of steps at disjoint labels

The steps of a chain with a frame at disjoint labels are points of the Grassmannian at these labels.

## Main definitions and results

* `SatakeTheory.LocalHecke.keepsLabel_apartPoint`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (colour heckeInputs labelMap Label)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) (n : ℕ)

/-- Chains with a frame over an identity are points of the Grassmannian with the same labels. -/
theorem keepsLabel_firstGrassmannian (i) : KeepsLabel (firstLabels hL (isParallel_identity n))
    (grassmannianLabels k H X n) i i (firstGrassmannian hL hH n) := fun _ => HEq.rfl

/-- A step of a tuple is a point of the Grassmannian with the same label. -/
theorem keepsLabel_stepGrassmannian (a : Fin (n + 1)) : KeepsLabel
    (firstLabels hL (isParallel_colourIdentity (steps (n + 1)) a rfl)) (grassmannianLabels k H X 0)
      (0 : Fin 1) (0 : Fin 1) (stepGrassmannian hL hH n a) :=
  KeepsLabel.of_extension (keepsLabel_firstTransport hL (isParallel_memberOperation n a) _
    (memberStep n a) (0 : Fin 1)) (isPointEquivalence_memberStep hL hH n a).2
      ((keepsLabel_firstTransport hL (isParallel_memberOperation n a) (isParallel_identity 0)
        (aloneStep n a) (0 : Fin 1)).comp (keepsLabel_firstGrassmannian hL hH 0 (0 : Fin 1)))
        (exists_stepGrassmannian hL hH n a).choose_spec.2.some

/-- **A step at disjoint labels is a point of the Grassmannian at its label.** -/
theorem keepsLabel_apartPoint (a : Fin (n + 1)) :
    KeepsLabel (firstLabels hL (isParallel_apartSteps n)) (grassmannianLabels k H X 0) a (0 : Fin 1)
      (apartPoint hL hH n a) :=
  (congrArg (fun i => KeepsLabel (firstLabels hL (isParallel_apartSteps n)) _ i (0 : Fin 1)
    (apartPoint hL hH n a)) (labelMap_toStep n a (0 : Fin 1))).mp
      ((keepsLabel_firstTransport hL (isParallel_apartSteps n)
        (isParallel_colourIdentity (steps (n + 1)) a rfl) (toStep n a) (0 : Fin 1)).comp
          (keepsLabel_stepGrassmannian hL hH n a))

/-- The labels of the steps are those of the chain. -/
theorem imageLabels_apartPoint (a : Fin (n + 1)) (b) :
    (imageLabels (apartPoint hL hH n)).point a b =
      (labelledPoints hL (apartSteps.{u} n)).point a b.1 :=
  eq_of_heq ((testHom_eqToHom_comp_heq _ _).trans (keepsLabel_apartPoint hL hH n a b))

omit [IsAlgClosed k] [CharZero k] in
/-- The map of algebras of a morphism followed by ones that fix the algebra. -/
theorem map_comp_inv_comp {C D : Type*} [Category* C] [Category* D] (p : C ⥤ D) {a a' b c : C}
    {R : D} {φ : p.obj a ⟶ R} {μ : a ⟶ a'} {ψ : b ⟶ a'} [IsIso ψ] {m : b ⟶ c} {e₁ e₂ e₃}
    (h₁ : p.map μ = φ ≫ eqToHom e₁) (h₂ : p.map ψ = eqToHom e₂) (h₃ : p.map m = eqToHom e₃) :
    p.map (μ ≫ inv ψ ≫ m) = φ ≫ eqToHom (e₁.trans (e₂.symm.trans e₃)) := by
  simp [h₁, h₂, h₃]

/-- **Chains with a frame and a step for each of several disjoint labels** are the families of
points of the Grassmannian with disjoint labels. -/
theorem isApart_apartPoint : IsApart (apartPoint hL hH n) where
  isJoint := isJoint_apartPoint hL hH n
  isDisjoint {i j} hij b := by
    have h := isDisjoint_labelledPoints hL (σ := apartSteps.{u} n) (i := i) (j := j) hij b.1
    rw [PointLabels.IsDisjoint, imageLabels_apartPoint, imageLabels_apartPoint]
    exact h
  exists_glue {R} c φ hc := by
    choose c' μ hμ using fun a => (grassmannianGerbe k H X 0).exists_lift (c a) (φ a)
    choose y ψ hψ using fun a => (exists_stepGrassmannian hL hH n a).choose_spec.1.2 (c' a)
    let p := (grassmannianGerbe k H X 0).p
    have e (a) := ((stepGrassmannian hL hH n a).w_obj (y a)).symm.trans ((IsHomLift.domain_eq p
      (𝟙 (p.obj (c' a))) (ψ a)).trans (IsHomLift.codomain_eq p (φ a) (μ a)))
    let x (i : Fin (n + 1)) : testScheme R ⟶ X :=
      testHom (φ i) ≫ (grassmannianLabels k H X 0).point (0 : Fin 1) (c i)
    obtain ⟨b, e', g, hg⟩ := exists_hom_of_parts hL hH (isParallel_apartSteps n)
      (fun a => isInputPart_toStep n a.1)
      (fun a => isParallel_colourIdentity (steps (n + 1)) a.1 rfl) (fun a => y a.1) (fun a => e a.1)
      (x := x) (fun i j hij => hc i j hij) fun a i => by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
        refine (keepsLabel_stepGrassmannian hL hH n a (y a)).symm.trans
          (((grassmannianLabels k H X 0).point_heq (0 : Fin 1) (hψ a)).trans
            (((grassmannianLabels k H X 0).point_heq_map (0 : Fin 1) (hμ a)).symm.trans ?_))
        exact heq_of_eq (congrArg x (labelMap_toStep n a (0 : Fin 1)).symm)
    have (a : Fin (n + 1)) : IsIso (ψ a) :=
      BunPicard.isIso_of_isHomLift_id (grassmannianGerbe k H X 0) (ψ a) (R := p.obj (c' a))
    refine ⟨b, e', fun a => μ a ≫ inv (ψ a) ≫ (stepGrassmannian hL hH n a).map (g ⟨a, rfl, rfl⟩),
      fun a => ?_⟩
    exact map_comp_inv_comp p ((IsHomLift.fac' p (φ a) (μ a)).trans (Category.id_comp _))
      ((IsHomLift.fac' p (𝟙 (p.obj (c' a))) (ψ a)).trans ((congrArg (_ ≫ ·)
        (Category.id_comp _)).trans (eqToHom_trans _ _)))
      (map_p_map_of_eq (stepGrassmannian hL hH n a) (hg ⟨a, rfl, rfl⟩))

end SatakeTheory.LocalHecke

end
