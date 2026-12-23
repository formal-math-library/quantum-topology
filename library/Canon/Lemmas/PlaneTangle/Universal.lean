/-
The universal property of the category of plane tangles.
-/
import Canon.Lemmas.CategoryTheory.Dagger.Unitary
import Canon.Lemmas.Pivotal.Functors
import Canon.Lemmas.PlaneTangle.HalfTurn

/-!
# Plane tangles form the free dagger pivotal category on one object

Let `D` be a dagger pivotal category.  For each object `X` of `D` the words of cups and caps are
evaluated in `D`, with `X` for the strands that point up and its dual for those that point down.
This evaluation is a pivotal functor that respects adjoints.  A unitary isomorphism between the
values of two such functors at the strand that points up extends to exactly one unitary monoidal
isomorphism of the functors.

## Main results

* `PlaneTangle.isUnitaryPivotal_functor`: existence.
* `PlaneTangle.IsUnitaryPivotal.existsUnique_iso`: uniqueness.
-/

universe v₁ u₁ v u

open CategoryTheory MonoidalCategory PivotalCategory PivotalUnit PivotalWord
open Autonomous Autonomous.WordCat
open Functor.LaxMonoidal Functor.OplaxMonoidal IsDaggerMonoidal

namespace PlaneTangle

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The comparison of the evaluation at a cap with the pairing of a strand and its dual. -/
theorem comp_pairing_evaluation (V : Valuation strandSig D) (x : strandSig.Label) :
    ((ρ_ _).hom ⊗ₘ (ρ_ _).hom) ≫ (V.pairing x).evaluation' =
      μ V.functor (Obj.mk [strandSig.dual x]) (Obj.mk [x]) ≫ V.functor.map (genHom (.cap x)) ≫
        η V.functor := by
  have h : V.functor.map (genHom (.cap x)) =
      V.obj (strandSig.dual x) ◁ (ρ_ (V.obj x)).hom ≫ (V.pairing x).evaluation' :=
    V.functor_map_genHom _
  have e : ((ρ_ (V.obj (strandSig.dual x))).hom ⊗ₘ (ρ_ (V.obj x)).hom) ≫
      (V.pairing x).evaluation' = ((α_ (V.obj (strandSig.dual x)) (𝟙_ D) (V.obj x ⊗ 𝟙_ D)).hom ≫
        V.obj (strandSig.dual x) ◁ (λ_ (V.obj x ⊗ 𝟙_ D)).hom) ≫
          (V.obj (strandSig.dual x) ◁ (ρ_ (V.obj x)).hom ≫ (V.pairing x).evaluation') ≫
            𝟙 (𝟙_ D) := by
    generalize (V.pairing x).evaluation' = e
    monoidal
  exact e.trans (congrArg (fun a => _ ≫ a ≫ 𝟙 (𝟙_ D)) h.symm)

/-- In the category of plane tangles the second evaluation of a strand is a cap. -/
theorem fe_exactPairingOfEq (x : strandSig.Label) :
    fe (exactPairingOfEq x _ rfl) =
      homMk (Word.gen (.cap (strandSig.dual x)) (by cases x <;> rfl) rfl) := by
  have e : (leftDualIso (exactPairingOfEq x _ rfl) (inferInstance : ExactPairing
      (ᘁ(Obj.mk [strandSig.dual x] : Obj strandSig)) (Obj.mk [strandSig.dual x]))).hom =
      (isoOfEq (by cases x <;> rfl)).hom := by
    apply leftDualIso_hom_eq
    rw [evaluation_eq]
    cases x <;> rfl
  rw [fe, e, pe, ← IsDaggerPivotal.dagger_coevaluation, coevaluation_eq]
  cases x <;> rfl

section Dagger

variable [DaggerCategory D]

section Valuation

variable [IsDaggerMonoidal D]

/-- The comparison of the tensor product of a concatenation with that of the two products is
unitary. -/
theorem isUnitary_appIso {L : Type} (o : L → D) (l m : List L) :
    IsUnitary (appIso o l m).hom := by
  induction l with
  | nil => exact (isUnitary_leftUnitor _).inv
  | cons x l ih => exact (ih.whiskerLeft _).comp (isUnitary_associator _ _ _).inv

variable [LeftRigidCategory D]

/-- The valuation with a given object for the strands that point up and its dual for those that
point down. -/
def valuation (X : D) : Valuation strandSig D where
  obj
    | true => X
    | false => ᘁX
  pairing
    | true => ExactPairing.dagger (ᘁX : D) X
    | false => (inferInstance : ExactPairing (ᘁX : D) X)
  box := nofun

/-- The evaluation of words respects the adjoints of cups and caps. -/
theorem map_dagger_genHom (X : D) (g : Gen strandSig) :
    (valuation X).functor.map (genHom g)† = ((valuation X).functor.map (genHom g))† := by
  rw [Valuation.functor_map_genHom]
  obtain _ | (_ | _) | (_ | _) := g
  · contradiction
  · refine ((valuation X).functor_map_genHom (.cap true)).trans ?_
    change (ᘁX : D) ◁ (ρ_ X).hom ≫ (η_ (ᘁX : D) X)† =
      (η_ (ᘁX : D) X ≫ (ᘁX : D) ◁ (ρ_ X).inv)†
    rw [DaggerCategory.dagger_comp, dagger_whiskerLeft, (isUnitary_rightUnitor X).dagger_inv]
  · refine ((valuation X).functor_map_genHom (.cap false)).trans ?_
    change X ◁ (ρ_ (ᘁX : D)).hom ≫ ε_ (ᘁX : D) X =
      ((ε_ (ᘁX : D) X)† ≫ X ◁ (ρ_ (ᘁX : D)).inv)†
    rw [DaggerCategory.dagger_comp, dagger_whiskerLeft,
      (isUnitary_rightUnitor (ᘁX : D)).dagger_inv, DaggerCategory.dagger_dagger]
  · refine ((valuation X).functor_map_genHom (.cup true)).trans ?_
    change (ε_ (ᘁX : D) X)† ≫ X ◁ (ρ_ (ᘁX : D)).inv =
      (X ◁ (ρ_ (ᘁX : D)).hom ≫ ε_ (ᘁX : D) X)†
    rw [DaggerCategory.dagger_comp, dagger_whiskerLeft,
      (isUnitary_rightUnitor (ᘁX : D)).dagger_hom]
  · refine ((valuation X).functor_map_genHom (.cup false)).trans ?_
    change η_ (ᘁX : D) X ≫ (ᘁX : D) ◁ (ρ_ X).inv =
      ((ᘁX : D) ◁ (ρ_ X).hom ≫ (η_ (ᘁX : D) X)†)†
    rw [DaggerCategory.dagger_comp, dagger_whiskerLeft, (isUnitary_rightUnitor X).dagger_hom,
      DaggerCategory.dagger_dagger]

/-- The comparison isomorphisms of the evaluation of words are unitary. -/
theorem isUnitary_μ (X : D) (A B : Obj strandSig) : IsUnitary (μ (valuation X).functor A B) :=
  (isUnitary_appIso (valuation X).obj A.as B.as).inv

/-- The evaluation of words respects adjoints. -/
theorem map_dagger (X : D) {A B : Obj strandSig} (f : A ⟶ B) :
    (valuation X).functor.map f† = ((valuation X).functor.map f)† := by
  let F := (valuation X).functor
  have hμ : ∀ A B, (μ F A B)† = δ F A B := fun A B =>
    (isUnitary_μ X A B).dagger_hom (e := Functor.Monoidal.μIso F A B)
  have hδ : ∀ A B, (δ F A B)† = μ F A B := fun A B =>
    (isUnitary_μ X A B).dagger_inv (e := Functor.Monoidal.μIso F A B)
  induction f using hom_induction_gen with
  | id A => simp
  | slab l g r =>
    change F.map _ = (F.map _)†
    rw [dagger_whiskerLeft, dagger_whiskerRight, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_whiskerRight]
    simp only [DaggerCategory.dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, hμ, hδ,
      Category.assoc]
    rw [map_dagger_genHom]
  | comp f g hf hg =>
    rw [DaggerCategory.dagger_comp, Functor.map_comp, Functor.map_comp, hf, hg,
      DaggerCategory.dagger_comp]

end Valuation

variable [LeftRigidCategory D] [PivotalCategory D] [IsDaggerPivotal D]

/-- The second evaluation of the adjoint of the pairing of `ᘁX` and `X` is their evaluation. -/
theorem fe_dagger (X : D) : fe (ExactPairing.dagger (ᘁX : D) X) = ε_ (ᘁX : D) X := by
  have e : (leftDualIso (ExactPairing.dagger (ᘁX : D) X)
      (inferInstance : ExactPairing (ᘁ(ᘁX : D) : D) (ᘁX : D))).hom = (pivot X).hom :=
    leftDualIso_hom_eq _ _ _ (IsDaggerPivotal.dagger_coevaluation X).symm
  rw [fe, e, pivot_whiskerRight_pe, pivotUnit_and_unitScalar.2, Category.comp_id]

/-- The evaluation of words respects the second evaluations of strands. -/
theorem fe_map_strand (X : D) (x : strandSig.Label) :
    letI := exactPairingOfEq x _ rfl
    fe ((valuation X).functor.mapExactPairing (Obj.mk [x]) (Obj.mk [strandSig.dual x])) =
      μ (valuation X).functor _ _ ≫ (valuation X).functor.map (fe (exactPairingOfEq x _ rfl)) ≫
        η (valuation X).functor := by
  let V := valuation X
  let _ := exactPairingOfEq x _ rfl
  refine (tensorHom_comp_fe (V.functor.mapExactPairing (Obj.mk [x]) (Obj.mk [strandSig.dual x]))
    (V.pairing x) (ρ_ _).hom (ρ_ _).hom (comp_pairing_evaluation V x)).symm.trans ?_
  rw [fe_exactPairingOfEq]
  cases x
  · refine Eq.trans ?_ (comp_pairing_evaluation V true)
    exact congrArg _ ((fe_leftDual X).trans (IsDaggerPivotal.dagger_coevaluation X).symm)
  · refine Eq.trans ?_ (comp_pairing_evaluation V false)
    exact congrArg _ (fe_dagger X)

/-- The evaluation of words is a pivotal functor. -/
theorem isPivotal_functor (X : D) : (valuation X).functor.IsPivotal := by
  let F := (valuation X).functor
  rw [Functor.isPivotal_iff_evaluation]
  suffices h : ∀ l : List strandSig.Label,
      fe (F.mapExactPairing (ᘁ(Obj.mk l : Obj strandSig)) (Obj.mk l)) = μ F _ _ ≫
        F.map (fe (inferInstance : ExactPairing (ᘁ(Obj.mk l : Obj strandSig)) (Obj.mk l))) ≫
          η F by
    intro A
    refine (h A.as).trans ?_
    rw [fe_leftDual]
    rfl
  intro l
  induction l with
  | nil => exact F.fe_map_unit
  | cons x l ih =>
    let _ := exactPairingOfEq (S := strandSig) _ x (strandSig.dual.apply_symm_apply x)
    refine F.fe_map_tensor (X₁ := (ᘁ(Obj.mk l : Obj strandSig))) (Y₁ := Obj.mk l)
      (X₂ := Obj.mk [strandSig.dual.symm x]) (Y₂ := Obj.mk [x]) inferInstance inferInstance ih ?_
    cases x
    · exact fe_map_strand X true
    · exact fe_map_strand X false

/-- A pivotal functor that respects adjoints and has unitary comparison isomorphisms. -/
structure IsUnitaryPivotal {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] [DaggerCategory C] (F : C ⥤ D) [F.Monoidal] :
    Prop where
  isPivotal : F.IsPivotal
  map_dagger {A B : C} (f : A ⟶ B) : F.map f† = (F.map f)†
  isUnitary_ε : IsUnitary (ε F)
  isUnitary_μ (A B : C) : IsUnitary (μ F A B)

/-- The evaluation of words is a pivotal functor that respects adjoints. -/
theorem isUnitaryPivotal_functor (X : D) : IsUnitaryPivotal (valuation X).functor where
  isPivotal := isPivotal_functor X
  map_dagger := map_dagger X
  isUnitary_ε := IsUnitary.id _
  isUnitary_μ := isUnitary_μ X

section UnitaryIso

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C] [DaggerCategory C] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

omit [MonoidalCategory D] [LeftRigidCategory D] [PivotalCategory D] [IsDaggerPivotal D] in
/-- The adjoint of a commutative square with two unitary sides. -/
theorem comp_dagger_eq_dagger_comp {X Y X' Y' : D} {a : X ⟶ Y} {b : X' ⟶ Y'} {u : X ⟶ X'}
    {v : Y ⟶ Y'} (hu : IsUnitary u) (hv : IsUnitary v) (h : a ≫ v = u ≫ b) : v ≫ b† = a† ≫ u := by
  have h' := congrArg (fun f => v ≫ f† ≫ u) h
  simp only [DaggerCategory.dagger_comp, Category.assoc] at h'
  rw [← Category.assoc v, hv.hom_dagger_id, Category.id_comp, hu.dagger_hom_id,
    Category.comp_id] at h'
  exact h'.symm

/-- If the monoidal transformations between two functors are determined by their values at one
object, then a monoidal isomorphism that is unitary there is unitary everywhere. -/
theorem IsUnitaryPivotal.isUnitary_app (hF : IsUnitaryPivotal F) (hG : IsUnitaryPivotal G) {P : C}
    (h : ∀ (β γ : F ⟶ G) [NatTrans.IsMonoidal β] [NatTrans.IsMonoidal γ],
      β.app P = γ.app P → β = γ) (α : F ≅ G) [NatTrans.IsMonoidal α.hom]
    (hP : IsUnitary (α.hom.app P)) (X : C) : IsUnitary (α.hom.app X) := by
  let β : F ⟶ G :=
    { app X := (α.inv.app X)†
      naturality X Y f := by
        have h := congrArg (·†) (α.inv.naturality f†)
        simp only [DaggerCategory.dagger_comp, hF.map_dagger, hG.map_dagger,
          DaggerCategory.dagger_dagger] at h
        exact h.symm }
  have : NatTrans.IsMonoidal β :=
    { unit := by
        have h : 𝟙 _ ≫ ε F = ε G ≫ α.inv.app (𝟙_ C) := by
          rw [Category.id_comp]
          exact (NatTrans.IsMonoidal.unit (τ := α.inv)).symm
        have h' := comp_dagger_eq_dagger_comp hG.isUnitary_ε hF.isUnitary_ε h
        rwa [DaggerCategory.dagger_id, Category.id_comp] at h'
      tensor X Y := by
        have h := comp_dagger_eq_dagger_comp (hG.isUnitary_μ X Y) (hF.isUnitary_μ X Y)
          (NatTrans.IsMonoidal.tensor (τ := α.inv) X Y).symm
        rwa [dagger_tensorHom] at h }
  have h₁ : β = α.hom := h β α.hom (hP.dagger_inv (e := α.app P))
  have h₂ : (α.inv.app X)† = α.hom.app X := congrArg (fun τ : F ⟶ G => τ.app X) h₁
  refine IsUnitary.of_hom_dagger_id (e := α.app X) ?_
  rw [Iso.app_hom, ← h₂, DaggerCategory.dagger_dagger, h₂, Iso.hom_inv_id_app]

end UnitaryIso

section Uniqueness

variable {F G : Obj strandSig ⥤ D} [F.Monoidal] [G.Monoidal]

/-- The isomorphisms at the strands in both directions that an isomorphism at the strand that points
up induces. -/
def strandIso (e : F.obj (Obj.mk [true]) ≅ G.obj (Obj.mk [true])) :
    ∀ x : strandSig.Label, F.obj (Obj.mk [x]) ≅ G.obj (Obj.mk [x])
  | true => e
  | false => dualStrandIso (S := strandSig) true e

namespace IsUnitaryPivotal

variable (hF : IsUnitaryPivotal F) (hG : IsUnitaryPivotal G)
  (e : F.obj (Obj.mk [true]) ≅ G.obj (Obj.mk [true]))

include hF hG

omit [IsDaggerPivotal D] in
/-- The induced isomorphisms respect the cap that is not used in their construction. -/
theorem strandIso_cap_false :
    ((strandIso e (strandSig.dual false)).hom ⊗ₘ (strandIso e false).hom) ≫
        μ G (Obj.mk [strandSig.dual false]) (Obj.mk [false]) ≫
        G.map (genHom (Gen.cap (S := strandSig) false)) ≫ η G =
      μ F (Obj.mk [strandSig.dual false]) (Obj.mk [false]) ≫
        F.map (genHom (Gen.cap (S := strandSig) false)) ≫ η F := by
  let p : ExactPairing (Obj.mk [true] : Obj strandSig) (Obj.mk [false]) :=
    exactPairingOfEq (S := strandSig) true _ rfl
  have hp : fe p = genHom (Gen.cap (S := strandSig) false) := fe_exactPairingOfEq true
  have h := tensorHom_comp_fe (F.mapExactPairing (Obj.mk [true]) (Obj.mk [false]))
    (G.mapExactPairing (Obj.mk [true]) (Obj.mk [false])) e.hom (strandIso e false).hom
    (dualStrandIso_cap (S := strandSig) true e)
  rw [hF.isPivotal.fe_map p, hG.isPivotal.fe_map p, hp] at h
  exact h

omit [IsDaggerPivotal D] in
/-- The extension of the induced isomorphisms is natural at cups and caps. -/
theorem extendIso_natural (g : Gen strandSig) :
    F.map (genHom g) ≫ (extendIso F G (strandIso e) g.cod).hom =
      (extendIso F G (strandIso e) g.dom).hom ≫ G.map (genHom g) := by
  have hcap := hF.strandIso_cap_false hG e
  obtain _ | (_ | _) | (_ | _) := g
  · contradiction
  · let p : ExactPairing (Obj.mk [false] : Obj strandSig) (Obj.mk [true]) :=
      exactPairingOfEq (S := strandSig) false _ rfl
    let pF := F.mapExactPairing (Obj.mk [false] : Obj strandSig) (Obj.mk [true])
    let pG := G.mapExactPairing (Obj.mk [false] : Obj strandSig) (Obj.mk [true])
    have h := ExactPairing.eq_rightMateIso_hom (strandIso e false) e.hom hcap
    have h' : η_ (F.obj (Obj.mk [false])) (F.obj (Obj.mk [true])) ≫
        ((strandIso e false).hom ⊗ₘ e.hom) = η_ (G.obj (Obj.mk [false])) (G.obj (Obj.mk [true])) :=
      h ▸ ExactPairing.coevaluation_comp_rightMateIso (strandIso e false)
    exact (extendIso_natural_cup_iff (strandIso e) false).mpr h'
  · exact (extendIso_natural_cup_iff (strandIso e) true).mpr
      (dualStrandIso_cup (S := strandSig) true e)
  · exact (extendIso_natural_cap_iff (strandIso e) false).mpr hcap
  · exact (extendIso_natural_cap_iff (strandIso e) true).mpr
      (dualStrandIso_cap (S := strandSig) true e)

/-- A unitary isomorphism between the values of two functors at the strand that points up extends to
exactly one unitary monoidal isomorphism of the functors. -/
theorem existsUnique_iso (he : IsUnitary e.hom) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ (∀ X, IsUnitary (α.hom.app X)) ∧
      α.hom.app (Obj.mk [true]) = e.hom := by
  have ext (β γ : F ⟶ G) [NatTrans.IsMonoidal β] [NatTrans.IsMonoidal γ]
      (h : β.app (Obj.mk [true]) = γ.app (Obj.mk [true])) : β = γ := by
    refine natTrans_ext_of_singleton _ _ ?_
    rintro (_ | _)
    · exact (app_dual_eq_iff (S := strandSig) β γ true).mpr h
    · exact h
  have h := natIsoOfGen_isMonoidal (strandIso e) (hF.extendIso_natural hG e)
  exact ⟨natIsoOfGen (strandIso e) (hF.extendIso_natural hG e),
    ⟨h, hF.isUnitary_app hG ext _ he, rfl⟩, fun α ⟨_, _, hα⟩ => Iso.ext (ext _ _ hα)⟩

end IsUnitaryPivotal

end Uniqueness

end Dagger

end PlaneTangle
