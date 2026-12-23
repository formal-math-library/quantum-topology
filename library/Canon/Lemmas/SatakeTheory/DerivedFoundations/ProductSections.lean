import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.SectionDescent
import Canon.Lemmas.SatakeTheory.DerivedFoundations.OrdinaryStack

/-!
# Products of points give products of spaces of points

If maps and points of a prestack in groupoids over a finite product of algebras are families of
maps and of points over the factors, the same holds for its simplicial set of points.

## Main definitions and results

* `SatakeTheory.DerivedFoundations.HasProductHoms`, `HasProductPoints`.
* `SatakeTheory.DerivedFoundations.hasClassicalProductDescent_pointsProjection`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat SSet DerivedGeometry
  DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory.DerivedFoundations

variable {k : Type u} [CommRing k] (P : ClassicalPrestack k)

/-- Maps into a point over a finite product of algebras are the families of maps into its
restrictions to the factors. -/
def HasProductHoms : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃a b : P.obj⦄ (c : Fin n → P.obj) (j : ∀ i, b ⟶ c i),
    (Function.Bijective fun (r : P.p.obj b) i ↦ (P.p.map (j i)).hom r) →
    ∀ (w : P.p.obj a ⟶ P.p.obj b) (g : ∀ i, a ⟶ c i), (∀ i, P.p.map (g i) = w ≫ P.p.map (j i)) →
      ∃! m : a ⟶ b, P.p.map m = w ∧ ∀ i, m ≫ j i = g i

/-- Families of points over the factors of a finite product come from a point over the product. -/
def HasProductPoints : Prop :=
  ∀ ⦃n : ℕ⦄ (R : CommAlgCat.{u} k) (c : Fin n → P.obj) (ε : ∀ i, R ⟶ P.p.obj (c i)),
    (Function.Bijective fun (r : R) i ↦ (ε i).hom r) →
    ∃ (a : P.obj) (j : ∀ i, a ⟶ c i) (q : P.p.obj a = R), ∀ i, P.p.map (j i) = eqToHom q ≫ ε i

variable {P}

/-- The map from the vertex of the shape of a product to a factor. -/
abbrev shapeLeg {n : ℕ} (i : Fin n) :
    op (WithTerminal.star : ProductShape.{u} n) ⟶
      op (WithTerminal.incl.obj (Discrete.mk ⟨i⟩) : ProductShape.{u} n) :=
  (WithTerminal.starTerminal.from _).op

/-- Cancelling an identification of the targets. -/
theorem comp_eq_of_eqToHom {C : Type*} [Category* C] {a b a' b' : C} {A : a ⟶ b} {X : a' ⟶ b'}
    {B : b ⟶ b'} (h₁ : a = a') (h₂ : b' = b) (hA : A = eqToHom h₁ ≫ X ≫ eqToHom h₂)
    (hB : B = eqToHom h₂.symm) : A ≫ B = eqToHom h₁ ≫ X := by
  subst h₁ h₂ hA hB
  simp

/-- **Restriction of sections to the factors is an equivalence.** -/
theorem isEquivalence_restrict_factors (hh : HasProductHoms P) (he : HasProductPoints P) {n : ℕ}
    (D : (ProductShape.{u} n)ᵒᵖ ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k))
    (hD : Function.Bijective fun
      (a : (downSmall.{u}.obj (D.obj (op WithTerminal.star)) : CommAlgCat.{u} k)) (i : Fin n) ↦
        (downSmall.{u}.map (D.map (shapeLeg i))).hom a) :
    (SectionCat.restrict P.smallProjection D
      (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op).IsEquivalence := by
  let R := SectionCat.restrict P.smallProjection D
    (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op
  have hhom : ∀ (s t : SectionCat P.smallProjection D) (g : R.obj s ⟶ R.obj t),
      ∃! f : s ⟶ t, R.map f = g := by
    rintro s ⟨t, rfl⟩ g
    have hs : ∀ i : Fin n, P.p.map (downSmall.{u}.map (s.toFunctor.map (shapeLeg i))) =
        eqToHom (congrArg (fun F ↦ downSmall.{u}.obj (F.obj (op WithTerminal.star))) s.comp_eq) ≫
          P.p.map (downSmall.{u}.map (t.map (shapeLeg i))) ≫
            eqToHom (congrArg (fun F ↦ downSmall.{u}.obj (F.obj (op (WithTerminal.incl.obj
              (Discrete.mk ⟨i⟩) : ProductShape.{u} n)))) s.comp_eq).symm := fun i ↦ by
      refine (congrArg downSmall.{u}.map (Functor.congr_hom s.comp_eq (shapeLeg i))).trans ?_
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      rfl
    have hleg : ∀ i : Fin n, P.p.map (downSmall.{u}.map (s.toFunctor.map (shapeLeg i)) ≫
        downSmall.{u}.map (g.app.app (op (Discrete.mk ⟨i⟩)))) =
          eqToHom (congrArg (fun F ↦ downSmall.{u}.obj (F.obj (op WithTerminal.star))) s.comp_eq) ≫
            P.p.map (downSmall.{u}.map (t.map (shapeLeg i))) := fun i ↦ by
      have hg : P.p.map (downSmall.{u}.map (g.app.app (op (Discrete.mk ⟨i⟩)))) = eqToHom _ :=
        (congrArg downSmall.{u}.map (g.w (op (Discrete.mk ⟨i⟩)))).trans (eqToHom_map _ _)
      exact (P.p.map_comp _ _).trans (comp_eq_of_eqToHom _ _ (hs i) hg)
    obtain ⟨m, ⟨hm, hm'⟩, hu⟩ := hh
      (fun i ↦ downSmall.{u}.obj (t.obj
        (op (WithTerminal.incl.obj (Discrete.mk ⟨i⟩) : ProductShape.{u} n))))
      (fun i ↦ downSmall.{u}.map (t.map (shapeLeg i))) hD _ _ hleg
    let f : s ⟶ ⟨t, rfl⟩ :=
      ⟨{ app := fun x ↦ match x with
          | ⟨WithTerminal.star⟩ => upSmall.{u}.map m
          | ⟨WithTerminal.of y⟩ => g.app.app (op y)
         naturality := by
          rintro ⟨x | _⟩ ⟨y | _⟩ v
          · exact g.app.naturality (Quiver.Hom.op (WithTerminal.down v.unop))
          · exact (WithTerminal.false_of_from_star v.unop).elim
          · obtain rfl : v = shapeLeg y.as.down := Quiver.Hom.unop_inj
              (WithTerminal.starTerminal.hom_ext _ _)
            exact ULift.ext _ _ (hm' y.as.down).symm
          · obtain rfl : v = 𝟙 _ := Quiver.Hom.unop_inj (WithTerminal.starTerminal.hom_ext _ _)
            exact (congrArg (· ≫ upSmall.{u}.map m) (s.toFunctor.map_id _)).trans
              ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
                (congrArg (upSmall.{u}.map m ≫ ·) (t.map_id _).symm))) },
        fun x ↦ match x with
          | ⟨WithTerminal.star⟩ => (congrArg upSmall.{u}.map hm).trans (eqToHom_map _ _)
          | ⟨WithTerminal.of y⟩ => g.w (op y)⟩
    refine ⟨f, SectionCat.Hom.ext (NatTrans.ext (funext fun _ ↦ rfl)), fun f' hf' ↦ ?_⟩
    have hf : ∀ y, f'.app.app (WithTerminal.incl.op.obj y) = g.app.app y := fun y ↦
      congrArg (fun h : R.obj s ⟶ R.obj ⟨t, rfl⟩ ↦ h.app.app y) hf'
    refine SectionCat.Hom.ext (NatTrans.ext (funext fun x ↦ ?_))
    obtain ⟨y | _⟩ := x
    · exact hf (op y)
    · refine congrArg upSmall.{u}.map (hu (downSmall.{u}.map (f'.app.app _)) ⟨?_, fun i ↦ ?_⟩)
      · exact (congrArg downSmall.{u}.map (f'.w _)).trans (eqToHom_map _ _)
      · refine (congrArg downSmall.{u}.map (f'.app.naturality (shapeLeg i)).symm).trans ?_
        exact congrArg (fun h ↦ downSmall.{u}.map (s.toFunctor.map (shapeLeg i)) ≫
          downSmall.{u}.map h) (hf (op (Discrete.mk ⟨i⟩)))
  have : R.Faithful := ⟨fun {s t} f f' h ↦ (hhom s t (R.map f')).unique h rfl⟩
  have : R.Full := ⟨fun {s t} g ↦ (hhom s t g).exists⟩
  have : R.EssSurj := ⟨fun t ↦ by
    have ho : ∀ i : Fin n, (downSmall.{u}.obj (D.obj (op (WithTerminal.incl.obj
        (Discrete.mk ⟨i⟩) : ProductShape.{u} n))) : CommAlgCat.{u} k) =
          P.p.obj (downSmall.{u}.obj (t.toFunctor.obj (op (Discrete.mk ⟨i⟩)))) := fun i ↦
      congrArg (fun F ↦ downSmall.{u}.obj (F.obj (op (Discrete.mk ⟨i⟩)))) t.comp_eq.symm
    obtain ⟨a, j, q, hj⟩ := he (downSmall.{u}.obj (D.obj (op WithTerminal.star)))
      (fun i ↦ downSmall.{u}.obj (t.toFunctor.obj (op (Discrete.mk ⟨i⟩))))
      (fun i ↦ downSmall.{u}.map (D.map (shapeLeg i)) ≫ eqToHom (ho i))
      ((Function.Bijective.piMap fun i ↦
        ConcreteCategory.bijective_of_isIso (eqToHom (ho i))).comp hD)
    let S : (ProductShape.{u} n)ᵒᵖ ⥤ AsSmall.{u + 1} P.obj :=
      (WithTerminal.lift (Z := op (upSmall.{u}.obj a)) t.toFunctor.rightOp
        (fun x ↦ (upSmall.{u}.map (j x.as.down)).op) fun x y f ↦ by
          obtain ⟨x⟩ := x
          obtain ⟨y⟩ := y
          obtain rfl : x = y := Discrete.eq_of_hom f
          obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
          exact (congrArg (· ≫ _) (t.toFunctor.rightOp.map_id _)).trans (Category.id_comp _)).leftOp
    have hq : upSmall.{u}.obj (P.p.obj a) = D.obj (op WithTerminal.star) :=
      congrArg upSmall.{u}.obj q
    have hS : S ⋙ P.smallProjection = D := by
      refine CategoryTheory.Functor.ext (fun x ↦ match x with
        | ⟨WithTerminal.star⟩ => hq
        | ⟨WithTerminal.of y⟩ => congrArg (fun F ↦ F.obj (op y)) t.comp_eq) ?_
      rintro ⟨x | _⟩ ⟨y | _⟩ v
      · exact Functor.congr_hom t.comp_eq (Quiver.Hom.op (WithTerminal.down v.unop))
      · exact (WithTerminal.false_of_from_star v.unop).elim
      · obtain rfl : v = shapeLeg y.as.down := Quiver.Hom.unop_inj
          (WithTerminal.starTerminal.hom_ext _ _)
        refine (congrArg upSmall.{u}.map (hj y.as.down)).trans ?_
        rw [upSmall.{u}.map_comp, upSmall.{u}.map_comp, eqToHom_map, eqToHom_map]
        rfl
      · obtain rfl : v = 𝟙 _ := Quiver.Hom.unop_inj (WithTerminal.starTerminal.hom_ext _ _)
        refine ((S ⋙ P.smallProjection).map_id _).trans ?_
        rw [D.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    have h : (R.obj ⟨S, hS⟩).toFunctor = t.toFunctor := rfl
    refine ⟨⟨S, hS⟩, ⟨eqToIso ?_⟩⟩
    generalize R.obj ⟨S, hS⟩ = a at h ⊢
    obtain ⟨a, _⟩ := a
    obtain ⟨t, _⟩ := t
    obtain rfl : a = t := h
    rfl⟩
  exact { }

/-- **Products of points give products of spaces of points.** -/
theorem hasClassicalProductDescent_pointsProjection (hh : HasProductHoms P)
    (he : HasProductPoints P) : HasClassicalProductDescent (Over.mk P.pointsProjection) := by
  intro n F hF
  let D := functorOfNerveMap (F ≫ nerveToAsSmall (CommAlgCat.{u} k))
  have hleg : ∀ i : Fin n, downSmall.{u}.map (D.map (shapeLeg i)) =
      nerve.homEquiv (productLeg F ⟨i⟩) := fun i ↦ homEquiv_map_nerveToAsSmall (productLeg F ⟨i⟩)
  have := isEquivalence_restrict_factors hh he D ((congrArg Function.Bijective
    (funext fun a ↦ funext fun i ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hleg i)) a)).mpr
      hF)
  let iP : P.points ≅ nerve (AsSmall.{u + 1} P.obj) :=
    ⟨nerveToAsSmall P.obj, nerveOfAsSmall P.obj, rfl, rfl⟩
  have hp : leftFibrations (nerveMap P.smallProjection) := by
    have e : Arrow.mk P.pointsProjection ≅ Arrow.mk (nerveMap P.smallProjection) :=
      Arrow.isoMk iP (asIso (nerveToAsSmall (CommAlgCat.{u} k))) rfl
    exact ((MorphismProperty.arrow_mk_iso_iff (P := leftHornInclusions.rlp)) e).1
      P.leftFibrations_pointsProjection
  have h := isLocalOver_nerveMap_of_sections P.smallProjection D
    (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op hp
  have : IsIso (nerveOfAsSmall (CommAlgCat.{u} k)) :=
    ⟨⟨nerveToAsSmall (CommAlgCat.{u} k), rfl, rfl⟩⟩
  have key := h.of_isIso_base (W' := Over.mk P.pointsProjection) (nerveOfAsSmall (CommAlgCat.{u} k))
    iP.symm rfl
  rw [nerveMap_functorOfNerveMap] at key
  exact key

end SatakeTheory.DerivedFoundations
