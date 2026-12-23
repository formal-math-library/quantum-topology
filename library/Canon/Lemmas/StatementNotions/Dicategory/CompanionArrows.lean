/-
Isomorphisms of 1-cells from identities to 1-morphisms of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.TensorCoherence

/-!
# Arrows from identities

The 1-morphisms that isomorphisms of 0-cells give come with isomorphisms of 1-cells from identities,
and so do their tensor products and composites. Along these isomorphisms the comparisons of
companions correspond to the unitors of identities.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.Arrow φ H`: an isomorphism of 1-cells from an identity to `H`,
  over an identity and `φ`.

## Main results

* `StatementNotions.HomotopyTwoCategory.Arrow.Gives.two`,
  `StatementNotions.HomotopyTwoCategory.Arrow.Gives.three`: the comparisons of composites correspond to
  unitors of identities.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
  FieldTheoryResults.Dicategory
open scoped CategoryTheory.Prod

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory HomotopyOneCategory CellClasses Smc

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}} {a b c d a' b' : HomotopyTwoCategory C}

/-- An isomorphism of 1-cells from an identity to `H`, over an identity and `φ`. -/
structure Arrow (φ : a.cell ⟶ b.cell) (H : a ⟶ b) where
  /-- The isomorphism. -/
  hom : (𝟙 a : a ⟶ a).as.1 ⟶ H.as.1
  isOver : IsOver (𝟙 a.cell) φ hom

namespace Arrow

/-- The arrow of the 1-morphism that `φ` gives. -/
def companion (φ : a.cell ⟶ b.cell) : Arrow φ (companionHom φ) :=
  ⟨companionArrow φ, isOver_companionArrow φ⟩

/-- The arrow of an identity. -/
def id (a : HomotopyTwoCategory C) : Arrow (𝟙 a.cell) (𝟙 a) := ⟨𝟙 _, isOver_id _⟩

variable {φ : a.cell ⟶ b.cell} {H : a ⟶ b} {ψ : b.cell ⟶ c.cell} {K : b ⟶ c} {χ : c.cell ⟶ d.cell}
  {L : c ⟶ d}

/-- The arrow `q`, after the identity of `φ`. -/
def after (q : Arrow ψ K) (φ : a.cell ⟶ b.cell) : (𝟙 a : a ⟶ a).as.1 ⟶ K.as.1 :=
  C.id₁.toFunctor.map φ ≫ q.hom

/-- It is over `φ` and a composite. -/
theorem isOver_after (q : Arrow ψ K) (φ : a.cell ⟶ b.cell) :
    IsOver (D := 𝟙 a) (E := K) φ (φ ≫ ψ) (q.after φ) := by
  have := (isOver_idMap φ).comp q.isOver
  rwa [Category.comp_id] at this

/-- The composite of two arrows. -/
def two (p : Arrow φ H) (q : Arrow ψ K) : (𝟙 a ≫ 𝟙 a : a ⟶ a).as.1 ⟶ (H ≫ K).as.1 :=
  mapH p.hom (q.after φ) (p.isOver.composable (q.isOver_after φ))

/-- The composite of three arrows. -/
def three (p : Arrow φ H) (q : Arrow ψ K) (r : Arrow χ L) :
    (𝟙 a ≫ 𝟙 a ≫ 𝟙 a : a ⟶ a).as.1 ⟶ (H ≫ K ≫ L).as.1 :=
  mapH p.hom (mapH (q.after φ) (r.after (φ ≫ ψ))
    ((q.isOver_after φ).composable (r.isOver_after (φ ≫ ψ))))
      (p.isOver.composable ((q.isOver_after φ).mapH (r.isOver_after (φ ≫ ψ))))

/-- The isomorphism of the tensor product of identities is over identities. -/
theorem isOver_tensorIdOneIso_inv (a b : HomotopyTwoCategory C) :
    IsOver (D := 𝟙 ((HomotopyTwoCategory.tensor C).obj (a, b)))
      (E := (HomotopyTwoCategory.tensor C).map (𝟙 a ×ₘ 𝟙 b)) (𝟙 (a.cell ⊗ b.cell))
        (𝟙 (a.cell ⊗ b.cell)) (tensorIdOneIso a.cell b.cell).inv :=
  ⟨IsEqUpTo.isoInv (i := C.s₀.toFunctor.mapIso _) (j := .refl _)
    ((isEqToHom_tensorIdOneIso_source _ _).isEqUpTo (tensorOne _ _).2.1),
  IsEqUpTo.isoInv (i := C.t₀.toFunctor.mapIso _) (j := .refl _)
    ((isEqToHom_tensorIdOneIso_target _ _).isEqUpTo (tensorOne _ _).2.2)⟩

/-- The tensor product of two arrows. -/
def tensor {φ : a.cell ⟶ a'.cell} {ψ : b.cell ⟶ b'.cell} {H : a ⟶ a'} {K : b ⟶ b'} (p : Arrow φ H)
    (q : Arrow ψ K) : Arrow (a := (HomotopyTwoCategory.tensor C).obj (a, b))
      (b := (HomotopyTwoCategory.tensor C).obj (a', b')) (φ ⊗ₘ ψ)
        ((HomotopyTwoCategory.tensor C).map (H ×ₘ K)) where
  hom := (tensorIdOneIso a.cell b.cell).inv ≫ tensorMap p.hom q.hom
  isOver :=
    have h := (isOver_tensorIdOneIso_inv a b).comp (p.isOver.tensorMap q.isOver)
    ⟨h.1.trans (isEqUpTo_of_eq ((Category.id_comp _).trans (id_tensorHom_id _ _))),
      h.2.trans (isEqUpTo_of_eq (Category.id_comp _))⟩

/-- The arrow `p` gives the isomorphism `u` with the 1-morphism of `φ`. -/
def Gives (p : Arrow φ H) (u : companionHom φ ≅ H) : Prop :=
  Corresponds (companionArrow φ) p.hom (𝟙 (𝟙 a)) u.hom

theorem gives_companion (φ : a.cell ⟶ b.cell) : (companion φ).Gives (Iso.refl _) :=
  corresponds_id _

theorem gives_id (a : HomotopyTwoCategory C) : (id a).Gives (companionId a) :=
  corresponds_companionId a

theorem Gives.tensor {φ : a.cell ⟶ a'.cell} {ψ : b.cell ⟶ b'.cell} {H : a ⟶ a'} {K : b ⟶ b'}
    {p : Arrow φ H} {q : Arrow ψ K} {u : companionHom φ ≅ H} {v : companionHom ψ ≅ K}
    (hp : p.Gives u) (hq : q.Gives v) : (p.tensor q).Gives (liftTensor u v) := by
  let T := HomotopyTwoCategory.tensor C
  have e : (T.mapId (a, b)).inv ≫ tensorClass (𝟙 (𝟙 a)) (𝟙 (𝟙 b)) = (T.mapId (a, b)).inv :=
    (congrArg (_ ≫ ·) (T.map₂_id (𝟙 a ×ₘ 𝟙 b))).trans (Category.comp_id _)
  have i := isCompanionClass_tensor_mapId a b
  rw [← tensorIdOneIso_eq] at i
  have t := Corresponds.flip (p := tensorIdOneIso a.cell b.cell) (q := Iso.refl _)
    (i.corresponds (isCompanionClass_id (𝟙 (T.obj (a, b)))) rfl)
  exact ((t.symm (x := Iso.refl _) (y := T.mapId (a, b)) t.source t.target).trans
    ((corresponds_liftTensor hp hq).congr rfl rfl e)).congr (Category.id_comp _) rfl rfl

variable {p : Arrow φ H} {q : Arrow ψ K} {r : Arrow χ L} {u : companionHom φ ≅ H}
  {v : companionHom ψ ≅ K} {w : companionHom χ ≅ L}

/-- The comparison of a composite corresponds to a unitor. -/
theorem Gives.two (hp : p.Gives u) (hq : q.Gives v) : Corresponds (D := 𝟙 a) (E := 𝟙 a ≫ 𝟙 a)
    (E' := H ≫ K) (companionArrow (φ ≫ ψ)) (p.two q) (Bicategory.leftUnitor (𝟙 a)).inv
      (liftComp u v).hom := by
  have s := isOver_shift φ ψ
  have t := ((corresponds_id (D := 𝟙 a) (D' := 𝟙 b) (C.id₁.toFunctor.map φ)).trans hq)
  refine ((corresponds_companionComp φ ψ).comp ((hp.whiskerRight
    ((isOver_companionArrow φ).composable s) (p.isOver.composable s)).comp
      (t.whiskerLeft (p.isOver.composable s) (p.isOver.composable (q.isOver_after φ))))).congr
        rfl rfl ?_
  simp [unitors_inv_equal]

/-- The comparison of a threefold composite corresponds to unitors. -/
theorem Gives.three (hp : p.Gives u) (hq : q.Gives v) (hr : r.Gives w) :
    Corresponds (D := 𝟙 a) (E := 𝟙 a ≫ 𝟙 a ≫ 𝟙 a) (E' := H ≫ K ≫ L) (companionArrow (φ ≫ ψ ≫ χ))
      (p.three q r) ((Bicategory.leftUnitor (𝟙 a)).inv ≫ 𝟙 a ◁ (Bicategory.leftUnitor (𝟙 a)).inv)
        (liftComp u (liftComp v w)).hom := by
  have s := isOver_shift φ (ψ ≫ χ)
  have i := isOver_idMap φ
  have l := corresponds_leftUnitor (D := 𝟙 a) (D' := 𝟙 b) (C.id₁.toFunctor.map φ) i.1
    (i.composable i)
  have t := ((l.symm l.source l.target).trans (hq.two hr))
  have e : mapH (C.id₁.toFunctor.map φ) (C.id₁.toFunctor.map φ) (i.composable i) ≫ q.two r =
      mapH (q.after φ) (r.after (φ ≫ ψ))
        ((q.isOver_after φ).composable (r.isOver_after (φ ≫ ψ))) :=
    mapH_comp_mapH rfl ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ r.hom) (C.id₁.toFunctor.map_comp φ ψ).symm)) _
        (q.isOver.composable (r.isOver_after ψ)) _
  refine ((corresponds_companionComp φ (ψ ≫ χ)).comp ((hp.whiskerRight
    ((isOver_companionArrow φ).composable s) (p.isOver.composable s)).comp
      ((t.congr rfl e rfl).whiskerLeft (p.isOver.composable s)
        (p.isOver.composable ((q.isOver_after φ).mapH (r.isOver_after (φ ≫ ψ))))))).congr rfl rfl ?_
  simp [unitors_inv_equal]

end Arrow

/-- Comparisons of two 1-morphisms with those of equal isomorphisms of 0-cells correspond to a
composite. -/
theorem corresponds_comparison {θ θ' : a.cell ⟶ b.cell} (e : θ = θ') {D E : a ⟶ a} {H K : a ⟶ b}
    {p : D.as.1 ⟶ H.as.1} {q : E.as.1 ⟶ K.as.1} {s : 𝟙 a ≅ D} {t : 𝟙 a ⟶ E} {u : companionHom θ ≅ H}
    {v : companionHom θ' ≅ K} (hu : Corresponds (companionArrow θ) p s.hom u.hom)
    (hv : Corresponds (companionArrow θ') q t v.hom) : Corresponds p q (s.inv ≫ t)
      (u.symm ≪≫ eqToIso (congrArg companionHom e) ≪≫ v).hom := by
  subst e
  simpa using (hu.symm hu.source hu.target).comp hv

end StatementNotions.HomotopyTwoCategory
