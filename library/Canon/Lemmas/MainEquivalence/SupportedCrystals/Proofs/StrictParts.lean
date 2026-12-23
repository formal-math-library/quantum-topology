import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedSquares

/-!
# Parts of strict squares

Let a square of functors of prestacks commute on the nose.  Then so do its restrictions to parts of
the source and of the base, and their pairs are pairs of the square.

## Main definitions

* `MainEquivalence.restrictedMap`: a morphism on parts of prestacks.

## Main results

* `MainEquivalence.restrictedPair`: the pairs of a part.
* `MainEquivalence.isEmpty_hom_of_mem_pointsOff`: points off a part over a part of the base.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsStatement SatakeTheory
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductMap FiberProductPoint
  restrictPoints restrictPointsι restrictPointsLift)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace MainEquivalence

section Points

variable {k : Type u} [CommRing k] {W V Q Z : ClassicalPrestack k}
  {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {a : Z.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {q : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory} {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {S : ObjectProperty Z.obj} {hS : ∀ {x y : Z.obj}, (x ⟶ y) → S x → S y}
  {T : ObjectProperty Q.obj} {hT : ∀ {x y : Q.obj}, (x ⟶ y) → T x → T y}
  (hST : ∀ z, S z → T (q.obj z))

/-- A morphism on parts of prestacks. -/
abbrev restrictedMap : (restrictPoints Z S hS).toBasedCategory ⥤ᵇ
    (restrictPoints Q T hT).toBasedCategory :=
  restrictPointsLift ((restrictPointsι Z S hS).comp q) fun z => hST _ z.property

/-- **Parts of strict squares** are strict squares. -/
theorem restrictedMap_comp (w : a.comp b = q.comp h) :
    ((restrictPointsι Z S hS).comp a).comp b =
      (restrictedMap (hS := hS) (hT := hT) hST).comp ((restrictPointsι Q T hT).comp h) :=
  congrArg ((restrictPointsι Z S hS).comp ·) w

variable (w : a.comp b = q.comp h)

/-- The pairs of a part are pairs of the square. -/
def restrictedPair : (pairLift ((restrictPointsι Z S hS).comp a) (restrictedMap hST)
      (eqToHom (restrictedMap_comp (hT := hT) hST w))).comp
        (fiberProductMap b h (restrictPointsι Q T hT)) ⟶
    (restrictPointsι Z S hS).comp (pairLift a q (eqToHom w)) :=
  pairLiftMap (restrictPointsι Z S hS) (A := a) (B := q) (θ := eqToHom w)
    (A' := (restrictPointsι Z S hS).comp a) (B' := (restrictPointsι Z S hS).comp q)
    (θ' := eqToHom (restrictedMap_comp (hT := hT) hST w)) (𝟙 _) (𝟙 _) fun z => by
      have key : ∀ {F G : Z.toBasedCategory ⥤ᵇ V.toBasedCategory} (w : F = G),
          (eqToHom (congrArg ((restrictPointsι Z S hS).comp ·) w)).toNatTrans.app z =
            (eqToHom w).toNatTrans.app z.obj := by
        rintro F _ rfl
        rfl
      exact (congrArg (· ≫ _) (b.map_id _)).trans ((Category.id_comp _).trans ((key w).symm.trans
        ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (h.map_id _).symm))))

variable (b h) in
/-- Maps of pairs over a part are maps of pairs. -/
theorem bijective_fiberProductMap_restrictPointsι
    (x y : (fiberProduct b ((restrictPointsι Q T hT).comp h)).obj) :
    Function.Bijective ((fiberProductMap b h (restrictPointsι Q T hT)).map : (x ⟶ y) → _) :=
  ⟨fun _ _ e => FiberProductPoint.Hom.ext (congrArg FiberProductPoint.Hom.fst e :)
    (T.hom_ext (congrArg FiberProductPoint.Hom.snd e :)), fun m =>
      ⟨⟨m.fst, T.homMk m.snd, m.w⟩, rfl⟩⟩

end Points

/-- **Points off a part over a part of the base** have no maps to the points of the part. -/
theorem isEmpty_hom_of_mem_pointsOff {k : Type u} [Field k] {W V Q Z : ClassicalPrestack k}
    {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {a : Z.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {q : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory} {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {w : a.comp b = q.comp h} {S : ObjectProperty Z.obj}
    {hS : ∀ {x y : Z.obj}, (x ⟶ y) → S x → S y} {T : ObjectProperty Q.obj}
    {hT : ∀ {x y : Q.obj}, (x ⟶ y) → T x → T y}
    {x : (fiberProduct b ((restrictPointsι Q T hT).comp h)).obj} (hx : x ∈ pointsOff (pairLift
      ((restrictPointsι Z (fun z => S z ∧ T (q.obj z))
        fun m hz => ⟨hS m hz.1, hT (q.map m) hz.2⟩).comp a)
      (restrictedMap (hT := hT) fun _ hz => hz.2) (eqToHom (restrictedMap_comp _ w))))
    {z : Z.obj} (hz : S z) (hz' : IsField (Z.p.obj z)) :
    IsEmpty ((fiberProductMap b h (restrictPointsι Q T hT)).obj x ⟶
      (pairLift a q (eqToHom w)).obj z) :=
  ⟨fun m =>
    have h' : S z ∧ T (q.obj z) := ⟨hz, hT (FiberProductPoint.Hom.snd m) x.snd.property⟩
    (hx ⟨z, h'⟩ hz').false ((bijective_fiberProductMap_restrictPointsι b h x _).2 (m ≫
      (invTransformation (restrictedPair (fun _ hz => hz.2) w)).toNatTrans.app ⟨z, h'⟩)).choose⟩

end MainEquivalence

end
