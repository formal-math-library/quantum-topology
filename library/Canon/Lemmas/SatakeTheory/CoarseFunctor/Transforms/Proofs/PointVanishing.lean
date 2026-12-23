import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FieldPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointRestrictions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SlicePush

/-!
# Crystals that are zero at points

The restriction of a crystal to a point of a prestack is zero exactly when the crystal has no
homology at the dg points under it.  So a crystal is zero over a set of points if it is zero at
points that these map to, smooth locally.

## Main results

* `SatakeTheory.Transforms.isZero_atPoint_iff`: points and dg points.
* `SatakeTheory.Transforms.zeroOver_of_reached`: smooth local vanishing.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.CoarseFunctor LanglandsSpectral
open InfinityCat.Operators (isEquivalence_underlyingToColours)
open SatakeTheory.OneLabel (ZeroOver homologyVanishes_crystalPullback_iff)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {W V : ClassicalPrestack k}

/-- A crystal that is zero at a point is zero on the maps out of the point. -/
theorem isZero_pull_elementsProj {M : Crystals V} {v : V.obj}
    (h : IsZero ((atPoint (BasedFunctor.id _) v).obj M)) :
    IsZero ((Crystals.pull (elementsProj V (coyoneda.obj (op v)))).obj M) := by
  obtain ⟨i⟩ : Nonempty (Crystals.pull (pointFunctor V (𝟙 (pointSpec v))) ⋙
      Crystals.pull (chartToScheme V v) ≅ Crystals.pull (elementsProj V (coyoneda.obj (op v)))) :=
    Crystals.pull_comp (chartToScheme V v) (pointFunctor V (𝟙 (pointSpec v))) ▸
      Crystals.nonempty_pull_iso_of_areNaturallyEquivalent (by
        rw [← LanglandsTheory.deRhamMap_comp_eq, Prestack.underlyingPullback_comp]
        exact areNaturallyEquivalent_chartToScheme V v)
  exact ((Crystals.pull (chartToScheme V v)).map_isZero h).of_iso (i.app M).symm

/-- **Crystals that are zero at a point** have no homology at the dg points under it. -/
theorem isZero_atPoint_iff (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (w : W.obj)
    (N : Prestack.qcohHo.obj (op V.deRham)) :
    IsZero ((atPoint F w).obj ((toSheafColours V.deRham).obj N)) ↔
      ∀ y, Nonempty (F.obj w ⟶ classicalPointAt y) → ∀ n a,
        ((Prestack.valueTuple V.deRham N.as.as y).obj a).toDGModule.HomologyVanishes n := by
  constructor
  · rintro h y ⟨f⟩ n a
    obtain ⟨m, hm⟩ := exists_hom_pointPrestack (F.obj w) (universalPoint (V.p.obj (F.obj w)))
    obtain ⟨i⟩ := nonempty_pull_iso_atPoint (pointFunctor V (𝟙 (pointSpec (F.obj w)))) F m
      (φ := eqToHom (F.w_obj w).symm) (hm.trans ((universalHom_universalPoint _).trans
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm))
    have h' : IsZero ((atPoint (BasedFunctor.id _) (F.obj w)).obj
        ((toSheafColours V.deRham).obj N)) :=
      ((Crystals.pull (affineMap (eqToHom (F.w_obj w).symm))).map_isZero h).of_iso (i.app _)
    obtain ⟨z, rfl, -⟩ := LanglandsTheory.exists_dgPoint_lift
      (elementsProj V (coyoneda.obj (op (F.obj w)))) y (w := ⟨_, f⟩) rfl
    exact (isZero_pull_iff_homologyVanishes _ _).1 (isZero_pull_elementsProj h') z n a
  · intro h
    refine (isZero_pull_iff_homologyVanishes _ _).2 fun y => h _ ?_
    rw [LanglandsTheory.classicalPointAt_dgPointsMap]
    obtain ⟨m, -⟩ := exists_hom_pointPrestack w (classicalPointAt y)
    exact ⟨F.map m⟩

/-- A crystal that is zero at a point is zero at the points that this one maps to. -/
theorem isZero_atPoint_of_hom {U : ClassicalPrestack k} {F : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {G : U.toBasedCategory ⥤ᵇ V.toBasedCategory} {w : W.obj} {z : U.obj} (m : F.obj w ⟶ G.obj z)
    {P : Crystals V} (h : IsZero ((atPoint F w).obj P)) : IsZero ((atPoint G z).obj P) := by
  let i := (Crystals.ofStable V).objObjPreimageIso P
  exact ((isZero_atPoint_iff G z _).2 fun y ⟨f⟩ => (isZero_atPoint_iff F w _).1
    (h.of_iso ((atPoint F w).mapIso i)) y ⟨m ≫ f⟩).of_iso ((atPoint G z).mapIso i.symm)

/-- **Crystals that are zero smooth locally at a set of points** vanish over it. -/
theorem zeroOver_of_reached {O : Set V.obj} (hO : ∀ {a b : V.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    {P : Crystals V} (h : ∀ x ∈ O, IsReduced (V.p.obj x) → ∀ p : PrimeSpectrum (V.p.obj x),
      ∃ (b : V.obj) (m : x ⟶ b), (V.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom) ∧
          IsZero ((atPoint (BasedFunctor.id _) b).obj P)) :
    ZeroOver O ((Crystals.toStable V).obj P) := by
  let N := (Crystals.toStable V).obj P
  let S : ObjectProperty V.obj := fun x => x ∈ O ∧ IsZero ((atPoint (BasedFunctor.id _) x).obj P)
  have hS {a b : V.obj} (f : a ⟶ b) (ha : S a) : S b :=
    ⟨hO f ha.1, isZero_atPoint_of_hom (F := BasedFunctor.id _) (G := BasedFunctor.id _) f ha.2⟩
  let q := restrictPointsι V (· ∈ O) hO
  let q' := restrictPointsι V S hS
  let G := restrictPointsLift (hP := hO) q' fun e => e.property.1
  have hN (y) (hy : IsZero ((atPoint (BasedFunctor.id _) (classicalPointAt y)).obj P)) :=
    (isZero_atPoint_iff (BasedFunctor.id _) (classicalPointAt y) N).1
      (hy.of_iso ((atPoint _ _).mapIso ((Crystals.ofStable V).asEquivalence.counitIso.app P))) y
        ⟨𝟙 _⟩
  have hz' : IsZero ((OneLabel.crystalPullback q').obj N) :=
    (Tori.isZero_iff_forall_homologyVanishes _).2 fun w n =>
      (homologyVanishes_crystalPullback_iff q' _ w n).2 (hN _ (by
        rw [LanglandsTheory.classicalPointAt_dgPointsMap]
        exact (classicalPointAt w).property.2) n)
  have hz : IsZero ((OneLabel.crystalPullback q).obj N) := by
    refine SatakeTheory.Tori.isZero_of_isZero_obj_sheafPullback (q := G)
      (isConservative_dmodPullback_of_reached G fun x hx p => ?_)
      (hz'.of_iso (eqToIso (Functor.congr_obj (OneLabel.crystalPullback_comp G q).symm N)))
    obtain ⟨b, m, hm, hp, hb⟩ := h x.obj x.property hx p
    exact ⟨⟨b, hO m x.property, hb⟩, ⟨b, hO m x.property⟩, ObjectProperty.homMk m, ⟨𝟙 _⟩, hm, hp⟩
  intro y hy n
  obtain ⟨z, rfl, -⟩ := LanglandsTheory.exists_dgPoint_lift q y (w := ⟨_, hy⟩) rfl
  exact (homologyVanishes_crystalPullback_iff q N z n).1
    ((Tori.isZero_iff_forall_homologyVanishes _).1 hz z n)

end SatakeTheory.Transforms

end
