import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeFunctor

/-!
# The value of the unit over one label

A stable system that comes from the lowest level has as value on a prestack with loops a crystal
that vanishes off the points whose loop is an arc.  When the crystal of the lowest level is the
structure sheaf, so is the restriction of the value to these points.

## Main results

* `SatakeTheory.OneLabel.LatticeCrystals.supportedAt_toCrystals`
* `SatakeTheory.OneLabel.LatticeCrystals.nonempty_pullback_toCrystals_iso`
-/

noncomputable section

universe u v w x y v' u'

open CategoryTheory LanglandsStatement LanglandsTheory DerivedGeometry Functor
open DerivedGeometry.ClassicalPrestack (restrictPointsι restrictPointsLift)

namespace SatakeTheory.OneLabel

section Spread

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] {ℬ : Type u₂} [Category.{v₂} ℬ] {𝒬 : Type u₃}
  [Category.{v₃} 𝒬] {𝒲 : Type u₄} [Category.{v₄} 𝒲] {𝒞 : Type u₅} [Category.{v₅} 𝒞]
  {r : 𝒜 ⥤ ℬ} {w : 𝒬 ⥤ ℬ} {u : 𝒬 ⥤ 𝒲} {Z : ObjectProperty 𝒜} {K : ObjectProperty 𝒲}
  [K.IsClosedUnderIsomorphisms] {C : 𝒞 ⥤ 𝒲}

/-- The restriction of a value of a spread functor is given by any object that descends it. -/
theorem SpreadFunctor.nonempty_iso (hu : IsEquivalenceOnto u (K.inverseImage u) K)
    (S : SpreadFunctor r w u Z C) {c : 𝒞} (hc : K (C.obj c)) {q : 𝒬} (e : u.obj q ≅ C.obj c) :
    Nonempty (r.obj (S.functor.obj c) ≅ w.obj q) := by
  have hq : K.inverseImage u q := K.prop_of_iso e.symm hc
  have hd : K.inverseImage u (S.descended.obj c) := K.prop_of_iso (S.descendedIso.app c).symm hc
  obtain ⟨f, hf⟩ := (hu.bijective hd hq).2 ((S.descendedIso.app c) ≪≫ e.symm).hom
  obtain ⟨g, hg⟩ := (hu.bijective hq hd).2 ((S.descendedIso.app c) ≪≫ e.symm).inv
  refine ⟨S.iso.app c ≪≫ w.mapIso ⟨f, g, (hu.bijective hd hd).1 ?_, (hu.bijective hq hq).1 ?_⟩⟩
  · rw [u.map_comp, hf, hg, Iso.hom_inv_id, u.map_id]
  · rw [u.map_comp, hf, hg, Iso.inv_hom_id, u.map_id]

end Spread

section Levels

variable {C : ℕ → Type w} [∀ n, Category.{x} (C n)] (F : ∀ n, C n ⥤ C (n + 1))
  {P : ∀ n, ObjectProperty (C n)}

/-- The images of an object of the lowest level. -/
def imageAt (M : C 0) : ∀ n, C n
  | 0 => M
  | n + 1 => (F n).obj (imageAt M n)

variable {F} (hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)) {M : C 0} (hM : P 0 M)

include hP hM in
theorem imageAt_mem : ∀ n, P n (imageAt F M n)
  | 0 => hM
  | n + 1 => hP n _ (imageAt_mem n)

namespace LevelFunctors

variable {𝒟 : Type u'} [Category.{v'} 𝒟] (E : LevelFunctors F P 𝒟)

/-- The functors of the levels agree on the images of an object. -/
theorem nonempty_imageAt_iso (n : ℕ) :
    Nonempty ((E.functor n).obj ⟨_, imageAt_mem hP hM n⟩ ≅ (E.functor 0).obj ⟨M, hM⟩) := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih => exact ⟨(E.iso n (M := ⟨_, imageAt_mem hP hM n⟩) (Iso.refl _)).symm ≪≫ ih.some⟩

variable {R : Type y} [CommRing R] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R]

include hP in
/-- The value at a system that comes from the lowest level. -/
theorem nonempty_onSystems_iso {A : (eventually R F P).FullSubcategory} {n : ℕ} (h : start A ≤ n)
    (e : StableSystem.obj A.obj n ≅ imageAt F M n) :
    Nonempty (E.onSystems.obj A ≅ (E.functor 0).obj ⟨M, hM⟩) :=
  ⟨E.compare A n h ≪≫ (E.functor n).mapIso ((P n).isoMk (Y := ⟨_, imageAt_mem hP hM n⟩) e) ≪≫
    (E.nonempty_imageAt_iso hP hM n).some⟩

end LevelFunctors

end Levels

/-- Crystals isomorphic to one that vanishes over a set of points vanish over it. -/
theorem ZeroOver.of_iso {k : Type u} [Field k] [CharZero k] {T : ClassicalPrestack k}
    {O : Set T.obj} {M N : Crystals T} (h : ZeroOver O M) (e : M ≅ N) : ZeroOver O N :=
  fun y hy n => (forall_homologyVanishes_iff_of_hoObj_iso e y n).1 (h y hy n)

namespace LatticeCrystals

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {C : ℕ → Type w} [∀ n, Category.{x} (C n)]
  {F : ∀ n, C n ⥤ C (n + 1)} {P : ∀ n, ObjectProperty (C n)}
  {hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)} (L : LatticeCrystals ρ hP) {I : Type v}
  {T : ClassicalPrestack k} (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) (i j : I)
  {R : Type y} [CommRing R] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] [∀ n, (F n).Additive]
  [∀ n, (F n).Linear R] {M : C 0} (hM : P 0 M) {A : (eventually R F P).FullSubcategory} {n : ℕ}
  (h : LevelFunctors.start A ≤ n) (e : StableSystem.obj A.obj n ≅ imageAt F M n)

include hM h e

/-- **The value of the unit vanishes off the points whose loop is an arc.** -/
theorem supportedAt_toCrystals : supportedAt ρ ℓ i j 0 ((L.toCrystals ℓ i j R).obj A) := by
  obtain ⟨a⟩ := (L.levelFunctors ℓ i j).nonempty_onSystems_iso hP hM h e
  exact mem_zeroCrystals_iff.2
    ((mem_zeroCrystals_iff.1 ((L.spread ℓ i j 0).property ⟨M, hM⟩)).of_iso a.symm)

/-- **The value of the unit is the structure sheaf on the points whose loop is an arc.** -/
theorem nonempty_pullback_toCrystals_iso (hO : Nonempty ((L.crystal 0).obj ⟨M, hM⟩ ≅
      SSet.hoObj (Prestack.structureSheaf (windowPoints ρ 0).deRham))) {Z : ClassicalPrestack k}
    (G : Z.toBasedCategory ⥤ᵇ T.toBasedCategory) (hG : ∀ z, ofLevel ℓ ρ 0 i j (G.obj z)) :
    Nonempty ((crystalPullback G).obj ((L.toCrystals ℓ i j R).obj A) ≅
      SSet.hoObj (Prestack.structureSheaf Z.deRham)) := by
  have := L.isClosedUnderIsomorphisms 0
  have hu {S S' : ClassicalPrestack k} (K : S.toBasedCategory ⥤ᵇ S'.toBasedCategory) :
      (crystalPullback K).obj (SSet.hoObj (Prestack.structureSheaf S'.deRham)) =
        SSet.hoObj (Prestack.structureSheaf S.deRham) :=
    Prestack.mapHomotopyCategory_structureSheaf (ClassicalPrestack.deRhamMap K)
  obtain ⟨a⟩ := (L.levelFunctors ℓ i j).nonempty_onSystems_iso hP hM h e
  obtain ⟨b⟩ := (L.spread ℓ i j 0).nonempty_iso (L.isEquivalenceOnto 0 le_rfl)
    (L.invariant_obj 0 ⟨M, hM⟩) (q := SSet.hoObj (Prestack.structureSheaf _))
    (eqToIso (hu _) ≪≫ hO.some.symm)
  let G' := restrictPointsLift (hP := ofLevel_of_hom) G hG
  exact ⟨(crystalPullback G).mapIso a ≪≫
    eqToIso (Functor.congr_obj (crystalPullback_comp G' (restrictPointsι T _ ofLevel_of_hom)) _) ≪≫
      (crystalPullback G').mapIso (b ≪≫ eqToIso (hu _)) ≪≫ eqToIso (hu G')⟩

end LatticeCrystals

end SatakeTheory.OneLabel

end
