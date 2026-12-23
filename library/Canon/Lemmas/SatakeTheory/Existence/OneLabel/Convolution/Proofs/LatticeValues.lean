import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.UnitValue

/-!
# Values of stable systems on prestacks with lattices

Where a prestack has lattices instead of loops up to jets, the value of a stable system on it is the
pullback of the crystal of a member.

## Main results

* `SatakeTheory.OneLabel.comp_windowAtlas_eq`: lattices instead of loops.
* `SatakeTheory.OneLabel.LatticeCrystals.nonempty_spread_iso_window`,
  `SatakeTheory.OneLabel.LatticeCrystals.nonempty_pullback_iso_window`: the values.
-/

noncomputable section

universe u v w x y

open CategoryTheory LanglandsStatement LanglandsTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPointsι restrictPointsLift)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {I : Type v} {T S : ClassicalPrestack k} {ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I}
  {i j : I} {n : ℕ} {F : S.toBasedCategory ⥤ᵇ T.toBasedCategory}
  (hF : ∀ z, ofLevel ℓ ρ n i j (F.obj z))
  {w : S.toBasedCategory ⥤ᵇ (windowPoints ρ n).toBasedCategory}

theorem heq_one {A : Type*} {G : A → Type*} [∀ a, One (G a)] {a b : A} (h : a = b) :
    HEq (1 : G a) (1 : G b) := by
  subst h
  rfl

/-- **Lattices instead of loops**: chains whose maps do not move the jets of the first bundle. -/
theorem comp_windowAtlas_eq (hw : ∀ z, w.obj z = windowAt (hF z))
    (h : ∀ {z z' : S.obj} (f : z ⟶ z'), (LoopChain.Hom.change (ℓ.map (F.map f))).jet (2 * n)
      (LoopChain.arc (ℓ.map (F.map f)) i) = 1) :
    w.comp (windowAtlas ρ le_rfl) =
      (restrictPointsLift (hP := ofLevel_of_hom) F hF).comp (levelWindow ℓ ρ i j le_rfl) := by
  have e (z : S.obj) : (w.comp (windowAtlas ρ le_rfl)).obj z =
      ((restrictPointsLift (hP := ofLevel_of_hom) F hF).comp (levelWindow ℓ ρ i j le_rfl)).obj z :=
    congrArg (windowAtlas ρ le_rfl).obj (hw z)
  refine based_ext (ActedFunctor.QuotientPoint.functor_ext e (fun f => ?_) fun {z z'} f => ?_)
  · exact (Functor.hcongr_hom (w.comp (windowAtlas ρ le_rfl)).w f).trans
      (Functor.hcongr_hom ((restrictPointsLift (hP := ofLevel_of_hom) F hF).comp
        (levelWindow ℓ ρ i j le_rfl)).w f).symm
  · exact (heq_one (G := fun R : CommAlgCat.{u} k => DiscJet k H R (2 * n))
      (congrArg ActedFunctor.QuotientPoint.base (e z'))).trans (heq_of_eq (h f).symm)

variable [CharZero k] {C : ℕ → Type w} [∀ n, Category.{x} (C n)] {E : ∀ n, C n ⥤ C (n + 1)}
  {P : ∀ n, ObjectProperty (C n)} {hP : ∀ n M, P n M → P (n + 1) ((E n).obj M)}
  (L : LatticeCrystals ρ hP)

/-- **The values of the objects of one level on a prestack with lattices.** -/
theorem LatticeCrystals.nonempty_spread_iso_window (hw : w.comp (windowAtlas ρ le_rfl) =
      (restrictPointsLift (hP := ofLevel_of_hom) F hF).comp (levelWindow ℓ ρ i j le_rfl)) :
    Nonempty ((L.spread ℓ i j n).functor ⋙ crystalPullback F ≅
      L.crystal n ⋙ crystalPullback w) :=
  let F' := restrictPointsLift (hP := ofLevel_of_hom) F hF
  (L.spread ℓ i j n).nonempty_comp_iso
    (crystalPullback_comp F' (restrictPointsι T (ofLevel ℓ ρ n i j) ofLevel_of_hom))
    (crystalPullback_comp F' (levelWindow ℓ ρ i j le_rfl))
    (crystalPullback_comp w (windowAtlas ρ le_rfl))
    ⟨eqToIso (congrArg crystalPullback hw.symm)⟩

/-- **The value of a stable system on a prestack with lattices.** -/
theorem LatticeCrystals.nonempty_pullback_iso_window {R : Type y} [CommRing R]
    [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] [∀ n, (E n).Additive] [∀ n, (E n).Linear R]
    {A : (eventually R E P).FullSubcategory} (hA : LevelFunctors.start A ≤ n)
    (hw : w.comp (windowAtlas ρ le_rfl) =
      (restrictPointsLift (hP := ofLevel_of_hom) F hF).comp (levelWindow ℓ ρ i j le_rfl)) :
    Nonempty ((crystalPullback F).obj ((L.toCrystals ℓ i j R).obj A) ≅
      (crystalPullback w).obj ((L.crystal n).obj ⟨_, LevelFunctors.mem hA⟩)) :=
  nonempty_obj_iso (L.nonempty_spread_iso_window hF hw) ((L.levelFunctors ℓ i j).compare A n hA)

end SatakeTheory.OneLabel

end
