import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.StableFunctor

/-!
# Crystals from stable systems on the lattice ambients

Let functors from categories of modules on the lattice ambients of all levels to crystals be given
that are compatible with direct images from one level to the next, with crystals that descend to
the quotients by jets.  For every prestack whose points have chains of loops they give a functor
from the stable systems of these modules to the crystals on it.

## Main definitions

* `SatakeTheory.OneLabel.LatticeCrystals`: the functors on the levels.
* `SatakeTheory.OneLabel.LatticeCrystals.toCrystals`: the functor on stable systems.
-/

noncomputable section

universe u v w x v'

open CategoryTheory LanglandsStatement LanglandsTheory DerivedGeometry Functor

namespace SatakeTheory.OneLabel

/-- A functor along changed functors is the given one. -/
theorem SpreadFunctor.change_functor {𝒜 ℬ 𝒬 𝒲 𝒞 ℬ' 𝒬' 𝒲' : Type*}
    [Category* 𝒜] [Category* ℬ] [Category* 𝒬] [Category* 𝒲] [Category* 𝒞] [Category* ℬ']
    [Category* 𝒬'] [Category* 𝒲'] {r : 𝒜 ⥤ ℬ} {w : 𝒬 ⥤ ℬ} {u : 𝒬 ⥤ 𝒲} {Z : ObjectProperty 𝒜}
    {C : 𝒞 ⥤ 𝒲} {r' : 𝒜 ⥤ ℬ'} {w' : 𝒬' ⥤ ℬ'} {u' : 𝒬' ⥤ 𝒲'} {Z' : ObjectProperty 𝒜}
    (S : SpreadFunctor r w u Z C) {s : ℬ ⥤ ℬ'} {t : 𝒬 ⥤ 𝒬'} {i : 𝒲 ⥤ 𝒲'} (hs : r' ≅ r ⋙ s)
    (hw : t ⋙ w' ≅ w ⋙ s) (hu : t ⋙ u' ≅ u ⋙ i) (hZ : ∀ c, Z' (S.functor.obj c)) :
    (S.change hs hw hu hZ).functor = S.functor :=
  rfl

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {C : ℕ → Type w} [∀ n, Category.{x} (C n)]
  {F : ∀ n, C n ⥤ C (n + 1)} {P : ∀ n, ObjectProperty (C n)}
  (hP : ∀ n M, P n M → P (n + 1) ((F n).obj M))

/-- Functors from the categories of the levels to crystals on the lattice ambients that descend to
the quotients by jets, and agree on one level and the next. -/
structure LatticeCrystals where
  /-- The crystals. -/
  crystal (n : ℕ) : (P n).FullSubcategory ⥤ Crystals (windowPoints ρ n)
  /-- The restriction of the crystals of the next level. -/
  iso (n : ℕ) : crystal n ≅
    (nextLevel hP n ⋙ crystal (n + 1)) ⋙ crystalPullback (windowInclusion ρ n)
  zeroOver (n : ℕ) (M : (P n).FullSubcategory) :
    ZeroOver (offWindow ρ n) ((crystal (n + 1)).obj ((nextLevel hP n).obj M))
  /-- A class of crystals. -/
  invariant (n : ℕ) : ObjectProperty (Crystals (windowPoints ρ n))
  isClosedUnderIsomorphisms (n : ℕ) : (invariant n).IsClosedUnderIsomorphisms
  invariant_obj (n : ℕ) (M : (P n).FullSubcategory) : invariant n ((crystal n).obj M)
  isEquivalenceOnto (n : ℕ) {m : ℕ} (hm : 2 * n ≤ m) :
    IsEquivalenceOnto (crystalPullback (windowAtlas ρ hm))
      ((invariant n).inverseImage (crystalPullback (windowAtlas ρ hm))) (invariant n)

namespace LatticeCrystals

variable {ρ hP} (L : LatticeCrystals ρ hP) {I : Type v} {T : ClassicalPrestack k}
  (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) (i j : I)

/-- The functor from one level to the crystals on a prestack with loops. -/
def spread (n : ℕ) : WindowFunctor ρ ℓ i j (le_refl (2 * n)) (L.crystal n) :=
  (SpreadFunctor.nonempty (isEquivalenceOnto_ofLevel ρ ℓ i j) (L.isEquivalenceOnto n le_rfl)
    (L.invariant_obj n)).some

/-- The functor from the next level, read on this one. -/
def spreadSucc (n : ℕ) : WindowFunctor ρ ℓ i j (N := n) (m := 2 * (n + 1)) (by omega)
    ((nextLevel hP n ⋙ L.crystal (n + 1)) ⋙ crystalPullback (windowInclusion ρ n)) :=
  WindowFunctor.succ ((L.spread ℓ i j (n + 1)).precomp (nextLevel hP n)) (L.zeroOver n)

/-- The functors from one level and the next agree. -/
theorem nonempty_spreadIso (n : ℕ) :
    Nonempty ((L.spread ℓ i j n).functor ≅ nextLevel hP n ⋙ (L.spread ℓ i j (n + 1)).functor) := by
  have := L.isClosedUnderIsomorphisms n
  obtain ⟨e, -⟩ := SpreadFunctor.existsUnique_iso (isEquivalenceOnto_ofLevel ρ ℓ i j)
    (L.isEquivalenceOnto n (m := 2 * (n + 1)) (by omega)) (C := L.crystal n ⋙ 𝟭 _)
    (L.invariant_obj n) ((L.spread ℓ i j n).truncate le_rfl (Nat.mul_le_mul_left 2 n.le_succ))
    (L.spreadSucc ℓ i j n) (rightUnitor _ ≪≫ L.iso n)
  exact ⟨eqToIso (SpreadFunctor.change_functor _ _ _ _ _).symm ≪≫ e ≪≫
    eqToIso (SpreadFunctor.change_functor _ _ _ _ _)⟩

/-- The functors from all levels. -/
def levelFunctors : LevelFunctors F P (Crystals T) :=
  .ofIso hP (fun n => (L.spread ℓ i j n).functor) fun n => (L.nonempty_spreadIso ℓ i j n).some

/-- **The functor from stable systems to crystals on a prestack with loops.** -/
def toCrystals (R : Type v') [CommRing R] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
    [∀ n, (F n).Additive] [∀ n, (F n).Linear R] : (eventually R F P).FullSubcategory ⥤ Crystals T :=
  (L.levelFunctors ℓ i j).onSystems

end LatticeCrystals

end SatakeTheory.OneLabel

end
