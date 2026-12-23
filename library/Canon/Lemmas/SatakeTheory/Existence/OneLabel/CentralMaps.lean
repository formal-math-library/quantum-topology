import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SpreadFunctor
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.StableFunctor
import Mathlib.CategoryTheory.Center.Basic

/-!
# Functors on multiples of identities

A functor that comes by descent and extension from one that takes an endomorphism to the action of a
natural endomorphism of the identity functor takes it to such an action.  The same holds for the
functor on stable systems of functors on all levels.

## Main results

* `SatakeTheory.OneLabel.SpreadFunctor.map_eq_app`: functors through descent and extension.
* `SatakeTheory.OneLabel.LevelFunctors.onSystems_map_smul`: functors on stable systems.
-/

universe w v v' u u'

open CategoryTheory StableSystem

namespace SatakeTheory.OneLabel

/-- A functor acts on an endomorphism as an isomorphic one does. -/
theorem map_eq_app_of_iso {𝒜 𝒞 : Type*} [Category* 𝒜] [Category* 𝒞] {F G : 𝒞 ⥤ 𝒜} (e : F ≅ G)
    {z : CatCenter 𝒜} {c : 𝒞} {φ : c ⟶ c} (h : G.map φ = z.app (G.obj c)) :
    F.map φ = z.app (F.obj c) := by
  rw [← cancel_mono (e.hom.app c), e.hom.naturality, h]
  exact z.naturality _

/-- **Functors through descent and extension** take an endomorphism to the action of the centre when
the functor that they come from does. -/
theorem SpreadFunctor.map_eq_app {𝒜 ℬ 𝒬 𝒲 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒬]
    [Category* 𝒲] [Category* 𝒞] {r : 𝒜 ⥤ ℬ} {w : 𝒬 ⥤ ℬ} {u : 𝒬 ⥤ 𝒲} {Z : ObjectProperty 𝒜}
    {K : ObjectProperty 𝒲} [K.IsClosedUnderIsomorphisms] {C : 𝒞 ⥤ 𝒲} (S : SpreadFunctor r w u Z C)
    (hr : IsEquivalenceOnto r Z ⊤) (hu : IsEquivalenceOnto u (K.inverseImage u) K)
    (hC : ∀ c, K (C.obj c)) {zA : CatCenter 𝒜} {zB : CatCenter ℬ} {zQ : CatCenter 𝒬}
    {zW : CatCenter 𝒲} (h₁ : ∀ a, r.map (zA.app a) = zB.app (r.obj a))
    (h₂ : ∀ q, w.map (zQ.app q) = zB.app (w.obj q)) (h₃ : ∀ q, u.map (zQ.app q) = zW.app (u.obj q))
    {c : 𝒞} {φ : c ⟶ c} (h : C.map φ = zW.app (C.obj c)) :
    S.functor.map φ = zA.app (S.functor.obj c) := by
  have hD : S.descended.map φ = zQ.app (S.descended.obj c) := by
    have hK : K (u.obj (S.descended.obj c)) := K.prop_of_iso (S.descendedIso.symm.app c) (hC c)
    exact (hu.bijective hK hK).1 ((map_eq_app_of_iso S.descendedIso h).trans (h₃ _).symm)
  refine (hr.bijective (S.property c) (S.property c)).1 (Eq.trans ?_ (h₁ _).symm)
  exact map_eq_app_of_iso S.iso ((congrArg w.map hD).trans (h₂ _))

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {P : ∀ n, ObjectProperty (C n)}
  {𝒟 : Type u'} [Category.{v'} 𝒟]

/-- **Functors on stable systems** take multiples of identities to the action of the centre when the
functors on the levels do. -/
theorem LevelFunctors.onSystems_map_smul (E : LevelFunctors F P 𝒟) {z : CatCenter 𝒟} {r : R}
    (h : ∀ n (M : (P n).FullSubcategory), (E.functor n).map (r • 𝟙 M) = z.app _)
    (A : (eventually R F P).FullSubcategory) :
    E.onSystems.map (r • 𝟙 A) = z.app (E.onSystems.obj A) := by
  obtain ⟨fs, hfs⟩ := Hom.mk_surjective (𝟙 A : A ⟶ A).hom
  obtain ⟨m₀, hm₀⟩ := Hom.mk_eq_mk.1 hfs
  obtain ⟨m, hm⟩ := E.onSystems_map_comp (f := r • 𝟙 A) (fs := r • fs) (congrArg (r • ·) hfs)
  let n := max (max m₀ m) (start A)
  have hA : start A ≤ n := le_max_right _ _
  have hn : (r • fs).1 n = r • 𝟙 (StableSystem.obj A.obj n) :=
    congrArg (r • ·) (hm₀ n ((le_max_left _ _).trans (le_max_left _ _)))
  refine (cancel_mono (E.compare A n hA).hom).1
    ((hm n hA hA ((le_max_right _ _).trans (le_max_left _ _))).trans ?_)
  rw [hn]
  exact (congrArg ((E.compare A n hA).hom ≫ ·) (h n ⟨_, mem hA⟩)).trans (z.naturality _)

end SatakeTheory.OneLabel
