import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SpreadFunctor
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.StableFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive functors through descent, and on stable systems

A functor through descent and extension is additive when the given functor is, and so is a functor
on stable systems whose levels are additive.

## Main results

* `SatakeTheory.OneLabel.SpreadFunctor.additive`.
* `SatakeTheory.OneLabel.LevelFunctors.additive_onSystems`.
-/

noncomputable section

universe w v u v' u'

open CategoryTheory Functor StableSystem

namespace SatakeTheory.OneLabel

section

variable {𝒜 ℬ 𝒬 𝒲 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒬] [Category* 𝒲] [Category* 𝒞]
  [Preadditive 𝒜] [Preadditive ℬ] [Preadditive 𝒬] [Preadditive 𝒲] [Preadditive 𝒞]

/-- A functor is additive when it is so after a functor that is faithful on its values. -/
theorem IsEquivalenceOnto.additive {r : 𝒜 ⥤ ℬ} [r.Additive] {Z : ObjectProperty 𝒜}
    {L : ObjectProperty ℬ} (hr : IsEquivalenceOnto r Z L) {E : 𝒞 ⥤ 𝒜} (hE : ∀ c, Z (E.obj c))
    (h : (E ⋙ r).Additive) : E.Additive where
  map_add {c d} _ _ := (hr.bijective (hE c) (hE d)).1 (h.map_add.trans (r.map_add).symm)

variable {r : 𝒜 ⥤ ℬ} {w : 𝒬 ⥤ ℬ} {u : 𝒬 ⥤ 𝒲} {Z : ObjectProperty 𝒜} {L : ObjectProperty ℬ}
  {K : ObjectProperty 𝒲} {C : 𝒞 ⥤ 𝒲} [r.Additive] [w.Additive] [u.Additive] [C.Additive]

/-- **Spread functors of additive functors** are additive. -/
theorem SpreadFunctor.additive (hr : IsEquivalenceOnto r Z L)
    (hu : IsEquivalenceOnto u (K.inverseImage u) K) [K.IsClosedUnderIsomorphisms]
    (hC : ∀ c, K (C.obj c)) (S : SpreadFunctor r w u Z C) : S.functor.Additive := by
  have : S.descended.Additive := hu.additive
    (fun c => K.prop_of_iso (S.descendedIso.symm.app c) (hC c)) (additive_of_iso S.descendedIso.symm)
  exact hr.additive S.property (additive_of_iso S.iso.symm)

end

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {P : ∀ n, ObjectProperty (C n)}
  {𝒟 : Type u'} [Category.{v'} 𝒟] [Preadditive 𝒟]

/-- **Additive functors on the levels** give one on stable systems. -/
theorem LevelFunctors.additive_onSystems (E : LevelFunctors F P 𝒟)
    (hE : ∀ n, (E.functor n).Additive) : (E.onSystems (R := R)).Additive where
  map_add {A B f g} := by
    obtain ⟨fs, hfs⟩ := Hom.mk_surjective f.hom
    obtain ⟨gs, hgs⟩ := Hom.mk_surjective g.hom
    obtain ⟨m, hf⟩ := (E.existsUnique_map f).choose_spec.1 fs hfs
    obtain ⟨m', hg⟩ := (E.existsUnique_map g).choose_spec.1 gs hgs
    refine (E.existsUnique_map (f + g)).unique (E.existsUnique_map (f + g)).choose_spec.1
      fun hs hhs => ?_
    obtain ⟨l, hl⟩ := Hom.mk_eq_mk.1 (hhs.trans (congrArg₂ (· + ·) hfs hgs).symm :
      Hom.mk hs = Hom.mk (fs + gs))
    refine ⟨max l (max m m'), fun n hA hB hn => ?_⟩
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      (hf n hA hB (((le_max_left _ _).trans (le_max_right _ _)).trans hn))
      (hg n hA hB (((le_max_right _ _).trans (le_max_right _ _)).trans hn)))
    rw [mapAt, hl n ((le_max_left _ _).trans hn)]
    exact (congrArg (_ ≫ · ≫ _) (hE n).map_add).trans
      ((congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans (Preadditive.comp_add _ _ _ _ _ _))

end SatakeTheory.OneLabel

end
