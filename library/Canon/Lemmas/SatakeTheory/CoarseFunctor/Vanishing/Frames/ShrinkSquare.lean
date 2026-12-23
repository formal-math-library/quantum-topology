import Canon.Lemmas.FurtherNotions.RanFactorisation.SmallerSubsets

/-!
# Base change of restriction to smaller subsets

Over a prestack of finite subsets of points of a curve there are the pairs of such a subset and a
map to `W` from the de Rham stack of its neighbourhood.  Restriction of these maps to smaller
subsets is compatible with change of the family of subsets: a pullback of families gives a strict
pullback of prestacks.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `FurtherNotions.spreadOver.isPullback_shrink_toBase`: families with the same subsets.
* `FurtherNotions.spreadOver.isPullback_shrink`: the pullback square.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral

noncomputable section

namespace FurtherNotions.spreadOver

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (W : Prestack k)
  {N N' N₁ N₁' : CommAlgCat.{u} k ⥤ Type u}
  {β : N ⟶ finiteSubsets (Prestack.algebraPoints X)}
  {β' : N' ⟶ finiteSubsets (Prestack.algebraPoints X)}
  {β₁ : N₁ ⟶ finiteSubsets (Prestack.algebraPoints X)}
  {β₁' : N₁' ⟶ finiteSubsets (Prestack.algebraPoints X)}

/-- Restriction along a map of families with the same subsets is the change of the base. -/
theorem isPullback_shrink_toBase (a : N₁ ⟶ N) (ha : a ≫ β = β₁)
    (h : ∀ R n, (β.app R (a.app R n)).1 ⊆ (β₁.app R n).1) :
    IsPullback (Prestack.Hom.points (shrink W a h)) (Prestack.Hom.points (toBase X W _))
      (Prestack.Hom.points (toBase X W _)) (Prestack.Hom.points ((functorDeRham k).map a)) := by
  have e : (functorDeRham k).map a ≫ familyMap X β = familyMap X β₁ :=
    ((functorDeRham k).map_comp a β).symm.trans (congrArg (functorDeRham k).map ha)
  suffices hm : shrink W a h = map W ((functorDeRham k).map a) e by
    rw [hm]
    exact isPullback_map W _ e
  refine hom_ext_of_isRestriction W (isRestriction_shrink W a h (𝟙 _)) ?_
    ((shrink_toBase W a h).trans (map_toBase W _ e).symm)
  rw [Category.id_comp, show Prestack.Hom.points (map W ((functorDeRham k).map a) e) ≫
    Prestack.Hom.points (toRan X W _) = Prestack.Hom.points (toRan X W _) from
      congrArg Prestack.Hom.points (map_toRan W _ e)]
  exact IsRestriction.refl _

/-- **Restriction to smaller subsets commutes with pullback of the families.** -/
theorem isPullback_shrink {a : N₁ ⟶ N} {c : N₁ ⟶ N₁'} {φ : N ⟶ N'} {b : N₁' ⟶ N'}
    (sq : IsPullback a c φ b) (ha : a ≫ β = β₁) (hb : b ≫ β' = β₁')
    (h : ∀ R n, (β'.app R (φ.app R n)).1 ⊆ (β.app R n).1)
    (h₁ : ∀ R n, (β₁'.app R (c.app R n)).1 ⊆ (β₁.app R n).1)
    (h₂ : ∀ R n, (β.app R (a.app R n)).1 ⊆ (β₁.app R n).1)
    (h₃ : ∀ R n, (β'.app R (b.app R n)).1 ⊆ (β₁'.app R n).1) :
    IsPullback (Prestack.Hom.points (shrink W a h₂)) (Prestack.Hom.points (shrink W c h₁))
      (Prestack.Hom.points (shrink W φ h)) (Prestack.Hom.points (shrink W b h₃)) := by
  have e : shrink W a h₂ ≫ shrink W φ h = shrink W c h₁ ≫ shrink W b h₃ := by
    have h₄ : ∀ R n, (β'.app R ((a ≫ φ).app R n)).1 ⊆ (β₁.app R n).1 := fun R n =>
      (h R _).trans (h₂ R n)
    rw [shrink_comp W rfl h₂ h h₄, shrink_comp W sq.w.symm h₁ h₃ h₄]
  have big := (isPullback_shrink_toBase W a ha h₂).paste_vert (Prestack.isPullback_functorDeRham sq)
  refine IsPullback.of_bot ?_ (congrArg Prestack.Hom.points e) (isPullback_shrink_toBase W b hb h₃)
  rw [show Prestack.Hom.points (shrink W c h₁) ≫ Prestack.Hom.points (toBase X W _) = _ from
      congrArg Prestack.Hom.points (shrink_toBase W c h₁),
    show Prestack.Hom.points (shrink W φ h) ≫ Prestack.Hom.points (toBase X W _) = _ from
      congrArg Prestack.Hom.points (shrink_toBase W φ h)]
  exact big

end FurtherNotions.spreadOver

end
