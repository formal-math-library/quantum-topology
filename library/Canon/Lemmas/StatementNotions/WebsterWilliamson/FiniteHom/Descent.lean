import Canon.Lemmas.CategoryTheory.Abelian.FiniteExtFunctors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.RestrictionProducts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact
import Canon.Lemmas.WeightDuality.TerminalRestriction

/-!
# Finite groups of extensions of sheaves can be checked on a finite cover

## Main result

* `WebsterWilliamson.finite_ext_of_extendedRestriction`
-/

universe w

open CategoryTheory Abelian Opposite WeightDuality

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R]

theorem eq_zero_of_fromRestriction {ι : Type*} {X : ι → C}
    (hX : ∀ Y, ∃ T ∈ J Y, ∀ ⦃Z⦄ (f : Z ⟶ Y), T f → ∃ i, Nonempty (Z ⟶ X i))
    {K L : Sheaf J (ModuleCat.{0} R)} {f : K ⟶ L}
    (hf : ∀ i, (fromRestriction J R (X i)).app K ≫ f = 0) : f = 0 := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun Y ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)))
  obtain ⟨T, hT, h⟩ := hX Y.unop
  refine StatementNotions.WebsterWilliamson.section_ext L hT fun Z g hg ↦ ?_
  obtain ⟨i, ⟨a⟩⟩ := h g hg
  have h₁ : f.hom.app _ (K.obj.map g.op s) = 0 :=
    (restrictedApp_fromRestriction_comp f a _).symm.trans (congr(restrictedApp
      (restrictedMapsEquiv (X i) K L $(hf i)) a (K.obj.map g.op s)).trans
        congr(restrictedApp $((restrictedMapsEquiv (X i) K L).map_zero) a (K.obj.map g.op s)))
  exact (congr($(f.hom.naturality g.op) s).symm.trans h₁).trans (map_zero (L.obj.map g.op).hom).symm

/-- If the restrictions of a sheaf to the objects of a site, extended by zero, have only finitely
many extensions by `L`, then the sheaf has, provided that finitely many objects cover the site and
the site has products of two objects. -/
theorem finite_ext_of_extendedRestriction [HasExt.{w} (Sheaf J (ModuleCat.{0} R))]
    (h : ∀ X Y : C, ∃ (Z : C) (u : Z ⟶ X) (v : Z ⟶ Y), ∀ (W : C) (f : W ⟶ X) (g : W ⟶ Y),
      ∃! a : W ⟶ Z, a ≫ u = f ∧ a ≫ v = g) {ι : Type} [Finite ι] {X : ι → C}
    (hX : ∀ Y, ∃ T ∈ J Y, ∀ ⦃Z⦄ (f : Z ⟶ Y), T f → ∃ i, Nonempty (Z ⟶ X i))
    {K L : Sheaf J (ModuleCat.{0} R)}
    (hK : ∀ X n, Finite (Ext (((extendedRestriction J R).obj X).obj K) L n)) (n : ℕ) :
    Finite (Ext K L n) :=
  finite_ext_of_functors (extendedRestriction J R).obj X (fun i ↦ fromRestriction J R (X i))
    (fun _ ↦ eq_zero_of_fromRestriction hX)
    (fun i Y ↦
      let ⟨Z, _, _, h⟩ := h Y (X i)
      ⟨Z, nonempty_extendedRestriction_comp h⟩) hK n

end WebsterWilliamson
