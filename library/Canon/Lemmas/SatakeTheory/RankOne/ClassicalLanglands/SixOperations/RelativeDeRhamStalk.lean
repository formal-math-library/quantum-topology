import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RelativeDeRhamSheafExt

/-!
# Sections killed by commuting operators, in the stalks of an injective resolution

For commuting sections `a` over `U` of a sheaf of rings, regular on the right near every point,
and a complex `I` of injective sheaves of modules, the germs at a point `x ∈ U` of the sections
killed by the `a` form the common kernel of a `KernelTower` on the stalk of `I`. Homomorphisms
from `R_U / ∑ R_U a_l` into `I` have these as stalks, so for a resolution `I` of `M` they have
cohomology in degree `d` only, the quotient of `M_x` by the images of the `a`, whenever the `a`
are a regular sequence on `M_x`.

## Main results

* `SheafRightQuotient.exists_smul_eq_of_injective`: divisibility in injective sheaves.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace SatakeTheory.RankOne.ClassicalLanglands.SixOperations.SheafRightQuotient

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X}
  {d : ℕ} {a : Fin d → R.obj.obj (op U)}
  (hc : ∀ i i', Commute (a i) (a i')) (hreg : IsLocallyRightRegular R a)

include hreg in
theorem isLocallyRightRegular_resElts {W : Opens X} (hW : W ≤ U) :
    IsLocallyRightRegular R (resElts R a hW) := fun i V hV r hr x hx => by
  have e : ∀ {V : Opens X} (hV : V ≤ W),
      resElts R (resElts R a hW) hV = resElts R a (hV.trans hW) :=
    fun hV => funext fun l => resRing_resRing R hW hV (a l)
  rw [e hV] at hr
  obtain ⟨V', h, hxV', h'⟩ := hreg i (hV.trans hW) r hr x hx
  refine ⟨V', h, hxV', ?_⟩
  rwa [e]

include hc hreg in
/-- In an injective sheaf a section killed by the first operators is a multiple by the next one of
such a section. -/
theorem exists_smul_eq_of_injective (I : SheafOfModules.{u} R) [Injective I] (i : Fin d)
    {W : Opens X} (hW : W ≤ U) (s : I.val.obj (op W))
    (hs : ∀ l : Fin d, l < i → resElts R a hW l • s = 0) :
    ∃ t : I.val.obj (op W), resElts R a hW i • t = s ∧
      ∀ l : Fin d, l < i → resElts R a hW l • t = 0 := by
  have hc' := commute_resElts R a hc hW
  have hreg' := isLocallyRightRegular_resElts R hreg hW
  let T := tower R hc' hreg'
  let ev := towerSections R hc' hreg' I
  obtain ⟨f, rfl⟩ := ev.surjective s
  have key : ∀ l, T.endo l 0 ≫ f = 0 ↔ resElts R a hW l • ev f = 0 := fun l => by
    rw [← towerSections_endo R hc' hreg', AddEquiv.map_eq_zero_iff]
  obtain ⟨g, hg⟩ := (T.exists_fromZero_comp_iff f i i.2.le).2 fun l hl => (key l).2 (hs l hl)
  have : Mono (T.endo i i) := (T.shortExact i).mono_f
  refine ⟨ev (T.fromZero i ≫ Injective.factorThru g (T.endo i i)), ?_, fun l hl => ?_⟩
  · refine (towerSections_endo R hc' hreg' I i _).symm.trans (congrArg ev ?_)
    rw [← Category.assoc, T.endo_fromZero, Category.assoc, Injective.comp_factorThru, hg]
  · refine (towerSections_endo R hc' hreg' I l _).symm.trans ?_
    rw [(T.exists_fromZero_comp_iff _ i i.2.le).1 ⟨_, rfl⟩ l hl, map_zero]

end SatakeTheory.RankOne.ClassicalLanglands.SixOperations.SheafRightQuotient

end
