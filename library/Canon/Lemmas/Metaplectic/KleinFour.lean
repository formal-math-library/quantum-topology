/-
The fusion rules `Metaplectic.fusionCoeff N` for `N = 1`: the Klein four-group.
-/
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Canon.Lemmas.TensorCat.VecG.FusionRules
import Canon.Metaplectic.FusionRules

/-!
# The rules `Metaplectic.fusionCoeff N` for `N = 1`

For `N = 1`, outside the range `N > 1` odd of the sources, there is no label `Y i`
and the rules `Metaplectic.fusionCoeff N` are the multiplication table of the Klein
four-group.  So graded vector spaces over a Klein four-group realise them, for every cocycle.

* `Metaplectic.fusionCoeff_one_eq`: the rules as a multiplication table.
* `Metaplectic.exists_hasFusionRules_vecG`: the realisation by `TensorCat.VecG k ω`.
-/

universe u v

namespace Metaplectic

open Label groupCohomology TensorCat

/-- The element of `ℤ/2 × ℤ/2` attached to a label: `(0, 0)` for `one`, `(1, 1)` for `Z`,
`(1, 0)` for `X 0` and `(0, 1)` for `X 1`; the labels `Y i`, of which there are none for
`N = 1`, go to `(0, 0)`. -/
def kleinFour (N : ℕ) {hN : Odd N} : Label N hN → Multiplicative (ZMod 2 × ZMod 2)
  | .one => Multiplicative.ofAdd (0, 0)
  | .Z => Multiplicative.ofAdd (1, 1)
  | .Y _ _ => Multiplicative.ofAdd (0, 0)
  | .X a => if a = 0 then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1)

theorem kleinFour_bijective : Function.Bijective (kleinFour 1 (hN := odd_one)) := by decide

/-- For `N = 1` the rules are the multiplication table of the Klein four-group. -/
theorem fusionCoeff_one_eq (a b c : Label 1 odd_one) :
    fusionCoeff 1 a b c = if kleinFour 1 a * kleinFour 1 b = kleinFour 1 c then 1 else 0 := by
  revert a b c; decide

/-- For `N = 1` the rules `fusionCoeff N` are realised by the one-dimensional
objects of the category of vector spaces graded by a Klein four-group, for every cocycle. -/
theorem exists_hasFusionRules_vecG {k : Type u} [Field k]
    {G : Type v} [Group G] [IsKleinFour G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    ∃ L : Label 1 odd_one → TensorCat.VecG k ω,
      TensorCat.RealisesFusionRules k (fusionCoeff 1) L := by
  classical
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := Multiplicative (ZMod 2 × ZMod 2)) (G₂ := G)
  have h := TensorCat.VecG.hasFusionRules_single (k := k) (ω := ω)
    ((Equiv.ofBijective _ kleinFour_bijective).trans e.toEquiv) (map_one e)
  have hrule : (fun a b c : Label 1 odd_one =>
      if ((Equiv.ofBijective _ kleinFour_bijective).trans e.toEquiv) a *
          ((Equiv.ofBijective _ kleinFour_bijective).trans e.toEquiv) b =
        ((Equiv.ofBijective _ kleinFour_bijective).trans e.toEquiv) c then 1 else 0) =
      fusionCoeff 1 := by
    funext a b c
    rw [fusionCoeff_one_eq]
    refine if_congr ?_ rfl rfl
    show e (kleinFour 1 a) * e (kleinFour 1 b) = e (kleinFour 1 c) ↔ _
    rw [← map_mul, e.injective.eq_iff]
  rw [hrule] at h
  exact ⟨_, h⟩

end Metaplectic
