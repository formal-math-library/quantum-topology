/-
The maps of homology that no coefficients and the shift of the levels induce.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.ScalarMaps
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Mathlib.Tactic

/-!
# Maps of homology from simple maps of chains

## Main results

* `StatementNotions.inducesOnHomology_levelMap_zero`: the coefficients zero induce zero.
* `StatementNotions.inducesOnHomology_lowerLevel`: the map `U` of chains induces the multiplication
  by `U`.
* `StatementNotions.not_inducesOnHomology_neg`: coefficients that are not negative do not induce the
  negative of the identity.
-/

open scoped Polynomial
open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer
open FarFloer.ContactIndependence.ScalarMaps (inducesOnHomology_smul_id levelMap_eq_smul
  smul_id_injective)

namespace StatementNotions

variable {G G' : Type*} {L : Set ℤ} {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}

/-- The coefficients zero induce the map zero. -/
theorem inducesOnHomology_levelMap_zero :
    InducesOnHomology (cG := c) (cG' := c') (levelMap (fun _ _ _ => 0) L) 0 := by
  rw [show levelMap (fun (_ : G) (_ : G') (_ : ℤ) => (0 : ℤ)) L = 0 from
    Finsupp.lhom_ext fun p r => by simp [levelMap]]
  refine ⟨by simp, by simp, fun v _ => ⟨by simp [stableCycles],
    ((Submodule.Quotient.mk_eq_zero _).2 ?_).symm⟩⟩
  simp [Submodule.submoduleOf]

/-- The map `U` of chains induces the multiplication by `U` where it commutes with the
differential. -/
theorem inducesOnHomology_lowerLevel (h : Commute (lowerLevel ℤ G L) (levelDifferential c L)) :
    InducesOnHomology (cG := c) (cG' := c) (lowerLevel ℤ G L)
      ((Polynomial.X : ℤ[X]) • LinearMap.id) := by
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (cG := c) (cG' := c) (f := lowerLevel ℤ G L) h rfl
  obtain rfl : m = (Polynomial.X : ℤ[X]) • LinearMap.id := LinearMap.ext fun a => by
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective b
    obtain ⟨hfv, e⟩ := hm.2.2 v hb
    exact e.trans (congrArg Submodule.Quotient.mk (Subtype.ext (Module.AEval'.X_smul_of _ _).symm))
  exact hm

/-- With one generator and no differential, coefficients that are not negative do not induce the
negative of the identity. -/
theorem not_inducesOnHomology_neg {G : Type*} [Subsingleton G] {d c : G → G → ℤ → ℤ}
    (hd : levelDifferential d Flavour.hat.levels = 0) (x : G) (hc : 0 ≤ c x x 0) :
    ¬ InducesOnHomology (cG := d) (cG' := d) (levelMap c Flavour.hat.levels) (-LinearMap.id) := by
  intro h
  have hk : levelMap c Flavour.hat.levels = c x x 0 • LinearMap.id := by
    rw [← levelMap_eq_smul (c := fun _ _ n => if n = 0 then c x x 0 else 0) _ _ fun _ _ _ => rfl]
    refine Finsupp.lhom_ext fun ⟨y, i, hi⟩ r => ?_
    simp only [levelMap, Finsupp.linearCombination_single]
    refine congrArg (r • ·) (finsum_congr fun ⟨z, j, hj⟩ => ?_)
    obtain rfl : i = 0 := hi
    obtain rfl : j = 0 := hj
    rw [Subsingleton.elim y x, Subsingleton.elim z x]
    simp
  rw [← neg_one_smul ℤ, hk] at h
  have := smul_id_injective hd (x, ⟨0, rfl⟩) (h.unique (inducesOnHomology_smul_id _))
  omega

end StatementNotions
