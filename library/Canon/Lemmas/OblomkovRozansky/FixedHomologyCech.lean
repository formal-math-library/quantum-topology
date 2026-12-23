import Canon.Lemmas.OblomkovRozansky.CechProduct
import Canon.Lemmas.OblomkovRozansky.CechResolutionMap
import Canon.Lemmas.OblomkovRozansky.FixedHomology

/-!
# The fixed elements of a Čech resolution compute its hypercohomology

The homology of the elements that `B` fixes of the Čech resolution is the hypercohomology, so
quasi-isomorphisms on the stable locus act bijectively on it.  As the map from the resolution to its
own resolution and the resolution of the map to the resolution have one retraction, the fixed
elements of a Čech resolution have the homology of those of its own resolution.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky.PeriodicComplex

variable {n : ℕ} {P Q : PeriodicComplex n} {q t : ℤ} {ε : ZMod 2}

/-- The identification of the homology of the fixed elements of the Čech resolution with the
hypercohomology is natural. -/
theorem fixedHomologyCech_cechMap (f : P ⟶ Q) (c : P.cechResolution.FixedHomology q t ε) :
    Q.ofQuotientHypercohomology q t ε
        (Q.fixedHomologyCech q t ε (fixedHomologyMap q t ε (cechMap f) c)) =
      hypercohomologyMap f q t ε
        (P.ofQuotientHypercohomology q t ε (P.fixedHomologyCech q t ε c)) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun J => funext fun T => ?_))
  show Q.ofQuotient ((cechMap f).linear x.1).1 J T =
    cochainMap f (P.ofQuotient (x.1 : P.cechResolution.carrier).1) J T
  rw [cochainMap_apply, ofQuotient_apply, ofQuotient_apply]
  by_cases hT : T = ∅
  · rw [hT, Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hT, Pi.single_eq_of_ne hT, map_zero]

/-- A quasi-isomorphism on the stable locus is bijective on the homology of the fixed elements of
the Čech resolutions. -/
theorem bijective_fixedHomologyMap_cechMap {f : P ⟶ Q} (hf : stableQuasiIsos n f) :
    Function.Bijective (fixedHomologyMap q t ε (cechMap f)) := by
  have he : ∀ R : PeriodicComplex n, Function.Bijective
      (R.ofQuotientHypercohomology q t ε ∘ R.fixedHomologyCech q t ε) := fun R =>
    bijective_ofQuotientHypercohomology.comp bijective_fixedHomologyCech
  refine ((he Q).of_comp_iff' _).1 ?_
  rw [show _ ∘ fixedHomologyMap q t ε (cechMap f) = _ from funext (fixedHomologyCech_cechMap f)]
  exact (bijective_hypercohomologyMap hf q t ε).comp (he P)

variable (P) in
/-- **The fixed elements of a Čech resolution compute its hypercohomology**: the map to its own
resolution is bijective on the homology of the fixed elements. -/
theorem bijective_fixedHomologyMap_toCech :
    Function.Bijective (fixedHomologyMap q t ε P.cechResolution.toCech) := by
  have h : ∀ s : P.cechResolution ⟶ P.cechResolution.cechResolution,
      s ≫ P.cechRetraction = 𝟙 _ →
        fixedHomologyMap q t ε P.cechRetraction ∘ fixedHomologyMap q t ε s = id := fun s hs => by
    rw [← LinearMap.coe_comp, ← fixedHomologyMap_comp, hs, fixedHomologyMap_id, LinearMap.id_coe]
  have hr : Function.Bijective (fixedHomologyMap q t ε P.cechRetraction) := by
    rw [← (bijective_fixedHomologyMap_cechMap P.stableQuasiIsos_toCech).of_comp_iff, h _ <|
      Hom.ext (LinearMap.ext fun x => cechRetraction_localHom P fun I => rfl)]
    exact Function.bijective_id
  rw [← hr.of_comp_iff', h _ P.toCech_cechRetraction]
  exact Function.bijective_id

end OblomkovRozansky.PeriodicComplex
