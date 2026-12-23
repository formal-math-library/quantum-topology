import Canon.Lemmas.CategoryTheory.LocalizedCorepresented
import Canon.Lemmas.OblomkovRozansky.CechHom
import Canon.Lemmas.OblomkovRozansky.CechProduct
import Canon.Lemmas.OblomkovRozansky.CechResolutionMap
import Canon.Lemmas.OblomkovRozansky.GlobalSections

/-!
# Hypercohomology as maps in the derived category

The hypercohomology of a periodic complex on the free flag Hilbert scheme, defined by Čech and
Chevalley–Eilenberg cochains, is the derived functor of the global sections: its elements of degree
`q^q t^t` and parity `ε` are the maps in the derived category from the structure sheaf with the
shifted degree, naturally in the complex.

## Main definitions

* `OblomkovRozansky.PeriodicComplex.toDerived`: the map in the derived category of a class.

## Main results

* `OblomkovRozansky.PeriodicComplex.bijective_toDerived`
* `OblomkovRozansky.PeriodicComplex.exists_hypercohomology_equiv`
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

variable {n : ℕ} {P P' : PeriodicComplex n} {q t : ℤ} {ε : ZMod 2}

/-- The class in the hypercohomology of a map from the structure sheaf to the Čech complex. -/
def hyperClass (g : twistedUnit n q t ε ⟶ P.cechResolution) : P.Hypercohomology q t ε :=
  P.ofQuotientHypercohomology q t ε (cechClass g)

theorem surjective_hyperClass :
    Function.Surjective (hyperClass (P := P) (q := q) (t := t) (ε := ε)) :=
  bijective_ofQuotientHypercohomology.2.comp surjective_cechClass

theorem hyperClass_eq_iff {g g' : twistedUnit n q t ε ⟶ P.cechResolution} :
    hyperClass g = hyperClass g' ↔ cechClass g = cechClass g' :=
  bijective_ofQuotientHypercohomology.1.eq_iff

theorem hyperClass_comp_cechMap (g : twistedUnit n q t ε ⟶ P.cechResolution) (f : P ⟶ P') :
    hyperClass (g ≫ cechMap f) = hypercohomologyMap f q t ε (hyperClass g) := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun J => funext fun T => ?_))
  change P'.ofQuotient ((cechMap f).linear (g.linear (unitElement n q t ε))).1 J T =
    cochainMap f (P.ofQuotient (g.linear (unitElement n q t ε)).1) J T
  rw [cochainMap_apply, ofQuotient_apply, ofQuotient_apply]
  by_cases hT : T = ∅
  · rw [hT, Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hT, Pi.single_eq_of_ne hT, map_zero]

/-- Maps whose images in the Čech complex of the Čech complex have the same class have the same
class. -/
theorem hyperClass_eq_of_toCech {g g' : twistedUnit n q t ε ⟶ P.cechResolution}
    (h : hyperClass (g ≫ P.cechResolution.toCech) = hyperClass (g' ≫ P.cechResolution.toCech)) :
    hyperClass g = hyperClass g' := by
  obtain ⟨y, hy, hd⟩ := cechClass_eq_iff.1 (hyperClass_eq_iff.1 h)
  refine hyperClass_eq_iff.2 (cechClass_eq_iff.2
    ⟨P.cechRetraction.linear y, ⟨?_, fun h => ?_⟩, ?_⟩)
  · rw [← P.cechRetraction.map_sign, hy.1, LinearMap.map_smul_of_tower]
  · rw [← P.cechRetraction.map_rep, hy.2, LinearMap.map_smul_of_tower]
  · have hp : ∀ x, P.cechRetraction.linear (P.cechResolution.toCech.linear x) = x := fun x =>
      LinearMap.congr_fun (congrArg Hom.linear P.toCech_cechRetraction) x
    rw [← P.cechRetraction.map_differential, ← hd, map_sub]
    exact (congrArg₂ (· - ·) (hp _) (hp _)).symm

/-- The quasi-isomorphism to the Čech complex is an isomorphism in the derived category. -/
instance isIso_Q_map_toCech : IsIso ((stableQuasiIsos n).Q.map P.toCech) :=
  (stableQuasiIsos n).Q_inverts _ P.stableQuasiIsos_toCech

/-- The map in the derived category of a class: a map from the structure sheaf to the Čech complex
with this class, followed by the inverse of the quasi-isomorphism to the Čech complex. -/
def toDerived (c : P.Hypercohomology q t ε) :
    (stableQuasiIsos n).Q.obj (twistedUnit n q t ε) ⟶ (stableQuasiIsos n).Q.obj P :=
  (stableQuasiIsos n).Q.map (Function.surjInv surjective_hyperClass c) ≫
    inv ((stableQuasiIsos n).Q.map P.toCech)

theorem toDerived_hyperClass (g : twistedUnit n q t ε ⟶ P.cechResolution) :
    toDerived (hyperClass g) ≫ (stableQuasiIsos n).Q.map P.toCech =
      (stableQuasiIsos n).Q.map g := by
  rw [toDerived, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact Q_map_eq_of_cechClass_eq (hyperClass_eq_iff.1 (Function.surjInv_eq surjective_hyperClass _))

/-- The map of a class is natural in the complex. -/
theorem toDerived_map (f : P ⟶ P') (c : P.Hypercohomology q t ε) :
    toDerived (hypercohomologyMap f q t ε c) = toDerived c ≫ (stableQuasiIsos n).Q.map f := by
  obtain ⟨g, rfl⟩ := surjective_hyperClass c
  rw [← cancel_mono ((stableQuasiIsos n).Q.map P'.toCech), ← hyperClass_comp_cechMap,
    toDerived_hyperClass, Category.assoc, ← Functor.map_comp, toCech_naturality,
    Functor.map_comp, Functor.map_comp, ← Category.assoc, toDerived_hyperClass]

/-- **Hypercohomology is the derived functor of the global sections**: every map in the derived
category from the structure sheaf comes from exactly one class. -/
theorem bijective_toDerived (P : PeriodicComplex n) :
    Function.Bijective (toDerived : P.Hypercohomology q t ε → _) := by
  have hW := isInvertedBy_hypercohomologyFunctor (n := n) q t ε
  refine ⟨fun c c' h => ?_, Localization.surjective_of_natural (hW.of_comp _ _ (forget _))
    toDerived_map (e := hyperClass (twistedUnit n q t ε).toCech) ?_ P⟩
  · obtain ⟨g, rfl⟩ := surjective_hyperClass c
    obtain ⟨g', rfl⟩ := surjective_hyperClass c'
    have hg := congrArg (· ≫ (stableQuasiIsos n).Q.map P.toCech) h
    simp only [toDerived_hyperClass] at hg
    refine hyperClass_eq_of_toCech ?_
    rw [toCech_naturality, toCech_naturality, hyperClass_comp_cechMap, hyperClass_comp_cechMap]
    exact ConcreteCategory.congr_hom (Localization.map_eq_of_map_eq hW hg)
      (hyperClass (twistedUnit n q t ε).toCech)
  · rw [← cancel_mono ((stableQuasiIsos n).Q.map (twistedUnit n q t ε).toCech),
      toDerived_hyperClass, Category.id_comp]

/-- **Hypercohomology is the derived functor of the global sections**, naturally in the complex. -/
theorem exists_hypercohomology_equiv (n : ℕ) (q t : ℤ) (ε : ZMod 2) :
    ∃ Φ : ∀ P : PeriodicComplex n, P.Hypercohomology q t ε ≃
        ((stableQuasiIsos n).Q.obj (twistedUnit n q t ε) ⟶ (stableQuasiIsos n).Q.obj P),
      ∀ {P P' : PeriodicComplex n} (f : P ⟶ P') c,
        Φ P' (hypercohomologyMap f q t ε c) = Φ P c ≫ (stableQuasiIsos n).Q.map f :=
  ⟨fun P => Equiv.ofBijective _ P.bijective_toDerived, toDerived_map⟩

end OblomkovRozansky.PeriodicComplex
