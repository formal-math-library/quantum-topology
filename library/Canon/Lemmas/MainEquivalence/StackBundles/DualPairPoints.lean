import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.MainEquivalence.SmoothElements
import Canon.MainEquivalence.StackBundle
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Points with dual pairs

A functor with smooth elements on a prestack in groupoids that is not empty over fields has elements
smooth locally.  The dual pairs of a vector bundle are such a functor if the rank is positive, and
are empty if it is zero.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasSmoothElements.exists_smooth`
* `LanglandsStatement.StackBundle.nonempty_dualPairs`: bundles of positive rank.
* `LanglandsStatement.StackBundle.isEmpty_dualPairs`: bundles of rank zero.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- **Functors with smooth elements that are not empty over fields** have elements smooth
locally. -/
theorem DerivedGeometry.ClassicalPrestack.HasSmoothElements.exists_smooth {F : X.obj ⥤ Type u}
    (hF : HasSmoothElements F) (h : ∀ y, IsField (X.p.obj y) → Nonempty (F.obj y)) (x : X.obj)
    (p : PrimeSpectrum (X.p.obj x)) : ∃ (y : X.obj) (m : x ⟶ y),
      (∃ z, Nonempty ((elementsProj X F).obj z ⟶ y)) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) := by
  obtain ⟨b, m, e, hm, hu⟩ := hF x
  obtain ⟨y, f, i, hf⟩ := X.exists_lift_iso x
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj x) p.asIdeal.ResidueField))
  have hy : IsField (X.p.obj y) :=
    (CommAlgCat.algEquivOfIso i).symm.toMulEquiv.isField (Field.toIsField _)
  obtain ⟨q⟩ := h y hy
  obtain ⟨g, ⟨hg, -⟩, -⟩ := hu f q
  have := hy.isDomain
  refine ⟨b, m, ⟨⟨b, e⟩, ⟨𝟙 b⟩⟩, hm, PrimeSpectrum.comap (X.p.map g).hom.toRingHom ⊥,
    PrimeSpectrum.ext (Ideal.ext fun a => ?_)⟩
  have ha : (X.p.map g).hom ((X.p.map m).hom a) =
      CommAlgCat.algEquivOfIso i (algebraMap _ p.asIdeal.ResidueField a) := by
    subst hg
    rw [X.p.map_comp] at hf
    exact congrArg (fun t => t.hom a) hf
  change (X.p.map g).hom ((X.p.map m).hom a) = 0 ↔ _
  rw [ha, map_eq_zero_iff _ (CommAlgCat.algEquivOfIso i).injective,
    Ideal.algebraMap_residueField_eq_zero]

namespace LanglandsStatement.StackBundle

/-- **Vector bundles of positive rank have dual pairs** over fields. -/
theorem nonempty_dualPairs {r : ℕ} (V : StackBundle X (r + 1)) {y : X.obj}
    (hy : IsField (X.p.obj y)) : Nonempty (V.dualPairs.obj y) := by
  let _ := hy.toField
  have : Nontrivial (V.module y) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨q⟩ : Nonempty (PrimeSpectrum (X.p.obj y)) := inferInstance
    have := V.rankAtStalk_eq y q
    simp [Module.rankAtStalk_eq_zero_of_subsingleton] at this
  obtain ⟨v, hv⟩ := exists_ne (0 : V.module y)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Module.Dual (X.p.obj y) (V.module y), ξ v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff (X.p.obj y) v).1 h)
  obtain ⟨c, hc⟩ := hy.mul_inv_cancel hξ
  exact ⟨⟨(v, c • ξ), (mul_comm _ _).trans hc⟩⟩

/-- Vector bundles of rank zero have dual pairs over the zero algebra only. -/
theorem isEmpty_dualPairs (V : StackBundle X 0) (a : X.obj) (_ : Nontrivial (X.p.obj a)) :
    IsEmpty (V.dualPairs.obj a) := ⟨fun p => by
  have : Subsingleton (V.module a) :=
    Module.rankAtStalk_eq_zero_iff_subsingleton.1 (funext (V.rankAtStalk_eq a))
  exact zero_ne_one ((map_zero p.1.2).symm.trans
    ((congrArg p.1.2 (Subsingleton.elim 0 p.1.1)).trans p.2))⟩

end LanglandsStatement.StackBundle
