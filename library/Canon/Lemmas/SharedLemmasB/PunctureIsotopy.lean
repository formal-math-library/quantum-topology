/-
Isotopies of a punctured compact space extend over the punctures.
-/
import Canon.Lemmas.Checks.MarkedSurface.AmbientIsotopy
import Canon.Topology.Isotopy
import Mathlib.Topology.Sets.Opens

/-!
# Isotopies extend over punctures

If finitely many points are removed from a compact, locally connected Hausdorff space, then an
isotopy of what is left that starts at the identity extends to the whole space by fixing the
punctures.  Here this is said with the two forms of an isotopy: a homotopy through homeomorphisms of
the punctured space, and a level-preserving homeomorphism of the cylinder over the whole space.

## Main results

* `SharedLemmasB.PunctureIsotopy.isotopicB_refl_iff`: a homeomorphism of the punctured space is
  isotopic to the identity exactly when it is the end of a level-preserving homeomorphism of the
  cylinder over the whole space that starts at the identity and fixes the punctures.
-/

open Set unitInterval TopologicalSpace Checks.MarkedSurface

namespace SharedLemmasB.PunctureIsotopy

variable {M : Type*} [TopologicalSpace M] {U : Opens M}

/-- **Isotopies extend over punctures.**  If finitely many points are removed from a compact,
locally connected Hausdorff space, then a homeomorphism of what is left is isotopic to the identity
exactly when it is a restriction of the end of a level-preserving homeomorphism of the cylinder over
the whole space that starts at the identity and fixes the removed points. -/
theorem isotopicB_refl_iff [CompactSpace M] [T2Space M] [LocallyConnectedSpace M]
    (hU : (U : Set M)ᶜ.Finite) {h : U ≃ₜ U} :
    (Homeomorph.refl U).IsotopicB h ↔ ∃ (φ : M ≃ₜ M) (F : I × M ≃ₜ I × M),
      (∀ x : U, φ x = h x) ∧ (∀ z, (F z).1 = z.1) ∧ (∀ x, F (0, x) = (0, x)) ∧
      (∀ x, F (1, x) = (1, φ x)) ∧ ∀ t, ∀ x ∉ U, F (t, x) = (t, x) := by
  constructor
  · rintro ⟨K⟩
    have hK : ∀ t, IsHomeomorph fun x => K (t, x) := K.prop'
    let e : U ≃ₜ ↥((U : Set M)ᶜ)ᶜ := Homeomorph.setCongr (compl_compl _).symm
    let g := fun t : I => e.symm.trans ((hK t).homeomorph.trans e)
    have hg : Continuous fun x : I × ↥((U : Set M)ᶜ)ᶜ => g x.1 x.2 :=
      e.continuous.comp (K.continuous.comp (continuous_id.prodMap e.symm.continuous))
    obtain ⟨k, hk, h0, hfix, hkg⟩ := exists_isotopy_of_compl hU hg
      (Homeomorph.ext fun x => (congrArg e (K.apply_zero _)).trans (e.apply_symm_apply x))
    refine ⟨k 1,
      { toFun := fun z => (z.1, k z.1 z.2)
        invFun := fun z => (z.1, (k z.1).symm z.2)
        left_inv := fun z => Prod.ext rfl ((k z.1).symm_apply_apply z.2)
        right_inv := fun z => Prod.ext rfl ((k z.1).apply_symm_apply z.2)
        continuous_toFun := continuous_fst.prodMk hk
        continuous_invFun := continuous_fst.prodMk (continuous_symm_of_locallyConnected hk) },
      fun x => (hkg 1 (e x)).trans ?_, fun _ => rfl, fun x => Prod.ext rfl ?_, fun _ => rfl,
      fun t x hx => Prod.ext rfl (hfix t x hx)⟩
    · exact congrArg Subtype.val (K.apply_one x)
    · exact congrArg (fun f : M ≃ₜ M => f x) h0
  · rintro ⟨φ, F, hφ, hlev, h0, h1, hfix⟩
    have hmem : ∀ (t : I) (x : U), (F (t, (x : M))).2 ∈ U := fun t x => by
      by_contra hx
      have h := hfix t _ hx
      have h' : F (t, (F (t, (x : M))).2) = F (t, (x : M)) :=
        h.trans (Prod.ext (hlev (t, (x : M))).symm rfl)
      exact hx ((congrArg Prod.snd (F.injective h')).symm ▸ x.2)
    have hlev' : ∀ (t : I) (x : M), (t, (F.symm (t, x)).2) = F.symm (t, x) := fun t x =>
      Prod.ext (by rw [← hlev (F.symm (t, x)), F.apply_symm_apply]) rfl
    have hmem' : ∀ (t : I) (x : U), (F.symm (t, (x : M))).2 ∈ U := fun t x => by
      by_contra hx
      have h := hfix t _ hx
      rw [hlev', F.apply_symm_apply] at h
      exact hx ((congrArg Prod.snd h) ▸ x.2)
    let e : ∀ t : I, U ≃ₜ U := fun t =>
      { toFun := fun x => ⟨(F (t, (x : M))).2, hmem t x⟩
        invFun := fun x => ⟨(F.symm (t, (x : M))).2, hmem' t x⟩
        left_inv := fun x => Subtype.ext (by
          show (F.symm (t, (F (t, (x : M))).2)).2 = x
          rw [show (t, (F (t, (x : M))).2) = F (t, (x : M)) from
            Prod.ext (hlev (t, (x : M))).symm rfl, F.symm_apply_apply])
        right_inv := fun x => Subtype.ext (by
          show (F (t, (F.symm (t, (x : M))).2)).2 = x
          rw [hlev', F.apply_symm_apply])
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨{
      toFun := fun z => e z.1 z.2
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_snd.comp (F.continuous.comp ?_)) _
        exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
      map_zero_left := fun x => Subtype.ext (congrArg Prod.snd (h0 x))
      map_one_left := fun x => Subtype.ext ((congrArg Prod.snd (h1 x)).trans (hφ x))
      prop' := fun t => (e t).isHomeomorph }⟩

end SharedLemmasB.PunctureIsotopy
