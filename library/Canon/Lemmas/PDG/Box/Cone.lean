import Canon.Lemmas.PDG.Box.Functor

/-!
# Bijective morphisms of p-DG modules

A bijective morphism of p-DG modules is an isomorphism (`PDG.Mod.isIso_of_bijective`).
-/

noncomputable section

open CategoryTheory Finset

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ}

namespace Mod

/-- A bijective morphism is an isomorphism: its inverse has degree zero. -/
theorem isIso_of_bijective {M N : Mod A} (f : M ⟶ N) (hf : Function.Bijective f.toLinearMap) :
    IsIso f := by
  let e := LinearEquiv.ofBijective f.toLinearMap hf
  have he : ∀ n, f.toLinearMap (e.symm n) = n := e.apply_symm_apply
  refine ⟨⟨e.symm.toLinearMap, fun i n hn => ?_, fun n => hf.1 ?_⟩, ?_, ?_⟩
  · obtain ⟨-, hMt⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      M.isInternal
    obtain ⟨hNi, -⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      N.isInternal
    have hx : e.symm n ∈ M.grading i ⊔ ⨆ (j) (_ : j ≠ i), M.grading j := by
      rw [← iSup_split_single M.grading i, hMt]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
    have hle : (⨆ (j) (_ : j ≠ i), M.grading j) ≤
        (⨆ (j) (_ : j ≠ i), N.grading j).comap (Hom.base f) :=
      iSup₂_le fun j hj m hm =>
        le_iSup₂ (f := fun j (_ : j ≠ i) => N.grading j) j hj (f.map_mem j m hm)
    have hfb : f.toLinearMap b = n - f.toLinearMap a := by
      rw [eq_sub_iff_add_eq', ← map_add, hab, he]
    have hb0 : f.toLinearMap b = 0 :=
      Submodule.disjoint_def.1 (hNi i) _ (hfb ▸ sub_mem hn (f.map_mem i a ha)) (hle hb)
    rw [hf.1 (hb0.trans (map_zero f.toLinearMap).symm), add_zero] at hab
    exact hab ▸ ha
  · exact (he _).trans ((f.map_d _).trans (congrArg N.d (he n))).symm
  · exact hom_ext e.symm_apply_apply
  · exact hom_ext he

end Mod

end PDG
