/-
The class of a section tests base change of forgetting along forgetting.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.PsiComparison
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Orbifold

/-!
# The section as a class with unit push-forward

The class of the section at an old point pushes forward to one.  Pulled back by forgetting the
point before the last it is the class of the section above up to a class supported over the
section, and the push-forward of the latter is a scalar vanishing off the section, so zero.

## Main results

* `exists_forget_forgetPenultimate_value_succ`: the test class with at least one point.
-/

open AlgebraicTopology DirectSum Set Topology Function
open StableMappingClass.Moduli ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g m : ℕ}

/-- **The class of a section as test class.** -/
theorem exists_forget_forgetPenultimate_value_succ (hM : M.IsDeligneMumford)
    (h : 2 < 2 * g + (m + 1)) (h' : 2 < 2 * g + (m + 1 + 1)) :
    ∃ (c : ℂ) (e : singularCohomologyB ℂ (M.space g (m + 1 + 1)) ℂ 2), c ≠ 0 ∧
      IsPushforward (M.forget h) (M.integral g (m + 1 + 1)) (M.integral g (m + 1))
        (ComplexCohomology.of 2 e) (c • 1) ∧
      IsPushforward (M.forget h') (M.integral g (m + 1 + 2)) (M.integral g (m + 1 + 1))
        (ComplexCohomology.pullback (forgetPenultimate M h') (ComplexCohomology.of 2 e))
        (c • 1) := by
  classical
  obtain ⟨e', -, hf, hsec, -⟩ := exists_moduliHomeomorph_forget hM
  obtain ⟨B, -⟩ := exists_threePointedSphere
  set pt : M.space 0 3 := (e' 0 3).symm (.mk B)
  obtain ⟨D, hD, -⟩ := exists_sectionClass hM h 0 pt
  obtain ⟨D', hD', -⟩ := exists_sectionClass hM h' (0 : Fin (m + 1)).castSucc pt
  obtain ⟨u, hu, hrel⟩ := exists_difference_supported hM h 0 pt hD hD'
  obtain ⟨μ, hμ⟩ := exists_isPushforward_forget_smul_one hM h' (Submodule.Quotient.mk u)
  have h1 := isPushforward_forget_sectionClass hM h 0 pt hD
  obtain ⟨T, rfl, -⟩ := exists_supported_sectionClass hM h 0 pt hD
  refine ⟨1, _, one_ne_zero, by rwa [one_smul], ?_⟩
  suffices hμ0 : μ = 0 by
    have h2 := IsPushforward.add (isPushforward_forget_sectionClass hM h' _ pt hD') hμ
    rw [hμ0, zero_smul, add_zero, hu, add_sub_cancel] at h2
    rwa [one_smul]
  obtain ⟨_, _, w, ch, hY, hint⟩ := exists_isOrbifoldAtlas_space hM h' (by omega)
  have := compactSpace_space hM g (m + 1)
  have : T2Space (M.space g (m + 2)) :=
    have := t2Space g (m + 2)
    (e' g (m + 2)).symm.t2Space
  set s := sectionMap M (g := g) (0 : Fin (m + 1)) pt
  -- a smooth curve is off the section
  obtain ⟨_, C, hC, rfl⟩ : ({x : StableNodalCurve.Moduli g (m + 2) |
      ∃ C, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x}).Nonempty :=
    have : Nonempty (StableNodalCurve.Moduli g (m + 2)) :=
      ⟨e' g (m + 2) (s (Classical.choice
        (connectedSpace_space hM h).toNonempty))⟩
    (dense_smooth exists_modelFamily).nonempty
  have hy : (e' g (m + 2)).symm (.mk C) ∉ range s := fun ⟨a, ha⟩ =>
    nodes_ne_zero_of_mk_eq_moduliSection
      (((e' g (m + 2)).symm_apply_eq).1 ha.symm |>.trans (hsec g m 0 pt a)) hC
  have hres : ComplexCohomology.pullback
      ((ContinuousMap.id _).restrict (M.forget h' ⁻¹' (range s)ᶜ))
      (ComplexCohomology.of 2 (Submodule.Quotient.mk u)) = 0 :=
    StableMappingClass.Moduli.pullback_of_mk_eq_zero hrel.1
      fun x => ⟨mem_univ _, fun hx => x.2 hx.2⟩
  have h0 := hY.pullback_restrict_isPushforward (by omega)
    (isCompact_range s.continuous).isClosed.isOpen_compl hres (hint ▸ hμ)
  rw [map_smul, map_one, smul_eq_zero] at h0
  refine h0.resolve_right fun h0 => one_ne_zero (α := ℂ) ?_
  rw [← valueAt_unit (⟨_, hy⟩ : ((range s)ᶜ : Set _)), h0, map_zero]

end StableMappingClass.Recon
