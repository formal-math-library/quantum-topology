import Canon.Lemmas.QuantumGroup.LusztigRep.Grading

/-!
# The category `Rep_q(G)` and the restricted quantum group

The objects of `QuantumGroup.LusztigRep` are graded modules over the restricted quantum group
`QuantumGroup.RestrictedUq`. Over a field, if the parameter is not a root of unity, then the
morphisms are all the maps of its modules: `SharedLemmasB.mem_homSubmodule_iff`.
-/

open QuantumGroup

universe u

namespace SharedLemmasB

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

/-- **The morphisms of `Rep_q(G)`** are the maps of modules over the restricted quantum group, if
`q` is not a root of unity. -/
theorem mem_homSubmodule_iff (hq : ¬ IsOfFinOrder q) (V W : LusztigRep G k q)
    (f : V.V →ₗ[k] W.V) :
    f ∈ V.homSubmodule W ↔ ∀ a, f ∘ₗ V.ρ a = W.ρ a ∘ₗ f := by
  refine ⟨fun hf => hf.1, fun hf => ⟨hf, fun x v hv => ?_⟩⟩
  have hK (μ : Λ →+ ℤ) : W.ρ (RestrictedUq.K _ k q μ) (f v) = ((q ^ μ x : kˣ) : k) • f v := by
    rw [← map_smul, ← V.K_apply μ x v hv]
    exact (LinearMap.congr_fun (hf _) v).symm
  have hzero {y : Λ} (hy : y ≠ x) : W.proj y (f v) = 0 := by
    obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero ℤ (sub_ne_zero.2 hy)
    have h := LinearMap.congr_fun (W.linearMap_ext (f := W.proj y ∘ₗ W.ρ
      (RestrictedUq.K _ k q μ.toAddMonoidHom)) (g := ((q ^ μ y : kˣ) : k) • W.proj y)
      fun z w hw => ?_) (f v)
    · rw [LinearMap.comp_apply, hK, map_smul, LinearMap.smul_apply, ← sub_eq_zero, ← sub_smul,
        smul_eq_zero, sub_eq_zero] at h
      refine h.resolve_left fun h => hμ ?_
      rw [map_sub, sub_eq_zero]
      exact (injective_zpow_iff_not_isOfFinOrder.2 hq (Units.ext h)).symm
    · rw [LinearMap.comp_apply, W.K_apply _ z w hw, map_smul, LinearMap.smul_apply]
      obtain rfl | hz := eq_or_ne z y
      · rfl
      · rw [W.proj_of_mem_of_ne hw hz, smul_zero, smul_zero]
  obtain ⟨s, hs, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ (f v)).1
    (W.iSup_weight ▸ Submodule.mem_top)
  have hproj (y : Λ) : W.proj y (f v) = s y := by
    rw [← hsum, Finsupp.sum, map_sum, Finset.sum_eq_single y
      (fun z _ hz => W.proj_of_mem_of_ne (hs z) hz)
      fun h => by rw [Finsupp.notMem_support_iff.1 h, map_zero], W.proj_of_mem (hs y)]
  rw [← hsum, Finsupp.sum_eq_single x (fun y _ hy => by rw [← hproj, hzero hy]) fun _ => rfl]
  exact hs x

end SharedLemmasB
