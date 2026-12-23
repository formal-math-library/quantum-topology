/-
The annihilator of a highest weight vector in a module of type one.
-/
import Canon.Lemmas.QuantumGroup.TypeOneRibbon
import Canon.Lemmas.QuantumGroup.TypeOneSimple

/-!
# The annihilator of a highest weight vector

Two highest weight vectors of the same weight in modules of type one of a quantum group have the
same annihilator.

## Main results

* `Uq.apply_eq_zero_of_highest`: the annihilator of one is in that of the other.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ]
  {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} {χ : Λ → Λ → kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W]
  [Module k W] [FiniteDimensional k W] {π : Uq k q R →ₐ[k] Module.End k V}
  {σ : Uq k q R →ₐ[k] Module.End k W}

/-- **What kills a highest weight vector** in a module of type one kills every highest weight vector
of the same weight in such a module. -/
theorem apply_eq_zero_of_highest (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hχ : IsTorusForm q R χ) {μ : Λ} (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ))
    (hπ : IsTypeOne χ π) (hσ : IsTypeOne χ σ) {x : Λ} {v : V} (hv : v ∈ torusWeightSpace χ π x)
    (hv0 : v ≠ 0) (hEv : ∀ i, π (E k q R i) v = 0) {w : W} (hw : w ∈ torusWeightSpace χ σ x)
    (hEw : ∀ i, σ (E k q R i) w = 0) {u : Uq k q R} (hu : π u v = 0) : σ u w = 0 := by
  let ρ := Hopf.prodRep π σ
  have hρ : IsTypeOne χ ρ := hπ.prod hσ
  have hvw : (v, w) ∈ torusWeightSpace χ ρ x := mem_torusWeightSpace.2 fun ν => by
    change (π _ v, σ _ w) = _
    rw [K_apply_of_mem hv, K_apply_of_mem hw, Prod.smul_mk]
  have hEvw : ∀ i, ρ (E k q R i) (v, w) = 0 := fun i => Prod.ext (hEv i) (hEw i)
  set S := wordSpan ρ (F k q R) {(v, w)}
  have hS : ∀ u, ∀ a ∈ S, ρ u a ∈ S := mapsTo_wordSpan_F fun a ha => ⟨x, by
    rw [Set.mem_singleton_iff.1 ha]
    exact ⟨hvw, hEvw⟩⟩
  -- the part of the submodule in `W` is zero, as it has no highest weight vector
  have h0 : S.comap (LinearMap.inr k V W) = ⊥ := by
    by_contra h0
    obtain ⟨y, b, hb, hby, hb0, hEb⟩ := exists_highest hχ hσ hC hq
      (p := S.comap (LinearMap.inr k V W)) (fun u b hb => by
        have := hS u _ hb
        change (π u 0, σ u b) ∈ S at this
        rwa [map_zero] at this) h0
    have hb' : ((0 : V), b) ∈ torusWeightSpace χ ρ y := mem_torusWeightSpace.2 fun ν => by
      change (π _ 0, σ _ b) = _
      rw [map_zero, K_apply_of_mem hby, Prod.smul_mk, smul_zero]
    have hEb' : ∀ i, ρ (E k q R i) ((0 : V), b) = 0 := fun i =>
      Prod.ext (map_zero (π (E k q R i))) (hEb i)
    have hb0' : ((0 : V), b) ≠ 0 := fun e => hb0 (congrArg Prod.snd e)
    -- its weight is below `x`
    obtain ⟨l, hl⟩ : ∃ l : List I, x + (l.map fun i => -R.root i).sum = y := by
      by_contra hne
      push Not at hne
      have hle : S ≤ ⨆ z, ⨆ (_ : z ≠ y), torusWeightSpace χ ρ z := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨l, _, rfl, rfl⟩
        exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (hne l)
          (prod_map_mem_torusWeightSpace (fun i z v hv => by
            simpa [← sub_eq_add_neg] using F_mem_torusWeightSpace hχ i hv) l hvw))
      exact hb0' (Submodule.disjoint_def.1 (iSupIndep_torusWeightSpace hχ y) _ hb' (hle hb))
    have hxl : x = y + (l.map R.root).sum := by
      have e := map_list_sum (negAddMonoidHom (α := Λ)) (l.map R.root)
      rw [List.map_map] at e
      exact eq_add_of_sub_eq ((sub_eq_add_neg _ _).trans ((congrArg (x + ·) e).trans hl))
    by_cases hl0 : l = []
    · subst hl0
      have hyx : y = x := by simpa using hl.symm
      subst hyx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (mem_span_of_mem_wordSpan hχ hq (μ := μ)
        (fun i => by rw [hμ]; have := C.d_pos i; omega) hvw hb' hb)
      obtain ⟨hc₁, hc₂⟩ := Prod.ext_iff.1 hc
      exact hb0 (by simpa [(smul_eq_zero.1 hc₁).resolve_right hv0] using hc₂.symm)
    · -- the ribbon element tells the two weights apart
      have hS' : S ≤ Module.End.eigenspace (ribbonOp hχ μ hρ) (ribbonVal χ μ x : k) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨l, _, rfl, rfl⟩
        exact Module.End.mem_eigenspace_iff.2
          (ribbonOp_map_apply_of_highest hC hq hχ hμ hρ hvw hEvw _)
      have e := (Module.End.mem_eigenspace_iff.1 (hS' hb)).symm.trans
        (ribbonOp_apply_of_highest hC hq hχ μ hρ hb' hEb')
      refine ribbonVal_add_sum_root_ne hχ hq hμ hl0 (pairing_nonneg_of_highest hχ hC hq hby hb0 hEb)
        ?_ (hxl ▸ Units.ext (smul_left_injective k hb0' e))
      exact hxl ▸ pairing_nonneg_of_highest hχ hC hq hv hv0 hEv
  have hmem : σ u w ∈ S.comap (LinearMap.inr k V W) := by
    have := hS u _ (subset_wordSpan (F k q R) {(v, w)} rfl)
    change (π u v, σ u w) ∈ S at this
    rwa [hu] at this
  rwa [h0, Submodule.mem_bot] at hmem

end Uq

end QuantumGroup
