/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.AngleCocycle.Group.Extension
import Canon.Lemmas.Topology.AngleCocycle.Refine
import Canon.Lemmas.Topology.CompactGroupCharacter
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Simply connected compact groups have trivial line bundles

A cocycle in degree one on a compact, simply connected, locally path connected group defines a
central extension by the circle.  A character of the extension that is a nonzero power on the
circle cuts out a finite cover of the group, which has a section; the phases of the section
trivialise the cocycle.  No differentiable structure is used.

## Main results

* `AngleCocycle.MultiplicatorData.isTrivial₁`: the cocycle of an extension is a coboundary.
* `AngleCocycle.hasTrivialLineBundles_group`: the group has trivial line bundles.
-/

open Set Filter Topology

noncomputable section

namespace AngleCocycle

variable {ι G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]

/-- The cocycle of a multiplicator on a simply connected compact group is a coboundary. -/
theorem MultiplicatorData.isTrivial₁ [Fintype ι] (D : MultiplicatorData ι G) :
    IsTrivial₁ (fun c => {x | 0 < D.weight c x}) D.cocycle := by
  obtain ⟨N, χ, hN, hχ, hχc⟩ := CompactGroup.exists_character (E := D.Extension)
    continuous_central central_zero central_add central_comm
    (t₀ := ((1 / 2 : ℝ) : UnitAddCircle)) (fun h => by
      have h₂ := (AddCircle.coe_eq_zero_iff 1).1 (central_injective (h.trans central_zero.symm))
      obtain ⟨n, hn⟩ := h₂
      rw [zsmul_one] at hn
      have h2n : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
      omega)
  let π : D.Extension →* G :=
    { toFun := fun p => p.point, map_one' := point_one, map_mul' := point_mul }
  have hnorm : ∀ p, ‖χ p‖ = 1 := by
    have hle : ∀ p, ‖χ p‖ ≤ 1 := fun p => by
      by_contra! hlt
      obtain ⟨B, hB⟩ := (isCompact_range hχ.norm).bddAbove
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B hlt
      exact absurd (hB ⟨p ^ m, rfl⟩) (not_le.2 (by simpa [map_pow, norm_pow] using hm))
    intro p
    refine le_antisymm (hle p) ?_
    have h : ‖χ p‖ * ‖χ p⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
    nlinarith [hle p⁻¹, norm_nonneg (χ p), norm_nonneg (χ p⁻¹)]
  let f : χ.ker →* G := π.comp χ.ker.subtype
  have : CompactSpace χ.ker :=
    isCompact_iff_compactSpace.1 ((isClosed_eq hχ continuous_const).isCompact)
  have hfc : Continuous f := continuous_point.comp continuous_subtype_val
  have hfs : Function.Surjective f := fun x => by
    let p : D.Extension := ⟨x, 0⟩
    obtain ⟨u, hu⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective
      ⟨χ p, mem_sphere_zero_iff_norm.2 (hnorm p)⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
    let t : UnitAddCircle := ((-r / N : ℝ) : UnitAddCircle)
    have ht : N • t = -(r : UnitAddCircle) := by
      rw [← AddCircle.coe_zsmul, ← AddCircle.coe_neg, zsmul_eq_mul]
      congr 1
      field_simp
    refine ⟨⟨central t * p, ?_⟩, by simp [f, π, p]⟩
    have hp : χ p = (AddCircle.toCircle (r : UnitAddCircle) : ℂ) := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
      exact (congrArg Subtype.val hu).symm
    rw [MonoidHom.mem_ker, map_mul, hχc, hp, fourier_apply, ht, ← Circle.coe_mul,
      ← AddCircle.toCircle_add, neg_add_cancel, AddCircle.toCircle_zero, Circle.coe_one]
  have hker : (f.ker : Set χ.ker).Finite := by
    have hfin : {t : UnitAddCircle | N • t = 0}.Finite := by
      refine (AddCircle.finite_torsion (1 : ℝ) (n := N.natAbs) (by omega)).subset fun t ht => ?_
      rcases Int.natAbs_eq N with h | h <;> · rw [Set.mem_ofPred_eq, h] at ht; simpa using ht
    refine ((hfin.image central).preimage Subtype.val_injective.injOn).subset fun k hk => ?_
    have hk1 : (k : D.Extension).point = 1 := hk
    refine ⟨_, ?_, (eq_central_of_point_eq_one hk1).symm⟩
    have h : χ k = 1 := k.2
    rw [eq_central_of_point_eq_one hk1, hχc, fourier_apply] at h
    exact AddCircle.injective_toCircle one_ne_zero
      (Subtype.ext (by simpa [AddCircle.toCircle_zero] using h))
  have hcov : IsCoveringMap f :=
    ((hfc.isClosedMap.isQuotientMap hfc hfs).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
      hker.isDiscrete).isCoveringMap
  obtain ⟨k₀, hk₀⟩ := hfs 1
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id G) 1 k₀ hk₀
  have hpoint : ∀ x, ((s x : χ.ker) : D.Extension).point = x := fun x => congrFun hs x
  refine ⟨fun c x => -phaseIn c ((s x : χ.ker) : D.Extension), fun c => ?_, fun a b x hx => ?_⟩
  · refine ((continuousOn_phaseIn c).comp
      (continuous_subtype_val.comp s.continuous).continuousOn fun x hx => ?_).neg
    simpa [hpoint x] using hx
  · have hb : 0 < D.weight b ((s x : χ.ker) : D.Extension).point := by
      rw [hpoint x]; exact hx.2
    have ha : 0 < D.weight a ((s x : χ.ker) : D.Extension).point := by
      rw [hpoint x]; exact hx.1
    have h := phaseIn_change hb ha
    rw [hpoint x] at h
    simp only [h]
    abel

/-- **Simply connected compact groups have trivial line bundles.** -/
theorem hasTrivialLineBundles_group : HasTrivialLineBundles G := by
  intro ι _ U hU hcov z hz
  obtain ⟨ρ, hρ, hsum⟩ := exists_partition hU hcov
  let V : ι → Set G := fun c => {x | 0 < ρ c x}
  have hV : ∀ c, IsOpen (V c) := fun c => isOpen_lt continuous_const (ρ c).continuous
  have hVU : ∀ c, V c ⊆ U c := fun c x hx => hρ c (subset_tsupport _ (ne_of_gt hx))
  have hVcov : ∀ x, ∃ c, x ∈ V c := fun x => by
    by_contra! h
    have : ∑ c, ρ c x = 0 :=
      Finset.sum_eq_zero fun c _ => le_antisymm (not_lt.1 (h c)) (ρ.nonneg c x)
    rw [hsum x] at this
    exact one_ne_zero this
  choose a ha using hVcov
  have hzV : IsCocycle₁ V z := hz.restrict (π := id) continuous_id hVU
  obtain ⟨F, hF, hassoc⟩ := exists_isMultiplicator_associative hV hzV ha
  exact isTrivial₁_of_refine hU hV (fun x => ⟨a x, ha x⟩) (π := id) hVU hz
    (MultiplicatorData.isTrivial₁ ⟨fun c => ρ c, ρ.nonneg, z, hzV, a, ha, F, hF, hassoc⟩)

end AngleCocycle
