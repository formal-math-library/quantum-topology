/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Surface.Wajnryb

/-!
# Mapping classes that fix a curve

On a closed surface a mapping class fixes a curve up to isotopy exactly if one of its
representatives carries the curve onto itself, and then every representative carries it onto an
isotopic curve.

## Main results

* `Surface.HomeoMod.fixesCurve_tfae`: the three conditions are equivalent.
-/

open Set
open scoped Manifold ContDiff unitInterval

namespace Surface.HomeoMod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]
  {o : Manifold.Orientation J S} [T2Space S] [CompactSpace S] [BoundarylessManifold J S]

/-- **A mapping class fixes a curve up to isotopy exactly if a representative carries the curve
onto itself**, and exactly if all representatives carry it onto isotopic curves. -/
theorem fixesCurve_tfae (φ : HomeoMod o (∅ : Set S)) (a : Set S) : List.TFAE
    [FixesCurve φ a,
      ∃ h : homeoGroup o (∅ : Set S), QuotientGroup.mk h = φ ∧ (h : S ≃ₜ S) '' a = a,
      ∀ h : homeoGroup o (∅ : Set S), QuotientGroup.mk h = φ →
        IsotopicWithCompactSupport ((h : S ≃ₜ S) '' a) a] := by
  tfae_have 1 → 2 := by
    rintro ⟨h, rfl, k, hk, hk0, -, hk1⟩
    have hmem : ∀ t, k t ∈ homeoGroup o (∅ : Set S) :=
      mem_homeoGroup_of_isotopy hk hk0 fun t x hx => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
        exact hx.elim
    refine ⟨⟨k 1, hmem 1⟩ * h, mk_eq_mk_iff.2 <| Homeomorph.isotopicThrough_iff.2
      ⟨⟨fun p => k (σ p.1) ((h : S ≃ₜ S) p.2), ?_⟩, fun x => ?_, fun x => ?_,
        fun t => ⟨_, mul_mem (hmem (σ t)) h.2, fun _ => rfl⟩⟩, ?_⟩
    · exact hk.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((h : S ≃ₜ S).continuous.comp continuous_snd))
    · exact congrArg (fun t => k t ((h : S ≃ₜ S) x)) unitInterval.symm_zero
    · refine (congrArg (fun t => k t ((h : S ≃ₜ S) x)) unitInterval.symm_one).trans ?_
      rw [hk0]
      rfl
    · rw [← image_comp] at hk1
      exact hk1
  tfae_have 2 → 3 := by
    rintro ⟨g, rfl, hg⟩ h hh
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (mk_eq_mk_iff.1 hh.symm)
    choose k _ hk using hF
    -- the isotopy from `g` to `h` moves `a`, which is its own image under `g`, to its image
    refine IsotopicWithCompactSupport.symm ⟨fun t => k t * (g : S ≃ₜ S)⁻¹, ?_, ?_,
      ⟨univ, isCompact_univ, fun _ x hx => (hx (mem_univ x)).elim⟩, ?_⟩
    · exact (F.continuous.comp (continuous_fst.prodMk
        ((g : S ≃ₜ S).symm.continuous.comp continuous_snd))).congr fun p => (hk p.1 _).symm
    · exact Homeomorph.ext fun x => (hk 0 _).trans ((h0 _).trans ((g : S ≃ₜ S).apply_symm_apply x))
    · conv_lhs => rw [← hg, ← image_comp]
      exact image_congr fun x _ => (hk 1 _).trans <| (h1 _).trans <|
        congrArg (h : S ≃ₜ S) ((g : S ≃ₜ S).symm_apply_apply x)
  tfae_have 3 → 1 := fun h => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective φ
    exact ⟨g, rfl, h g rfl⟩
  tfae_finish

end Surface.HomeoMod
