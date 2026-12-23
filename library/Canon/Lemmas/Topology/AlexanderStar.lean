/-
The Alexander trick with control of the support, for star-convex sets.
-/
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Star
import Mathlib.Topology.UnitInterval

/-!
# The Alexander trick in a star-convex set

A homeomorphism `Φ` of a real normed space that fixes every point outside a bounded set `A`
which is star-convex about a point `c` is isotopic to the identity, through homeomorphisms
that fix every point outside `A`.  At time `t > 0` the isotopy is the conjugate of `Φ` by the
homothety of centre `c` and ratio `t`, whose support lies in the image of `A` under this
homothety, hence in `A`; at time `0` it is the identity.

## Main results

* `Homeomorph.exists_isotopy_of_starConvex_zero`: the isotopy, for a set star-convex about `0`.
* `Homeomorph.exists_isotopy_of_starConvex`: the isotopy, for a set star-convex about a point.
-/

open Set Filter Topology

open scoped unitInterval

namespace Homeomorph

variable {V : Type*} [NormedAddCommGroup V]

/-- A homeomorphism that fixes the points off a set maps the set into itself. -/
theorem apply_mem_of_forall_notMem {X : Type*} [TopologicalSpace X] {A : Set X} (Φ : X ≃ₜ X)
    (hΦ : ∀ z, z ∉ A → Φ z = z) {z : X} (hz : z ∈ A) : Φ z ∈ A := by
  by_contra h
  have h1 : Φ z = z := Φ.injective (hΦ _ h)
  exact h (h1.symm ▸ hz)

/-- The displacement `z ↦ Φ z - z` of a homeomorphism that fixes the points off a bounded set
is bounded. -/
theorem exists_norm_sub_le_of_isBounded {A : Set V} (hAb : Bornology.IsBounded A) (Φ : V ≃ₜ V)
    (hΦ : ∀ z, z ∉ A → Φ z = z) : ∃ M : ℝ, ∀ z, ‖Φ z - z‖ ≤ M := by
  obtain ⟨R, hR⟩ := hAb.exists_norm_le
  have hR' : ∀ a ∈ A, ‖a‖ ≤ |R| := fun a ha => (hR a ha).trans (le_abs_self R)
  refine ⟨|R| + |R|, fun z => ?_⟩
  by_cases hz : z ∈ A
  · exact (norm_sub_le _ _).trans
      (add_le_add (hR' _ (apply_mem_of_forall_notMem Φ hΦ hz)) (hR' _ hz))
  · rw [hΦ z hz, sub_self, norm_zero]
    exact add_nonneg (abs_nonneg R) (abs_nonneg R)

variable [NormedSpace ℝ V]

/-- **The Alexander trick in a set star-convex about the origin.**  A homeomorphism of a real
normed space that fixes every point outside a bounded set `A`, star-convex about `0`, is
joined to the identity by an isotopy every stage of which fixes every point outside `A`. -/
theorem exists_isotopy_of_starConvex_zero {A : Set V} (hA : StarConvex ℝ (0 : V) A)
    (hAb : Bornology.IsBounded A) (Φ : V ≃ₜ V) (hΦ : ∀ z, z ∉ A → Φ z = z) :
    ∃ F : C(I × V, V), (∀ z, F (0, z) = z) ∧ (∀ z, F (1, z) = Φ z) ∧
      (∀ t, IsHomeomorph fun z => F (t, z)) ∧ ∀ t, ∀ z, z ∉ A → F (t, z) = z := by
  obtain ⟨M, hM⟩ := exists_norm_sub_le_of_isBounded hAb Φ hΦ
  -- the family `(t, x) ↦ x + t • (Φ (t⁻¹ • x) - t⁻¹ • x)` on `ℝ × V`
  let fam : ℝ × V → V := fun q => q.2 + q.1 • (Φ (q.1⁻¹ • q.2) - q.1⁻¹ • q.2)
  have hfam : Continuous fam := by
    refine continuous_snd.add ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    rcases eq_or_ne t₀ 0 with rfl | ht
    · have h0 : (0 : ℝ) • (Φ ((0 : ℝ)⁻¹ • x₀) - (0 : ℝ)⁻¹ • x₀) = 0 := zero_smul _ _
      change Tendsto (fun q : ℝ × V => q.1 • (Φ (q.1⁻¹ • q.2) - q.1⁻¹ • q.2)) (𝓝 (0, x₀))
        (𝓝 ((0 : ℝ) • (Φ ((0 : ℝ)⁻¹ • x₀) - (0 : ℝ)⁻¹ • x₀)))
      rw [h0]
      refine Filter.Tendsto.zero_smul_isBoundedUnder_le (continuous_fst.tendsto' _ _ rfl) ?_
      exact isBoundedUnder_of ⟨M, fun q => hM _⟩
    · have hc : ContinuousAt (fun q : ℝ × V => q.1⁻¹ • q.2) (t₀, x₀) :=
        ((continuousAt_inv₀ ht).comp continuousAt_fst).smul continuousAt_snd
      exact continuousAt_fst.smul ((Φ.continuous.continuousAt.comp hc).sub hc)
  have hne : ∀ {t : ℝ}, t ≠ 0 → ∀ x, fam (t, x) = t • Φ (t⁻¹ • x) := by
    intro t ht x
    change x + t • (Φ (t⁻¹ • x) - t⁻¹ • x) = t • Φ (t⁻¹ • x)
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
  have hzero : ∀ x, fam (0, x) = x := fun x => by
    change x + (0 : ℝ) • (Φ ((0 : ℝ)⁻¹ • x) - (0 : ℝ)⁻¹ • x) = x
    rw [zero_smul, add_zero]
  refine ⟨⟨fun q => fam ((q.1 : ℝ), q.2),
    hfam.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
    fun z => hzero z, fun z => ?_, fun t => ?_, fun t z hz => ?_⟩
  · change fam (1, z) = Φ z
    rw [hne one_ne_zero, inv_one, one_smul, one_smul]
  · rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · have h : (fun z => fam ((t : ℝ), z)) = id := by
        funext z
        rw [ht]
        exact hzero z
      change IsHomeomorph fun z => fam ((t : ℝ), z)
      rw [h]
      exact IsHomeomorph.id
    · have h : (fun z => fam ((t : ℝ), z)) =
          ((Homeomorph.smulOfNeZero (t : ℝ)⁻¹ (inv_ne_zero ht)).trans
            (Φ.trans (Homeomorph.smulOfNeZero (t : ℝ) ht)) : V → V) := by
        funext z
        exact hne ht z
      change IsHomeomorph fun z => fam ((t : ℝ), z)
      rw [h]
      exact Homeomorph.isHomeomorph _
  · change fam ((t : ℝ), z) = z
    rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · rw [ht]
      exact hzero z
    · have hz' : (t : ℝ)⁻¹ • z ∉ A := by
        intro h
        have h1 := hA.smul_mem h t.2.1 t.2.2
        rw [smul_smul, mul_inv_cancel₀ ht, one_smul] at h1
        exact hz h1
      rw [hne ht, hΦ _ hz', smul_smul, mul_inv_cancel₀ ht, one_smul]

/-- **The Alexander trick in a star-convex set.**  A homeomorphism of a real normed space that
fixes every point outside a bounded set `A`, star-convex about a point `c`, is joined to the
identity by an isotopy every stage of which fixes every point outside `A`. -/
theorem exists_isotopy_of_starConvex {A : Set V} {c : V} (hA : StarConvex ℝ c A)
    (hAb : Bornology.IsBounded A) (Φ : V ≃ₜ V) (hΦ : ∀ z, z ∉ A → Φ z = z) :
    ∃ F : C(I × V, V), (∀ z, F (0, z) = z) ∧ (∀ z, F (1, z) = Φ z) ∧
      (∀ t, IsHomeomorph fun z => F (t, z)) ∧ ∀ t, ∀ z, z ∉ A → F (t, z) = z := by
  -- conjugate by the translation that brings `c` to the origin
  let τ : V ≃ₜ V := Homeomorph.addRight c
  have hτ : ∀ z, τ z = z + c := fun z => rfl
  have hτs : ∀ z, τ.symm z = z - c := fun z => by
    rw [Homeomorph.symm_apply_eq, hτ, sub_add_cancel]
  have hA' : StarConvex ℝ (0 : V) ((fun z => z + c) ⁻¹' A) :=
    StarConvex.preimage_add_left (by rwa [zero_add])
  have hAb' : Bornology.IsBounded ((fun z => z + c) ⁻¹' A) := by
    obtain ⟨R, hR⟩ := hAb.exists_norm_le
    refine (Metric.isBounded_closedBall (x := (0 : V)) (r := R + ‖c‖)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have h1 : ‖z + c‖ ≤ R := hR _ hz
    calc ‖z‖ = ‖(z + c) - c‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖z + c‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ R + ‖c‖ := add_le_add h1 le_rfl
  obtain ⟨F, h0, h1, hF, hsupp⟩ := exists_isotopy_of_starConvex_zero hA' hAb'
    (τ.trans (Φ.trans τ.symm)) (fun z hz => by
      change τ.symm (Φ (τ z)) = z
      have h2 : Φ (τ z) = τ z := hΦ _ hz
      rw [h2, Homeomorph.symm_apply_apply])
  refine ⟨⟨fun q => τ (F (q.1, τ.symm q.2)),
    τ.continuous.comp (F.continuous.comp
      (continuous_fst.prodMk (τ.symm.continuous.comp continuous_snd)))⟩,
    fun z => ?_, fun z => ?_, fun t => ?_, fun t z hz => ?_⟩
  · change τ (F (0, τ.symm z)) = z
    rw [h0, Homeomorph.apply_symm_apply]
  · change τ (F (1, τ.symm z)) = Φ z
    rw [h1]
    change τ (τ.symm (Φ (τ (τ.symm z)))) = Φ z
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  · exact τ.isHomeomorph.comp ((hF t).comp τ.symm.isHomeomorph)
  · change τ (F (t, τ.symm z)) = z
    have hz' : τ.symm z ∉ (fun z => z + c) ⁻¹' A := by
      intro h
      change τ.symm z + c ∈ A at h
      rw [hτs, sub_add_cancel] at h
      exact hz h
    rw [hsupp t _ hz', Homeomorph.apply_symm_apply]

end Homeomorph
