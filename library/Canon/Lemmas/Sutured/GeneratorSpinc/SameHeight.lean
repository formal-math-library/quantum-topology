/-
The `Spin^c` structure of a generator under a change of the field that keeps the height.
-/
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique
import Canon.Lemmas.Sutured.Spinc.BallForm
import Mathlib.Topology.UrysohnsLemma

/-!
# Two diagrams with one height

Two gradient-like fields with the same height and the same zeros are joined by their segment
without new zeros.  So if the trajectories of a generator of one diagram lie in balls about those
of a generator of the other, the two generators have the same `Spin^c` structure.

## Main results

* `Sutured.IsGradientLike.segment_ne_zero`: the segment of two fields with one height.
* `Sutured.BalancedDiagram.isGeneratorSpinc_of_same_height`: the two structures agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {f : M → ℝ} {d d' : ℕ} {a b : Fin d → M} {a' b' : Fin d' → M}
  {w u : ∀ q : M, TangentSpace (𝓡∂ 3) q}

/-- Where neither of two gradient-like fields of one height has a zero, their segment has none. -/
theorem IsGradientLike.segment_ne_zero (hw : IsGradientLike γ w f a b)
    (hu : IsGradientLike γ u f a' b') (hT : γ.tori = ∅) {q : M} (hwq : w q ≠ 0) (huq : u q ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • w q + t • u q ≠ 0 := by
  by_cases hq : q ∈ (𝓡∂ 3).boundary M
  · exact SuturedManifold.IsBoundaryVector.ne_zero hq (by simp [hT])
      ((hw.2.2.2.2.2.2.2.2 q).segment (hu.2.2.2.2.2.2.2.2 q) ht)
  have hedge : q ∉ {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)} := by
    rintro ⟨i, z, he | he⟩ <;> exact hq (he ▸ γ.collar_subset i ⟨_, rfl⟩)
  have h₁ := hw.2.2.2.2.2.2.2.1 q hedge hwq
  have h₂ := hu.2.2.2.2.2.2.2.1 q hedge huq
  intro h0
  have h := congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q) h0
  rw [map_add, map_smul, map_smul, map_zero] at h
  have h' : (1 - t) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) +
      t * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (u q)) = 0 := h
  rcases ht.2.lt_or_eq with h1 | h1
  · nlinarith [mul_pos (sub_pos.2 h1) h₁, mul_nonneg ht.1 h₂.le]
  · subst h1
    nlinarith [h', h₂]

namespace BalancedDiagram

/-- **Generators with trajectories in common balls.**  Let `E` have the height and the zeros of
`D`, and let the trajectories of a generator of `E` lie inside disjoint balls about those of a
generator of `D`.  Then the structure of the latter is that of the former. -/
theorem isGeneratorSpinc_of_same_height {D E : BalancedDiagram γ} (hsize : E.size = D.size)
    (hheight : E.height = D.height) (hzero : ∀ q, E.field q = 0 ↔ D.field q = 0)
    {x : D.Generator} {p : Fin D.size → D.Surface}
    (hp : SymmetricProductSpace.mk p = (x : D.SymProduct)) {c : Fin D.size → ℝ → M}
    {B : Fin D.size → Set M} (hB : ∀ k, IsInteriorBall (B k))
    (hd : Pairwise fun k l => Disjoint (B k) (B l))
    (hc : ∀ k, IsMIntegralCurve (c k) D.field ∧ c k 0 = D.inclusion (p k) ∧
      closure (range (c k)) ⊆ interior (B k))
    {x' : E.Generator} {p' : Fin E.size → E.Surface}
    (hp' : SymmetricProductSpace.mk p' = (x' : E.SymProduct)) {c' : Fin E.size → ℝ → M}
    (hc' : ∀ k, IsMIntegralCurve (c' k) E.field ∧ c' k 0 = E.inclusion (p' k) ∧
      closure (range (c' k)) ⊆ interior (B (Fin.cast hsize k)))
    {s : γ.Spinc} (hs : D.IsGeneratorSpinc x s) : E.IsGeneratorSpinc x' s := by
  obtain ⟨B₀, hB₀, hB₀c, hB₀d, v, hv, hvB⟩ := D.exists_balls_of_generator hp (fun k => (hc k).1)
    (fun k => (hc k).2.1) (N := fun k => interior (B k)) (fun _ => isOpen_interior)
    fun k => (hc k).2.2
  have hvs : SuturedManifold.Spinc.mk γ v hv = s := (D.existsUnique_isGeneratorSpinc x).unique
    ⟨p, B₀, c, hp, hB₀, hB₀d, fun k => ⟨(hc k).1, (hc k).2.1, (hB₀c k).2⟩, v, hv, hvB, rfl⟩ hs
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_iUnion_of_finite fun k => (hB₀ k).isClosed)
    (isOpen_iUnion fun k => isOpen_interior (s := B k)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (iUnion_mono fun k => (hB₀c k).1))
  have hgl : IsGradientLike γ E.field D.height E.lowerZero E.upperZero :=
    hheight ▸ E.isGradientLike
  let v' : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => (1 - χ q) • v q + χ q • E.field q
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q,
      (1 - t * χ q) • v q + (t * χ q) • E.field q ≠ 0 := by
    intro t ht q
    by_cases hq : q ∈ ⋃ k, B₀ k
    · simp [hχ0 hq, hv.2.1 q]
    have hD : D.field q ≠ 0 := fun h0 => hv.2.1 q ((hvB q hq).trans h0)
    rw [hvB q hq]
    exact D.isGradientLike.segment_ne_zero hgl D.tori_eq_empty hD (fun h0 => hD ((hzero q).1 h0))
      ⟨mul_nonneg ht.1 (hχI q).1, mul_le_one₀ ht.2 (hχI q).1 (hχI q).2⟩
  have hv' : γ.IsBoundaryCompatible v' :=
    ⟨Manifold.continuous_tangent_smul_add_smul (p := fun q : M => q) (σ := v) (τ := E.field) hv.1
      E.isGradientLike.1.continuous (continuous_const.sub χ.continuous) χ.continuous,
      fun q => by simpa [v'] using hseg 1 (by simp) q,
      fun q => (hv.2.2.1 q).segment (E.isGradientLike.2.2.2.2.2.2.2.2 q) (hχI q), D.tori_eq_empty⟩
  have hhom : γ.AreHomologousFields v v' :=
    SuturedManifold.areHomologousFields_of_segment_ne_zero hv hv' fun t ht q => by
      have e : (1 - t) • v q + t • v' q = (1 - t * χ q) • v q + (t * χ q) • E.field q := by
        simp only [v']
        module
      rw [e]
      exact hseg t ht q
  refine ⟨p', fun k => B (Fin.cast hsize k), c', hp', fun k => hB _,
    fun k l hkl => hd fun e => hkl (Fin.cast_injective _ e), hc', v', hv', fun q hq => ?_,
    ((SuturedManifold.Spinc.mk_eq_mk_iff hv hv').2 hhom).symm.trans hvs⟩
  have hq' : q ∈ (⋃ k, interior (B k))ᶜ := fun h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hq (mem_iUnion.2 ⟨Fin.cast hsize.symm k, interior_subset (by simpa using hk)⟩)
  simp [v', hχ1 hq']

end BalancedDiagram

end Sutured
