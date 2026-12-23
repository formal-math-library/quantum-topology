/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.OffWall
import Canon.Lemmas.Skein.Wall.TangencyPoint

/-!
# Families local in a wall chart, at the times of the family

A family of germs of tangles which moves only over the unit disc of a wall chart
(`Skein.KRel.IsLocalTangleFamily`) has, off the domain of the chart, the core points of its
beginning at all times.  The family run through over an interval `[a, b]` of `[0, 1]`, in the
time `u ↦ a + u * (b - a)`, moves only over the same set and has the tangency points of the
family at the times strictly between `a` and `b`.

## Main results

* `Skein.KRel.IsLocalTangleFamily.sameParam_of_notMem_source`: if the family begins with
  distinct heights on the wall, then at every time two wall points which do not lie over the
  domain of the chart, over one component of the wall and with the same height, are the same
  point of the tangle.
* `Skein.KRel.IsLocalTangleFamilyOn.comp`: a family which moves only over a set still does after
  a change of the time.
* `Skein.KRel.IsWallTangencyPoint.comp_affine`: a tangency point at a time strictly inside
  `[a, b]` is a tangency point of the family run through over `[a, b]`.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- In a family which moves only over the unit disc of a wall chart and begins with distinct
heights on the wall, two wall points which do not lie over the domain of the chart, at any time,
over one component of the wall and with the same height are the same point of the tangle: they
are wall points of the beginning of the family. -/
theorem IsLocalTangleFamily.sameParam_of_notMem_source (hψ : IsWallChart o W e ψ)
    (hloc : IsLocalTangleFamily e C A) (h0 : HasDistinctWallHeights W (C 0) (A 0)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {k k' : Fin n ⊕ Fin m} {s s' : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hs' : s' ∈ coreDom (n := n) (m := m) k')
    (hw : (core (C t) (A t) k s).1 ∈ W) (hw' : (core (C t) (A t) k' s').1 ∈ W)
    (hsrc : (core (C t) (A t) k s).1 ∉ e.source) (hsrc' : (core (C t) (A t) k' s').1 ∉ e.source)
    (hcomp : connectedComponentIn W (core (C t) (A t) k s).1 =
      connectedComponentIn W (core (C t) (A t) k' s').1)
    (hh : (core (C t) (A t) k s).2 = (core (C t) (A t) k' s').2) : SameParam k k' s s' := by
  have hsub : e.symm '' Metric.closedBall 0 1 ⊆ e.source := fun x hx =>
    (hψ.isFibreChart.mem_symm_image_iff.1 hx).1
  have h1 : core (C t) (A t) k s = core (C 0) (A 0) k s :=
    IsLocalTangleFamilyOn.core_eq_of_notMem hloc ht hs (fun h => hsrc (hsub h)) ht
  have h2 : core (C t) (A t) k' s' = core (C 0) (A 0) k' s' :=
    IsLocalTangleFamilyOn.core_eq_of_notMem hloc ht hs' (fun h => hsrc' (hsub h)) ht
  rw [h1] at hw hcomp hh
  rw [h2] at hw' hcomp hh
  exact h0 k k' s hs s' hs' hw hw' hcomp hh

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A family which moves only over a set still does after a change of the time. -/
theorem IsLocalTangleFamilyOn.comp {Q : Set S} (h : IsLocalTangleFamilyOn Q C A) {τ : ℝ → ℝ}
    (hτ : MapsTo τ (Icc 0 1) (Icc 0 1)) :
    IsLocalTangleFamilyOn Q (fun u => C (τ u)) fun u => A (τ u) := by
  have h0 : τ 0 ∈ Icc (0 : ℝ) 1 := hτ ⟨le_rfl, zero_le_one⟩
  intro k s hs
  rcases h k s hs with h1 | h1
  · exact Or.inl fun u hu t => (h1 (τ u) (hτ hu) t).trans (h1 (τ 0) h0 t).symm
  · exact Or.inr fun u hu => h1 (τ u) (hτ hu)

/-- A tangency point of a family at a time strictly inside an interval `[a, b]` is a tangency
point of the family run through over `[a, b]`, in the time `u ↦ a + u * (b - a)`. -/
theorem IsWallTangencyPoint.comp_affine {u₀ : ℝ} {k : Fin n ⊕ Fin m} {s₀ : ℝ}
    (h : IsWallTangencyPoint o W e C A u₀ k s₀) {a b : ℝ} (hu : u₀ ∈ Ioo a b) :
    IsWallTangencyPoint o W e (fun u => C (a + u * (b - a))) (fun u => A (a + u * (b - a)))
      ((u₀ - a) / (b - a)) k s₀ := by
  have hba : 0 < b - a := sub_pos.2 (hu.1.trans hu.2)
  have hτ : a + (u₀ - a) / (b - a) * (b - a) = u₀ := by
    rw [div_mul_cancel₀ _ hba.ne']
    ring
  have hmem : (u₀ - a) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hu.1) hba, (div_lt_one hba).2 (sub_lt_sub_right hu.2 a)⟩
  refine ⟨hmem, h.mem_dom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hτ] using h.mem_source
  · simpa only [hτ] using h.wall
  · simpa only [hτ] using h.tangent
  · simpa only [hτ] using h.deriv2
  · simpa only [hτ] using h.slope
  · simpa only [hτ] using h.shadow
  · have hd : DifferentiableAt ℝ (fun u => e (core (C u) (A u) k s₀).1 0) u₀ :=
      differentiableAt_of_deriv_ne_zero h.speed
    have hd' : HasDerivAt (fun u => e (core (C u) (A u) k s₀).1 0)
        (deriv (fun u => e (core (C u) (A u) k s₀).1 0) u₀) (a + (u₀ - a) / (b - a) * (b - a)) := by
      rw [hτ]
      exact hd.hasDerivAt
    have hlin : HasDerivAt (fun v : ℝ => a + v * (b - a)) (b - a) ((u₀ - a) / (b - a)) := by
      simpa using ((hasDerivAt_id ((u₀ - a) / (b - a))).mul_const (b - a)).const_add a
    have hcomp := hd'.comp ((u₀ - a) / (b - a)) hlin
    have hderiv : deriv (fun v => e (core (C (a + v * (b - a))) (A (a + v * (b - a))) k s₀).1 0)
        ((u₀ - a) / (b - a)) = deriv (fun u => e (core (C u) (A u) k s₀).1 0) u₀ * (b - a) :=
      hcomp.deriv
    rw [hderiv]
    exact mul_ne_zero h.speed hba.ne'
  · simpa only [hτ] using h.unique

end Skein.KRel
