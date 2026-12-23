/-
Isotopic links have inscribed polygons that are joined by slides.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Reidemeister.CyclicPolygon

/-!
# From an isotopy of links to a chain of slides of polygons

This file applies the estimates for curve families (`Canon.Lemmas.Reidemeister.RobustEmbedding`,
`Canon.Lemmas.Reidemeister.CyclicPolygon`) to parametrized links in a real inner product space.

* `Reidemeister.isCurveFamily_of_isotopy`: the links of an isotopy form a curve family.
* `Reidemeister.exists_slideChain_of_isotopic`: the polygons inscribed in two isotopic links on a
  fine enough grid are joined by a chain of slides.
* `Reidemeister.exists_isEmbedded_inscribed`: the polygons inscribed in a link on a fine enough
  grid are embedded (used by `Canon.Lemmas.Braid.ConfLoop.AngularClosure`).
-/

open Set
open scoped Manifold ContDiff

namespace Reidemeister

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A jointly continuously differentiable family of closed curves `t ↦ g i (u, t)` of period `2π`
which, for every time `u` in `[0, 1]`, have nowhere vanishing velocity, are injective modulo the
period and are pairwise disjoint, is a curve family. -/
theorem isCurveFamily_of_contDiff {g : ι → ℝ × ℝ → E} (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hper : ∀ i u, Function.Periodic (fun t => g i (u, t)) (2 * Real.pi))
    (hderiv : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (fun t => g i (u, t)) t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, g i (u, s) = g j (u, t) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    IsCurveFamily (fun i u t => g i (u, t)) (fun i u t => deriv (fun t => g i (u, t)) t) := by
  have hd : ∀ i u t, HasDerivAt (fun t => g i (u, t)) (fderiv ℝ (g i) (u, t) (0, 1)) t := by
    intro i u t
    have h1 : HasFDerivAt (g i) (fderiv ℝ (g i) (u, t)) (u, t) :=
      ((hg i).differentiable one_ne_zero (u, t)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (u, t)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
    exact h1.comp_hasDerivAt t h2
  refine ⟨fun i => (hg i).continuous, fun i u t => ?_, fun i => ?_, hper, hderiv, hinj⟩
  · show HasDerivAt (fun t => g i (u, t)) (deriv (fun t => g i (u, t)) t) t
    rw [(hd i u t).deriv]
    exact hd i u t
  · have h3 : (fun p : ℝ × ℝ => deriv (fun t => g i (p.1, t)) p.2) =
        fun p : ℝ × ℝ => fderiv ℝ (g i) p (0, 1) := by
      funext p
      exact (hd i p.1 p.2).deriv
    rw [h3]
    exact ((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const

variable {n : ℕ}

/-- The links of an isotopy, with their velocities, form a curve family. -/
theorem isCurveFamily_of_isotopy (F : ℝ → Knot.Link 𝓘(ℝ, E) E n)
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ fun p : ℝ × ℝ => F p.1 i p.2) :
    IsCurveFamily (fun i u t => F u i t) (fun i u t => deriv (F u i) t) := by
  have hg : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => F p.1 i p.2 := fun i =>
    (Knot.Link.contMDiff_prod_iff_contDiff.1 (hF i)).of_le (by simp)
  exact isCurveFamily_of_contDiff (g := fun i p => F p.1 i p.2) hg
    (fun i u => (F u).periodic i) (fun i u _ t => (F u).deriv_ne_zero i t)
    (fun u _ i j s t h => (F u).injective h)

/-- A single link, with its velocity, is a curve family that does not depend on the time. -/
theorem isCurveFamily_of_link (L : Knot.Link 𝓘(ℝ, E) E n) :
    IsCurveFamily (fun i _ t => L i t) (fun i _ t => deriv (L i) t) := by
  have hg : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => L i p.2 := fun i =>
    ((L.contDiff i).comp contDiff_snd).of_le (by simp)
  exact isCurveFamily_of_contDiff (g := fun i p => L i p.2) hg
    (fun i _ => L.periodic i) (fun i _ _ t => L.deriv_ne_zero i t)
    (fun _ _ i j s t h => L.injective h)

/-- The polygons inscribed in a link on a fine enough grid are embedded, whatever the offset. -/
theorem exists_isEmbedded_inscribed (L : Knot.Link 𝓘(ℝ, E) E n) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ a : ℝ, IsEmbedded (cyclicNext (Fin n) m) (inscribed m a L) := by
  obtain ⟨N, κ, hκ, H⟩ := (isCurveFamily_of_link L).exists_isEmbedded_of_close
  refine ⟨N, fun m hm a => H m hm 0 (left_mem_Icc.2 zero_le_one) a _ fun p => ?_⟩
  rw [sub_self, norm_zero]
  positivity

/-- **Isotopic links have inscribed polygons joined by slides.**  If two links in a real inner
product space are isotopic, then for every large enough `m` the polygons with `m` vertices on each
component inscribed in the two links, with arbitrary offsets, are joined by a chain of slides: one
vertex moves at a time, along a straight segment, through embedded polygons. -/
theorem exists_slideChain_of_isotopic {L L' : Knot.Link 𝓘(ℝ, E) E n} (h : L.IsotopicB L') :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ a a' : ℝ,
      SlideChain (cyclicNext (Fin n) m) (inscribed m a L) (inscribed m a' L') := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact (isCurveFamily_of_isotopy F hF).exists_slideChain_inscribed

end Reidemeister
