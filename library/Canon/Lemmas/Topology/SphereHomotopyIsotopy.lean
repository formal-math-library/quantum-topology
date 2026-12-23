/-
Homeomorphisms of the sphere that are homotopic to the identity away from two fixed points.
-/
import Canon.Lemmas.Topology.IsotopyTransport
import Canon.Lemmas.Topology.SphereIsotopyLocalSign
import Canon.Lemmas.Topology.SphereMarkedInvolution
import Canon.Lemmas.Topology.SphereReflectionIsotopy

/-!
# Homotopy and isotopy on the sphere

A homeomorphism of the sphere that fixes two points is isotopic to the identity if it is homotopic
to the identity on the rest of the sphere.

## Main results

* `Homeomorph.isotopicThrough_top_of_homotopic`: this statement.
-/

open OnePoint Set Topology MarkedSurface
open scoped unitInterval

noncomputable section

namespace Homeomorph

/-- Two points of the sphere can be carried to `0` and `∞`. -/
theorem exists_apply_eq_zero_infty {p q : OnePoint ℂ} (h : p ≠ q) :
    ∃ m : OnePoint ℂ ≃ₜ OnePoint ℂ, m p = (0 : ℂ) ∧ m q = ∞ := by
  obtain ⟨m, hm⟩ := exists_homeomorph_image_onePoint (toFinite {p, q}) (ncard_pair h).le
  have hp : m p ∈ m '' {p, q} := mem_image_of_mem m (mem_insert _ _)
  have hq : m q ∈ m '' {p, q} := mem_image_of_mem m (mem_insert_of_mem _ rfl)
  have hpq := m.injective.ne h
  rcases hm with hm | hm | hm <;> rw [hm] at hp hq
  · exact hp.elim
  · exact (hpq (hp.trans hq.symm)).elim
  · rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact (hpq (hp.trans hq.symm)).elim
    · exact ⟨m.trans sphereInv, (congrArg sphereInv hp).trans sphereInv_infty,
        (congrArg sphereInv hq).trans sphereInv_zero⟩
    · exact ⟨m, hp, hq⟩
    · exact (hpq (hp.trans hq.symm)).elim

/-- A homeomorphism of the sphere is isotopic to the identity if it fixes two points and is
homotopic to the identity on the rest. -/
theorem isotopicThrough_top_of_homotopic {X : Type*} [TopologicalSpace X] (c : X ≃ₜ OnePoint ℂ)
    {a b : X} (hab : a ≠ b) (u : X ≃ₜ X) (ha : u a = a)
    (G : C(I × ({a, b}ᶜ : Set X), ({a, b}ᶜ : Set X))) (h0 : ∀ x, (G (0, x) : X) = u x)
    (h1 : ∀ x, G (1, x) = x) : IsotopicThrough ⊤ 1 u := by
  obtain ⟨m, hma, hmb⟩ := exists_apply_eq_zero_infty (c.injective.ne hab)
  let e := c.trans m
  have hea : e a = ((0 : ℂ) : OnePoint ℂ) := hma
  have heb : e b = ∞ := hmb
  let U : OnePoint ℂ ≃ₜ OnePoint ℂ := (e.symm.trans u).trans e
  have hU : U ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    show e (u (e.symm _)) = _
    rw [← hea, e.symm_apply_apply, ha]
  suffices h : IsotopicThrough ⊤ 1 U by
    have h' := h.transport e.symm
    convert h' using 1
    ext x
    simp [U]
  refine (Sphere.isotopicThrough_top_iff.2
    ((isotopicB_refl_iff_isOrientationPreservingAt U (z := 0) (by simp [hU])).2 ?_)).symm
  have hmem {y : ℂ} (hy : y ≠ 0) : e.symm y ∈ ({a, b}ᶜ : Set X) := by
    rintro (h | h)
    · exact hy (coe_injective ((e.symm_apply_eq.1 h).trans hea))
    · exact coe_ne_infty y ((e.symm_apply_eq.1 h).trans heb)
  have hfin (x : ({a, b}ᶜ : Set X)) : e x ≠ ∞ := fun h =>
    x.2 (.inr (e.injective (h.trans heb.symm)))
  let H (t : ℝ) (y : ℂ) : ℂ := if hy : y ≠ 0 then
    (e (G (projIcc 0 1 zero_le_one t, ⟨e.symm y, hmem hy⟩))).elim 0 id else 0
  have hH {t : ℝ} {y : ℂ} (hy : y ≠ 0) : H t y =
    (e (G (projIcc 0 1 zero_le_one t, ⟨e.symm y, hmem hy⟩))).elim 0 id := dif_pos hy
  refine isOrientationPreservingAt_of_homotopy ?_ one_pos H
    (continuousOn_iff_continuous_domRestrict.2 ?_) (fun y hy => ?_) (fun y hy => ?_)
    fun t _ y hy h => ?_
  · exact ContinuousAt.comp (f := fun w : ℂ => U w) (continuousAt_elim_zero (by simp [hU]))
      (U.continuous.comp continuous_coe).continuousAt
  · refine Continuous.congr (f := fun p => (e (G (projIcc 0 1 zero_le_one p.1.1,
      ⟨e.symm p.1.2, hmem p.2.2.2⟩))).elim 0 id) ?_ fun p => (hH p.2.2.2).symm
    have hc : Continuous fun p : ↥(Icc (0 : ℝ) 1 ×ˢ (Metric.ball (0 : ℂ) 1 \ {0})) =>
        e (G (projIcc 0 1 zero_le_one p.1.1, ⟨e.symm p.1.2, hmem p.2.2.2⟩)) := by
      refine e.continuous.comp (continuous_subtype_val.comp (G.continuous.comp
        ((continuous_projIcc.comp (by fun_prop)).prodMk (Continuous.subtype_mk
          (e.symm.continuous.comp (continuous_coe.comp (by fun_prop))) _))))
    exact continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (x := p)
      (continuousAt_elim_zero (hfin _)) hc.continuousAt
  · rw [hH hy.2]
    simp [h0, hU, U]
  · rw [hH hy.2]
    simp [h1]
  · rw [hH hy.2] at h
    generalize G (projIcc 0 1 zero_le_one t, ⟨e.symm y, hmem hy.2⟩) = x at h
    obtain ⟨z, hz⟩ := ne_infty_iff_exists.1 (hfin x)
    rw [← hz] at h
    obtain rfl : z = 0 := h
    exact x.2 (.inl (e.injective (hz.symm.trans hea.symm)))

end Homeomorph
