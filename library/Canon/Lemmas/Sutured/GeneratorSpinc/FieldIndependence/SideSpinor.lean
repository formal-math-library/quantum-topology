/-
Spinors on the part of the lower side near the boundary, extended without zeros to the manifold.
-/
import Canon.Lemmas.Sutured.DiagramOfField.BackwardImage
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.SideLift

/-!
# Extended spinors

A map to `ℝ × ℂ` without zeros on the part of the lower side of a side flow which is carried to
the boundary has spinors there.  The part moves backwards to where the map is off the south, so
these spinors are homotopic to `(0, 1)`, and such a pair extends without zeros to the whole
manifold.

## Main results

* `EulerVect.exists_extension_ne_zero`: pairs homotopic to `(0, 1)` extend without zeros.
* `Sutured.Slides.IsSideFlow.exists_extended_spinor`: the spinors.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology PoleDegree EulerVect FloerAnalysis.SpinClass

noncomputable section

namespace EulerVect

/-- Pairs without zeros on a closed set which are homotopic to `(0, 1)` extend without zeros. -/
theorem exists_extension_ne_zero {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {D : Set X} (hD : IsClosed D) {H : X × ℝ → ℂ × ℂ} (hH : ContinuousOn H (D ×ˢ Icc 0 1))
    (h0 : ∀ p ∈ D ×ˢ Icc (0 : ℝ) 1, H p ≠ 0) (h1 : ∀ x ∈ D, H (x, 1) = (0, 1)) :
    ∃ σ : X → ℂ × ℂ, Continuous σ ∧ (∀ x, σ x ≠ 0) ∧ ∀ x ∈ D, σ x = H (x, 0) := by
  set E : Set (X × Icc (0 : ℝ) 1) := Prod.fst ⁻¹' D
  have hE : IsClosed E := hD.preimage continuous_fst
  have hG : ContinuousOn (fun y : X × Icc (0 : ℝ) 1 => H (y.1, y.2)) E :=
    hH.comp (by fun_prop) fun y hy => ⟨hy, y.2.2⟩
  obtain ⟨G, hGE⟩ := ContinuousMap.exists_restrict_eq hE
    ⟨E.domRestrict fun y => H (y.1, y.2), continuousOn_iff_continuous_domRestrict.1 hG⟩
  have hGD : ∀ x ∈ D, ∀ t, G (x, t) = H (x, (t : ℝ)) := fun x hx t =>
    congrArg (fun F => F ⟨(x, t), hx⟩) hGE
  -- near the closed set the extension has no zeros and ends near `(0, 1)`
  set W : Set X := (Prod.fst '' {y | G y = 0})ᶜ ∩ {x | 0 < (G (x, 1)).2.re}
  have hW : IsOpen W :=
    (((isClosed_eq G.continuous continuous_const).isCompact.image continuous_fst).isClosed
      ).isOpen_compl.inter (isOpen_lt continuous_const
        (Complex.continuous_re.comp (G.continuous.comp (by fun_prop)).snd))
  have hDW : D ⊆ W := fun x hx => by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x', t⟩, hy, rfl⟩
      exact h0 (x', (t : ℝ)) ⟨hx, t.2⟩ ((hGD x' hx t).symm.trans hy)
    · show 0 < (G (x, 1)).2.re
      rw [hGD x hx]
      simp [h1 x hx]
  obtain ⟨φ, hφD, hφW, hφI⟩ := exists_continuous_zero_one_of_isClosed hD hW.isClosed_compl
    (disjoint_compl_right.mono_left hDW)
  set ψ : X → ℝ := fun x => max 0 (2 * φ x - 1)
  set χ : X → Icc (0 : ℝ) 1 := fun x => projIcc 0 1 zero_le_one (2 * φ x)
  refine ⟨fun x => (1 - ψ x) • G (x, χ x) + ψ x • ((0, 1) : ℂ × ℂ), ?_, fun x => ?_, fun x hx => ?_⟩
  · have hψ : Continuous ψ := by fun_prop
    have hχ : Continuous χ := continuous_projIcc.comp (by fun_prop)
    exact ((continuous_const.sub hψ).smul (G.continuous.comp (continuous_id.prodMk hχ))).add
      (hψ.smul continuous_const)
  · dsimp only
    by_cases hxW : x ∈ W
    · rcases le_or_gt (φ x) (1 / 2) with hx | hx
      · have hψ0 : ψ x = 0 := max_eq_left (by linarith)
        rw [hψ0, sub_zero, one_smul, zero_smul, add_zero]
        exact fun e => hxW.1 ⟨(x, χ x), e, rfl⟩
      · have hχ1 : χ x = 1 := projIcc_of_right_le zero_le_one (by linarith)
        have hψp : 0 < ψ x := lt_max_of_lt_right (by linarith)
        have hψ1 : ψ x ≤ 1 := max_le zero_le_one (by linarith [(hφI x).2])
        rw [hχ1]
        intro e
        have h2 := congrArg (fun z : ℂ × ℂ => z.2.re) e
        simp only [Prod.snd_add, Prod.smul_snd, Complex.add_re, Complex.real_smul,
          Complex.re_ofReal_mul, mul_one, Complex.ofReal_re, Prod.snd_zero, Complex.zero_re] at h2
        nlinarith [hxW.2, mul_nonneg (sub_nonneg.2 hψ1) (le_of_lt hxW.2)]
    · have hψ1 : ψ x = 1 := by
        simp only [ψ, show φ x = 1 from hφW hxW]
        norm_num
      simp [hψ1]
  · have hφ0 : φ x = 0 := hφD hx
    simp [ψ, χ, hφ0, hGD x hx, projIcc_of_le_left]

end EulerVect

namespace Sutured.Slides.IsSideFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {C : Fin d → Circle → S} {a : Fin d → M}

/-- **Extended spinors.**  A map without zeros on the part below a low level and over the outside
of an open set holding the circles, not south at the boundary, has spinors there which extend
without zeros to the manifold. -/
theorem exists_extended_spinor (H : IsSideFlow ι C a v g Θ) {c : ℝ} (hca : ∀ i, c < g (a i))
    {O : Set M} (hO : IsOpen O) (hCO : ∀ i, ι '' range (C i) ⊆ O) {n : M → ℝ × ℂ}
    (hn : ContinuousOn n {q | g q ≤ 0 ∧
      (g q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ O)})
    (hn0 : ∀ q ∈ {q | g q ≤ 0 ∧
      (g q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ O)}, n q ≠ 0)
    (hnB : ∀ q ∈ (𝓡∂ 3).boundary M, g q ≤ 0 → 0 ≤ (n q).1) :
    ∃ σ : M → ℂ × ℂ, Continuous σ ∧ (∀ q, σ q ≠ 0) ∧
      ∀ q, g q ≤ 0 → (g q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ O) →
        IsSpinor (n q) (σ q) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have h := H.flow
  set D : Set M := {q | g q ≤ 0 ∧
    (g q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ O)}
  have hDc : IsClosed D := H.isClosed_outside hO hCO
  have hdown : ∀ q ∈ D, ∀ t ≤ (0 : ℝ), Θ t q ∈ D := fun q hq t ht => H.flow_mem_outside hq ht
  obtain ⟨V, hV, hVD⟩ := continuousOn_iff'.1 hn {v | -v.1 < ‖v.2‖}
    (isOpen_lt continuous_fst.neg continuous_snd.norm)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Θ (-j) '' D ⊆ V :=
    h.exists_image_neg_subset hDc.isCompact hdown fun q hq hstay => by
      refine hV.mem_nhds ?_
      have hqb : q ∈ (𝓡∂ 3).boundary M := by
        rw [← ModelWithCorners.compl_interior]
        intro hqi
        obtain ⟨k, hk⟩ := H.exists_flow_notMem_outside hca hq hqi
        exact hk (hstay k)
      exact (hVD.subset ⟨neg_fst_lt_norm_snd (hnB q hqb hq.1) (hn0 q hq), hq⟩).1
  have hcone : ∀ q ∈ D, -(n (Θ (-(j : ℝ)) q)).1 < ‖(n (Θ (-(j : ℝ)) q)).2‖ := fun q hq =>
    (hVD.symm.subset ⟨hj ⟨q, hq, rfl⟩, hdown q hq _ (by simp)⟩).1
  have hback : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ D, Θ (-(t * j)) q ∈ D := fun t ht q hq =>
    hdown q hq _ (neg_nonpos.2 (mul_nonneg ht.1 j.cast_nonneg))
  -- spinors along the flow from where the map is off the south
  obtain ⟨σ, hσ, hσn, -⟩ := exists_lift_rel hDc.isCompact
    (f := fun p : ℝ × M => n (Θ (-(p.1 * j)) p.2))
    (hn.comp (h.continuous_flow.comp
      (f := fun p : ℝ × M => (-(p.1 * j), p.2)) (by fun_prop)).continuousOn
      fun p hp => hback _ hp.1 _ hp.2)
    (fun p hp => hn0 _ (hback _ hp.1 _ hp.2))
    (s₁ := fun q => project (n (Θ (-(j : ℝ)) q)) (1, 0))
    ((continuous_project _).comp_continuousOn
      (hn.comp (h.continuous_time _).continuousOn fun q hq => hdown q hq _ (by simp)))
    fun q hq => by
      simp only [one_mul]
      exact ⟨isSpinor_project _ _, project_north_ne_zero (hcone q hq)⟩
  simp only [zero_mul, neg_zero, h.map_zero] at hσn
  set b : ℝ → ℝ := fun t => max 0 (2 * t - 1)
  set G : M × ℝ → ℂ × ℂ := fun p =>
    (1 - b p.2) • σ (Θ (-(min 1 (2 * p.2) * j)) p.1) + b p.2 • ((0, 1) : ℂ × ℂ)
  have hmin : ∀ t ∈ Icc (0 : ℝ) 1, min 1 (2 * t) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩
  have hGc : ContinuousOn G (D ×ˢ Icc 0 1) := by
    refine ((by fun_prop : Continuous fun p : M × ℝ => 1 - b p.2).continuousOn.smul
      (hσ.comp (h.continuous_flow.comp
        (f := fun p : M × ℝ => (-(min 1 (2 * p.2) * j), p.1)) (by fun_prop)).continuousOn
        fun p hp => hback _ (hmin _ hp.2) _ hp.1)).add
      ((by fun_prop : Continuous fun p : M × ℝ => b p.2 • ((0, 1) : ℂ × ℂ)).continuousOn)
  have hG0 : ∀ p ∈ D ×ˢ Icc (0 : ℝ) 1, G p ≠ 0 := by
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    simp only [G]
    rcases le_or_gt (2 * t) 1 with h2 | h2
    · rw [show b t = 0 from max_eq_left (by linarith), sub_zero, one_smul, zero_smul, add_zero]
      exact (hσn _ (hback _ (hmin t ht) _ hq)).2
    · rw [min_eq_left h2.le, one_mul]
      intro e
      rcases ht.2.lt_or_eq with h3 | h3
      · have hb1 : b t < 1 := max_lt one_pos (by linarith)
        have hfst := (hσn _ (hdown q hq _ (by simp : (-(j : ℝ)) ≤ 0))).1.fst_ne_zero_of_not_south
          (hσn _ (hdown q hq _ (by simp : (-(j : ℝ)) ≤ 0))).2 (len_add_pos (hcone q hq)).ne'
        have h4 := congrArg Prod.fst e
        simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_zero,
          smul_eq_zero] at h4
        exact h4.elim (fun h5 => hb1.ne (by linarith)) hfst
      · subst h3
        norm_num [b] at e
  obtain ⟨τ, hτ, hτ0, hτD⟩ := exists_extension_ne_zero hDc hGc hG0
    fun q hq => by norm_num [G, b]
  refine ⟨τ, hτ, hτ0, fun q hq hq' => ?_⟩
  have hqD : q ∈ D := ⟨hq, hq'⟩
  rw [hτD q hqD]
  simpa [G, b, h.map_zero, Prod.mk_zero_zero] using (hσn q hqD).1

end Sutured.Slides.IsSideFlow
