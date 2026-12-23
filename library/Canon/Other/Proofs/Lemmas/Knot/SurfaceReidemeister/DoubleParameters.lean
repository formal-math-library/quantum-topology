import Canon.Other.Proofs.Lemmas.Knot.MarkedCrossings
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The parameters of the double points, and functions prescribed there

A component passes through double points at finitely many parameters of one period. A smooth
function that is periodic, or changes its sign after one period, can take any values there.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- Finitely many values in one period extend to a smooth function that returns to itself, or to
its opposite, after one period. -/
theorem exists_interpolation_periodic (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ico (0 : ℝ) 1)
    (w : ℝ → ℝ) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, φ (t + 1) = c * φ t) ∧ ∀ s ∈ S, φ s = w s := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, c = (-1) ^ d := by
    rcases hc with rfl | rfl
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  -- one factor vanishes at each other parameter; powers of a cosine adjust the sign
  set ψ : ℝ → ℝ → ℝ := fun s t =>
    (∏ r ∈ S.erase s, Real.sin (Real.pi * (t - r)) / Real.sin (Real.pi * (s - r))) *
      Real.cos (Real.pi * (t - s)) ^ ((S.erase s).card + d) with hψ
  have hsmooth : ∀ s, ContDiff ℝ ∞ (ψ s) := fun s => by
    refine ContDiff.mul (contDiff_prod fun r _ => ?_) (ContDiff.pow ?_ _) <;> fun_prop
  have hturn : ∀ s t, ψ s (t + 1) = (-1 : ℝ) ^ d * ψ s t := fun s t => by
    have h₁ : ∀ r, Real.sin (Real.pi * (t + 1 - r)) = -1 * Real.sin (Real.pi * (t - r)) :=
      fun r => by
        rw [show Real.pi * (t + 1 - r) = Real.pi * (t - r) + Real.pi by ring, Real.sin_add_pi]
        ring
    have h₂ : Real.cos (Real.pi * (t + 1 - s)) = -1 * Real.cos (Real.pi * (t - s)) := by
      rw [show Real.pi * (t + 1 - s) = Real.pi * (t - s) + Real.pi by ring, Real.cos_add_pi]
      ring
    simp only [hψ, h₁, h₂, mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_const, mul_pow,
      pow_add]
    linear_combination
      (-1 : ℝ) ^ d * (∏ r ∈ S.erase s, Real.sin (Real.pi * (t - r)) /
        Real.sin (Real.pi * (s - r))) * Real.cos (Real.pi * (t - s)) ^ (S.erase s).card *
        Real.cos (Real.pi * (t - s)) ^ d *
        (by rw [← mul_pow]; norm_num : (-1 : ℝ) ^ (S.erase s).card * (-1) ^ (S.erase s).card = 1)
  refine ⟨fun t => ∑ s ∈ S, w s * ψ s t, ContDiff.sum fun s _ => contDiff_const.mul (hsmooth s),
    fun t => ?_, fun r hr => ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hturn]; ring
  · have hne : ∀ s ∈ S.erase r, Real.sin (Real.pi * (r - s)) ≠ 0 := fun s hs h0 => by
      obtain ⟨hsr, hsS⟩ := Finset.mem_erase.1 hs
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
      have e : (n : ℝ) = r - s := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      obtain ⟨a₀, a₁⟩ := hS r hr
      obtain ⟨b₀, b₁⟩ := hS s hsS
      have h1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
      have h2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at h1 h2
      obtain rfl : n = 0 := by omega
      exact hsr (by simp at e; linarith)
    show ∑ s ∈ S, w s * ψ s r = w r
    rw [Finset.sum_eq_single r]
    · simp only [hψ, sub_self, mul_zero, Real.cos_zero, one_pow, mul_one]
      rw [Finset.prod_eq_one fun s hs => div_self (hne s hs), mul_one]
    · intro s _ hsr
      simp only [hψ]
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hsr, hr⟩) (by simp)]
      ring
    · exact fun h => absurd hr h

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]
  (D : MarkedDiagram I F)

/-- Two components meet only finitely often in one period. -/
lemma finite_doublePairs (i j : Fin D.numComponents) :
    {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ D.IsDouble (i, z.1) (j, z.2)}.Finite := by
  have hfin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∃ U ∈ 𝓝 z, (U ∩ {w : ℝ × ℝ | D.IsDouble (i, w.1) (j, w.2)}).Finite := by
    rintro ⟨a, b⟩ -
    by_cases he : D.curve i a = D.curve j b
    · by_cases hs : SameParam (i, a) (j, b)
      · obtain ⟨rfl, k, hk⟩ := hs
        obtain ⟨s, hs, hinj⟩ := D.eventually_injOn i a
        have hmem : {w : ℝ × ℝ | w.1 ∈ s ∧ w.2 - k ∈ s} ∈ 𝓝 (a, b) := by
          have h₂ : Tendsto (fun w : ℝ × ℝ => w.2 - k) (𝓝 (a, b)) (𝓝 a) := by
            have h := ((continuous_snd.tendsto (a, b)).sub_const (k : ℝ))
            simp only at hk h
            rwa [show b - (k : ℝ) = a by linarith] at h
          exact Filter.inter_mem (continuous_fst.continuousAt.preimage_mem_nhds hs) (h₂ hs)
        refine ⟨_, hmem, Set.Finite.subset Set.finite_empty ?_⟩
        rintro w ⟨⟨h₁, h₂⟩, hd, hne⟩
        refine hne ⟨rfl, k, ?_⟩
        have := hinj h₁ h₂ (hd.trans (D.curve_eq_of_sameParam (p := (i, w.2)) (q := (i, w.2 - k))
          ⟨rfl, -k, by push_cast; ring⟩))
        simp only
        linarith
      · obtain ⟨s, hs', hmeet⟩ := D.eventually_meet_once (p := (i, a)) (q := (j, b)) he hs
        exact ⟨s, hs', (Set.finite_singleton (a, b)).subset fun z ⟨hz, hd⟩ => hmeet z hz hd.1⟩
    · have hopen : IsOpen {w : ℝ × ℝ | D.curve i w.1 ≠ D.curve j w.2} :=
        (isClosed_eq ((D.smooth i).continuous.comp continuous_fst)
          ((D.smooth j).continuous.comp continuous_snd)).isOpen_compl
      exact ⟨_, hopen.mem_nhds he, Set.Finite.subset Set.finite_empty fun z ⟨hz, hd⟩ => hz hd.1⟩
  choose! U hU hUfin using hfin
  obtain ⟨t, ht, hcover⟩ := (isCompact_Icc.prod isCompact_Icc).elim_nhds_subcover U hU
  refine (t.finite_toSet.biUnion fun z hz => hUfin z (ht z hz)).subset fun z ⟨hz, hd⟩ => ?_
  obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (hcover hz)
  exact Set.mem_iUnion₂.2 ⟨w, hw, hzw, hd⟩

/-- Being a double point depends on the two points only. -/
lemma isDouble_congr {p q p' q' : Fin D.numComponents × ℝ} (hp : SameParam p p')
    (hq : SameParam q q') (h : D.IsDouble p q) : D.IsDouble p' q' :=
  ⟨(D.curve_eq_of_sameParam hp).symm.trans (h.1.trans (D.curve_eq_of_sameParam hq)),
    fun hs => h.2 (hp.trans (hs.trans hq.symm))⟩

/-- The two branches at a double point are its only ones. -/
lemma sameParam_of_isDouble {a c c' : Fin D.numComponents × ℝ} (h : D.IsDouble a c)
    (h' : D.IsDouble a c') : SameParam c c' := by
  rcases D.no_triple a c c' h.1 h'.1 with hs | hs | hs
  exacts [absurd hs h.2, absurd hs h'.2, hs]

/-- The parameters in one period at which a component passes through a double point are
finitely many. -/
lemma finite_doubleParams (i : Fin D.numComponents) :
    {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ ∃ c, D.IsDouble (i, t) c}.Finite := by
  refine ((Set.finite_univ (α := Fin D.numComponents)).biUnion fun j _ =>
    (D.finite_doublePairs i j).image Prod.fst).subset fun t ⟨ht, ⟨j, u⟩, hd⟩ => ?_
  refine Set.mem_iUnion₂.2 ⟨j, trivial, (t, Int.fract u), ⟨⟨⟨ht.1, ht.2.le⟩, Int.fract_nonneg u,
    (Int.fract_lt_one u).le⟩, D.isDouble_congr ⟨rfl, 0, by simp⟩ ?_ hd⟩, rfl⟩
  exact SameParam.symm ⟨rfl, ⌊u⌋, (Int.fract_add_floor u).symm⟩

end MarkedDiagram

end Canon
