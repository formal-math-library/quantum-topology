/-
Nowhere zero sections of a family of lines in the complex plane over a star-shaped set.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Sections of families of lines

A continuous family of projections of a normed space over a compact star-shaped set has a
continuous family of fixed vectors without zeros, as soon as one of the projections has a fixed
vector other than `0`: the vector is carried along the rays in short steps, each time by the next
projection.  For the projections of `ℂ²` onto lines this says that a map of the set to the
projective line lifts to a map without zeros to `ℂ²`.

## Main results

* `IsCompact.exists_continuousOn_fixed`: fixed vectors of a family of projections.
* `IsCompact.exists_continuousOn_line`: the lift of a map to the projective line.
-/

open Set
open scoped ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} {c : X}

/-- **Fixed vectors of a family of projections.**  If the projections `P x` depend continuously on
the points `x` of a compact star-shaped set and `P c` fixes a vector other than `0`, there is a
continuous family of vectors without zeros, each fixed by its projection. -/
theorem IsCompact.exists_continuousOn_fixed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (hK : IsCompact K) (hc : StarConvex ℝ c K) {P : X → V →L[ℂ] V} (hP : ContinuousOn P K)
    (hidem : ∀ x ∈ K, ∀ v, P x (P x v) = P x v) {v₀ : V}
    (hv₀ : P c v₀ = v₀) (hne : v₀ ≠ 0) :
    ∃ z : X → V, ContinuousOn z K ∧ ∀ x ∈ K, z x ≠ 0 ∧ P x (z x) = z x := by
  -- the projections along the rays from `c`
  let r : ℝ → X → X := fun t x => (1 - t) • c + t • x
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, r t x ∈ K := fun t ht x hx =>
    hc hx (by linarith [ht.2]) ht.1 (by ring)
  have hrc : Continuous fun p : ℝ × X => r p.1 p.2 := by fun_prop
  have hQ : ContinuousOn (fun p : ℝ × X => P (r p.1 p.2)) (Icc 0 1 ×ˢ K) :=
    hP.comp hrc.continuousOn fun p hp => hr p.1 hp.1 p.2 hp.2
  obtain ⟨δ, hδ, hδP⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hQ) 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  -- the vectors carried along
  let z : ℕ → X → V := fun k => k.rec (fun _ => v₀) fun j y x => P (r ((j + 1 : ℕ) / m) x) (y x)
  have hmem : ∀ k ≤ n + 1, (k : ℝ) / m ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hm0).2 (by rw [hm]; exact_mod_cast hk)⟩
  have key : ∀ k ≤ n + 1, ContinuousOn (z k) K ∧
      ∀ x ∈ K, z k x ≠ 0 ∧ P (r (k / m) x) (z k x) = z k x := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨continuousOn_const, fun x _ => ⟨hne, ?_⟩⟩
      have h0 : r (((0 : ℕ) : ℝ) / m) x = c := by simp [r]
      rw [h0]
      exact hv₀
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hmk := hmem (k + 1) hk
      refine ⟨?_, fun x hx => ⟨fun h0 => ?_, hidem _ (hr _ hmk x hx) _⟩⟩
      · exact (hQ.comp (by fun_prop : Continuous fun x : X => (((k + 1 : ℕ) : ℝ) / m, x)).continuousOn
          fun x hx => ⟨hmk, hx⟩).clm_apply h1
      · obtain ⟨h3, h4⟩ := h2 x hx
        have hd : dist (((k + 1 : ℕ) : ℝ) / m, x) ((k : ℝ) / m, x) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          push_cast
          rwa [show ((k : ℝ) + 1) / m - k / m = 1 / m by ring, abs_of_pos (by positivity)]
        have hlt := hδP _ ⟨hmk, hx⟩ _ ⟨hmem k (by omega), hx⟩ hd
        rw [dist_eq_norm] at hlt
        have h5 : ‖z k x‖ ≤ ‖P (r (((k + 1 : ℕ) : ℝ) / m) x) - P (r ((k : ℝ) / m) x)‖ * ‖z k x‖ := by
          refine le_trans (le_of_eq ?_) (ContinuousLinearMap.le_opNorm _ _)
          have h6 : P (r (((k + 1 : ℕ) : ℝ) / m) x) (z k x) = 0 := h0
          rw [sub_apply, h6, h4, zero_sub, norm_neg]
        nlinarith [norm_pos_iff.2 h3]
  obtain ⟨h1, h2⟩ := key (n + 1) le_rfl
  refine ⟨z (n + 1), h1, fun x hx => ⟨(h2 x hx).1, ?_⟩⟩
  have h := (h2 x hx).2
  have h7 : ((n + 1 : ℕ) : ℝ) / m = 1 := by
    rw [hm]
    push_cast
    exact div_self (by positivity)
  rwa [h7, show r 1 x = x by simp [r]] at h

/-- **The lift of a map to the projective line.**  The line at `x` is the image of the projection
`(u, v) ↦ (a u + b v, b̄ u + (1 - a) v)`, for a real number `a` and a complex number `b` with
`|b|² = a (1 - a)`, continuous in `x`.  There are continuous functions `u` and `v` without common
zeros such that `(u x, v x)` lies on this line. -/
theorem IsCompact.exists_continuousOn_line (hK : IsCompact K) (hcK : c ∈ K)
    (hc : StarConvex ℝ c K) {a : X → ℝ} {b : X → ℂ} (ha : ContinuousOn a K)
    (hb : ContinuousOn b K) (hab : ∀ x ∈ K, Complex.normSq (b x) = a x * (1 - a x)) :
    ∃ u v : X → ℂ, ContinuousOn u K ∧ ContinuousOn v K ∧ ∀ x ∈ K, (u x ≠ 0 ∨ v x ≠ 0) ∧
      (1 - a x) * u x = b x * v x ∧ conj (b x) * u x = a x * v x := by
  let E : Fin 2 → Fin 2 → (ℂ × ℂ →L[ℂ] ℂ × ℂ) := fun i j =>
    (![ContinuousLinearMap.inl ℂ ℂ ℂ, ContinuousLinearMap.inr ℂ ℂ ℂ] i).comp
      (![ContinuousLinearMap.fst ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ] j)
  let P : X → (ℂ × ℂ →L[ℂ] ℂ × ℂ) := fun x =>
    (a x : ℂ) • E 0 0 + b x • E 0 1 + (conj (b x) • E 1 0 + (1 - a x : ℂ) • E 1 1)
  have hPa : ∀ x w, P x w = (a x * w.1 + b x * w.2, conj (b x) * w.1 + (1 - a x) * w.2) := by
    intro x w
    simp [P, E]
  have hac : ContinuousOn (fun x => (a x : ℂ)) K := Complex.continuous_ofReal.comp_continuousOn ha
  have hP : ContinuousOn P K :=
    ((hac.smul continuousOn_const).add (hb.smul continuousOn_const)).add
      (((Complex.continuous_conj.comp_continuousOn hb).smul continuousOn_const).add
        ((continuousOn_const.sub hac).smul continuousOn_const))
  have hn : ∀ x ∈ K, b x * conj (b x) = a x * (1 - a x) := fun x hx => by
    rw [Complex.mul_conj, hab x hx]
    push_cast
    ring
  have hidem : ∀ x ∈ K, ∀ w, P x (P x w) = P x w := by
    intro x hx w
    have h := hn x hx
    simp only [hPa]
    refine Prod.ext ?_ ?_
    · simp only
      linear_combination w.1 * h
    · simp only
      linear_combination w.2 * h
  obtain ⟨v₀, hv₀, hne⟩ : ∃ v₀, P c v₀ = v₀ ∧ v₀ ≠ 0 := by
    by_cases h : (a c : ℂ) = 0
    · refine ⟨P c (0, 1), hidem c hcK _, fun h0 => ?_⟩
      have := congrArg Prod.snd h0
      simp [hPa, h] at this
    · refine ⟨P c (1, 0), hidem c hcK _, fun h0 => h ?_⟩
      have := congrArg Prod.fst h0
      simpa [hPa] using this
  obtain ⟨z, hz, hzP⟩ := hK.exists_continuousOn_fixed hc hP hidem hv₀ hne
  refine ⟨fun x => (z x).1, fun x => (z x).2, continuous_fst.comp_continuousOn hz,
    continuous_snd.comp_continuousOn hz, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · by_contra h
    push Not at h
    exact (hzP x hx).1 (Prod.ext h.1 h.2)
  · have h := congrArg Prod.fst (hzP x hx).2
    rw [hPa] at h
    simp only at h
    linear_combination -h
  · have h := congrArg Prod.snd (hzP x hx).2
    rw [hPa] at h
    simp only at h
    linear_combination h
