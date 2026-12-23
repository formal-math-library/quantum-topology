/-
Links of Euclidean three-space whose classes of components lie in disjoint balls.
-/
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Classes of components in disjoint balls

A map `c` on the numbers of the components of a link sorts them into classes.  If the classes lie
in disjoint balls, the link is isotopic to a small copy of itself with the classes strung along an
axis.  So two such links whose classes are pairwise isotopic are isotopic, and such a link has a
vertical projection in which different classes do not meet.

## Main results

* `StandardForms.BatsonSeed.exists_isotopic_onAxis`: the standard position.
* `StandardForms.BatsonSeed.isotopicB_of_classBalls`: uniqueness.
* `StandardForms.BatsonSeed.exists_isotopic_separatedClasses`: the separated projection.
-/

open scoped Manifold ContDiff Topology
open Metric Knot Knot.Link

namespace StandardForms

namespace BatsonSeed

variable {n : ℕ} {ι : Type*} {c : Fin n → ι}

/-- If `x ≠ 0` is no multiple of
`v`, the segment from `x` to a multiple `l • v`, `l ≠ 0`, avoids the origin. -/
theorem segment_ne_zero {x v : EuclideanSpace ℝ (Fin 3)} (hx : ∀ a : ℝ, x ≠ a • v) (hv : v ≠ 0)
    {l : ℝ} (hl : l ≠ 0) (u : ℝ) : (1 - u) • x + u • (l • v) ≠ 0 := by
  intro h
  by_cases hu : 1 - u = 0
  · rw [hu, zero_smul, zero_add, smul_smul, smul_eq_zero] at h
    rcases h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rw [h] at hu
        norm_num at hu
      · exact hl h
    · exact hv h
  · refine hx (-((1 - u)⁻¹ * (u * l))) ?_
    have h' : (1 - u) • x = -(u * l) • v := by
      rw [neg_smul, ← smul_smul]
      exact eq_neg_of_add_eq_zero_left h
    calc x = (1 - u)⁻¹ • ((1 - u) • x) := by rw [inv_smul_smul₀ hu]
      _ = _ := by rw [h', smul_smul]; congr 1; ring

/-- Some non-zero direction spans none of finitely many given non-zero vectors. -/
theorem exists_direction_avoiding {κ : Type*} [Finite κ] (x : κ → EuclideanSpace ℝ (Fin 3)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ ∀ k, x k ≠ 0 → ∀ a : ℝ, x k ≠ a • v := by
  classical
  have hbad : ∀ k, {s : ℝ | x k ≠ 0 ∧ ∃ a : ℝ, x k = a • !₂[s, s ^ 2, 1]}.Subsingleton := by
    rintro k s ⟨hk, a, ha⟩ t ⟨-, b, hb⟩
    have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) (ha.symm.trans hb)
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) (ha.symm.trans hb)
    simp at h2 h0
    rw [← h2] at h0
    rcases mul_eq_mul_left_iff.1 h0 with h0 | h0
    · exact h0
    · exact absurd (by rw [ha, h0, zero_smul]) hk
  obtain ⟨s, hs⟩ := (Set.finite_iUnion fun k => (hbad k).finite).exists_notMem
  refine ⟨!₂[s, s ^ 2, 1], fun h => ?_, fun k hk a ha => hs (Set.mem_iUnion.2 ⟨k, hk, a, ha⟩)⟩
  have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
  simp at h2

/-- The velocity of a rescaled and translated curve. -/
theorem deriv_scaled {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ ∞ g) (σ : ℝ)
    (p q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun x => p + σ • (g x - q)) t = σ • deriv g t :=
  ((((hg.differentiable (by simp)) t).hasDerivAt.sub_const q).const_smul σ |>.const_add p).deriv

/-- **An isotopy moving the classes separately.**  A smooth family of curves `δ`, links in every
class and bounded by `B`, scaled by `σ` and moved to centres `z` that depend only on the class and
are more than `2 σ B` apart, is an isotopy between its ends. -/
theorem isotopicB_of_classFamily
    (M M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {δ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {z : ℝ → Fin n → EuclideanSpace ℝ (Fin 3)}
    {σ B : ℝ} (hσ : 0 < σ)
    (hδ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => δ q.1 i q.2)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (δ u i) (2 * Real.pi))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, deriv (δ u i) t ≠ 0)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, c i = c j → δ u i s = δ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hB : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, ‖δ u i t‖ ≤ B)
    (hz : ∀ i, ContDiff ℝ ∞ fun u : ℝ => z u i) (hzc : ∀ u i j, c i = c j → z u i = z u j)
    (hsep : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j, c i ≠ c j → 2 * σ * B < ‖z u i - z u j‖)
    (h0 : ∀ i t, M i t = z 0 i + σ • δ 0 i t) (h1 : ∀ i t, M' i t = z 1 i + σ • δ 1 i t) :
    M.IsotopicB M' := by
  refine isotopic_of_curveFamily M M' (fun u i t => z u i + σ • δ u i t)
    (fun i => ((hz i).comp contDiff_fst).add ((hδ i).const_smul σ))
    (fun u hu i t => by
      show z u i + σ • δ u i (t + 2 * Real.pi) = z u i + σ • δ u i t
      rw [hper u hu i t])
    (fun u hu i t => ?_) (fun u hu i j s t h => ?_) (fun i t => (h0 i t).symm)
    fun i t => (h1 i t).symm
  · have hg : ContDiff ℝ ∞ (δ u i) := (hδ i).comp (contDiff_const.prodMk contDiff_id)
    have h := deriv_scaled hg σ (z u i) 0 t
    simp only [sub_zero] at h
    rw [h]
    exact smul_ne_zero hσ.ne' (hderiv u hu i t)
  · by_cases hij : c i = c j
    · rw [hzc u i j hij] at h
      exact hinj u hu i j s t hij (smul_right_injective _ hσ.ne' (add_left_cancel h))
    · exfalso
      have h' : z u i - z u j = σ • δ u j t - σ • δ u i s :=
        sub_eq_sub_iff_add_eq_add.2 (by rw [h, add_comm])
      have h2 := hsep u hu i j hij
      rw [h', ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hσ] at h2
      have h3 := norm_sub_le (δ u j t) (δ u i s)
      nlinarith [hB u hu i s, hB u hu j t]

/-- A bound for finitely many curves that depend continuously on a parameter of `[0, 1]` and are
periodic. -/
theorem exists_bound_family {δ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hδ : ∀ i, Continuous fun q : ℝ × ℝ => δ q.1 i q.2)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (δ u i) (2 * Real.pi)) :
    ∃ B : ℝ, 0 < B ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, ‖δ u i t‖ ≤ B := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
      (continuous_finsetSum Finset.univ fun i _ => (hδ i).norm).continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun u hu i t => ?_⟩
  obtain ⟨t', ht', htt'⟩ := (hper u hu i).exists_mem_Ico₀ Real.two_pi_pos t
  rw [htt']
  refine le_trans ?_ (le_trans (le_trans (le_abs_self _) ((Real.norm_eq_abs _).ge.trans
    (hC (u, t') ⟨hu, ht'.1, ht'.2.le⟩))) (le_max_left _ _))
  exact Finset.single_le_sum (f := fun j => ‖δ u j t'‖) (fun j _ => norm_nonneg _)
    (Finset.mem_univ i)

/-- The number of a class. -/
noncomputable def classIndex (c : Fin n → ι) (i : Fin n) : ℕ :=
  ((Quotient.mk (Setoid.ker c) i).out : ℕ)

/-- Two components have one class exactly when their classes have one number. -/
theorem classIndex_eq_iff {i j : Fin n} : classIndex c i = classIndex c j ↔ c i = c j := by
  rw [classIndex, classIndex, ← Fin.ext_iff, Quotient.out_inj]
  exact Quotient.eq

/-- The centre of a class on an axis. -/
noncomputable def axisCentre (c : Fin n → ι) (i : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  (classIndex c i : ℝ) • EuclideanSpace.single 0 1

/-- The centres of different classes on the axis are at least one apart. -/
theorem one_le_norm_axisCentre_sub {i j : Fin n} (h : c i ≠ c j) :
    1 ≤ ‖axisCentre c i - axisCentre c j‖ := by
  have hne : (classIndex c i : ℤ) - classIndex c j ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast classIndex_eq_iff.not.2 h
  rw [axisCentre, axisCentre, ← sub_smul, norm_smul]
  simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hne

/-- A small copy of a link with the classes moved to the axis. -/
theorem exists_onAxis (P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : ι → EuclideanSpace ℝ (Fin 3)) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ∃ N : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        ∀ i t, N i t = axisCentre c i + σ • (P i t - p (c i)) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_family (δ := fun _ i t => P i t - p (c i))
    (fun i => (((P.contDiff i).continuous.comp continuous_snd).sub continuous_const))
    (fun _ _ i t => by
      show P i (t + 2 * Real.pi) - p (c i) = P i t - p (c i)
      rw [P.periodic i t])
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * B) by positivity)] with σ hσ
  have hσB : 2 * σ * B < 1 := by
    have := (lt_div_iff₀ (by positivity)).1 hσ.2
    linarith
  refine ⟨ofContDiff (fun i t => axisCentre c i + σ • (P i t - p (c i)))
    (fun i => contDiff_const.add (((P.contDiff i).sub contDiff_const).const_smul σ))
    (fun i t => by
      show axisCentre c i + σ • (P i (t + 2 * Real.pi) - p (c i)) = _
      rw [P.periodic i t])
    (fun i t => by
      rw [deriv_scaled (P.contDiff i)]
      exact smul_ne_zero hσ.1.ne' (P.deriv_ne_zero i t))
    (fun i j s t h => ?_), fun i t => rfl⟩
  by_cases hij : c i = c j
  · rw [show axisCentre c i = axisCentre c j by rw [axisCentre, axisCentre,
      classIndex_eq_iff.2 hij], hij] at h
    exact P.injective (sub_left_inj.1 (smul_right_injective _ hσ.1.ne' (add_left_cancel h)))
  · exfalso
    have h' : axisCentre c i - axisCentre c j =
        σ • (P j t - p (c j)) - σ • (P i s - p (c i)) :=
      sub_eq_sub_iff_add_eq_add.2 (by rw [h, add_comm])
    have h2 := one_le_norm_axisCentre_sub hij
    rw [h', ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hσ.1] at h2
    have h3 := norm_sub_le (P j t - p (c j)) (P i s - p (c i))
    nlinarith [hB 0 ⟨le_rfl, zero_le_one⟩ i s, hB 0 ⟨le_rfl, zero_le_one⟩ j t, hσ.1]

/-- Scaling the classes towards the centres of their balls is an isotopy. -/
theorem exists_shrunk (P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : ι → EuclideanSpace ℝ (Fin 3)) (r : ι → ℝ)
    (hdisj : ∀ i j, c i ≠ c j →
      Disjoint (closedBall (p (c i)) (r (c i))) (closedBall (p (c j)) (r (c j))))
    (hmem : ∀ i t, P i t ∈ closedBall (p (c i)) (r (c i))) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      P.IsotopicB M ∧ ∀ i t, M i t = p (c i) + σ • (P i t - p (c i)) := by
  let Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    p (c i) + (1 - u * (1 - σ)) • (P i t - p (c i))
  have hρ : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - u * (1 - σ) ∧ 1 - u * (1 - σ) ≤ 1 := fun u hu => by
    constructor <;> nlinarith [hu.1, hu.2]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0 := fun u hu i t => by
    show deriv (fun x => p (c i) + (1 - u * (1 - σ)) • (P i x - p (c i))) t ≠ 0
    rw [deriv_scaled (P.contDiff i)]
    exact smul_ne_zero (hρ u hu).1.ne' (P.deriv_ne_zero i t)
  have hball : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, Γ u i t ∈ closedBall (p (c i)) (r (c i)) := by
    intro u hu i t
    have h := mem_closedBall.1 (hmem i t)
    rw [dist_eq_norm] at h
    rw [mem_closedBall, dist_eq_norm]
    simp only [Γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ u hu).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρ u hu).2).trans h
  have hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu i j s t h
    by_cases hij : c i = c j
    · simp only [Γ, hij] at h
      exact P.injective (sub_left_inj.1 (smul_right_injective _ (hρ u hu).1.ne' (add_left_cancel h)))
    · exact absurd (hball u hu j t)
        (Set.disjoint_left.1 (hdisj i j hij) (h ▸ hball u hu i s))
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2 := fun i =>
    contDiff_const.add ((contDiff_const.sub (contDiff_fst.mul contDiff_const)).smul
      (((P.contDiff i).comp contDiff_snd).sub contDiff_const))
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := fun u i t => by
    simp only [Γ]
    rw [P.periodic i t]
  have h01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨ofContDiff (Γ 1) (fun i => (hsmooth i).comp (contDiff_const.prodMk contDiff_id)) (hper 1)
      (hderiv 1 h01) (hinj 1 h01),
    isotopic_of_curveFamily P _ Γ hsmooth (fun u _ => hper u) hderiv hinj
      (fun i t => by simp [Γ]) fun i t => rfl, fun i t => ?_⟩
  show Γ 1 i t = _
  simp [Γ]

/-- The curves and centres of a move of the classes along segments. -/
theorem eventually_isotopic_segments
    (P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : ι → EuclideanSpace ℝ (Fin 3)) {a b : Fin n → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ i j, c i = c j → a i = a j) (hb : ∀ i j, c i = c j → b i = b j)
    (hab : ∀ i j, c i ≠ c j → ∀ u : ℝ, (1 - u) • (a i - a j) + u • (b i - b j) ≠ 0) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ∀ M M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ i t, M i t = a i + σ • (P i t - p (c i))) →
        (∀ i t, M' i t = b i + σ • (P i t - p (c i))) → M.IsotopicB M' := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_family (δ := fun _ i t => P i t - p (c i))
    (fun i => (((P.contDiff i).continuous.comp continuous_snd).sub continuous_const))
    (fun _ _ i t => by
      show P i (t + 2 * Real.pi) - p (c i) = P i t - p (c i)
      rw [P.periodic i t])
  have hμ : ∀ i j, c i ≠ c j → ∃ μ : ℝ, 0 < μ ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1,
      μ ≤ ‖(1 - u) • (a i - a j) + u • (b i - b j)‖ := fun i j hij => by
    obtain ⟨u₀, -, hu₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      (Set.nonempty_Icc.2 zero_le_one) (Continuous.continuousOn
        (f := fun u : ℝ => ‖(1 - u) • (a i - a j) + u • (b i - b j)‖) (by fun_prop))
    exact ⟨_, norm_pos_iff.2 (hab i j hij u₀), fun u hu => hu₀ hu⟩
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ i j, c i ≠ c j → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      2 * σ * B < ‖(1 - u) • (a i - a j) + u • (b i - b j)‖ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : c i = c j
    · exact Filter.Eventually.of_forall fun σ h => absurd hij h
    · obtain ⟨μ, hμ0, hμ⟩ := hμ i j hij
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < μ / (2 * B) by positivity)] with σ hσ _ u hu
      have := (lt_div_iff₀ (by positivity)).1 hσ.2
      linarith [hμ u hu]
  filter_upwards [hev, self_mem_nhdsWithin] with σ hσB hσ M M' hM hM'
  refine isotopicB_of_classFamily (c := c) M M' (δ := fun _ i t => P i t - p (c i))
    (z := fun u i => (1 - u) • a i + u • b i) hσ
    (fun i => ((P.contDiff i).comp contDiff_snd).sub contDiff_const)
    (fun u _ i t => by
      show P i (t + 2 * Real.pi) - p (c i) = P i t - p (c i)
      rw [P.periodic i t])
    (fun u _ i t => ?_) (fun u _ i j s t hij h => ?_) hB
    (fun i => ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const))
    (fun u i j hij => by simp only [ha i j hij, hb i j hij])
    (fun u hu i j hij => ?_) (fun i t => by simp [hM]) (fun i t => by simp [hM'])
  · have h := ((((P.contDiff i).differentiable (by simp)) t).hasDerivAt.sub_const (p (c i))).deriv
    exact h.trans_ne (P.deriv_ne_zero i t)
  · rw [hij] at h
    exact P.injective (sub_left_inj.1 h)
  · refine (hσB i j hij u hu).trans_le (le_of_eq (congrArg norm ?_))
    simp only [smul_sub]
    abel

/-- **The standard position.**  A link whose classes lie in disjoint balls with centres `p` is
isotopic to every small enough copy of it with the classes on the axis. -/
theorem exists_isotopic_onAxis
    (P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : ι → EuclideanSpace ℝ (Fin 3)) (r : ι → ℝ)
    (hdisj : ∀ i j, c i ≠ c j →
      Disjoint (closedBall (p (c i)) (r (c i))) (closedBall (p (c j)) (r (c j))))
    (hmem : ∀ i t, P i t ∈ closedBall (p (c i)) (r (c i))) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ∃ N : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        P.IsotopicB N ∧ ∀ i t, N i t = axisCentre c i + σ • (P i t - p (c i)) := by
  obtain ⟨v, hv0, hv⟩ := exists_direction_avoiding fun z : Option (Fin n × Fin n) =>
    z.elim (EuclideanSpace.single 0 1) fun z => p (c z.1) - p (c z.2)
  have hpne : ∀ i j, c i ≠ c j → p (c i) - p (c j) ≠ 0 := fun i j hij h => by
    have hr : ∀ k, p (c k) ∈ closedBall (p (c k)) (r (c k)) := fun k =>
      mem_closedBall_self (nonempty_closedBall.1 ⟨_, hmem k 0⟩)
    exact Set.disjoint_left.1 (hdisj i j hij) (hr i) (sub_eq_zero.1 h ▸ hr j)
  have hlne : ∀ i j, c i ≠ c j → (classIndex c i : ℝ) - classIndex c j ≠ 0 := fun i j hij => by
    rw [sub_ne_zero]
    exact_mod_cast classIndex_eq_iff.not.2 hij
  -- the waypoints
  let w : Fin n → EuclideanSpace ℝ (Fin 3) := fun i => (classIndex c i : ℝ) • v
  have hwc : ∀ i j, c i = c j → w i = w j := fun i j h => by
    simp only [w, classIndex_eq_iff.2 h]
  have hac : ∀ i j, c i = c j → axisCentre c i = axisCentre c j := fun i j h => by
    simp only [axisCentre, classIndex_eq_iff.2 h]
  have hmove₁ : ∀ i j, c i ≠ c j → ∀ u : ℝ,
      (1 - u) • (p (c i) - p (c j)) + u • (w i - w j) ≠ 0 := fun i j hij u => by
    simp only [w, ← sub_smul]
    exact segment_ne_zero (hv (some (i, j)) (hpne i j hij)) hv0 (hlne i j hij) u
  have he0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by simp
  have hmove₂ : ∀ i j, c i ≠ c j → ∀ u : ℝ,
      (1 - u) • (w i - w j) + u • (axisCentre c i - axisCentre c j) ≠ 0 := fun i j hij u h => by
    have hd := hlne i j hij
    simp only [w, axisCentre, ← sub_smul] at h
    refine segment_ne_zero (x := ((classIndex c i : ℝ) - classIndex c j) •
      EuclideanSpace.single 0 1) (fun a ha => hv none he0
        (a / ((classIndex c i : ℝ) - classIndex c j)) ?_) hv0 hd (1 - u) ?_
    · show EuclideanSpace.single 0 1 = _
      rw [div_eq_inv_mul, ← smul_smul, ← ha, inv_smul_smul₀ hd]
    · rw [sub_sub_cancel, add_comm]
      exact h
  have hmove₃ : ∀ i j, c i ≠ c j → ∀ u : ℝ,
      (1 - u) • (w i - w j) + u • (w i - w j) ≠ 0 := fun i j hij u => by
    rw [← add_smul, sub_add_cancel, one_smul]
    simp only [w, ← sub_smul]
    exact smul_ne_zero (hlne i j hij) hv0
  obtain ⟨B, hB0, hB⟩ := exists_bound_family (δ := fun _ i t => P i t - p (c i))
    (fun i => (((P.contDiff i).continuous.comp continuous_snd).sub continuous_const))
    (fun _ _ i t => by
      show P i (t + 2 * Real.pi) - p (c i) = P i t - p (c i)
      rw [P.periodic i t])
  have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ i j, c i ≠ c j → 2 * σ * B < ‖w i - w j‖ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : c i = c j
    · exact Filter.Eventually.of_forall fun σ h => absurd hij h
    · have hμ : 0 < ‖w i - w j‖ := norm_pos_iff.2 (by
        simpa using hmove₃ i j hij 0)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ‖w i - w j‖ / (2 * B) by positivity)]
        with σ hσ _
      have := (lt_div_iff₀ (by positivity)).1 hσ.2
      linarith
  filter_upwards [eventually_isotopic_segments (c := c) P p
      (a := fun i => p (c i)) (b := w) (fun i j h => congrArg p h) hwc hmove₁,
    eventually_isotopic_segments (c := c) P p hwc hac hmove₂, exists_onAxis (c := c) P p,
    hsmall, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with σ h₁ h₂ hN hσB hσ
  obtain ⟨N, hNv⟩ := hN
  obtain ⟨M, hPM, hMv⟩ := exists_shrunk P p r hdisj hmem hσ.1 hσ.2.le
  let W : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    ofContDiff (fun i t => w i + σ • (P i t - p (c i)))
      (fun i => contDiff_const.add (((P.contDiff i).sub contDiff_const).const_smul σ))
      (fun i t => by
        show w i + σ • (P i (t + 2 * Real.pi) - p (c i)) = _
        rw [P.periodic i t])
      (fun i t => by
        rw [deriv_scaled (P.contDiff i)]
        exact smul_ne_zero hσ.1.ne' (P.deriv_ne_zero i t))
      (fun i j s t h => by
        by_cases hij : c i = c j
        · rw [hwc i j hij, hij] at h
          exact P.injective
            (sub_left_inj.1 (smul_right_injective _ hσ.1.ne' (add_left_cancel h)))
        · exfalso
          have h' : w i - w j = σ • (P j t - p (c j)) - σ • (P i s - p (c i)) :=
            sub_eq_sub_iff_add_eq_add.2 (by rw [h, add_comm])
          have h2 := hσB i j hij
          rw [h', ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hσ.1] at h2
          have h3 := norm_sub_le (P j t - p (c j)) (P i s - p (c i))
          nlinarith [hB 0 ⟨le_rfl, zero_le_one⟩ i s, hB 0 ⟨le_rfl, zero_le_one⟩ j t, hσ.1])
  exact ⟨N, hPM.trans ((h₁ M W hMv fun i t => rfl).trans (h₂ W N (fun i t => rfl) hNv)), hNv⟩

/-- An isotopy of the sublink on one class, as a family of curves indexed by all components. -/
theorem exists_classCurves {P Q : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (a : ι) (h : ∀ (m : ℕ) (f : Fin m ↪ Fin n), Set.range f = c ⁻¹' {a} →
      (P.sublink f).IsotopicB (Q.sublink f)) :
    ∃ γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, c i = a → ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 i q.2) ∧
        (∀ u, Function.Periodic (γ u i) (2 * Real.pi)) ∧ (∀ u t, deriv (γ u i) t ≠ 0) ∧
        (∀ t, γ 0 i t = P i t) ∧ ∀ t, γ 1 i t = Q i t) ∧
      ∀ u i j s t, c i = a → c j = a → γ u i s = γ u j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  classical
  let f : Fin (Fintype.card {i // c i = a}) ↪ Fin n :=
    (Fintype.equivFin {i // c i = a}).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : Set.range f = c ⁻¹' {a} := by
    ext i
    constructor
    · rintro ⟨k, rfl⟩
      exact ((Fintype.equivFin {i // c i = a}).symm k).2
    · intro hi
      exact ⟨Fintype.equivFin _ ⟨i, hi⟩, by simp [f]⟩
  obtain ⟨F, hF, hF0, hF1⟩ := h _ f hf
  let idx : ∀ i, c i = a → Fin (Fintype.card {i // c i = a}) := fun i hi =>
    Fintype.equivFin _ ⟨i, hi⟩
  have hidx : ∀ i hi, f (idx i hi) = i := fun i hi => by simp [f, idx]
  refine ⟨fun u i t => if hi : c i = a then F u (idx i hi) t else 0, fun i hi => ?_,
    fun u i j s t hi hj hst => ?_⟩
  · simp only [dif_pos hi]
    refine ⟨contMDiff_prod_iff_contDiff.1 (hF _), fun u => (F u).periodic _,
      fun u => (F u).deriv_ne_zero _, fun t => ?_, fun t => ?_⟩
    · rw [hF0]
      exact congrArg (fun k => P k t) (hidx i hi)
    · rw [hF1]
      exact congrArg (fun k => Q k t) (hidx i hi)
  · simp only [dif_pos hi, dif_pos hj] at hst
    obtain ⟨h1, h2⟩ := (F u).injective hst
    exact ⟨by rw [← hidx i hi, h1, hidx j hj], h2⟩

/-- **Uniqueness of split unions.**  Two links whose classes lie in disjoint balls and whose
sublinks on every class are isotopic are isotopic. -/
theorem isotopicB_of_classBalls
    {P Q : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (p : ι → EuclideanSpace ℝ (Fin 3)) (r : ι → ℝ)
    (hdisj : ∀ i j, c i ≠ c j →
      Disjoint (closedBall (p (c i)) (r (c i))) (closedBall (p (c j)) (r (c j))))
    (hP : ∀ i t, P i t ∈ closedBall (p (c i)) (r (c i)))
    (q : ι → EuclideanSpace ℝ (Fin 3)) (s : ι → ℝ)
    (hdisj' : ∀ i j, c i ≠ c j →
      Disjoint (closedBall (q (c i)) (s (c i))) (closedBall (q (c j)) (s (c j))))
    (hQ : ∀ i t, Q i t ∈ closedBall (q (c i)) (s (c i)))
    (hiso : ∀ i (m : ℕ) (f : Fin m ↪ Fin n), Set.range f = c ⁻¹' {c i} →
      (P.sublink f).IsotopicB (Q.sublink f)) : P.IsotopicB Q := by
  choose γ hγ hγinj using fun i => exists_classCurves (c := c) (c i) (hiso i)
  -- one family of curves, read in the class of each component
  let rep : Fin n → Fin n := fun i => (Quotient.mk (Setoid.ker c) i).out
  have hrep : ∀ i, c (rep i) = c i := fun i => Quotient.mk_out (s := Setoid.ker c) i
  have hrep' : ∀ i j, c i = c j → rep i = rep j := fun i j h => by
    simp only [rep, Quotient.sound (s := Setoid.ker c) (show (Setoid.ker c).r i j from h)]
  let δ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    γ (rep i) u i t - ((1 - u) • p (c i) + u • q (c i))
  have hsm : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => δ x.1 i x.2 := fun i =>
    (hγ (rep i) i (hrep i).symm).1.sub (((contDiff_const.sub contDiff_fst).smul
      contDiff_const).add (contDiff_fst.smul contDiff_const))
  have hper : ∀ u i, Function.Periodic (δ u i) (2 * Real.pi) := fun u i t => by
    simp only [δ]
    rw [(hγ (rep i) i (hrep i).symm).2.1 u t]
  obtain ⟨B, hB0, hB⟩ := exists_bound_family (fun i => (hsm i).continuous) fun u _ => hper u
  obtain ⟨σ, ⟨N, hPN, hN⟩, ⟨N', hQN, hN'⟩, hσ⟩ :=
    ((exists_isotopic_onAxis P p r hdisj hP).and ((exists_isotopic_onAxis Q q s hdisj' hQ).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * B) by positivity)))).exists
  refine hPN.trans (IsotopicB.trans ?_ hQN.symm)
  refine isotopicB_of_classFamily (c := c) N N' (δ := δ) (z := fun _ i => axisCentre c i) hσ.1
    hsm (fun u _ => hper u) (fun u _ i t => ?_) (fun u _ i j x y hij h => ?_) hB
    (fun _ => contDiff_const)
    (fun _ i j hij => by simp only [axisCentre, classIndex_eq_iff.2 hij])
    (fun u _ i j hij => ?_) (fun i t => ?_) (fun i t => ?_)
  · have hg : ContDiff ℝ ∞ (γ (rep i) u i) :=
      (hγ (rep i) i (hrep i).symm).1.comp (contDiff_const.prodMk contDiff_id)
    show deriv (fun x => γ (rep i) u i x - ((1 - u) • p (c i) + u • q (c i))) t ≠ 0
    rw [(((hg.differentiable (by simp)) t).hasDerivAt.sub_const _).deriv]
    exact (hγ (rep i) i (hrep i).symm).2.2.1 u t
  · simp only [δ, hrep' i j hij, hij, sub_left_inj] at h
    exact hγinj (rep j) u i j x y (hij.trans (hrep j).symm) (hrep j).symm h
  · refine lt_of_lt_of_le ?_ (one_le_norm_axisCentre_sub hij)
    have := (lt_div_iff₀ (by positivity)).1 hσ.2
    linarith
  · rw [hN]
    simp [δ, (hγ (rep i) i (hrep i).symm).2.2.2.1]
  · rw [hN']
    simp [δ, (hγ (rep i) i (hrep i).symm).2.2.2.2]

/-- **A separated projection.**  A link whose classes lie in disjoint balls is isotopic to a link
with a plane diagram in which curves of different classes do not meet. -/
theorem exists_isotopic_separatedClasses
    (P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : ι → EuclideanSpace ℝ (Fin 3)) (r : ι → ℝ)
    (hdisj : ∀ i j, c i ≠ c j →
      Disjoint (closedBall (p (c i)) (r (c i))) (closedBall (p (c j)) (r (c j))))
    (hmem : ∀ i t, P i t ∈ closedBall (p (c i)) (r (c i))) :
    ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : Diagram.PlaneDiagram n), P.IsotopicB L' ∧ D.IsProjectionOf L' ∧
      ∀ i j s t, D i s = D j t → c i = c j := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_family (δ := fun _ i t => P i t - p (c i))
    (fun i => (((P.contDiff i).continuous.comp continuous_snd).sub continuous_const))
    (fun _ _ i t => by
      show P i (t + 2 * Real.pi) - p (c i) = P i t - p (c i)
      rw [P.periodic i t])
  obtain ⟨σ, ⟨N, hPN, hN⟩, hσ⟩ := ((exists_isotopic_onAxis P p r hdisj hmem).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (8 * B) by positivity))).exists
  -- a regular direction that is nearly vertical
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 2 * |v 0| < v 2} :=
    isOpen_lt (continuous_const.mul (RegularProjection.coord 0).continuous.abs)
      (RegularProjection.coord 2).continuous
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := (RegularProjection.dense_regular_directions (γ := fun i => N i)
    fun i => (N.contDiff i).of_le (WithTop.coe_le_coe.2 le_top)).inter_open_nonempty _ hopen
      ⟨EuclideanSpace.single 2 1, by simp⟩
  have hv' : 2 * |v 0| < v 2 := hv
  have hv0 : (0 : ℝ) < v 2 := lt_of_le_of_lt (by positivity) hv'
  obtain ⟨L', hiso, happ, h1, h2, h3⟩ :=
    RegularProjection.exists_isotopic_shear_regular N hv0.ne' hv1 hv2 hv3
  refine ⟨L', Diagram.PlaneDiagram.ofLink L' h1 h2 h3, hPN.trans hiso,
    Diagram.PlaneDiagram.isProjectionOf_ofLink L' h1 h2 h3, fun i j s t h => ?_⟩
  by_contra hij
  change Diagram.vertProj (L' i s) = Diagram.vertProj (L' j t) at h
  rw [happ, happ] at h
  have hpar := RegularProjection.sub_eq_smul_of_vertProj_shear_eq hv0.ne' h
  -- the difference is nearly horizontal and long, and the direction is nearly vertical
  set e : EuclideanSpace ℝ (Fin 3) := σ • (P i s - p (c i)) - σ • (P j t - p (c j)) with he
  have hdiff : N i s - N j t =
      ((classIndex c i : ℝ) - classIndex c j) • EuclideanSpace.single 0 1 + e := by
    rw [hN, hN, he, axisCentre, axisCentre, sub_smul]
    abel
  have hee : ‖e‖ < 1 / 4 := by
    have h4 := (lt_div_iff₀ (by positivity)).1 hσ.2
    rw [he, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hσ.1]
    have h5 := norm_sub_le (P i s - p (c i)) (P j t - p (c j))
    nlinarith [hB 0 ⟨le_rfl, zero_le_one⟩ i s, hB 0 ⟨le_rfl, zero_le_one⟩ j t, hσ.1]
  have hcoord : ∀ k, |e k| < 1 / 4 := fun k =>
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le e k) hee
  have hl : 1 ≤ |(classIndex c i : ℝ) - classIndex c j| := by
    have h := Int.one_le_abs (show (classIndex c i : ℤ) - classIndex c j ≠ 0 by
      rw [sub_ne_zero]
      exact_mod_cast classIndex_eq_iff.not.2 hij)
    exact_mod_cast h
  have k0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (hdiff.symm.trans hpar)
  have k2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hdiff
  simp at k0 k2
  rw [k2] at k0
  have h6 : |e 2 / v 2 * v 0| ≤ 1 / 4 := by
    rw [abs_mul, abs_div, abs_of_pos hv0, div_mul_eq_mul_div, div_le_iff₀ hv0]
    nlinarith [hcoord 2, abs_nonneg (v 0), abs_nonneg (e 2)]
  rw [← k0] at h6
  have h7 := abs_sub_abs_le_abs_sub ((classIndex c i : ℝ) - classIndex c j) (-e 0)
  rw [sub_neg_eq_add, abs_neg] at h7
  linarith [hcoord 0]

end BatsonSeed

end StandardForms
