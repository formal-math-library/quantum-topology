/-
The length of solutions with the same limit.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.FarLength
import Canon.Lemmas.SeibergWitten.VortexPosition.LimitMoves
import Canon.Lemmas.SeibergWitten.VortexPosition.MultiplePoints
import Canon.Lemmas.SeibergWitten.VortexPosition.Positions
import Canon.Lemmas.SeibergWitten.VortexPosition.SimplePoints
import Canon.Lemmas.SeibergWitten.VortexPosition.SmallPoints

/-!
# The length of solutions with the same limit

The zeros of two sequences of solutions of the Seiberg-Witten equations on the product with the line
converge to the same rigid current. After a move in time the spinors of both have nearly the same
length everywhere.

## Main result

* `SeibergWitten.VortexPosition.exists_forall_abs_norm_sub_le`
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold MeasureTheory
open Metric MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (IsFlatPath IsReebFrame leftMul)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J}
  (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
  (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hJ : IsRegularStructure α J)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card)
  [MeasurableSpace Y] [BorelSpace Y] {E : ℝ}

include hα hn hP hL hJ

section Points

variable {r : ℕ → ℝ} {a : Fin 2 → ℕ → ℝ} {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
  (h : ∀ j, HasThickLimit (P.isLocalFrameOn 0) (P.datum 0).field v 0 α' E r (a j) (z j)
    (R.upper k).1.1 (R.lower k).1.1 (R.current k).toCurrent)
  (hz : ∀ j n, IsThickPath (P.isLocalFrameOn 0) (P.datum 0).field v 0 E (r n) (z j n)) {N : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  (h1 : ∀ j, ∀ η > 0, ∀ᶠ n in atTop, ∀ p : ℝ × Y,
    alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z j n) (p.1 + a j n) p.2 = 0 →
      ∃ q, currentWeight (R.current k).toCurrent q ≠ 0 ∧
        dist (p.1, κ p.2) (q.1, κ q.2) ≤ η / √(r n))

include h hz hκ h1

/-- The lengths near the current. -/
private theorem tendsto_norm_sub_norm {p : ℕ → ℝ × Y} {y : Y}
    (hp : Tendsto (fun n => (p n).2) atTop (𝓝 y))
    (h2 : (∃ t, Tendsto (fun n => (p n).1) atTop (𝓝 t) ∧
        currentWeight (R.current k).toCurrent (t, y) ≠ 0) ∨
      (Tendsto (fun n => (p n).1) atTop atTop ∧ cylinderWeight (R.upper k).1.1 ((0 : ℝ), y) ≠ 0) ∨
      (Tendsto (fun n => (p n).1) atTop atBot ∧
        cylinderWeight (R.lower k).1.1 ((0 : ℝ), y) ≠ 0)) :
    Tendsto (fun n =>
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 0 n) ((p n).1 + a 0 n) (p n).2‖ -
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 1 n) ((p n).1 + a 1 n) (p n).2‖)
      atTop (𝓝 0) := by
  have hF : IsReebFrame o (P.isLocalFrameOn 0) α' v := hP.isReebFrame
  have hα' := hF.isContactForm
  rcases h2 with ⟨t, ht, h2⟩ | ⟨ht, h2⟩ | ⟨ht, h2⟩
  · rcases eq_or_ne (currentWeight (R.current k).toCurrent (t, y)) 1 with h3 | h3
    · exact tendsto_norm_sub_norm_of_currentWeight_eq_one hP R k h hz hκ h1
        (ht.prodMk_nhds hp) h3
    · obtain ⟨D, hD, hy, h4⟩ := (R.current k).exists_mem_of_one_lt hα' (x := (t, y)) (by omega)
      have h5 := ((R.current k).rest_le hα' (isTamedStructure_leftMul hF) D).1
      obtain ⟨i, rfl⟩ := hP.exists_orbit_eq_of_mem hα (R.upper k).1.2.1.1 ((R.upper k).2.trans hL)
        (Finsupp.mem_support_iff.2 (by omega) : D ∈ _)
      obtain ⟨M, hM⟩ := ht.norm.bddAbove_range
      exact tendsto_norm_sub_norm_of_one_lt hα hn hP hL hJ R k hκ h h1 hz (.inl (h4.trans_le h5)) hy
        hp (.inl ⟨by omega, M, fun n => hM ⟨n, rfl⟩⟩)
  · obtain ⟨D, hD, hy⟩ := cylinderWeight_ne_zero_iff.1 h2
    obtain ⟨i, rfl⟩ := hP.exists_orbit_eq_of_mem hα (R.upper k).1.2.1.1 ((R.upper k).2.trans hL) hD
    rcases eq_or_ne ((R.upper k).1.1 (T i).orbit) 1 with h3 | h3
    · exact tendsto_norm_sub_norm_of_orbit_eq_one hP R k h hz hκ h1 hα hL (σ := 1)
        (by simpa using h3) hy hp (by simpa using ht)
    · exact tendsto_norm_sub_norm_of_one_lt hα hn hP hL hJ R k hκ h h1 hz
        (.inl (by have := Finsupp.mem_support_iff.1 hD; omega)) hy hp (.inr (.inl ht))
  · obtain ⟨D, hD, hy⟩ := cylinderWeight_ne_zero_iff.1 h2
    obtain ⟨i, rfl⟩ := hP.exists_orbit_eq_of_mem hα (R.lower k).1.2.1.1 ((R.lower k).2.trans hL) hD
    rcases eq_or_ne ((R.lower k).1.1 (T i).orbit) 1 with h3 | h3
    · exact tendsto_norm_sub_norm_of_orbit_eq_one hP R k h hz hκ h1 hα hL (σ := -1)
        (by simpa using h3) hy hp (by simpa using ht)
    · exact tendsto_norm_sub_norm_of_one_lt hα hn hP hL hJ R k hκ h h1 hz
        (.inr (by have := Finsupp.mem_support_iff.1 hD; omega)) hy hp (.inr (.inr ht))

/-- The lengths at a sequence of points, for a subsequence. -/
private theorem exists_subseq_tendsto (p : ℕ → ℝ × Y) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n => ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 0 (φ n))
        ((p (φ n)).1 + a 0 (φ n)) (p (φ n)).2‖ -
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 1 (φ n))
        ((p (φ n)).1 + a 1 (φ n)) (p (φ n)).2‖) atTop (𝓝 0) := by
  have hF : IsReebFrame o (P.isLocalFrameOn 0) α' v := hP.isReebFrame
  have hdir := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have hn1 (q : Y) := dotProduct_direction_self (P.isLocalFrameOn 0) (P.datum 0).field
    ((P.datum 0).field_ne_zero q)
  have hr := (h 0).tendsto_atTop
  by_cases hC : ∀ C > 0, ∀ᶠ n in atTop, ∀ j (q : ℝ × Y),
      alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z j n) (q.1 + a j n) q.2 = 0 →
        C / √(r n) < dist ((p n).1, κ (p n).2) (q.1, κ q.2)
  · -- far from the zeros
    have h2 (j : Fin 2) : Tendsto (fun n =>
        ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z j n) ((p n).1 + a j n) (p n).2‖)
        atTop (𝓝 1) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨C, hC0, h3⟩ := exists_abs_norm_sub_one_le hdir hn1 hF.contMDiff hF.dotProduct_self
        contMDiff_const hκ.1 E (half_pos hε)
      filter_upwards [hC C hC0, hr.eventually_ge_atTop C] with n h4 h5
      refine (h3 (r n) h5 (z j n) (hz j n) _ _ fun s x h0 => ?_).trans_lt (half_lt_self hε)
      have h6 := h4 j (s - a j n, x) (by simpa using h0)
      have h7 : (p n).1 - (s - a j n) = (p n).1 + a j n - s := by ring
      rwa [Prod.dist_eq, Real.dist_eq, h7, ← Real.dist_eq] at h6
    exact ⟨id, strictMono_id, by simpa using (h2 0).sub (h2 1)⟩
  · -- near zeros
    obtain ⟨C, hC⟩ := not_forall.1 hC
    obtain ⟨hC0, hC⟩ := Classical.not_imp.1 hC
    obtain ⟨j, h2⟩ : ∃ j, ∃ᶠ n in atTop, ∃ q : ℝ × Y,
        alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z j n) (q.1 + a j n) q.2 = 0 ∧
          dist ((p n).1, κ (p n).2) (q.1, κ q.2) ≤ C / √(r n) := by
      by_contra h3
      exact hC ((eventually_all.2 fun j => not_frequently.1 (not_exists.1 h3 j)).mono
        fun n h4 j q hq => not_le.1 fun h5 => h4 j ⟨q, hq, h5⟩)
    obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop h2
    choose q hq hpq using h3
    obtain ⟨ψ, hψ, y, h4, h5⟩ := (h j).exists_tendsto hF.isContactForm hφ (q := q) fun n => by
      change ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z j (φ n))
        ((q n).1 + a j (φ n)) (q n).2‖ ^ 2 < 3 / 4
      rw [hq n]
      norm_num
    have hχ := hφ.comp hψ
    have h6 : Tendsto (fun n => C / √(r (φ (ψ n)))) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (hr.comp hχ.tendsto_atTop))
    have h7 : Tendsto (fun n => (p (φ (ψ n))).1 - (q (ψ n)).1) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (le_max_left _ _).trans (hpq (ψ n))) h6
    have h8 : Tendsto (fun n => (p (φ (ψ n))).2) atTop (𝓝 y) := by
      refine (hκ.1.continuous.isClosedEmbedding hκ.2.1).tendsto_nhds_iff.2 ?_
      refine (tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (le_max_right _ _).trans (hpq (ψ n))) h6)).2 ((hκ.1.continuous.tendsto y).comp h4)
    refine ⟨φ ∘ ψ, hχ, tendsto_norm_sub_norm hα hn hP hL hJ R k (r := r ∘ φ ∘ ψ)
      (a := fun j n => a j (φ (ψ n))) (z := fun j => z j ∘ φ ∘ ψ) (p := p ∘ φ ∘ ψ)
      (fun j => by simpa using (h j).comp_add hF hχ tendsto_const_nhds) (fun j n => hz j _) hκ
      (fun j η hη => hχ.tendsto_atTop.eventually (h1 j η hη)) h8 ?_⟩
    exact h5.imp (fun ⟨t, ht, h0⟩ => ⟨t, by simpa using ht.add h7, h0⟩)
      (.imp (fun ⟨ht, h0⟩ => ⟨by simpa using ht.atTop_add h7, h0⟩)
        fun ⟨ht, h0⟩ => ⟨by simpa using ht.atBot_add h7, h0⟩)

end Points

/-- **Trajectories with the same limit** have nearly the same length, after a move in time. -/
theorem exists_forall_abs_norm_sub_le {r a a' : ℕ → ℝ} {z z' : ℕ → ℝ → MonopoleFloer.Field Y}
    (h : HasThickLimit (P.isLocalFrameOn 0) (P.datum 0).field v 0 α' E r a z (R.upper k).1.1
      (R.lower k).1.1 (R.current k).toCurrent)
    (h' : HasThickLimit (P.isLocalFrameOn 0) (P.datum 0).field v 0 α' E r a' z' (R.upper k).1.1
      (R.lower k).1.1 (R.current k).toCurrent) : ∃ s : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t y,
        |‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z n) (t + s n) y‖ -
          ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z' n) t y‖| ≤ ε := by
  have hF : IsReebFrame o (P.isLocalFrameOn 0) α' v := hP.isReebFrame
  obtain ⟨N, κ, hκ, hκ', hκ''⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := Y)
  have hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y) :=
    ⟨hκ, hκ'.injective, hκ''⟩
  obtain ⟨s, hs, h1⟩ := exists_forall_dist_le hα hn hP hL hJ R k h hκ
  obtain ⟨s', hs', h1'⟩ := exists_forall_dist_le hα hn hP hL hJ R k h' hκ
  refine ⟨fun n => a n + s n - (a' n + s' n), fun ε hε => ?_⟩
  by_contra h2
  simp only [not_eventually, not_forall, not_le] at h2
  obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop
    (h2.and_eventually (h.eventually_isThickPath.and h'.eventually_isThickPath))
  choose t y h4 using fun n => (h3 n).1
  obtain ⟨ψ, hψ, h5⟩ := exists_subseq_tendsto hα hn hP hL hJ R k (r := r ∘ φ)
    (a := ![fun n => a (φ n) + s (φ n), fun n => a' (φ n) + s' (φ n)]) (z := ![z ∘ φ, z' ∘ φ])
    (Fin.forall_fin_two.2 ⟨h.comp_add hF hφ (hs.comp hφ.tendsto_atTop),
      h'.comp_add hF hφ (hs'.comp hφ.tendsto_atTop)⟩)
    (Fin.forall_fin_two.2 ⟨fun n => (h3 n).2.1, fun n => (h3 n).2.2⟩) hκ
    (Fin.forall_fin_two.2 ⟨fun η hη => hφ.tendsto_atTop.eventually (h1 η hη),
      fun η hη => hφ.tendsto_atTop.eventually (h1' η hη)⟩)
    fun n => (t n - (a' (φ n) + s' (φ n)), y n)
  obtain ⟨n, h6⟩ := (h5.norm.eventually_lt_const (norm_zero.trans_lt hε)).exists
  have h7 := h4 (ψ n)
  have h8 : t (ψ n) - (a' (φ (ψ n)) + s' (φ (ψ n))) + (a (φ (ψ n)) + s (φ (ψ n))) =
      t (ψ n) + (a (φ (ψ n)) + s (φ (ψ n)) - (a' (φ (ψ n)) + s' (φ (ψ n)))) := by ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, h8, sub_add_cancel,
    Real.norm_eq_abs] at h6
  exact h6.not_gt h7

end SeibergWitten.VortexPosition
