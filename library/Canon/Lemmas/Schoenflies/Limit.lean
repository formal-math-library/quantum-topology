/-
Pushing a closed set to infinity by a limit of homeomorphisms.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Pushing a closed set to infinity

This file contains the limiting argument in M. Brown's proof of the generalized Schoenflies
theorem, in a form that needs no compactification: if a closed subset `B` of a proper normed
group `E` can be pushed arbitrarily far away by homeomorphisms of `E` supported arbitrarily close
to `B`, then the complement of `B` is homeomorphic to `E`, by a homeomorphism which is the
identity away from `B`.

* `Schoenflies.exists_seq_of_step`: dependent choice along the natural numbers.
* `Schoenflies.exists_forall_le_norm_imp_lt_norm_apply`: a homeomorphism of a proper normed group
  sends far points far.
* `Schoenflies.exists_homeomorph_compl_of_push`: the limit statement.
-/

open Set Metric Topology

namespace Schoenflies

/-- Dependent choice along the natural numbers: from a start `a0` with `P 0 a0` and a step that
keeps `P` and produces the relation `R`, one gets a whole sequence. -/
theorem exists_seq_of_step {α : Type*} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop) (a0 : α)
    (h0 : P 0 a0) (hstep : ∀ n a, P n a → ∃ b, P (n + 1) b ∧ R n a b) :
    ∃ f : ℕ → α, f 0 = a0 ∧ (∀ n, P n (f n)) ∧ ∀ n, R n (f n) (f (n + 1)) := by
  classical
  let g : (n : ℕ) → {a // P n a} := fun n =>
    Nat.rec (motive := fun n => {a // P n a}) ⟨a0, h0⟩
      (fun n p => ⟨(hstep n p.1 p.2).choose, (hstep n p.1 p.2).choose_spec.1⟩) n
  refine ⟨fun n => (g n).1, rfl, fun n => (g n).2, fun n => ?_⟩
  exact (hstep n (g n).1 (g n).2).choose_spec.2

/-- A homeomorphism of a proper normed group is proper: for every `r` there is `R` such that
points of norm at least `R` are sent to points of norm greater than `r`. -/
theorem exists_forall_le_norm_imp_lt_norm_apply {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (f : E ≃ₜ E) (r : ℝ) : ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → r < ‖f y‖ := by
  have hK : IsCompact (f.symm '' closedBall (0 : E) r) :=
    (isCompact_closedBall 0 r).image f.symm.continuous
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : E)
  refine ⟨R0 + 1, fun y hy => ?_⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hmem : y ∈ f.symm '' closedBall (0 : E) r :=
    ⟨f y, by simpa using hlt, by simp⟩
  have := hR0 hmem
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- One step of the construction: from a homeomorphism `p` which keeps the `ε`-thickening of `B`
outside the ball of radius `n`, the pushing hypothesis gives a homeomorphism `q` agreeing with `p`
off that thickening and a smaller thickening which `q` keeps outside the ball of radius `n + 1`. -/
theorem exists_push_step {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {B : Set E}
    (hB : IsClosed B)
    (hpush : ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, ∃ σ : E ≃ₜ E,
      (∀ y, y ∉ thickening δ B → σ y = y) ∧ ∀ y ∈ B, R ≤ ‖σ y‖)
    (p : E ≃ₜ E) {ε : ℝ} (hε : 0 < ε) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (q : E ≃ₜ E) (ε' : ℝ), 0 < ε' ∧ ε' ≤ ε ∧ ε' ≤ η ∧
      (∀ y, y ∉ thickening ε B → q y = p y) ∧
      ∀ y, y ∈ thickening ε' B → ((n : ℝ) + 1) ≤ ‖q y‖ := by
  obtain ⟨R, hR⟩ := exists_forall_le_norm_imp_lt_norm_apply p ((n : ℝ) + 1)
  obtain ⟨σ, hσ1, hσ2⟩ := hpush ε hε R
  let q : E ≃ₜ E := σ.trans p
  have hqB : ∀ y ∈ B, ((n : ℝ) + 1) < ‖q y‖ := fun y hy => hR _ (hσ2 y hy)
  have hK : IsCompact (q.symm '' closedBall (0 : E) ((n : ℝ) + 1)) :=
    (isCompact_closedBall 0 _).image q.symm.continuous
  have hdisj : Disjoint (q.symm '' closedBall (0 : E) ((n : ℝ) + 1)) B := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzB
    have := hqB _ hzB
    rw [Homeomorph.apply_symm_apply] at this
    rw [mem_closedBall, dist_zero_right] at hz
    linarith
  obtain ⟨d, hd, hdd⟩ := hdisj.exists_thickenings hK hB
  refine ⟨q, min (min ε η) d, by positivity, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), fun y hy => ?_, fun y hy => ?_⟩
  · show p (σ y) = p y
    rw [hσ1 y hy]
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : y ∈ q.symm '' closedBall (0 : E) ((n : ℝ) + 1) :=
      ⟨q y, by simpa using hlt.le, by simp⟩
    have h2 : y ∈ thickening d B := thickening_mono (min_le_right _ _) B hy
    exact Set.disjoint_left.1 hdd (self_subset_thickening hd _ h1) h2


/-- Pushing a closed set to infinity. Let `B` be a closed subset of a proper normed group `E`.
Suppose that for every `δ > 0` and every `R` some homeomorphism of `E` is the identity off the
`δ`-thickening of `B` and moves every point of `B` to norm at least `R`. Then, for every `δ > 0`,
the complement of `B` is homeomorphic to `E` by a homeomorphism which is the identity off the
`δ`-thickening of `B`. -/
theorem exists_homeomorph_compl_of_push {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {B : Set E} (hB : IsClosed B)
    (hpush : ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, ∃ σ : E ≃ₜ E,
      (∀ y, y ∉ thickening δ B → σ y = y) ∧ ∀ y ∈ B, R ≤ ‖σ y‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : ↥Bᶜ ≃ₜ E, ∀ y : ↥Bᶜ, (y : E) ∉ thickening δ B → Φ y = y := by
  classical
  -- the sequence of homeomorphisms and radii
  obtain ⟨f, hf0, hfP, hfR⟩ := exists_seq_of_step
    (P := fun (n : ℕ) (a : (E ≃ₜ E) × ℝ) => 0 < a.2 ∧ a.2 ≤ δ / ((n : ℝ) + 1) ∧
      ∀ y, y ∈ thickening a.2 B → (n : ℝ) ≤ ‖a.1 y‖)
    (R := fun (_ : ℕ) (a b : (E ≃ₜ E) × ℝ) => b.2 ≤ a.2 ∧
      ∀ y, y ∉ thickening a.2 B → b.1 y = a.1 y)
    (Homeomorph.refl E, δ) ⟨hδ, by simp, fun y _ => by simp⟩
    (by
      rintro n ⟨p, ε⟩ ⟨hε, hε', hp⟩
      obtain ⟨q, ε', h1, h2, h3, h4, h5⟩ :=
        exists_push_step hB hpush p hε n (η := δ / ((n : ℝ) + 1 + 1)) (by positivity)
      refine ⟨(q, ε'), ⟨h1, ?_, ?_⟩, h2, h4⟩
      · simpa using h3
      · intro y hy
        simpa using h5 y hy)
  -- radii decrease
  have hmono : ∀ n m, n ≤ m → (f m).2 ≤ (f n).2 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hfR m).1.trans ih
  -- stabilisation
  have hstab : ∀ n m, n ≤ m → ∀ y, y ∉ thickening (f n).2 B → (f m).1 y = (f n).1 y := by
    intro n m hnm y hy
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih]
      exact (hfR m).2 y fun h => hy (thickening_mono (hmono n m hm) B h)
  -- every point off `B` is eventually off the thickenings, uniformly near it
  have hnear : ∀ y : E, y ∉ B → ∃ n : ℕ, ∀ᶠ z in 𝓝 y, z ∉ thickening (f n).2 B := by
    intro y hy
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB.isOpen_compl y hy
    obtain ⟨n, hn⟩ : ∃ n : ℕ, δ / ((n : ℝ) + 1) < ε / 2 := by
      obtain ⟨n, hn⟩ := exists_nat_gt (δ / (ε / 2))
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hn
      nlinarith
    refine ⟨n, ?_⟩
    filter_upwards [ball_mem_nhds y (half_pos hε)] with z hz hzB
    rw [mem_thickening_iff] at hzB
    obtain ⟨b, hb, hzb⟩ := hzB
    have hyb : dist b y < ε := by
      calc dist b y ≤ dist b z + dist z y := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          have h1 : dist z b < ε / 2 := lt_of_lt_of_le hzb ((hfP n).2.1.trans hn.le)
          rw [dist_comm] at h1
          rw [mem_ball] at hz
          linarith
        _ = ε := by ring
    exact hεB (mem_ball.2 hyb) hb
  have hex : ∀ y : ↥Bᶜ, ∃ n : ℕ, (y : E) ∉ thickening (f n).2 B := by
    intro y
    obtain ⟨n, hn⟩ := hnear y y.2
    exact ⟨n, hn.self_of_nhds⟩
  let N : ↥Bᶜ → ℕ := fun y => Nat.find (hex y)
  let F : ↥Bᶜ → E := fun y => (f (N y)).1 y
  have hF : ∀ (y : ↥Bᶜ) (n : ℕ), (y : E) ∉ thickening (f n).2 B → F y = (f n).1 y := by
    intro y n hn
    have h1 := hstab (N y) (max (N y) n) (le_max_left _ _) y (Nat.find_spec (hex y))
    have h2 := hstab n (max (N y) n) (le_max_right _ _) y hn
    exact h1.symm.trans h2
  have hFloc : ∀ y : ↥Bᶜ, ∃ n : ℕ, ∀ᶠ z in 𝓝 y, F z = (f n).1 z := by
    intro y
    obtain ⟨n, hn⟩ := hnear y y.2
    refine ⟨n, ?_⟩
    have := continuous_subtype_val.continuousAt.eventually hn
    filter_upwards [this] with z hz using hF z n hz
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨n, hn⟩ := hFloc y
    have hc : ContinuousAt (fun z : ↥Bᶜ => (f n).1 z) y :=
      ((f n).1.continuous.comp continuous_subtype_val).continuousAt
    exact hc.congr (hn.mono fun z hz => hz.symm)
  have hopen : IsOpenMap F := by
    rw [isOpenMap_iff_nhds_le]
    intro y
    obtain ⟨n, hn⟩ := hFloc y
    have hom : IsOpenMap (fun z : ↥Bᶜ => (f n).1 z) :=
      (f n).1.isOpenMap.comp hB.isOpen_compl.isOpenMap_subtype_val
    have h1 := hom.nhds_le y
    rw [hn.self_of_nhds, Filter.map_congr hn]
    exact h1
  have hinj : Function.Injective F := by
    intro y z hyz
    have hy := hstab (N y) (max (N y) (N z)) (le_max_left _ _) y (Nat.find_spec (hex y))
    have hz := hstab (N z) (max (N y) (N z)) (le_max_right _ _) z (Nat.find_spec (hex z))
    have : (f (max (N y) (N z))).1 y = (f (max (N y) (N z))).1 z := by
      rw [hy, hz]
      exact hyz
    exact Subtype.ext ((f (max (N y) (N z))).1.injective this)
  have hsurj : Function.Surjective F := by
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    have hy : (f n).1.symm z ∉ thickening (f n).2 B := by
      intro h
      have := (hfP n).2.2 _ h
      rw [Homeomorph.apply_symm_apply] at this
      linarith
    have hyB : (f n).1.symm z ∈ Bᶜ := fun h => hy (self_subset_thickening (hfP n).1 B h)
    refine ⟨⟨_, hyB⟩, ?_⟩
    rw [hF ⟨_, hyB⟩ n hy]
    simp
  refine ⟨(Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen,
    fun y hy => ?_⟩
  have h0 : (y : E) ∉ thickening (f 0).2 B := by
    rw [hf0]
    exact hy
  show F y = y
  rw [hF y 0 h0, hf0]
  rfl

end Schoenflies
