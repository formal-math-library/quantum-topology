/-
There are finitely many classes of critical points of bounded degree.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteClasses
import Canon.Lemmas.MonopoleFloer.Reducible.LinePoint

/-!
# Classes of critical points of bounded degree

Above one connection the reducible classes are numbered by the eigenvalues of its Dirac operator,
and a trajectory leads from every eigenvalue to every smaller one.  So a degree which decreases
along trajectories increases with the eigenvalue, and finitely many stable classes have bounded
degree.

## Main results

* `MonopoleFloer.exists_isTrajectory_reducible`: trajectories above one connection.
* `MonopoleFloer.finite_setOf_degree`: finitely many classes of bounded degree.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- If an integer increases with a real number that takes each value at most once and has finitely
many values below each bound, it does so, too. -/
private theorem finite_setOf_le {α : Type*} {S : Set α} {r : α → ℝ} {d : α → ℤ}
    (hr : ∀ κ, {s ∈ S | r s ≤ κ}.Finite) (hi : InjOn r S)
    (hd : ∀ s ∈ S, ∀ s' ∈ S, r s' < r s → d s' < d s) (n : ℤ) : {s ∈ S | d s ≤ n}.Finite := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  obtain ⟨s₁, hs₁, h1⟩ := (hr (r s₀)).exists_minimalFor r _ ⟨s₀, hs₀, le_rfl⟩
  have h2 (s) (hs : s ∈ S) : d s₁ ≤ d s := by
    rcases lt_trichotomy (r s) (r s₁) with h | h | h
    · exact absurd (h1 ⟨hs, h.le.trans hs₁.2⟩ h.le) h.not_ge
    · exact (congrArg d (hi hs hs₁.1 h)).ge
    · exact (hd s hs s₁ hs₁.1 h).le
  refine .of_injOn (f := d) (t := Icc (d s₁) n) (fun s hs => ⟨h2 s hs.1, hs.2⟩)
    (fun s hs s' hs' h => hi hs.1 hs'.1 ?_) (finite_Icc _ _)
  exact le_antisymm (not_lt.1 fun h' => (hd s hs.1 s' hs'.1 h').ne' h)
    (not_lt.1 fun h' => (hd s' hs'.1 s hs.1 h').ne h)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

omit [ConnectedSpace Y] in
/-- Above one connection a trajectory leads **from every eigenvalue to every smaller one**. -/
theorem exists_isTrajectory_reducible {a b : CriticalClass he u q} {c c' : BlownUp Y}
    (hc : a.IsRepresentedBy he u q c) (hc' : b.IsRepresentedBy he u q c') (hr : c.radius = 0)
    (hr' : c'.radius = 0) (h : c'.form = c.form) (hlt : rate he u q c' < rate he u q c) :
    ∃ γ, IsTrajectory he u q a b γ ∧ (∀ t, (γ t).radius = 0) ∧
      ¬ IsConstantModuloGauge (e := e) he u γ := by
  obtain ⟨f, r, φ⟩ := c
  obtain ⟨f', r', ψ⟩ := c'
  obtain rfl : r = 0 := hr
  obtain rfl : r' = 0 := hr'
  obtain rfl : f' = f := h
  refine ⟨_, isTrajectory_linePath hu hu0 hq hc.1 hc'.1 hlt hc hc' (one_ne_zero (α := ℂ)),
    fun _ => rfl, fun h => ?_⟩
  obtain ⟨g, hg, h1⟩ := h 1
  have h2 := congrArg (rate he u q) h1
  have h3 := rate_sumPoint hu hu0 hq hc.1 hc'.1 hlt
  rw [linePath, linePath, rate_gauge hu hu0 hq hg (isConfiguration_sumPoint hu hu0 hq hc.1 hc'.1
    hlt _).1, h3, h3] at h2
  set A := rate he u q ⟨f', 0, φ⟩
  set B := rate he u q ⟨f', 0, ψ⟩
  have h5 : 1 < Real.exp (A - B) := Real.one_lt_exp_iff.2 (sub_pos.2 hlt)
  simp only [mul_one, mul_zero, Real.exp_zero, one_smul, norm_one, one_pow, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le] at h2
  rw [div_eq_div_iff (by positivity) (by norm_num)] at h2
  have h4 : (A - B) * (Real.exp (A - B) ^ 2 - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h | h
  · exact (sub_pos.2 hlt).ne' h
  · nlinarith

/-- There are **finitely many classes of bounded degree**, if the degree decreases along all
trajectories in the boundary that are not boundary obstructed. -/
theorem finite_setOf_degree (ha : IsAdmissiblePerturbation he u q) {deg : CriticalClass he u q → ℤ}
    (h : ∀ {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}, IsTrajectory he u q a b γ →
      (∀ t, (γ t).radius = 0) → ¬ IsConstantModuloGauge (e := e) he u γ →
      ¬ (a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q) → deg b < deg a) (n : ℤ) :
    {a | a ∉ unstableClasses he u q ∧ deg a ≤ n}.Finite ∧
      {a | a ∈ unstableClasses he u q ∧ n ≤ deg a}.Finite := by
  obtain ⟨A, hA, -, hA0⟩ := exists_finite_connections hu hu0 hq ha.1
  have hr : ∃ r : CriticalClass he u q → ℝ, ∀ {s c}, s.IsRepresentedBy he u q c →
      rate he u q c = r s :=
    ⟨Quot.lift (fun c => rate he u q c.1) fun c _ ⟨g, hg, h⟩ =>
      h ▸ (rate_gauge hu hu0 hq hg c.2.1.1).symm, fun ⟨_, h⟩ => h ▸ rfl⟩
  obtain ⟨r, hr⟩ := hr
  have hp {s} (h : s ∈ stableClasses he u q) : 0 < r s := by
    obtain ⟨c, hc, -, h⟩ := h
    rwa [← hr hc]
  have hm {s} (h : s ∈ unstableClasses he u q) : r s < 0 := by
    obtain ⟨c, hc, -, h⟩ := h
    rwa [← hr hc]
  let S (f : Y → Fin 3 → ℝ) : Set (CriticalClass he u q) :=
    {s | ∃ φ : Y → ℍ[ℝ], s.IsRepresentedBy he u q ⟨f, 0, φ⟩}
  have hi (f) : InjOn r (S f) := fun s ⟨φ, hφ⟩ s' ⟨φ', hφ'⟩ h =>
    hφ.eq_of_rate_eq hu hu0 hq ha.1 hφ' (by rw [hr hφ, hr hφ', h])
  have hd (f) (s) (h1 : s ∈ S f) (s') (h1' : s' ∈ S f) (h2 : r s' < r s)
      (h3 : ¬ (s ∈ stableClasses he u q ∧ s' ∈ unstableClasses he u q)) : deg s' < deg s := by
    obtain ⟨φ, hφ⟩ := h1
    obtain ⟨φ', hφ'⟩ := h1'
    obtain ⟨γ, h4, h5, h6⟩ := exists_isTrajectory_reducible hu hu0 hq hφ hφ' rfl rfl rfl
      (by rwa [hr hφ, hr hφ'])
    exact h h4 h5 h6 h3
  have hf (κ : ℝ) : {s : CriticalClass he u q | |r s| ≤ κ}.Finite :=
    (finite_criticalClass hu hu0 hq ha.1 κ).subset fun s hs => by
      obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep s
      exact ⟨c, ⟨hc, rfl⟩, by rwa [hr ⟨hc, rfl⟩]⟩
  constructor
  · refine ((hf 0).union (hA.biUnion (t := fun f => {s ∈ {s ∈ S f | 0 < r s} | deg s ≤ n})
      fun f _ => finite_setOf_le (r := r) (fun κ => (hf κ).subset fun s hs => ?_)
        ((hi f).mono fun s hs => hs.1) (fun s h1 s' h1' h2 => ?_) n)).subset fun s hs => ?_
    · exact (abs_of_pos hs.1.2).trans_le hs.2
    · exact hd f s h1.1 s' h1'.1 h2 fun h => (hm h.2).not_gt h1'.2
    obtain ⟨⟨c, hc⟩, hcs⟩ := Quot.exists_rep s
    have hsc : s.IsRepresentedBy he u q c := ⟨hc, hcs⟩
    by_cases hr0 : c.radius = 0
    · obtain ⟨f, hf, φ, hφ, -⟩ := hA0 s c hsc hr0
      rcases lt_trichotomy (r s) 0 with h | h | h
      · exact absurd ⟨c, hsc, hr0, (hr hsc).trans_lt h⟩ hs.1
      · exact Or.inl (by simp [h])
      · exact Or.inr (mem_biUnion hf ⟨⟨⟨φ, hφ⟩, h⟩, hs.2⟩)
    · have h : rate he u q c * c.radius = 0 := congrArg (fun v : Tangent Y => v.2.1) hc.2
      exact Or.inl (by simp [← hr hsc, (mul_eq_zero.1 h).resolve_right hr0])
  · refine (hA.biUnion (t := fun f => {s ∈ {s ∈ S f | r s < 0} | -deg s ≤ -n})
      fun f _ => finite_setOf_le (r := fun s => -r s) (fun κ => (hf κ).subset fun s hs => ?_)
        (fun s h1 s' h1' h => hi f h1.1 h1'.1 (neg_injective h)) (fun s h1 s' h1' h2 => ?_)
        (-n)).subset fun s hs => ?_
    · exact (abs_of_neg hs.1.2).trans_le hs.2
    · exact neg_lt_neg (hd f s' h1'.1 s h1.1 (neg_lt_neg_iff.1 h2) fun h => (hp h.1).not_gt h1'.2)
    · obtain ⟨c, hc, hr0, h⟩ := hs.1
      obtain ⟨f, hf, φ, hφ, -⟩ := hA0 s c hc hr0
      exact mem_biUnion hf ⟨⟨⟨φ, hφ⟩, hm hs.1⟩, neg_le_neg hs.2⟩

end MonopoleFloer
