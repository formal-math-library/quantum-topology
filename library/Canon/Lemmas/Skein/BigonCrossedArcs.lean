/-
Crossed arcs of the bigon stay crossed under isotopy of diagrams and have a double point.
-/
import Canon.Lemmas.Skein.BigonCrossingPosition
import Canon.Lemmas.Skein.TangleComponents
import Canon.Lemmas.Skein.Punctured.Planar

/-!
# Crossed arcs of the bigon

A tangle over the strip `[0, 1] × ℝ` is crossed if two of its components join the two edges and
the order of their end points on the left edge is opposite to the order on the right edge.  In a
deformation through diagrams the end points on one edge never meet, so crossed tangles stay
crossed; and the shadows of two such components meet, so the diagram has a double point.

## Main statements

* `Skein.Bigon.IsCrossedTangle.of_deformation`: crossed tangles stay crossed.
* `Skein.Bigon.IsCrossedTangle.doublePoints_nonempty`: crossed tangles have double points.
* `Skein.Bigon.isCrossedTangle_crossDiagram`: the crossing of two arcs is crossed.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Bigon

/-- The set `B` of points of the thickened strip has two different components that join the two
edges, the one that is first on the left edge being last on the right edge. -/
def IsCrossedTangle (B : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)) : Prop :=
  ∃ p q p' q' : (Icc (0 : ℝ) 1 × ℝ) × ℝ, Joined B p q ∧ Joined B p' q' ∧ ¬ Joined B p p' ∧
    (p.1.1 : ℝ) = 0 ∧ (p'.1.1 : ℝ) = 0 ∧ (q.1.1 : ℝ) = 1 ∧ (q'.1.1 : ℝ) = 1 ∧
    p.1.2 < p'.1.2 ∧ q'.1.2 < q.1.2

/-- A continuous function on `[0, 1]` with values among `0` and `1` is constant. -/
theorem eq_of_mem_zero_one {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, f u = 0 ∨ f u = 1) : f 1 = f 0 := by
  by_contra hne
  obtain ⟨u, hu, e⟩ : ∃ u ∈ Icc (0 : ℝ) 1, f u = 1 / 2 := by
    rcases h 0 (left_mem_Icc.2 zero_le_one) with h0 | h0 <;>
      rcases h 1 (right_mem_Icc.2 zero_le_one) with h1 | h1
    · exact absurd (h1.trans h0.symm) hne
    · exact intermediate_value_Icc zero_le_one hf ⟨by linarith, by linarith⟩
    · exact intermediate_value_Icc' zero_le_one hf ⟨by linarith, by linarith⟩
    · exact absurd (h1.trans h0.symm) hne
  rcases h u hu with h' | h' <;> linarith

/-- A continuous function on `[0, 1]` without zeros that starts negative stays negative. -/
theorem neg_of_forall_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, f u ≠ 0) (h0 : f 0 < 0) : f 1 < 0 := by
  by_contra h1
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc zero_le_one hf ⟨h0.le, not_lt.1 h1⟩
  exact h u hu e

/-- **Crossed tangles stay crossed** in a deformation through diagrams. -/
theorem IsCrossedTangle.of_deformation {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hsm : IsSmoothBandDeformation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c a)
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, IsDiagramPosition ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (c u) (a u))
    (h : IsCrossedTangle (bandSystemSet (c 0) (a 0))) :
    IsCrossedTangle (bandSystemSet (c 1) (a 1)) := by
  obtain ⟨p, q, p', q', hpq, hpq', hpp', hp0, hp'0, hq1, hq'1, hlt, hlt'⟩ := h
  have h0 := hT 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hT 1 (right_mem_Icc.2 zero_le_one)
  have hend : ∀ x ∈ bandSystemSet (c 0) (a 0), ((x.1.1 : ℝ) = 0 ∨ (x.1.1 : ℝ) = 1) →
      ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), x ∈ a 0 j '' bandRect ∧ x.1 = (a 0 j (t, 0)).1 := by
    intro x hx hb
    obtain ⟨j, t, ht, s, hs, rfl⟩ := h0.1.exists_end_of_mem_boundary hx (by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨(mem_boundary_strip_iff _).2 hb, trivial⟩)
    refine ⟨j, t, ht, ⟨(t, s), ⟨?_, hs⟩, rfl⟩, (h0.1.2.1 j t ht s hs).2⟩
    rcases ht with rfl | rfl <;> norm_num
  obtain ⟨i, t, ht, hpi, ep⟩ := hend p hpq.mem_left (Or.inl hp0)
  obtain ⟨i₂, t₂, ht₂, hqi, eq⟩ := hend q hpq.mem_right (Or.inr hq1)
  obtain ⟨i', t', ht', hpi', ep'⟩ := hend p' hpq'.mem_left (Or.inl hp'0)
  obtain ⟨i₃, t₃, ht₃, hqi', eq'⟩ := hend q' hpq'.mem_right (Or.inr hq'1)
  have same : ∀ {x : (Icc (0 : ℝ) 1 × ℝ) × ℝ} {j j' : Fin m}, x ∈ a 0 j '' bandRect →
      x ∈ a 0 j' '' bandRect → j = j' := by
    rintro x j j' ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    exact (h0.1.1.2.2.2.1 j' j z' hz' z hz e).1.symm
  obtain rfl : i = i₂ := same (h0.1.mem_arc_of_joined hpi hpq) hqi
  obtain rfl : i' = i₃ := same (h0.1.mem_arc_of_joined hpi' hpq') hqi'
  have hii' : i ≠ i' := fun e => hpp' (h0.1.joined_of_mem_arc hpi (e ▸ hpi'))
  let X : Fin m → ℝ → ℝ → ℝ := fun j t u => ((a u j (t, 0)).1.1 : ℝ)
  let Y : Fin m → ℝ → ℝ → ℝ := fun j t u => (a u j (t, 0)).1.2
  have hrect : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → (t, (0 : ℝ)) ∈ bandRect := by
    intro t ht
    refine ⟨?_, by norm_num⟩
    rcases ht with rfl | rfl <;> norm_num
  have hcont : ∀ j {t : ℝ}, t ∈ ({0, 1} : Set ℝ) →
      ContinuousOn (X j t) (Icc 0 1) ∧ ContinuousOn (Y j t) (Icc 0 1) := by
    intro j t ht
    have hc : ContinuousOn (fun u : ℝ => a u j (t, 0)) (Icc 0 1) :=
      (hsm.2 j).continuousOn.comp (f := fun u : ℝ => (u, (t, (0 : ℝ))))
        (continuous_id.prodMk continuous_const).continuousOn
        fun u _ => ⟨mem_univ _, hrect ht⟩
    exact ⟨(continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).comp_continuousOn hc,
      (continuous_snd.comp continuous_fst).comp_continuousOn hc⟩
  have hbd : ∀ j {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → ∀ u ∈ Icc (0 : ℝ) 1,
      X j t u = 0 ∨ X j t u = 1 := fun j t ht u hu =>
    (mem_boundary_strip_iff _).1 ((hT u hu).1.2.1 j t ht 0 (by norm_num)).1
  have hX : ∀ j {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → ∀ u ∈ Icc (0 : ℝ) 1, X j t u = X j t 0 := by
    intro j t ht u hu
    have hc : ContinuousOn (fun v => X j t (u * v)) (Icc 0 1) :=
      (hcont j ht).1.comp (continuousOn_const.mul continuousOn_id) fun v hv =>
        ⟨mul_nonneg hu.1 hv.1, mul_le_one₀ hu.2 hv.1 hv.2⟩
    have := eq_of_mem_zero_one hc fun v hv =>
      hbd j ht (u * v) ⟨mul_nonneg hu.1 hv.1, mul_le_one₀ hu.2 hv.1 hv.2⟩
    simpa using this
  have hne : ∀ {s s' : ℝ}, s ∈ ({0, 1} : Set ℝ) → s' ∈ ({0, 1} : Set ℝ) → ∀ {k k' : Fin m},
      k ≠ k' → X k s 0 = X k' s' 0 → ∀ u ∈ Icc (0 : ℝ) 1, Y k s u - Y k' s' u ≠ 0 := by
    intro s s' hs hs' k k' hkk' e u hu h
    have he : coreShadow (c u) (a u) (Sum.inr k) s = coreShadow (c u) (a u) (Sum.inr k') s' :=
      Prod.ext (Subtype.ext ((hX k hs u hu).trans (e.trans (hX k' hs' u hu).symm)))
        (sub_eq_zero.1 h)
    exact ((hT u hu).2.2.2.2.2 (Sum.inr k) (Sum.inr k') s (hrect hs).1 s' (hrect hs').1
      (fun h' => hkk' (Sum.inr.inj (congrArg Prod.fst h'))) he).1
      ((hT u hu).1.2.1 k s hs 0 (by norm_num)).1
  have e0 : X i t 0 = X i' t' 0 := by
    change ((a 0 i (t, 0)).1.1 : ℝ) = ((a 0 i' (t', 0)).1.1 : ℝ)
    rw [← ep, ← ep', hp0, hp'0]
  have e1 : X i' t₃ 0 = X i t₂ 0 := by
    change ((a 0 i' (t₃, 0)).1.1 : ℝ) = ((a 0 i (t₂, 0)).1.1 : ℝ)
    rw [← eq', ← eq, hq'1, hq1]
  have s0 : Y i t 1 - Y i' t' 1 < 0 :=
    neg_of_forall_ne_zero ((hcont i ht).2.sub (hcont i' ht').2) (hne ht ht' hii' e0)
      (by change (a 0 i (t, 0)).1.2 - (a 0 i' (t', 0)).1.2 < 0; rw [← ep, ← ep']; linarith)
  have s1 : Y i' t₃ 1 - Y i t₂ 1 < 0 :=
    neg_of_forall_ne_zero ((hcont i' ht₃).2.sub (hcont i ht₂).2) (hne ht₃ ht₂ hii'.symm e1)
      (by change (a 0 i' (t₃, 0)).1.2 - (a 0 i (t₂, 0)).1.2 < 0; rw [← eq, ← eq']; linarith)
  have hmem : ∀ j {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → a 1 j (t, 0) ∈ a 1 j '' bandRect :=
    fun j t ht => mem_image_of_mem _ (hrect ht)
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨a 1 i (t, 0), a 1 i (t₂, 0), a 1 i' (t', 0), a 1 i' (t₃, 0),
    h1.1.joined_of_mem_arc (hmem i ht) (hmem i ht₂),
    h1.1.joined_of_mem_arc (hmem i' ht') (hmem i' ht₃), fun hj => hii' ?_, ?_, ?_, ?_, ?_,
    sub_neg.1 s0, sub_neg.1 s1⟩
  · obtain ⟨z, hz, e⟩ := h1.1.mem_arc_of_joined (hmem i ht) hj
    exact (h1.1.1.2.2.2.1 i i' z hz _ (hrect ht') e).1
  · exact (hX i ht 1 one).trans (by change ((a 0 i (t, 0)).1.1 : ℝ) = 0; rw [← ep, hp0])
  · exact (hX i' ht' 1 one).trans (by change ((a 0 i' (t', 0)).1.1 : ℝ) = 0; rw [← ep', hp'0])
  · exact (hX i ht₂ 1 one).trans (by change ((a 0 i (t₂, 0)).1.1 : ℝ) = 1; rw [← eq, hq1])
  · exact (hX i' ht₃ 1 one).trans (by change ((a 0 i' (t₃, 0)).1.1 : ℝ) = 1; rw [← eq', hq'1])

/-- Two points of one arc of a diagram are joined by a path of points of the tangle. -/
theorem exists_shadowPath {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsDiagramPosition ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {x y : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hxy : Joined (bandSystemSet c a) x y) (hx : (x.1.1 : ℝ) = 0) (hy : (y.1.1 : ℝ) = 1) :
    ∃ γ : ℝ → (Icc (0 : ℝ) 1 × ℝ), ContinuousOn γ (Icc 0 1) ∧ γ 0 = x.1 ∧ γ 1 = y.1 ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∃ w, (γ r, w) ∈ bandSystemSet c a ∧
        Joined (bandSystemSet c a) x (γ r, w)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, (((γ r).1 : ℝ) = 0 → γ r = x.1) ∧
        (((γ r).1 : ℝ) = 1 → γ r = y.1)) := by
  have hend : ∀ z ∈ bandSystemSet c a, ((z.1.1 : ℝ) = 0 ∨ (z.1.1 : ℝ) = 1) →
      ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), z ∈ a j '' bandRect ∧ z.1 = (a j (t, 0)).1 := by
    intro z hz hb
    obtain ⟨j, t, ht, s, hs, rfl⟩ := h.1.exists_end_of_mem_boundary hz (by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨(mem_boundary_strip_iff _).2 hb, trivial⟩)
    refine ⟨j, t, ht, ⟨(t, s), ⟨?_, hs⟩, rfl⟩, (h.1.2.1 j t ht s hs).2⟩
    rcases ht with rfl | rfl <;> norm_num
  obtain ⟨i, t, ht, hxi, ex⟩ := hend x hxy.mem_left (Or.inl hx)
  obtain ⟨i₂, t₂, ht₂, hyi, ey⟩ := hend y hxy.mem_right (Or.inr hy)
  obtain rfl : i = i₂ := by
    obtain ⟨z, hz, rfl⟩ := hyi
    obtain ⟨z', hz', e⟩ := h.1.mem_arc_of_joined hxi hxy
    exact (h.1.1.2.2.2.1 i i₂ z' hz' z hz e).1
  have htt : t ≠ t₂ := by
    rintro rfl
    rw [ex] at hx
    rw [ey] at hy
    linarith
  let f : ℝ → ℝ := fun r => t + r * (t₂ - t)
  have hf : ∀ r ∈ Icc (0 : ℝ) 1, (f r, (0 : ℝ)) ∈ bandRect := fun r hr => by
    refine ⟨?_, by norm_num⟩
    rcases ht with rfl | rfl <;> rcases ht₂ with rfl | rfl <;>
      first | exact absurd rfl htt | exact ⟨by simp only [f]; linarith [hr.1, hr.2],
        by simp only [f]; linarith [hr.1, hr.2]⟩
  refine ⟨fun r => (a i (f r, 0)).1, ?_, ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · exact continuous_fst.comp_continuousOn ((h.1.1.2.1 i).continuousOn.comp
      ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
        continuous_const).continuousOn hf)
  · simp only [f, zero_mul, add_zero]
    exact ex.symm
  · simp only [f, one_mul, add_sub_cancel]
    exact ey.symm
  · exact ⟨(a i (f r, 0)).2, Or.inr (mem_iUnion.2 ⟨i, _, hf r hr, rfl⟩),
      h.1.joined_of_mem_arc hxi (mem_image_of_mem _ (hf r hr))⟩
  · have key : ((a i (f r, 0)).1.1 : ℝ) = 0 ∨ ((a i (f r, 0)).1.1 : ℝ) = 1 →
        f r = t ∨ f r = t₂ := fun hb => by
      have := (h.1.1.2.2.2.2.1 i _ (hf r hr)).1 (by
        rw [ModelWithCorners.boundary_of_boundaryless_right]
        exact ⟨(mem_boundary_strip_iff _).2 hb, trivial⟩)
      rcases ht with rfl | rfl <;> rcases ht₂ with rfl | rfl <;>
        first | exact absurd rfl htt | exact this | exact this.symm
    constructor <;> intro hb <;> beta_reduce at hb ⊢
    · rcases key (Or.inl hb) with e | e
      · rw [e, ex]
      · exfalso
        rw [e, ← ey] at hb
        linarith
    · rcases key (Or.inr hb) with e | e
      · exfalso
        rw [e, ← ex] at hb
        linarith
      · rw [e, ey]

/-- **Crossed tangles have double points**: the shadows of the two components meet. -/
theorem IsCrossedTangle.doublePoints_nonempty {L : Type*}
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L}
    (hT : T.IsInDiagramPosition)
    (h : IsCrossedTangle T.1.1) : T.doublePoints.Nonempty := by
  obtain ⟨n, m, c, a, σ, hd, e⟩ := hT
  obtain ⟨p, q, p', q', hpq, hpq', hpp', hp0, hp'0, hq1, hq'1, hlt, hlt'⟩ := h
  have eB : T.1.1 = bandSystemSet c a := congrArg Prod.fst e
  rw [eB] at hpq hpq' hpp'
  obtain ⟨γ, hγ, γ0, γ1, hγB, hγb⟩ := exists_shadowPath hd hpq hp0 hq1
  obtain ⟨δ, hδ, δ0, δ1, hδB, hδb⟩ := exists_shadowPath hd hpq' hp'0 hq'1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ r ∈ Icc (0 : ℝ) 1, |(γ r).2| < M ∧ |(δ r).2| < M := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_snd.comp_continuousOn hγ)
    obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_snd.comp_continuousOn hδ)
    refine ⟨max C C' + 1, fun r hr => ⟨?_, ?_⟩⟩
    · exact lt_of_le_of_lt ((hC r hr).trans (le_max_left _ _)) (lt_add_one _)
    · exact lt_of_le_of_lt ((hC' r hr).trans (le_max_right _ _)) (lt_add_one _)
  set d : ℝ → ℝ := fun s => max 0 (min 1 (3 * s - 1)) with hddef
  have hd01 : ∀ s, d s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hdc : Continuous d := by fun_prop
  -- the path from `(1, -M)` up to `q'`, back along the second component, and up to `(0, M)`
  let Q : ℝ → ℝ × ℝ := fun s => (((δ (1 - d s)).1 : ℝ),
    (δ (1 - d s)).2 - max 0 (1 - 3 * s) * (q'.1.2 + M) + max 0 (3 * s - 2) * (M - p'.1.2))
  let P : ℝ → ℝ × ℝ := fun s => (((γ s).1 : ℝ), (γ s).2)
  have hdm : ∀ s, 1 - d s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [(hd01 s).2], by linarith [(hd01 s).1]⟩
  have hδd : Continuous fun s => δ (1 - d s) := hδ.comp_continuous (by fun_prop) hdm
  have hQc : Continuous Q :=
    (continuous_subtype_val.comp (continuous_fst.comp hδd)).prodMk
      (((continuous_snd.comp hδd).sub (by fun_prop)).add (by fun_prop))
  have hPc : ContinuousOn P (Icc 0 1) :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp_continuousOn hγ
  have bp := hM 0 (left_mem_Icc.2 zero_le_one)
  have bq := hM 1 (right_mem_Icc.2 zero_le_one)
  rw [γ0, δ0] at bp
  rw [γ1, δ1] at bq
  have hdl : ∀ s : ℝ, s ≤ 1 / 3 → d s = 0 := fun s hs =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hdr : ∀ s : ℝ, 2 / 3 ≤ s → d s = 1 := fun s hs => by
    simp only [hddef]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have Q0 : Q 0 = (1, -M) := by
    simp only [Q, hdl 0 (by norm_num), sub_zero, δ1, hq'1]
    norm_num
  have Q1 : Q 1 = (0, M) := by
    simp only [Q, hdr 1 (by norm_num), sub_self, δ0, hp'0]
    norm_num
  obtain ⟨r, hr, s, hs, hPQ⟩ := Punctured.exists_eq_of_crossing (p := P) (q := Q) hPc
    hQc.continuousOn
    (fun s _ => by
      simp only [P, γ0, γ1, hp0, hq1, Q]
      exact (δ (1 - d s)).1.2)
    (fun r hr => by
      simp only [Q0, Q1, P]
      exact ⟨(abs_lt.1 (hM r hr).1).1.le, (abs_lt.1 (hM r hr).1).2.le⟩)
  have ex : ((γ r).1 : ℝ) = (δ (1 - d s)).1 := congrArg Prod.fst hPQ
  have ey : (γ r).2 =
      (δ (1 - d s)).2 - max 0 (1 - 3 * s) * (q'.1.2 + M) + max 0 (3 * s - 2) * (M - p'.1.2) :=
    congrArg Prod.snd hPQ
  have hzero : max 0 (1 - 3 * s) = 0 ∧ max 0 (3 * s - 2) = 0 := by
    constructor
    · refine max_eq_left (not_lt.1 fun hl => ?_)
      rw [hdl s (by linarith), sub_zero, δ1] at ex ey
      have := (hγb r hr).2 (ex.trans hq'1)
      rw [this, max_eq_left (by linarith : 3 * s - 2 ≤ 0), zero_mul, add_zero,
        max_eq_right hl.le] at ey
      nlinarith [(abs_lt.1 bq.2).1]
    · refine max_eq_left (not_lt.1 fun hl => ?_)
      rw [hdr s (by linarith), sub_self, δ0] at ex ey
      have := (hγb r hr).1 (ex.trans hp'0)
      rw [this, max_eq_left (by linarith : 1 - 3 * s ≤ 0), zero_mul, sub_zero,
        max_eq_right hl.le] at ey
      nlinarith [(abs_lt.1 bp.2).2]
  rw [hzero.1, hzero.2, zero_mul, zero_mul, sub_zero, add_zero] at ey
  have ez : γ r = δ (1 - d s) := Prod.ext (Subtype.ext ex) ey
  obtain ⟨w, hw, jw⟩ := hγB r hr
  obtain ⟨w', hw', jw'⟩ := hδB (1 - d s) (hdm s)
  rw [← ez] at hw' jw'
  have gap : ∀ v v' : ℝ, v ≤ v' → (γ r, v) ∈ bandSystemSet c a →
      (γ r, v') ∈ bandSystemSet c a →
      ¬ Joined (bandSystemSet c a) (γ r, v) (γ r, v') → T.doublePoints.Nonempty := by
    intro v v' hvv hv hv' hn
    obtain ⟨k, hk, hkn⟩ : ∃ k ∈ Icc v v', (γ r, k) ∉ bandSystemSet c a := by
      by_contra hall
      push Not at hall
      refine hn (Joined.of_isPreconnected (Q := (fun k => (γ r, k)) '' Icc v v')
        (isPreconnected_Icc.image _ (by fun_prop)) ?_ ⟨v, left_mem_Icc.2 hvv, rfl⟩
        ⟨v', right_mem_Icc.2 hvv, rfl⟩)
      rintro _ ⟨k, hk, rfl⟩
      exact hall k hk
    refine ⟨γ r, v, k, v', lt_of_le_of_ne hk.1 ?_, lt_of_le_of_ne hk.2 ?_, eB ▸ hv, eB ▸ hkn,
      eB ▸ hv'⟩
    · rintro rfl
      exact hkn hv
    · rintro rfl
      exact hkn hv'
  have hn : ¬ Joined (bandSystemSet c a) (γ r, w) (γ r, w') := fun hj =>
    hpp' ((jw.trans hj).trans jw'.symm)
  rcases le_total w w' with hle | hle
  · exact gap w w' hle hw hw' hn
  · exact gap w' w hle hw' hw fun hj => hn hj.symm

/-- A ribbon over a graph of the strip is compact and preconnected. -/
theorem isCompact_isPreconnected_ribbon {W G : ℝ → ℝ} (hW : Continuous W) (hG : Continuous G) :
    IsCompact (ribbon (fun s => s) W G) ∧ IsPreconnected (ribbon (fun s => s) W G) := by
  have e : ribbon (fun s => s) W G =
      (fun z : ℝ × ℝ => ((((⟨xi z.1, xi_nonneg _, xi_le_one _⟩ : Icc (0 : ℝ) 1), W z.1)),
        G z.1 + z.2)) '' (Icc (-8) 8 ×ˢ Icc (-(1 / 4)) (1 / 4)) := by
    ext x
    constructor
    · rintro ⟨s, hs, e0, e1, e2⟩
      refine ⟨(s, x.2 - G s), ⟨hs, abs_le.1 e2⟩, ?_⟩
      exact Prod.ext (Prod.ext (Subtype.ext e0.symm) e1.symm) (add_sub_cancel _ _)
    · rintro ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      refine ⟨s, hs, rfl, rfl, ?_⟩
      rw [add_sub_cancel_left]
      exact abs_le.2 hw
  have hc : Continuous fun z : ℝ × ℝ => ((((⟨xi z.1, xi_nonneg _, xi_le_one _⟩ :
      Icc (0 : ℝ) 1), W z.1)), G z.1 + z.2) :=
    (((contDiff_xi.continuous.comp continuous_fst).subtype_mk _).prodMk
      (hW.comp continuous_fst)).prodMk ((hG.comp continuous_fst).add continuous_snd)
  rw [e]
  exact ⟨(isCompact_Icc.prod isCompact_Icc).image hc,
    (isPreconnected_Icc.prod isPreconnected_Icc).image _ hc.continuousOn⟩

/-- The two strands of the crossing are compact and preconnected. -/
theorem isCompact_isPreconnected_strands :
    (IsCompact strandUnder ∧ IsPreconnected strandUnder) ∧
      IsCompact strandOver ∧ IsPreconnected strandOver :=
  ⟨isCompact_isPreconnected_ribbon continuous_neg
      (contDiff_hill.continuous.neg.sub contDiff_rise.continuous),
    isCompact_isPreconnected_ribbon continuous_id
      (contDiff_hill.continuous.add contDiff_rise.continuous)⟩

/-- The two strands of the crossing are disjoint. -/
theorem disjoint_strands : Disjoint strandUnder strandOver := by
  refine disjoint_left.2 ?_
  rintro x hu ho
  obtain ⟨s, hs, e0, e1, e2⟩ := mem_strandUnder.1 hu
  obtain ⟨s', hs', e0', e1', e2'⟩ := mem_strandOver.1 ho
  obtain rfl : s = s' := xi_injOn hs hs' (e0.symm.trans e0')
  obtain rfl : s = 0 := by linarith [e1.symm.trans e1']
  rw [hill_zero, rise_of_abs_le (by norm_num : |(0 : ℝ)| ≤ _)] at e2 e2'
  linarith [(abs_le.1 e2).2, (abs_le.1 e2').1]

/-- **The crossing of two arcs is crossed.** -/
theorem isCrossedTangle_crossDiagram (σ : Fin 2 → Bool → ℤˣ) :
    IsCrossedTangle (crossDiagram σ).1.1.1 := by
  obtain ⟨⟨hcu, hpu⟩, hco, hpo⟩ := isCompact_isPreconnected_strands
  have hB : (crossDiagram σ).1.1.1 = strandUnder ∪ strandOver := crossTangle_fst σ
  have hmo : ∀ s ∈ ({-8, 8} : Set ℝ), hill s + rise s = 1 := by
    rintro s (rfl | rfl) <;> rw [hill_of_one_le (by norm_num)] <;>
      simp [rise_eight, rise_neg_eight]
  let i0 : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let i1 : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have h1 : (((i0, (-8 : ℝ)), (1 : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ strandOver :=
    mem_strandOver.2 ⟨-8, by norm_num, xi_neg_eight.symm, rfl, by simp [hmo]⟩
  have h2 : (((i1, (8 : ℝ)), (1 : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ strandOver :=
    mem_strandOver.2 ⟨8, by norm_num, xi_eight.symm, rfl, by simp [hmo]⟩
  have h3 : (((i0, (8 : ℝ)), (-1 : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ strandUnder :=
    mem_strandUnder.2 ⟨-8, by norm_num, xi_neg_eight.symm, by norm_num, by
      have := hmo (-8) (by simp); rw [abs_le]; constructor <;> dsimp only <;> linarith⟩
  have h4 : (((i1, (-8 : ℝ)), (-1 : ℝ)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ strandUnder :=
    mem_strandUnder.2 ⟨8, by norm_num, xi_eight.symm, rfl, by
      have := hmo 8 (by simp); rw [abs_le]; constructor <;> dsimp only <;> linarith⟩
  rw [hB]
  refine ⟨_, _, _, _, Joined.of_isPreconnected hpo subset_union_right h1 h2,
    Joined.of_isPreconnected hpu subset_union_left h3 h4, fun hj => ?_, rfl, rfl, rfl, rfl,
    by norm_num, by norm_num⟩
  obtain ⟨x, -, hxu, hxo⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := strandUnder ∪ strandOver)
      (x := ((i0, (-8 : ℝ)), (1 : ℝ))))
    strandUnder strandOver hcu.isClosed hco.isClosed (connectedComponentIn_subset _ _)
    ⟨_, hj, h3⟩ ⟨_, mem_connectedComponentIn (Or.inr h1), h1⟩
  exact disjoint_left.1 disjoint_strands hxu hxo

end Skein.Bigon
