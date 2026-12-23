/-
A polygon folded at a leaf.
-/
import Canon.Lemmas.Surface.PolygonSurface.Merge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

/-!
# Folding a polygon

When one side only starts at some vertex of a one-polygon presentation, that side is glued to the
side before it, reversed, and squaring folds the two away.  So a presentation with Euler number
two is a sphere.

* `Surface.PolygonPresentation.exists_fold`.
* `Surface.PolygonPresentation.nonempty_homeomorph_sphere_of_eulerNumber_eq_two`.
-/

open Set Metric
open scoped Real ComplexConjugate

namespace Surface

/-- Every point of the disc is the square of one of the half disc. -/
theorem exists_sq_eq_of_mem_closedBall {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    ∃ z ∈ upperHalfDisc, z ^ 2 = w := by
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
  have hz : z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_pow] at hw
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg z]
  rcases le_total 0 z.im with h | h
  · exact ⟨z, ⟨hz, h⟩, rfl⟩
  · exact ⟨-z, ⟨by simpa using hz, by simpa using h⟩, neg_sq z⟩

/-- Points of the half disc with one square differ on the diameter only. -/
theorem eq_or_diameter_of_sq_eq {z z' : ℂ} (hz : z ∈ upperHalfDisc) (hz' : z' ∈ upperHalfDisc)
    (h : z ^ 2 = z' ^ 2) : z = z' ∨ (z.im = 0 ∧ z' = -z) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact Or.inl h
  · have h1 : 0 ≤ z.im := hz.2
    have h2 : 0 ≤ z'.im := hz'.2
    have h3 : z.im = -z'.im := by rw [h, Complex.neg_im]
    exact Or.inr ⟨by linarith, by rw [h, neg_neg]⟩

namespace PolygonPresentation

variable {X : Type*} [TopologicalSpace X] {ι : Type} [Fintype ι] (P : PolygonPresentation X ι)

/-- The sides pair up. -/
theorem even_sum_sides : Even (∑ i, P.sides i) := by
  classical
  rw [← P.card_side, ← ZMod.natCast_eq_zero_iff_even, ← Finset.card_univ,
    Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_involution (fun s _ => P.partner s) (fun _ _ => by decide)
    (fun s _ _ => P.partner_ne s) (fun _ _ => Finset.mem_univ _) fun s _ => P.partner_partner s

omit [Fintype ι] in
/-- Sides with one successor are one. -/
theorem next_injective : Function.Injective P.next := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  obtain rfl : i = j := h1
  have h3 := congrArg Fin.val (eq_of_heq h2)
  simp only [add_comm (k : ℕ) 1, add_comm (l : ℕ) 1] at h3
  rw [Fin.ext (eq_of_add_mod_eq k.2 l.2 h3)]

/-- Every side follows one. -/
theorem next_surjective : Function.Surjective P.next :=
  Finite.injective_iff_surjective.1 P.next_injective

omit [Fintype ι] in
/-- A side that alone starts at a vertex follows its partner, reversed. -/
theorem partner_eq_of_unique_start {s q : P.Side} (hq : P.next q = s)
    (huniq : ∀ r, P.point r 0 = P.point s 0 → r = s) :
    P.partner q = s ∧ P.flipped q = true := by
  have h := P.point_partner q (right_mem_Icc.2 zero_le_one)
  rw [P.point_one, hq] at h
  cases hf : P.flipped q with
  | false =>
    rw [hf] at h
    simp only [turnParam, Bool.false_eq_true, if_false] at h
    rw [P.point_one] at h
    exact (P.partner_ne q (P.next_injective ((huniq _ h.symm).trans hq.symm))).elim
  | true =>
    rw [hf] at h
    simp only [turnParam, if_true, sub_self] at h
    exact ⟨huniq _ h.symm, rfl⟩

/-- A leaf of a polygon with four sides at least is folded away. -/
theorem exists_fold [Subsingleton ι] (s : P.Side)
    (huniq : ∀ r, P.point r 0 = P.point s 0 → r = s) (hn : 4 ≤ P.sides s.1) :
    ∃ Q : PolygonPresentation X Unit, Q.sides () + 2 = P.sides s.1 ∧
      Q.eulerNumber = P.eulerNumber := by
  classical
  obtain ⟨q, hq⟩ := P.next_surjective s
  obtain ⟨hpq, hfq⟩ := P.partner_eq_of_unique_start hq huniq
  have hps : P.partner s = q := by rw [← hpq, P.partner_partner]
  set i := s.1 with hi
  set n := P.sides i with hndef
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk0 : k ≠ 0 := by omega
  obtain ⟨f, g, -, hfm, hg, hgm, hgf, hfg, hfr, hft⟩ :=
    exists_upperHalfDisc_model hk0 two_ne_zero (n := n) hk ((s.2 : ℕ) + 1 : ℝ)
  have hq1 : q.1 = i := Subsingleton.elim _ _
  have hseg : ∀ x ∈ Icc (-1 : ℝ) 1, g (x : ℂ) = rim n ((s.2 : ℕ) + x) := fun x hx => by
    have h := hft (k + 1 + x) ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k],
      by rw [hk]; push_cast; linarith [hx.2]⟩
    rw [semiLoop_of_le hk0 2 (by linarith [hx.1]),
      show 2 * ((k : ℝ) + 1 + x - k) / ((2 : ℕ) : ℝ) - 1 = x by push_cast; ring] at h
    rw [← h, hgf _ (rim_mem_closedBall _ _)]
    exact (rim_eq_rim_iff (by omega)).2 ⟨1, by rw [hk]; push_cast; ring⟩
  have hqs : ∀ u ∈ Icc (0 : ℝ) 1, P.point q u = P.map i (g ((u - 1 : ℝ) : ℂ)) := fun u hu => by
    rw [hseg _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    obtain ⟨q₁, q₂⟩ := q
    change q₁ = i at hq1
    subst hq1
    have hmod : ((q₂ : ℕ) + 1) % n = s.2 := congrArg (fun r : P.Side => (r.2 : ℕ)) hq
    rw [← hmod, rim_mod_add (by omega), point]
    change P.map i (rim n _) = _
    push_cast
    ring_nf
  have hss : ∀ u ∈ Icc (0 : ℝ) 1, P.point s u = P.map i (g (u : ℂ)) := fun u hu => by
    rw [hseg _ ⟨by linarith [hu.1], hu.2⟩]
    rfl
  have hmirror : ∀ x ∈ Icc (-1 : ℝ) 1, P.map i (g (x : ℂ)) = P.map i (g ((-x : ℝ) : ℂ)) := by
    intro x hx
    have key : ∀ u ∈ Icc (0 : ℝ) 1, P.map i (g ((u - 1 : ℝ) : ℂ)) = P.map i (g ((1 - u : ℝ) : ℂ)) :=
      fun u hu => by
        rw [← hqs u hu, P.point_partner q hu, hfq, hpq, hss _ (turnParam_mem_Icc.2 hu)]
        simp [turnParam]
    rcases le_total x 0 with h | h
    · have := key (x + 1) ⟨by linarith [hx.1], by linarith⟩
      rwa [add_sub_cancel_right, show (1 : ℝ) - (x + 1) = -x by ring] at this
    · have := key (1 - x) ⟨by linarith [hx.2], by linarith⟩
      rw [show (1 : ℝ) - x - 1 = -x by ring, sub_sub_cancel] at this
      exact this.symm
  set root : ℂ → ℂ := fun w => if h : ∃ z ∈ upperHalfDisc, z ^ 2 = w then h.choose else 0 with hroot
  have hroot' : ∀ w ∈ closedBall (0 : ℂ) 1, root w ∈ upperHalfDisc ∧ root w ^ 2 = w := fun w hw => by
    simp only [hroot, dif_pos (exists_sq_eq_of_mem_closedBall hw)]
    exact (exists_sq_eq_of_mem_closedBall hw).choose_spec
  have hreal : ∀ {z : ℂ}, z ∈ upperHalfDisc → z.im = 0 → ∃ x ∈ Icc (-1 : ℝ) 1, z = (x : ℂ) := by
    intro z hz h0
    have hre : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
    refine ⟨z.re, ?_, hre⟩
    have h1 := mem_closedBall_zero_iff.1 hz.1
    rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_le] at h1
    exact h1
  set m : ℂ → X := fun w => P.map i (g (root w)) with hm
  have hmsq : ∀ z ∈ upperHalfDisc, m (z ^ 2) = P.map i (g z) := fun z hz => by
    have hzD : z ^ 2 ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_pow]
      nlinarith [norm_nonneg z, mem_closedBall_zero_iff.1 hz.1]
    obtain ⟨h1, h2⟩ := hroot' _ hzD
    rcases eq_or_diameter_of_sq_eq hz h1 h2.symm with h | ⟨h0, h⟩
    · simp only [hm, ← h]
    · obtain ⟨x, hx, rfl⟩ := hreal hz h0
      simp only [hm, h]
      rw [← Complex.ofReal_neg]
      exact (hmirror x hx).symm
  have hmc : ContinuousOn m (closedBall 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    have hc : ContinuousOn (fun z => P.map i (g z)) upperHalfDisc := (P.continuousOn i).comp hg hgm
    obtain ⟨U, hU, hUeq⟩ := continuousOn_iff_isClosed.1 hc C hC
    refine ⟨(fun z => z ^ 2) '' (U ∩ upperHalfDisc),
      ((isCompact_upperHalfDisc.inter_left hU).image (continuous_pow 2)).isClosed, ?_⟩
    ext w
    constructor
    · rintro ⟨hwC, hw⟩
      obtain ⟨h1, h2⟩ := hroot' w hw
      exact ⟨⟨root w, hUeq ▸ ⟨hwC, h1⟩, h2⟩, hw⟩
    · rintro ⟨⟨z, hz, rfl⟩, hw⟩
      refine ⟨?_, hw⟩
      have := (hUeq.symm ▸ hz : z ∈ (fun z => P.map i (g z)) ⁻¹' C ∩ upperHalfDisc).1
      change m (z ^ 2) ∈ C
      rwa [hmsq z hz.2]
  -- the sides that remain
  let σ₀ : (Σ _ : Unit, Fin k) → P.Side := fun l =>
    ⟨i, ⟨((s.2 : ℕ) + 1 + l.2) % n, Nat.mod_lt _ (by omega)⟩⟩
  let σ : (Σ _ : Unit, Fin k) ↪ P.Side := ⟨σ₀, fun ⟨_, l⟩ ⟨_, l'⟩ h =>
    congrArg (Sigma.mk ()) (Fin.ext (eq_of_add_mod_eq (c := (s.2 : ℕ) + 1) (n := n) (by omega)
      (by omega) (congrArg (fun r : P.Side => (r.2 : ℕ)) h :)))⟩
  have hnextq : ∀ r : P.Side, r = q ↔ P.next r = s :=
    fun r => ⟨fun h => h ▸ hq, fun h => P.next_injective (h.trans hq.symm)⟩
  have hkept : ∀ r : P.Side, (∃ l, σ l = r) ↔ r ≠ s ∧ r ≠ q := by
    rintro ⟨j, l⟩
    obtain rfl : j = i := Subsingleton.elim _ _
    obtain ⟨x, hx, hxl⟩ := exists_add_mod_eq ((s.2 : ℕ) + 1) l.2
    have hs' : (⟨i, l⟩ : P.Side) = s ↔ x = k + 1 := by
      constructor
      · intro h
        have hl : (l : ℕ) = s.2 := congrArg (fun r : P.Side => (r.2 : ℕ)) h
        refine eq_of_add_mod_eq (c := (s.2 : ℕ) + 1) (n := n) hx (by omega) ?_
        rw [hxl, hl, show (s.2 : ℕ) + 1 + (k + 1) = s.2 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt s.2.2]
      · intro h
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        rw [← hxl, h, show (s.2 : ℕ) + 1 + (k + 1) = s.2 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt s.2.2]
    have hq' : (⟨i, l⟩ : P.Side) = q ↔ x = k := by
      have e : ∀ y, (((s.2 : ℕ) + 1 + y) % n + 1) % n = ((s.2 : ℕ) + 1 + (y + 1)) % n :=
        fun y => by rw [Nat.mod_add_mod, add_assoc]
      rw [hnextq]
      constructor
      · intro h
        have hl : ((l : ℕ) + 1) % n = s.2 := congrArg (fun r : P.Side => (r.2 : ℕ)) h
        have hl2 : ((s.2 : ℕ) + 1 + (x + 1)) % n = ((s.2 : ℕ) + 1 + (k + 1)) % n := by
          rw [← e, hxl, hl, show (s.2 : ℕ) + 1 + (k + 1) = s.2 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt s.2.2]
        replace hl := hl2
        rcases Nat.lt_or_ge (x + 1) n with h' | h'
        · have := eq_of_add_mod_eq (c := (s.2 : ℕ) + 1) (n := n) h' (by omega) hl
          omega
        · rw [show (s.2 : ℕ) + 1 + (x + 1) = s.2 + 1 + n by omega, Nat.add_mod_right,
            ← Nat.add_zero ((s.2 : ℕ) + 1)] at hl
          have := eq_of_add_mod_eq (c := (s.2 : ℕ) + 1) (n := n) (by omega) (by omega) hl
          omega
      · intro h
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        change ((l : ℕ) + 1) % n = s.2
        rw [← hxl, e, h, show (s.2 : ℕ) + 1 + (k + 1) = s.2 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt s.2.2]
    rw [Ne, Ne, hs', hq']
    constructor
    · rintro ⟨⟨_, y⟩, hy⟩
      have : (y : ℕ) = x := eq_of_add_mod_eq (c := (s.2 : ℕ) + 1) (n := n) (by omega) hx
        ((congrArg (fun r : P.Side => (r.2 : ℕ)) hy :).trans hxl.symm)
      have := y.2
      omega
    · intro h
      exact ⟨⟨(), ⟨x, by omega⟩⟩, Sigma.ext rfl (heq_of_eq (Fin.ext hxl))⟩
  have hσ : ∀ l, ∃ r, σ r = P.partner (σ l) := fun l => by
    obtain ⟨h1, h2⟩ := (hkept _).1 ⟨l, rfl⟩
    refine (hkept _).2 ⟨fun h => h2 ?_, fun h => h1 ?_⟩
    · rw [← hps, ← h, P.partner_partner]
    · rw [← hpq, ← h, P.partner_partner]
  have hpoint : ∀ l : Σ _ : Unit, Fin k, ∀ t ∈ Icc (0 : ℝ) 1,
      m (rim k (l.2 + t)) = P.point (σ l) (turnParam false t) := by
    rintro ⟨_, l⟩ t ht
    have hl : ((l : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast l.2
    have hT : ((l : ℕ) : ℝ) + t ∈ Icc (0 : ℝ) k :=
      ⟨add_nonneg (Nat.cast_nonneg _) ht.1, by linarith [ht.2]⟩
    rw [← rim_two_mul_sq, hmsq _ ⟨rim_mem_closedBall _ _, im_rim_two_mul hk0 hT⟩]
    have h := hft _ ⟨hT.1, by rw [hk]; push_cast; linarith [hT.2]⟩
    rw [semiLoop, if_pos hT.2] at h
    rw [← h, hgf _ (rim_mem_closedBall _ _)]
    change P.map i _ = P.map i (rim n ((((s.2 : ℕ) + 1 + l) % n : ℕ) + t))
    rw [rim_mod_add (by omega)]
    push_cast
    ring_nf
  have cover' : ∀ p, ∃ _ : Unit, ∃ z ∈ closedBall (0 : ℂ) 1, m z = p := fun p => by
    obtain ⟨j, w, hw, rfl⟩ := P.cover p
    obtain rfl : j = i := Subsingleton.elim _ _
    refine ⟨(), f w ^ 2, ?_, ?_⟩
    · have := mem_closedBall_zero_iff.1 (hfm hw).1
      rw [mem_closedBall_zero_iff, norm_pow]
      nlinarith [norm_nonneg (f w)]
    · rw [hmsq _ (hfm hw), hgf w hw]
  have hsq : ∀ z ∈ upperHalfDisc, ‖z‖ < 1 → ∀ z' ∈ upperHalfDisc,
      P.map i (g z') = P.map i (g z) → z' ^ 2 = z ^ 2 := by
    intro z hz hz1 z' hz' he
    by_cases h0 : z.im = 0
    · obtain ⟨x, hx, rfl⟩ := hreal hz h0
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz1
      rcases lt_trichotomy x 0 with h | h | h
      · rw [show x = x + 1 - 1 by ring, ← hqs _ ⟨by linarith, by linarith⟩] at he
        rcases P.side_inj q (x + 1) ⟨by linarith, by linarith⟩ i _ (hgm hz') he with
          ⟨-, h2⟩ | ⟨-, h2⟩
        · have e : rim (P.sides q.1) (q.2 + (x + 1)) = g (x : ℂ) := by
            obtain ⟨q₁, q₂⟩ := q
            change q₁ = i at hq1
            subst hq1
            rw [hseg x hx]
            have hmod : ((q₂ : ℕ) + 1) % n = s.2 := congrArg (fun r : P.Side => (r.2 : ℕ)) hq
            rw [← hmod, rim_mod_add (by omega)]
            push_cast
            change rim n _ = _
            ring_nf
          rw [e] at h2
          rw [← hfg _ hz', h2, hfg _ hz]
        · rw [hpq, hfq] at h2
          simp only [turnParam, if_true, show (1 : ℝ) - (x + 1) = -x by ring] at h2
          rw [← hseg (-x) ⟨by linarith, by linarith⟩] at h2
          rw [← hfg _ hz', h2, hfg _ ⟨by simpa using hz.1, by simp⟩]
          simp
      · subst h
        rw [← hss 0 (left_mem_Icc.2 zero_le_one)] at he
        have hw := hgm hz'
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hw) with h1 | h1
        · obtain ⟨T, hT, hTe⟩ := exists_rim_eq (n := n) (by omega) h1
          obtain ⟨l, hl, u, hu, hu1, rfl⟩ :
              ∃ l : ℕ, l < n ∧ ∃ u, (0 : ℝ) ≤ u ∧ u < 1 ∧ (l : ℝ) + u = T :=
            ⟨⌊T⌋₊, (Nat.floor_lt hT.1).2 hT.2, T - ⌊T⌋₊, by linarith [Nat.floor_le hT.1],
              by linarith [Nat.lt_floor_add_one T], by ring⟩
          rw [← hTe] at he
          have he' : P.point ⟨i, ⟨l, hl⟩⟩ u = P.point s 0 := he
          rcases eq_or_lt_of_le hu with rfl | hu'
          · have hls := huniq _ he'
            have : g z' = g ((0 : ℝ) : ℂ) := by
              rw [← hTe, hseg 0 ⟨by norm_num, zero_le_one⟩]
              have : l = (s.2 : ℕ) := congrArg (fun r : P.Side => (r.2 : ℕ)) hls
              rw [this]
            rw [← hfg _ hz', this, hfg _ hz]
          · exact (P.point_notMem_vertexSet _ ⟨hu', hu1⟩ (he' ▸ P.point_zero_mem s)).elim
        · obtain ⟨-, h2⟩ := P.interior_inj i (g z') (mem_ball_zero_iff.2 h1) i _
            (rim_mem_closedBall n (s.2 + (0 : ℝ))) he.symm
          rw [← h2, norm_rim] at h1
          exact absurd h1 (lt_irrefl _)
      · rw [← hss x ⟨h.le, hx.2⟩] at he
        rcases P.side_inj s x ⟨h, hz1.2⟩ i _ (hgm hz') he with ⟨-, h2⟩ | ⟨-, h2⟩
        · rw [← hseg x hx] at h2
          rw [← hfg _ hz', h2, hfg _ hz]
        · have hfs : P.flipped s = true := by rw [← hpq, P.flipped_partner, hfq]
          rw [hps, hfs] at h2
          simp only [turnParam, if_true] at h2
          have e : rim (P.sides q.1) (q.2 + (1 - x)) = g ((-x : ℝ) : ℂ) := by
            obtain ⟨q₁, q₂⟩ := q
            change q₁ = i at hq1
            subst hq1
            rw [hseg (-x) ⟨by linarith, by linarith⟩]
            have hmod : ((q₂ : ℕ) + 1) % n = s.2 := congrArg (fun r : P.Side => (r.2 : ℕ)) hq
            rw [← hmod, rim_mod_add (by omega)]
            push_cast
            change rim n _ = _
            ring_nf
          rw [e] at h2
          rw [← hfg _ hz', h2, hfg _ ⟨by simpa using hz.1, by simp⟩]
          simp
    · have hlt : ‖g z‖ < 1 := by
        refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hgm hz)) fun h1 => ?_
        rw [← hfr _ (hgm hz), hfg _ hz, mem_frontier_upperHalfDisc] at h1
        rcases h1.2 with h2 | h2
        exacts [hz1.ne h2, h0 h2]
      obtain ⟨-, h2⟩ := P.interior_inj i _ (mem_ball_zero_iff.2 hlt) i _ (hgm hz') he
      rw [← hfg _ hz', h2, hfg _ hz]
  have interior' : ∀ _ : Unit, ∀ w ∈ ball (0 : ℂ) 1, ∀ y : Unit, ∀ w' ∈ closedBall (0 : ℂ) 1,
      m w' = m w → y = () ∧ w' = w := by
    intro _ w hw _ w' hw' he
    obtain ⟨h1, h2⟩ := hroot' w (ball_subset_closedBall hw)
    obtain ⟨h1', h2'⟩ := hroot' w' hw'
    have hlt : ‖root w‖ < 1 := by
      have := mem_ball_zero_iff.1 hw
      rw [← h2, norm_pow] at this
      nlinarith [norm_nonneg (root w)]
    refine ⟨rfl, ?_⟩
    rw [← h2', ← h2]
    exact hsq _ h1 hlt _ h1' he
  set Q := P.transfer (fun _ => k) (fun _ => by omega) (fun _ => m) (fun _ => hmc) cover' interior'
    σ (fun _ => false) hσ hpoint with hQ
  refine ⟨Q, hk.symm, ?_⟩
  have hV : Q.vertexSet = P.vertexSet \ {P.point s 0} := by
    rw [hQ, transfer_vertexSet]
    ext x
    constructor
    · rintro ⟨l, h⟩
      obtain ⟨h1, h2⟩ := (hkept _).1 ⟨l, rfl⟩
      rcases h with rfl | rfl
      · exact ⟨P.point_zero_mem _, fun h => h1 (huniq _ h)⟩
      · refine ⟨P.point_one_mem _, fun h => h2 ((hnextq _).2 (huniq _ ?_))⟩
        rw [← P.point_one]
        exact h
    · rintro ⟨⟨r, rfl⟩, hx⟩
      have hrs : r ≠ s := fun h => hx (by rw [h]; rfl)
      by_cases hrq : r = q
      · subst hrq
        obtain ⟨p, hp⟩ := P.next_surjective r
        have hp1 : p ≠ r := fun h => P.next_ne r (by conv_rhs => rw [← hp, h])
        have hp2 : p ≠ s := by
          intro h
          have hns : P.next s = r := h ▸ hp
          have h2 : P.next (P.next s) = s := by rw [hns, hq]
          have h3 := congrArg (fun r : P.Side => (r.2 : ℕ)) h2
          simp only [next] at h3
          rw [Nat.mod_add_mod, add_assoc] at h3
          have h4 := eq_of_add_mod_eq (c := (s.2 : ℕ)) (n := n) (x := 1 + 1) (y := 0) (by omega)
            (by omega) (by rw [h3, add_zero, Nat.mod_eq_of_lt s.2.2])
          omega
        obtain ⟨l, hl⟩ := (hkept p).2 ⟨hp2, hp1⟩
        exact ⟨l, Or.inr (by rw [hl, P.point_one, hp])⟩
      · obtain ⟨l, hl⟩ := (hkept r).2 ⟨hrs, hrq⟩
        exact ⟨l, Or.inl (by rw [hl])⟩
  have hcard : Fintype.card ι = 1 := Fintype.card_eq_one_iff.2 ⟨i, fun x => Subsingleton.elim _ _⟩
  have hsum : ∑ x, P.sides x = n := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      fun x _ hx => (hx (Subsingleton.elim _ _)).elim]
  have hpos : 0 < P.vertexSet.ncard :=
    (ncard_pos P.finite_vertexSet).2 ⟨_, P.point_zero_mem s⟩
  have hN : P.vertexSet.ncard = Q.vertexSet.ncard + 1 := by
    rw [hV, ncard_sdiff_singleton_of_mem (P.point_zero_mem s)]
    omega
  simp only [eulerNumber, hcard, hsum]
  change (Q.vertexSet.ncard : ℤ) - ((∑ _ : Unit, k : ℕ) : ℤ) / 2 + (Fintype.card Unit : ℤ) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, hN, hk]
  push_cast
  omega

/-- A polygon with more corners' images than half its sides has a leaf. -/
theorem exists_unique_start (h : (∑ i, P.sides i : ℕ) < 2 * P.vertexSet.ncard) :
    ∃ s : P.Side, ∀ r, P.point r 0 = P.point s 0 → r = s := by
  classical
  by_contra hc
  push Not at hc
  rw [vertexSet, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset,
    ← P.card_side, ← Finset.card_univ] at h
  refine absurd h (not_lt.2 ?_)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun r => P.point r 0)
    (t := Finset.univ.image fun r => P.point r 0) fun r _ => Finset.mem_image_of_mem _ (by simp),
    mul_comm]
  refine le_of_eq_of_le (Finset.sum_const_nat (fun _ _ => rfl)).symm (Finset.sum_le_sum ?_)
  intro x hx
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨r, hr, hrs⟩ := hc s
  exact Finset.one_lt_card.2 ⟨s, by simp, r, by simp [hr], hrs.symm⟩

/-- A polygon with two sides has two corners' images at most. -/
theorem ncard_vertexSet_le_sum : P.vertexSet.ncard ≤ ∑ i, P.sides i := by
  rw [← P.card_side, vertexSet, ← Nat.card_eq_fintype_card]
  exact (Nat.card_coe_set_eq _).symm.le.trans (Finite.card_range_le _)

variable [T2Space X]

/-- Two sides with two corners' images make a sphere. -/
theorem nonempty_homeomorph_sphere_of_two [Subsingleton ι] (s : P.Side)
    (hn : P.sides s.1 = 2) (huniq : ∀ r, P.point r 0 = P.point s 0 → r = s) :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  obtain ⟨q, hq⟩ := P.next_surjective s
  obtain ⟨hpq, hfq⟩ := P.partner_eq_of_unique_start hq huniq
  have hps : P.partner s = q := by rw [← hpq, P.partner_partner]
  have hfs : P.flipped s = true := by rw [← hpq, P.flipped_partner, hfq]
  set i := s.1
  -- opposite points of the rim have one image
  have hrim : ∀ l : ℕ, l < 2 → ∀ t ∈ Ioo (0 : ℝ) 1,
      conj (rim 2 (l + t)) = rim 2 ((1 - l : ℕ) + (1 - t)) := fun l hl t _ => by
    rw [rim, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, rim, Circle.coe_inj, Circle.exp_eq_exp]
    refine ⟨-1, ?_⟩
    interval_cases l <;> push_cast <;> ring
  have hall : ∀ r : P.Side, r.1 = i ∧ P.flipped r = true ∧ (P.partner r).2.1 = 1 - r.2.1 := by
    intro r
    have hr1 : r.1 = i := Subsingleton.elim _ _
    have hrn : P.sides r.1 = 2 := by rw [hr1, hn]
    have hrq : r = s ∨ r = q := by
      by_contra h
      obtain ⟨h1, h2⟩ := not_or.1 h
      have : Fintype.card P.Side = 2 := by
        rw [P.card_side, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
          fun x _ hx => (hx (Subsingleton.elim _ _)).elim, hn]
      have hsub := Finset.card_le_univ ({r, s, q} : Finset P.Side)
      rw [this, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair] at hsub
      · omega
      · exact fun e => P.partner_ne s (by rw [hps, ← e])
    refine ⟨hr1, by rcases hrq with rfl | rfl <;> assumption, ?_⟩
    have hne : (P.partner r).2.1 ≠ r.2.1 := fun h => P.partner_ne r
      (Sigma.ext (Subsingleton.elim _ _)
        ((Fin.heq_ext_iff (congrArg P.sides (Subsingleton.elim _ _))).2 h))
    have h1 := (P.partner r).2.2
    have h2 := r.2.2
    have e1 := congrArg P.sides (Subsingleton.elim (P.partner r).1 i)
    omega
  have hside : ∀ (r : P.Side) (u : ℝ), rim (P.sides r.1) (r.2 + u) = rim 2 (r.2 + u) :=
    fun r u => congrArg (fun n => rim n ((r.2 : ℕ) + u))
      ((congrArg P.sides (Subsingleton.elim r.1 i)).trans hn)
  have hpart : ∀ r : P.Side, ∀ u : ℝ, P.point r u = P.map i (rim 2 (r.2 + u)) := fun r u => by
    rw [point, hside]
    exact congrArg (fun j => P.map j (rim 2 ((r.2 : ℕ) + u))) (hall r).1
  have hfib : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ z' ∈ closedBall (0 : ℂ) 1,
      (P.map i z' = P.map i z ↔ z' = z ∨ (‖z‖ = 1 ∧ z' = conj z)) := by
    intro z hz z' hz'
    constructor
    · intro he
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hz) with h1 | h1
      swap
      · exact Or.inl (P.interior_inj i z (mem_ball_zero_iff.2 h1) i z' hz' he).2
      obtain ⟨T, hT, rfl⟩ := exists_rim_eq two_ne_zero h1
      obtain ⟨l, hl, u, hu, hu1, rfl⟩ :
          ∃ l : ℕ, l < 2 ∧ ∃ u, (0 : ℝ) ≤ u ∧ u < 1 ∧ (l : ℝ) + u = T :=
        ⟨⌊T⌋₊, (Nat.floor_lt hT.1).2 hT.2, T - ⌊T⌋₊, by linarith [Nat.floor_le hT.1],
          by linarith [Nat.lt_floor_add_one T], by ring⟩
      have hpt : ∀ (l : ℕ) (hl : l < 2) (u : ℝ),
          P.point ⟨i, ⟨l, hn.symm ▸ hl⟩⟩ u = P.map i (rim 2 (l + u)) := fun l hl u => by
        change P.map i (rim (P.sides i) ((l : ℕ) + u)) = _
        rw [hn]
      rcases eq_or_lt_of_le hu with rfl | hu0
      · -- corners have different images
        refine Or.inl ?_
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hz') with h2 | h2
        swap
        · have := (P.interior_inj i z' (mem_ball_zero_iff.2 h2) i _ (rim_mem_closedBall _ _)
            he.symm).2
          rw [← this, norm_rim] at h2
          exact absurd h2 (lt_irrefl _)
        obtain ⟨T', hT', rfl⟩ := exists_rim_eq two_ne_zero h2
        obtain ⟨l', hl', u', hu', hu1', rfl⟩ :
            ∃ l' : ℕ, l' < 2 ∧ ∃ u', (0 : ℝ) ≤ u' ∧ u' < 1 ∧ (l' : ℝ) + u' = T' :=
          ⟨⌊T'⌋₊, (Nat.floor_lt hT'.1).2 hT'.2, T' - ⌊T'⌋₊, by linarith [Nat.floor_le hT'.1],
            by linarith [Nat.lt_floor_add_one T'], by ring⟩
        rw [← hpt l hl, ← hpt l' hl'] at he
        rcases eq_or_lt_of_le hu' with rfl | hu0'
        swap
        · exact (P.point_notMem_vertexSet _ ⟨hu0', hu1'⟩ (he ▸ P.point_zero_mem _)).elim
        by_contra hne
        have hll : l ≠ l' := fun h => hne (by rw [h])
        have hs2 : (s.2 : ℕ) < 2 := by
          have := s.2.2
          have e2 : P.sides s.1 = 2 := hn
          omega
        have key : ∀ (a b : ℕ) (ha : a < 2) (hb : b < 2), (s.2 : ℕ) = a →
            P.point ⟨i, ⟨b, hn.symm ▸ hb⟩⟩ 0 = P.point ⟨i, ⟨a, hn.symm ▸ ha⟩⟩ 0 → b = a := by
          intro a b ha hb hsa h
          subst hsa
          exact congrArg (fun r : P.Side => (r.2 : ℕ)) (huniq _ h)
        rcases (show (s.2 : ℕ) = l ∨ (s.2 : ℕ) = l' by omega) with h | h
        · exact hll (key l l' hl hl' h he).symm
        · exact hll (key l' l hl' hl h he.symm)
      · rw [← hpt l hl] at he
        rcases P.side_inj _ u ⟨hu0, hu1⟩ i z' hz' he with ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inl (h.trans (hside _ u))
        · refine Or.inr ⟨h1, h.trans ?_⟩
          rw [hside, hrim l hl u ⟨hu0, hu1⟩, (hall _).2.1, (hall _).2.2]
          simp [turnParam]
    · rintro (rfl | ⟨h1, rfl⟩)
      · rfl
      obtain ⟨T, hT, rfl⟩ := exists_rim_eq two_ne_zero h1
      obtain ⟨l, hl, u, hu, hu1, rfl⟩ :
          ∃ l : ℕ, l < 2 ∧ ∃ u, (0 : ℝ) ≤ u ∧ u < 1 ∧ (l : ℝ) + u = T :=
        ⟨⌊T⌋₊, (Nat.floor_lt hT.1).2 hT.2, T - ⌊T⌋₊, by linarith [Nat.floor_le hT.1],
          by linarith [Nat.lt_floor_add_one T], by ring⟩
      rcases eq_or_lt_of_le hu with rfl | hu0
      · congr 1
        rw [rim, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, Circle.coe_inj, Circle.exp_eq_exp]
        exact ⟨-(l : ℤ), by push_cast; ring⟩
      · have := P.point_partner ⟨i, ⟨l, hn.symm ▸ hl⟩⟩ (t := u) ⟨hu, hu1.le⟩
        rw [hpart, hpart, (hall _).2.1, (hall _).2.2] at this
        simp only [turnParam, if_true] at this
        rw [hrim l hl u ⟨hu0, hu1⟩, this]
  -- the images of the two halves
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ) (F := ℂ) rfl convex_upperHalfDisc
    isCompact_upperHalfDisc ⟨Complex.I / 2, by
      rw [interior_upperHalfDisc]
      exact ⟨by rw [mem_ball_zero_iff]; simp; norm_num, by norm_num⟩⟩
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    ⟨0, by simp [interior_closedBall (0 : ℂ) one_ne_zero]⟩
  have : CompactSpace upperHalfDisc := isCompact_iff_compactSpace.1 isCompact_upperHalfDisc
  have half : ∀ c : ℂ → ℂ, Continuous c → (∀ z, ‖c z‖ = ‖z‖) → (∀ z, c (c z) = z) →
      (∃ e : ℝ, e ≠ 0 ∧ ∀ z, (c z).im = e * z.im) →
      ∃ a : ↥((fun z => P.map i (c z)) '' upperHalfDisc) ≃ₜ closedBall (0 : ℂ) 1,
        ∀ x : ↥((fun z => P.map i (c z)) '' upperHalfDisc),
          ∃ z ∈ upperHalfDisc, P.map i (c z) = (x : X) ∧ (z ∈ frontier upperHalfDisc ↔ ‖(a x : ℂ)‖ = 1) := by
    intro c hc hn' hinv him
    have hD : ∀ z ∈ upperHalfDisc, c z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
      simpa [mem_closedBall_zero_iff, hn'] using hz.1
    let F : upperHalfDisc → ↥((fun z => P.map i (c z)) '' upperHalfDisc) := fun z =>
      ⟨P.map i (c z), mem_image_of_mem (fun z => P.map i (c z)) z.2⟩
    have hF : Function.Bijective F := by
      refine ⟨fun z z' h => ?_, ?_⟩
      · apply Subtype.ext
        rcases (hfib _ (hD _ z'.2) _ (hD _ z.2)).1 (congrArg Subtype.val h) with h | ⟨h1, h⟩
        · rw [← hinv z, h, hinv]
        · have hz0 : 0 ≤ (z : ℂ).im := z.2.2
          have hz0' : 0 ≤ (z' : ℂ).im := z'.2.2
          have h2 : (c z).im = -(c z').im := by rw [h, Complex.conj_im]
          obtain ⟨e', he0, he'⟩ := him
          rw [he', he'] at h2
          have h3 : (z' : ℂ).im = 0 := by
            have : e' * ((z : ℂ).im + (z' : ℂ).im) = 0 := by linarith
            rcases mul_eq_zero.1 this with h4 | h4
            · exact (he0 h4).elim
            · linarith
          have h4 : (c z').im = 0 := by rw [he', h3, mul_zero]
          rw [← hinv z, h, show conj (c z') = c z' from
            Complex.conj_eq_iff_im.2 h4, hinv]
      · rintro ⟨-, z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
    let G : upperHalfDisc ≃ₜ ↥((fun z => P.map i (c z)) '' upperHalfDisc) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
        (((P.continuousOn i).comp_continuous (hc.comp continuous_subtype_val)
          fun z => hD _ z.2).subtype_mk _)
    refine ⟨G.symm.trans e, fun x => ⟨G.symm x, (G.symm x).2, ?_, ?_⟩⟩
    · exact congrArg Subtype.val (G.apply_symm_apply x)
    · rw [he, frontier_closedBall (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm]
      rfl
  obtain ⟨a₁, ha₁⟩ := half id continuous_id (fun _ => rfl) (fun _ => rfl)
    ⟨1, one_ne_zero, fun _ => (one_mul _).symm⟩
  obtain ⟨a₂, ha₂⟩ := half conj Complex.continuous_conj Complex.norm_conj Complex.conj_conj
    ⟨-1, neg_ne_zero.2 one_ne_zero, fun _ => by simp⟩
  have hconjD : ∀ {z : ℂ}, z ∈ upperHalfDisc → conj z ∈ closedBall (0 : ℂ) 1 := fun {z} hz => by
    simpa [mem_closedBall_zero_iff] using hz.1
  have hfront : ∀ z ∈ upperHalfDisc, z ∈ frontier upperHalfDisc ↔
      ∃ z' ∈ upperHalfDisc, P.map i (conj z') = P.map i z := by
    intro z hz
    rw [mem_frontier_upperHalfDisc]
    constructor
    · rintro ⟨-, h | h⟩
      · exact ⟨z, hz, (hfib z hz.1 _ (hconjD hz)).2 (Or.inr ⟨h, rfl⟩)⟩
      · exact ⟨z, hz, by rw [Complex.conj_eq_iff_im.2 h]⟩
    · rintro ⟨z', hz', h⟩
      refine ⟨hz, ?_⟩
      rcases (hfib z hz.1 _ (hconjD hz')).1 h with h | ⟨h, -⟩
      · have h' : -z'.im = z.im := by rw [← h, Complex.conj_im]
        have hz0 : 0 ≤ z.im := hz.2
        have hz0' : 0 ≤ z'.im := hz'.2
        exact Or.inr (by linarith)
      · exact Or.inl h
  have hcov : (fun z => P.map i (id z)) '' upperHalfDisc ∪
      (fun z => P.map i (conj z)) '' upperHalfDisc = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨j, w, hw, rfl⟩ := P.cover p
    obtain rfl : j = i := Subsingleton.elim _ _
    rcases le_total 0 w.im with h | h
    · exact Or.inl ⟨w, ⟨hw, h⟩, rfl⟩
    · exact Or.inr ⟨conj w, ⟨by simpa [mem_closedBall_zero_iff] using hw, by simpa using h⟩,
        by simp⟩
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ ℂ + 1 := by
    rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex]
  obtain ⟨G, -, -⟩ := exists_homeomorph_sphere_of_ballGluing hd
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp) hcov a₁
    (fun x => by
      obtain ⟨z, hz, hzx, hzf⟩ := ha₁ x
      rw [← hzf, hfront z hz, ← hzx]
      rfl)
    a₂
    (fun x => by
      obtain ⟨z, hz, hzx, hzf⟩ := ha₂ x
      rw [← hzf, ← hzx]
      constructor
      · rintro ⟨z', hz', h⟩
        rcases (hfib z' hz'.1 _ (hconjD hz)).1 h.symm with h2 | ⟨h1, h2⟩
        · rw [mem_frontier_upperHalfDisc]
          have h' : -z.im = z'.im := by rw [← h2, Complex.conj_im]
          have hz0 : 0 ≤ z.im := hz.2
          have hz0' : 0 ≤ z'.im := hz'.2
          exact ⟨hz, Or.inr (by linarith)⟩
        · rw [mem_frontier_upperHalfDisc]
          refine ⟨hz, Or.inl ?_⟩
          rw [← Complex.norm_conj z, h2, Complex.norm_conj, h1]
      · intro hzf
        obtain ⟨-, h | h⟩ := mem_frontier_upperHalfDisc.1 hzf
        · exact ⟨z, hz, ((hfib z hz.1 _ (hconjD hz)).2 (Or.inr ⟨h, rfl⟩)).symm⟩
        · exact ⟨z, hz, by rw [Complex.conj_eq_iff_im.2 h]; rfl⟩)
  exact ⟨G⟩

/-- A connected presentation with Euler number two is a sphere. -/
theorem nonempty_homeomorph_sphere_of_eulerNumber_eq_two (hP : P.IsConnected)
    (hχ : P.eulerNumber = 2) : Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨κ, _, Q, hc, hQ⟩ := P.exists_single hP
  have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.1 hc.le
  obtain ⟨i⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  rw [hχ] at hQ
  clear hP hχ
  induction h : Q.sides i using Nat.strong_induction_on generalizing κ with
  | _ N ih =>
    subst h
    have hsum : ∑ x, Q.sides x = Q.sides i :=
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        fun x _ hx => (hx (Subsingleton.elim _ _)).elim
    obtain ⟨d, hd⟩ := Q.even_sum_sides
    obtain ⟨s, hs⟩ := Q.exists_unique_start (by
      simp only [eulerNumber, hc] at hQ
      omega)
    have hsi : s.1 = i := Subsingleton.elim _ _
    by_cases h4 : 4 ≤ Q.sides i
    · obtain ⟨R, hR, hRχ⟩ := Q.exists_fold s hs (hsi ▸ h4)
      exact ih (R.sides ()) (by rw [← hsi, ← hR]; omega) Unit inferInstance R rfl
        (hRχ.trans hQ) inferInstance () rfl
    · refine Q.nonempty_homeomorph_sphere_of_two s ?_ hs
      rw [hsi]
      have := Q.two_le i
      omega

end PolygonPresentation

end Surface
