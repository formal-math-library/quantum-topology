/-
The parity of the meetings of two transversal arcs of the triangle from their ends.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.ChordCrossing.SquareCount
import Canon.Lemmas.QuantumTrace.SLn.Classical.ChordCrossing.TriangleDisc
import Canon.Lemmas.QuantumTrace.SLn.Classical.OrderParity

/-!
# Crossings of two arcs of a triangle

Two arcs across the triangle with four different ends on the sides, transversal where they meet,
meet in a number of points congruent modulo `2` to the number of pairs of an end of the first and
an end of the second in increasing order on the boundary: the triangle is carried to the disc, and
there the turn of the differences of the ends gives the parity.

## Main statement

* `Surface.ncard_arcMeetings_eq_crossParity`.
-/

open Set Complex
open scoped ComplexConjugate

noncomputable section

namespace Surface

/-- `u` is an arc of the triangle from the boundary point `p` to the boundary point `q`. -/
structure IsTriangleArc (u : ℝ → Fin 3 → ℝ) (p q : Fin 3 × ℝ) : Prop where
  /-- The arc is continuous. -/
  continuousOn : ContinuousOn u (Icc 0 1)
  /-- The arc lies in the triangle. -/
  mem : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ idealTriangle
  /-- The arc is inside between its ends. -/
  pos : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < u s i
  /-- The first end. -/
  start : u 0 = sideAt p.1 p.2
  /-- The last end. -/
  stop : u 1 = sideAt q.1 q.2
  /-- The first end is inside its side. -/
  start_mem : p.2 ∈ Ioo (0 : ℝ) 1
  /-- The last end is inside its side. -/
  stop_mem : q.2 ∈ Ioo (0 : ℝ) 1

/-- The parameters of the meetings of two arcs. -/
def arcMeetings (u v : ℝ → Fin 3 → ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 ∧ u z.1 = v z.2}

/-- Where two arcs meet their velocities are independent. -/
def IsArcTransversal (u v : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, u s = v t →
    ∃ a b : Fin 3 → ℝ, HasDerivAt u a s ∧ HasDerivAt v b t ∧ LinearIndependent ℝ ![a, b]

/-- The position of a boundary point on the whole boundary. -/
private def boundaryKey (p : Fin 3 × ℝ) : ℝ := (p.1 : ℕ) + p.2

/-- Increasing positions on the boundary give the order of boundary points. -/
private theorem boundaryLT_of_key_lt {p q : Fin 3 × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1)
    (hq : q.2 ∈ Ioo (0 : ℝ) 1) (h : boundaryKey p < boundaryKey q) : BoundaryLT p q := by
  obtain ⟨a, t⟩ := p
  obtain ⟨b, u⟩ := q
  simp only [boundaryKey] at h
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact Or.inl hab
  · exact Or.inr ⟨rfl, by simpa using h⟩
  · have : ((b : ℕ) : ℝ) + 1 ≤ ((a : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 hab
    exact absurd h (by linarith [hp.1, hq.2])

/-- The order of boundary points gives increasing positions on the boundary. -/
private theorem key_lt_of_boundaryLT {p q : Fin 3 × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1)
    (hq : q.2 ∈ Ioo (0 : ℝ) 1) (h : BoundaryLT p q) : boundaryKey p < boundaryKey q := by
  rcases h with h | ⟨h, h'⟩
  · have : ((p.1 : ℕ) : ℝ) + 1 ≤ ((q.1 : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 h
    simp only [boundaryKey]
    linarith [hp.2, hq.1]
  · simp only [boundaryKey, h]
    linarith

/-- The turn of the differences of four points which turn positively when they are in increasing
order gives the parity of the increasing pairs. -/
private theorem exp_endsTurn_eq {φ : Fin 4 → ℂ} {τ : Fin 4 → ℝ} (hτ : Function.Injective τ)
    (hor : ∀ i j k, τ i < τ j → τ j < τ k → 0 < (conj (φ j - φ i) * (φ k - φ i)).im) :
    exp (endsTurn (φ 0) (φ 1) (φ 2) (φ 3) / 2) =
      (-1) ^ ((if τ 0 < τ 2 then 1 else 0) + (if τ 0 < τ 3 then 1 else 0) +
        (if τ 1 < τ 2 then 1 else 0) + (if τ 1 < τ 3 then 1 else 0) : ℕ) := by
  set z : Fin 4 → ℂ := ![φ 0 - φ 2, φ 1 - φ 2, φ 1 - φ 3, φ 0 - φ 3] with hz
  have hturn : endsTurn (φ 0) (φ 1) (φ 2) (φ 3) =
      ∑ k, log (z (k + 1) / z k) := by
    simp [endsTurn, Fin.sum_univ_four, hz,
      show (3 : Fin 4) + 1 = 0 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
      show (1 : Fin 4) + 1 = 2 from rfl, show (0 : Fin 4) + 1 = 1 from rfl]
  -- the sign of the turn of a triple
  have hneg : ∀ i j k, τ k < τ j → τ j < τ i →
      (conj (φ j - φ i) * (φ k - φ i)).im < 0 := by
    intro i j k h1 h2
    have := hor k j i h1 h2
    simp only [Complex.mul_im, map_sub, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im] at this ⊢
    linarith
  have hcyc : ∀ i j k, (conj (φ j - φ i) * (φ k - φ i)).im =
      (conj (φ k - φ j) * (φ i - φ j)).im := by
    intro i j k
    simp only [Complex.mul_im, map_sub, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hsign : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      let T := (conj (φ j - φ i) * (φ k - φ i)).im
      T ≠ 0 ∧ (0 < T ↔ (τ i < τ j ∧ τ j < τ k) ∨ (τ j < τ k ∧ τ k < τ i) ∨
        (τ k < τ i ∧ τ i < τ j)) := by
    intro i j k hij hjk hik
    rcases (hτ.ne hij).lt_or_gt with h1 | h1 <;> rcases (hτ.ne hjk).lt_or_gt with h2 | h2 <;>
      rcases (hτ.ne hik).lt_or_gt with h3 | h3
    all_goals first
      | (exfalso; linarith)
      | (have hp := hor i j k (by linarith) (by linarith);
         exact ⟨hp.ne', iff_of_true hp (Or.inl ⟨by linarith, by linarith⟩)⟩)
      | (have hp := hor j k i (by linarith) (by linarith);
         exact ⟨((hcyc i j k).trans_ne hp.ne'), iff_of_true (hp.trans_eq (hcyc i j k).symm)
           (Or.inr (Or.inl ⟨by linarith, by linarith⟩))⟩)
      | (have hp := hor k i j (by linarith) (by linarith);
         have e := ((hcyc i j k).trans (hcyc j k i));
         exact ⟨e.trans_ne hp.ne', iff_of_true (hp.trans_eq e.symm)
           (Or.inr (Or.inr ⟨by linarith, by linarith⟩))⟩)
      | (have hn := hneg i j k (by linarith) (by linarith);
         refine ⟨hn.ne, iff_of_false hn.not_gt ?_⟩;
         rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> linarith)
      | (have hn := hneg j k i (by linarith) (by linarith);
         refine ⟨(hcyc i j k).trans_ne hn.ne, iff_of_false ((hcyc i j k).trans_lt hn).not_gt ?_⟩;
         rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> linarith)
      | (have hn := hneg k i j (by linarith) (by linarith);
         have e := ((hcyc i j k).trans (hcyc j k i));
         refine ⟨e.trans_ne hn.ne, iff_of_false (e.trans_lt hn).not_gt ?_⟩;
         rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> linarith)
  have e0 : (conj (z 0) * z (0 + 1)).im = (conj (φ 0 - φ 2) * (φ 1 - φ 2)).im := by simp [hz]
  have e1 : (conj (z 1) * z (1 + 1)).im = (conj (φ 2 - φ 1) * (φ 3 - φ 1)).im := by
    simp [hz, show (1 : Fin 4) + 1 = 2 from rfl]; ring
  have e2 : (conj (z 2) * z (2 + 1)).im = (conj (φ 1 - φ 3) * (φ 0 - φ 3)).im := by
    simp [hz, show (2 : Fin 4) + 1 = 3 from rfl]
  have e3 : (conj (z 3) * z (3 + 1)).im = (conj (φ 3 - φ 0) * (φ 2 - φ 0)).im := by
    simp [hz, show (3 : Fin 4) + 1 = 0 from rfl]; ring
  obtain ⟨n0, s0⟩ := hsign 2 0 1 (by decide) (by decide) (by decide)
  obtain ⟨n1, s1⟩ := hsign 1 2 3 (by decide) (by decide) (by decide)
  obtain ⟨n2, s2⟩ := hsign 3 1 0 (by decide) (by decide) (by decide)
  obtain ⟨n3, s3⟩ := hsign 0 3 2 (by decide) (by decide) (by decide)
  rw [← e0] at n0 s0; rw [← e1] at n1 s1; rw [← e2] at n2 s2; rw [← e3] at n3 s3
  have hne : ∀ k, (conj (z k) * z (k + 1)).im ≠ 0 := by
    intro k; fin_cases k <;> assumption
  have hlt : ∀ k, (conj (z k) * z (k + 1)).im < 0 ↔ ¬ 0 < (conj (z k) * z (k + 1)).im := fun k =>
    ⟨fun h => h.not_gt, fun h => (not_lt.1 h).lt_of_ne (hne k)⟩
  set I : ℕ := (if τ 0 < τ 2 then 1 else 0) + (if τ 0 < τ 3 then 1 else 0) +
    (if τ 1 < τ 2 then 1 else 0) + (if τ 1 < τ 3 then 1 else 0) with hI
  have key : I % 2 = 1 ∧ ((∀ k, 0 < (conj (z k) * z (k + 1)).im) ∨
        ∀ k, (conj (z k) * z (k + 1)).im < 0) ∨
      I % 2 = 0 ∧ ∑ k, (if 0 < (conj (z k) * z (k + 1)).im then 1 else 0 : ℕ) = 2 := by
    have four : ∀ p : Fin 4 → Prop, (∀ k, p k) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := fun p =>
      ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun h k => by fin_cases k <;> simp [h]⟩
    simp only [hI, four, hlt, Fin.sum_univ_four, s0, s1, s2, s3]
    rcases (hτ.ne (show (0 : Fin 4) ≠ 1 by decide)).lt_or_gt with h01 | h01 <;>
      rcases (hτ.ne (show (2 : Fin 4) ≠ 3 by decide)).lt_or_gt with h23 | h23 <;>
      rcases (hτ.ne (show (0 : Fin 4) ≠ 2 by decide)).lt_or_gt with h02 | h02 <;>
      rcases (hτ.ne (show (0 : Fin 4) ≠ 3 by decide)).lt_or_gt with h03 | h03 <;>
      rcases (hτ.ne (show (1 : Fin 4) ≠ 2 by decide)).lt_or_gt with h12 | h12 <;>
      rcases (hτ.ne (show (1 : Fin 4) ≠ 3 by decide)).lt_or_gt with h13 | h13 <;>
      first
      | (exfalso; linarith)
      | simp [h01, h23, h02, h03, h12, h13, h01.not_gt, h23.not_gt, h02.not_gt, h03.not_gt,
          h12.not_gt, h13.not_gt]
  rw [hturn, neg_one_pow_eq_pow_mod_two (n := I)]
  rcases key with ⟨h1, h⟩ | ⟨h1, h⟩
  · rw [exp_half_turn h, h1]
    norm_num
  · rw [exp_half_turn_eq_one hne h, h1, pow_zero]

/-- The velocity of an arc has coordinates with sum zero. -/
theorem IsTriangleArc.sum_deriv_eq_zero {u : ℝ → Fin 3 → ℝ} {p q : Fin 3 × ℝ}
    (hu : IsTriangleArc u p q) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {a : Fin 3 → ℝ}
    (ha : HasDerivAt u a s) : a 0 + a 1 + a 2 = 0 := by
  have hc := hasDerivAt_pi.1 ha
  refine HasDerivAt.unique (HasDerivAt.add (HasDerivAt.add (hc 0) (hc 1)) (hc 2))
    ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact (idealTriangle_coords (hu.mem t (Ioo_subset_Icc_self ht))).2

/-- **Crossing parity of two arcs.**  Two arcs with four different ends, transversal where they
meet, meet at a number of points congruent to the number of increasing pairs of ends. -/
theorem ncard_arcMeetings_eq_crossParity {F : Type*} (f : F) {u v : ℝ → Fin 3 → ℝ}
    {p₀ p₁ q₀ q₁ : Fin 3 × ℝ} (hu : IsTriangleArc u p₀ p₁) (hv : IsTriangleArc v q₀ q₁)
    (hd : [p₀, p₁, q₀, q₁].Nodup) (htr : IsArcTransversal u v) :
    (arcMeetings u v).Finite ∧ ((arcMeetings u v).ncard : ZMod 2) =
      crossParity [((f, p₀.1), p₀.2), ((f, p₁.1), p₁.2)] [((f, q₀.1), q₀.2), ((f, q₁.1), q₁.2)] :=
          by
  classical
  set P : Fin 4 → Fin 3 × ℝ := ![p₀, p₁, q₀, q₁] with hP
  have hmemP : ∀ i, (P i).2 ∈ Ioo (0 : ℝ) 1 := by
    intro i; fin_cases i
    exacts [hu.start_mem, hu.stop_mem, hv.start_mem, hv.stop_mem]
  have hinjP : Function.Injective P := List.nodup_ofFn.1 (by simpa [hP, List.ofFn_succ] using hd)
  set Q : Fin 4 → Fin 3 → ℝ := fun i => sideAt (P i).1 (P i).2 with hQ
  have hτ : Function.Injective fun i => boundaryKey (P i) := by
    intro i j hij
    refine hinjP ?_
    simp only [boundaryKey] at hij
    have h1 := hmemP i
    have h2 := hmemP j
    have hab : (P i).1 = (P j).1 := by
      refine Fin.ext ?_
      rcases lt_trichotomy ((P i).1 : ℕ) (P j).1 with h | h | h
      · have : (((P i).1 : ℕ) : ℝ) + 1 ≤ (((P j).1 : ℕ) : ℝ) := by exact_mod_cast h
        linarith [h1.2, h2.1]
      · exact h
      · have : (((P j).1 : ℕ) : ℝ) + 1 ≤ (((P i).1 : ℕ) : ℝ) := by exact_mod_cast h
        linarith [h1.1, h2.2]
    exact Prod.ext hab (by rw [hab] at hij; linarith)
  have hQmem : ∀ i, Q i ∈ idealTriangle := fun i => sideAt_mem _ (hmemP i).1 (hmemP i).2
  have hQinj : Function.Injective Q := by
    intro i j hij
    refine hinjP (Prod.ext ?_ ?_)
    · exact side_unique (hQmem i) (sideAt_add_two _ _)
        ((congrFun hij _).trans (sideAt_add_two _ _))
    · have hab : (P i).1 = (P j).1 := side_unique (hQmem i) (sideAt_add_two _ _)
        ((congrFun hij _).trans (sideAt_add_two _ _))
      have h := congrFun hij ((P i).1 + 1)
      simpa [hQ, ← hab, sideAt_add_one] using h
  let U : ℝ → ℂ := fun s => triangleDisc (u s)
  let V : ℝ → ℂ := fun s => triangleDisc (v s)
  have hcomp : ∀ {w : ℝ → Fin 3 → ℝ} {a b : Fin 3 × ℝ}, IsTriangleArc w a b →
      ContinuousOn (fun s => triangleDisc (w s)) (Icc 0 1) := by
    intro w a b hw
    have hc : ∀ i, ContinuousOn (fun s => w s i) (Icc 0 1) :=
      continuousOn_pi.1 hw.continuousOn
    have hR : ContinuousOn (fun s => discRadicand (w s)) (Icc 0 1) := by
      unfold discRadicand
      fun_prop
    have hZ : ContinuousOn (fun s => planeCoord (w s)) (Icc 0 1) := by
      have h1 : ∀ z : Fin 3 → ℝ, planeCoord z =
          ((z 0 - z 2 : ℝ) : ℂ) + ((z 1 - z 2 : ℝ) : ℂ) * Complex.I :=
        fun z => Complex.ext (by simp [planeCoord]) (by simp [planeCoord])
      simp only [h1]
      fun_prop
    exact (hR.sqrt.inv₀ fun s hs => (Real.sqrt_pos.2 (discRadicand_pos (hw.mem s hs))).ne').smul hZ
  have hcp : IsDiscChordPair U V := by
    refine ⟨hcomp hu, hcomp hv, fun s hs => norm_triangleDisc_lt_one
      (hu.mem s (Ioo_subset_Icc_self hs)) (hu.pos s hs), fun s hs => norm_triangleDisc_lt_one
      (hv.mem s (Ioo_subset_Icc_self hs)) (hv.pos s hs), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · show ‖triangleDisc (u 0)‖ = 1
      rw [hu.start]; exact norm_triangleDisc_eq_one (hQmem 0) (sideAt_add_two _ _)
    · show ‖triangleDisc (u 1)‖ = 1
      rw [hu.stop]; exact norm_triangleDisc_eq_one (hQmem 1) (sideAt_add_two _ _)
    · show ‖triangleDisc (v 0)‖ = 1
      rw [hv.start]; exact norm_triangleDisc_eq_one (hQmem 2) (sideAt_add_two _ _)
    · show ‖triangleDisc (v 1)‖ = 1
      rw [hv.stop]; exact norm_triangleDisc_eq_one (hQmem 3) (sideAt_add_two _ _)
    · simp only [U, V, hu.start, hu.stop, hv.start, hv.stop]
      have key : ∀ i j : Fin 4, i ≠ j → triangleDisc (Q i) ≠ triangleDisc (Q j) := fun i j hij e =>
        hij (hQinj (triangleDisc_injOn (hQmem i) (hQmem j) e))
      exact ⟨key 0 2 (by decide), key 0 3 (by decide), key 1 2 (by decide), key 1 3 (by decide)⟩
    · intro s hs t ht he
      have he' : u s = v t := triangleDisc_injOn (hu.mem s (Ioo_subset_Icc_self hs))
        (hv.mem t (Ioo_subset_Icc_self ht)) he
      obtain ⟨a, b, ha, hb, hab⟩ := htr s hs t ht he'
      refine ⟨_, _, hasDerivAt_triangleDisc ha (hu.mem s (Ioo_subset_Icc_self hs)),
        hasDerivAt_triangleDisc hb (hv.mem t (Ioo_subset_Icc_self ht)), ?_⟩
      rw [← he']
      exact im_conj_triangleDiscDeriv_mul_ne_zero (hu.mem s (Ioo_subset_Icc_self hs))
        (hu.pos s hs) (hu.sum_deriv_eq_zero hs ha) (hv.sum_deriv_eq_zero ht hb) hab
  have hmeet : arcMeetings u v = discMeetings U V := by
    ext z
    refine ⟨fun h => ⟨h.1, h.2.1, congrArg triangleDisc h.2.2⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
    exact triangleDisc_injOn (hu.mem _ (Ioo_subset_Icc_self h.1))
      (hv.mem _ (Ioo_subset_Icc_self h.2.1)) h.2.2
  have hturn := exp_endsTurn_eq (φ := fun i => triangleDisc (Q i)) hτ fun i j k h1 h2 =>
    im_conj_triangleDisc_sub_pos (hmemP i) (hmemP j) (hmemP k)
      (boundaryLT_of_key_lt (hmemP i) (hmemP j) h1) (boundaryLT_of_key_lt (hmemP j) (hmemP k) h2)
  have hpow := hcp.neg_one_pow_ncard
  simp only [U, V, hu.start, hu.stop, hv.start, hv.stop] at hpow
  refine ⟨hmeet ▸ hcp.finite_discMeetings, ?_⟩
  rw [hmeet]
  have heq : (-1 : ℂ) ^ (discMeetings U V).ncard = _ := hpow.trans hturn
  have hbit : ∀ i j : Fin 4, endLT ((f, (P i).1), (P i).2) ((f, (P j).1), (P j).2) =
      ((if boundaryKey (P i) < boundaryKey (P j) then 1 else 0 : ℕ) : ZMod 2) := by
    intro i j
    rw [endLT]
    by_cases h : boundaryKey (P i) < boundaryKey (P j)
    · rw [if_pos h, Nat.cast_one, if_pos]
      exact ⟨rfl, boundaryLT_of_key_lt (hmemP i) (hmemP j) h⟩
    · rw [if_neg h, Nat.cast_zero, if_neg]
      exact fun h' => h (key_lt_of_boundaryLT (hmemP i) (hmemP j) h'.2)
  have hb02 := hbit 0 2; have hb03 := hbit 0 3; have hb12 := hbit 1 2; have hb13 := hbit 1 3
  simp only [hP, Matrix.cons_val] at hb02 hb03 hb12 hb13 heq
  simp only [crossParity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hb02, hb03, hb12, hb13, ← add_assoc, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff']
  rw [neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (n := (_ + _ : ℕ))] at heq
  rcases Nat.mod_two_eq_zero_or_one (discMeetings U V).ncard with h1 | h1 <;>
    rw [h1] at heq ⊢ <;>
    rcases Nat.mod_two_eq_zero_or_one (_ + _ : ℕ) with h2 | h2 <;> rw [h2] at heq ⊢ <;>
    norm_num at heq

end Surface
