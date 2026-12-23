/-
The middle lines of the third tangle of an exchange of states.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Pictures
import Canon.Lemmas.Skein.Wall.CapWindows

/-!
# The middle lines of the third tangle of an exchange

In the picture of an exchange of states the third tangle is the first one with a cap instead of two
strands.  It has a parametrisation of which the transversals, and so the framed middle lines, are
those of the first tangle, with those of the cap instead of those of the strands, and which has the
same ends but for those of the strands.

## Main definitions

* `Links5.IsSameEnd a q a' q'`: two bands agree near an end, up to a constant change of the speed.
* `Links5.transversals c a`: the transversals of a system of bands.

## Main results

* `Links5.exists_capTransversals`: the parametrisation of the third tangle, with its transversals.
-/

open Set Skein
open Canon.Skein (FramedPoint)
open Skein.KRel (fromEnd fromEnd_mem_Icc coreDom halfChart halfZoneCoord capTrim capPieceStart
  capPieceLen capPieceMap capPiece upperStrand lowerStrand capRibbon IsStrandParam)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {F : Type*} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The bands `a` near the end `q` are the bands `a'` near the end `q'`, up to a constant change of
the speed. -/
def IsSameEnd (a : Fin m → ℝ × ℝ → F × ℝ) (q : Fin m × Bool) (a' : Fin m' → ℝ × ℝ → F × ℝ)
    (q' : Fin m' × Bool) : Prop :=
  ∃ v > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
    a q.1 (fromEnd q.2 τ, s) = a' q'.1 (fromEnd q'.2 (v * τ), s)

theorem IsSameEnd.symm {a' : Fin m' → ℝ × ℝ → F × ℝ} {q : Fin m × Bool} {q' : Fin m' × Bool}
    (h : IsSameEnd a q a' q') : IsSameEnd a' q' a q := by
  obtain ⟨v, hv, δ, hδ, h⟩ := h
  refine ⟨v⁻¹, inv_pos.2 hv, v * δ, mul_pos hv hδ, fun τ hτ s hs => ?_⟩
  have h1 := h (v⁻¹ * τ) ⟨mul_nonneg (inv_nonneg.2 hv.le) hτ.1, (inv_mul_le_iff₀ hv).2 hτ.2⟩ s hs
  rw [mul_inv_cancel_left₀ hv.ne'] at h1
  exact h1.symm

/-- The transversals of the bands `c`, `a`. -/
def transversals (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) : Set (ℝ → F × ℝ) :=
  {g | ∃ x, ∃ t ∈ coreDom (n := n) (m := m) x, EqOn g (fun s => Sum.elim c a x (t, s)) (Icc (-1) 1)}

/-- The transversals of the two standard strands, up to the distance `19/8` from the boundary. -/
def strandTransversals (ψ : EuclideanHalfSpace 2 → F) (f : ℝ → ℝ) : Set (ℝ → F × ℝ) :=
  {g | ∃ x ∈ Icc (0 : ℝ) (19 / 8), EqOn g (fun s => upperStrand ψ f (x, s)) (Icc (-1) 1) ∨
    EqOn g (fun s => lowerStrand ψ f (x, s)) (Icc (-1) 1)}

/-- The transversals of the standard cap, up to the distance `19/8` from the boundary. -/
def capTransversals (ψ : EuclideanHalfSpace 2 → F) (f : ℝ → ℝ) : Set (ℝ → F × ℝ) :=
  {g | ∃ q : ℝ, q ^ 2 ≤ 7 / 8 ∧ EqOn g (fun s => capRibbon ψ f (q, s)) (Icc (-1) 1)}

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The framed point of the middle line on a transversal. -/
def transversalFrame (g : ℝ → F × ℝ) : FramedPoint F :=
  coreFrame (fun p => g p.2) 0

theorem transversalFrame_eq {g : ℝ → F × ℝ} {b : ℝ × ℝ → F × ℝ} {t : ℝ}
    (h : EqOn g (fun s => b (t, s)) (Icc (-1) 1)) : transversalFrame g = coreFrame b t :=
  coreFrame_congr (Filter.mem_of_superset (Icc_mem_nhds (by norm_num) (by norm_num)) h)

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}
  {ψ : EuclideanHalfSpace 2 → F} {f : ℝ → ℝ} {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}

/-- The transversals of the bands `c`, `a` without the two strands. -/
def restTransversals (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (ju jl : Fin m)
    (eu el : Bool) (μu μl : ℝ) : Set (ℝ → F × ℝ) :=
  {g | ∃ k : Fin n ⊕ Fin m, ∃ y ∈ Icc 0 (capPieceLen ju jl eu el μu μl (some k)),
    EqOn g (fun s => Sum.elim c a k (capPieceStart ju jl eu el μu μl k + y, s)) (Icc (-1) 1)}

/-- The transversals of a parametrisation with standard strands. -/
theorem transversals_eq_rest_union (h : IsStrandParam o ψ f c a ju jl eu el μu μl) :
    transversals c a = restTransversals c a ju jl eu el μu μl ∪ strandTransversals ψ f := by
  have h19 : (19 / 8 : ℝ) ≤ 5 / 2 := by norm_num
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro g ⟨k | j, s, hs, hg⟩
    · refine Or.inl ⟨.inl k, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        fun t ht => (hg ht).trans ?_⟩
      have e : (0 : ℝ) + Int.fract s = s + (-⌊s⌋ : ℤ) := by
        rw [Int.fract]
        push_cast
        ring
      show c k (s, t) = c k ((0 : ℝ) + Int.fract s, t)
      rw [e]
      exact (apply_add_int_of_periodic (h.param.1.1.2.1 k) _ s t).symm
    · have hs' : s ∈ Icc (0 : ℝ) 1 := hs
      by_cases hcut : ∀ e : Bool, capTrim ju jl eu el μu μl j e ≤ fromEnd e s
      · have h0 : capTrim ju jl eu el μu μl j false ≤ s := hcut false
        have h1 : capTrim ju jl eu el μu μl j true ≤ 1 - s := hcut true
        refine Or.inl ⟨.inr j, s - capTrim ju jl eu el μu μl j false, ⟨sub_nonneg.2 h0, ?_⟩,
          fun t ht => (hg ht).trans ?_⟩
        · show s - capTrim ju jl eu el μu μl j false ≤
            1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true
          linarith
        · show a j (s, t) = a j (capTrim ju jl eu el μu μl j false +
            (s - capTrim ju jl eu el μu μl j false), t)
          rw [add_sub_cancel]
      · obtain ⟨e, he⟩ := not_forall.1 hcut
        rw [not_le] at he
        have hτ := (fromEnd_mem_Icc e hs').1
        have hse : fromEnd e (fromEnd e s) = s := KRel.fromEnd_fromEnd e s
        unfold capTrim at he
        split_ifs at he with h1 h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          have hμ := h.speed_upper_pos
          have hx := ((lt_div_iff₀ hμ).1 he).le
          refine Or.inr ⟨fromEnd e s * μu, ⟨mul_nonneg hτ hμ.le, hx⟩,
            Or.inl fun t ht => (hg ht).trans ?_⟩
          dsimp only
          rw [← h.upper' ⟨mul_nonneg hτ hμ.le, hx.trans h19⟩ ht, mul_div_cancel_right₀ _ hμ.ne',
            hse]
          rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          have hμ := h.speed_lower_pos
          have hx := ((lt_div_iff₀ hμ).1 he).le
          refine Or.inr ⟨fromEnd e s * μl, ⟨mul_nonneg hτ hμ.le, hx⟩,
            Or.inr fun t ht => (hg ht).trans ?_⟩
          dsimp only
          rw [← h.lower' ⟨mul_nonneg hτ hμ.le, hx.trans h19⟩ ht, mul_div_cancel_right₀ _ hμ.ne',
            hse]
          rfl
        · exact absurd he hτ.not_gt
  · rintro g ⟨k, y, hy, hg⟩
    exact ⟨k, _, h.capPieceStart_add_mem k hy, hg⟩
  · rintro g ⟨x, hx, hg | hg⟩
    · exact ⟨.inr ju, _, (h.fromEnd_upper_mem ⟨hx.1, hx.2.trans h19⟩ (s := 0) (by simp)).1,
        fun t ht => (hg ht).trans (h.upper' ⟨hx.1, hx.2.trans h19⟩ ht).symm⟩
    · exact ⟨.inr jl, _, (h.fromEnd_lower_mem ⟨hx.1, hx.2.trans h19⟩ (s := 0) (by simp)).1,
        fun t ht => (hg ht).trans (h.lower' ⟨hx.1, hx.2.trans h19⟩ ht).symm⟩

/-- Without the two strands the middle lines are off the part of the half-ball near the boundary. -/
theorem notMem_of_mem_restTransversals (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
    {g : ℝ → F × ℝ} (hg : g ∈ restTransversals c a ju jl eu el μu μl) :
    g 0 ∉ Prod.map ψ f '' {p | p ∈ standardHalfBall ∧ p.1.1 0 < 19 / 8} := by
  rintro ⟨p, ⟨hp, hp'⟩, he⟩
  obtain ⟨k, y, hy, hg⟩ := hg
  rw [hg (show (0 : ℝ) ∈ Icc (-1) 1 by simp)] at he
  have hz : halfZoneCoord p ∈ KRel.halfBox :=
    KRel.halfZoneCoord_image_standardHalfBall ▸ mem_image_of_mem _ hp
  have hz' : (halfZoneCoord p).1.1 < 19 / 8 := hp'
  have he' : Sum.elim c a k (capPieceStart ju jl eu el μu μl k + y, 0) =
      halfChart ψ f (halfZoneCoord p) := by
    rw [KRel.halfChart_eq, KRel.halfZonePt_halfZoneCoord]
    exact he.symm
  rcases k with i | j
  · exact h.closed_ne_halfChart i _ (by simp) hz (by linarith) he'
  · have hs := h.capPieceStart_add_mem (.inr j) hy
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
    have hne := h.ne_and_lt.1
    have htrim : ∀ e, capTrim ju jl eu el μu μl j e ≤
        fromEnd e (capPieceStart ju jl eu el μu μl (.inr j : Fin n ⊕ Fin m) + y) := fun e => by
      obtain ⟨hy0, hy1⟩ := hy
      change y ≤ 1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true at hy1
      cases e
      · show capTrim ju jl eu el μu μl j false ≤ capTrim ju jl eu el μu μl j false + y
        linarith
      · show capTrim ju jl eu el μu μl j true ≤ 1 - (capTrim ju jl eu el μu μl j false + y)
        linarith
    rcases h.eq_of_eq_halfChart (p := (capPieceStart ju jl eu el μu μl (.inr j : Fin n ⊕ Fin m) + y,
      0)) ⟨hs, h0⟩ hz (by linarith) he' with ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩
    · have h2 := htrim eu
      dsimp only at h1
      rw [KRel.capTrim_upper, h1, KRel.fromEnd_fromEnd,
        div_le_div_iff_of_pos_right h.speed_upper_pos] at h2
      exact hz'.not_ge h2
    · have h2 := htrim el
      dsimp only at h1
      rw [KRel.capTrim_lower hne, h1, KRel.fromEnd_fromEnd,
        div_le_div_iff_of_pos_right h.speed_lower_pos] at h2
      exact hz'.not_ge h2

/-- **The transversals of the third tangle of an exchange.**  It has a parametrisation with the
transversals of the first tangle, the cap replacing the two strands, and with the same ends but for
those of the strands. -/
theorem exists_capTransversals [T2Space F] {T₃ : StatedSurfaceTangle (𝓡∂ 2) F}
    (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
    (h₃ : T₃.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall))
    (hout : bandSystemSet c a \ Prod.map ψ f '' standardHalfBall =
      T₃.1.1 \ Prod.map ψ f '' standardHalfBall) :
    ∃ (n₃ m₃ : ℕ) (c₃ : Fin n₃ → ℝ × ℝ → F × ℝ) (a₃ : Fin m₃ → ℝ × ℝ → F × ℝ)
      (σ₃ : Fin m₃ → Bool → ℤˣ) (h₃ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c₃ a₃)
      (G : Set (ℝ → F × ℝ)), T₃ = StatedTangle.ofParam h₃ σ₃ ∧
      transversals c a = G ∪ strandTransversals ψ f ∧
      transversals c₃ a₃ = G ∪ capTransversals ψ f ∧
      (∀ g ∈ G, g 0 ∉ Prod.map ψ f '' {p | p ∈ standardHalfBall ∧ p.1.1 0 < 19 / 8}) ∧
      (∀ q₃ : Fin m₃ × Bool, ∃ q : Fin m × Bool, q ≠ (ju, eu) ∧ q ≠ (jl, el) ∧
        IsSameEnd a₃ q₃ a q) ∧
      ∀ q : Fin m × Bool, q ≠ (ju, eu) → q ≠ (jl, el) → ∃ q₃ : Fin m₃ × Bool,
        IsSameEnd a q a₃ q₃ := by
  obtain ⟨q, n₃, m₃, c₃, a₃, σ₃, hp₃, hq, hq', hq0, hq1, hT, hwin, hcov, hend, -, -, -, -⟩ :=
    h.exists_capParam_windows h₃ hout
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hμ : 0 < μu + μl := add_pos hμu hμl
  have hlen : ∀ p : Option (Fin n ⊕ Fin m), 0 < capPieceLen ju jl eu el μu μl p := fun p =>
    h.capMargin_pos_lt.1.trans (h.capMargin_lt_capPieceLen p)
  -- every piece is a window
  have hwin' : ∀ p, ∃ (k : Fin n₃ ⊕ Fin m₃) (s₀ w : ℝ), w ≠ 0 ∧
      ∀ x ∈ Icc 0 (capPieceLen ju jl eu el μu μl p), s₀ + w * x ∈ coreDom (n := n₃) (m := m₃) k ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c₃ a₃ k (s₀ + w * x, t) =
          capPieceMap ju jl eu el μu μl ψ f q c a p (x, t) := fun p => by
    obtain ⟨k, s₀, w, hw, hx⟩ := hwin p
    exact ⟨k, s₀, w, hw, fun x hx' => hx x (Or.inl hx'.1) (Or.inl hx'.2)⟩
  -- the ends
  have hends : ∀ p : Fin m × Bool, p ≠ (ju, eu) → p ≠ (jl, el) → ∃ q₃ : Fin m₃ × Bool,
      IsSameEnd a p a₃ q₃ := by
    rintro ⟨j, e⟩ h1 h2
    have htrim : capTrim ju jl eu el μu μl j e = 0 := KRel.capTrim_of_ne h1 h2
    obtain ⟨L, hL, hL0⟩ : ∃ L, L = capPieceLen ju jl eu el μu μl (some (.inr j) :
        Option (Fin n ⊕ Fin m)) ∧ 0 < L := ⟨_, rfl, hlen _⟩
    -- the window, from the end
    obtain ⟨k, s₀, w, hw, hx⟩ : ∃ (k : Fin n₃ ⊕ Fin m₃) (s₀ w : ℝ), w ≠ 0 ∧
        ∀ τ ∈ Icc 0 L, s₀ + w * τ ∈ coreDom (n := n₃) (m := m₃) k ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim c₃ a₃ k (s₀ + w * τ, t) = a j (fromEnd e τ, t) := by
      obtain ⟨k, s₀, w, hw, hx⟩ := hwin' (some (.inr j))
      rw [← hL] at hx
      cases e with
      | false =>
        refine ⟨k, s₀, w, hw, fun τ hτ => ⟨(hx τ hτ).1, fun t ht => ((hx τ hτ).2 t ht).trans ?_⟩⟩
        show a j (capTrim ju jl eu el μu μl j false + τ, t) = a j (τ, t)
        rw [htrim, zero_add]
      | true =>
        refine ⟨k, s₀ + w * L, -w, neg_ne_zero.2 hw, fun τ hτ => ?_⟩
        have hτ' := hx (L - τ) ⟨sub_nonneg.2 hτ.2, sub_le_self _ hτ.1⟩
        rw [show s₀ + w * L + -w * τ = s₀ + w * (L - τ) by ring]
        refine ⟨hτ'.1, fun t ht => (hτ'.2 t ht).trans ?_⟩
        show a j (capTrim ju jl eu el μu μl j false + (L - τ), t) = a j (1 - τ, t)
        rw [hL, show capPieceLen ju jl eu el μu μl (some (.inr j) : Option (Fin n ⊕ Fin m)) =
          1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true from rfl, htrim]
        congr 2
        ring
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
    have hb : Sum.elim c₃ a₃ k (s₀ + w * 0, 0) ∈
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := by
      rw [(hx 0 ⟨le_rfl, hL0.le⟩).2 0 h0]
      exact (h.param.1.2.2.2.2.1 j (fromEnd e 0, 0) ⟨fromEnd_mem_Icc e (by simp), h0⟩).2 (by
        cases e <;> simp)
    obtain ⟨j₃, rfl, hs⟩ := (hp₃.1.elim_mem_boundary_iff (hx 0 ⟨le_rfl, hL0.le⟩).1 h0).1 hb
    rw [mul_zero, add_zero] at hs
    have hxL : s₀ + w * L ∈ Icc (0 : ℝ) 1 := (hx L ⟨hL0.le, le_rfl⟩).1
    rcases hs with rfl | rfl
    · have hw0 : 0 < w := hw.lt_or_gt.resolve_left fun hw' => by
        nlinarith [hxL.1, mul_pos_of_neg_of_neg hw' (neg_lt_zero.2 hL0)]
      refine ⟨(j₃, false), w, hw0, L, hL0, fun τ hτ t ht => ((hx τ hτ).2 t ht).symm.trans ?_⟩
      show a₃ j₃ (0 + w * τ, t) = a₃ j₃ (w * τ, t)
      rw [zero_add]
    · have hw0 : w < 0 := hw.lt_or_gt.resolve_right fun hw' => by
        nlinarith [hxL.2, mul_pos hw' hL0]
      refine ⟨(j₃, true), -w, neg_pos.2 hw0, L, hL0, fun τ hτ t ht =>
        ((hx τ hτ).2 t ht).symm.trans ?_⟩
      show a₃ j₃ (1 + w * τ, t) = a₃ j₃ (1 - -w * τ, t)
      rw [neg_mul, sub_neg_eq_add]
  refine ⟨n₃, m₃, c₃, a₃, σ₃, hp₃, restTransversals c a ju jl eu el μu μl, hT,
    transversals_eq_rest_union h, ?_, fun g hg => notMem_of_mem_restTransversals h hg, ?_, hends⟩
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro g ⟨k, s, hs, hg⟩
      obtain ⟨_ | p, y, hy, hyt⟩ := hcov k s hs
      · exact Or.inr ⟨_, IsStrandParam.capParam_sq_le hμu hμl hq' hq0 hq1 hy,
          fun t ht => (hg ht).trans (hyt t ht)⟩
      · exact Or.inl ⟨p, y, hy, fun t ht => (hg ht).trans (hyt t ht)⟩
    · rintro g ⟨k, y, hy, hg⟩
      obtain ⟨k₃, s₀, w, -, hx⟩ := hwin' (some k)
      exact ⟨k₃, _, (hx y hy).1, fun t ht => (hg ht).trans ((hx y hy).2 t ht).symm⟩
    · rintro g ⟨r, hr, hg⟩
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Icc 0 (capPieceLen (n := n) ju jl eu el μu μl none),
          q ((μu + μl) * (y - 1 / (8 * μu))) = r := by
        have hc : Continuous fun y => q ((μu + μl) * (y - 1 / (8 * μu))) :=
          hq.continuous.comp (by fun_prop)
        refine intermediate_value_Icc (hlen none).le hc.continuousOn ?_
        have e0 : q ((μu + μl) * (0 - 1 / (8 * μu))) = -√(7 / 8) := by
          rw [hq0 _ (mul_nonpos_of_nonneg_of_nonpos hμ.le (by
            rw [zero_sub, neg_nonpos]
            positivity))]
          congr 2
          field_simp
          ring
        have e1 : (μu + μl) * (capPieceLen (n := n) ju jl eu el μu μl none - 1 / (8 * μu)) =
            1 / 2 + (μu + μl) / (8 * μl) := by
          show (μu + μl) * (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) - 1 / (8 * μu)) = _
          field_simp
          ring
        have e2 : q (1 / 2 + (μu + μl) / (8 * μl)) = √(7 / 8) := by
          rw [hq1 _ (le_add_of_nonneg_right (by positivity))]
          congr 1
          field_simp
          ring
        simp only [e0, e1, e2]
        exact abs_le.1 (Real.abs_le_sqrt hr)
      obtain ⟨k₃, s₀, w, -, hx⟩ := hwin' none
      exact ⟨k₃, _, (hx y hy).1, fun t ht => (hg ht).trans ((hx y hy).2 t ht).symm⟩
  · rintro ⟨j₃, e₃⟩
    obtain ⟨j, e, h1, h2, h4⟩ := hend j₃ e₃
    obtain ⟨⟨j', e'⟩, h5⟩ := hends (j, e) h1 h2
    have hE : ∀ e : Bool, fromEnd e 0 = if e then 1 else 0 := fun e => by cases e <;> simp
    have hinj : ∀ e e' : Bool, (if e then 1 else 0 : ℝ) = (if e' then 1 else 0) → e = e' := by
      intro e e'
      cases e <;> cases e' <;> simp
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
    obtain ⟨v, hv, δ, hδ, h6⟩ := id h5
    have h7 := (h4 0 h0).trans ((congrArg (fun t => a j (t, 0)) (hE e).symm).trans
      (h6 0 ⟨le_rfl, hδ.le⟩ 0 h0))
    rw [mul_zero, hE] at h7
    have hm : ∀ e : Bool, ((if e then 1 else 0 : ℝ), (0 : ℝ)) ∈ bandRect := fun e =>
      ⟨by cases e <;> simp, h0⟩
    obtain ⟨rfl, h8⟩ := hp₃.1.2.2.2.1 _ _ _ (hm e₃) _ (hm e') h7
    obtain rfl := hinj e₃ e' (congrArg Prod.fst h8)
    exact ⟨(j, e), h1, h2, h5.symm⟩

end Links5
