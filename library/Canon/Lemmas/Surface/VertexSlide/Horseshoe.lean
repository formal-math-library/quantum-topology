/-
Normal curve systems at a vertex with a single corner which is not cut off: the horseshoe.
-/
import Canon.Lemmas.Surface.NormalCurve.ClosedRun
import Canon.Lemmas.Surface.NormalCurve.ReverseSystem
import Canon.Lemmas.Surface.VertexSlide.CombOld

/-!
# The horseshoe at a vertex with one corner which is not cut off

Let a cut normal curve system of an ideal triangulation without boundary sides have numbers of
points on the sides which come from corner numbers `x`, and let `c` be a corner with `x c = 0`
whose vertex has `d ≥ 2` corners, the other `d - 1` of them with positive corner numbers.  The
strand nearest to the vertex then goes all the way round it: it enters the face of `c` through
the side opposite to the vertex, cuts off the corners `σ c, …, σ^(d-1) c` in turn, where `σ` is
the permutation of the corners around their vertices (`Surface.IdealRealization.cornerPerm`),
comes back into the face of `c` and leaves it through the side by which it came in, at the
point next to its point of entry.  No run of corners at such a vertex can be slid across it:
`Surface.IsSlideRun` asks for two corners which are not cut off.

## Main statements

* `Surface.isItineraryStep_enter`: the step by which the strand comes into the horseshoe.
* `Surface.IdealTriangulation.IsCutCurveOf.gap_of_sideRank`: two pieces of a cut curve which
  end and start at neighbouring points on one side of an edge continue, on the other side, in
  one face, with no point of the curve system between them.
* `Surface.IdealTriangulation.IsCutStructure.ncard_inter_edgeSet_lt_of_sameCycle`: a subset
  which has lost the starting points of the pieces round a vertex has fewer points on the edge
  of every edge end at that vertex.
* `Surface.IdealTriangulation.IsNormalSystem.exists_isCutCurveOf_horseshoe`: one curve of the
  system, run forwards or backwards, is a cut curve whose pieces `0, …, d` are the horseshoe.
* `Surface.IdealTriangulation.IsNormalSystem.exists_horseshoe_gap`: the same curve, as a curve
  of a normal system with the same points, with the gap of the horseshoe: its pieces `-1` and
  `d + 1` lie in the face beyond the side through which the horseshoe comes in and goes out,
  and no point of the system lies on that side between them.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

open IdealRealization

variable {F E : Type*}

/-- **The step into a horseshoe.**  For numbers of points on the sides which come from corner
numbers `x`: in a face whose corner `c.2` is not cut off, while the corner `c.2 + 2` is, the
arc from the point of rank `x c.1 (c.2 + 1)` of the side `c.2 + 1`, the outermost arc around
the corner `c.2 + 2`, ends at the last point of the side `c.2 + 2`, and the next face is
entered at the first point of the side at which the corner after `c` around the vertex
starts. -/
theorem isItineraryStep_enter {side : F → Fin 3 → E} (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) {x : F → Fin 3 → ℕ} {c : F × Fin 3}
    (h0 : x c.1 c.2 = 0) (h2 : 0 < x c.1 (c.2 + 2)) :
    IsItineraryStep side (fun g k => x g k + x g (k + 1)) (c.1, c.2 + 1, x c.1 (c.2 + 1))
      ((cornerPerm hs hb c).1, (cornerPerm hs hb c).2, 0) := by
  obtain ⟨h, a⟩ := c
  change x h a = 0 at h0
  change 0 < x h (a + 2) at h2
  obtain ⟨hp1, hp2⟩ := partner_spec (hb h (a + 2))
  refine ⟨a + 2, x h (a + 2) - 1, Or.inl ⟨(add_one_add_one a).symm, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change x h (a + 2) - 1 + x h (a + 1) + 1 = x h (a + 1) + x h (a + 1 + 1)
    rw [add_one_add_one]
    omega
  · change x h (a + 1) + x h (a + 1 + 1) + (x h (a + 1 + 2) + x h (a + 1 + 2 + 1)) ≤
      2 * x h (a + 1) + (x h (a + 1 + 1) + x h (a + 1 + 1 + 1))
    rw [add_one_add_two, add_one_add_one, add_two_add_one]
    omega
  · rw [cornerPerm_apply]
    exact hp1
  · rw [cornerPerm_apply]
    exact hp2
  · change 0 + (x h (a + 2) - 1) + 1 = x h (a + 2) + x h (a + 2 + 1)
    rw [add_two_add_one]
    omega

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {lam : IdealTriangulation S F E}

/-- **Neighbours across an edge.**  Let the piece `j₂` of a cut curve of `C` end on the side of
the face on which the piece `j₁ + 1` starts, at the point of `C` just before the starting point
of that piece.  Then, on the other side of the edge, the pieces `j₁` and `j₂ + 1` lie in one
face, the piece `j₂ + 1` starts on the side through which the piece `j₁` leaves, at the point
of `C` just after the end point of that piece, and no point of `C` lies on this side strictly
between the two. -/
theorem IsCutCurveOf.gap_of_sideRank {C : Set S} {δ : ℝ → S} {M : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} (h : lam.IsCutCurveOf C δ M t f a b y)
    {j₁ j₂ : ℤ} (hf : f j₂ = f (j₁ + 1)) (hab : b j₂ = a (j₁ + 1))
    (hr : lam.sideRank C (f j₂) (b j₂) (y j₂ (t (j₂ + 1)) (b j₂ + 1)) + 1 =
      lam.sideRank C (f (j₁ + 1)) (a (j₁ + 1)) (y (j₁ + 1) (t (j₁ + 1)) (a (j₁ + 1) + 1))) :
    f (j₂ + 1) = f j₁ ∧ a (j₂ + 1) = b j₁ ∧
      lam.sideRank C (f j₁) (b j₁) (y j₁ (t (j₁ + 1)) (b j₁ + 1)) + 1 =
        lam.sideRank C (f (j₂ + 1)) (a (j₂ + 1))
          (y (j₂ + 1) (t (j₂ + 1)) (a (j₂ + 1) + 1)) ∧
      ∀ z : idealTriangle, (z : Fin 3 → ℝ) (b j₁ + 2) = 0 →
        min (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y (j₂ + 1) (t (j₂ + 1)) (b j₁ + 1)) <
          (z : Fin 3 → ℝ) (b j₁ + 1) →
        (z : Fin 3 → ℝ) (b j₁ + 1) <
          max (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y (j₂ + 1) (t (j₂ + 1)) (b j₁ + 1)) →
        lam.faceMap (f j₁) z ∉ C := by
  -- the two pieces beyond the edge are on one side of it
  have hside1 := h.cut.side_eq j₁
  have hside2 := h.cut.side_eq j₂
  have hne1 := h.cut.side_ne j₁
  have hne2 := h.cut.side_ne j₂
  rw [hf, hab] at hside2 hne2
  have hpq : (f j₁, b j₁) = (f (j₂ + 1), a (j₂ + 1)) := by
    rcases lam.sideLeTwo (f j₁, b j₁) (f (j₁ + 1), a (j₁ + 1)) (f (j₂ + 1), a (j₂ + 1)) hside1
      hside2 with h1 | h1 | h1
    · exact absurd h1 hne1
    · exact absurd h1 hne2
    · exact h1
  obtain ⟨hf', ha'⟩ := Prod.mk.inj hpq
  -- the ranks
  have s1 := h.cut.sideRank_start_succ h.subset h.finite j₁
  have s2 := h.cut.sideRank_start_succ h.subset h.finite j₂
  have hN : (lam.sideParams C (f j₂) (b j₂)).ncard = (lam.sideParams C (f j₁) (b j₁)).ncard := by
    rw [ncard_sideParams, ncard_sideParams, hf, hab, hside1]
  have hrank : lam.sideRank C (f j₁) (b j₁) (y j₁ (t (j₁ + 1)) (b j₁ + 1)) + 1 =
      lam.sideRank C (f (j₂ + 1)) (a (j₂ + 1))
        (y (j₂ + 1) (t (j₂ + 1)) (a (j₂ + 1) + 1)) := by
    omega
  refine ⟨hf'.symm, ha'.symm, hrank, fun z hz hlt hgt hmem => ?_⟩
  -- a point strictly between the two would have a rank strictly between theirs
  have hfin := h.finite (f j₁) (b j₁)
  have hτ₁ : y j₁ (t (j₁ + 1)) (b j₁ + 1) ∈ lam.sideParams C (f j₁) (b j₁) :=
    ⟨δ (t (j₁ + 1)), h.subset (mem_range_self _), h.cut.isSidePoint_stop j₁⟩
  have hτ₂ : y (j₂ + 1) (t (j₂ + 1)) (b j₁ + 1) ∈ lam.sideParams C (f j₁) (b j₁) := by
    have h1 := h.cut.isSidePoint_start (j₂ + 1)
    rw [← hf', ← ha'] at h1
    exact ⟨δ (t (j₂ + 1)), h.subset (mem_range_self _), h1⟩
  have hτ : (z : Fin 3 → ℝ) (b j₁ + 1) ∈ lam.sideParams C (f j₁) (b j₁) :=
    ⟨lam.faceMap (f j₁) z, hmem, z, hz, rfl, rfl⟩
  rw [← hf', ← ha'] at hrank
  have key : ∀ {τ τ' : ℝ}, τ ∈ lam.sideParams C (f j₁) (b j₁) → τ < τ' →
      lam.sideRank C (f j₁) (b j₁) τ < lam.sideRank C (f j₁) (b j₁) τ' :=
    fun hτ hlt => ncard_inter_Iio_lt_of_lt hfin hτ hlt
  rcases min_lt_iff.1 hlt with h1 | h1 <;> rcases lt_max_iff.1 hgt with h2 | h2
  · exact lt_asymm h1 h2
  · have k1 := key hτ₁ h1
    have k2 := key hτ h2
    omega
  · have k1 := key hτ₂ h1
    have k2 := key hτ h2
    omega
  · exact lt_asymm h1 h2

/-- **The pieces round a vertex cross every edge end at it.**  Let the piece `i` of a cut
closed curve, for `1 ≤ i ≤ d`, start on the side at which the corner `σ^i c` starts, where `d`
is the number of corners at the vertex of `c`.  Then every edge end `q` at this vertex, the
start of the side `q.2` of the face `q.1`, carries the starting point of one of these
pieces. -/
theorem IsCutStructure.exists_mem_edgeSet_of_sameCycle {δ : ℝ → S} {M : ℕ} {t : ℤ → ℝ}
    {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (h : lam.IsCutStructure δ M t f a b y) (hb : ∀ f k, ¬ IsBoundarySide lam.side f k)
    {c : F × Fin 3} {d : ℕ} (hd : Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c = d)
    (hd1 : 1 ≤ d)
    (hfa : ∀ i : ℕ, 1 ≤ i → i ≤ d → (f i, a i) = (cornerPerm lam.sideLeTwo hb ^ i) c)
    {q : F × Fin 3} (hq : (cornerPerm lam.sideLeTwo hb).SameCycle c q) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ δ (t i) ∈ lam.edgeSet (lam.side q.1 q.2) := by
  have key : ∀ i : ℕ, 1 ≤ i → i ≤ d →
      δ (t i) ∈ lam.edgeSet (lam.side ((cornerPerm lam.sideLeTwo hb ^ i) c).1
        ((cornerPerm lam.sideLeTwo hb ^ i) c).2) := by
    intro i h1 hi
    rw [← hfa i h1 hi]
    exact mem_edgeSet_iff_isSidePoint.2 ⟨f i, a i, _, rfl, h.isSidePoint_start i⟩
  obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_exists_pow_lt (by omega)).1 hq
  rw [hd] at hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · refine ⟨d, hd1, le_rfl, ?_⟩
    have h1 := key d hd1 le_rfl
    rw [← hd, pow_minimalPeriod_apply] at h1
    rw [pow_zero, Equiv.Perm.one_apply, ← hd]
    exact h1
  · exact ⟨i, hi0, hi.le, key i hi0 hi.le⟩

/-- **Removing the pieces round a vertex lowers the numbers of points at the vertex.**  In the
situation of `IsCutStructure.exists_mem_edgeSet_of_sameCycle`, let the curve lie in a subset
`C` with finitely many points on the edges, and let `C'` be a subset whose points on the edges
are points of `C`, but none of the starting points of the pieces `1, …, d`.  Then `C'` has
fewer points than `C` on the edge of every edge end at the vertex of `c`. -/
theorem IsCutStructure.ncard_inter_edgeSet_lt_of_sameCycle {C C' : Set S} {δ : ℝ → S} {M : ℕ}
    {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (h : lam.IsCutStructure δ M t f a b y) (hb : ∀ f k, ¬ IsBoundarySide lam.side f k)
    {c : F × Fin 3} {d : ℕ} (hd : Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c = d)
    (hd1 : 1 ≤ d)
    (hfa : ∀ i : ℕ, 1 ≤ i → i ≤ d → (f i, a i) = (cornerPerm lam.sideLeTwo hb ^ i) c)
    (hδ : range δ ⊆ C) (hsub : C' ∩ ⋃ e, lam.edgeSet e ⊆ C)
    (hrem : ∀ i : ℕ, 1 ≤ i → i ≤ d → δ (t i) ∉ C') {q : F × Fin 3}
    (hq : (cornerPerm lam.sideLeTwo hb).SameCycle c q)
    (hfin : (C ∩ lam.edgeSet (lam.side q.1 q.2)).Finite) :
    (C' ∩ lam.edgeSet (lam.side q.1 q.2)).ncard < (C ∩ lam.edgeSet (lam.side q.1 q.2)).ncard := by
  obtain ⟨i, h1, hi, hmem⟩ := h.exists_mem_edgeSet_of_sameCycle hb hd hd1 hfa hq
  refine ncard_lt_ncard ⟨fun p hp => ⟨hsub ⟨hp.1, mem_iUnion.2 ⟨_, hp.2⟩⟩, hp.2⟩, fun hss => ?_⟩
    hfin
  exact hrem i h1 hi (hss ⟨hδ (mem_range_self _), hmem⟩).1

variable [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ} {γ : Fin n → ℝ → S} {K : Fin n → ℕ}
  {T : Fin n → ℤ → ℝ} {G : Fin n → ℤ → F} {A B : Fin n → ℤ → Fin 3}
  {Y : Fin n → ℤ → ℝ → Fin 3 → ℝ} {x : F → Fin 3 → ℕ}

/-- **The curve through a horseshoe.**  Let a cut normal curve system of an ideal triangulation
without boundary sides have numbers of points on the sides which come from corner numbers `x`,
and let `c` be a corner with `x c = 0` whose vertex has `d ≥ 2` corners, such that `x` is
positive at the other corners `σ c, …, σ^(d-1) c` of the vertex.  Then one curve of the system,
run forwards or backwards, is a cut curve with at least `d + 2` pieces in each period of which
the pieces `0, …, d` go round the vertex: the piece `0` enters the face of `c` through the side
`c.2 + 1` opposite to the vertex, at the point of rank `x c.1 (c.2 + 1)`, and leaves it through
the side `c.2 + 2`; the piece `i`, for `1 ≤ i < d`, cuts off the corner `σ^i c`, from the first
point of the side at which this corner starts; the piece `d` enters the face of `c` again, at
the first point of the side `c.2`, and leaves it through the side `c.2 + 1` at the point of
rank `x c.1 (c.2 + 1) - 1`, next to the point at which the piece `0` started. -/
theorem IsNormalSystem.exists_isCutCurveOf_horseshoe (hn : lam.IsNormalSystem γ)
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (K i) (T i) (G i) (A i) (B i) (Y i))
    (hx : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    {c : F × Fin 3} {d : ℕ} (hd : Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c = d)
    (hd2 : 2 ≤ d) (hzero : x c.1 c.2 = 0)
    (hpos : ∀ i : ℕ, 0 < i → i < d → 0 < x ((cornerPerm lam.sideLeTwo hb ^ i) c).1
      ((cornerPerm lam.sideLeTwo hb ^ i) c).2) :
    ∃ (i₀ : Fin n) (ε : ℝ) (R : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      lam.IsCutCurveOf (⋃ i, range (γ i)) (fun s => γ i₀ (ε * s)) (d + 2 + R) t f a b y ∧
      lam.cutState (⋃ i, range (γ i)) t f a y 0 = (c.1, c.2 + 1, x c.1 (c.2 + 1)) ∧
      b 0 = c.2 + 2 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ d → lam.cutState (⋃ i, range (γ i)) t f a y i =
        (((cornerPerm lam.sideLeTwo hb ^ i) c).1, ((cornerPerm lam.sideLeTwo hb ^ i) c).2, 0)) ∧
      (∀ i : ℕ, 1 ≤ i → i < d → b i = ((cornerPerm lam.sideLeTwo hb ^ i) c).2 + 2) ∧
      b d = c.2 + 1 ∧
      lam.sideRank (⋃ i, range (γ i)) c.1 (c.2 + 1) (y d (t (d + 1)) (c.2 + 1 + 1)) + 1 =
        x c.1 (c.2 + 1) := by
  have hNx : (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) =
      fun g k => x g k + x g (k + 1) := funext fun g => funext fun k => hx g k
  have hclose : (cornerPerm lam.sideLeTwo hb ^ d) c = c := by
    rw [← hd, ← Equiv.Perm.iterate_eq_pow]
    exact Function.isPeriodicPt_minimalPeriod _ c
  -- the two other corners of the face of `c` are cut off
  have hfar : 0 < x c.1 (c.2 + 2) := by
    have h1 := ncard_sideParams_partner hb (⋃ i, range (γ i)) c.1 (c.2 + 2)
    rw [← cornerPerm_apply lam.sideLeTwo hb c, hx, hx, add_two_add_one, hzero] at h1
    have h2 := hpos 1 one_pos (by omega)
    rw [pow_one] at h2
    omega
  have hnear : 0 < x c.1 (c.2 + 1) := by
    have hq : cornerPerm lam.sideLeTwo hb ((cornerPerm lam.sideLeTwo hb ^ (d - 1)) c) = c := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
      exact hclose
    have h1 := ncard_sideParams_partner hb (⋃ i, range (γ i))
      ((cornerPerm lam.sideLeTwo hb ^ (d - 1)) c).1
      (((cornerPerm lam.sideLeTwo hb ^ (d - 1)) c).2 + 2)
    rw [← cornerPerm_apply lam.sideLeTwo hb, hq, hx, hx, add_two_add_one, hzero] at h1
    have h2 := hpos (d - 1) (by omega) (by omega)
    omega
  -- the curve through the point of entry
  have hP : ((c.1, c.2 + 1, x c.1 (c.2 + 1)) : F × Fin 3 × ℕ).2.2 <
      (lam.sideParams (⋃ i, range (γ i)) ((c.1, c.2 + 1, x c.1 (c.2 + 1)) : F × Fin 3 × ℕ).1
        ((c.1, c.2 + 1, x c.1 (c.2 + 1)) : F × Fin 3 × ℕ).2.1).ncard := by
    change x c.1 (c.2 + 1) < (lam.sideParams (⋃ i, range (γ i)) c.1 (c.2 + 1)).ncard
    rw [hx, add_one_add_one]
    omega
  obtain ⟨i₀, ε, t, f, a, b, y, hε, hcut, h0⟩ := hn.exists_isCutCurveOf hcs hP
  -- the states of the pieces round the vertex
  have hst : ∀ i : ℕ, 1 ≤ i → i ≤ d → lam.cutState (⋃ i, range (γ i)) t f a y i =
      (((cornerPerm lam.sideLeTwo hb ^ i) c).1, ((cornerPerm lam.sideLeTwo hb ^ i) c).2, 0) := by
    intro i
    induction i with
    | zero => intro h1; omega
    | succ i ih =>
      intro _ hi
      have s1 := hcut.step (i : ℤ)
      have e : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; rfl
      rw [e, pow_succ', Equiv.Perm.mul_apply]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [Nat.cast_zero, hNx, h0] at s1
        rw [Nat.cast_zero, pow_zero, Equiv.Perm.one_apply]
        exact IsItineraryStep.unique lam.sideLeTwo s1
          (isItineraryStep_enter lam.sideLeTwo hb hzero hfar)
      · rw [hNx, ih hi0 (by omega)] at s1
        exact IsItineraryStep.unique lam.sideLeTwo s1
          (isItineraryStep_corner lam.sideLeTwo hb (hpos i hi0 (by omega)))
  have hf0 : f 0 = c.1 := congrArg Prod.fst h0
  have ha0 : a 0 = c.2 + 1 := congrArg (fun P : F × Fin 3 × ℕ => P.2.1) h0
  have hr0 : lam.sideRank (⋃ i, range (γ i)) (f 0) (a 0) (y 0 (t 0) (a 0 + 1)) =
      x c.1 (c.2 + 1) := congrArg (fun P : F × Fin 3 × ℕ => P.2.2) h0
  -- the piece `0` leaves through the side `c.2 + 2`
  have hb0 : b 0 = c.2 + 2 := by
    have hF := hcut.forced 0
    rw [hr0, hf0, ha0] at hF
    rcases hF with ⟨e1, -, -⟩ | ⟨-, -, e3⟩
    · rw [e1, add_one_add_one]
    · exfalso
      simp only [hx] at e3
      rw [add_one_add_one, add_one_add_two, add_two_add_one, hzero] at e3
      omega
  -- the pieces `1, …, d - 1` cut off their corners
  have hbi : ∀ i : ℕ, 1 ≤ i → i < d → b i = ((cornerPerm lam.sideLeTwo hb ^ i) c).2 + 2 := by
    intro i h1 hi
    have hs := hst i h1 hi.le
    have hf : f i = ((cornerPerm lam.sideLeTwo hb ^ i) c).1 := congrArg Prod.fst hs
    have ha : a i = ((cornerPerm lam.sideLeTwo hb ^ i) c).2 :=
      congrArg (fun P : F × Fin 3 × ℕ => P.2.1) hs
    have hr : lam.sideRank (⋃ i, range (γ i)) (f i) (a i) (y i (t i) (a i + 1)) = 0 :=
      congrArg (fun P : F × Fin 3 × ℕ => P.2.2) hs
    have hF := hcut.forced i
    rw [hr] at hF
    have hxi : 0 < x (f i) (a i) := by
      rw [hf, ha]
      exact hpos i h1 hi
    have hlt := lt_add_of_cornerNumbers
      (N := fun k => (lam.sideParams (⋃ i, range (γ i)) (f i) k).ncard) (x := x (f i))
      (fun k => hx (f i) k) (a i) hxi
    rw [(hF.of_rank_zero hlt).1, ha]
  -- the piece `d` leaves the face of `c` next to the point of entry
  have hsd := hst d (by omega) le_rfl
  rw [hclose] at hsd
  have hfd : f d = c.1 := congrArg Prod.fst hsd
  have had : a d = c.2 := congrArg (fun P : F × Fin 3 × ℕ => P.2.1) hsd
  have hrd : lam.sideRank (⋃ i, range (γ i)) (f d) (a d) (y d (t d) (a d + 1)) = 0 :=
    congrArg (fun P : F × Fin 3 × ℕ => P.2.2) hsd
  have hFd := hcut.forced d
  rw [hrd, hfd, had] at hFd
  have hbd : b d = c.2 + 1 ∧ lam.sideRank (⋃ i, range (γ i)) c.1 (c.2 + 1)
      (y d (t (d + 1)) (c.2 + 1 + 1)) + 1 = x c.1 (c.2 + 1) := by
    rcases hFd with ⟨e1, e2, -⟩ | ⟨-, -, e3⟩
    · refine ⟨e1, ?_⟩
      rw [e1] at e2
      simp only [hx] at e2
      rw [hzero] at e2
      omega
    · exfalso
      simp only [hx] at e3
      rw [add_one_add_one, add_two_add_one, hzero] at e3
      omega
  -- the number of pieces
  have hM : d + 2 ≤ K i₀ := by
    by_contra hlt
    have hKpos := hcut.cut.pos
    have h2 := hcut.cut.cutState_add_mul (C := ⋃ i, range (γ i)) 0 1
    rw [show (0 : ℤ) + 1 * (K i₀ : ℕ) = (K i₀ : ℕ) by ring, h0] at h2
    rcases Nat.lt_or_ge d (K i₀) with h3 | h3
    · -- the piece `d + 1` is not in the face of `c` behind its side `c.2 + 1`
      have h4 : K i₀ = d + 1 := by omega
      have h5 := hcut.cut.side_ne d
      rw [hfd, hbd.1] at h5
      apply h5
      have e : ((K i₀ : ℕ) : ℤ) = (d : ℤ) + 1 := by rw [h4]; push_cast; rfl
      rw [e] at h2
      exact Prod.ext (congrArg Prod.fst h2).symm
        (congrArg (fun P : F × Fin 3 × ℕ => P.2.1) h2).symm
    · -- the pieces round the vertex start at points of rank `0`
      rw [hst (K i₀) hKpos h3] at h2
      have h6 := congrArg (fun P : F × Fin 3 × ℕ => P.2.2) h2
      simp only at h6
      omega
  obtain ⟨R, hR⟩ : ∃ R, K i₀ = d + 2 + R := ⟨K i₀ - (d + 2), by omega⟩
  rw [hR] at hcut
  exact ⟨i₀, ε, R, t, f, a, b, y, hε, hcut, h0, hb0, hst, hbi, hbd.1, hbd.2⟩

/-- **The gap of a horseshoe.**  In the situation of
`Surface.IdealTriangulation.IsNormalSystem.exists_isCutCurveOf_horseshoe` (corner numbers `x`,
a corner `c` with `x c = 0` whose vertex has `d ≥ 2` corners, the others with positive corner
numbers), the curves of the system, one of them possibly run backwards, form a normal curve
system `γ'` with the same points, one of whose curves has a cut structure with at least `d + 2`
pieces in each period such that: the pieces `0, …, d` go round the vertex, the piece `0` from
the side `c.2 + 1` of the face of `c` to the next side, the piece `i`, for `1 ≤ i < d`, cutting
off the corner `σ^i c`, and the piece `d` in the face of `c` again, back to the side `c.2 + 1`;
the pieces `-1` and `d + 1` lie in one face, beyond that side, the piece `d + 1` starting on
the side on which the piece `-1` ends; and no point of the system lies on this side strictly
between the end of the piece `-1` and the start of the piece `d + 1`. -/
theorem IsNormalSystem.exists_horseshoe_gap (hn : lam.IsNormalSystem γ)
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (K i) (T i) (G i) (A i) (B i) (Y i))
    (hx : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    {c : F × Fin 3} {d : ℕ} (hd : Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c = d)
    (hd2 : 2 ≤ d) (hzero : x c.1 c.2 = 0)
    (hpos : ∀ i : ℕ, 0 < i → i < d → 0 < x ((cornerPerm lam.sideLeTwo hb ^ i) c).1
      ((cornerPerm lam.sideLeTwo hb ^ i) c).2) :
    ∃ (γ' : Fin n → ℝ → S) (i₀ : Fin n) (R : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ), lam.IsNormalSystem γ' ∧
      (⋃ i, range (γ' i)) = ⋃ i, range (γ i) ∧
      lam.IsCutStructure (γ' i₀) (d + 2 + R) t f a b y ∧
      (f 0, a 0) = (c.1, c.2 + 1) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ d → (f i, a i) = (cornerPerm lam.sideLeTwo hb ^ i) c) ∧
      b 0 = a 0 + 1 ∧ (∀ i : ℕ, 1 ≤ i → i < d → b i = a i + 2) ∧ f d = f 0 ∧ a d + 1 = a 0 ∧
      b d = a 0 ∧ f (d + 1) = f (-1) ∧ a (d + 1) = b (-1) ∧
      ∀ z : idealTriangle, (z : Fin 3 → ℝ) (b (-1) + 2) = 0 →
        min (y (-1) (t (-1 + 1)) (b (-1) + 1)) (y (d + 1) (t (d + 1)) (b (-1) + 1)) <
          (z : Fin 3 → ℝ) (b (-1) + 1) →
        (z : Fin 3 → ℝ) (b (-1) + 1) <
          max (y (-1) (t (-1 + 1)) (b (-1) + 1)) (y (d + 1) (t (d + 1)) (b (-1) + 1)) →
        lam.faceMap (f (-1)) z ∉ ⋃ i, range (γ' i) := by
  classical
  obtain ⟨i₀, ε₀, R, t, f, a, b, y, hε₀, hcut, h0, hb0, hst, hbi, hbd, hrd⟩ :=
    hn.exists_isCutCurveOf_horseshoe hb hcs hx hd hd2 hzero hpos
  have hclose : (cornerPerm lam.sideLeTwo hb ^ d) c = c := by
    rw [← hd, ← Equiv.Perm.iterate_eq_pow]
    exact Function.isPeriodicPt_minimalPeriod _ c
  have hf0 : f 0 = c.1 := congrArg Prod.fst h0
  have ha0 : a 0 = c.2 + 1 := congrArg (fun P : F × Fin 3 × ℕ => P.2.1) h0
  have hr0 : lam.sideRank (⋃ i, range (γ i)) (f 0) (a 0) (y 0 (t 0) (a 0 + 1)) =
      x c.1 (c.2 + 1) := congrArg (fun P : F × Fin 3 × ℕ => P.2.2) h0
  have hfa : ∀ i : ℕ, 1 ≤ i → i ≤ d → (f i, a i) = (cornerPerm lam.sideLeTwo hb ^ i) c := by
    intro i h1 hi
    have h2 := hst i h1 hi
    exact Prod.ext (congrArg (fun P : F × Fin 3 × ℕ => P.1) h2)
      (congrArg (fun P : F × Fin 3 × ℕ => P.2.1) h2)
  have hfad := hfa d (by omega) le_rfl
  rw [hclose] at hfad
  have hfd : f d = c.1 := congrArg Prod.fst hfad
  have had : a d = c.2 := congrArg Prod.snd hfad
  -- the pieces `-1` and `d + 1` beyond the side `c.2 + 1`
  have e0 : (-1 : ℤ) + 1 = 0 := by norm_num
  obtain ⟨g1, g2, -, g4⟩ := hcut.gap_of_sideRank (j₁ := -1) (j₂ := d)
    (by rw [e0]; exact hfd.trans hf0.symm) (by rw [e0]; exact hbd.trans ha0.symm)
    (by rw [e0, hr0, hfd, hbd]; exact hrd)
  -- the system in which the curve of the horseshoe is run in its direction
  have hε : ∀ i, (if i = i₀ then ε₀ else 1) = 1 ∨ (if i = i₀ then ε₀ else 1) = -1 := by
    intro i
    split_ifs
    · exact hε₀
    · exact Or.inl rfl
  have hU : (⋃ i, range fun s => γ i ((if i = i₀ then ε₀ else 1) * s)) = ⋃ i, range (γ i) :=
    iUnion_congr fun i => range_mul_eq (hε i)
  refine ⟨fun i s => γ i ((if i = i₀ then ε₀ else 1) * s), i₀, R, t, f, a, b, y,
    hn.comp_equiv_mul (Equiv.refl _) hε, hU, ?_, Prod.ext hf0 ha0, hfa, ?_, fun i h1 hi => ?_,
    hfd.trans hf0.symm, ?_, hbd.trans ha0.symm, g1, g2, ?_⟩
  · change lam.IsCutStructure (fun s => γ i₀ ((if i₀ = i₀ then ε₀ else 1) * s)) (d + 2 + R)
      t f a b y
    rw [if_pos rfl]
    exact hcut.cut
  · rw [hb0, ha0, add_one_add_one]
  · have ha : a i = ((cornerPerm lam.sideLeTwo hb ^ i) c).2 :=
      congrArg Prod.snd (hfa i h1 hi.le)
    rw [hbi i h1 hi, ha]
  · rw [had, ha0]
  · rw [hU]
    exact g4

end IdealTriangulation

end Surface
