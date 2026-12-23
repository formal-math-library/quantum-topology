/-
Normal multicurves of an ideal triangulation: the closed curve of a run of corners which is
closed up through the triangle of a loop edge.
-/
import Canon.Lemmas.Surface.NormalCurve.Innermost
import Canon.Lemmas.Surface.VertexSlide.States

/-!
# Closed runs of a normal multicurve

Let `C` be in normal position for an ideal triangulation without boundary sides, with corner
numbers `x`, and let `σ` be the permutation of the corners around their vertices
(`Surface.IdealRealization.cornerPerm`).  A *closed run* is a run of `m ≥ 1` consecutive
corners `q, σ q, …, σ^(m-1) q` at a vertex, with positive corner numbers, between two corners
`σ⁻¹ q = (h, a)` and `σ^m q = (h, a + 1)` of one face `h` whose corner numbers vanish: the side
`a` of `h` is a loop edge, and the run is all that passes between the two ends of the loop on
one of its sides.  The arcs nearest to the vertex in the corners of the run, together with the
arc of `h` nearest to the loop, are then the pieces of one closed curve of `C`, parallel to the
loop; the other curves are in normal position with the corner numbers lowered by one at the
corners of the run and at the corner `a + 2` of `h`.

This is the case which a slide across the vertex (`Surface.IsSlideRun`) excludes: the strand of
the run enters and leaves it through the same arc.

## Main definitions and statements

* `Surface.closedRunCorners σ q m`: the corner numbers of the closed curve of a closed run.
* `Surface.isItineraryStep_corner`, `Surface.isItineraryStep_through`: the two kinds of steps of
  the itinerary of a closed run.
* `Surface.IdealTriangulation.IsNormalSystem.exists_isCutCurveOf_closedRun`: the curve of a
  normal system through a closed run.
* `Surface.IdealTriangulation.IsNormalCurve.exists_closedRun`: the closed curve of a closed run
  and the normal curve system formed by the other curves.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

open IdealRealization

variable {F E : Type*}

open Classical in
/-- The corner numbers of the closed curve of a closed run `q, σ q, …, σ^(m-1) q`: one arc in
each corner of the run and one arc in the corner opposite to the loop edge in the face of the
corner `σ⁻¹ q`. -/
noncomputable def closedRunCorners (σ : Equiv.Perm (F × Fin 3)) (q : F × Fin 3) (m : ℕ) (g : F)
    (k : Fin 3) : ℕ :=
  if (∃ i < m, (σ ^ i) q = (g, k)) ∨ (g, k) = ((σ⁻¹ q).1, (σ⁻¹ q).2 + 2) then 1 else 0

/-- **A corner step.**  For numbers of points on the sides which come from corner numbers `x`,
the arc from the first point of the side at which a corner with a positive corner number
starts goes around that corner, and the next face is entered at the first point of the side at
which the next corner around the vertex starts. -/
theorem isItineraryStep_corner {side : F → Fin 3 → E} (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) {x : F → Fin 3 → ℕ} {c : F × Fin 3}
    (hc : 0 < x c.1 c.2) :
    IsItineraryStep side (fun g k => x g k + x g (k + 1)) (c.1, c.2, 0)
      ((cornerPerm hs hb c).1, (cornerPerm hs hb c).2, 0) := by
  obtain ⟨f, k⟩ := c
  obtain ⟨h1, h2⟩ := partner_spec (hb f (k + 2))
  refine ⟨k + 2, x f (k + 2) + x f k - 1, Or.inr ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change x f (k + 2) + x f k - 1 + 0 + 1 = x f (k + 2) + x f (k + 2 + 1)
    rw [add_two_add_one]
    change 0 < x f k at hc
    omega
  · change 2 * 0 + (x f (k + 1) + x f (k + 1 + 1)) <
      x f k + x f (k + 1) + (x f (k + 2) + x f (k + 2 + 1))
    rw [add_two_add_one, add_one_add_one]
    change 0 < x f k at hc
    omega
  · rw [cornerPerm_apply]
    exact h1
  · rw [cornerPerm_apply]
    exact h2
  · change 0 + (x f (k + 2) + x f k - 1) + 1 = x f (k + 2) + x f (k + 2 + 1)
    rw [add_two_add_one]
    change 0 < x f k at hc
    omega

/-- **The step through the face of a loop edge.**  For numbers of points on the sides which
come from corner numbers `x`: in a face `h` whose corner numbers vanish at the corners `a` and
`a + 1`, the arc from the first point of the side `a + 1` ends at the last point of the side
`a + 2`, and the next face is entered at the first point of the side at which the corner after
`(h, a)` around the vertex starts. -/
theorem isItineraryStep_through {side : F → Fin 3 → E} (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) {x : F → Fin 3 → ℕ} {d : F × Fin 3}
    (h0 : x d.1 d.2 = 0) (h1 : x d.1 (d.2 + 1) = 0) (h2 : 0 < x d.1 (d.2 + 2)) :
    IsItineraryStep side (fun g k => x g k + x g (k + 1)) (d.1, d.2 + 1, 0)
      ((cornerPerm hs hb d).1, (cornerPerm hs hb d).2, 0) := by
  obtain ⟨h, a⟩ := d
  change x h a = 0 at h0
  change x h (a + 1) = 0 at h1
  change 0 < x h (a + 2) at h2
  obtain ⟨hp1, hp2⟩ := partner_spec (hb h (a + 2))
  refine ⟨a + 2, x h (a + 2) - 1, Or.inl ⟨(add_one_add_one a).symm, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change x h (a + 2) - 1 + 0 + 1 = x h (a + 1) + x h (a + 1 + 1)
    rw [add_one_add_one]
    omega
  · change x h (a + 1) + x h (a + 1 + 1) + (x h (a + 1 + 2) + x h (a + 1 + 2 + 1)) ≤
      2 * 0 + (x h (a + 1 + 1) + x h (a + 1 + 1 + 1))
    rw [add_one_add_two, add_one_add_one, add_two_add_one]
    omega
  · rw [cornerPerm_apply]
    exact hp1
  · rw [cornerPerm_apply]
    exact hp2
  · change 0 + (x h (a + 2) - 1) + 1 = x h (a + 2) + x h (a + 2 + 1)
    rw [add_two_add_one]
    omega


/-- **The corners of a closed run are pairwise different.**  If the numbers `x` are positive at
the corners `q, σ q, …, σ^(m-1) q` and vanish at the corner `σ⁻¹ q`, the corners `σ^i q`,
`i ≤ m`, are pairwise different. -/
theorem eq_of_pow_apply_eq_of_closedRun {σ : Equiv.Perm (F × Fin 3)} {x : F → Fin 3 → ℕ}
    {q : F × Fin 3} {m : ℕ} (hpos : ∀ i < m, 0 < x ((σ ^ i) q).1 ((σ ^ i) q).2)
    (hleft : x (σ⁻¹ q).1 (σ⁻¹ q).2 = 0) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (h : (σ ^ i) q = (σ ^ j) q) : i = j := by
  have key : ∀ i j : ℕ, i < j → j ≤ m → (σ ^ i) q ≠ (σ ^ j) q := by
    intro i j hij hj h
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    rw [pow_add, Equiv.Perm.mul_apply] at h
    have h1 : (σ ^ (d + 1)) q = q := ((σ ^ i).injective h).symm
    rw [pow_succ', Equiv.Perm.mul_apply] at h1
    have h2 : (σ ^ d) q = σ⁻¹ q := by
      rw [Equiv.Perm.eq_inv_iff_eq]
      exact h1
    have h3 := hpos d (by omega)
    rw [h2, hleft] at h3
    exact lt_irrefl _ h3
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key i j hij hj)
  · exact hij
  · exact absurd h.symm (key j i hij hi)

/-- Counting four conditions of which only the first and the third can hold together: the
count by the pairs first or second, third or fourth is the count by the pairs first or fourth,
third or second. -/
theorem ite_or_add_ite_or_comm {A B A' B' : Prop} [Decidable (A ∨ B)] [Decidable (A' ∨ B')]
    [Decidable (A ∨ B')] [Decidable (A' ∨ B)] (h1 : A → ¬ B) (h2 : A → ¬ B') (h3 : A' → ¬ B')
    (h4 : A' → ¬ B) (h5 : B → ¬ B') :
    (if A ∨ B then 1 else 0) + (if A' ∨ B' then 1 else 0) =
      (if A ∨ B' then 1 else 0) + if A' ∨ B then 1 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hA' : A' <;> by_cases hB' : B' <;>
    simp_all

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {lam : IdealTriangulation S F E} {C : Set S}
  {x : F → Fin 3 → ℕ} {q : F × Fin 3} {m : ℕ}

section System

variable [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ} {δ : Fin n → ℝ → S} {M : Fin n → ℕ}
  {T : Fin n → ℤ → ℝ} {G : Fin n → ℤ → F} {A B : Fin n → ℤ → Fin 3}
  {Y : Fin n → ℤ → ℝ → Fin 3 → ℝ}

/-- **The curve through a closed run.**  Let a cut normal curve system of an ideal
triangulation without boundary sides have numbers of points on the sides which come from corner
numbers `x`, and let `q, σ q, …, σ^(m-1) q` be a closed run: `x` is positive at these `m ≥ 1`
corners and vanishes at the corners `σ⁻¹ q = (h, a)` and `σ^m q = (h, a + 1)`.  Then one curve
of the system, run forwards or backwards, is cut into `m + 1` pieces in each period, and its
piece `i ≤ m` enters its face at the first point of the side at which the corner `σ^i q`
starts. -/
theorem IsNormalSystem.exists_isCutCurveOf_closedRun (hn : lam.IsNormalSystem δ)
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k)
    (hcs : ∀ i, lam.IsCutStructure (δ i) (M i) (T i) (G i) (A i) (B i) (Y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (δ i)) g k).ncard = x g k + x g (k + 1))
    (hm : 0 < m)
    (hpos : ∀ i < m, 0 < x ((cornerPerm lam.sideLeTwo hb ^ i) q).1
      ((cornerPerm lam.sideLeTwo hb ^ i) q).2)
    (hleft : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1 ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 = 0)
    (hright : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1) = 0)
    (hclose : (cornerPerm lam.sideLeTwo hb ^ m) q =
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1)) :
    ∃ (i₀ : Fin n) (ε : ℝ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      lam.IsCutCurveOf (⋃ i, range (δ i)) (fun s => δ i₀ (ε * s)) (m + 1) t f a b y ∧
      ∀ i : ℕ, i ≤ m → lam.cutState (⋃ i, range (δ i)) t f a y i =
        (((cornerPerm lam.sideLeTwo hb ^ i) q).1, ((cornerPerm lam.sideLeTwo hb ^ i) q).2, 0) := by
  set σ := cornerPerm lam.sideLeTwo hb with hσ
  have hNx : (fun g k => (lam.sideParams (⋃ i, range (δ i)) g k).ncard) =
      fun g k => x g k + x g (k + 1) := funext fun g => funext fun k => hN g k
  have hq0 : 0 < x q.1 q.2 := by
    have := hpos 0 hm
    rwa [pow_zero] at this
  -- the corner of the face of the loop edge opposite to it is cut off
  have hfar : 0 < x (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2) := by
    have h1 := ncard_sideParams_partner hb (⋃ i, range (δ i)) (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2)
    have h2 : partner lam.side (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2) = q := by
      rw [← cornerPerm_apply lam.sideLeTwo hb (σ⁻¹ q), ← hσ]
      exact σ.apply_symm_apply q
    rw [h2, hN, hN, add_two_add_one, hleft] at h1
    omega
  -- the states of the run, continued periodically
  set st : ℕ → F × Fin 3 × ℕ := fun i =>
    (((σ ^ (i % (m + 1))) q).1, ((σ ^ (i % (m + 1))) q).2, 0) with hst
  have hstep : ∀ i : ℕ, IsItineraryStep lam.side (fun g k => x g k + x g (k + 1)) (st i)
      (st (i + 1)) := by
    intro i
    have hr : i % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
    by_cases hrm : i % (m + 1) < m
    · have h1 := isItineraryStep_corner lam.sideLeTwo hb (c := (σ ^ (i % (m + 1))) q)
        (hpos _ hrm)
      have h2 : (i + 1) % (m + 1) = i % (m + 1) + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_eq_of_lt (by omega)]
      simp only [hst, h2]
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact h1
    · have hrm' : i % (m + 1) = m := by omega
      have h1 := isItineraryStep_through lam.sideLeTwo hb (d := σ⁻¹ q) hleft hright hfar
      have h2 : (i + 1) % (m + 1) = 0 := by
        rw [Nat.add_mod, hrm', Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_self]
      simp only [hst, h2, hrm', pow_zero, Equiv.Perm.coe_one, id_eq]
      rw [hclose]
      have h3 : σ (σ⁻¹ q) = q := σ.apply_symm_apply q
      rw [← hσ, h3] at h1
      exact h1
  -- the curve through the first state
  have hP : ((q.1, q.2, 0) : F × Fin 3 × ℕ).2.2 <
      (lam.sideParams (⋃ i, range (δ i)) ((q.1, q.2, 0) : F × Fin 3 × ℕ).1
        ((q.1, q.2, 0) : F × Fin 3 × ℕ).2.1).ncard := by
    change 0 < (lam.sideParams (⋃ i, range (δ i)) q.1 q.2).ncard
    rw [hN]
    omega
  obtain ⟨i₀, ε, t, f, a, b, y, hε, hcut, h0⟩ := hn.exists_isCutCurveOf hcs hP
  have hall : ∀ i : ℕ, lam.cutState (⋃ i, range (δ i)) t f a y i = st i := by
    intro i
    induction i with
    | zero =>
      rw [Nat.cast_zero, h0]
      simp [hst]
    | succ i ih =>
      have s1 := hcut.step (i : ℤ)
      rw [hNx, ih] at s1
      have e : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; rfl
      rw [e]
      exact IsItineraryStep.unique lam.sideLeTwo s1 (hstep i)
  have hinj : ∀ i j : ℕ, st i = st j → i % (m + 1) = j % (m + 1) := by
    intro i j h
    have h1 : (σ ^ (i % (m + 1))) q = (σ ^ (j % (m + 1))) q :=
      Prod.ext (congrArg (fun P : F × Fin 3 × ℕ => P.1) h)
        (congrArg (fun P : F × Fin 3 × ℕ => P.2.1) h)
    exact eq_of_pow_apply_eq_of_closedRun hpos hleft
      (Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega))) (Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega)))
      h1
  -- the period
  have hM : M i₀ = m + 1 := by
    have hMpos := hcut.cut.pos
    have e1 : lam.cutState (⋃ i, range (δ i)) t f a y 0 =
        lam.cutState (⋃ i, range (δ i)) t f a y ((m + 1 : ℕ) : ℤ) := by
      have h1 := hall 0
      have h2 := hall (m + 1)
      rw [Nat.cast_zero] at h1
      rw [h1, h2]
      simp [hst]
    obtain ⟨K, hK⟩ := hcut.cut.exists_eq_add_mul_of_cutState_eq hcut.subset hcut.finite
      hcut.inj e1
    have e2 : lam.cutState (⋃ i, range (δ i)) t f a y ((M i₀ : ℕ) : ℤ) =
        lam.cutState (⋃ i, range (δ i)) t f a y ((0 : ℕ) : ℤ) := by
      have h1 := hcut.cut.cutState_add_mul (C := ⋃ i, range (δ i)) 0 1
      rw [one_mul, zero_add] at h1
      rw [h1, Nat.cast_zero]
    rw [hall (M i₀), hall 0] at e2
    have h3 := hinj _ _ e2
    rw [Nat.zero_mod] at h3
    have hd1 : m + 1 ∣ M i₀ := Nat.dvd_of_mod_eq_zero h3
    have hd2 : M i₀ ∣ m + 1 := by
      rw [zero_add] at hK
      exact Int.natCast_dvd_natCast.1 ⟨K, by rw [hK]; ring⟩
    exact Nat.dvd_antisymm hd2 hd1
  rw [hM] at hcut
  refine ⟨i₀, ε, t, f, a, b, y, hε, hcut, fun i hi => ?_⟩
  rw [hall i]
  simp only [hst, Nat.mod_eq_of_lt (Nat.lt_succ_iff.2 hi)]

end System

section Count

variable {γ : ℝ → S} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- The pieces of a cut structure with `p` pieces in each period are those of the indices
`i < p`, up to periods. -/
theorem IsCutStructure.exists_lt_eq {p : ℕ} (h : lam.IsCutStructure γ p t f a b y) (j : ℤ) :
    ∃ i : ℕ, i < p ∧ f j = f i ∧ a j = a i ∧ b j = b i ∧ y j (t j) = y i (t i) ∧
      y j (t (j + 1)) = y i (t ((i : ℤ) + 1)) := by
  have hp : (0 : ℤ) < p := by exact_mod_cast h.pos
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j hp.ne')
  have hj : j = (i : ℤ) + j / p * p := by
    rw [← hi]
    exact (Int.emod_add_ediv_mul j p).symm
  have hilt : i < p := by
    have := Int.emod_lt_of_pos j hp
    rw [hi] at this
    exact_mod_cast this
  refine ⟨i, hilt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hj, h.f_add_mul]
  · rw [hj, h.a_add_mul]
  · rw [hj, h.b_add_mul]
  · rw [hj, h.t_add_mul, h.y_add_mul]
  · rw [hj, show (i : ℤ) + j / p * p + 1 = (i : ℤ) + 1 + j / p * p by ring, h.t_add_mul,
      h.y_add_mul]

/-- **The pieces of the curve of a closed run.**  Let `γ` be a cut curve of `C` with `m + 1`
pieces in each period, where the numbers of points of `C` on the sides come from corner numbers
`x`, the corners `q, σ q, …, σ^(m-1) q` are a closed run, and the piece `i ≤ m` of `γ` enters
its face at the first point of the side at which the corner `σ^i q` starts.  Then the piece
`i < m` goes around the corner `σ^i q`, the piece `m` goes through the face of the loop edge
from the side `a + 1` to the side `a + 2`, and each piece ends at the last point of its side. -/
theorem IsCutCurveOf.closedRun_piece (h : lam.IsCutCurveOf C γ (m + 1) t f a b y)
    (hb : ∀ g k, ¬ IsBoundarySide lam.side g k)
    (hN : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1))
    (hpos : ∀ i < m, 0 < x ((cornerPerm lam.sideLeTwo hb ^ i) q).1
      ((cornerPerm lam.sideLeTwo hb ^ i) q).2)
    (hleft : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1 ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 = 0)
    (hright : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1) = 0)
    (hclose : (cornerPerm lam.sideLeTwo hb ^ m) q =
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1))
    (hst : ∀ i : ℕ, i ≤ m → lam.cutState C t f a y i =
      (((cornerPerm lam.sideLeTwo hb ^ i) q).1, ((cornerPerm lam.sideLeTwo hb ^ i) q).2, 0))
    {i : ℕ} (hi : i ≤ m) :
    (f i, a i) = (cornerPerm lam.sideLeTwo hb ^ i) q ∧
      lam.sideRank C (f i) (a i) (y i (t i) (a i + 1)) = 0 ∧
      b i = (if i < m then a i + 2 else a i + 1) ∧
      lam.sideRank C (f i) (b i) (y i (t ((i : ℤ) + 1)) (b i + 1)) + 1 =
        (lam.sideParams C (f i) (b i)).ncard := by
  set σ := cornerPerm lam.sideLeTwo hb with hσ
  have hs := hst i hi
  have hf : f i = ((σ ^ i) q).1 := congrArg Prod.fst hs
  have ha : a i = ((σ ^ i) q).2 := congrArg (fun P : F × Fin 3 × ℕ => P.2.1) hs
  have hr : lam.sideRank C (f i) (a i) (y i (t i) (a i + 1)) = 0 :=
    congrArg (fun P : F × Fin 3 × ℕ => P.2.2) hs
  have hF := h.forced i
  rw [hr] at hF
  refine ⟨Prod.ext hf ha, hr, ?_⟩
  by_cases him : i < m
  · have hx : 0 < x (f i) (a i) := by
      rw [hf, ha]
      exact hpos i him
    have hlt := lt_add_of_cornerNumbers (N := fun k => (lam.sideParams C (f i) k).ncard)
      (x := x (f i)) (fun k => hN (f i) k) (a i) hx
    obtain ⟨e1, e2⟩ := hF.of_rank_zero hlt
    rw [if_pos him]
    refine ⟨e1, ?_⟩
    rw [show (lam.sideParams C (f i) (b i)).ncard = (lam.sideParams C (f i) (a i + 2)).ncard
      from by rw [e1]]
    exact e2
  · have him' : i = m := by omega
    rw [if_neg him]
    have hfm : f i = (σ⁻¹ q).1 := by rw [hf, him', hclose]
    have ham : a i = (σ⁻¹ q).2 + 1 := by rw [ha, him', hclose]
    have hN0 := hN (σ⁻¹ q).1 (σ⁻¹ q).2
    have hN1 := hN (σ⁻¹ q).1 ((σ⁻¹ q).2 + 1)
    have hN2 := hN (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2)
    rw [add_one_add_one] at hN1
    rw [add_two_add_one] at hN2
    rcases hF with ⟨e1, e2, -⟩ | ⟨-, -, e3⟩
    · refine ⟨e1, ?_⟩
      simp only at e2
      have hcard : (lam.sideParams C (f i) (b i)).ncard =
          (lam.sideParams C (f i) (a i)).ncard := by
        rw [e1, hfm, ham, add_one_add_one, hN1, hN2]
        omega
      rw [hcard]
      omega
    · exfalso
      simp only at e3
      rw [hfm, ham, add_one_add_one, add_one_add_two] at e3
      omega

open Classical in
/-- **The points of the curve of a closed run on a side.**  In the situation of
`Surface.IdealTriangulation.IsCutCurveOf.closedRun_piece`, the points of the curve `γ` on the
side `k` of a face `g` are: the first point of `C` on that side, when the corner `(g, k)` at
which the side starts is one of the corners `σ^i q`, `i ≤ m`; and the last point of `C` on that
side, when the corner `(g, k + 1)` at which the side ends is a corner of the run, or the side is
the side `a + 2` of the face of the loop edge. -/
theorem IsCutCurveOf.mem_sideParams_closedRun (h : lam.IsCutCurveOf C γ (m + 1) t f a b y)
    (hb : ∀ g k, ¬ IsBoundarySide lam.side g k)
    (hN : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1))
    (hpos : ∀ i < m, 0 < x ((cornerPerm lam.sideLeTwo hb ^ i) q).1
      ((cornerPerm lam.sideLeTwo hb ^ i) q).2)
    (hleft : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1 ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 = 0)
    (hright : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1) = 0)
    (hclose : (cornerPerm lam.sideLeTwo hb ^ m) q =
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1))
    (hst : ∀ i : ℕ, i ≤ m → lam.cutState C t f a y i =
      (((cornerPerm lam.sideLeTwo hb ^ i) q).1, ((cornerPerm lam.sideLeTwo hb ^ i) q).2, 0))
    (g : F) (k : Fin 3) (τ : ℝ) :
    τ ∈ lam.sideParams (range γ) g k ↔ τ ∈ lam.sideParams C g k ∧
      (((∃ i ≤ m, (cornerPerm lam.sideLeTwo hb ^ i) q = (g, k)) ∧ lam.sideRank C g k τ = 0) ∨
        (((∃ i < m, (cornerPerm lam.sideLeTwo hb ^ i) q = (g, k + 1)) ∨
            (g, k) = (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1,
              ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 2)) ∧
          lam.sideRank C g k τ + 1 = (lam.sideParams C g k).ncard)) := by
  set σ := cornerPerm lam.sideLeTwo hb with hσ
  have hpiece := fun (i : ℕ) (hi : i ≤ m) =>
    h.closedRun_piece hb hN hpos hleft hright hclose hst hi
  have hmono : lam.sideParams (range γ) g k ⊆ lam.sideParams C g k := by
    rintro τ' ⟨s, hs, hsp⟩
    exact ⟨s, h.subset hs, hsp⟩
  have hinj := sideRank_injOn (lam := lam) (C := C) (h.finite g k)
  constructor
  · intro hτ
    refine ⟨hmono hτ, ?_⟩
    have hτ' : τ ∈ lam.sideParams (⋃ _ : Fin 1, range γ) g k := by rwa [iUnion_const]
    obtain ⟨-, j, ⟨hf, ha, hy⟩ | ⟨hf, hb', hy⟩⟩ :=
      IsNormalSystem.exists_piece_of_mem_sideParams (γ := fun _ : Fin 1 => γ)
        (m := fun _ => m + 1) (t := fun _ => t) (f := fun _ => f) (a := fun _ => a)
        (b := fun _ => b) (y := fun _ => y) (fun _ => h.cut) hτ'
    · obtain ⟨i, hi, ef, ea, -, ey, -⟩ := h.cut.exists_lt_eq j
      obtain ⟨e1, e2, -, -⟩ := hpiece i (Nat.lt_succ_iff.1 hi)
      rw [ef] at hf
      rw [ea] at ha
      rw [ey] at hy
      rw [hf, ha] at e1
      rw [hf, ha, hy] at e2
      exact Or.inl ⟨⟨i, Nat.lt_succ_iff.1 hi, e1.symm⟩, e2⟩
    · obtain ⟨i, hi, ef, -, eb, -, ey⟩ := h.cut.exists_lt_eq j
      obtain ⟨e1, -, e3, e4⟩ := hpiece i (Nat.lt_succ_iff.1 hi)
      rw [ef] at hf
      rw [eb] at hb'
      rw [ey] at hy
      rw [hf, hb', hy] at e4
      refine Or.inr ⟨?_, e4⟩
      by_cases him : i < m
      · rw [if_pos him] at e3
        have hak : a i = k + 1 := by rw [← hb', e3, add_two_add_one]
        rw [hf, hak] at e1
        exact Or.inl ⟨i, him, e1.symm⟩
      · have him' : i = m := by omega
        rw [if_neg him] at e3
        rw [him', hclose] at e1
        rw [← him'] at e1
        have e5 : f i = (σ⁻¹ q).1 := congrArg Prod.fst e1
        have e6 : a i = (σ⁻¹ q).2 + 1 := congrArg Prod.snd e1
        refine Or.inr (Prod.ext (by rw [← hf, e5]) ?_)
        change k = (σ⁻¹ q).2 + 2
        rw [← hb', e3, e6, add_one_add_one]
  · rintro ⟨hτ, ⟨⟨i, hi, hq⟩, hr⟩ | ⟨hq, hr⟩⟩
    · obtain ⟨e1, e2, -, -⟩ := hpiece i hi
      rw [hq] at e1
      obtain ⟨ef, ea⟩ := Prod.mk.inj e1
      have hsp := h.cut.isSidePoint_start i
      rw [ef, ea] at hsp e2
      have hmem : y i (t i) (k + 1) ∈ lam.sideParams (range γ) g k :=
        ⟨γ (t i), mem_range_self _, hsp⟩
      have heq : τ = y i (t i) (k + 1) := hinj hτ (hmono hmem) (by rw [hr, e2])
      rw [heq]
      exact hmem
    · have key : ∃ i : ℕ, i ≤ m ∧ (f i, b i) = (g, k) := by
        rcases hq with ⟨i, him, hq⟩ | hq
        · obtain ⟨e1, -, e3, -⟩ := hpiece i him.le
          rw [hq] at e1
          rw [if_pos him] at e3
          obtain ⟨ef, ea⟩ := Prod.mk.inj e1
          exact ⟨i, him.le, Prod.ext ef (by rw [e3, ea, add_one_add_two])⟩
        · obtain ⟨e1, -, e3, -⟩ := hpiece m le_rfl
          rw [hclose] at e1
          rw [if_neg (lt_irrefl m)] at e3
          obtain ⟨ef, ea⟩ := Prod.mk.inj e1
          refine ⟨m, le_rfl, ?_⟩
          rw [hq]
          exact Prod.ext ef (by rw [e3, ea, add_one_add_one])
      obtain ⟨i, hi, hfb⟩ := key
      obtain ⟨ef, eb⟩ := Prod.mk.inj hfb
      obtain ⟨-, -, -, e4⟩ := hpiece i hi
      have hsp := h.cut.isSidePoint_stop i
      rw [ef, eb] at hsp e4
      have hmem : y i (t ((i : ℤ) + 1)) (k + 1) ∈ lam.sideParams (range γ) g k :=
        ⟨γ (t ((i : ℤ) + 1)), mem_range_self _, hsp⟩
      have heq : τ = y i (t ((i : ℤ) + 1)) (k + 1) := hinj hτ (hmono hmem) (by omega)
      rw [heq]
      exact hmem

/-- In a closed run, the corner of the face of the loop edge opposite to the loop is cut off by
an arc. -/
theorem pos_of_closedRun (hb : ∀ g k, ¬ IsBoundarySide lam.side g k)
    (hN : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1)) (hm : 0 < m)
    (hpos : ∀ i < m, 0 < x ((cornerPerm lam.sideLeTwo hb ^ i) q).1
      ((cornerPerm lam.sideLeTwo hb ^ i) q).2)
    (hleft : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1 ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 = 0) :
    0 < x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1 (((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 2) := by
  set σ := cornerPerm lam.sideLeTwo hb with hσ
  have hq0 : 0 < x q.1 q.2 := by
    have := hpos 0 hm
    rwa [pow_zero] at this
  have h1 := ncard_sideParams_partner hb C (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2)
  have h2 : partner lam.side (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2) = q := by
    rw [← cornerPerm_apply lam.sideLeTwo hb (σ⁻¹ q), ← hσ]
    exact σ.apply_symm_apply q
  rw [h2, hN, hN, add_two_add_one, hleft] at h1
  omega

open Classical in
/-- **The number of points of the curve of a closed run on a side.**  In the situation of
`Surface.IdealTriangulation.IsCutCurveOf.closedRun_piece`, if moreover the corner of the face
of the loop edge opposite to the loop lies at another vertex, the numbers of points of the
curve `γ` on the sides come from the corner numbers `Surface.closedRunCorners`. -/
theorem IsCutCurveOf.ncard_sideParams_closedRun (h : lam.IsCutCurveOf C γ (m + 1) t f a b y)
    (hb : ∀ g k, ¬ IsBoundarySide lam.side g k)
    (hN : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1)) (hm : 0 < m)
    (hpos : ∀ i < m, 0 < x ((cornerPerm lam.sideLeTwo hb ^ i) q).1
      ((cornerPerm lam.sideLeTwo hb ^ i) q).2)
    (hleft : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1 ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 = 0)
    (hright : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1) = 0)
    (hclose : (cornerPerm lam.sideLeTwo hb ^ m) q =
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1))
    (hfar : ¬ (cornerPerm lam.sideLeTwo hb).SameCycle q
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 2))
    (hst : ∀ i : ℕ, i ≤ m → lam.cutState C t f a y i =
      (((cornerPerm lam.sideLeTwo hb ^ i) q).1, ((cornerPerm lam.sideLeTwo hb ^ i) q).2, 0))
    (g : F) (k : Fin 3) :
    (lam.sideParams (range γ) g k).ncard =
      closedRunCorners (cornerPerm lam.sideLeTwo hb) q m g k +
        closedRunCorners (cornerPerm lam.sideLeTwo hb) q m g (k + 1) := by
  set σ := cornerPerm lam.sideLeTwo hb with hσ
  have hmem := h.mem_sideParams_closedRun hb hN hpos hleft hright hclose hst g k
  rw [← hσ] at hmem
  have hinj := sideRank_injOn (lam := lam) (C := C) (h.finite g k)
  have hNg := hN g k
  have hx2 := pos_of_closedRun hb hN hm hpos hleft
  rw [← hσ] at hx2
  -- the four conditions and what excludes them
  have hcyc : ∀ i : ℕ, σ.SameCycle q ((σ ^ i) q) := fun i => ⟨(i : ℤ), by rw [zpow_natCast]⟩
  have hA : ∀ i < m, (σ ^ i) q = (g, k) → 0 < x g k := fun i hi e => by
    have := hpos i hi
    rwa [e] at this
  have hA' : ∀ i < m, (σ ^ i) q = (g, k + 1) → 0 < x g (k + 1) := fun i hi e => by
    have := hpos i hi
    rwa [e] at this
  have hAB : ∀ i < m, (σ ^ i) q = (g, k) → (g, k) ≠ ((σ⁻¹ q).1, (σ⁻¹ q).2 + 2) :=
    fun i _ e e' => hfar (by rw [← e', ← e]; exact hcyc i)
  have hAB' : ∀ i < m, (σ ^ i) q = (g, k) → (g, k + 1) ≠ ((σ⁻¹ q).1, (σ⁻¹ q).2 + 2) := by
    intro i hi e e'
    have e5 : g = (σ⁻¹ q).1 := congrArg Prod.fst e'
    have e3 : k + 1 = (σ⁻¹ q).2 + 2 := congrArg Prod.snd e'
    rw [← add_one_add_one] at e3
    have e2 : (g, k) = (σ ^ m) q := by
      rw [hclose]
      exact Prod.ext e5 (add_right_cancel e3)
    have := eq_of_pow_apply_eq_of_closedRun hpos hleft hi.le le_rfl (e.trans e2)
    omega
  have hA'B' : ∀ i < m, (σ ^ i) q = (g, k + 1) →
      (g, k + 1) ≠ ((σ⁻¹ q).1, (σ⁻¹ q).2 + 2) :=
    fun i _ e e' => hfar (by rw [← e', ← e]; exact hcyc i)
  have hA'B : ∀ i < m, (σ ^ i) q = (g, k + 1) → (g, k) ≠ ((σ⁻¹ q).1, (σ⁻¹ q).2 + 2) := by
    intro i hi e e'
    have e5 : g = (σ⁻¹ q).1 := congrArg Prod.fst e'
    have e3 : k = (σ⁻¹ q).2 + 2 := congrArg Prod.snd e'
    have e2 : (g, k + 1) = σ⁻¹ q := by
      refine Prod.ext e5 ?_
      change k + 1 = (σ⁻¹ q).2
      rw [e3, add_two_add_one]
    have := hpos i hi
    rw [e, e2, hleft] at this
    exact lt_irrefl _ this
  have hBB' : (g, k) = ((σ⁻¹ q).1, (σ⁻¹ q).2 + 2) →
      (g, k + 1) ≠ ((σ⁻¹ q).1, (σ⁻¹ q).2 + 2) := by
    intro e e'
    have e3 : k = (σ⁻¹ q).2 + 2 := congrArg Prod.snd e
    have e4 : k + 1 = (σ⁻¹ q).2 + 2 := congrArg Prod.snd e'
    rw [← e3] at e4
    revert e4
    generalize k = k'
    fin_cases k' <;> simp
  have hP : (∃ i ≤ m, (σ ^ i) q = (g, k)) ↔
      (∃ i < m, (σ ^ i) q = (g, k)) ∨ (g, k + 1) = ((σ⁻¹ q).1, (σ⁻¹ q).2 + 2) := by
    constructor
    · rintro ⟨i, hi, e⟩
      rcases Nat.lt_or_ge i m with him | him
      · exact Or.inl ⟨i, him, e⟩
      · obtain rfl : i = m := by omega
        rw [hclose] at e
        refine Or.inr (Prod.ext (congrArg Prod.fst e).symm ?_)
        have e3 : (σ⁻¹ q).2 + 1 = k := congrArg Prod.snd e
        change k + 1 = (σ⁻¹ q).2 + 2
        rw [← e3, add_one_add_one]
    · rintro (⟨i, hi, e⟩ | e)
      · exact ⟨i, hi.le, e⟩
      · refine ⟨m, le_rfl, ?_⟩
        rw [hclose]
        refine Prod.ext (congrArg Prod.fst e).symm ?_
        have e3 : k + 1 = (σ⁻¹ q).2 + 2 := congrArg Prod.snd e
        rw [← add_one_add_one] at e3
        exact (add_right_cancel e3).symm
  -- the corner numbers of the closed run
  have hcorn : closedRunCorners σ q m g k + closedRunCorners σ q m g (k + 1) =
      (if ∃ i ≤ m, (σ ^ i) q = (g, k) then 1 else 0) +
        if (∃ i < m, (σ ^ i) q = (g, k + 1)) ∨ (g, k) = ((σ⁻¹ q).1, (σ⁻¹ q).2 + 2)
          then 1 else 0 := by
    rw [if_congr hP rfl rfl]
    exact ite_or_add_ite_or_comm (fun ⟨i, hi, e⟩ => hAB i hi e) (fun ⟨i, hi, e⟩ => hAB' i hi e)
      (fun ⟨i, hi, e⟩ => hA'B' i hi e) (fun ⟨i, hi, e⟩ => hA'B i hi e) hBB'
  rw [hcorn]
  by_cases hp : ∃ i ≤ m, (σ ^ i) q = (g, k) <;>
    by_cases hq : (∃ i < m, (σ ^ i) q = (g, k + 1)) ∨ (g, k) = ((σ⁻¹ q).1, (σ⁻¹ q).2 + 2)
  · -- both ends: the first and the last point, which are different
    have hx1 : 0 < x g k ∧ 0 < x g (k + 1) := by
      rcases hP.1 hp with ⟨i, hi, e⟩ | e
      · rcases hq with ⟨i', hi', e'⟩ | e'
        · exact ⟨hA i hi e, hA' i' hi' e'⟩
        · exact absurd e' (hAB i hi e)
      · rcases hq with ⟨i', hi', e'⟩ | e'
        · exact absurd e (hA'B' i' hi' e')
        · exact absurd e (hBB' e')
    obtain ⟨τ₀, hτ₀, hr₀⟩ := exists_sideRank_eq (h.finite g k) (r := 0) (by rw [hNg]; omega)
    obtain ⟨τ₁, hτ₁, hr₁⟩ := exists_sideRank_eq (h.finite g k)
      (r := (lam.sideParams C g k).ncard - 1) (by rw [hNg]; omega)
    have hne : τ₀ ≠ τ₁ := by
      rintro rfl
      rw [hr₀, hNg] at hr₁
      omega
    have hset : lam.sideParams (range γ) g k = {τ₀, τ₁} := by
      ext τ
      rw [hmem τ]
      simp only [hp, hq, true_and, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hτ, hr | hr⟩
        · exact Or.inl (hinj hτ hτ₀ (by rw [hr, hr₀]))
        · exact Or.inr (hinj hτ hτ₁ (by rw [hr₁]; omega))
      · rintro (rfl | rfl)
        · exact ⟨hτ₀, Or.inl hr₀⟩
        · refine ⟨hτ₁, Or.inr ?_⟩
          rw [hr₁, hNg]
          omega
    rw [hset, ncard_pair hne, if_pos hp, if_pos hq]
  · -- only the start of the side: the first point
    have hx1 : 0 < x g k + x g (k + 1) := by
      rcases hP.1 hp with ⟨i, hi, e⟩ | e
      · have := hA i hi e
        omega
      · have e5 : g = (σ⁻¹ q).1 := congrArg Prod.fst e
        have e3 : k + 1 = (σ⁻¹ q).2 + 2 := congrArg Prod.snd e
        have e4 : x g (k + 1) = x (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2) := by rw [e5, e3]
        omega
    obtain ⟨τ₀, hτ₀, hr₀⟩ := exists_sideRank_eq (h.finite g k) (r := 0) (by rw [hNg]; omega)
    have hset : lam.sideParams (range γ) g k = {τ₀} := by
      ext τ
      rw [hmem τ]
      simp only [hp, hq, true_and, false_and, or_false, mem_singleton_iff]
      constructor
      · rintro ⟨hτ, hr⟩
        exact hinj hτ hτ₀ (by rw [hr, hr₀])
      · rintro rfl
        exact ⟨hτ₀, hr₀⟩
    rw [hset, ncard_singleton, if_pos hp, if_neg hq]
  · -- only the end of the side: the last point
    have hx1 : 0 < x g k + x g (k + 1) := by
      rcases hq with ⟨i, hi, e⟩ | e
      · have := hA' i hi e
        omega
      · have e5 : g = (σ⁻¹ q).1 := congrArg Prod.fst e
        have e3 : k = (σ⁻¹ q).2 + 2 := congrArg Prod.snd e
        have e4 : x g k = x (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2) := by rw [e5, e3]
        omega
    obtain ⟨τ₁, hτ₁, hr₁⟩ := exists_sideRank_eq (h.finite g k)
      (r := (lam.sideParams C g k).ncard - 1) (by rw [hNg]; omega)
    have hset : lam.sideParams (range γ) g k = {τ₁} := by
      ext τ
      rw [hmem τ]
      simp only [hp, hq, true_and, false_and, false_or, mem_singleton_iff]
      constructor
      · rintro ⟨hτ, hr⟩
        exact hinj hτ hτ₁ (by rw [hr₁]; omega)
      · rintro rfl
        refine ⟨hτ₁, ?_⟩
        rw [hr₁, hNg]
        omega
    rw [hset, ncard_singleton, if_neg hp, if_pos hq]
  · -- no end of the side: no point
    have hset : lam.sideParams (range γ) g k = ∅ := by
      ext τ
      rw [hmem τ]
      constructor
      · rintro ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩
        · exact absurd h1 hp
        · exact absurd h1 hq
      · intro h1
        exact absurd h1 (notMem_empty τ)
    rw [hset, ncard_empty, if_neg hp, if_neg hq]

end Count

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The closed curve of a closed run.**  Let `C` be in normal position with respect to a
smooth ideal triangulation without boundary sides, with edge numbers `k` coming from corner
numbers `x`, and let `q, σ q, …, σ^(m-1) q` be a closed run: `x` is positive at these `m ≥ 1`
corners and vanishes at the corners `σ⁻¹ q = (h, a)` and `σ^m q = (h, a + 1)`, and the corner
`(h, a + 2)` lies at another vertex.  Then `C` is swept out by a normal curve system one of
whose curves, run forwards or backwards, is cut into `m + 1` pieces: the piece `i < m` goes
around the corner `σ^i q` and the piece `m` goes through `h` from the side `a + 1` to the side
`a + 2`.  This curve is in normal position with the corner numbers
`Surface.closedRunCorners`, and the other curves of the system sweep out a subset in normal
position whose edge numbers are those of `C` minus those of the curve. -/
theorem IsNormalCurve.exists_closedRun {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {C : Set S}
    {k : E → ℤ} {x : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k)
    (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1)) {q : F × Fin 3} {m : ℕ} (hm : 0 < m)
    (hpos : ∀ i < m, 0 < x ((cornerPerm lam.sideLeTwo hb ^ i) q).1
      ((cornerPerm lam.sideLeTwo hb ^ i) q).2)
    (hleft : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1 ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 = 0)
    (hright : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1) = 0)
    (hclose : (cornerPerm lam.sideLeTwo hb ^ m) q =
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1))
    (hfar : ¬ (cornerPerm lam.sideLeTwo hb).SameCycle q
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 2)) :
    ∃ (n : ℕ) (γ : Fin (n + 1) → ℝ → S) (i₀ : Fin (n + 1)) (ε : ℝ) (t : ℤ → ℝ)
      (f : ℤ → F) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ) (k₀ : E → ℤ),
      lam.IsNormalSystem γ ∧ C = ⋃ i, range (γ i) ∧ (ε = 1 ∨ ε = -1) ∧
      lam.IsCutStructure (fun s => γ i₀ (ε * s)) (m + 1) t f a b y ∧
      (∀ i : ℕ, i ≤ m → (f i, a i) = (cornerPerm lam.sideLeTwo hb ^ i) q) ∧
      (∀ i : ℕ, i < m → b i = a i + 2) ∧ b m = a m + 1 ∧
      (∀ g j, k₀ (lam.side g j) =
        closedRunCorners (cornerPerm lam.sideLeTwo hb) q m g j +
          closedRunCorners (cornerPerm lam.sideLeTwo hb) q m g (j + 1)) ∧
      lam.IsNormalCurve (range (γ i₀)) k₀ ∧
      lam.IsNormalCurve (⋃ j, range (γ (i₀.succAbove j))) fun e => k e - k₀ e := by
  obtain ⟨n, γ, hγ, rfl, hk⟩ := hC
  choose M T G A B Y hcs using fun i =>
    (hγ.isEdgeTransverse i).exists_isCutStructure h (hγ.contMDiff i) (hγ.periodic i)
      (hγ.exists_mem_edgeSet i)
  have hN : ∀ g j, (lam.sideParams (⋃ i, range (γ i)) g j).ncard = x g j + x g (j + 1) := by
    intro g j
    have h1 := hk (lam.side g j)
    rw [hx g j, ← ncard_sideParams] at h1
    exact_mod_cast h1.symm
  obtain ⟨i₀, ε, t, f, a, b, y, hε, hcut, hst⟩ :=
    hγ.exists_isCutCurveOf_closedRun hb hcs hN hm hpos hleft hright hclose
  have hrange : (range fun s => γ i₀ (ε * s)) = range (γ i₀) := range_mul_eq hε
  have hpiece := fun (i : ℕ) (hi : i ≤ m) =>
    hcut.closedRun_piece hb hN hpos hleft hright hclose hst hi
  cases n with
  | zero => exact i₀.elim0
  | succ n =>
    refine ⟨n, γ, i₀, ε, t, f, a, b, y, fun e => ((range (γ i₀) ∩ lam.edgeSet e).ncard : ℤ),
      hγ, rfl, hε, hcut.cut, fun i hi => (hpiece i hi).1, fun i hi => ?_, ?_, fun g j => ?_,
      ⟨1, fun _ => γ i₀, hγ.comp_injective (ι := fun _ : Fin 1 => i₀)
        fun a b _ => Subsingleton.elim a b, (iUnion_const _).symm, fun e => rfl⟩,
      n, fun j => γ (i₀.succAbove j), hγ.comp_injective Fin.succAbove_right_injective, rfl,
      fun e => ?_⟩
    · have h1 := (hpiece i hi.le).2.2.1
      rwa [if_pos hi] at h1
    · have h1 := (hpiece m le_rfl).2.2.1
      rwa [if_neg (lt_irrefl m)] at h1
    · have h1 := hcut.ncard_sideParams_closedRun hb hN hm hpos hleft hright hclose hfar hst g j
      rw [hrange, ncard_sideParams] at h1
      beta_reduce
      exact_mod_cast h1
    · -- the points of the system on the edge: those of the curve of the run and the others
      have hfinC : ((⋃ i, range (γ i)) ∩ lam.edgeSet e).Finite :=
        (finite_iUnion_range_inter_iUnion_edgeSet hγ.toIsCurveSystem
          hγ.isEdgeTransverse).subset
          (inter_subset_inter_right _ (subset_iUnion (fun e => lam.edgeSet e) _))
      have hPsub : range (γ i₀) ∩ lam.edgeSet e ⊆ (⋃ i, range (γ i)) ∩ lam.edgeSet e :=
        inter_subset_inter_left _ (subset_iUnion (fun i => range (γ i)) i₀)
      have hdiff : (⋃ j', range (γ (i₀.succAbove j'))) ∩ lam.edgeSet e =
          ((⋃ i, range (γ i)) ∩ lam.edgeSet e) \ (range (γ i₀) ∩ lam.edgeSet e) := by
        ext p
        simp only [mem_inter_iff, mem_iUnion, mem_sdiff, not_and]
        constructor
        · rintro ⟨⟨j', hj'⟩, he⟩
          refine ⟨⟨⟨_, hj'⟩, he⟩, fun hp _ => ?_⟩
          obtain ⟨u, rfl⟩ := hj'
          obtain ⟨u', hu'⟩ := hp
          exact Fin.succAbove_ne i₀ j' (hγ.eq_imp _ _ _ _ hu'.symm).1
        · rintro ⟨⟨⟨i, hi⟩, he⟩, hnot⟩
          refine ⟨?_, he⟩
          have hne : i ≠ i₀ := by
            rintro rfl
            exact hnot hi he
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨j', hi⟩
      have hcard := ncard_sdiff hPsub (hfinC.subset hPsub)
      rw [← hdiff] at hcard
      have hle := ncard_le_ncard hPsub hfinC
      beta_reduce
      rw [hcard, hk e]
      push_cast [Nat.cast_sub hle]
      ring

end IdealTriangulation

end Surface
