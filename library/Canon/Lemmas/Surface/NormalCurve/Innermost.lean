/-
Normal multicurves of an ideal triangulation: the innermost loop around a vertex all of whose
corners are crossed.
-/
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.NormalCurve.PartnerCurve
import Canon.Lemmas.Surface.NormalCurve.SubSystem
import Canon.Lemmas.Surface.NormalCurvePieces
import Canon.Lemmas.Surface.IdealRealization.CuspChart

/-!
# The innermost loop of a normal multicurve around a vertex

Let a normal curve system of an ideal triangulation without boundary sides have a positive
number of arcs around every corner at one ideal vertex.  The arcs nearest to the vertex in these
corners are the pieces of one curve of the system, which runs once around the vertex; the other
curves form a normal curve system whose numbers of arcs around the corners at that vertex are
smaller by one.

## Main statements

* `Surface.IsForcedPair.of_rank_zero`: in a triangle whose corner `k` is cut off by an arc, the
  arc from the first point of the side `k` ends at the last point of the side `k + 2`.
* `Surface.IdealTriangulation.IsCutStructure.innermost_nat`,
  `Surface.IdealTriangulation.IsCutStructure.innermost`: a cut closed curve of a normal system
  which starts at the first point of a side at a vertex with positive corner numbers cuts off
  the consecutive corners at that vertex.
* `Surface.IdealTriangulation.IsCutStructure.ncard_sideParams_innermost`: the number of points of
  such a curve on a side.
* `Surface.IdealTriangulation.IsNormalCurve.exists_innermost`: the innermost loop, and the normal
  curve system formed by the other curves.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

/-- In a triangle whose corner `k` is cut off by at least one arc, that is
`N (k + 1) < N k + N (k + 2)` for the numbers `N` of end points on the sides, the arc from the
first end point of the side `k` goes around the vertex `k`: it ends on the side `k + 2`, at the
last end point of that side. -/
theorem IsForcedPair.of_rank_zero {N : Fin 3 → ℕ} {k l : Fin 3} {r' : ℕ}
    (h : IsForcedPair N k 0 l r') (hN : N (k + 1) < N k + N (k + 2)) :
    l = k + 2 ∧ r' + 1 = N (k + 2) := by
  rcases h with ⟨-, -, h3⟩ | ⟨h1, h2, -⟩
  · omega
  · exact ⟨h1, by omega⟩

namespace IdealTriangulation

open IdealRealization

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {C : Set S} {δ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
  {y : ℤ → ℝ → Fin 3 → ℝ} {x : F → Fin 3 → ℕ} {c : F × Fin 3}

/-- The three corner numbers of a face give `N (k + 1) < N k + N (k + 2)` when the corner
number at `k` is positive. -/
theorem lt_add_of_cornerNumbers {N : Fin 3 → ℕ} {x : Fin 3 → ℕ} (hN : ∀ k, N k = x k + x (k + 1))
    (k : Fin 3) (hx : 0 < x k) : N (k + 1) < N k + N (k + 2) := by
  have h3 : k + 2 + 1 = k := by fin_cases k <;> rfl
  have h2 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  rw [hN (k + 1), hN k, hN (k + 2), h3, h2]
  omega

/-- **The innermost run, forwards.**  Let `δ` be a cut closed curve in a subset `C` with
finitely many points on the sides, whose pieces are paired as the numbers of these points force
it, and let these numbers come from corner numbers `x` which are positive at every corner of the
cycle of the corner `c`.  If the piece `0` of `δ` starts on the side `c.2` of the face `c.1`, at
the first point of `C` on that side, then for every `j : ℕ` the piece `j` starts at the first
point of the side `a j` of the face `f j`, the corner `(f j, a j)` is the `j`-th corner after
`c` around the vertex, the piece leaves through the side `a j + 2`, at the last point of that
side. -/
theorem IsCutStructure.innermost_nat (h : lam.IsCutStructure δ m t f a b y)
    (hb : ∀ g k, ¬ IsBoundarySide lam.side g k) (hC : range δ ⊆ C)
    (hfin : ∀ g k, (lam.sideParams C g k).Finite)
    (hF : ∀ j, IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
      (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b j)
      (lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))))
    (hN : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1))
    (hpos : ∀ q, (cornerPerm lam.sideLeTwo hb).SameCycle c q → 0 < x q.1 q.2)
    (h0 : (f 0, a 0) = c) (hr0 : lam.sideRank C (f 0) (a 0) (y 0 (t 0) (a 0 + 1)) = 0) (j : ℕ) :
    (f j, a j) = (cornerPerm lam.sideLeTwo hb ^ j) c ∧
      lam.sideRank C (f j) (a j) (y j (t j) (a j + 1)) = 0 ∧ b j = a j + 2 ∧
      lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1)) + 1 =
        (lam.sideParams C (f j) (b j)).ncard := by
  -- the last two statements follow from the first two
  have key : ∀ i : ℤ, (cornerPerm lam.sideLeTwo hb).SameCycle c (f i, a i) →
      lam.sideRank C (f i) (a i) (y i (t i) (a i + 1)) = 0 → b i = a i + 2 ∧
      lam.sideRank C (f i) (b i) (y i (t (i + 1)) (b i + 1)) + 1 =
        (lam.sideParams C (f i) (b i)).ncard := by
    intro i hcyc hr
    have hFi := hF i
    rw [hr] at hFi
    have hlt := lt_add_of_cornerNumbers (N := fun k => (lam.sideParams C (f i) k).ncard)
      (x := x (f i)) (fun k => hN (f i) k) (a i) (hpos _ hcyc)
    obtain ⟨e1, e2⟩ := hFi.of_rank_zero hlt
    refine ⟨e1, ?_⟩
    rw [show (lam.sideParams C (f i) (b i)).ncard = (lam.sideParams C (f i) (a i + 2)).ncard
      from by rw [e1]]
    exact e2
  induction j with
  | zero =>
    have hcyc : (cornerPerm lam.sideLeTwo hb).SameCycle c (f 0, a 0) := by
      rw [h0]
    obtain ⟨e1, e2⟩ := key 0 hcyc hr0
    exact ⟨by simpa using h0, hr0, e1, e2⟩
  | succ j ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    have hnext : (f ((j : ℤ) + 1), a ((j : ℤ) + 1)) =
        cornerPerm lam.sideLeTwo hb (f j, a j) := by
      have h1 := cornerPerm_of_side_eq lam.sideLeTwo hb (h.side_ne j).symm (h.side_eq j).symm
      have h2 : b (j : ℤ) + 1 = a j := by
        rw [ih3]
        generalize a (j : ℤ) = k
        fin_cases k <;> rfl
      rw [h2] at h1
      exact h1.symm
    have hj1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; rfl
    have hcorner : (f ((j + 1 : ℕ) : ℤ), a ((j + 1 : ℕ) : ℤ)) =
        (cornerPerm lam.sideLeTwo hb ^ (j + 1)) c := by
      rw [hj1, hnext, ih1, pow_succ', Equiv.Perm.mul_apply]
    have hrank : lam.sideRank C (f ((j + 1 : ℕ) : ℤ)) (a ((j + 1 : ℕ) : ℤ))
        (y ((j + 1 : ℕ) : ℤ) (t ((j + 1 : ℕ) : ℤ)) (a ((j + 1 : ℕ) : ℤ) + 1)) = 0 := by
      have h1 := h.sideRank_start_succ hC hfin j
      rw [hj1]
      omega
    have hcyc : (cornerPerm lam.sideLeTwo hb).SameCycle c
        (f ((j + 1 : ℕ) : ℤ), a ((j + 1 : ℕ) : ℤ)) := by
      rw [hcorner]
      exact ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    obtain ⟨e1, e2⟩ := key _ hcyc hrank
    exact ⟨hcorner, hrank, e1, e2⟩

/-- **The innermost run.**  Let `δ` be a cut closed curve in a subset `C` with finitely many
points on the sides, whose pieces are paired as the numbers of these points force it, and let
these numbers come from corner numbers `x` which are positive at every corner of the cycle of
the corner `c`.  If the piece `0` of `δ` starts on the side `c.2` of the face `c.1`, at the
first point of `C` on that side, then every piece `j` of `δ` cuts off a corner of the cycle of
`c`: it starts at the first point of the side `a j` of its face and leaves through the side
`a j + 2`, at the last point of that side. -/
theorem IsCutStructure.innermost (h : lam.IsCutStructure δ m t f a b y)
    (hb : ∀ g k, ¬ IsBoundarySide lam.side g k) (hC : range δ ⊆ C)
    (hfin : ∀ g k, (lam.sideParams C g k).Finite)
    (hF : ∀ j, IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
      (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b j)
      (lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))))
    (hN : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1))
    (hpos : ∀ q, (cornerPerm lam.sideLeTwo hb).SameCycle c q → 0 < x q.1 q.2)
    (h0 : (f 0, a 0) = c) (hr0 : lam.sideRank C (f 0) (a 0) (y 0 (t 0) (a 0 + 1)) = 0) (j : ℤ) :
    (cornerPerm lam.sideLeTwo hb).SameCycle c (f j, a j) ∧
      lam.sideRank C (f j) (a j) (y j (t j) (a j + 1)) = 0 ∧ b j = a j + 2 ∧
      lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1)) + 1 =
        (lam.sideParams C (f j) (b j)).ncard := by
  -- move the index into the natural numbers by some periods
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast h.pos
  have hnn : 0 ≤ j + |j| * m := by
    have h1 : |j| ≤ |j| * m := le_mul_of_one_le_right (abs_nonneg j) hm
    have h2 := neg_abs_le j
    omega
  obtain ⟨J, hJ⟩ := Int.eq_ofNat_of_zero_le hnn
  obtain ⟨e1, e2, e3, e4⟩ := h.innermost_nat hb hC hfin hF hN hpos h0 hr0 J
  have ef : f (J : ℤ) = f j := by rw [← hJ, h.f_add_mul]
  have ea : a (J : ℤ) = a j := by rw [← hJ, h.a_add_mul]
  have eb : b (J : ℤ) = b j := by rw [← hJ, h.b_add_mul]
  have ey : y (J : ℤ) (t (J : ℤ)) = y j (t j) := by
    rw [← hJ, h.t_add_mul, h.y_add_mul]
  have ey' : y (J : ℤ) (t ((J : ℤ) + 1)) = y j (t (j + 1)) := by
    rw [← hJ, show j + |j| * (m : ℤ) + 1 = j + 1 + |j| * m by ring, h.t_add_mul, h.y_add_mul]
  rw [ef, ea, ey] at e2
  rw [eb, ea] at e3
  rw [ef, eb, ey'] at e4
  refine ⟨?_, e2, e3, e4⟩
  rw [← ef, ← ea, e1]
  exact ⟨(J : ℤ), by rw [zpow_natCast]⟩

/-- **The points of the innermost curve on a side.**  In the situation of
`Surface.IdealTriangulation.IsCutStructure.innermost`, the points of the curve `δ` on the side
`k` of a face `g` are: the first point of `C` on that side, when the corner `(g, k)` at which
the side starts lies in the cycle of `c`; and the last point of `C` on that side, when the
corner `(g, k + 1)` at which the side ends lies in the cycle of `c`. -/
theorem IsCutStructure.mem_sideParams_innermost [Finite F] (h : lam.IsCutStructure δ m t f a b y)
    (hb : ∀ g k, ¬ IsBoundarySide lam.side g k) (hC : range δ ⊆ C)
    (hfin : ∀ g k, (lam.sideParams C g k).Finite)
    (hF : ∀ j, IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
      (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b j)
      (lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))))
    (hN : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1))
    (hpos : ∀ q, (cornerPerm lam.sideLeTwo hb).SameCycle c q → 0 < x q.1 q.2)
    (h0 : (f 0, a 0) = c) (hr0 : lam.sideRank C (f 0) (a 0) (y 0 (t 0) (a 0 + 1)) = 0) (g : F)
    (k : Fin 3) (τ : ℝ) :
    τ ∈ lam.sideParams (range δ) g k ↔ τ ∈ lam.sideParams C g k ∧
      (((cornerPerm lam.sideLeTwo hb).SameCycle c (g, k) ∧ lam.sideRank C g k τ = 0) ∨
        ((cornerPerm lam.sideLeTwo hb).SameCycle c (g, k + 1) ∧
          lam.sideRank C g k τ + 1 = (lam.sideParams C g k).ncard)) := by
  have hinn := h.innermost hb hC hfin hF hN hpos h0 hr0
  have hmono : lam.sideParams (range δ) g k ⊆ lam.sideParams C g k := by
    rintro σ ⟨s, hs, hsp⟩
    exact ⟨s, hC hs, hsp⟩
  have h3 : ∀ l : Fin 3, l + 2 + 1 = l := fun l => by fin_cases l <;> rfl
  have h3' : ∀ l : Fin 3, l + 1 + 2 = l := fun l => by fin_cases l <;> rfl
  constructor
  · intro hτ
    refine ⟨hmono hτ, ?_⟩
    have hτ' : τ ∈ lam.sideParams (⋃ _ : Fin 1, range δ) g k := by rwa [iUnion_const]
    obtain ⟨-, j, ⟨hf, ha, hy⟩ | ⟨hf, hb', hy⟩⟩ :=
      IsNormalSystem.exists_piece_of_mem_sideParams (γ := fun _ : Fin 1 => δ)
        (m := fun _ => m) (t := fun _ => t) (f := fun _ => f) (a := fun _ => a)
        (b := fun _ => b) (y := fun _ => y) (fun _ => h) hτ'
    · obtain ⟨e1, e2, -, -⟩ := hinn j
      rw [hf, ha] at e1
      rw [hf, ha, hy] at e2
      exact Or.inl ⟨e1, e2⟩
    · obtain ⟨e1, -, e3, e4⟩ := hinn j
      have hak : a j = k + 1 := by
        rw [← hb', e3, h3]
      rw [hf, hak] at e1
      rw [hf, hb', hy] at e4
      exact Or.inr ⟨e1, e4⟩
  · rintro ⟨hτ, ⟨hcyc, hr⟩ | ⟨hcyc, hr⟩⟩
    · obtain ⟨r, hr'⟩ := hcyc.exists_nat_pow_eq
      obtain ⟨e1, e2, -, -⟩ := h.innermost_nat hb hC hfin hF hN hpos h0 hr0 r
      rw [hr'] at e1
      obtain ⟨ef, ea⟩ := Prod.mk.inj e1
      have hsp := h.isSidePoint_start r
      rw [ef, ea] at hsp e2
      have hmem : y r (t r) (k + 1) ∈ lam.sideParams (range δ) g k :=
        ⟨δ (t r), mem_range_self _, hsp⟩
      have heq : τ = y r (t r) (k + 1) :=
        sideRank_injOn (hfin g k) hτ (hmono hmem) (by rw [hr, e2])
      rw [heq]
      exact hmem
    · obtain ⟨r, hr'⟩ := hcyc.exists_nat_pow_eq
      obtain ⟨e1, -, e3, e4⟩ := h.innermost_nat hb hC hfin hF hN hpos h0 hr0 r
      rw [hr'] at e1
      obtain ⟨ef, ea⟩ := Prod.mk.inj e1
      have ebk : b (r : ℤ) = k := by rw [e3, ea, h3']
      have hsp := h.isSidePoint_stop r
      rw [ef, ebk] at hsp e4
      have hmem : y r (t ((r : ℤ) + 1)) (k + 1) ∈ lam.sideParams (range δ) g k :=
        ⟨δ (t ((r : ℤ) + 1)), mem_range_self _, hsp⟩
      have heq : τ = y r (t ((r : ℤ) + 1)) (k + 1) :=
        sideRank_injOn (hfin g k) hτ (hmono hmem) (by omega)
      rw [heq]
      exact hmem

/-- **The number of points of the innermost curve on a side.**  In the situation of
`Surface.IdealTriangulation.IsCutStructure.innermost`, the curve `δ` has on the side `k` of a
face `g` one point for each of the two ends of the side at which the corner lies in the cycle
of `c`. -/
theorem IsCutStructure.ncard_sideParams_innermost [Finite F]
    (h : lam.IsCutStructure δ m t f a b y)
    (hb : ∀ g k, ¬ IsBoundarySide lam.side g k) (hC : range δ ⊆ C)
    (hfin : ∀ g k, (lam.sideParams C g k).Finite)
    (hF : ∀ j, IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
      (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b j)
      (lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))))
    (hN : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1))
    (hpos : ∀ q, (cornerPerm lam.sideLeTwo hb).SameCycle c q → 0 < x q.1 q.2)
    (h0 : (f 0, a 0) = c) (hr0 : lam.sideRank C (f 0) (a 0) (y 0 (t 0) (a 0 + 1)) = 0) (g : F)
    (k : Fin 3) [Decidable ((cornerPerm lam.sideLeTwo hb).SameCycle c (g, k))]
    [Decidable ((cornerPerm lam.sideLeTwo hb).SameCycle c (g, k + 1))] :
    (lam.sideParams (range δ) g k).ncard =
      (if (cornerPerm lam.sideLeTwo hb).SameCycle c (g, k) then 1 else 0) +
        if (cornerPerm lam.sideLeTwo hb).SameCycle c (g, k + 1) then 1 else 0 := by
  have hmem := h.mem_sideParams_innermost hb hC hfin hF hN hpos h0 hr0 g k
  have hinj := sideRank_injOn (lam := lam) (C := C) (hfin g k)
  have hNg := hN g k
  by_cases hp : (cornerPerm lam.sideLeTwo hb).SameCycle c (g, k) <;>
    by_cases hq : (cornerPerm lam.sideLeTwo hb).SameCycle c (g, k + 1)
  · -- both ends: the first and the last point, which are different
    have hx1 : 0 < x g k := hpos _ hp
    have hx2 : 0 < x g (k + 1) := hpos _ hq
    obtain ⟨τ₀, hτ₀, hr₀⟩ := exists_sideRank_eq (hfin g k)
      (r := 0) (by rw [hNg]; omega)
    obtain ⟨τ₁, hτ₁, hr₁⟩ := exists_sideRank_eq (hfin g k)
      (r := (lam.sideParams C g k).ncard - 1) (by rw [hNg]; omega)
    have hne : τ₀ ≠ τ₁ := by
      rintro rfl
      rw [hr₀, hNg] at hr₁
      omega
    have hset : lam.sideParams (range δ) g k = {τ₀, τ₁} := by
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
    have hx1 : 0 < x g k := hpos _ hp
    obtain ⟨τ₀, hτ₀, hr₀⟩ := exists_sideRank_eq (hfin g k)
      (r := 0) (by rw [hNg]; omega)
    have hset : lam.sideParams (range δ) g k = {τ₀} := by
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
    have hx2 : 0 < x g (k + 1) := hpos _ hq
    obtain ⟨τ₁, hτ₁, hr₁⟩ := exists_sideRank_eq (hfin g k)
      (r := (lam.sideParams C g k).ncard - 1) (by rw [hNg]; omega)
    have hset : lam.sideParams (range δ) g k = {τ₁} := by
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
    have hset : lam.sideParams (range δ) g k = ∅ := by
      ext τ
      rw [hmem τ]
      simp [hp, hq]
    rw [hset, ncard_empty, if_neg hp, if_neg hq]

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

open Classical in
/-- **The innermost loop around a vertex.**  Let `C` be in normal position with respect to a
smooth ideal triangulation without boundary sides, with edge numbers `k` coming from corner
numbers `x`, and let `x'` be corner numbers, with edge numbers `k'`, such that `x` is `x' + 1`
at the corners of the cycle of the corner `c`, the corners at one ideal vertex, and `x'`
elsewhere.  Then `C` is swept out by a normal curve system one of whose curves, run forwards or
backwards, has a cut structure all of whose pieces enter a face through a side `a j` and leave
it through the side `a j + 2`: this curve cuts off the consecutive corners at the vertex.  The
other curves of the system sweep out a subset in normal position with the edge numbers `k'`. -/
theorem IsNormalCurve.exists_innermost [Finite F] {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {C : Set S}
    {k k' : E → ℤ} {x x' : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k)
    (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hx' : ∀ f j, k' (lam.side f j) = x' f j + x' f (j + 1)) (c : F × Fin 3)
    (hslide : ∀ q : F × Fin 3, x q.1 q.2 =
      x' q.1 q.2 + if (cornerPerm lam.sideLeTwo hb).SameCycle c q then 1 else 0) :
    ∃ (n : ℕ) (γ : Fin (n + 1) → ℝ → S) (i₀ : Fin (n + 1)) (ε : ℝ) (m : ℕ) (t : ℤ → ℝ)
      (f : ℤ → F) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ),
      lam.IsNormalSystem γ ∧ C = ⋃ i, range (γ i) ∧ (ε = 1 ∨ ε = -1) ∧
      lam.IsCutStructure (fun s => γ i₀ (ε * s)) m t f a b y ∧ (∀ j, b j = a j + 2) ∧
      lam.IsNormalCurve (⋃ j, range (γ (i₀.succAbove j))) k' := by
  obtain ⟨n, γ, hγ, rfl, hk⟩ := hC
  choose m t f a b y hcs using fun i =>
    (hγ.isEdgeTransverse i).exists_isCutStructure h (hγ.contMDiff i) (hγ.periodic i)
      (hγ.exists_mem_edgeSet i)
  have hfin : ∀ g j, (lam.sideParams (⋃ i, range (γ i)) g j).Finite := fun g j =>
    IsNormalSystem.finite_sideParams hcs g j
  have hN : ∀ g j, (lam.sideParams (⋃ i, range (γ i)) g j).ncard = x g j + x g (j + 1) := by
    intro g j
    have h1 := hk (lam.side g j)
    rw [hx g j, ← ncard_sideParams] at h1
    exact_mod_cast h1.symm
  have hpos : ∀ q, (cornerPerm lam.sideLeTwo hb).SameCycle c q → 0 < x q.1 q.2 := by
    intro q hq
    rw [hslide q, if_pos hq]
    omega
  -- the first point on the side at which the corner `c` starts, and the curve through it
  have hc0 : 0 < (lam.sideParams (⋃ i, range (γ i)) c.1 c.2).ncard := by
    have := hpos c (Equiv.Perm.SameCycle.refl _ _)
    rw [hN]
    omega
  obtain ⟨τ₀, hτ₀, hrank⟩ := exists_sideRank_eq (hfin c.1 c.2) hc0
  have hrun : ∃ (i₀ : Fin n) (ε : ℝ) (t'' : ℤ → ℝ) (f'' : ℤ → F) (a'' b'' : ℤ → Fin 3)
      (y'' : ℤ → ℝ → Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      lam.IsCutStructure (fun s => γ i₀ (ε * s)) (m i₀) t'' f'' a'' b'' y'' ∧
      (∀ j, IsForcedPair (fun k => (lam.sideParams (⋃ i, range (γ i)) (f'' j) k).ncard)
        (a'' j) (lam.sideRank (⋃ i, range (γ i)) (f'' j) (a'' j) (y'' j (t'' j) (a'' j + 1)))
        (b'' j)
        (lam.sideRank (⋃ i, range (γ i)) (f'' j) (b'' j)
          (y'' j (t'' (j + 1)) (b'' j + 1)))) ∧
      (f'' 0, a'' 0) = c ∧
      lam.sideRank (⋃ i, range (γ i)) (f'' 0) (a'' 0) (y'' 0 (t'' 0) (a'' 0 + 1)) = 0 := by
    obtain ⟨i, j, ⟨hf, ha, hy⟩ | ⟨hf, hb', hy⟩⟩ :=
      IsNormalSystem.exists_piece_of_mem_sideParams hcs hτ₀
    · obtain ⟨t'', f'', a'', b'', y'', hcut, hF, h0f, h0a, h0y⟩ :=
        hγ.exists_isCutStructure_of_start hcs i j
      refine ⟨i, 1, t'', f'', a'', b'', y'', Or.inl rfl, hcut, hF, ?_, ?_⟩
      · rw [h0f, h0a, hf, ha]
      · rw [h0f, h0a, h0y, hf, ha, hy]
        exact hrank
    · obtain ⟨t'', f'', a'', b'', y'', hcut, hF, h0f, h0a, h0y⟩ :=
        hγ.exists_isCutStructure_of_stop hcs i j
      refine ⟨i, -1, t'', f'', a'', b'', y'', Or.inr rfl, hcut, hF, ?_, ?_⟩
      · rw [h0f, h0a, hf, hb']
      · rw [h0f, h0a, h0y, hf, hb', hy]
        exact hrank
  obtain ⟨i₀, ε, t'', f'', a'', b'', y'', hε, hcut, hF, h0, hr0⟩ := hrun
  have hrange : (range fun s => γ i₀ (ε * s)) = range (γ i₀) := range_mul_eq hε
  have hsub : (range fun s => γ i₀ (ε * s)) ⊆ ⋃ i, range (γ i) := by
    rw [hrange]
    exact subset_iUnion (fun i => range (γ i)) i₀
  have hinn := hcut.innermost hb hsub hfin hF hN hpos h0 hr0
  have hcount := fun g j => hcut.ncard_sideParams_innermost hb hsub hfin hF hN hpos h0 hr0 g j
  -- the system has at least one curve
  cases n with
  | zero => exact i₀.elim0
  | succ n =>
    refine ⟨n, γ, i₀, ε, m i₀, t'', f'', a'', b'', y'', hγ, rfl, hε, hcut,
      fun j => (hinn j).2.2.1, n, fun j => γ (i₀.succAbove j),
      hγ.comp_injective Fin.succAbove_right_injective, rfl, fun e => ?_⟩
    obtain ⟨g, j, rfl⟩ := lam.side_surjective e
    -- the points of the system on the edge: those of the innermost curve and the others
    have hfinC : ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side g j)).Finite :=
      (finite_iUnion_range_inter_iUnion_edgeSet hγ.toIsCurveSystem hγ.isEdgeTransverse).subset
        (inter_subset_inter_right _ (subset_iUnion (fun e => lam.edgeSet e) _))
    have hPsub : range (γ i₀) ∩ lam.edgeSet (lam.side g j) ⊆
        (⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side g j) :=
      inter_subset_inter_left _ (subset_iUnion (fun i => range (γ i)) i₀)
    have hdiff : (⋃ j', range (γ (i₀.succAbove j'))) ∩ lam.edgeSet (lam.side g j) =
        ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side g j)) \
          (range (γ i₀) ∩ lam.edgeSet (lam.side g j)) := by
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
    have hP : (range (γ i₀) ∩ lam.edgeSet (lam.side g j)).ncard =
        (if (cornerPerm lam.sideLeTwo hb).SameCycle c (g, j) then 1 else 0) +
          if (cornerPerm lam.sideLeTwo hb).SameCycle c (g, j + 1) then 1 else 0 := by
      rw [← ncard_sideParams, ← hrange]
      exact hcount g j
    have hle := ncard_le_ncard hPsub hfinC
    have hCk : (((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side g j)).ncard : ℤ) =
        x g j + x g (j + 1) := by
      rw [← hk, hx]
    have h1 := hslide (g, j)
    have h2 := hslide (g, j + 1)
    simp only at h1 h2
    rw [hx' g j, hcard]
    push_cast [Nat.cast_sub hle]
    rw [hCk, hP, h1, h2]
    push_cast
    ring

end IdealTriangulation

end Surface
