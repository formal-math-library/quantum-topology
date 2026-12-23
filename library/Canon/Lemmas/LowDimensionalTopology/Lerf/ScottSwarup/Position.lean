/-
The position of a straightened triangle complex.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Order.IntermediateValue

/-!
# The position of a straightened triangle complex

A group `G` acts by isometries, each nontrivial element moving every point by at least `ε`.  A
triangle complex is given by finitely many orbit representatives of triangles with parametrised
sides and a pairing of sides by elements of `G`; unpaired sides and all corners lie near a
`G`-invariant set `Z`.  Triangles are thin exponentially away from their centres, and a walk of
side pairings without backtracking which comes back to a side has a nontrivial element.  Then all
sides lie within a distance of `Z` which depends on the number of triangles, on `ε` and on the
constants of thinness alone, and not on the lengths of the sides.

## Main results

* `LowDimensionalTopology.Lerf.TriangleComplex.IsThin.exists_dist_centre_or_near`: every point of a side is
  translate of a centre or near `Z`.
* `LowDimensionalTopology.Lerf.TriangleComplex.IsThin.infDist_side_le`: every point of a side is near `Z`.
* `LowDimensionalTopology.Lerf.exists_position_bound`: one bound for all complexes with at most `N`
  triangles.
-/

open Metric Set Real

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- The sum of `exp (-|u - m|)` over points outside the `R`-neighbourhood of `m` that are
`e`-separated is at most a constant times `exp (-R)`. -/
theorem sum_exp_neg_abs_le_of_separated {ι : Type*} (P : Finset ι) (u : ι → ℝ) (m R e : ℝ)
    (he : 0 < e) (hfar : ∀ i ∈ P, R ≤ |u i - m|)
    (hsep : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → e ≤ |u i - u j|) :
    ∑ i ∈ P, exp (-|u i - m|) ≤ 2 * exp (-R) / (1 - exp (-e)) := by
  have hq0 : 0 < exp (-e) := exp_pos _
  have hq1 : exp (-e) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have key : ∀ Q : Finset ι, Q ⊆ P → (∀ i ∈ Q, ∀ j ∈ Q, (0 ≤ u i - m ↔ 0 ≤ u j - m)) →
      ∑ i ∈ Q, exp (-|u i - m|) ≤ exp (-R) / (1 - exp (-e)) := by
    intro Q hQ hsign
    set b : ι → ℕ := fun i => ⌊(|u i - m| - R) / e⌋₊ with hb
    have hinj : Set.InjOn b Q := by
      intro i hi j hj hij
      by_contra hne
      have h := hsep i (hQ hi) j (hQ hj) hne
      have hi0 : 0 ≤ (|u i - m| - R) / e := div_nonneg (by linarith [hfar i (hQ hi)]) he.le
      have hj0 : 0 ≤ (|u j - m| - R) / e := div_nonneg (by linarith [hfar j (hQ hj)]) he.le
      have h1 := Nat.floor_le hi0
      have h2 := Nat.lt_floor_add_one ((|u i - m| - R) / e)
      have h3 := Nat.floor_le hj0
      have h4 := Nat.lt_floor_add_one ((|u j - m| - R) / e)
      have hbij : (b i : ℝ) = b j := by rw [hij]
      simp only [hb] at hbij
      have h5 : |(|u i - m| - R) / e - (|u j - m| - R) / e| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      rw [← sub_div, abs_div, abs_of_pos he, div_lt_one he] at h5
      by_cases hs : 0 ≤ u i - m
      · rw [abs_of_nonneg hs, abs_of_nonneg ((hsign i hi j hj).1 hs)] at h5
        ring_nf at h5 h
        linarith
      · have hs' : ¬ 0 ≤ u j - m := fun hh => hs ((hsign i hi j hj).2 hh)
        rw [abs_of_neg (not_le.1 hs), abs_of_neg (not_le.1 hs')] at h5
        rw [abs_sub_comm] at h5
        ring_nf at h5 h
        linarith
    calc ∑ i ∈ Q, exp (-|u i - m|) ≤ ∑ i ∈ Q, exp (-R) * exp (-e) ^ b i := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
          have h := Nat.floor_le (div_nonneg (sub_nonneg.2 (hfar i (hQ hi))) he.le)
          rw [le_div_iff₀ he] at h
          simp only [hb]
          linarith
      _ = exp (-R) * ∑ k ∈ Q.image b, exp (-e) ^ k := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ exp (-R) * (1 / (1 - exp (-e))) := by
          gcongr
          have h := (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum (Q.image b)
            (fun k _ => pow_nonneg hq0.le k)
          rwa [tsum_geometric_of_lt_one hq0.le hq1, ← one_div] at h
      _ = exp (-R) / (1 - exp (-e)) := by ring
  classical
  rw [← Finset.sum_filter_add_sum_filter_not P (fun i => 0 ≤ u i - m)]
  have h1 := key (P.filter fun i => 0 ≤ u i - m) (Finset.filter_subset _ _) fun i hi j hj => by
    simp only [Finset.mem_filter] at hi hj; exact iff_of_true hi.2 hj.2
  have h2 := key (P.filter fun i => ¬ 0 ≤ u i - m) (Finset.filter_subset _ _) fun i hi j hj => by
    simp only [Finset.mem_filter] at hi hj; exact iff_of_false hi.2 hj.2
  rw [mul_div_assoc]
  linarith

variable (G X : Type*) [Group G] [MetricSpace X] [MulAction G X]

/-- Orbit representatives of straightened triangles in `X`, with their sides, centres and the
pairing of sides by elements of `G`. -/
structure TriangleComplex (T : Type*) where
  /-- The length of a side. -/
  len : T × Fin 3 → ℝ
  /-- A side, parametrised by arc length. -/
  side : T × Fin 3 → ℝ → X
  /-- The parameter of the point of a side next to the centre. -/
  mid : T × Fin 3 → ℝ
  /-- The centre of a triangle. -/
  centre : T → X
  /-- The side glued to a given one, with the translation, or `none` for a free side. -/
  glue : T × Fin 3 → Option ((T × Fin 3) × G)

namespace TriangleComplex

variable {G X} {T : Type*}

/-- A walk through glued sides without backtracking, with the product of its translations: each
step leaves the triangle of the current side through another of its sides. -/
inductive Walk (Δ : TriangleComplex G X T) : T × Fin 3 → T × Fin 3 → G → Prop
  | single {s s' t : T × Fin 3} {g : G} : s'.1 = s.1 → s' ≠ s → Δ.glue s' = some (t, g) →
      Walk Δ s t g
  | cons {s t s' u : T × Fin 3} {h g : G} : Walk Δ s t h → s'.1 = t.1 → s' ≠ t →
      Δ.glue s' = some (u, g) → Walk Δ s u (h * g)

/-- The hypotheses of the position lemma, for the constants `ε` of displacement, `δ` and `C` of
thinness, and `A` of nearness to the invariant set `Z`. -/
structure IsThin (Δ : TriangleComplex G X T) (Z : Set X) (ε δ C A : ℝ) : Prop where
  mid_mem : ∀ s, Δ.mid s ∈ Icc 0 (Δ.len s)
  dist_side : ∀ s, ∀ u ∈ Icc 0 (Δ.len s), ∀ v ∈ Icc 0 (Δ.len s),
    dist (Δ.side s u) (Δ.side s v) = |u - v|
  dist_mid : ∀ s, dist (Δ.side s (Δ.mid s)) (Δ.centre s.1) ≤ δ
  thin : ∀ s, ∀ u ∈ Icc 0 (Δ.len s), ∃ s' : T × Fin 3, s'.1 = s.1 ∧ s' ≠ s ∧
    ∃ u' ∈ Icc 0 (Δ.len s'), dist (Δ.side s u) (Δ.side s' u') ≤ C * exp (-|u - Δ.mid s|)
  glue_eq : ∀ s t g, Δ.glue s = some (t, g) →
    ∀ u ∈ Icc 0 (Δ.len s), ∃ u' ∈ Icc 0 (Δ.len t), Δ.side s u = g • Δ.side t u'
  free_near : ∀ s, Δ.glue s = none → ∀ u ∈ Icc 0 (Δ.len s), infDist (Δ.side s u) Z ≤ A
  corner_near : ∀ s, infDist (Δ.side s 0) Z ≤ A
  walk_ne_one : ∀ s, ¬ Δ.Walk s s 1
  smul_mem : ∀ g : G, ∀ z ∈ Z, g • z ∈ Z
  displacement : ∀ g : G, g ≠ 1 → ∀ x : X, ε ≤ dist (g • x) x

variable [IsIsometricSMul G X] {Δ : TriangleComplex G X T} {Z : Set X} {ε δ C A : ℝ}

/-- The distance to an invariant set is invariant. -/
theorem IsThin.infDist_smul (h : Δ.IsThin Z ε δ C A) (g : G) (x : X) :
    infDist (g • x) Z = infDist x Z := by
  have hZ : (g • ·) '' Z = Z :=
    subset_antisymm (image_subset_iff.2 fun z hz => h.smul_mem g z hz)
      fun z hz => ⟨g⁻¹ • z, h.smul_mem _ z hz, smul_inv_smul g z⟩
  conv_lhs => rw [← hZ]
  exact infDist_image (isometry_smul X g)

/-- A position along the walk through the triangles from a given point: the side, the parameter
on it, the translation and the width crossed so far. -/
structure Position (G : Type*) (T : Type*) where
  /-- The side entered. -/
  sd : T × Fin 3
  /-- The parameter. -/
  par : ℝ
  /-- The translation. -/
  el : G

/-- Every point of a side is within `R + δ + ε / 4` of a translate of a centre, or within
`A + ε / 4` of `Z`, once the total width `2 |T × 3| C exp (-R) / (1 - exp (-ε / 4))` is at most
`ε / 4`. -/
theorem IsThin.exists_dist_centre_or_near [Finite T] (h : Δ.IsThin Z ε δ C A) (hε : 0 < ε)
    (hC : 0 ≤ C) {R : ℝ}
    (hR : 2 * (Nat.card (T × Fin 3)) * C * exp (-R) / (1 - exp (-(ε / 4))) ≤ ε / 4)
    (s : T × Fin 3) {u : ℝ} (hu : u ∈ Icc 0 (Δ.len s)) :
    (∃ (g : G) (τ : T), dist (Δ.side s u) (g • Δ.centre τ) ≤ R + δ + ε / 4) ∨
      infDist (Δ.side s u) Z ≤ A + ε / 4 := by
  classical
  have := Fintype.ofFinite T
  set x := Δ.side s u with hx
  by_contra hcon
  push Not at hcon
  obtain ⟨hfarc, hfarZ⟩ := hcon
  let wd : Position G T → ℝ := fun p => C * exp (-|p.par - Δ.mid p.sd|)
  let d : Position G T → ℝ := fun p => dist x (p.el • Δ.side p.sd p.par)
  -- points within `ε / 4` of `x` are far from the middles of their sides
  have hmid : ∀ p : Position G T, p.par ∈ Icc 0 (Δ.len p.sd) → d p ≤ ε / 4 →
      R ≤ |p.par - Δ.mid p.sd| := by
    rintro ⟨t, v, k⟩ hv hd
    by_contra hlt
    have h1 : dist (k • Δ.side t v) (k • Δ.centre t.1) ≤ |v - Δ.mid t| + δ := by
      rw [dist_smul]
      exact (dist_triangle _ (Δ.side t (Δ.mid t)) _).trans
        (add_le_add (h.dist_side t v hv _ (h.mid_mem t)).le (h.dist_mid t))
    have h2 := dist_triangle x (k • Δ.side t v) (k • Δ.centre t.1)
    have h3 := hfarc k t.1
    simp only [d] at hlt hd
    linarith [not_le.1 hlt]
  -- one step
  let Pre : Position G T → Prop := fun p => p.par ∈ Icc 0 (Δ.len p.sd) ∧ d p + wd p ≤ ε / 4
  have step : ∀ p, ∃ q : Position G T, Pre p →
      q.par ∈ Icc 0 (Δ.len q.sd) ∧ d q ≤ d p + wd p ∧
      ∃ g : G, ∃ s' : T × Fin 3, s'.1 = p.sd.1 ∧ s' ≠ p.sd ∧ Δ.glue s' = some (q.sd, g) ∧
        q.el = p.el * g := by
    rintro ⟨t, v, k⟩
    by_cases hpre : Pre ⟨t, v, k⟩
    swap
    · exact ⟨⟨t, v, k⟩, fun h' => absurd h' hpre⟩
    obtain ⟨hv, hd⟩ := hpre
    obtain ⟨t', ht1, ht2, v', hv', hdist⟩ := h.thin t v hv
    have h3 := dist_triangle x (k • Δ.side t v) (k • Δ.side t' v')
    rw [dist_smul] at h3
    simp only [d, wd] at hd
    cases hglue : Δ.glue t' with
    | none =>
      exfalso
      have h1 := h.free_near t' hglue v' hv'
      rw [← h.infDist_smul k] at h1
      have h2 := infDist_le_infDist_add_dist (s := Z) (x := x) (y := k • Δ.side t' v')
      linarith
    | some tg =>
      obtain ⟨t₁, g⟩ := tg
      obtain ⟨v₁, hv₁, heq⟩ := h.glue_eq t' t₁ g hglue v' hv'
      refine ⟨⟨t₁, v₁, k * g⟩, fun _ => ⟨hv₁, ?_, g, t', ht1, ht2, hglue, rfl⟩⟩
      simp only [d, wd, mul_smul, ← heq]
      linarith
  choose f hf using step
  set p : ℕ → Position G T := fun n => f^[n] ⟨s, u, 1⟩ with hp
  have hsucc : ∀ n, p (n + 1) = f (p n) := fun n => Function.iterate_succ_apply' f n _
  -- the invariant implies separation on each side, which bounds the widths
  have sep : ∀ n, (∀ i < n, Pre (p i)) → (∀ i ≤ n, d (p i) ≤ ε / 4) → ∀ i j, i < j → j ≤ n →
      (p i).sd = (p j).sd → (p i).par ∈ Icc 0 (Δ.len (p i).sd) →
      (p j).par ∈ Icc 0 (Δ.len (p j).sd) → ε / 4 ≤ |(p i).par - (p j).par| := by
    intro n hpre hd i j hij hjn hsd hi hj
    have hwalk : ∀ m, i < m → m ≤ n → Δ.Walk (p i).sd (p m).sd ((p i).el⁻¹ * (p m).el) := by
      intro m him hmn
      induction m, him using Nat.le_induction with
      | base =>
        obtain ⟨-, -, g, s', h1, h2, h3, h4⟩ := hf _ (hpre i (by omega))
        rw [hsucc, h4, inv_mul_cancel_left]
        exact .single h1 h2 h3
      | succ m him ih =>
        obtain ⟨-, -, g, s', h1, h2, h3, h4⟩ := hf _ (hpre m (by omega))
        rw [hsucc, h4, ← mul_assoc]
        exact .cons (ih (by omega)) h1 h2 h3
    have hw := hwalk j hij hjn
    rw [← hsd] at hw hj
    by_contra hlt
    set g := (p i).el⁻¹ * (p j).el with hg
    have hgne : g ≠ 1 := fun h1 => h.walk_ne_one _ (h1 ▸ hw)
    have h1 := h.displacement g hgne (Δ.side (p i).sd (p i).par)
    have h2 := dist_triangle (g • Δ.side (p i).sd (p i).par) (g • Δ.side (p i).sd (p j).par)
      (Δ.side (p i).sd (p i).par)
    rw [dist_smul, h.dist_side _ _ hi _ hj] at h2
    have h3 : dist (g • Δ.side (p i).sd (p j).par) (Δ.side (p i).sd (p i).par) ≤
        d (p j) + d (p i) := by
      rw [← dist_smul (p i).el, ← mul_smul, hg, mul_inv_cancel_left]
      simp only [d, hsd]
      exact dist_triangle_left _ _ x
    linarith [hd i (by omega), hd j hjn, not_le.1 hlt]
  have sum_le : ∀ n, (∀ i < n, Pre (p i)) → (∀ i ≤ n, d (p i) ≤ ε / 4) →
      (∀ i ≤ n, (p i).par ∈ Icc 0 (Δ.len (p i).sd)) →
      ∑ i ∈ Finset.range (n + 1), wd (p i) ≤ ε / 4 := by
    intro n hpre hd hpar
    refine le_trans ?_ hR
    rw [← Finset.sum_fiberwise (Finset.range (n + 1)) fun i => (p i).sd]
    have hside : ∀ t : T × Fin 3,
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => (p i).sd = t), wd (p i) ≤
          C * (2 * exp (-R) / (1 - exp (-(ε / 4)))) := by
      intro t
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (sum_exp_neg_abs_le_of_separated ((Finset.range (n + 1)).filter fun i => (p i).sd = t)
          (fun i => (p i).par) (Δ.mid t) R (ε / 4) (by linarith) ?_ ?_) hC)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← (Finset.mem_filter.1 hi).2]
      · intro i hi
        obtain ⟨hin, rfl⟩ := Finset.mem_filter.1 hi
        rw [Finset.mem_range] at hin
        exact hmid _ (hpar i (by omega)) (hd i (by omega))
      · intro i hi j hj hne
        simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        have hsd : (p i).sd = (p j).sd := hi.2.trans hj.2.symm
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact sep n hpre hd i j hlt (by omega) hsd (hpar i (by omega)) (hpar j (by omega))
        · rw [abs_sub_comm]
          exact sep n hpre hd j i hlt (by omega) hsd.symm (hpar j (by omega)) (hpar i (by omega))
    refine le_trans (Finset.sum_le_sum fun t _ => hside t) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    ring
  have inv : ∀ n, Pre (p n) ∧ d (p n) ≤ ∑ i ∈ Finset.range n, wd (p i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hw0 : ∀ i, 0 ≤ wd (p i) := fun i => mul_nonneg hC (exp_pos _).le
      have hboth : (p n).par ∈ Icc 0 (Δ.len (p n).sd) ∧
          d (p n) ≤ ∑ i ∈ Finset.range n, wd (p i) := by
        cases n with
        | zero => exact ⟨hu, by simp [d, hp, hx]⟩
        | succ m =>
          obtain ⟨hpre, hdm⟩ := ih m (Nat.lt_succ_self m)
          obtain ⟨h1, h2, -⟩ := hf _ hpre
          rw [hsucc, Finset.sum_range_succ]
          exact ⟨h1, h2.trans (by linarith)⟩
      have hd : ∀ i ≤ n, d (p i) ≤ ε / 4 := by
        intro i hi
        rcases hi.lt_or_eq with hlt | rfl
        · linarith [(ih i hlt).1.2, hw0 i]
        · cases i with
          | zero => simp [d, hp, hx]; linarith
          | succ m =>
            obtain ⟨hpre, -⟩ := ih m (Nat.lt_succ_self m)
            obtain ⟨-, h2, -⟩ := hf _ hpre
            rw [hsucc]
            linarith [hpre.2]
      have hsum := sum_le n (fun i hi => (ih i hi).1) hd fun i hi => by
        rcases hi.lt_or_eq with hlt | rfl
        · exact (ih i hlt).1.1
        · exact hboth.1
      rw [Finset.sum_range_succ] at hsum
      exact ⟨⟨hboth.1, by linarith [hboth.2]⟩, hboth.2⟩
  -- but the positions on each side are separated, so there are only finitely many
  have hdle : ∀ i, d (p i) ≤ ε / 4 := fun i => by
    linarith [(inv i).1.2, mul_nonneg hC (exp_pos (-|(p i).par - Δ.mid (p i).sd|)).le]
  let b : ℕ → (T × Fin 3) × ℤ := fun i => ((p i).sd, ⌊(p i).par / (ε / 4)⌋)
  have binj : Function.Injective b := by
    intro i j hij
    by_contra hne
    simp only [b, Prod.mk.injEq] at hij
    obtain ⟨hsd, hfl⟩ := hij
    have h5 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < ε / 4),
      div_lt_one (by linarith)] at h5
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [sep j (fun m _ => (inv m).1) (fun m _ => hdle m) i j hlt le_rfl hsd
        (inv i).1.1 (inv j).1.1]
    · rw [abs_sub_comm] at h5
      linarith [sep i (fun m _ => (inv m).1) (fun m _ => hdle m) j i hlt le_rfl hsd.symm
        (inv j).1.1 (inv i).1.1]
  have hfin : (⋃ t : T × Fin 3,
      ({t} : Set (T × Fin 3)) ×ˢ Icc (0 : ℤ) ⌊Δ.len t / (ε / 4)⌋).Finite :=
    finite_iUnion fun t => (finite_singleton t).prod (finite_Icc _ _)
  refine (Set.infinite_range_of_injective binj) (hfin.subset ?_)
  rintro _ ⟨i, rfl⟩
  obtain ⟨h0, h1⟩ := (inv i).1.1
  refine mem_iUnion.2 ⟨(p i).sd, rfl, Int.floor_nonneg.2 (div_nonneg h0 (by linarith)), ?_⟩
  exact Int.floor_le_floor (div_le_div_of_nonneg_right h1 (by linarith))

/-- Every point of every side of a thin complex is near `Z`, with a bound in the number of
triangles and the constants alone: the centres near translates of each other form a connected
family which reaches `Z`, as each side starts near `Z` and passes near the centre. -/
theorem IsThin.infDist_side_le [Finite T] (h : Δ.IsThin Z ε δ C A) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : 2 * (Nat.card (T × Fin 3)) * C * exp (-R) / (1 - exp (-(ε / 4))) ≤ ε / 4)
    (s : T × Fin 3) {u : ℝ} (hu : u ∈ Icc 0 (Δ.len s)) :
    infDist (Δ.side s u) Z ≤ (3 * Nat.card T + 1) * (R + δ + ε / 4 + A) := by
  classical
  have := Fintype.ofFinite T
  set r := R + δ + ε / 4 + A with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hcov : ∀ s : T × Fin 3, ∀ u ∈ Icc 0 (Δ.len s),
      (∃ (g : G) (τ : T), dist (Δ.side s u) (g • Δ.centre τ) ≤ r) ∨
        infDist (Δ.side s u) Z ≤ r := by
    intro s u hu
    rcases h.exists_dist_centre_or_near hε hC hR s hu with ⟨g, τ, hg⟩ | hz
    · exact Or.inl ⟨g, τ, by rw [hr]; linarith⟩
    · exact Or.inr (by rw [hr]; linarith)
  have hrpos : 0 < r := by rw [hr]; linarith
  have hinv : ∀ (g : G) (τ : T), infDist (g • Δ.centre τ) Z = infDist (Δ.centre τ) Z :=
    fun g τ => h.infDist_smul g _
  -- the centres within `3 k r` of `Z`
  let P : ℕ → Finset T := fun k => Finset.univ.filter fun τ =>
    infDist (Δ.centre τ) Z ≤ 3 * k * r
  have grow : ∀ k, P k ≠ Finset.univ → P k ⊂ P (k + 1) := by
    intro k hk
    obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, τ₀ ∉ P k := by
      simpa [Finset.eq_univ_iff_forall] using hk
    have hsub : P k ⊆ P (k + 1) := by
      intro τ hτ
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      push_cast
      linarith
    refine hsub.ssubset_of_ne fun heq => ?_
    have hout : ∀ τ, τ ∉ P k → 3 * (k + 1) * r < infDist (Δ.centre τ) Z := by
      intro τ hτ
      rw [heq] at hτ
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hτ
      push_cast at hτ
      exact hτ
    set sd : T × Fin 3 := (τ₀, 0) with hsd
    have hcont : ContinuousOn (fun u => infDist (Δ.side sd u) Z) (Icc 0 (Δ.len sd)) := by
      refine (continuous_infDist_pt Z).comp_continuousOn ?_
      refine LipschitzOnWith.continuousOn (K := 1) ?_
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      rw [h.dist_side sd a ha b hb, NNReal.coe_one, one_mul, Real.dist_eq]
    have hm := h.mid_mem sd
    have hkr : (0 : ℝ) ≤ 3 * k * r := by positivity
    have hδr : δ ≤ r := by rw [hr]; linarith
    have hAr : A ≤ r := by rw [hr]; linarith
    obtain ⟨v, hv, hveq : infDist (Δ.side sd v) Z = 3 * k * r + 3 * r / 2⟩ :=
      intermediate_value_Icc hm.1 (hcont.mono (Icc_subset_Icc_right hm.2))
        (show 3 * (k : ℝ) * r + 3 * r / 2 ∈ Icc (infDist (Δ.side sd 0) Z)
            (infDist (Δ.side sd (Δ.mid sd)) Z) by
          refine ⟨by linarith [h.corner_near sd], ?_⟩
          have h2 := infDist_le_infDist_add_dist (s := Z) (x := Δ.centre τ₀)
            (y := Δ.side sd (Δ.mid sd))
          have h3 := h.dist_mid sd
          rw [dist_comm] at h2
          linarith [hout τ₀ hτ₀])
    rcases hcov sd v ⟨hv.1, hv.2.trans hm.2⟩ with ⟨g, τ, hg⟩ | hz
    · by_cases hτ : τ ∈ P k
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        have h2 := infDist_le_infDist_add_dist (s := Z) (x := Δ.side sd v) (y := g • Δ.centre τ)
        rw [hinv] at h2
        linarith
      · have h2 := infDist_le_infDist_add_dist (s := Z) (x := g • Δ.centre τ) (y := Δ.side sd v)
        rw [hinv, dist_comm] at h2
        linarith [hout τ hτ]
    · linarith
  have hcard : ∀ k, min k (Nat.card T) ≤ (P k).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : P k = Finset.univ
      · have : P (k + 1) = Finset.univ := by
          refine Finset.eq_univ_iff_forall.2 fun τ => ?_
          have hτ : τ ∈ P k := hk ▸ Finset.mem_univ τ
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          push_cast
          linarith
        rw [this, Finset.card_univ, Nat.card_eq_fintype_card]
        exact min_le_right _ _
      · have := Finset.card_lt_card (grow k hk)
        omega
  have hall : P (Nat.card T) = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by
      simpa [Nat.card_eq_fintype_card] using hcard (Nat.card T)))
  have hbound : r ≤ (3 * Nat.card T + 1) * r :=
    le_mul_of_one_le_left hr0 (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.card T)])
  rcases hcov s u hu with ⟨g, τ, hg⟩ | hz
  · have hτ : τ ∈ P (Nat.card T) := hall ▸ Finset.mem_univ τ
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    have h2 := infDist_le_infDist_add_dist (s := Z) (x := Δ.side s u) (y := g • Δ.centre τ)
    rw [hinv] at h2
    linarith
  · linarith

end TriangleComplex

variable {G X} in
/-- For given constants and a bound `N` on the number of triangles there is one distance within
which of `Z` all sides of all thin complexes lie. -/
theorem exists_position_bound [IsIsometricSMul G X] (Z : Set X) {ε δ C A : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hA : 0 ≤ A) (N : ℕ) :
    ∃ B : ℝ, ∀ (T : Type) [Finite T], Nat.card T ≤ N → ∀ Δ : TriangleComplex G X T,
      Δ.IsThin Z ε δ C A → ∀ s, ∀ u ∈ Icc 0 (Δ.len s), infDist (Δ.side s u) Z ≤ B := by
  have hq : exp (-(ε / 4)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hden : 0 < 1 - exp (-(ε / 4)) := by linarith
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧
      2 * (3 * N : ℝ) * C * exp (-R) / (1 - exp (-(ε / 4))) ≤ ε / 4 := by
    obtain ⟨R, hR⟩ := ((tendsto_exp_neg_atTop_nhds_zero.const_mul
      (2 * (3 * N : ℝ) * C / (1 - exp (-(ε / 4))))).eventually_le_const
        (show (2 * (3 * N : ℝ) * C / (1 - exp (-(ε / 4)))) * 0 < ε / 4 by linarith)).and
      (Filter.eventually_ge_atTop (0 : ℝ)) |>.exists
    exact ⟨R, hR.2, by rw [mul_div_right_comm]; exact hR.1⟩
  refine ⟨(3 * N + 1) * (R + δ + ε / 4 + A), fun T _ hT Δ h s u hu => ?_⟩
  have hT' : (Nat.card T : ℝ) ≤ N := Nat.cast_le.2 hT
  refine (h.infDist_side_le hε hδ hC hA hR0 (le_trans ?_ hR) s hu).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat]
  refine div_le_div_of_nonneg_right ?_ hden.le
  rw [mul_comm (Nat.card T : ℝ) 3]
  gcongr

end LowDimensionalTopology.Lerf
