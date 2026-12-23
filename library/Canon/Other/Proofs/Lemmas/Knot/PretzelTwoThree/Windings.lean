import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.LevelLoop
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Logic.Relation

/-!
# Windings on a level

A loop that is a graph `u = g (w)` winding `K` times along the inner circle is known by the
intervals between sides in which it passes the two angles of the sides. Graphs of one class are
moved into each other linearly. A monotone graph is also a graph over `u`, so a shear round the
inner circle moves it to a monotone graph whose class has changed by multiples of `K`.

## Main definitions

* `Canon.PretzelTwoThree.graphLoop`
* `Canon.PretzelTwoThree.IsGraph`
* `Canon.PretzelTwoThree.IsWinding`
* `Canon.PretzelTwoThree.LevelMoves`

## Main results

* `Canon.PretzelTwoThree.levelMove_graph`
* `Canon.PretzelTwoThree.levelMoves_aroundShear`
* `Canon.PretzelTwoThree.exists_isWinding`
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-- A finite chain of moves that stay on `J`. -/
def LevelMoves (J : Set ℝ) : (ℝ → ℝ × ℝ) → (ℝ → ℝ × ℝ) → Prop :=
  Relation.ReflTransGen (LevelMove J)

variable {J : Set ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}

theorem LevelMoves.map {b₀ b₁ : ℝ → ℝ × ℝ} (h : LevelMoves J b₀ b₁) (hΦ : IsSideShear Φ) :
    LevelMoves J (fun t => Φ (b₀ t)) fun t => Φ (b₁ t) :=
  by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (e.map hΦ)

theorem LevelMoves.trans {b₀ b₁ b₂ : ℝ → ℝ × ℝ} (h : LevelMoves J b₀ b₁)
    (h' : LevelMoves J b₁ b₂) : LevelMoves J b₀ b₂ :=
  Relation.ReflTransGen.trans h h'

theorem LevelMove.moves {b₀ b₁ : ℝ → ℝ × ℝ} (h : LevelMove J b₀ b₁) : LevelMoves J b₀ b₁ :=
  Relation.ReflTransGen.single h

lemma LevelMoves.eqOn {b₀ b₁ : ℝ → ℝ × ℝ} (h : LevelMoves J b₀ b₁) : EqOn b₁ b₀ J := by
  induction h with
  | refl => exact eqOn_refl _ _
  | tail _ h ih => exact h.eqOn.trans ih

/-- A convex combination of two numbers on one side of a third is not the third. -/
lemma convex_comb_ne {x y z s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : x ≠ z) (hy : y ≠ z)
    (h : x < z ↔ y < z) : (1 - s) * x + s * y ≠ z := by
  intro e
  rcases hs.2.lt_or_eq with hs1 | rfl
  · rcases hx.lt_or_gt with hlt | hgt
    · nlinarith [mul_le_mul_of_nonneg_left (h.1 hlt).le hs.1,
        mul_lt_mul_of_pos_left hlt (sub_pos.2 hs1)]
    · have hy' : z ≤ y := not_lt.1 fun h' => absurd (h.2 h') hgt.not_gt
      nlinarith [mul_le_mul_of_nonneg_left hy' hs.1,
        mul_lt_mul_of_pos_left hgt (sub_pos.2 hs1)]
  · exact hy (by linarith)

/-- The loop that is the graph of `g` over the angle around the inner circle. -/
def graphLoop (g : ℝ → ℝ) (t : ℝ) : ℝ × ℝ := (g t, t)

/-- A graph that winds `K` times and passes the two angles of the sides in the intervals with
the numbers `a` and `b`. -/
structure IsGraph (K a b : ℤ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  add_one : ∀ t, g (t + 1) = g t + K
  quarter : g (1 / 4) ∈ Ioo (3 / 4 + (a : ℝ)) (7 / 4 + a)
  threeQuarters : g (3 / 4) ∈ Ioo (1 / 4 + (b : ℝ)) (5 / 4 + b)

variable {K a b : ℤ} {g g' : ℝ → ℝ}

lemma IsGraph.add_int (h : IsGraph K a b g) (t : ℝ) (j : ℤ) : g (t + j) = g t + j * K := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h.add_one, ih]
    ring
  | pred i ih =>
    push_cast at ih ⊢
    have := h.add_one (t + (-(i : ℝ) - 1))
    rw [show t + (-(i : ℝ) - 1) + 1 = t + -(i : ℝ) by ring, ih] at this
    linarith

/-- An angle of a side is in none of the intervals between them. -/
lemma int_add_ne_of_mem {c x : ℝ} {m k : ℤ} (hx : x ∈ Ioo (c + m) (c + m + 1)) : c + k ≠ x :=
  fun e => by
  have h1 : m < k := by exact_mod_cast (show (m : ℝ) < k by linarith [hx.1])
  have h2 : k < m + 1 := by exact_mod_cast (show (k : ℝ) < m + 1 by linarith [hx.2])
  omega

lemma int_add_lt_iff_of_mem {c x : ℝ} {m k : ℤ} (hx : x ∈ Ioo (c + m) (c + m + 1)) :
    c + k < x ↔ k ≤ m := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : k < m + 1 := by exact_mod_cast (show (k : ℝ) < m + 1 by linarith [hx.2])
    omega
  · have : (k : ℝ) ≤ m := by exact_mod_cast h
    linarith [hx.1]

/-- Two numbers of one interval between angles of a side compare with those angles alike. -/
lemma mul_lt_mul_iff_of_mem {r c x z : ℝ} {m k : ℤ} (hx : x ∈ Ioo (c + m) (c + m + 1))
    (hz : z ∈ Ioo (c + m) (c + m + 1)) : r * (c + k) < r * x ↔ r * (c + k) < r * z := by
  rcases lt_trichotomy r 0 with h | h | h
  · simp only [mul_lt_mul_left_of_neg h]
    rw [← not_le, ← not_le, (int_add_ne_of_mem hx).le_iff_lt, (int_add_ne_of_mem hz).le_iff_lt,
      int_add_lt_iff_of_mem hx, int_add_lt_iff_of_mem hz]
  · simp [h]
  · rw [mul_lt_mul_iff_right₀ h, mul_lt_mul_iff_right₀ h, int_add_lt_iff_of_mem hx,
      int_add_lt_iff_of_mem hz]

lemma IsGraph.mem_quarter (h : IsGraph K a b g) :
    g (1 / 4) ∈ Ioo (3 / 4 + (a : ℝ)) (3 / 4 + (a : ℝ) + 1) :=
  ⟨h.quarter.1, by linarith [h.quarter.2]⟩

lemma IsGraph.mem_threeQuarters (h : IsGraph K a b g) :
    g (3 / 4) ∈ Ioo (1 / 4 + (b : ℝ)) (1 / 4 + (b : ℝ) + 1) :=
  ⟨h.threeQuarters.1, by linarith [h.threeQuarters.2]⟩

/-- A graph of a class is a loop. -/
theorem IsGraph.isLevelLoop (h : IsGraph K a b g) : IsLevelLoop (graphLoop g) where
  smooth := h.smooth.prodMk contDiff_id
  periodic := ⟨K, 1, fun t => by simp [graphLoop, h.add_one]⟩
  injective s t := fun ⟨k, l, e⟩ => ⟨-l, by
    have := congrArg Prod.snd e
    simp [graphLoop] at this
    push_cast
    linarith⟩
  moving t e := by
    have : HasDerivAt (graphLoop g) (deriv g t, 1) t :=
      ((h.smooth.differentiable (by simp)) t).hasDerivAt.prodMk (hasDerivAt_id' t)
    rw [this.deriv] at e
    simpa using congrArg Prod.snd e
  free t k l := by
    constructor <;> intro e <;> simp only [graphLoop, Prod.mk.injEq] at e
    · rw [e.2, h.add_int] at e
      refine int_add_ne_of_mem (k := k - l * K) h.mem_quarter ?_
      push_cast
      linarith [e.1]
    · rw [e.2, h.add_int] at e
      refine int_add_ne_of_mem (k := k - l * K) h.mem_threeQuarters ?_
      push_cast
      linarith [e.1]

/-- Graphs of one class are moved into each other. -/
theorem levelMove_graph (h : IsGraph K a b g) (h' : IsGraph K a b g') (hJ : EqOn g g' J) :
    LevelMove J (graphLoop g) (graphLoop g') := by
  refine ⟨fun x => ((1 - x.1) * g x.2 + x.1 * g' x.2, x.2),
    (((contDiff_const.sub contDiff_fst).mul (h.smooth.comp contDiff_snd)).add
      (contDiff_fst.mul (h'.smooth.comp contDiff_snd))).prodMk contDiff_snd, fun s hs => ?_,
    fun s _ t ht => by simp [hJ ht, ← add_mul], fun t => by simp [graphLoop],
    fun t => by simp [graphLoop]⟩
  have hc : IsGraph K a b fun t => (1 - s) * g t + s * g' t :=
    { smooth := (contDiff_const.mul h.smooth).add (contDiff_const.mul h'.smooth)
      add_one := fun t => by simp only [h.add_one, h'.add_one]; ring
      quarter := convex_Ioo _ _ h.quarter h'.quarter (sub_nonneg.2 hs.2) hs.1 (by ring)
      threeQuarters := convex_Ioo _ _ h.threeQuarters h'.threeQuarters (sub_nonneg.2 hs.2) hs.1
        (by ring) }
  exact hc.isLevelLoop

/-- A graph that turns one way. -/
structure IsWinding (K a b : ℤ) (g : ℝ → ℝ) : Prop extends IsGraph K a b g where
  turning : ∀ t, 0 < (K : ℝ) * deriv g t

lemma IsWinding.ne_zero (h : IsWinding K a b g) : (K : ℝ) ≠ 0 := fun e => by
  simpa [e] using h.turning 0

lemma IsWinding.strictMono (h : IsWinding K a b g) : StrictMono fun t => (K : ℝ) * g t :=
  strictMono_of_deriv_pos fun t => by
    rw [deriv_const_mul _ ((h.smooth.differentiable (by simp)) t)]
    exact h.turning t

/-- A monotone graph has a smooth inverse. -/
lemma IsWinding.exists_inverse (h : IsWinding K a b g) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, f (g t) = t) ∧ (∀ u, g (f u) = u) ∧
      (∀ u, f (u + K) = f u + 1) ∧ ∀ u, 0 < (K : ℝ) * deriv f u := by
  have hK := h.ne_zero
  have hK2 : 0 < (K : ℝ) * K := mul_self_pos.2 hK
  have hd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    ((h.smooth.differentiable (by simp)) t).hasDerivAt
  have hc : Continuous fun t => (K : ℝ) * g t := continuous_const.mul h.smooth.continuous
  have hsurj : Surjective fun t => (K : ℝ) * g t := fun y => by
    obtain ⟨j, hj⟩ := exists_int_gt ((y - K * g 0) / (K * K))
    obtain ⟨i, hi⟩ := exists_int_lt ((y - K * g 0) / (K * K))
    rw [div_lt_iff₀ hK2] at hj
    rw [lt_div_iff₀ hK2] at hi
    refine mem_range_of_exists_le_of_exists_ge hc ⟨i, ?_⟩ ⟨j, ?_⟩
    · show (K : ℝ) * g i ≤ y
      rw [← zero_add (i : ℝ), h.add_int]
      linarith
    · show y ≤ (K : ℝ) * g j
      rw [← zero_add (j : ℝ), h.add_int]
      linarith
  let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective _ h.strictMono hsurj).toHomeomorph
  have he : ∀ t, e t = K * g t := fun t => rfl
  have hG : ContDiff ℝ ∞ e := contDiff_const.mul h.smooth
  have hinv : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (fun x => (h.turning x).ne')
    (fun x => ((hd x).const_mul (K : ℝ))) hG
  refine ⟨fun u => e.symm (K * u), hinv.comp (contDiff_const.mul contDiff_id),
    fun t => by simp only [← he, e.symm_apply_apply], fun u => ?_, fun u => ?_, fun u => ?_⟩
  · have := he (e.symm (K * u))
    rw [e.apply_symm_apply] at this
    exact (mul_left_cancel₀ hK this).symm
  · refine e.injective ?_
    simp only [e.apply_symm_apply]
    rw [he, h.add_one, mul_add (K : ℝ) (g _), ← he, e.apply_symm_apply, mul_add]
  · set f := fun u => e.symm (K * u) with hf
    have hfd : HasDerivAt f (deriv f u) u :=
      (((hinv.comp (contDiff_const.mul contDiff_id)).differentiable (by simp)) u).hasDerivAt
    have hgf : (fun u => g (f u)) = id := funext fun u => by
      have := he (e.symm (K * u))
      rw [e.apply_symm_apply] at this
      exact (mul_left_cancel₀ hK this).symm
    have h1 := ((hd (f u)).comp u hfd).congr_of_eventuallyEq
      (f₁ := id) (.of_forall fun v => (congrFun hgf v).symm)
    have hu := h1.unique (hasDerivAt_id u)
    have ht := h.turning (f u)
    nlinarith [mul_pos ht ht, hu, hK2]

/-- Reparametrisations of a loop that agree on `J` are moved into each other. -/
theorem levelMove_reparam {c : ℝ → ℝ × ℝ} (hc : IsLevelLoop c) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hφ1 : ∀ t, φ (t + 1) = φ t + 1)
    (hψ1 : ∀ t, ψ (t + 1) = ψ t + 1) (hφ' : ∀ t, 0 < deriv φ t) (hψ' : ∀ t, 0 < deriv ψ t)
    (hJ : EqOn φ ψ J) : LevelMove J (fun t => c (φ t)) fun t => c (ψ t) := by
  set χ : ℝ × ℝ → ℝ := fun x => (1 - x.1) * φ x.2 + x.1 * ψ x.2
  refine ⟨fun x => c (χ x), hc.smooth.comp
    (((contDiff_const.sub contDiff_fst).mul (hφ.comp contDiff_snd)).add
      (contDiff_fst.mul (hψ.comp contDiff_snd))), fun s hs => ?_,
    fun s _ t ht => by simp [χ, hJ ht, ← add_mul], fun t => by simp [χ], fun t => by simp [χ]⟩
  have hd : ∀ t, HasDerivAt (fun t => χ (s, t)) ((1 - s) * deriv φ t + s * deriv ψ t) t :=
    fun t => (((hφ.differentiable (by simp)) t).hasDerivAt.const_mul (1 - s)).add
      ((((hψ.differentiable (by simp)) t)).hasDerivAt.const_mul s)
  have hp : ∀ t, 0 < (1 - s) * deriv φ t + s * deriv ψ t := fun t => by
    rcases hs.2.lt_or_eq with h1 | rfl
    · nlinarith [mul_pos (sub_pos.2 h1) (hφ' t), mul_nonneg hs.1 (hψ' t).le]
    · simpa using hψ' t
  have hm : StrictMono fun t => χ (s, t) := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]; exact hp t
  have hper : ∀ t, χ (s, t + 1) = χ (s, t) + 1 := fun t => by simp only [χ, hφ1, hψ1]; ring
  have hint : ∀ (t : ℝ) (j : ℤ), χ (s, t + j) = χ (s, t) + j := fun t j => by
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih =>
      push_cast at ih ⊢
      rw [← add_assoc, hper, ih]; ring
    | pred i ih =>
      push_cast at ih ⊢
      have := hper (t + (-(i : ℝ) - 1))
      rw [show t + (-(i : ℝ) - 1) + 1 = t + -(i : ℝ) by ring, ih] at this
      linarith
  refine
    { smooth := hc.smooth.comp (show ContDiff ℝ ∞ fun t => (1 - s) * φ t + s * ψ t from
        (contDiff_const.mul hφ).add (contDiff_const.mul hψ))
      periodic := by
        obtain ⟨k, l, e⟩ := hc.periodic
        exact ⟨k, l, fun t => by show c _ = c _ + _; rw [hper, e]⟩
      injective := fun x y e => by
        obtain ⟨m, hm'⟩ := hc.injective _ _ e
        exact ⟨m, hm.injective (by show χ (s, y) = χ (s, x + m); rw [hint, hm'])⟩
      moving := fun t e => ?_
      free := fun t => hc.free _ }
  have := ((hc.smooth.differentiable (by simp)) (χ (s, t))).hasDerivAt.scomp t (hd t)
  rw [show deriv (fun t => c (χ (s, t))) t = _ from this.deriv, smul_eq_zero] at e
  exact e.elim (hp t).ne' (hc.moving _)

/-- A shear round the inner circle moves a monotone graph to a monotone graph whose first number
has changed by a multiple of the winding, translated. -/
theorem levelMoves_aroundShear {e a' : ℤ} (h : IsWinding K a b g) (h' : IsWinding K a' b g')
    (ha : a' = a - e * K) (hJ : ∀ t ∈ J, g' (t + e) = g t ∧ longBump (g t) = 1) :
    LevelMoves J (fun t => aroundShear e (graphLoop g t)) fun t => graphLoop g' (t + e) := by
  obtain ⟨f, hf, hfg, hgf, hfK, hf'⟩ := h'.exists_inverse
  have hd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    ((h.smooth.differentiable (by simp)) t).hasDerivAt
  have hlt : ∀ x y, x < y ↔ (K : ℝ) * g x < K * g y := fun x y => h.strictMono.lt_iff_lt.symm
  have hflt : ∀ u y, f u < y ↔ (K : ℝ) * u < K * g' y := fun u y => by
    conv_rhs => rw [← hgf u]
    exact h'.strictMono.lt_iff_lt.symm
  have hfne : ∀ u y, f u = y ↔ u = g' y :=
    fun u y => ⟨fun e => e ▸ (hgf u).symm, fun e => e ▸ hfg y⟩
  set φ : ℝ → ℝ := fun t => f (g t)
  have hφ : ContDiff ℝ ∞ φ := hf.comp h.smooth
  have hφJ : ∀ t ∈ J, φ t = t + e := fun t ht => by
    show f (g t) = _
    rw [← (hJ t ht).1, hfg]
  have m1 : LevelMove J (fun t => aroundShear e (graphLoop g t)) fun t => graphLoop g' (φ t) := by
    refine ⟨fun x => (g x.2, (1 - x.1) * (x.2 + e * longBump (g x.2)) + x.1 * φ x.2),
      (h.smooth.comp contDiff_snd).prodMk (((contDiff_const.sub contDiff_fst).mul
        (contDiff_snd.add (contDiff_const.mul
          (contDiff_longBump.comp (h.smooth.comp contDiff_snd))))).add
        (contDiff_fst.mul (hφ.comp contDiff_snd))), fun s hs => ?_,
      fun s _ t ht => Prod.ext rfl (by simp [hφJ t ht, (hJ t ht).2, ← add_mul]),
      fun t => by simp [aroundShear, graphLoop], fun t => by simp [graphLoop, φ, hgf]⟩
    refine
      { smooth := h.smooth.prodMk (show ContDiff ℝ ∞ fun t =>
            (1 - s) * (t + e * longBump (g t)) + s * φ t from (contDiff_const.mul (contDiff_id.add
          (contDiff_const.mul (contDiff_longBump.comp h.smooth)))).add (contDiff_const.mul hφ))
        periodic := ⟨K, 1, fun t => by
          simp [φ, h.add_one, longBump_add_int, hfK]; ring⟩
        injective := fun x y ⟨k, l, hkl⟩ => ?_
        moving := fun t hz => ?_
        free := fun t k l => ⟨fun hp => ?_, fun hq => ?_⟩ }
    · simp only [Prod.mk_add_mk, Prod.mk.injEq] at hkl
      obtain ⟨hk, hl⟩ := hkl
      rw [hk, longBump_add_int] at hl
      have hl' : (1 - s) * (x - y) + s * (φ x - φ y) = l := by linear_combination hl
      have hj : ∀ j : ℤ, ((x - y < j ↔ φ x - φ y < j) ∧ (x - y = j ↔ φ x - φ y = j)) := fun j => by
        have e1 : ((x - y < j) ↔ (K : ℝ) * k < K * (j * K)) := by
          rw [sub_lt_iff_lt_add', hlt, h.add_int, hk, mul_add, mul_add, add_lt_add_iff_left]
        have e2 : (φ x - φ y < j) ↔ (K : ℝ) * k < K * (j * K) := by
          rw [sub_lt_iff_lt_add', hflt, h'.add_int, show g' (φ y) = g y from hgf _, hk, mul_add,
            mul_add, add_lt_add_iff_left]
        have e3 : (x - y = j) ↔ (k : ℝ) = j * K := by
          rw [sub_eq_iff_eq_add', ← h.strictMono.injective.eq_iff,
            mul_right_inj' h.ne_zero, h.add_int, hk, add_right_inj]
        have e4 : (φ x - φ y = j) ↔ (k : ℝ) = j * K := by
          rw [sub_eq_iff_eq_add', hfne, h'.add_int, show g' (φ y) = g y from hgf _, hk,
            add_right_inj]
        exact ⟨e1.trans e2.symm, e3.trans e4.symm⟩
      by_cases hz : x - y = l
      · exact ⟨-l, by push_cast; linarith⟩
      · exact absurd hl' (convex_comb_ne hs hz (fun e => hz ((hj l).2.2 e)) (hj l).1)
    · have hp : HasDerivAt (fun t => (g t, (1 - s) * (t + e * longBump (g t)) + s * φ t))
          (deriv g t, deriv (fun t => (1 - s) * (t + e * longBump (g t)) + s * φ t) t) t :=
        (hd t).prodMk (((contDiff_const.mul (contDiff_id.add (contDiff_const.mul
          (contDiff_longBump.comp h.smooth)))).add (contDiff_const.mul hφ)).differentiable
            (by simp) t).hasDerivAt
      rw [hp.deriv, Prod.mk_eq_zero] at hz
      simpa [hz.1] using h.turning t
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨hk, hl⟩ := hp
      rw [hk, longBump_add_int, longBump_three_quarters, mul_one] at hl
      have hm : (3 / 4 : ℝ) + k = g t := hk.symm
      have A : g (1 / 4 + ((l - e : ℤ) : ℝ)) ∈ Ioo ((3 / 4 : ℝ) + ((a + (l - e) * K : ℤ) : ℝ))
          ((3 / 4 : ℝ) + ((a + (l - e) * K : ℤ) : ℝ) + 1) := by
        rw [h.add_int]
        push_cast
        exact ⟨by linarith [h.mem_quarter.1], by linarith [h.mem_quarter.2]⟩
      have B : g' (1 / 4 + (l : ℝ)) ∈ Ioo ((3 / 4 : ℝ) + ((a + (l - e) * K : ℤ) : ℝ))
          ((3 / 4 : ℝ) + ((a + (l - e) * K : ℤ) : ℝ) + 1) := by
        rw [h'.add_int]
        have hq := h'.mem_quarter
        rw [ha] at hq
        push_cast at hq ⊢
        exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
      refine convex_comb_ne hs (fun hh => int_add_ne_of_mem A (k := k) ?_)
        (fun hh => int_add_ne_of_mem B (k := k) (hm.trans ((hfne _ _).1 hh))) ?_ hl
      · rw [hm, show t = 1 / 4 + ((l - e : ℤ) : ℝ) by push_cast; linarith]
      · rw [hflt, ← hm, ← mul_lt_mul_iff_of_mem A B, hm, ← hlt]
        push_cast
        constructor <;> intro <;> linarith
    · simp only [Prod.mk.injEq] at hq
      obtain ⟨hk, hl⟩ := hq
      rw [hk, longBump_add_int, longBump_quarter, mul_zero, add_zero] at hl
      have hm : (1 / 4 : ℝ) + k = g t := hk.symm
      have A : g (3 / 4 + (l : ℝ)) ∈ Ioo ((1 / 4 : ℝ) + ((b + l * K : ℤ) : ℝ))
          ((1 / 4 : ℝ) + ((b + l * K : ℤ) : ℝ) + 1) := by
        rw [h.add_int]
        push_cast
        exact ⟨by linarith [h.mem_threeQuarters.1], by linarith [h.mem_threeQuarters.2]⟩
      have B : g' (3 / 4 + (l : ℝ)) ∈ Ioo ((1 / 4 : ℝ) + ((b + l * K : ℤ) : ℝ))
          ((1 / 4 : ℝ) + ((b + l * K : ℤ) : ℝ) + 1) := by
        rw [h'.add_int]
        push_cast
        exact ⟨by linarith [h'.mem_threeQuarters.1], by linarith [h'.mem_threeQuarters.2]⟩
      refine convex_comb_ne hs (fun hh => int_add_ne_of_mem A (k := k) (by rw [hm, hh]))
        (fun hh => int_add_ne_of_mem B (k := k) (hm.trans ((hfne _ _).1 hh))) ?_ hl
      rw [hflt, ← hm, ← mul_lt_mul_iff_of_mem A B, hm, ← hlt]
  refine Relation.ReflTransGen.head m1 (.single ?_)
  refine levelMove_reparam h'.toIsGraph.isLevelLoop hφ (contDiff_id.add contDiff_const)
    (fun t => by simp [φ, h.add_one, hfK]) (fun t => add_right_comm _ _ _) (fun t => ?_)
    (fun t => by simp) fun t ht => hφJ t ht
  have hc : HasDerivAt φ _ t := ((hf.differentiable (by simp)) (g t)).hasDerivAt.comp t (hd t)
  rw [hc.deriv]
  nlinarith [mul_pos (hf' (g t)) (h.turning t), mul_self_pos.2 h.ne_zero]

/-- There is a monotone graph through given points that is affine with a given slope near the
angle of the moving side. -/
theorem exists_isWinding {K a b : ℤ} {x₀ y₀ ε : ℝ}
    (hx : x₀ ∈ Ioo (3 / 4 + (a : ℝ)) (7 / 4 + a)) (hy : y₀ ∈ Ioo (1 / 4 + (b : ℝ)) (5 / 4 + b))
    (hε : 0 < (K : ℝ) * ε) (h1 : (K : ℝ) * ε / 2 ≤ K * (y₀ - x₀))
    (h2 : (K : ℝ) * ε / 2 ≤ K * (K - (y₀ - x₀))) :
    ∃ g, IsWinding K a b g ∧ g (1 / 4) = x₀ ∧
      ∀ l : ℤ, ∀ t ∈ Icc (1 / 10 : ℝ) (2 / 5),
        g (t + l) = x₀ + ε * (t - 1 / 4) + l * K := by
  set A := y₀ - x₀ - ε / 2
  set B := (K : ℝ) - (y₀ - x₀) - ε / 2
  set g : ℝ → ℝ := fun t =>
    x₀ + ε * (t - 1 / 4) + A * stair (45 / 100) (65 / 100) t +
      B * (stair (85 / 100) (95 / 100) t + 1) - B
  have hs1 : ContDiff ℝ ∞ (stair (45 / 100) (65 / 100)) :=
    contDiff_stair (by norm_num) (by norm_num) (by norm_num)
  have hs2 : ContDiff ℝ ∞ (stair (85 / 100) (95 / 100)) :=
    contDiff_stair (by norm_num) (by norm_num) (by norm_num)
  have v : ∀ t ∈ Icc (1 / 10 : ℝ) (2 / 5), g t = x₀ + ε * (t - 1 / 4) := fun t ht => by
    simp only [g]
    rw [stair_of_mem (by norm_num) (by norm_num) (by norm_num)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      stair_of_mem (by norm_num) (by norm_num) (by norm_num)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      step_of_le (by norm_num) (by linarith [ht.2]), step_of_le (by norm_num) (by linarith [ht.2])]
    ring
  have vy : g (3 / 4) = y₀ := by
    simp only [g]
    rw [stair_of_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      stair_of_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      step_of_ge (by norm_num) (by norm_num), step_of_le (by norm_num) (by norm_num)]
    simp only [A]
    ring
  have hadd : ∀ t, g (t + 1) = g t + K := fun t => by
    have e : ∀ p q, stair p q (t + 1) = stair p q t + 1 := fun p q => by
      simpa using stair_add_int p q t 1
    simp only [g, e, A, B]
    ring
  have hg : ContDiff ℝ ∞ g := (((contDiff_const.add (contDiff_const.mul
    (contDiff_id.sub contDiff_const))).add (contDiff_const.mul hs1)).add
      (contDiff_const.mul (hs2.add contDiff_const))).sub contDiff_const
  refine ⟨g, ⟨⟨hg, hadd, ?_, vy ▸ hy⟩, fun t => ?_⟩, by rw [v _ (by norm_num)]; ring,
    fun l t ht => ?_⟩
  · rw [v _ (by norm_num), sub_self, mul_zero, add_zero]
    exact hx
  · have d : HasDerivAt g (ε + A * deriv (stair (45 / 100) (65 / 100)) t +
        B * deriv (stair (85 / 100) (95 / 100)) t) t :=
      ((((((hasDerivAt_id t).sub_const (1 / 4)).const_mul ε).const_add x₀).congr_deriv
        (by simp)).add ((hs1.differentiable (by simp) t).hasDerivAt.const_mul A)).add
        (((hs2.differentiable (by simp) t).hasDerivAt.add_const 1).const_mul B) |>.sub_const B
    rw [d.deriv]
    have n1 := (monotone_stair (a := 45 / 100) (b := 65 / 100) (by norm_num)).deriv_nonneg (x := t)
    have n2 := (monotone_stair (a := 85 / 100) (b := 95 / 100) (by norm_num)).deriv_nonneg (x := t)
    have hA : 0 ≤ (K : ℝ) * A := by simp only [A]; linarith
    have hB : 0 ≤ (K : ℝ) * B := by simp only [B]; linarith
    linarith [mul_nonneg hA n1, mul_nonneg hB n2]
  · have hG : IsGraph K a b g := ⟨hg, hadd, by rw [v _ (by norm_num), sub_self, mul_zero, add_zero]; exact hx,
      vy ▸ hy⟩
    rw [hG.add_int, v t ht]

end Canon.PretzelTwoThree

end
