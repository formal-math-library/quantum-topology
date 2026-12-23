import Canon.Lemmas.Subfactor.ADE.EpsilonConnection
import Canon.Lemmas.Subfactor.ADE.LadderSum
import Canon.Lemmas.Subfactor.Connection.Flat
import Mathlib.Algebra.BigOperators.Field

/-!
# The flat field of a cap-free rotation eigenfunction

Let `α` be the connection of a scalar `ε` on a graph `K`. The vertical edges of the product of
`k` copies of `α ᾱ` are the walks of length `2 k`, and its cells are products of cells of the
graph. A function `g` on the closed walks of length `2 k` that is killed by the caps and is an
eigenfunction of the rotation, with the eigenvalue `η` for which `η ε ^ (2 k + 2) = -1`, gives a
flat field from the identity connection to this product
(`Subfactor.StringGraph.EpsilonData.field_mem_flat`), by the pull-through of
`Subfactor.CupInsertion.ladder_eq`.

## Main definitions

* `Subfactor.StringGraph.EpsilonData.power`: the product of `k` copies of `α ᾱ`.
* `Subfactor.StringGraph.EpsilonData.vertices`: the vertices of a vertical edge.
* `Subfactor.StringGraph.EpsilonData.field`: the field.
-/

open Finset

namespace Subfactor

namespace StringGraph

namespace EpsilonData

variable {K : StringGraph} (d : EpsilonData K)

/-- The product of `k` copies of `α ᾱ`, after the identity connection. -/
@[reducible] noncomputable def power : ℕ → Connection K K
  | 0 => Connection.one K
  | k + 1 => (power k).comp (d.conn.comp d.conn.dual)

/-- A tuple with two entries appended. -/
def snocTwo {V : Type} {m : ℕ} (f : Fin (m + 1) → V) (a b : V) : Fin (m + 3) → V :=
  Fin.snoc (α := fun _ => V) (Fin.snoc (α := fun _ => V) f a) b

/-- The first entry of a tuple with two entries appended. -/
theorem snocTwo_zero {V : Type} {m : ℕ} (f : Fin (m + 1) → V) (a b : V) :
    snocTwo f a b 0 = f 0 := by
  rw [snocTwo, show (0 : Fin (m + 3)) = Fin.castSucc (Fin.castSucc 0) from rfl, Fin.snoc_castSucc,
    Fin.snoc_castSucc]

/-- The last entry of a tuple with two entries appended. -/
theorem snocTwo_last {V : Type} {m : ℕ} (f : Fin (m + 1) → V) (a b : V) :
    snocTwo f a b (Fin.last (m + 2)) = b :=
  Fin.snoc_last (α := fun _ => V) _ _

omit d in
/-- A walk with two steps appended is a walk. -/
theorem adj_snocTwo {m : ℕ} {f : Fin (m + 1) → K.V} {a b : K.V}
    (hf : ∀ i : Fin m, K.adj (f i.castSucc) (f i.succ)) (ha : K.adj (f (Fin.last m)) a)
    (hb : K.adj a b) (i : Fin (m + 2)) :
    K.adj (snocTwo f a b i.castSucc) (snocTwo f a b i.succ) := by
  rw [snocTwo, Fin.snoc_castSucc]
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
    exact hb
  | cast i =>
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_castSucc (α := fun _ => K.V), Fin.snoc_last]
      exact ha
    | cast i =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hf i

omit d in
/-- A product over the steps of two walks with two steps appended. -/
theorem prod_snocTwo {A V : Type} [CommMonoid A] {m : ℕ} (F : V → V → V → V → A)
    (f f' : Fin (m + 1) → V) (a b a' b' : V) :
    ∏ i : Fin (m + 2), F (snocTwo f a b i.castSucc) (snocTwo f a b i.succ)
        (snocTwo f' a' b' i.castSucc) (snocTwo f' a' b' i.succ) =
      (∏ i : Fin m, F (f i.castSucc) (f i.succ) (f' i.castSucc) (f' i.succ)) *
        (F (f (Fin.last m)) a (f' (Fin.last m)) a' * F a b a' b') := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [snocTwo, Fin.succ_last, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    mul_assoc]

/-- The vertices of a vertical edge of the product. -/
noncomputable def vertices : ∀ k : ℕ, (d.power k).E → (Fin (2 * k + 1) → K.V)
  | 0, v => fun _ => v
  | k + 1, p => snocTwo (vertices k p.1.1) p.1.2.1.1.1.2 p.1.2.1.2.1.1

/-- The first vertex is the upper end. -/
theorem vertices_zero : ∀ (k : ℕ) (p : (d.power k).E), d.vertices k p 0 = (d.power k).s p
  | 0, _ => rfl
  | k + 1, p => (snocTwo_zero _ _ _).trans (vertices_zero k p.1.1)

/-- The last vertex is the lower end. -/
theorem vertices_last : ∀ (k : ℕ) (p : (d.power k).E),
    d.vertices k p (Fin.last (2 * k)) = (d.power k).t p
  | 0, _ => rfl
  | _ + 1, _ => snocTwo_last _ _ _

/-- The vertices of a vertical edge form a walk. -/
theorem adj_vertices : ∀ (k : ℕ) (p : (d.power k).E) (i : Fin (2 * k)),
    K.adj (d.vertices k p i.castSucc) (d.vertices k p i.succ)
  | 0, _, i => i.elim0
  | k + 1, p, i => by
    refine adj_snocTwo (adj_vertices k p.1.1) ?_ ?_ i
    · rw [vertices_last, show (d.power k).t p.1.1 = p.1.2.1.1.1.1 from p.2]
      exact p.1.2.1.1.2
    · rw [show p.1.2.1.1.1.2 = p.1.2.1.2.1.2 from p.1.2.2]
      exact K.adj_symm p.1.2.1.2.2

/-- A vertical edge is determined by its vertices. -/
theorem vertices_injective : ∀ k : ℕ, Function.Injective (d.vertices k)
  | 0, _, _, h => congrFun h 0
  | k + 1, p, q, h => by
    have h' : snocTwo (d.vertices k p.1.1) p.1.2.1.1.1.2 p.1.2.1.2.1.1 =
        snocTwo (d.vertices k q.1.1) q.1.2.1.1.1.2 q.1.2.1.2.1.1 := h
    rw [snocTwo, snocTwo] at h'
    obtain ⟨h₁, hb⟩ := Fin.snoc_inj.mp h'
    obtain ⟨h₂, ha⟩ := Fin.snoc_inj.mp h₁
    have h₃ := vertices_injective k h₂
    have hp : (d.power k).t p.1.1 = p.1.2.1.1.1.1 := p.2
    have hq : (d.power k).t q.1.1 = q.1.2.1.1.1.1 := q.2
    have hp' : p.1.2.1.1.1.2 = p.1.2.1.2.1.2 := p.1.2.2
    have hq' : q.1.2.1.1.1.2 = q.1.2.1.2.1.2 := q.1.2.2
    refine Subtype.ext (Prod.ext h₃ (Subtype.ext (Prod.ext ?_ ?_)))
    · exact Subtype.ext (Prod.ext (hp.symm.trans ((congrArg (d.power k).t h₃).trans hq)) ha)
    · exact Subtype.ext (Prod.ext hb (hp'.symm.trans (ha.trans hq')))

/-- Every walk of length `2 k` is the walk of a vertical edge. -/
theorem exists_vertices_eq : ∀ (k : ℕ) (q : Fin (2 * k + 1) → K.V),
    (∀ i : Fin (2 * k), K.adj (q i.castSucc) (q i.succ)) → ∃ p, d.vertices k p = q
  | 0, q, _ => ⟨q 0, funext fun i => congrArg q (Subsingleton.elim (α := Fin 1) _ _)⟩
  | k + 1, q, hq => by
    obtain ⟨p₀, hp₀⟩ := exists_vertices_eq k
      (fun i => (q : Fin (2 * k + 3) → K.V) i.castSucc.castSucc) fun i => by
      have := hq (i.castSucc.castSucc : Fin (2 * k + 2))
      rwa [Fin.succ_castSucc, Fin.succ_castSucc] at this
    let q' : Fin (2 * k + 3) → K.V := q
    have h1 : K.adj (q' (Fin.last (2 * k)).castSucc.castSucc)
        (q' (Fin.last (2 * k + 1)).castSucc) := by
      have := hq ((Fin.last (2 * k)).castSucc : Fin (2 * k + 2))
      rwa [Fin.succ_castSucc, Fin.succ_last] at this
    have h2 : K.adj (q' (Fin.last (2 * k + 1)).castSucc) (q' (Fin.last (2 * k + 2))) := by
      have := hq (Fin.last (2 * k + 1) : Fin (2 * k + 2))
      rwa [Fin.succ_last] at this
    refine ⟨⟨(p₀, ⟨(⟨(_, _), h1⟩, ⟨(_, _), K.adj_symm h2⟩), rfl⟩),
      (d.vertices_last k p₀).symm.trans (congrFun hp₀ _)⟩, ?_⟩
    refine (congrArg (fun f => snocTwo f _ _) hp₀).trans ?_
    change Fin.snoc (α := fun _ => K.V) (Fin.snoc (α := fun _ => K.V)
      (Fin.init (Fin.init q')) (Fin.init q' (Fin.last (2 * k + 1)))) (q' (Fin.last (2 * k + 2))) = q'
    rw [Fin.snoc_init_self, Fin.snoc_init_self]

/-- A sum over the vertical edges of the product as a sum over walks. -/
theorem sum_vertices {A : Type*} [AddCommMonoid A] (k : ℕ)
    (F : (Fin (2 * k + 1) → K.V) → A) :
    ∑ p, F (d.vertices k p) =
      ∑ q, if ∀ i : Fin (2 * k), K.adj (q i.castSucc) (q i.succ) then F q else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => d.vertices k p)
    (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj_vertices k p⟩)
    (fun p _ q _ h => d.vertices_injective k h) (fun q hq => ?_) fun _ _ => rfl
  obtain ⟨p, hp⟩ := d.exists_vertices_eq k q (Finset.mem_filter.mp hq).2
  exact ⟨p, Finset.mem_univ _, hp⟩

/-- The cells of the product are products of cells of the graph. -/
theorem power_W : ∀ (k : ℕ) (p q : (d.power k).E), (d.power k).W p q =
    (if K.adj (d.vertices k p 0) (d.vertices k q 0) then 1 else 0) *
      ∏ i : Fin (2 * k), K.cell d.ε (d.vertices k p i.castSucc) (d.vertices k p i.succ)
        (d.vertices k q i.castSucc) (d.vertices k q i.succ)
  | 0, p, q => (mul_one _).symm
  | k + 1, p, q => by
    have hw : (d.power (k + 1)).W p q = (d.power k).W p.1.1 q.1.1 *
        (d.conn.W p.1.2.1.1 q.1.2.1.1 * d.conn.dual.W p.1.2.1.2 q.1.2.1.2) := rfl
    rw [hw, power_W k,
      show d.conn.dual.W p.1.2.1.2 q.1.2.1.2 = K.cell d.ε p.1.2.1.2.1.2 p.1.2.1.2.1.1
        q.1.2.1.2.1.2 q.1.2.1.2.1.1 from d.conn_dual_W p.1.2.1.2 q.1.2.1.2]
    have h0 : ∀ r : (d.power (k + 1)).E, d.vertices (k + 1) r 0 = d.vertices k r.1.1 0 :=
      fun r => (d.vertices_zero (k + 1) r).trans (d.vertices_zero k r.1.1).symm
    rw [h0, h0, mul_assoc]
    congr 1
    refine Eq.trans ?_ (prod_snocTwo (K.cell d.ε) _ _ _ _ _ _).symm
    erw [vertices_last, vertices_last]
    congr 1
    rw [show (d.power k).t p.1.1 = p.1.2.1.1.1.1 from p.2,
      show (d.power k).t q.1.1 = q.1.2.1.1.1.1 from q.2,
      show p.1.2.1.2.1.2 = p.1.2.1.1.1.2 from p.1.2.2.symm,
      show q.1.2.1.2.1.2 = q.1.2.1.1.1.2 from q.1.2.2.symm]

/-- The closed walk of a vertical edge, read on `ZMod (2 * k)`. -/
noncomputable def loop (k : ℕ) [NeZero (2 * k)] (p : (d.power k).E) : ZMod (2 * k) → K.V :=
  fun j => d.vertices k p ⟨j.val, (ZMod.val_lt j).trans (Nat.lt_succ_self _)⟩

/-- The field of a function on closed walks, from the identity connection to the product. -/
noncomputable def field (k : ℕ) [NeZero (2 * k)] (g : (ZMod (2 * k) → K.V) → ℂ) :
    Matrix (d.power k).E (Connection.one K).E ℂ :=
  Matrix.of fun p v =>
    if d.vertices k p 0 = v ∧ d.vertices k p (Fin.last (2 * k)) = v then
      g (d.loop k p) / ((K.μ v * ∏ i : Fin (2 * k), Real.sqrt (K.μ (d.vertices k p i.castSucc)) :
        ℝ) : ℂ) else 0

/-- A cell is a weighted cell up to the square roots of the weights. -/
theorem cell_eq_weightedCell {x y x' y' : K.V} (ε : ℂ) : K.cell ε x y x' y' =
    CupInsertion.weightedCell K.μ ε x y x' y' *
      ((Real.sqrt (K.μ x') / Real.sqrt (K.μ y) : ℝ) : ℂ) := by
  have hy := Real.sqrt_pos.mpr (K.μ_pos y)
  rw [cell, CupInsertion.weightedCell, add_mul]
  congr 1
  · by_cases h : y = x'
    · subst h
      rw [if_pos rfl, div_self hy.ne', Complex.ofReal_one, mul_one]
    · rw [if_neg h, zero_mul]
  · by_cases h : x = y'
    · rw [if_pos h, if_pos h, mul_assoc, ← Complex.ofReal_mul]
      have hs : Real.sqrt (K.μ y * K.μ x') / K.μ x =
          K.μ y / K.μ x * (Real.sqrt (K.μ x') / Real.sqrt (K.μ y)) := by
        rw [Real.sqrt_mul (K.μ_pos y).le]
        nth_rw 2 [← Real.mul_self_sqrt (K.μ_pos y).le]
        field_simp
      rw [hs]
    · rw [if_neg h, if_neg h, zero_mul]

/-- The pull-through, on walks: the sum over the lower walks of the products of weighted cells. -/
theorem sum_weightedCell {k : ℕ} [NeZero (2 * k)] {g : (ZMod (2 * k) → K.V) → ℂ} {η : ℂ}
    (hg : CupInsertion.IsCapFree K.adj g η) (hηn : η ^ (2 * k) = 1)
    (hη : η * d.ε ^ (2 * k + 2) = -1) (p : Fin (2 * k + 1) → K.V)
    (hp : ∀ i : Fin (2 * k), K.adj (p i.castSucc) (p i.succ)) (v : K.V) (h0 : K.adj (p 0) v)
    (hn : K.adj (p (Fin.last (2 * k))) v) :
    ∑ q : Fin (2 * k) → K.V, (if q 0 = v then
        (∏ i : Fin (2 * k), CupInsertion.weightedCell K.μ d.ε (p i.castSucc) (p i.succ) (q i)
          ((Fin.snoc (α := fun _ => K.V) q v) i.succ)) * g (fun j => q ⟨j.val, ZMod.val_lt j⟩)
        else 0) * (K.μ (p 0) : ℂ) =
      if p (Fin.last (2 * k)) = p 0 then
        (K.μ v : ℂ) * g (fun j => p ⟨j.val, (ZMod.val_lt j).trans (Nat.lt_succ_self _)⟩) else 0 := by
  have hk := NeZero.pos (2 * k)
  let M : ZMod (2 * k + 2) → K.V := fun i =>
    if i.val = 0 then v else p ⟨i.val - 1, by have := ZMod.val_lt i; omega⟩
  have hM0 : M 0 = v := if_pos ZMod.val_zero
  have hMs : ∀ (t : ℕ) (ht : t < 2 * k + 1), M ((t : ZMod (2 * k + 2)) + 1) = p ⟨t, ht⟩ := by
    intro t ht
    have hv : ((t : ZMod (2 * k + 2)) + 1).val = t + 1 := by
      rw [show (t : ZMod (2 * k + 2)) + 1 = ((t + 1 : ℕ) : ZMod (2 * k + 2)) by push_cast; rfl,
        ZMod.val_natCast_of_lt (by omega)]
    simp only [M, hv, Nat.add_sub_cancel]
    rw [if_neg (Nat.succ_ne_zero t)]
  have hM1 : M 1 = p 0 := by simpa using hMs 0 (by omega)
  have hMn : M (-1) = p (Fin.last (2 * k)) := by
    rw [← show ((2 * k : ℕ) : ZMod (2 * k + 2)) + 1 = -1 by
      linear_combination CupInsertion.cast_add_two_eq_zero (n := 2 * k)]
    exact hMs (2 * k) (by omega)
  have hM : CupInsertion.IsClosedWalk K.adj M := by
    intro i
    have hi := ZMod.val_lt i
    rcases Nat.eq_zero_or_pos i.val with h | h
    · rw [(ZMod.val_eq_zero i).mp h, zero_add, hM0, hM1]
      exact K.adj_symm h0
    · have hit : i = ((i.val - 1 : ℕ) : ZMod (2 * k + 2)) + 1 := by
        rw [Nat.cast_sub h, ZMod.natCast_zmod_val, Nat.cast_one, sub_add_cancel]
      rcases Nat.lt_or_ge (i.val - 1) (2 * k) with h' | h'
      · have := hp ⟨i.val - 1, h'⟩
        rw [hit, hMs _ (by omega),
          show ((i.val - 1 : ℕ) : ZMod (2 * k + 2)) + 1 + 1 =
            ((i.val - 1 + 1 : ℕ) : ZMod (2 * k + 2)) + 1 by push_cast; rfl, hMs _ (by omega)]
        exact this
      · have hneg : i = -1 := by
          rw [hit, show i.val - 1 = 2 * k by omega]
          linear_combination CupInsertion.cast_add_two_eq_zero (n := 2 * k)
        rw [hneg, neg_add_cancel, hM0, hMn]
        exact hn
  have hlad := congrFun (CupInsertion.ladder_eq (adj := K.adj) (μ := K.μ) K.adj_symm K.μ_pos hg
    K.sum_μ d.ne_zero hηn hη d.rel) M
  rw [CupInsertion.ladder_eq_sum_prod K.adj_symm d.ε (2 * k) le_rfl M hM] at hlad
  have hR : CupInsertion.ins K.adj K.μ g 0 M = if p (Fin.last (2 * k)) = p 0 then
      (K.μ v : ℂ) * g (fun j => p ⟨j.val, (ZMod.val_lt j).trans (Nat.lt_succ_self _)⟩) else 0 := by
    rw [CupInsertion.ins, zero_sub, zero_add, hM0, hMn, hM1]
    refine if_congr (and_iff_right hM) ?_ rfl
    congr 2
    funext j
    rw [CupInsertion.del, zero_add, add_comm]
    exact hMs _ _
  rw [← hR, ← hlad]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hN0 : CupInsertion.splice M q 0 = v := by
    rw [CupInsertion.splice_of_not M q (fun h => by simp at h), hM0]
  have hN1 : CupInsertion.splice M q 1 = p 0 := by
    have : Fact (1 < 2 * k + 2) := ⟨by omega⟩
    rw [CupInsertion.splice_of_not M q (fun h => by rw [ZMod.val_one] at h; omega), hM1]
  have hN2 : CupInsertion.splice M q 2 = q 0 := by
    simpa using CupInsertion.splice_natCast M q le_rfl ⟨0, hk⟩
  have hdel : CupInsertion.del (1 : ZMod (2 * k + 2)) (CupInsertion.splice M q) =
      fun j : ZMod (2 * k) => q ⟨j.val, ZMod.val_lt j⟩ := by
    funext j
    rw [CupInsertion.del, ← CupInsertion.splice_natCast M q le_rfl ⟨j.val, ZMod.val_lt j⟩]
    congr 1
    ring
  have hprod : (∏ t : Fin (2 * k), CupInsertion.weightedCell K.μ d.ε
        (M ((t.val : ZMod (2 * k + 2)) + 1)) (M ((t.val : ZMod (2 * k + 2)) + 2))
        (CupInsertion.splice M q ((t.val : ZMod (2 * k + 2)) + 2))
        (CupInsertion.splice M q ((t.val : ZMod (2 * k + 2)) + 3))) =
      ∏ i : Fin (2 * k), CupInsertion.weightedCell K.μ d.ε (p i.castSucc) (p i.succ) (q i)
        ((Fin.snoc (α := fun _ => K.V) q v) i.succ) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    congr 1
    · exact hMs _ _
    · rw [show (t.val : ZMod (2 * k + 2)) + 2 = ((t.val + 1 : ℕ) : ZMod (2 * k + 2)) + 1 by
        push_cast; ring]
      exact hMs _ _
    · exact CupInsertion.splice_natCast M q le_rfl t
    · rw [show (t.val : ZMod (2 * k + 2)) + 3 = ((t.val + 1 : ℕ) : ZMod (2 * k + 2)) + 2 by
        push_cast; ring]
      rcases Nat.lt_or_ge (t.val + 1) (2 * k) with h | h
      · rw [CupInsertion.splice_natCast M q le_rfl ⟨t.val + 1, h⟩,
          show t.succ = Fin.castSucc ⟨t.val + 1, h⟩ from Fin.ext rfl, Fin.snoc_castSucc]
      · have e : ((t.val + 1 : ℕ) : ZMod (2 * k + 2)) + 2 = 0 := by
          rw [show t.val + 1 = 2 * k by omega]
          exact CupInsertion.cast_add_two_eq_zero
        rw [e, hN0, show t.succ = Fin.last (2 * k) from Fin.ext (by simp; omega), Fin.snoc_last]
  rw [hprod, CupInsertion.ins, sub_self, hN0, show (1 : ZMod (2 * k + 2)) + 1 = 2 by norm_num,
    hN1, hN2, hdel]
  by_cases hq : q 0 = v
  · simp only [hq, and_true, if_true]
    by_cases hgz : g (fun j => q ⟨j.val, ZMod.val_lt j⟩) = 0
    · simp [hgz]
    · have hwalk : CupInsertion.IsClosedWalk K.adj (CupInsertion.splice M q) := by
        have hl := hg.supp _ hgz
        intro i
        have hi := ZMod.val_lt i
        rcases Nat.lt_or_ge i.val 2 with h2 | h2
        · rcases Nat.lt_or_ge i.val 1 with h | h
          · rw [(ZMod.val_eq_zero i).mp (by omega), zero_add, hN0, hN1]
            exact K.adj_symm h0
          · rw [show i = 1 by
              rw [← ZMod.natCast_zmod_val i, show i.val = 1 by omega, Nat.cast_one],
              hN1, show (1 : ZMod (2 * k + 2)) + 1 = 2 by norm_num, hN2, hq]
            exact h0
        · have hit : i = ((i.val - 2 : ℕ) : ZMod (2 * k + 2)) + 2 := by
            rw [Nat.cast_sub h2, ZMod.natCast_zmod_val]
            push_cast
            ring
          have ht : i.val - 2 < 2 * k := by omega
          have hl' := hl ((i.val - 2 : ℕ) : ZMod (2 * k))
          rw [hit, CupInsertion.splice_natCast M q le_rfl ⟨_, ht⟩]
          rcases Nat.lt_or_ge (i.val - 2 + 1) (2 * k) with h | h
          · rw [show ((i.val - 2 : ℕ) : ZMod (2 * k + 2)) + 2 + 1 =
                ((i.val - 2 + 1 : ℕ) : ZMod (2 * k + 2)) + 2 by push_cast; ring,
              CupInsertion.splice_natCast M q le_rfl ⟨_, h⟩]
            rw [show ((i.val - 2 : ℕ) : ZMod (2 * k)) + 1 = ((i.val - 2 + 1 : ℕ) : ZMod (2 * k)) by
              push_cast; rfl] at hl'
            simpa only [ZMod.val_natCast_of_lt ht, ZMod.val_natCast_of_lt h] using hl'
          · have e : ((i.val - 2 : ℕ) : ZMod (2 * k + 2)) + 2 + 1 = 0 := by
              have h' : ((i.val - 2 + 1 : ℕ) : ZMod (2 * k + 2)) = (2 * k : ℕ) := by
                rw [show i.val - 2 + 1 = 2 * k by omega]
              have e2 := CupInsertion.cast_add_two_eq_zero (n := 2 * k)
              push_cast at h' e2
              linear_combination h' + e2
            have e' : ((i.val - 2 : ℕ) : ZMod (2 * k)) + 1 = 0 := by
              have h' : ((i.val - 2 + 1 : ℕ) : ZMod (2 * k)) = (2 * k : ℕ) := by
                rw [show i.val - 2 + 1 = 2 * k by omega]
              rw [ZMod.natCast_self] at h'
              exact_mod_cast h'
            rw [e, hN0, ← hq]
            rw [e'] at hl'
            simpa [ZMod.val_natCast_of_lt ht] using hl'
      rw [if_pos hwalk]
      ring
  · simp [hq, Ne.symm hq]

/-- **The field is flat.** -/
theorem field_mem_flat {k : ℕ} [NeZero (2 * k)] {g : (ZMod (2 * k) → K.V) → ℂ} {η : ℂ}
    (hg : CupInsertion.IsCapFree K.adj g η) (hηn : η ^ (2 * k) = 1)
    (hη : η * d.ε ^ (2 * k + 2) = -1) :
    d.field k g ∈ Connection.Flat (Connection.one K) (d.power k) := by
  have hk := NeZero.pos (2 * k)
  refine ⟨fun p (v : K.V) h => if_neg fun hh => h ⟨?_, ?_⟩, ?_⟩
  · exact (d.vertices_zero k p).symm.trans hh.1
  · exact (d.vertices_last k p).symm.trans hh.2
  refine Matrix.ext fun p (v : K.V) => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  set P := d.vertices k p with hP
  change ∑ e : K.V, d.field k g p e * (if K.adj e v then (1 : ℂ) else 0) =
    ∑ q, (d.power k).W p q * d.field k g q v
  simp only [field, Matrix.of_apply, power_W]
  by_cases h0 : K.adj (P 0) v
  · by_cases hn : K.adj (P (Fin.last (2 * k))) v
    · -- both ends are neighbours of `v`
      set π : ℝ := ∏ i : Fin (2 * k), Real.sqrt (K.μ (P i.succ)) with hπ
      have hπ0 : π ≠ 0 := (Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (K.μ_pos _)).ne'
      have hR : ∀ q : Fin (2 * k) → K.V, ∀ b : K.V,
          (if ∀ i : Fin (2 * k), K.adj ((Fin.snoc (α := fun _ => K.V) q b) i.castSucc)
              ((Fin.snoc (α := fun _ => K.V) q b) i.succ) then
            (if K.adj (P 0) ((Fin.snoc (α := fun _ => K.V) q b) 0) then (1 : ℂ) else 0) *
              (∏ i : Fin (2 * k), K.cell d.ε (P i.castSucc) (P i.succ)
                ((Fin.snoc (α := fun _ => K.V) q b) i.castSucc)
                ((Fin.snoc (α := fun _ => K.V) q b) i.succ)) *
              (if (Fin.snoc (α := fun _ => K.V) q b) 0 = v ∧
                  (Fin.snoc (α := fun _ => K.V) q b) (Fin.last (2 * k)) = v then
                g (fun j => (Fin.snoc (α := fun _ => K.V) q b)
                    ⟨j.val, (ZMod.val_lt j).trans (Nat.lt_succ_self _)⟩) /
                  ((K.μ v * ∏ i : Fin (2 * k),
                    Real.sqrt (K.μ ((Fin.snoc (α := fun _ => K.V) q b) i.castSucc)) : ℝ) : ℂ)
              else 0)
          else 0) =
          if b = v then ((if q 0 = v then
            (∏ i : Fin (2 * k), CupInsertion.weightedCell K.μ d.ε (P i.castSucc) (P i.succ) (q i)
              ((Fin.snoc (α := fun _ => K.V) q v) i.succ)) * g (fun j => q ⟨j.val, ZMod.val_lt j⟩)
            else 0) * (K.μ (P 0) : ℂ)) / ((K.μ v * π * K.μ (P 0) : ℝ) : ℂ) else 0 := by
        intro q b
        have e0 : (Fin.snoc (α := fun _ => K.V) q b) 0 = q 0 := by
          rw [show (0 : Fin (2 * k + 1)) = Fin.castSucc (0 : Fin (2 * k)) from Fin.ext rfl,
            Fin.snoc_castSucc]
        rw [e0, Fin.snoc_last]
        by_cases hb : b = v
        · subst hb
          rw [if_pos rfl]
          by_cases hq : q 0 = b
          · rw [if_pos hq, if_pos (show q 0 = b ∧ b = b from ⟨hq, rfl⟩), hq, if_pos h0, one_mul]
            have hloop : (fun j : ZMod (2 * k) => (Fin.snoc (α := fun _ => K.V) q b)
                ⟨j.val, (ZMod.val_lt j).trans (Nat.lt_succ_self _)⟩) =
                fun j => q ⟨j.val, ZMod.val_lt j⟩ := funext fun j =>
              Fin.snoc_castSucc (α := fun _ => K.V) b q ⟨j.val, ZMod.val_lt j⟩
            rw [hloop]
            by_cases hgz : g (fun j => q ⟨j.val, ZMod.val_lt j⟩) = 0
            · simp [hgz]
            · rw [if_pos]
              · simp only [cell_eq_weightedCell, Fin.snoc_castSucc, Finset.prod_mul_distrib,
                  Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_prod, hπ,
                  Finset.prod_div_distrib]
                have hx : (∏ i : Fin (2 * k), (Real.sqrt (K.μ (q i)) : ℂ)) ≠ 0 :=
                  Finset.prod_ne_zero_iff.mpr fun i _ =>
                    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (K.μ_pos _)).ne'
                have h1 : (K.μ b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (K.μ_pos _).ne'
                have h2 : (K.μ (P 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (K.μ_pos _).ne'
                field_simp
              · intro i
                have hl := hg.supp _ hgz ((i.val : ℕ) : ZMod (2 * k))
                rw [Fin.snoc_castSucc]
                simp only [ZMod.val_natCast_of_lt i.isLt] at hl
                rcases Nat.lt_or_ge (i.val + 1) (2 * k) with h | h
                · rw [show i.succ = Fin.castSucc ⟨i.val + 1, h⟩ from Fin.ext rfl, Fin.snoc_castSucc]
                  have e : ((i.val : ℕ) : ZMod (2 * k)) + 1 = ((i.val + 1 : ℕ) : ZMod (2 * k)) := by
                    push_cast; rfl
                  rw [e] at hl
                  simp only [ZMod.val_natCast_of_lt h] at hl
                  exact hl
                · rw [show i.succ = Fin.last (2 * k) from Fin.ext (by simp; omega), Fin.snoc_last,
                    ← hq]
                  have e : ((i.val : ℕ) : ZMod (2 * k)) + 1 = 0 := by
                    have h' : ((i.val + 1 : ℕ) : ZMod (2 * k)) = (2 * k : ℕ) := by
                      rw [show i.val + 1 = 2 * k by omega]
                    rw [ZMod.natCast_self] at h'
                    exact_mod_cast h'
                  simpa [e] using hl
          · rw [if_neg hq, if_neg (show ¬ (q 0 = b ∧ b = b) from fun h => hq h.1)]
            simp
        · rw [if_neg hb, if_neg (show ¬ (q 0 = v ∧ b = v) from fun h => hb h.2)]
          simp
      have hL : ∑ e : K.V, (if P 0 = e ∧ P (Fin.last (2 * k)) = e then
            g (d.loop k p) / ((K.μ e * ∏ i : Fin (2 * k), Real.sqrt (K.μ (P i.castSucc)) : ℝ) : ℂ)
          else 0) * (if K.adj e v then (1 : ℂ) else 0) =
          if P (Fin.last (2 * k)) = P 0 then
            g (d.loop k p) / ((K.μ (P 0) * π : ℝ) : ℂ) else 0 := by
        rw [Finset.sum_eq_single (P 0) (fun e _ he => by rw [if_neg fun h => he h.1.symm, zero_mul])
          (fun h => absurd (Finset.mem_univ _) h), if_pos h0, mul_one]
        by_cases hc : P (Fin.last (2 * k)) = P 0
        · rw [if_pos ⟨rfl, hc⟩, if_pos hc]
          have hprod : ∏ i : Fin (2 * k), Real.sqrt (K.μ (P i.castSucc)) = π := by
            have h1 := Fin.prod_univ_castSucc fun i : Fin (2 * k + 1) => Real.sqrt (K.μ (P i))
            have h2 := Fin.prod_univ_succ fun i : Fin (2 * k + 1) => Real.sqrt (K.μ (P i))
            rw [h1, hc, mul_comm] at h2
            exact mul_left_cancel₀ (Real.sqrt_pos.mpr (K.μ_pos _)).ne' h2
          rw [hprod]
        · rw [if_neg fun h => hc h.2, if_neg hc]
      refine hL.trans ?_
      unfold loop
      simp only [← hP]
      rw [d.sum_vertices k fun Q => (if K.adj (P 0) (Q 0) then (1 : ℂ) else 0) *
          (∏ i : Fin (2 * k), K.cell d.ε (P i.castSucc) (P i.succ) (Q i.castSucc) (Q i.succ)) *
          (if Q 0 = v ∧ Q (Fin.last (2 * k)) = v then
            g (fun j => Q ⟨j.val, (ZMod.val_lt j).trans (Nat.lt_succ_self _)⟩) /
              ((K.μ v * ∏ i : Fin (2 * k), Real.sqrt (K.μ (Q i.castSucc)) : ℝ) : ℂ) else 0),
        CupInsertion.sum_snoc]
      simp only [hR]
      rw [Finset.sum_eq_single v (fun b _ hb => Finset.sum_eq_zero fun q _ => if_neg hb)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [if_true]
      rw [← Finset.sum_div, d.sum_weightedCell hg hηn hη P (d.adj_vertices k p) v h0 hn]
      have h1 : (K.μ v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (K.μ_pos _).ne'
      split_ifs
      · simp only [Complex.ofReal_mul]
        field_simp
      · rw [zero_div]
    · -- the far end is no neighbour of `v`: both sides vanish
      refine Eq.trans ?_ (Eq.symm (Finset.sum_eq_zero fun q _ => ?_))
      · refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with h h'
        · exact absurd (show K.adj (P (Fin.last (2 * k))) v by rw [hP, h.2]; exact h') hn
        all_goals simp
      · split_ifs with _ hh
        · have hz : (d.power k).W p q = 0 := (d.power k).W_eq_zero p q fun h => hn (by
            rw [← hh.2, hP, vertices_last, vertices_last]; exact h.2)
          rw [power_W, if_pos ‹_›, ← hP] at hz
          rw [hz, zero_mul]
        all_goals simp
  · -- the near end is no neighbour of `v`: both sides vanish
    refine Eq.trans ?_ (Eq.symm (Finset.sum_eq_zero fun q _ => ?_))
    · refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with h h'
      · exact absurd (show K.adj (P 0) v by rw [hP, h.1]; exact h') h0
      all_goals simp
    · split_ifs with h hh
      · exact absurd (hh.1 ▸ h) h0
      all_goals simp

end EpsilonData

end StringGraph

end Subfactor
