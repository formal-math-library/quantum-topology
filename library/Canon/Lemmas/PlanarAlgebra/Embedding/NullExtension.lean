/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.WordEval

/-!
# The extension of a calculus by a part of square zero

A symmetry of a calculus of cups, caps and insertions splits each space into the elements that
it fixes and those that it negates.  The pairs of a fixed and a negated element, multiplied with
the second ones counting to first order only, form a calculus again.  Where the symmetry fixes the
spaces without points, the second part is invisible to every closed diagram, so the trace of the
extension is degenerate.

## Main definitions

* `PlanarEmbedding.StarCalculus.Symmetry`: linear maps that commute with all operations.
* `PlanarEmbedding.StarCalculus.Symmetry.extension`: the extension.

## Main results

* `PlanarEmbedding.StarCalculus.Symmetry.fst_eval`: the first part of a value is the value of the
  first parts.
-/

noncomputable section

namespace PlanarEmbedding.StarCalculus

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

/-- Linear maps of the spaces that commute with all operations of a calculus. -/
structure Symmetry (K : StarCalculus W) where
  /-- The maps. -/
  map : ∀ {s}, W s →ₗ[ℂ] W s
  map_unit : ∀ s, map (K.unit s) = K.unit s
  map_cup : ∀ {s : Bool} (p : ℕ) (y : W s), map (K.cup p y) = K.cup p (map y)
  map_cap : ∀ {s : Bool} (p : ℕ) (y : W s), map (K.cap p y) = K.cap p (map y)
  map_ins : ∀ {s t : Bool} (p : ℕ) (x : W t) (y : W s),
    map (K.ins p x y) = K.ins p (map x) (map y)
  map_adj : ∀ {s : Bool} (y : W s), map (K.adj y) = K.adj (map y)

namespace Symmetry

variable {K : StarCalculus W} (σ : K.Symmetry) {s t : Bool}

/-- The pairs of a fixed and a negated element with `m` marked points. -/
def graded (s : Bool) (m : ℕ) : Submodule ℂ (W s × W s) :=
  (K.gr s m ⊓ LinearMap.eqLocus σ.map LinearMap.id).prod
    (K.gr s m ⊓ LinearMap.eqLocus σ.map (-LinearMap.id))

/-- Membership in the pieces of the extension. -/
theorem mem_graded {m : ℕ} {u : W s × W s} :
    u ∈ σ.graded s m ↔ (u.1 ∈ K.gr s m ∧ σ.map u.1 = u.1) ∧
      (u.2 ∈ K.gr s m ∧ σ.map u.2 = -u.2) := by
  simp [graded, Submodule.mem_prod, LinearMap.mem_eqLocus]

variable (K) in
/-- The insertion of pairs: the second parts count to first order only. -/
def insPair {s t : Bool} (p : ℕ) : W t × W t →ₗ[ℂ] W s × W s →ₗ[ℂ] W s × W s :=
  LinearMap.mk₂ ℂ (fun u v => (K.ins p u.1 v.1, K.ins p u.1 v.2 + K.ins p u.2 v.1))
    (fun u u' v => by ext <;> simp; abel)
    (fun c u v => by ext <;> simp)
    (fun u v v' => by ext <;> simp; abel)
    (fun c u v => by ext <;> simp)

/-- The value of the insertion of pairs. -/
theorem insPair_apply (p : ℕ) (u : W t × W t) (v : W s × W s) :
    insPair K p u v = (K.ins p u.1 v.1, K.ins p u.1 v.2 + K.ins p u.2 v.1) := rfl

variable (K) in
/-- A local minimum on pairs. -/
def cupPair {s : Bool} (p : ℕ) : W s × W s →ₗ[ℂ] W s × W s :=
  (K.cup p).prodMap (K.cup p)

variable (K) in
/-- A local maximum on pairs. -/
def capPair {s : Bool} (p : ℕ) : W s × W s →ₗ[ℂ] W s × W s :=
  (K.cap p).prodMap (K.cap p)

/-- Nested maxima act on both parts. -/
theorem contractWith_capPair (c b : ℕ) (u : W s × W s) :
    contractWith (W := fun s => W s × W s) (capPair K) (s := s) c b u =
      (K.contract c b u.1, K.contract c b u.2) := by
  induction b generalizing c with
  | zero => rfl
  | succ b ih =>
    show capPair K c (contractWith (W := fun s => W s × W s) (capPair K) (c + 1) b u) = _
    rw [ih]
    rfl

/-- Nested minima on nothing have no second part. -/
theorem nestWith_cupPair (s : Bool) (n : ℕ) :
    nestWith (W := fun s => W s × W s) (cupPair K) (fun s => (K.unit s, 0)) s n =
      (K.idn s n, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cupPair K n (nestWith (W := fun s => W s × W s) (cupPair K) _ s n) = _
    rw [ih]
    simp [cupPair, SliceCalculus.idn_succ]

/-- The extension of a calculus by a part of square zero. -/
def extension : StarCalculus fun s => W s × W s where
  gr := σ.graded
  unit s := (K.unit s, 0)
  cup p := cupPair K p
  cap p := capPair K p
  ins p := insPair K p
  δ := K.δ
  unit_mem s := σ.mem_graded.2 ⟨⟨K.unit_mem s, σ.map_unit s⟩, zero_mem _, by simp⟩
  cup_mem hy hp := by
    obtain ⟨⟨h1, e1⟩, h2, e2⟩ := σ.mem_graded.1 hy
    refine σ.mem_graded.2 ⟨⟨K.cup_mem h1 hp, ?_⟩, K.cup_mem h2 hp, ?_⟩ <;>
      simp [cupPair, σ.map_cup, e1, e2]
  cap_mem hy hp := by
    obtain ⟨⟨h1, e1⟩, h2, e2⟩ := σ.mem_graded.1 hy
    refine σ.mem_graded.2 ⟨⟨K.cap_mem h1 hp, ?_⟩, K.cap_mem h2 hp, ?_⟩ <;>
      simp [capPair, σ.map_cap, e1, e2]
  ins_mem ht hx hy hp := by
    obtain ⟨⟨x1, a1⟩, x2, a2⟩ := σ.mem_graded.1 hx
    obtain ⟨⟨y1, b1⟩, y2, b2⟩ := σ.mem_graded.1 hy
    refine σ.mem_graded.2 ⟨⟨K.ins_mem ht x1 y1 hp, ?_⟩,
      add_mem (K.ins_mem ht x1 y2 hp) (K.ins_mem ht x2 y1 hp), ?_⟩ <;>
      simp [insPair_apply, σ.map_ins, a1, a2, b1, b2]; abel
  ins_unit hx := by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := σ.mem_graded.1 hx
    simp [insPair_apply, K.ins_unit h1, K.ins_unit h2]
  unit_ins ht hy hp := by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := σ.mem_graded.1 hy
    simp [insPair_apply, K.unit_ins ht h1 hp, K.unit_ins ht h2 hp]
  ins_cup ht hx hy hp hq := by
    obtain ⟨⟨x1, -⟩, x2, -⟩ := σ.mem_graded.1 hx
    obtain ⟨⟨y1, -⟩, y2, -⟩ := σ.mem_graded.1 hy
    simp [insPair_apply, cupPair, K.ins_cup ht x1 y1 hp hq, K.ins_cup ht x1 y2 hp hq,
      K.ins_cup ht x2 y1 hp hq]
  ins_cap ht hx hy hp hq := by
    obtain ⟨⟨x1, -⟩, x2, -⟩ := σ.mem_graded.1 hx
    obtain ⟨⟨y1, -⟩, y2, -⟩ := σ.mem_graded.1 hy
    simp [insPair_apply, capPair, K.ins_cap ht x1 y1 hp hq, K.ins_cap ht x1 y2 hp hq,
      K.ins_cap ht x2 y1 hp hq]
  ins_ins ht hu hx hz hy hp hq := by
    obtain ⟨⟨x1, -⟩, x2, -⟩ := σ.mem_graded.1 hx
    obtain ⟨⟨y1, -⟩, y2, -⟩ := σ.mem_graded.1 hy
    obtain ⟨⟨z1, -⟩, z2, -⟩ := σ.mem_graded.1 hz
    simp [insPair_apply, K.ins_ins ht hu x1 z1 y1 hp hq, K.ins_ins ht hu x1 z1 y2 hp hq,
      K.ins_ins ht hu x2 z1 y1 hp hq, K.ins_ins ht hu x1 z2 y1 hp hq]
    abel
  ins_comm ht hu hu' hx hz hy hpq hq := by
    obtain ⟨⟨x1, -⟩, x2, -⟩ := σ.mem_graded.1 hx
    obtain ⟨⟨y1, -⟩, y2, -⟩ := σ.mem_graded.1 hy
    obtain ⟨⟨z1, -⟩, z2, -⟩ := σ.mem_graded.1 hz
    simp [insPair_apply, K.ins_comm ht hu hu' x1 z1 y1 hpq hq,
      K.ins_comm ht hu hu' x1 z1 y2 hpq hq, K.ins_comm ht hu hu' x2 z1 y1 hpq hq,
      K.ins_comm ht hu hu' x1 z2 y1 hpq hq]
    abel
  cap_cap hy hpq hq := by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := σ.mem_graded.1 hy
    simp [capPair, K.cap_cap h1 hpq hq, K.cap_cap h2 hpq hq]
  cap_ins_left ht hx hy hpq hq := by
    obtain ⟨⟨x1, -⟩, x2, -⟩ := σ.mem_graded.1 hx
    obtain ⟨⟨y1, -⟩, y2, -⟩ := σ.mem_graded.1 hy
    simp [insPair_apply, capPair, K.cap_ins_left ht x1 y1 hpq hq,
      K.cap_ins_left ht x1 y2 hpq hq, K.cap_ins_left ht x2 y1 hpq hq]
  cap_ins_right ht hx hy hpq hq := by
    obtain ⟨⟨x1, -⟩, x2, -⟩ := σ.mem_graded.1 hx
    obtain ⟨⟨y1, -⟩, y2, -⟩ := σ.mem_graded.1 hy
    simp [insPair_apply, capPair, K.cap_ins_right ht x1 y1 hpq hq,
      K.cap_ins_right ht x1 y2 hpq hq, K.cap_ins_right ht x2 y1 hpq hq]
  cap_succ_cup hy hp := by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := σ.mem_graded.1 hy
    simp [capPair, cupPair, K.cap_succ_cup h1 hp, K.cap_succ_cup h2 hp]
  cap_cup_succ hy hp := by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := σ.mem_graded.1 hy
    simp [capPair, cupPair, K.cap_cup_succ h1 hp, K.cap_cup_succ h2 hp]
  cap_cup_self hy hp := by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := σ.mem_graded.1 hy
    ext <;> simp [capPair, cupPair, K.cap_cup_self h1 hp, K.cap_cup_self h2 hp]
  turn {s} {n} {x} hn hx := by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := σ.mem_graded.1 hx
    rw [nestWith_cupPair, contractWith_capPair, insPair_apply]
    simpa using Prod.ext (K.turn hn h1) (K.turn hn h2)
  adj {s} :=
    { toFun := fun u => (K.adj u.1, K.adj u.2)
      map_add' := fun u v => by ext <;> simp
      map_smul' := fun c u => by ext <;> simp }
  adj_adj x := by simp [K.adj_adj]
  adj_mem hx := by
    obtain ⟨⟨h1, e1⟩, h2, e2⟩ := σ.mem_graded.1 hx
    refine σ.mem_graded.2 ⟨⟨K.adj_mem h1, ?_⟩, K.adj_mem h2, ?_⟩ <;>
      simp [σ.map_adj, e1, e2]
  adj_unit s := by simp [K.adj_unit]
  adj_cup hy hp := by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := σ.mem_graded.1 hy
    simp [cupPair, K.adj_cup h1 hp, K.adj_cup h2 hp]
  adj_cap hy hp := by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := σ.mem_graded.1 hy
    simp [capPair, K.adj_cap h1 hp, K.adj_cap h2 hp]
  adj_ins ht hx hy hp := by
    obtain ⟨⟨x1, -⟩, x2, -⟩ := σ.mem_graded.1 hx
    obtain ⟨⟨y1, -⟩, y2, -⟩ := σ.mem_graded.1 hy
    simp [insPair_apply, K.adj_ins ht x1 y1 hp, K.adj_ins ht x1 y2 hp, K.adj_ins ht x2 y1 hp]

/-- The first part of the value of a list of slices is the value of the first parts. -/
theorem fst_eval {ι : Type} {X : ι → ShadedPlanar.Colour} {x : ∀ i, W (X i).1 × W (X i).1}
    (hx : ∀ i, x i ∈ σ.graded (X i).1 (2 * (X i).2)) {a b : ℕ}
    {w : List (ShadedPlanar.Slice ι)} (hw : ShadedPlanar.Valid X s a w b) {y : W s × W s}
    (hy : y ∈ σ.graded s a) :
    (σ.extension.eval x w y).1 = K.eval (fun i => (x i).1) w y.1 :=
  SliceCalculus.map_eval σ.extension.toSliceCalculus K.toSliceCalculus
    (fun s => LinearMap.fst ℂ (W s) (W s)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ _ => rfl) hx hw hy

end Symmetry

end PlanarEmbedding.StarCalculus

end
