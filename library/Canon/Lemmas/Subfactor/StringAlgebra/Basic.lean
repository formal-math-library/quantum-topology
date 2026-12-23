import Canon.Lemmas.Algebra.StarTower
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The string algebra of a bipartite graph

A finite bipartite graph `K` with a class of initial vertices and a Perron–Frobenius weight has a
string algebra `K.Alg`: the union of the algebras `K.Level n` of the matrices, indexed by the
paths of length `n` that start at an initial vertex, which vanish between paths with different
end points. The level `n` lies in the level `n + 1` by prolonging both paths with one edge.

## Main definitions

* `Subfactor.StringGraph`: the graphs.
* `Subfactor.StringGraph.Path K n`: the paths of length `n` from an initial vertex, with
  `Path.last`, `Path.take`, `Path.init`, `Path.snoc`.
* `Subfactor.StringGraph.Level K n`: the `n`-th level, a star-subalgebra of the matrices on the
  paths of length `n`.
* `Subfactor.StringGraph.inclSucc K n`: the inclusion of a level in the next one.
* `Subfactor.StringGraph.Alg K`: the string algebra, with the star-homomorphisms
  `Subfactor.StringGraph.ofLevel K n` of the levels and their ranges
  `Subfactor.StringGraph.level K n`.
* `Subfactor.StringGraph.vertexProj K v`: the projection of the paths of length `0` at `v`.
* `Subfactor.StringGraph.units K`: the matrix units of all levels.
-/

open Matrix

namespace Subfactor

/-- A finite simple bipartite graph with a class of initial vertices and a Perron–Frobenius
weight. -/
structure StringGraph where
  /-- The vertices. -/
  V : Type
  [fintype : Fintype V]
  [decEq : DecidableEq V]
  /-- Adjacency. -/
  adj : V → V → Prop
  [decAdj : DecidableRel adj]
  adj_symm : ∀ {a b}, adj a b → adj b a
  /-- The class of the initial vertices (one class of the bipartition). -/
  start : V → Prop
  [decStart : DecidablePred start]
  start_iff_not : ∀ {a b}, adj a b → (start a ↔ ¬ start b)
  /-- The weight. -/
  μ : V → ℝ
  μ_pos : ∀ a, 0 < μ a
  /-- The eigenvalue. -/
  β : ℝ
  β_pos : 0 < β
  sum_μ : ∀ a, ∑ b, (if adj a b then μ b else 0) = β * μ a

namespace StringGraph

variable (K : StringGraph)

/-- The vertex type of the graph is finite. -/
instance : Fintype K.V :=
  K.fintype

/-- Equality of vertices is decidable. -/
instance : DecidableEq K.V :=
  K.decEq

/-- Adjacency of vertices is decidable. -/
instance : DecidableRel K.adj :=
  K.decAdj

/-- Being a starting vertex is decidable. -/
instance : DecidablePred K.start :=
  K.decStart

/-- Connectedness. -/
def IsConnected : Prop := ∀ a b, Relation.ReflTransGen K.adj a b

/-- Every vertex has a neighbour. -/
theorem exists_adj (a : K.V) : ∃ b, K.adj a b := by
  by_contra h
  simp only [not_exists] at h
  have h0 := K.sum_μ a
  simp only [h, if_false, Finset.sum_const_zero] at h0
  exact (mul_pos K.β_pos (K.μ_pos a)).ne h0

/-- The paths of length `n` from an initial vertex. -/
def Path (n : ℕ) : Type :=
  {p : Fin (n + 1) → K.V // K.start (p 0) ∧ ∀ i : Fin n, K.adj (p i.castSucc) (p i.succ)}

/-- There are finitely many paths of each length. -/
instance (n : ℕ) : Fintype (K.Path n) := by unfold Path; infer_instance

/-- Equality of paths is decidable. -/
instance (n : ℕ) : DecidableEq (K.Path n) := by unfold Path; infer_instance

variable {K}

namespace Path

variable {m n : ℕ}

/-- Two paths with the same vertices are equal. -/
@[ext]
theorem ext {p q : K.Path n} (h : ∀ i, p.1 i = q.1 i) : p = q :=
  Subtype.ext (funext h)

/-- The end point of a path. -/
def last (p : K.Path n) : K.V := p.1 (Fin.last n)

/-- The initial segment of a path. -/
def take (h : m ≤ n) (p : K.Path n) : K.Path m :=
  ⟨fun i => p.1 (Fin.castLE (Nat.succ_le_succ h) i), p.2.1, fun i => by
    simpa using p.2.2 (Fin.castLE h i)⟩

/-- The path without its last vertex. -/
def init (p : K.Path (n + 1)) : K.Path n := p.take n.le_succ

/-- The vertices of the initial segment of a path are the first vertices of the path. -/
theorem init_apply (p : K.Path (n + 1)) (i : Fin (n + 1)) : p.init.1 i = p.1 i.castSucc := rfl

/-- The end of the initial segment of a path is adjacent to the end of the path. -/
theorem adj_init_last (p : K.Path (n + 1)) : K.adj p.init.last p.last := by
  have h := p.2.2 (Fin.last n)
  rwa [Fin.succ_last] at h

/-- The path prolonged by one edge. -/
def snoc (s : K.Path n) (w : K.V) (h : K.adj s.last w) : K.Path (n + 1) :=
  ⟨Fin.snoc (α := fun _ => K.V) s.1 w,
    (congrArg K.start (Fin.snoc_castSucc (α := fun _ => K.V) w s.1 0)).mpr s.2.1, fun i => by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact h
    | cast j =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact s.2.2 j⟩

/-- Appending a vertex to a path and taking the initial segment gives back the path. -/
@[simp]
theorem init_snoc (s : K.Path n) (w : K.V) (h : K.adj s.last w) : (s.snoc w h).init = s := by
  ext i
  rw [init_apply]
  exact Fin.snoc_castSucc (α := fun _ => K.V) w s.1 i

/-- The end of a path with a vertex appended is that vertex. -/
@[simp]
theorem last_snoc (s : K.Path n) (w : K.V) (h : K.adj s.last w) : (s.snoc w h).last = w :=
  Fin.snoc_last (α := fun _ => K.V) w s.1

/-- A path is its initial segment with its end appended. -/
@[simp]
theorem snoc_init (p : K.Path (n + 1)) : p.init.snoc p.last p.adj_init_last = p := by
  ext i
  induction i using Fin.lastCases with
  | last => exact Fin.snoc_last (α := fun _ => K.V) _ _
  | cast j => exact Fin.snoc_castSucc (α := fun _ => K.V) _ _ j

/-- Two paths are equal iff they have the same initial segment and the same end. -/
theorem eq_iff_init_last {p q : K.Path (n + 1)} : p = q ↔ p.init = q.init ∧ p.last = q.last := by
  refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  rw [← p.snoc_init, ← q.snoc_init]
  congr 1

/-- The paths of length `n + 1` are the paths of length `n` prolonged by one edge. -/
def succEquiv (n : ℕ) : K.Path (n + 1) ≃ {sw : K.Path n × K.V // K.adj sw.1.last sw.2} where
  toFun p := ⟨(p.init, p.last), p.adj_init_last⟩
  invFun sw := sw.1.1.snoc sw.1.2 sw.2
  left_inv p := p.snoc_init
  right_inv sw :=
    Subtype.ext (Prod.ext (init_snoc sw.1.1 sw.1.2 sw.2) (last_snoc sw.1.1 sw.1.2 sw.2))

end Path

/-- A sum over the paths of length `n + 1` is a sum over the paths of length `n` and the
neighbours of their end points. -/
theorem sum_path_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (F : K.Path (n + 1) → M) :
    ∑ r, F r = ∑ s : K.Path n, ∑ w, if h : K.adj s.last w then F (s.snoc w h) else 0 := by
  calc ∑ r, F r
      = ∑ a : {sw : K.Path n × K.V // K.adj sw.1.last sw.2}, F (a.1.1.snoc a.1.2 a.2) :=
        Fintype.sum_equiv (Path.succEquiv n) _ _ fun p => by
          simp only [Path.succEquiv, Equiv.coe_fn_mk, Path.snoc_init]
    _ = ∑ a : {sw : K.Path n × K.V // K.adj sw.1.last sw.2},
          (fun sw : K.Path n × K.V =>
            if h : K.adj sw.1.last sw.2 then F (sw.1.snoc sw.2 h) else 0) a.1 :=
        Finset.sum_congr rfl fun a _ => by
          change _ = if h : K.adj a.1.1.last a.1.2 then F (a.1.1.snoc a.1.2 h) else 0
          rw [dif_pos a.2]
    _ = ∑ sw ∈ Finset.univ.filter (fun sw : K.Path n × K.V => K.adj sw.1.last sw.2),
          if h : K.adj sw.1.last sw.2 then F (sw.1.snoc sw.2 h) else 0 :=
        (Finset.sum_subtype (Finset.univ.filter fun sw : K.Path n × K.V => K.adj sw.1.last sw.2)
          (fun sw => by simp) (fun sw : K.Path n × K.V =>
            if h : K.adj sw.1.last sw.2 then F (sw.1.snoc sw.2 h) else 0)).symm
    _ = ∑ sw : K.Path n × K.V, if h : K.adj sw.1.last sw.2 then F (sw.1.snoc sw.2 h) else 0 :=
        Finset.sum_filter_of_ne fun sw _ h => by
          by_contra hc
          exact h (dif_neg hc)
    _ = _ := Fintype.sum_prod_type _

variable (K)

/-- The `n`-th level: the matrices on the paths of length `n` that vanish between paths with
different end points. -/
def Level (n : ℕ) : StarSubalgebra ℂ (Matrix (K.Path n) (K.Path n) ℂ) where
  carrier := {x | ∀ p q : K.Path n, p.last ≠ q.last → x p q = 0}
  mul_mem' := by
    intro x y hx hy p q hpq
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : p.last = r.last
    · rw [hy r q (hr ▸ hpq), mul_zero]
    · rw [hx p r hr, zero_mul]
  one_mem' := fun p q hpq => Matrix.one_apply_ne fun h => hpq (congrArg Path.last h)
  add_mem' := by
    intro x y hx hy p q hpq
    rw [Matrix.add_apply, hx p q hpq, hy p q hpq, add_zero]
  algebraMap_mem' := by
    intro r p q hpq
    rw [Matrix.algebraMap_matrix_apply]
    exact if_neg fun h => hpq (congrArg Path.last h)
  star_mem' := by
    intro x hx p q hpq
    rw [Matrix.star_apply, hx q p (Ne.symm hpq), star_zero]

variable {K} in
/-- A matrix on paths belongs to the `n`-th level iff its entries vanish at the pairs of paths with
different ends. -/
theorem mem_Level {n : ℕ} {x : Matrix (K.Path n) (K.Path n) ℂ} :
    x ∈ K.Level n ↔ ∀ p q : K.Path n, p.last ≠ q.last → x p q = 0 :=
  Iff.rfl

/-- Each level is finite-dimensional. -/
instance (n : ℕ) : FiniteDimensional ℂ (K.Level n) :=
  Module.Finite.of_injective (K.Level n).subtype.toAlgHom.toLinearMap Subtype.val_injective

/-- The inclusion of a level into the next one: `(inclSucc x) p q = x (init p) (init q)` if `p`
and `q` have the same end point, and `0` otherwise. -/
def inclSucc (n : ℕ) : K.Level n →⋆ₐ[ℂ] K.Level (n + 1) where
  toFun x := ⟨Matrix.of fun p q => if p.last = q.last then x.1 p.init q.init else 0,
    fun _ _ hpq => if_neg hpq⟩
  map_one' := by
    refine Subtype.ext (Matrix.ext fun p q => ?_)
    change (if p.last = q.last then (1 : Matrix (K.Path n) (K.Path n) ℂ) p.init q.init else 0) =
      (1 : Matrix (K.Path (n + 1)) (K.Path (n + 1)) ℂ) p q
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h : p = q
    · rw [if_pos h, if_pos (congrArg Path.last h), if_pos (congrArg Path.init h)]
    · rw [if_neg h]
      split_ifs with h₁ h₂
      · exact absurd (Path.eq_iff_init_last.mpr ⟨h₂, h₁⟩) h
      · rfl
      · rfl
  map_mul' x y := by
    refine Subtype.ext (Matrix.ext fun p q => ?_)
    change (if p.last = q.last then (x.1 * y.1) p.init q.init else 0) =
      ∑ r : K.Path (n + 1), (if p.last = r.last then x.1 p.init r.init else 0) *
        (if r.last = q.last then y.1 r.init q.init else 0)
    rw [sum_path_succ, Matrix.mul_apply]
    have key : ∀ s : K.Path n, (∑ w, if h : K.adj s.last w then
          (if p.last = (s.snoc w h).last then x.1 p.init (s.snoc w h).init else 0) *
            (if (s.snoc w h).last = q.last then y.1 (s.snoc w h).init q.init else 0) else 0) =
        if p.last = q.last then x.1 p.init s * y.1 s q.init else 0 := by
      intro s
      rw [Finset.sum_eq_single p.last]
      · by_cases hs : K.adj s.last p.last
        · rw [dif_pos hs, Path.last_snoc, Path.init_snoc, if_pos rfl, mul_ite, mul_zero]
        · rw [dif_neg hs, mem_Level.mp x.2 p.init s fun h => hs (h ▸ p.adj_init_last), zero_mul,
            ite_self]
      · intro w _ hw
        by_cases hs : K.adj s.last w
        · rw [dif_pos hs, Path.last_snoc, if_neg (Ne.symm hw), zero_mul]
        · rw [dif_neg hs]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun s _ => key s]
    split_ifs
    · rfl
    · rw [Finset.sum_const_zero]
  map_zero' := by
    refine Subtype.ext (Matrix.ext fun p q => ?_)
    change (if p.last = q.last then (0 : ℂ) else 0) = 0
    rw [ite_self]
  map_add' x y := by
    refine Subtype.ext (Matrix.ext fun p q => ?_)
    change (if p.last = q.last then x.1 p.init q.init + y.1 p.init q.init else 0) =
      (if p.last = q.last then x.1 p.init q.init else 0) +
        (if p.last = q.last then y.1 p.init q.init else 0)
    split_ifs
    · rfl
    · rw [add_zero]
  commutes' r := by
    refine Subtype.ext (Matrix.ext fun p q => ?_)
    change (if p.last = q.last then
        (algebraMap ℂ (Matrix (K.Path n) (K.Path n) ℂ) r) p.init q.init else 0) =
      (algebraMap ℂ (Matrix (K.Path (n + 1)) (K.Path (n + 1)) ℂ) r) p q
    rw [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
    by_cases h : p = q
    · rw [if_pos h, if_pos (congrArg Path.last h), if_pos (congrArg Path.init h)]
    · rw [if_neg h]
      split_ifs with h₁ h₂
      · exact absurd (Path.eq_iff_init_last.mpr ⟨h₂, h₁⟩) h
      · rfl
      · rfl
  map_star' x := by
    refine Subtype.ext (Matrix.ext fun p q => ?_)
    change (if p.last = q.last then star (x.1 q.init p.init) else 0) =
      star (if q.last = p.last then x.1 q.init p.init else 0)
    by_cases h : p.last = q.last
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm, star_zero]

/-- The entries of the inclusion of a level in the next: the entry at the initial segments if the
two paths have the same end, and zero otherwise. -/
theorem inclSucc_apply (n : ℕ) (x : K.Level n) (p q : K.Path (n + 1)) :
    (K.inclSucc n x).1 p q = if p.last = q.last then x.1 p.init q.init else 0 :=
  rfl

/-- The inclusion of a level in the next is injective. -/
theorem inclSucc_injective (n : ℕ) : Function.Injective (K.inclSucc n) := by
  intro x y hxy
  refine Subtype.ext (Matrix.ext fun s s' => ?_)
  by_cases h : s.last = s'.last
  · obtain ⟨w, hw⟩ := K.exists_adj s.last
    have h1 := congrArg (fun z : K.Level (n + 1) => z.1 (s.snoc w hw) (s'.snoc w (h ▸ hw))) hxy
    simpa only [inclSucc_apply, Path.last_snoc, Path.init_snoc, if_true] using h1
  · rw [mem_Level.mp x.2 s s' h, mem_Level.mp y.2 s s' h]

/-- The string algebra: the union of the levels. -/
def Alg : Type := StarTower.Limit (fun n => K.Level n) K.inclSucc

/-- The string algebra is a ring. -/
noncomputable instance : Ring K.Alg :=
  inferInstanceAs (Ring (StarTower.Limit (fun n => K.Level n) K.inclSucc))

/-- The string algebra is a star ring. -/
noncomputable instance : StarRing K.Alg :=
  inferInstanceAs (StarRing (StarTower.Limit (fun n => K.Level n) K.inclSucc))

/-- The string algebra is a complex algebra. -/
noncomputable instance : Algebra ℂ K.Alg :=
  inferInstanceAs (Algebra ℂ (StarTower.Limit (fun n => K.Level n) K.inclSucc))

/-- The adjoint of the string algebra is conjugate-linear. -/
instance : StarModule ℂ K.Alg :=
  inferInstanceAs (StarModule ℂ (StarTower.Limit (fun n => K.Level n) K.inclSucc))

/-- The inclusion of a level into the string algebra. -/
noncomputable def ofLevel (n : ℕ) : K.Level n →⋆ₐ[ℂ] K.Alg :=
  StarTower.of (fun n => K.Level n) K.inclSucc n

/-- The maps of the levels into the string algebra are compatible with the inclusions of the levels.
-/
@[simp]
theorem ofLevel_inclSucc (n : ℕ) (x : K.Level n) :
    K.ofLevel (n + 1) (K.inclSucc n x) = K.ofLevel n x :=
  StarTower.of_f (fun n => K.Level n) K.inclSucc n x

/-- The map of a level into the string algebra is injective. -/
theorem ofLevel_injective (n : ℕ) : Function.Injective (K.ofLevel n) :=
  StarTower.of_injective (fun n => K.Level n) K.inclSucc K.inclSucc_injective n

/-- Every element of the string algebra comes from some level. -/
theorem exists_ofLevel (x : K.Alg) : ∃ (n : ℕ) (y : K.Level n), K.ofLevel n y = x :=
  StarTower.exists_of (fun n => K.Level n) K.inclSucc x

/-- Two elements of the string algebra lie in one level. -/
theorem exists_ofLevel₂ (x y : K.Alg) :
    ∃ (n : ℕ) (a b : K.Level n), K.ofLevel n a = x ∧ K.ofLevel n b = y :=
  StarTower.exists_of₂ (fun n => K.Level n) K.inclSucc x y

/-- The levels as subalgebras of the string algebra. -/
noncomputable def level (n : ℕ) : StarSubalgebra ℂ K.Alg := (K.ofLevel n).range

variable {K} in
/-- An element of the string algebra is in `K.level n` iff it is the image of an element of the
`n`-th level. -/
theorem mem_level_iff {n : ℕ} {x : K.Alg} : x ∈ K.level n ↔ ∃ y, K.ofLevel n y = x :=
  Iff.rfl

/-- The image of an element of the `n`-th level lies in `K.level n`. -/
theorem ofLevel_mem_level (n : ℕ) (y : K.Level n) : K.ofLevel n y ∈ K.level n :=
  ⟨y, rfl⟩

/-- The levels `K.level n` of the string algebra increase with `n`. -/
theorem level_mono : Monotone K.level :=
  StarTower.level_mono (fun n => K.Level n) K.inclSucc

/-- Every element of the string algebra lies in some `K.level n`. -/
theorem exists_mem_level (x : K.Alg) : ∃ n, x ∈ K.level n :=
  StarTower.exists_mem_level (fun n => K.Level n) K.inclSucc x

/-- Each `K.level n` is finite-dimensional. -/
instance (n : ℕ) : FiniteDimensional ℂ (K.level n) :=
  StarTower.finiteDimensional_level (fun n => K.Level n) K.inclSucc n

/-! ### The vertex projections -/

/-- The projection of the paths that start at `v` (an element of level `0`; zero if `v` is not an
initial vertex). -/
noncomputable def vertexProj (v : K.V) : K.Alg :=
  K.ofLevel 0 ⟨Matrix.of fun p q => if p = q ∧ p.1 0 = v then 1 else 0,
    fun _ _ hpq => if_neg fun h => hpq (congrArg Path.last h.1)⟩

/-- The vertex projections are idempotent, and two distinct ones have product zero. -/
theorem vertexProj_mul_vertexProj (v w : K.V) :
    K.vertexProj v * K.vertexProj w = if v = w then K.vertexProj v else 0 := by
  unfold vertexProj
  rw [← map_mul, ← map_zero (K.ofLevel 0), ← apply_ite (K.ofLevel 0)]
  congr 1
  refine Subtype.ext (Matrix.ext fun p q => ?_)
  change ∑ r : K.Path 0, (if p = r ∧ p.1 0 = v then (1 : ℂ) else 0) *
      (if r = q ∧ r.1 0 = w then 1 else 0) =
    (if v = w then (⟨Matrix.of fun p q => if p = q ∧ p.1 0 = v then 1 else 0,
      fun _ _ hpq => if_neg fun h => hpq (congrArg Path.last h.1)⟩ : K.Level 0) else 0).1 p q
  rw [Finset.sum_eq_single p (fun r _ hr => by rw [if_neg fun h => hr h.1.symm, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hw : v = w
  · subst hw
    rw [if_pos rfl]
    change _ = if p = q ∧ p.1 0 = v then (1 : ℂ) else 0
    by_cases hv : p.1 0 = v <;> by_cases hpq : p = q <;> simp [hv, hpq]
  · rw [if_neg hw]
    change _ = (0 : ℂ)
    by_cases hv : p.1 0 = v
    · have h2 : ¬ (p = q ∧ p.1 0 = w) := fun h => hw (hv.symm.trans h.2)
      rw [if_neg h2, mul_zero]
    · have h1 : ¬ (p = p ∧ p.1 0 = v) := fun h => hv h.2
      rw [if_neg h1, zero_mul]

/-- The vertex projections are self-adjoint. -/
theorem star_vertexProj (v : K.V) : star (K.vertexProj v) = K.vertexProj v := by
  unfold vertexProj
  rw [← map_star]
  congr 1
  refine Subtype.ext (Matrix.ext fun p q => ?_)
  change star (if q = p ∧ q.1 0 = v then (1 : ℂ) else 0) = if p = q ∧ p.1 0 = v then 1 else 0
  by_cases hpq : p = q
  · subst hpq
    split_ifs <;> simp
  · have h1 : ¬ (q = p ∧ q.1 0 = v) := fun h => hpq h.1.symm
    have h2 : ¬ (p = q ∧ p.1 0 = v) := fun h => hpq h.1
    rw [if_neg h1, if_neg h2, star_zero]

/-- The vertex projections sum to one. -/
theorem sum_vertexProj : ∑ v, K.vertexProj v = 1 := by
  unfold vertexProj
  rw [← map_sum, ← map_one (K.ofLevel 0)]
  congr 1
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Matrix.ext fun p q => ?_
  rw [Matrix.sum_apply]
  change ∑ v, (if p = q ∧ p.1 0 = v then (1 : ℂ) else 0) =
    (1 : Matrix (K.Path 0) (K.Path 0) ℂ) p q
  rw [Matrix.one_apply]
  by_cases hpq : p = q
  · rw [if_pos hpq, Finset.sum_eq_single (p.1 0) (fun v _ hv => if_neg fun h => hv h.2.symm)
      (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨hpq, rfl⟩]
  · rw [if_neg hpq]
    exact Finset.sum_eq_zero fun v _ => if_neg fun h => hpq h.1

/-! ### The matrix units -/

variable {K} in
/-- The matrix unit of the level `n` between two paths with the same end point. -/
def levelUnit {n : ℕ} (p q : K.Path n) (h : p.last = q.last) : K.Level n :=
  ⟨Matrix.single p q 1, fun p' q' hpq => by
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hpq h⟩

/-- The matrix units of all levels, partial isometries of the string algebra. -/
def units : Set K.Alg :=
  {x | ∃ (n : ℕ) (p q : K.Path n) (h : p.last = q.last), x = K.ofLevel n (levelUnit p q h)}

/-- For `x` in `K.units`, the element `star x * x` is idempotent. -/
theorem units_idem {x : K.Alg} (hx : x ∈ K.units) :
    star x * x * (star x * x) = star x * x := by
  obtain ⟨n, p, q, h, rfl⟩ := hx
  rw [← map_star, ← map_mul, ← map_mul]
  congr 1
  refine Subtype.ext ?_
  change star (Matrix.single p q (1 : ℂ)) * Matrix.single p q 1 *
      (star (Matrix.single p q (1 : ℂ)) * Matrix.single p q 1) =
    star (Matrix.single p q (1 : ℂ)) * Matrix.single p q 1
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, Matrix.single_mul_single_same,
    Matrix.single_mul_single_same]
  simp

end StringGraph

end Subfactor
