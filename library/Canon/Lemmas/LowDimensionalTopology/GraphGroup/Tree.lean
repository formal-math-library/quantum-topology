/-
The tree of a graph of groups.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Action
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Parent
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The tree of a graph of groups

The vertices of the tree are the cosets of the vertex groups in the group of the graph.  A dart
`d` joins the coset of `x` at its start to the coset of `x * d` at its end.  By the normal forms
a vertex is the same as a reduced list of steps from the root, and its neighbour towards the root
drops the last step, so the graph is a tree.  Each edge has one dart, hence nothing inverts an
edge, and the elements fixing an edge come from the subgroup of its dart.

## Main definitions

* `LowDimensionalTopology.GraphGroup.Vertex`, `LowDimensionalTopology.GraphGroup.tree`.

## Main results

* `LowDimensionalTopology.GraphGroup.isTree_tree`, `LowDimensionalTopology.GraphGroup.tree_adj_iff`.
* `LowDimensionalTopology.GraphGroup.smul_ne_of_adj`: no inversions.
* `LowDimensionalTopology.GraphGroup.dart_unique`, `LowDimensionalTopology.GraphGroup.dart_coset_eq_iff`: the edges
  at a vertex.
-/

noncomputable section

open Symplectic.GromovCompactness (IsRootedBy parentGraph)

namespace LowDimensionalTopology.GraphGroup

universe u

variable {K : Type u} [_root_.Group K] {V D : Type} (Γ : GraphGroup K V D)

/-- The reduced lists of steps from the root. -/
abbrev Steps : Type u := {l : List (K × D) // Γ.IsReducedPath Γ.root l}

/-- The cosets of the vertex groups. -/
abbrev Vertex : Type u := Σ v : V, Γ.Group ⧸ (Γ.vert v).range

/-- The vertex at the end of a list of steps. -/
def endVertex (l : List (K × D)) : Γ.Vertex :=
  ⟨Γ.endPoint Γ.root l, (Γ.value Γ.root l 1 : Γ.Group)⟩

/-- Equality of cosets of vertex groups. -/
theorem vertex_eq_iff {v w : V} {x y : Γ.Group} :
    (⟨v, (x : Γ.Group)⟩ : Γ.Vertex) = ⟨w, (y : Γ.Group)⟩ ↔
      v = w ∧ x⁻¹ * y ∈ (Γ.vert v).range := by
  constructor
  · intro h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact ⟨rfl, QuotientGroup.eq.1 (eq_of_heq h)⟩
  · rintro ⟨rfl, h⟩
    rw [QuotientGroup.eq.2 h]

/-- The last vertex after one more step. -/
theorem endPoint_concat (v : V) (l : List (K × D)) (p : K × D) :
    Γ.endPoint v (l ++ [p]) = Γ.tgt p.2 := by
  induction l generalizing v with
  | nil => rfl
  | cons q l ih => exact ih _

/-- The value after one more step. -/
theorem value_concat (v : V) (l : List (K × D)) (p : K × D) :
    Γ.value v (l ++ [p]) 1 = Γ.value v l 1 * Γ.vertOf (Γ.endPoint v l) p.1 * Γ.dart p.2 := by
  induction l generalizing v with
  | nil => simp [value, endPoint, vertOf_one]
  | cons q l ih => simp [value, endPoint, ih, mul_assoc]

/-- Reduced lists with one more step. -/
theorem isReducedPath_concat {v : V} {l : List (K × D)} {p : K × D} :
    Γ.IsReducedPath v (l ++ [p]) ↔ Γ.IsReducedPath v l ∧ Γ.src p.2 = Γ.endPoint v l ∧
      p.1 ∈ Γ.grp (Γ.endPoint v l) ∧ Γ.rep p.2 p.1 = p.1 ∧
        ∀ q ∈ l.getLast?, p.2 = Γ.rev q.2 → p.1 ≠ 1 := by
  induction l generalizing v with
  | nil => simp [IsReducedPath, endPoint]
  | cons q l ih =>
    cases l with
    | nil => simp [IsReducedPath, endPoint]; tauto
    | cons r l =>
      have h : (q :: r :: l).getLast? = (r :: l).getLast? := by simp
      rw [List.cons_append, h]
      simp only [IsReducedPath, endPoint] at ih ⊢
      rw [ih]
      simp only [List.cons_append, List.head?_cons]
      tauto

/-- Reduced lists stay reduced without their last step. -/
theorem isReducedPath_dropLast {v : V} {l : List (K × D)} (h : Γ.IsReducedPath v l) :
    Γ.IsReducedPath v l.dropLast := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', p, rfl⟩
  · exact h
  · rw [List.concat_eq_append] at h ⊢
    rw [List.dropLast_concat]
    exact (Γ.isReducedPath_concat.1 h).1

/-- **A vertex is the same as a reduced list of steps from the root.** -/
theorem endVertex_bijective : Function.Bijective fun l : Γ.Steps => Γ.endVertex l.1 := by
  constructor
  · rintro ⟨l, hl⟩ ⟨l', hl'⟩ h
    obtain ⟨he, g, hg⟩ := Γ.vertex_eq_iff.1 h
    have hw : Γ.IsNormal Γ.root (l, g.1) := ⟨hl, g.2⟩
    have hw' : Γ.IsNormal Γ.root (l', 1) := ⟨hl', one_mem _⟩
    have hv : Γ.wordValue ⟨_, hw⟩ = Γ.wordValue ⟨_, hw'⟩ := by
      show Γ.value _ l g.1 = Γ.value _ l' 1
      rw [← one_mul g.1, Γ.value_mul (one_mem _) g.2, Γ.vertOf_mem g.2, hg, mul_inv_cancel_left]
    have e := Γ.value_bijective.1 (a₁ := ⟨_, hw⟩) (a₂ := ⟨_, hw'⟩) (Prod.ext he hv)
    exact Subtype.ext (congrArg (fun w => w.1.1) e)
  · rintro ⟨v, x⟩
    induction x using QuotientGroup.induction_on with | H x =>
    obtain ⟨⟨⟨l, k⟩, hl, hk⟩, hw⟩ := Γ.value_bijective.2 (v, x)
    obtain ⟨he, hx⟩ := Prod.ext_iff.1 hw
    simp only [wordEnd, wordValue] at he hx
    subst he hx
    refine ⟨⟨l, hl⟩, Γ.vertex_eq_iff.2 ⟨rfl, ⟨k, hk⟩, ?_⟩⟩
    rw [eq_inv_mul_iff_mul_eq, ← Γ.vertOf_mem hk, ← Γ.value_mul (one_mem _) hk, one_mul]

/-- The steps of a vertex. -/
def steps (a : Γ.Vertex) : Γ.Steps := (Equiv.ofBijective _ Γ.endVertex_bijective).symm a

/-- The steps of a vertex end there. -/
theorem endVertex_steps (a : Γ.Vertex) : Γ.endVertex (Γ.steps a).1 = a :=
  (Equiv.ofBijective _ Γ.endVertex_bijective).apply_symm_apply a

/-- The steps of the end of reduced steps. -/
theorem steps_endVertex {l : List (K × D)} (h : Γ.IsReducedPath Γ.root l) :
    (Γ.steps (Γ.endVertex l)).1 = l :=
  congrArg Subtype.val ((Equiv.ofBijective _ Γ.endVertex_bijective).symm_apply_apply ⟨l, h⟩)

/-- The neighbour towards the root. -/
def lower (a : Γ.Vertex) : Γ.Vertex := Γ.endVertex (Γ.steps a).1.dropLast

/-- **The tree of the graph of groups.** -/
def tree : SimpleGraph Γ.Vertex := parentGraph Γ.lower (Γ.endVertex [])

/-- Away from the root the neighbour towards the root has fewer steps. -/
theorem isRootedBy_lower :
    IsRootedBy Γ.lower (Γ.endVertex []) fun a => (Γ.steps a).1.length := fun a ha => by
  have hne : (Γ.steps a).1 ≠ [] := fun e => ha (by rw [← Γ.endVertex_steps a, e])
  have hlen := List.length_pos_of_ne_nil hne
  simp only [lower, Γ.steps_endVertex (Γ.isReducedPath_dropLast (Γ.steps a).2),
      List.length_dropLast]
  omega

/-- **It is a tree.** -/
theorem isTree_tree : Γ.tree.IsTree := Γ.isRootedBy_lower.isTree

/-- The neighbours in terms of steps. -/
theorem tree_adj_iff_steps {a b : Γ.Vertex} :
    Γ.tree.Adj a b ↔ (∃ p, (Γ.steps b).1 = (Γ.steps a).1 ++ [p]) ∨
      ∃ p, (Γ.steps a).1 = (Γ.steps b).1 ++ [p] := by
  have key : ∀ a b : Γ.Vertex, a ≠ Γ.endVertex [] ∧ Γ.lower a = b ↔
      ∃ p, (Γ.steps a).1 = (Γ.steps b).1 ++ [p] := fun a b => by
    constructor
    · rintro ⟨hne, rfl⟩
      rcases List.eq_nil_or_concat (Γ.steps a).1 with h | ⟨l, p, h⟩
      · exact absurd (by rw [← Γ.endVertex_steps a, h]) hne
      · refine ⟨p, ?_⟩
        rw [lower, Γ.steps_endVertex (Γ.isReducedPath_dropLast (Γ.steps a).2), h]
        simp [List.concat_eq_append]
    · rintro ⟨p, hp⟩
      refine ⟨fun e => ?_, ?_⟩
      · rw [e, Γ.steps_endVertex (l := []) trivial] at hp
        simp at hp
      · rw [lower, hp, List.dropLast_concat, Γ.endVertex_steps]
  rw [tree, Γ.isRootedBy_lower.adj_iff, key, key, or_comm]

/-- **The neighbour along a dart**: a coset of the dart's subgroup either goes one step back, or
adds a step with its representative. -/
theorem dart_step (l : Γ.Steps) {d : D} (hd : Γ.src d = Γ.endPoint Γ.root l.1) {g : K}
    (hg : g ∈ Γ.grp (Γ.src d)) {b : Γ.Vertex}
    (hb : b = ⟨Γ.tgt d, (Γ.value Γ.root l.1 1 * Γ.vertOf (Γ.src d) g * Γ.dart d : Γ.Group)⟩) :
    (g ∈ Γ.edge d ∧ ∃ p, l.1 = (Γ.steps b).1 ++ [p] ∧ d = Γ.rev p.2) ∨
      (Γ.steps b).1 = l.1 ++ [(Γ.rep d g, d)] := by
  obtain ⟨l, hl⟩ := l
  have hr := Γ.rep_inv_mul d g
  set e := (Γ.rep d g)⁻¹ * g with he
  have hcoset : Γ.vertOf (Γ.src d) g * Γ.dart d =
      Γ.vertOf (Γ.src d) (Γ.rep d g) * Γ.dart d * Γ.vert (Γ.tgt d) ⟨_, Γ.tr_mem_grp hr⟩ := by
    rw [mul_assoc, ← Γ.vert_mul_dart hr, ← mul_assoc, ← Γ.vertOf_mem (Γ.edge_le _ hr),
      ← Γ.vertOf_mul (Γ.rep_mem hg) (Γ.edge_le _ hr), mul_inv_cancel_left]
  by_cases hback : g ∈ Γ.edge d ∧ ∃ p, l.getLast? = some p ∧ d = Γ.rev p.2
  · obtain ⟨hge, p, hp, hdp⟩ := hback
    obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 hp
    refine Or.inl ⟨hge, p, ?_, hdp⟩
    obtain ⟨hl', hsrc, hpm, -, -⟩ := Γ.isReducedPath_concat.1 hl
    suffices b = Γ.endVertex l' by rw [this, Γ.steps_endVertex hl']
    subst hdp
    have hrep : Γ.rep (Γ.rev p.2) g = 1 := Γ.rep_of_mem hge
    rw [hb]
    refine Γ.vertex_eq_iff.2 ⟨(Γ.tgt_rev p.2).trans hsrc, ?_⟩
    have hmem : ∀ (v : V) (a : K), Γ.tgt (Γ.rev p.2) = v → a ∈ Γ.grp v →
        Γ.vertOf v a ∈ (Γ.vert (Γ.tgt (Γ.rev p.2))).range := fun v a hv ha => by
      subst hv
      exact ⟨⟨a, ha⟩, (Γ.vertOf_mem ha).symm⟩
    rw [Γ.value_concat, mul_assoc (Γ.value Γ.root l' 1 * _ * _), hcoset, hrep, vertOf_one, one_mul,
      Γ.dart_rev]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    refine mul_mem (inv_mem ⟨_, rfl⟩) ?_
    have h1 := hmem _ _ ((Γ.tgt_rev p.2).trans hsrc) hpm
    simpa [Γ.dart_rev] using inv_mem h1
  · refine Or.inr ?_
    have hnew : Γ.IsReducedPath Γ.root (l ++ [(Γ.rep d g, d)]) := by
      refine Γ.isReducedPath_concat.2 ⟨hl, hd, hd ▸ Γ.rep_mem hg, Γ.rep_rep d g, ?_⟩
      exact fun q hq hdq h1 => hback ⟨Γ.mem_of_rep_eq_one h1, q, hq, hdq⟩
    suffices b = Γ.endVertex (l ++ [(Γ.rep d g, d)]) by rw [this, Γ.steps_endVertex hnew]
    rw [hb]
    refine Γ.vertex_eq_iff.2 ⟨(Γ.endPoint_concat Γ.root l (Γ.rep d g, d)).symm, ?_⟩
    rw [Γ.value_concat, ← hd, mul_assoc (Γ.value _ _ _), hcoset]
    exact ⟨⟨_, Γ.tr_mem_grp hr⟩⁻¹, by rw [map_inv]; group⟩

/-- Every coset at the start of a dart comes from steps and an element there. -/
theorem exists_steps (d : D) (x : Γ.Group) :
    ∃ l : Γ.Steps, ∃ g ∈ Γ.grp (Γ.src d), Γ.steps ⟨Γ.src d, (x : Γ.Group)⟩ = l ∧
      Γ.src d = Γ.endPoint Γ.root l.1 ∧ x = Γ.value Γ.root l.1 1 * Γ.vertOf (Γ.src d) g := by
  obtain ⟨he, g, hg⟩ := Γ.vertex_eq_iff.1 (Γ.endVertex_steps ⟨Γ.src d, (x : Γ.Group)⟩)
  have key : ∀ (v : V), Γ.endPoint Γ.root (Γ.steps ⟨Γ.src d, (x : Γ.Group)⟩).1 = v →
      g.1 ∈ Γ.grp v ∧
        x = Γ.value Γ.root (Γ.steps ⟨Γ.src d, (x : Γ.Group)⟩).1 1 * Γ.vertOf v g.1 := by
    rintro v rfl
    exact ⟨g.2, by rw [Γ.vertOf_mem g.2, hg, mul_inv_cancel_left]⟩
  exact ⟨_, g.1, (key _ he).1, rfl, he.symm, (key _ he).2⟩

/-- **Adjacency**: the cosets of `x` and of `x * d`. -/
theorem tree_adj_iff {a b : Γ.Vertex} :
    Γ.tree.Adj a b ↔ ∃ d, ∃ x : Γ.Group,
      a = ⟨Γ.src d, (x : Γ.Group)⟩ ∧ b = ⟨Γ.tgt d, (x * Γ.dart d : Γ.Group)⟩ := by
  constructor
  · intro h
    have key : ∀ a b : Γ.Vertex, (∃ p, (Γ.steps b).1 = (Γ.steps a).1 ++ [p]) → ∃ d, ∃ x : Γ.Group,
        a = ⟨Γ.src d, (x : Γ.Group)⟩ ∧ b = ⟨Γ.tgt d, (x * Γ.dart d : Γ.Group)⟩ := by
      rintro a b ⟨p, hp⟩
      obtain ⟨-, hsrc, hpm, -, -⟩ := Γ.isReducedPath_concat.1 (hp ▸ (Γ.steps b).2)
      refine ⟨p.2, Γ.value Γ.root (Γ.steps a).1 1 * Γ.vertOf (Γ.src p.2) p.1, ?_, ?_⟩
      · conv_lhs => rw [← Γ.endVertex_steps a]
        refine Γ.vertex_eq_iff.2 ⟨hsrc.symm, ?_⟩
        rw [inv_mul_cancel_left, hsrc, Γ.vertOf_mem hpm]
        exact ⟨_, rfl⟩
      · conv_lhs => rw [← Γ.endVertex_steps b, hp]
        refine Γ.vertex_eq_iff.2 ⟨Γ.endPoint_concat _ _ _, ?_⟩
        rw [Γ.value_concat, hsrc, inv_mul_cancel]
        exact one_mem _
    rcases Γ.tree_adj_iff_steps.1 h with h | h
    · exact key a b h
    · obtain ⟨d, x, hb, ha⟩ := key b a h
      exact ⟨Γ.rev d, x * Γ.dart d, ha,
        hb.trans (Γ.vertex_eq_iff.2 ⟨(Γ.tgt_rev d).symm, by simp [Γ.dart_rev]⟩)⟩
  · rintro ⟨d, x, rfl, rfl⟩
    obtain ⟨l, g, hg, hl, he, rfl⟩ := Γ.exists_steps d x
    rw [tree_adj_iff_steps, hl]
    rcases Γ.dart_step l he hg rfl with ⟨-, p, hp, -⟩ | h
    · exact Or.inr ⟨p, hp⟩
    · exact Or.inl ⟨_, h⟩

/-- The action keeps adjacency. -/
theorem tree_adj_smul (g : Γ.Group) {a b : Γ.Vertex} (h : Γ.tree.Adj a b) :
    Γ.tree.Adj (g • a) (g • b) := by
  obtain ⟨d, x, rfl, rfl⟩ := Γ.tree_adj_iff.1 h
  exact Γ.tree_adj_iff.2 ⟨d, g * x, rfl, by rw [mul_assoc]; rfl⟩

/-- **An edge has one dart.** -/
theorem dart_unique {d d' : D} {x x' : Γ.Group}
    (ha : (⟨Γ.src d, (x : Γ.Group)⟩ : Γ.Vertex) = ⟨Γ.src d', (x' : Γ.Group)⟩)
    (hb : (⟨Γ.tgt d, (x * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) =
      ⟨Γ.tgt d', (x' * Γ.dart d' : Γ.Group)⟩) :
    d = d' := by
  obtain ⟨l, g, hg, hl, he, rfl⟩ := Γ.exists_steps d x
  obtain ⟨l', g', hg', hl', he', rfl⟩ := Γ.exists_steps d' x'
  obtain rfl : l = l' := hl.symm.trans ((congrArg Γ.steps ha).trans hl')
  rcases Γ.dart_step l he hg rfl with ⟨-, p, hp, hd⟩ | h <;>
    rcases Γ.dart_step l he' hg' hb with ⟨-, p', hp', hd'⟩ | h'
  · rw [hd, hd', List.singleton_inj.1 (List.append_cancel_left (hp.symm.trans hp'))]
  · exact absurd (congrArg List.length (hp.trans (congrArg (· ++ [p]) h'))) (by simp)
  · exact absurd (congrArg List.length (hp'.trans (congrArg (· ++ [p']) h))) (by simp)
  · exact congrArg Prod.snd (List.singleton_inj.1 (List.append_cancel_left (h.symm.trans h')))

/-- **No element inverts an edge.** -/
theorem smul_ne_of_adj (g : Γ.Group) {a b : Γ.Vertex} (h : Γ.tree.Adj a b) (ha : g • a = b) :
    g • b ≠ a := fun hb => by
  obtain ⟨d, x, rfl, rfl⟩ := Γ.tree_adj_iff.1 h
  have hb' : (⟨Γ.tgt (Γ.rev d), (x * Γ.dart d * Γ.dart (Γ.rev d) : Γ.Group)⟩ : Γ.Vertex) =
      ⟨Γ.src d, (x : Γ.Group)⟩ := Γ.vertex_eq_iff.2 ⟨Γ.tgt_rev d, by simp [Γ.dart_rev]⟩
  refine Γ.rev_ne d (Γ.dart_unique (x := x * Γ.dart d) (x' := g * x) ha.symm ?_)
  exact hb'.trans (hb.symm.trans (by rw [mul_assoc]; rfl))

/-- **Cosets of a dart's subgroup give different neighbours.** -/
theorem dart_coset_eq_iff {d : D} (x : Γ.Group) {g g' : K} (hg : g ∈ Γ.grp (Γ.src d))
    (hg' : g' ∈ Γ.grp (Γ.src d)) :
    (⟨Γ.tgt d, (x * Γ.vertOf (Γ.src d) g * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) =
      ⟨Γ.tgt d, (x * Γ.vertOf (Γ.src d) g' * Γ.dart d : Γ.Group)⟩ ↔ g⁻¹ * g' ∈ Γ.edge d := by
  constructor
  · intro h
    obtain ⟨l, g₀, hg₀, hl, he, rfl⟩ := Γ.exists_steps d x
    rw [mul_assoc _ (Γ.vertOf (Γ.src d) g₀), mul_assoc _ (Γ.vertOf (Γ.src d) g₀),
      ← Γ.vertOf_mul hg₀ hg, ← Γ.vertOf_mul hg₀ hg'] at h
    rw [show g⁻¹ * g' = (g₀ * g)⁻¹ * (g₀ * g') by group]
    rcases Γ.dart_step l he (mul_mem hg₀ hg) rfl with ⟨h1, p, hp, -⟩ | h1 <;>
      rcases Γ.dart_step l he (mul_mem hg₀ hg') h with ⟨h2, p', hp', -⟩ | h2
    · exact mul_mem (inv_mem h1) h2
    · exact absurd (congrArg List.length (hp.trans (congrArg (· ++ [p]) h2))) (by simp)
    · exact absurd (congrArg List.length (hp'.trans (congrArg (· ++ [p']) h1))) (by simp)
    · have e := congrArg Prod.fst
          (List.singleton_inj.1 (List.append_cancel_left (h1.symm.trans h2)))
      have q := Γ.rep_inv_mul d (g₀ * g')
      rw [← (show Γ.rep d (g₀ * g) = Γ.rep d (g₀ * g') from e)] at q
      have q' := Γ.rep_inv_mul d (g₀ * g)
      have := mul_mem (inv_mem q') q
      simpa [mul_assoc] using this
  · intro h
    refine Γ.vertex_eq_iff.2 ⟨rfl, ⟨Γ.tr d (g⁻¹ * g'), Γ.tr_mem_grp h⟩, ?_⟩
    have e := Γ.vert_mul_dart h
    rw [← Γ.vertOf_mem (Γ.edge_le _ h)] at e
    rw [show Γ.vertOf (Γ.src d) g' = Γ.vertOf (Γ.src d) g * Γ.vertOf (Γ.src d) (g⁻¹ * g') by
      rw [← Γ.vertOf_mul hg (Γ.edge_le _ h), mul_inv_cancel_left],
      mul_assoc x _ (Γ.dart d), mul_assoc x _ (Γ.dart d), mul_assoc (Γ.vertOf _ g) _ (Γ.dart d), e]
    group

end LowDimensionalTopology.GraphGroup
