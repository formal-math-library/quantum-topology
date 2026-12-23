/-
Frames of simple boxes: the data from which a planar algebra is mapped to the loops of a graph.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Act
import Canon.Lemmas.PlanarAlgebra.Embedding.Walks

/-!
# Edge frames

A frame for a subfactor planar algebra in the calculus of cups, caps and insertions consists of
finitely many simple projections, one for each vertex of a graph, and of an orthonormal family
of boxes for its darts, from the projection at the target into the projection at the source
with one string added, which is complete at every vertex.  The boxes along a walk form an
orthonormal basis of the boxes between the projections at its ends.

## Main definitions

* `PlanarEmbedding.EdgeFrame`: the data.
* `PlanarEmbedding.EdgeFrame.pathVec`: the box of a walk.
* `PlanarEmbedding.EdgeFrame.pair`: the coefficient of a box at a walk.

## Main results

* `PlanarEmbedding.EdgeFrame.pair_pathVec`: the boxes of walks are orthonormal.
* `PlanarEmbedding.EdgeFrame.eq_sum_pair`: they span.
-/

noncomputable section

namespace PlanarEmbedding

open DartWalk Finset

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

/-- Changing the number of marked points along an equation. -/
theorem SliceCalculus.mem_of_eq (K : SliceCalculus W) {s : Bool} {m n : ℕ} {x : W s}
    (h : x ∈ K.gr s m) (e : m = n) : x ∈ K.gr s n :=
  e ▸ h

/-- Simple projections at the vertices of a graph and an orthonormal, complete family of boxes
for its darts. -/
structure EdgeFrame (K : SubfactorCalculus W) (V E : Type*) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] where
  /-- The source of a dart. -/
  src : E → V
  /-- The target of a dart. -/
  tgt : E → V
  /-- The opposite dart. -/
  rev : E → E
  rev_rev : ∀ e, rev (rev e) = e
  src_rev : ∀ e, src (rev e) = tgt e
  /-- The depth of a vertex. -/
  dep : V → ℕ
  /-- The weight of a vertex. -/
  lam : V → ℝ
  lam_pos : ∀ v, 0 < lam v
  /-- The projection of a vertex. -/
  proj : V → W false
  /-- The box of a dart. -/
  edge : E → W false
  dep_parity : ∀ e, Even (dep (src e) + 1 + dep (tgt e))
  proj_mem : ∀ v, proj v ∈ K.gr false (dep v + dep v)
  adj_proj : ∀ v, K.adj (proj v) = proj v
  proj_act : ∀ v, K.act (dep v) (dep v) (proj v) (proj v) = proj v
  trace_proj : ∀ v, K.coeff (K.contract 0 (dep v) (proj v)) = (lam v : ℂ)
  schur : ∀ v w (x : W false), Even (dep v + dep w) → x ∈ K.gr false (dep v + dep w) →
    K.act (dep v) (dep v) (proj v) x = x → K.act (dep v) (dep w) x (proj w) = x → v ≠ w → x = 0
  scalar : ∀ v (x : W false), x ∈ K.gr false (dep v + dep v) →
    K.act (dep v) (dep v) (proj v) x = x → K.act (dep v) (dep v) x (proj v) = x →
    x = (K.coeff (K.contract 0 (dep v) x) / (lam v : ℂ)) • proj v
  edge_mem : ∀ e, edge e ∈ K.gr false (dep (src e) + 1 + dep (tgt e))
  proj_edge : ∀ e, K.act (dep (src e)) (dep (src e)) (proj (src e)) (edge e) = edge e
  edge_proj : ∀ e, K.act (dep (src e) + 1) (dep (tgt e)) (edge e) (proj (tgt e)) = edge e
  orth : ∀ e f, src e = src f → e ≠ f →
    K.act (dep (tgt e)) (dep (src e) + 1) (K.adj (edge e)) (edge f) = 0
  norm : ∀ e, K.act (dep (tgt e)) (dep (src e) + 1) (K.adj (edge e)) (edge e) = proj (tgt e)
  complete : ∀ v, ∑ e with src e = v,
      K.act (dep v + 1) (dep (tgt e)) (edge e) (K.adj (edge e)) = K.cup (dep v) (proj v)
  edge_rev : ∀ e,
    edge (rev e) = (Real.sqrt (lam (src e) / lam (tgt e)) : ℂ) • K.adj (edge e)

namespace EdgeFrame

variable {K : SubfactorCalculus W} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [DecidableEq E] (F : EdgeFrame K V E)

/-- The opposite dart ends at the source. -/
theorem tgt_rev (e : E) : F.tgt (F.rev e) = F.src e := by
  rw [← F.src_rev, F.rev_rev]

/-- Reflection of the box of a dart is a multiple of the box of the opposite dart. -/
theorem adj_edge (e : E) :
    K.adj (F.edge e) = (Real.sqrt (F.lam (F.tgt e) / F.lam (F.src e)) : ℂ) • F.edge (F.rev e) := by
  rw [F.edge_rev, smul_smul, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (div_pos (F.lam_pos _) (F.lam_pos _)).le]
  have h : F.lam (F.tgt e) / F.lam (F.src e) * (F.lam (F.src e) / F.lam (F.tgt e)) = 1 := by
    field_simp [(F.lam_pos (F.src e)).ne', (F.lam_pos (F.tgt e)).ne']
  rw [h, Real.sqrt_one, Complex.ofReal_one, one_smul]

/-- The reflected box of a dart has the points of the box. -/
theorem adj_edge_mem (e : E) :
    K.adj (F.edge e) ∈ K.gr false (F.dep (F.tgt e) + (F.dep (F.src e) + 1)) :=
  K.mem_of_eq (K.adj_mem (F.edge_mem e)) (by omega)

/-- The reflected box of a dart is absorbed by the projection at the target. -/
theorem proj_adj_edge (e : E) :
    K.act (F.dep (F.tgt e)) (F.dep (F.tgt e)) (F.proj (F.tgt e)) (K.adj (F.edge e)) =
      K.adj (F.edge e) := by
  conv_rhs => rw [← F.edge_proj e, K.adj_act ⟨_, rfl⟩ (F.edge_mem e) (F.proj_mem _),
    F.adj_proj]

/-- The weights form an eigenvector of the adjacency matrix with the loop value as eigenvalue. -/
theorem eigen (v : V) : ∑ e with F.src e = v, F.lam (F.tgt e) = K.δ * F.lam v := by
  have h := congrArg (K.coeff ∘ₗ K.contract 0 (F.dep v + 1)) (F.complete v)
  rw [map_sum] at h
  simp only [LinearMap.comp_apply] at h
  have hterm : ∀ e ∈ ({e | F.src e = v} : Finset E),
      K.coeff (K.contract 0 (F.dep v + 1)
        (K.act (F.dep v + 1) (F.dep (F.tgt e)) (F.edge e) (K.adj (F.edge e)))) =
        (F.lam (F.tgt e) : ℂ) := by
    intro e he
    obtain rfl : F.src e = v := (Finset.mem_filter.mp he).2
    rw [K.contract_act_comm (F.dep_parity e) (F.edge_mem e) (F.adj_edge_mem e), F.norm,
      F.trace_proj]
  rw [Finset.sum_congr rfl hterm, K.contract_add (F.dep v) 1 0 (K.cup (F.dep v) (F.proj v)),
    Nat.zero_add, SliceCalculus.contract_succ, SliceCalculus.contract_zero,
    K.cap_cup_self (F.proj_mem v) (Nat.le_add_right _ _), map_smul, map_smul, F.trace_proj,
    smul_eq_mul] at h
  exact_mod_cast h

/-! ### Boxes absorbed by the projections at two vertices -/

/-- The box `X` of `n` strings between the projections at `v` and `w` is absorbed by both. -/
def Between (v w : V) (n : ℕ) (X : W false) : Prop :=
  X ∈ K.gr false (F.dep v + n + F.dep w) ∧
    K.act (F.dep v) (F.dep v) (F.proj v) X = X ∧
    K.act (F.dep w) (F.dep w) (F.proj w) (K.adj X) = K.adj X

/-- The coefficient of a box at a walk from `v`. -/
def pair : V → List E → (W false →ₗ[ℂ] ℂ)
  | v, [] => (F.lam v : ℂ)⁻¹ • (K.coeff ∘ₗ K.contract 0 (F.dep v))
  | _, e :: l => pair (F.tgt e) l ∘ₗ K.act (F.dep (F.tgt e)) (F.dep (F.src e) + 1) (K.adj (F.edge e))

/-- The coefficient at the empty walk. -/
theorem pair_nil (v : V) (X : W false) :
    F.pair v [] X = (F.lam v : ℂ)⁻¹ * K.coeff (K.contract 0 (F.dep v) X) := rfl

/-- The coefficient at a walk with a first dart. -/
theorem pair_cons (v : V) (e : E) (l : List E) (X : W false) :
    F.pair v (e :: l) X =
      F.pair (F.tgt e) l
        (K.act (F.dep (F.tgt e)) (F.dep (F.src e) + 1) (K.adj (F.edge e)) X) := rfl

/-- The box of a walk from `v`. -/
def pathVec : V → List E → W false
  | v, [] => F.proj v
  | _, e :: l => K.act (F.dep (F.src e) + 1) (F.dep (F.tgt e)) (F.edge e) (pathVec (F.tgt e) l)

/-- The box of the empty walk. -/
theorem pathVec_nil (v : V) : F.pathVec v [] = F.proj v := rfl

/-- The box of a walk with a first dart. -/
theorem pathVec_cons (v : V) (e : E) (l : List E) :
    F.pathVec v (e :: l) =
      K.act (F.dep (F.src e) + 1) (F.dep (F.tgt e)) (F.edge e) (F.pathVec (F.tgt e) l) := rfl

/-- The box of a walk of one dart. -/
theorem pathVec_singleton (v : V) (e : E) : F.pathVec v [e] = F.edge e :=
  F.edge_proj e

/-- The depths at the ends of a walk of `n` darts have, with `n`, an even sum. -/
theorem parity {v : V} {l : List E} (h : IsWalk F.src F.tgt v l) :
    Even (F.dep v + l.length + F.dep (endV F.tgt v l)) := by
  induction l generalizing v with
  | nil => exact ⟨_, rfl⟩
  | cons e l ih =>
    obtain ⟨rfl, hl⟩ := (isWalk_cons v e l).mp h
    have h1 := F.dep_parity e
    have h2 := ih hl
    rw [endV_cons, List.length_cons]
    rw [Nat.even_iff] at h1 h2 ⊢
    omega

/-- The box of a walk has the points of its length and of the depths at its ends. -/
theorem pathVec_mem {v : V} {l : List E} (h : IsWalk F.src F.tgt v l) :
    F.pathVec v l ∈ K.gr false (F.dep v + l.length + F.dep (endV F.tgt v l)) := by
  induction l generalizing v with
  | nil => exact F.proj_mem v
  | cons e l ih =>
    obtain ⟨rfl, hl⟩ := (isWalk_cons v e l).mp h
    rw [endV_cons, pathVec_cons]
    refine K.mem_of_eq (K.act_mem (r := l.length + F.dep (endV F.tgt (F.tgt e) l)) (F.edge_mem e)
      (K.mem_of_eq (ih hl) (by omega))) ?_
    rw [List.length_cons]
    omega

/-- The box of a walk is absorbed by the projection at its start. -/
theorem proj_pathVec {v : V} {l : List E} (h : IsWalk F.src F.tgt v l) :
    K.act (F.dep v) (F.dep v) (F.proj v) (F.pathVec v l) = F.pathVec v l := by
  cases l with
  | nil => exact F.proj_act v
  | cons e l =>
    obtain ⟨rfl, hl⟩ := (isWalk_cons v e l).mp h
    rw [pathVec_cons, ← K.act_assoc_add (F.proj_mem _) (F.edge_mem e)
      (r := l.length + F.dep (endV F.tgt (F.tgt e) l))
      (K.mem_of_eq (F.pathVec_mem hl) (by omega)), F.proj_edge]

/-- Applying the reflected box of a dart to the box of a walk removes its first dart, when the
darts agree, and gives zero otherwise. -/
theorem adj_edge_pathVec {v : V} {e f : E} {l : List E} (he : F.src e = v)
    (hf : IsWalk F.src F.tgt v (f :: l)) :
    K.act (F.dep (F.tgt e)) (F.dep (F.src e) + 1) (K.adj (F.edge e)) (F.pathVec v (f :: l)) =
      if e = f then F.pathVec (F.tgt e) l else 0 := by
  obtain ⟨hfv, hl⟩ := (isWalk_cons v f l).mp hf
  have hs : F.src f = F.src e := hfv.trans he.symm
  rw [pathVec_cons, hs, ← K.act_assoc (F.adj_edge_mem e) (hs ▸ F.edge_mem f)
    (r := l.length + F.dep (endV F.tgt (F.tgt f) l))
    (K.mem_of_eq (F.pathVec_mem hl) (by omega))]
  split_ifs with h
  · subst h
    rw [F.norm, F.proj_pathVec hl]
  · rw [F.orth e f hs.symm h, map_zero, LinearMap.zero_apply]

/-- The box of a concatenation is the box of its first part acting on that of its second. -/
theorem pathVec_append {v : V} {a b : List E} (h : IsWalk F.src F.tgt v (a ++ b)) :
    F.pathVec v (a ++ b) =
      K.act (F.dep v + a.length) (F.dep (endV F.tgt v a)) (F.pathVec v a)
        (F.pathVec (endV F.tgt v a) b) := by
  induction a generalizing v with
  | nil => exact (F.proj_pathVec h).symm
  | cons e a ih =>
    rw [List.cons_append] at h
    obtain ⟨rfl, hab⟩ := (isWalk_cons v e (a ++ b)).mp h
    obtain ⟨ha, hb⟩ := (isWalk_append _ _ _).mp hab
    rw [List.cons_append, pathVec_cons, pathVec_cons, endV_cons, ih hab,
      ← K.act_assoc_add (m := a.length) (F.edge_mem e) (F.pathVec_mem ha)
        (r := b.length + F.dep (endV F.tgt (endV F.tgt (F.tgt e) a) b))
        (K.mem_of_eq (F.pathVec_mem hb) (by omega)),
      List.length_cons, show F.dep (F.src e) + 1 + a.length = F.dep (F.src e) + (a.length + 1) by
        omega]

/-- Coefficients along the first part of a walk. -/
theorem pair_append_act {v : V} {a a' l : List E} (ha : IsWalk F.src F.tgt v a)
    (ha' : IsWalk F.src F.tgt v a') (hlen : a.length = a'.length) {r : ℕ} {Y : W false}
    (hY : Y ∈ K.gr false (F.dep (endV F.tgt v a') + r))
    (hYp : K.act (F.dep (endV F.tgt v a')) (F.dep (endV F.tgt v a')) (F.proj (endV F.tgt v a')) Y
      = Y) :
    F.pair v (a ++ l) (K.act (F.dep v + a'.length) (F.dep (endV F.tgt v a')) (F.pathVec v a') Y) =
      if a = a' then F.pair (endV F.tgt v a) l Y else 0 := by
  induction a generalizing v a' with
  | nil =>
    obtain rfl : a' = [] := List.length_eq_zero_iff.mp hlen.symm
    simpa [pathVec_nil] using congrArg (F.pair v l) hYp
  | cons e a ih =>
    cases a' with
    | nil => simp at hlen
    | cons f a' =>
      obtain ⟨he, hea⟩ := (isWalk_cons v e a).mp ha
      obtain ⟨hf, hfa⟩ := (isWalk_cons v f a').mp ha'
      have hlen' : a.length = a'.length := by simpa using hlen
      rw [endV_cons] at hY hYp
      have hmem : F.pathVec (F.tgt f) a' ∈
          K.gr false (F.dep (F.tgt f) + a'.length + F.dep (endV F.tgt (F.tgt f) a')) :=
        F.pathVec_mem hfa
      rw [List.cons_append, pair_cons, endV_cons, endV_cons, List.length_cons,
        show F.dep v + (a'.length + 1) = F.dep v + 1 + a'.length by omega]
      have hv1 : F.dep (F.src e) + 1 + a'.length = F.dep v + 1 + a'.length := by rw [he]
      rw [← hv1, ← K.act_assoc_add (F.adj_edge_mem e)
        (K.mem_of_eq (F.pathVec_mem ha') (by rw [he, List.length_cons, endV_cons]; omega)) hY,
        F.adj_edge_pathVec he ha']
      by_cases hef : e = f
      · subst hef
        rw [if_pos rfl, ih hea hfa hlen' hY hYp]
        by_cases haa : a = a' <;> simp [haa]
      · rw [if_neg hef, if_neg (fun h => hef (List.cons.injEq _ _ _ _ ▸ h).1), map_zero,
          LinearMap.zero_apply, map_zero]

/-- The boxes of the walks from a vertex are orthonormal. -/
theorem pair_pathVec {v : V} {a a' : List E} (ha : IsWalk F.src F.tgt v a)
    (ha' : IsWalk F.src F.tgt v a') (hlen : a.length = a'.length) :
    F.pair v a (F.pathVec v a') = if a = a' then 1 else 0 := by
  have h1 := F.pair_append_act (l := []) ha ha' hlen (F.proj_mem _) (F.proj_act _)
  rw [List.append_nil] at h1
  have h2 := F.pathVec_append (v := v) (a := a') (b := []) (by rwa [List.append_nil])
  rw [List.append_nil, pathVec_nil] at h2
  rw [← h2] at h1
  rw [h1]
  by_cases h : a = a'
  · subst h
    rw [if_pos rfl, if_pos rfl, pair_nil, F.trace_proj,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (F.lam_pos _).ne')]
  · rw [if_neg h, if_neg h]

/-- Applying the reflected box of a dart shortens a box between two vertices. -/
theorem between_adj_edge {w : V} {n : ℕ} {e : E} {X : W false}
    (hpar : Even (F.dep (F.src e) + (n + 1) + F.dep w))
    (hX : F.Between (F.src e) w (n + 1) X) :
    F.Between (F.tgt e) w n
      (K.act (F.dep (F.tgt e)) (F.dep (F.src e) + 1) (K.adj (F.edge e)) X) := by
  obtain ⟨hm, hl, hr⟩ := hX
  have hm' : X ∈ K.gr false (F.dep (F.src e) + 1 + (n + F.dep w)) :=
    K.mem_of_eq hm (by omega)
  refine ⟨K.mem_of_eq (K.act_mem (F.adj_edge_mem e) hm') (by omega), ?_, ?_⟩
  · rw [← K.act_assoc (F.proj_mem _) (F.adj_edge_mem e) hm', F.proj_adj_edge]
  · rw [K.adj_act (by convert hpar using 1; omega) (F.adj_edge_mem e) hm',
      K.adj_adj, Nat.add_comm n (F.dep w), ← K.act_assoc_add (F.proj_mem w)
        (K.mem_of_eq (K.adj_mem hm) (by omega))
        (r := F.dep (F.tgt e)) (F.edge_mem e), hr]

/-- A box between two vertices is the combination of the boxes of the walks between them with
its coefficients. -/
theorem eq_sum_pair {v w : V} {n : ℕ} (hpar : Even (F.dep v + n + F.dep w)) {X : W false}
    (hX : F.Between v w n X) :
    X = ∑ l ∈ walksTo F.src F.tgt v w n, F.pair v l X • F.pathVec v l := by
  induction n generalizing v X with
  | zero =>
    obtain ⟨hm, hl, hr⟩ := hX
    rw [Nat.add_zero] at hm hpar
    have hm' : K.adj X ∈ K.gr false (F.dep w + F.dep v) :=
      K.mem_of_eq (K.adj_mem hm) (by omega)
    have hr' : K.act (F.dep v) (F.dep w) X (F.proj w) = X := by
      have h := congrArg K.adj hr
      rw [K.adj_act (by rwa [Nat.add_comm] at hpar) (F.proj_mem w) hm', K.adj_adj,
        F.adj_proj] at h
      exact h
    by_cases hvw : v = w
    · subst hvw
      have h1 : walksTo F.src F.tgt v v 0 = {[]} := by
        ext l; cases l <;> simp
      rw [h1, Finset.sum_singleton, pair_nil, pathVec_nil, mul_comm, ← div_eq_mul_inv]
      exact F.scalar v X hm hl hr'
    · have h1 : walksTo F.src F.tgt v w 0 = ∅ := by
        ext l; cases l <;> simp [hvw]
      rw [h1, Finset.sum_empty]
      exact F.schur v w X hpar hm hl hr' hvw
  | succ n ih =>
    obtain ⟨hm, hl, hr⟩ := hX
    have hm1 : X ∈ K.gr false (F.dep v + (n + 1 + F.dep w)) := K.mem_of_eq hm (by omega)
    have hm2 : X ∈ K.gr false (F.dep v + 1 + (n + F.dep w)) := K.mem_of_eq hm (by omega)
    have key : X = ∑ e with F.src e = v, K.act (F.dep v + 1) (F.dep (F.tgt e)) (F.edge e)
        (K.act (F.dep (F.tgt e)) (F.dep v + 1) (K.adj (F.edge e)) X) := by
      conv_lhs => rw [← hl, ← K.cup_act (F.proj_mem v) hm2, ← F.complete v, map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain rfl : F.src e = v := (Finset.mem_filter.mp he).2
      rw [K.act_assoc (F.edge_mem e) (F.adj_edge_mem e) hm2]
    have step : ∀ e ∈ ({e | F.src e = v} : Finset E),
        K.act (F.dep v + 1) (F.dep (F.tgt e)) (F.edge e)
            (K.act (F.dep (F.tgt e)) (F.dep v + 1) (K.adj (F.edge e)) X) =
          ∑ l ∈ walksTo F.src F.tgt (F.tgt e) w n, F.pair v (e :: l) X • F.pathVec v (e :: l) := by
      intro e he
      obtain rfl : F.src e = v := (Finset.mem_filter.mp he).2
      have hp : Even (F.dep (F.tgt e) + n + F.dep w) := by
        have h1 := F.dep_parity e
        rw [Nat.even_iff] at h1 hpar ⊢
        omega
      conv_lhs => rw [ih hp (F.between_adj_edge hpar ⟨hm, hl, hr⟩), map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_smul]; rfl
    conv_lhs => rw [key, Finset.sum_congr rfl step]
    symm
    rw [walksTo, Finset.sum_filter, sum_walks_succ]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [walksTo, Finset.sum_filter]
    rfl

end EdgeFrame

end PlanarEmbedding

end
