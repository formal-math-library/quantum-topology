/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphModel
import Canon.Lemmas.PlanarAlgebra.Embedding.WordEval
import Canon.PlanarAlgebra.GraphPlanarAlgebra

/-!
# State sums as values in the calculus of loops

The state sum of a tangle on the loops of a weighted bipartite multigraph is the value of its list
of slices in the calculus of cups, caps and insertions on functions of loops.  Hence the graph
planar algebra is a planar star algebra with the eigenvalue as loop value.

## Main definitions

* `BipartiteMultigraph.dartGraph`: the darts of the graph with the weights of a positive
  eigenvector.
* `BipartiteMultigraph.embLoop`: a function on loops as a function on vertices and lists.

## Main results

* `BipartiteMultigraph.embLoop_act`: state sums are values of lists of slices.
* `BipartiteMultigraph.isPlanarStarAlgebra_of_eigenvector`: the axioms and the loop value.
-/

noncomputable section

open DartWalk ShadedPlanar PlanarEmbedding
open scoped ComplexConjugate

universe u

namespace BipartiteMultigraph

variable {V : Type u} {G : BipartiteMultigraph V}

/-- A dart is a start, an end and the number of an edge between them. -/
def dartEquiv (G : BipartiteMultigraph V) : (Σ v w : V, Fin (G.adj v w)) ≃ G.Dart where
  toFun e := ⟨e.1, e.2.1, e.2.2⟩
  invFun d := ⟨d.src, d.dst, d.index⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A finite graph has finitely many darts. -/
instance fintypeDart [Fintype V] : Fintype G.Dart :=
  Fintype.ofEquiv _ (dartEquiv G)

/-- The opposite dart starts at the end. -/
theorem Dart.src_rev (d : G.Dart) : d.rev.src = d.dst := rfl

/-- A path is a walk with its end. -/
theorem isPath_iff {v w : V} {l : List G.Dart} :
    IsPath v l w ↔ IsWalk Dart.src Dart.dst v l ∧ endV Dart.dst v l = w := by
  induction l generalizing v with
  | nil => simp [IsPath]
  | cons d l ih => simp [IsPath, ih, and_assoc]

/-- The vertex of a region of a row is the end of the strands on its left. -/
theorem vertexAt_eq (v : V) (l : List G.Dart) (p : ℕ) :
    vertexAt (v, l) p = endV Dart.dst v (l.take p) := by
  unfold vertexAt
  induction l.take p using List.reverseRecOn with
  | nil => rfl
  | append_singleton a d _ => simp

/-- A sum over the darts at a vertex runs over the neighbours and the edges to them. -/
theorem sum_darts [Fintype V] [DecidableEq V] (u : V) {M : Type*} [AddCommMonoid M]
    (f : G.Dart → M) :
    ∑ d with d.src = u, f d = ∑ e : Σ w, Fin (G.adj u w), f ⟨u, e.1, e.2⟩ := by
  rw [Finset.sum_filter, ← (dartEquiv G).sum_comp, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single u]
  · simp [dartEquiv]
  · intro v _ hv
    exact Finset.sum_eq_zero fun e _ => by simp [dartEquiv, hv]
  · intro h
    exact absurd (Finset.mem_univ u) h

variable [Fintype V] [DecidableEq V] (G)

/-- The darts of the graph with the weights of a positive eigenvector. -/
def dartGraph {δ : ℝ} {lam : V → ℝ} (hpos : ∀ v, 0 < lam v)
    (heig : ∀ v, ∑ w, (G.adj v w : ℝ) * lam w = δ * lam v) : DartGraph V G.Dart where
  src := Dart.src
  tgt := Dart.dst
  rev := Dart.rev
  col := G.side
  lam := lam
  δ := δ
  rev_rev := Dart.rev_rev
  src_rev := Dart.src_rev
  col_tgt d := by
    have h := G.side_ne d.src d.dst fun h0 => (h0 ▸ d.index).elim0
    revert h
    cases G.side d.src <;> cases G.side d.dst <;> simp
  lam_pos := hpos
  eigen v := by
    rw [sum_darts v fun d => lam d.dst, ← Finset.univ_sigma_univ, Finset.sum_sigma, ← heig]
    simp

variable {δ : ℝ} {lam : V → ℝ} (hpos : ∀ v, 0 < lam v)
  (heig : ∀ v, ∑ w, (G.adj v w : ℝ) * lam w = δ * lam v)

/-- The loops of a colour are the loops of the dart graph. -/
theorem isLoop_iff {c : Colour} {v : V} {l : List G.Dart} :
    G.IsLoop c (v, l) ↔ (G.dartGraph hpos heig).IsLoop c.1 (2 * c.2) v l := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (isPath_iff.mp h3).1, (isPath_iff.mp h3).2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, isPath_iff.mpr ⟨h3, h4⟩⟩

/-- A function on loops as a function on vertices and lists, zero off the loops. -/
def embLoop (c : Colour) : (G.Loop c → ℂ) →ₗ[ℂ] (G.dartGraph hpos heig).Space c.1 where
  toFun f v l := extend f (v, l)
  map_add' f g := funext fun v => funext fun l => by
    simp only [extend, Pi.add_apply]
    split_ifs
    · rfl
    · simp
  map_smul' r f := funext fun v => funext fun l => by
    simp only [extend, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rfl
    · simp

variable {G}

/-- The value at a loop. -/
theorem embLoop_apply {c : Colour} (f : G.Loop c → ℂ) (l : G.Loop c) :
    G.embLoop hpos heig c f l.1.1 l.1.2 = f l :=
  dif_pos l.2

/-- The value off the loops. -/
theorem embLoop_eq_zero {c : Colour} (f : G.Loop c → ℂ) {v : V} {l : List G.Dart}
    (h : ¬G.IsLoop c (v, l)) : G.embLoop hpos heig c f v l = 0 :=
  dif_neg h

/-- A function on loops lies in the graded piece of its colour. -/
theorem embLoop_mem (c : Colour) (f : G.Loop c → ℂ) :
    G.embLoop hpos heig c f ∈ (G.dartGraph hpos heig).graded c.1 (2 * c.2) := fun _ _ h =>
  (G.isLoop_iff hpos heig).mp (not_not.mp fun h' => h (embLoop_eq_zero hpos heig f h'))

/-- A function on loops is determined by its extension. -/
theorem embLoop_injective (c : Colour) : Function.Injective (G.embLoop hpos heig c) :=
  fun f g h => funext fun l => by
    rw [← embLoop_apply hpos heig f l, ← embLoop_apply hpos heig g l, h]

variable [DecidableEq G.Dart] {ι : Type} {X : ι → Colour} (x : ∀ i, G.Loop (X i) → ℂ)

/-- One slice of a state sum is one operation of the calculus, on loops. -/
theorem sliceStep_eq {s : Bool} {a : ℕ} {g : Slice ι} (hg : g.Fits X s a) {Ψ : G.Row → ℂ}
    {y : (G.dartGraph hpos heig).Space s}
    (h : ∀ v l, (G.dartGraph hpos heig).IsLoop s a v l → Ψ (v, l) = y v l) {v : V}
    {l : List G.Dart}
    (hl : (G.dartGraph hpos heig).IsLoop s (a - g.inp + g.out X) v l) :
    sliceStep lam x g Ψ (v, l) =
      (G.dartGraph hpos heig).starCalculus.stepOp (fun i => G.embLoop hpos heig (X i) (x i)) g
        y v l := by
  cases g with
  | min p =>
    change p ≤ a at hg
    obtain ⟨u, b, rfl, hu, hb⟩ := DartGraph.exists_split
      (show l.length = p + (a - p + 2) by rw [hl.length_eq]; simp [Slice.inp, Slice.out]; omega)
    rcases b with _ | ⟨d, _ | ⟨e, r⟩⟩
    · simp at hb
    · simp at hb
    simp at hb
    have h1 := hl.isWalk
    have h2 := hl.endV_eq
    simp [dartGraph] at h1 h2
    show sliceStep lam x (Slice.min p) Ψ (v, u ++ d :: e :: r) =
      (G.dartGraph hpos heig).cup p y v (u ++ d :: e :: r)
    rw [DartGraph.cup_append y v d e r hu]
    subst hu
    simp only [sliceStep, List.take_left, List.drop_left]
    by_cases he : e = d.rev
    · subst he
      have hd : d.src = endV Dart.dst v u := h1.2.1
      rw [if_pos rfl, if_pos ⟨rfl, hd⟩, h v (u ++ r) ⟨hl.col_eq, by simp; omega, ?_, ?_⟩]
      · rfl
      · simpa [dartGraph, ← hd] using ⟨h1.1, h1.2.2.2⟩
      · simpa [dartGraph, Dart.rev, ← hd] using h2
    · rw [if_neg he, if_neg fun h' => he h'.1]
  | max p =>
    change p + 2 ≤ a at hg
    obtain ⟨u, r, rfl, hu, hr⟩ := DartGraph.exists_split
      (show l.length = p + (a - 2 - p) by rw [hl.length_eq]; simp [Slice.inp, Slice.out]; omega)
    have h1 := hl.isWalk
    have h2 := hl.endV_eq
    simp [dartGraph] at h1 h2
    show sliceStep lam x (Slice.max p) Ψ (v, u ++ r) =
      (G.dartGraph hpos heig).cap p y v (u ++ r)
    rw [DartGraph.cap_append y v r hu]
    subst hu
    simp only [sliceStep]
    rw [vertexAt_eq, List.take_left, List.drop_left]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_)
      (sum_darts (endV Dart.dst v u)
        fun d => (G.dartGraph hpos heig).wt d * y v (u ++ d :: d.rev :: r)).symm
    rw [h v _ ⟨hl.col_eq, by simp; omega, ?_, ?_⟩]
    · simp [DartGraph.wt, dartGraph]
    · simpa [dartGraph, Dart.rev] using h1
    · simpa [dartGraph, Dart.rev] using h2
  | disc p i =>
    obtain ⟨hp, hs⟩ := hg
    obtain ⟨u, b, r, rfl, hu, hb, hr⟩ := DartGraph.exists_split₃
      (show l.length = p + 2 * (X i).2 + (a - p) by
        rw [hl.length_eq]; simp [Slice.inp, Slice.out]; omega)
    show sliceStep lam x (Slice.disc p i) Ψ (v, u ++ (b ++ r)) =
      (G.dartGraph hpos heig).ins p (G.embLoop hpos heig (X i) (x i)) y v (u ++ (b ++ r))
    rw [DartGraph.ins_append (embLoop_mem hpos heig _ _) y v r hu hb]
    simp only [sliceStep]
    rw [vertexAt_eq]
    subst hu
    have e1 : (u ++ (b ++ r)).drop (u.length + 2 * (X i).2) = r := by
      rw [← hb, ← List.append_assoc, ← List.length_append, List.drop_left]
    rw [List.take_left, List.drop_left, e1, ← hb, List.take_left]
    by_cases hL : G.IsLoop (X i) (endV Dart.dst v u, b)
    · rw [h v (u ++ r) ⟨hl.col_eq, by simp; omega, ?_, ?_⟩]
      · rfl
      all_goals
        have h1 := hl.isWalk
        have h2 := hl.endV_eq
        have h3 := (isPath_iff.mp hL.2.2).2
        simp [dartGraph] at h1 h2 h3 ⊢
        simp_all
    · have h0 : G.embLoop hpos heig (X i) (x i) (endV Dart.dst v u) b = 0 :=
        embLoop_eq_zero hpos heig _ hL
      have h0' : extend (x i) (endV Dart.dst v u, b) = 0 := dif_neg hL
      rw [h0']
      show _ = G.embLoop hpos heig (X i) (x i) (endV Dart.dst v u) b * _
      rw [h0, zero_mul, zero_mul]

/-- A state sum over a list of slices is its value in the calculus, on loops. -/
theorem foldl_sliceStep_eq {s : Bool} {a b : ℕ} {w : List (Slice ι)} (hw : Valid X s a w b)
    {Ψ : G.Row → ℂ} {y : (G.dartGraph hpos heig).Space s}
    (hy : y ∈ (G.dartGraph hpos heig).graded s a)
    (h : ∀ v l, (G.dartGraph hpos heig).IsLoop s a v l → Ψ (v, l) = y v l) {v : V}
    {l : List G.Dart} (hl : (G.dartGraph hpos heig).IsLoop s b v l) :
    w.foldl (fun Ψ g => sliceStep lam x g Ψ) Ψ (v, l) =
      (G.dartGraph hpos heig).starCalculus.eval (fun i => G.embLoop hpos heig (X i) (x i)) w
        y v l := by
  induction w generalizing a Ψ y with
  | nil => cases hw; exact h v l hl
  | cons g w ih =>
    rw [List.foldl_cons, SliceCalculus.eval_cons]
    refine ih hw.2 ?_ fun v' l' hl' => sliceStep_eq hpos heig x hw.1 h hl'
    exact (G.dartGraph hpos heig).starCalculus.stepOp_mem (fun i => embLoop_mem hpos heig _ _)
      hw.1 hy

/-- The operation of a tangle on loop functions is the value of its slices. -/
theorem embLoop_act {Y : Colour} (T : Picture X Y) :
    G.embLoop hpos heig Y ((G.planarAlgebra lam hpos).act T x) =
      (G.dartGraph hpos heig).starCalculus.eval (fun i => G.embLoop hpos heig (X i) (x i))
        T.word ((G.dartGraph hpos heig).starCalculus.unit Y.1) := by
  refine DartGraph.ext_loops (embLoop_mem hpos heig _ _)
    ((G.dartGraph hpos heig).starCalculus.eval_mem (fun i => embLoop_mem hpos heig _ _)
      T.valid ((G.dartGraph hpos heig).unit_mem Y.1)) fun v l hl => ?_
  rw [show G.embLoop hpos heig Y ((G.planarAlgebra lam hpos).act T x) v l = _ from
    embLoop_apply hpos heig _ ⟨(v, l), (G.isLoop_iff hpos heig).mpr hl⟩]
  refine foldl_sliceStep_eq hpos heig x T.valid ((G.dartGraph hpos heig).unit_mem Y.1)
    (fun v' l' h' => ?_) hl
  have hnil : l' = [] := List.eq_nil_of_length_eq_zero h'.length_eq
  subst hnil
  have hc : G.side v' = Y.1 := h'.col_eq
  simp [DartGraph.unit, dartGraph, hc]

omit [DecidableEq G.Dart] in
/-- The adjoint of a loop function is the reflected function. -/
theorem embLoop_star {c : Colour} (f : G.Loop c → ℂ) :
    G.embLoop hpos heig c ((G.planarAlgebra lam hpos).star f) =
      (G.dartGraph hpos heig).adj (G.embLoop hpos heig c f) := by
  refine DartGraph.ext_loops (embLoop_mem hpos heig _ _)
    (DartGraph.adj_mem (embLoop_mem hpos heig _ _)) fun v l hl => ?_
  have hL : G.IsLoop c (v, l) := (G.isLoop_iff hpos heig).mpr hl
  have h1 : G.embLoop hpos heig c ((G.planarAlgebra lam hpos).star f) v l =
      conj (f (Loop.reverse ⟨(v, l), hL⟩)) := embLoop_apply hpos heig _ ⟨(v, l), hL⟩
  rw [h1, DartGraph.adj_apply, ← embLoop_apply hpos heig f (Loop.reverse ⟨(v, l), hL⟩)]
  simp [Loop.reverse, revWalk, dartGraph, List.map_reverse]

omit [DecidableEq G.Dart] [DecidableEq V] in
/-- For a positive eigenvector of the adjacency matrix the state sums make the loop functions a
planar star algebra whose loop value is the eigenvalue. -/
theorem isPlanarStarAlgebra_of_eigenvector (hpos : ∀ v, 0 < lam v)
    (heig : ∀ v, ∑ w, (G.adj v w : ℝ) * lam w = δ * lam v) :
    IsPlanarStarAlgebra (G.planarAlgebra lam hpos) ∧ HasLoopValue (G.planarAlgebra lam hpos) (δ : ℂ) := by
  classical
  exact (G.dartGraph hpos heig).starCalculus.isPlanarStarAlgebra (G.planarAlgebra lam hpos)
    (fun c => G.embLoop hpos heig c) (embLoop_injective hpos heig) (embLoop_mem hpos heig)
    (fun T z => embLoop_act hpos heig z T) (fun c f => embLoop_star hpos heig f)

omit [DecidableEq G.Dart] [DecidableEq V] in
/-- The state sums depend only on the ratios of the weights. -/
theorem planarAlgebra_smul_act {c : ℝ} (hc : c ≠ 0) {hlam : ∀ v, 0 < lam v}
    {hclam : ∀ v, 0 < (c • lam) v} {Y : Colour} (T : Picture X Y) :
    (G.planarAlgebra (c • lam) hclam).act T = (G.planarAlgebra lam hlam).act T := by
  funext x l
  show stateSum (c • lam) x T.word l.1 = stateSum lam x T.word l.1
  have h : ∀ (g : Slice ι) (Ψ : G.Row → ℂ), sliceStep (c • lam) x g Ψ = sliceStep lam x g Ψ := by
    intro g Ψ
    funext r
    cases g <;> simp only [sliceStep, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
  simp only [stateSum, h]

end BipartiteMultigraph

end
