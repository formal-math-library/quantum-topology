/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphModel
import Canon.Lemmas.PlanarAlgebra.Embedding.NullExtension

/-!
# A spherical planar star algebra with degenerate trace

Two vertices are joined by two edges, and the exchange of the edges is a symmetry of the
functions on loops.  The square-zero extension by the functions that it negates has lines as
spaces without points, loop value `2` and equal traces, and the trace of `star x * x` vanishes on
the second part.

## Main definitions

* `PlanarEmbedding.DegenerateFlip.operations`: the planar star algebra.

## Main results

* `PlanarEmbedding.DegenerateFlip.isPlanarStarAlgebra`: the axioms and the loop value.
* `PlanarEmbedding.DegenerateFlip.eval_closeLeft_eq_closeRight`: the two closures agree.
* `PlanarEmbedding.DegenerateFlip.eval_star_mul_nullBox`: a non-zero box with `star x * x = 0`.
-/

noncomputable section

open DartWalk
open scoped ComplexConjugate

namespace PlanarEmbedding.DegenerateFlip

/-- Two vertices joined by two edges, with unit weights. -/
def darts : DartGraph Bool (Bool × Bool) where
  src d := d.1
  tgt d := !d.1
  rev d := (!d.1, d.2)
  col v := v
  lam _ := 1
  δ := 2
  rev_rev d := by simp
  src_rev d := rfl
  col_tgt d := rfl
  lam_pos _ := one_pos
  eigen v := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    cases v <;> norm_num

/-- All extrema weigh one. -/
theorem wt_eq (d : Bool × Bool) : darts.wt d = 1 := by
  simp [DartGraph.wt, darts]

/-- All walks weigh one. -/
theorem wtProd_eq (l : List (Bool × Bool)) : darts.wtProd l = 1 := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [DartGraph.wtProd_cons, wt_eq, ih, one_mul]

/-- The exchange of the two edges. -/
def flip (d : Bool × Bool) : Bool × Bool :=
  (d.1, !d.2)

/-- Exchanging twice changes nothing. -/
theorem flip_flip (d : Bool × Bool) : flip (flip d) = d := by
  simp [flip]

/-- The exchange does not move vertices. -/
theorem endV_map_flip (v : Bool) (l : List (Bool × Bool)) :
    endV darts.tgt v (l.map flip) = endV darts.tgt v l := by
  induction l generalizing v with
  | nil => rfl
  | cons d l ih => exact ih _

/-- The exchange commutes with walking backwards. -/
theorem revWalk_map_flip (l : List (Bool × Bool)) :
    revWalk darts.rev (l.map flip) = (revWalk darts.rev l).map flip := by
  simp [revWalk, List.map_reverse, Function.comp_def, flip, darts]

/-- The exchange of the edges, a symmetry of the functions on loops. -/
def symmetry : darts.starCalculus.Symmetry where
  map {s} :=
    { toFun := fun f v l => f v (l.map flip)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_unit s := funext fun v => funext fun l => by
    simp [DartGraph.starCalculus, DartGraph.unit]
  map_cup {s} p f := funext fun v => funext fun l => by
    show darts.cupVal _ _ ((l.map flip).drop p) = darts.cupVal _ _ (l.drop p)
    rw [← List.map_drop, ← List.map_take, endV_map_flip]
    rcases l.drop p with _ | ⟨d, _ | ⟨d', r⟩⟩
    · rfl
    · rfl
    · simp only [List.map_cons, DartGraph.cupVal, wt_eq]
      have h : flip d' = darts.rev (flip d) ↔ d' = darts.rev d := by
        simp [flip, darts, Prod.ext_iff]
      refine if_congr (and_congr h Iff.rfl) ?_ rfl
      simp
  map_cap {s} p f := funext fun v => funext fun l => by
    show (if p ≤ (l.map flip).length then _ else 0) = (if p ≤ l.length then _ else 0)
    rw [List.length_map, ← List.map_take, ← List.map_drop, endV_map_flip]
    refine if_congr Iff.rfl ?_ rfl
    refine Finset.sum_nbij' flip flip
      (fun d hd => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hd).2⟩)
      (fun d hd => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hd).2⟩)
      (fun d _ => flip_flip d) (fun d _ => flip_flip d) fun d _ => ?_
    rw [wt_eq, wt_eq]
    simp [List.map_take, List.map_drop, flip, darts]
  map_ins {s t} p x y := funext fun v => funext fun l => by
    show (if p ≤ (l.map flip).length then _ else 0) = (if p ≤ l.length then _ else 0)
    rw [List.length_map, ← List.map_take, ← List.map_drop, endV_map_flip]
    refine if_congr Iff.rfl (Finset.sum_congr rfl fun k _ => ?_) rfl
    simp [List.map_take, List.map_drop]
  map_adj {s} f := funext fun v => funext fun l => by
    show conj (f v (revWalk darts.rev (l.map flip))) = conj (f v ((revWalk darts.rev l).map flip))
    rw [revWalk_map_flip]

/-! ### The planar algebra -/

open ShadedPlanar

/-- The spaces: a function on loops fixed by the exchange and one negated by it. -/
abbrev Box (c : Colour) : Type :=
  symmetry.graded c.1 (2 * c.2)

/-- The planar star algebra. -/
def operations : Operations Box where
  act {_} {_} {Y} T x :=
    ⟨symmetry.extension.eval (fun i => (x i).1) T.word (symmetry.extension.unit Y.1),
      symmetry.extension.eval_mem (fun i => (x i).2) T.valid (symmetry.extension.unit_mem _)⟩
  star x := ⟨symmetry.extension.adj x.1, symmetry.extension.adj_mem x.2⟩

/-- The axioms of planar star algebras hold and loops count `2`. -/
theorem isPlanarStarAlgebra :
    IsPlanarStarAlgebra operations ∧ HasLoopValue operations ((2 : ℝ) : ℂ) :=
  symmetry.extension.isPlanarStarAlgebra operations (fun _ => Submodule.subtype _)
    (fun _ => Subtype.val_injective) (fun _ x => x.2) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The spaces are finite-dimensional. -/
theorem finiteDimensional (c : Colour) : FiniteDimensional ℂ (Box c) := by
  let ev : darts.Space c.1 →ₗ[ℂ] Bool × (Fin (2 * c.2) → Bool × Bool) → ℂ :=
    LinearMap.pi fun e => LinearMap.proj (List.ofFn e.2) ∘ₗ LinearMap.proj e.1
  have hev : ∀ f g, f ∈ darts.graded c.1 (2 * c.2) → g ∈ darts.graded c.1 (2 * c.2) →
      ev f = ev g → f = g := fun f g hf hg h => DartGraph.ext_loops hf hg fun v l hl => by
    obtain ⟨e, rfl⟩ : ∃ e : Fin (2 * c.2) → Bool × Bool, List.ofFn e = l := by
      have hlen := hl.length_eq
      exact ⟨fun i => l.get (i.cast hlen.symm),
        (List.ofFn_congr hlen l.get).symm.trans (List.ofFn_get l)⟩
    exact congrFun h (v, e)
  refine FiniteDimensional.of_injective ((ev.prodMap ev) ∘ₗ Submodule.subtype _) fun x y h => ?_
  obtain ⟨⟨x1, -⟩, x2, -⟩ := symmetry.mem_graded.1 x.2
  obtain ⟨⟨y1, -⟩, y2, -⟩ := symmetry.mem_graded.1 y.2
  exact Subtype.ext (Prod.ext (hev _ _ x1 y1 (congrArg Prod.fst h))
    (hev _ _ x2 y2 (congrArg Prod.snd h)))

/-- The only loop without points on a side. -/
theorem eq_of_isLoop_zero {s v : Bool} {l : List (Bool × Bool)} (h : darts.IsLoop s 0 v l) :
    v = s ∧ l = [] :=
  ⟨h.col_eq, List.eq_nil_of_length_eq_zero h.length_eq⟩

/-- A box without points is a multiple of the empty diagram. -/
theorem smul_unit (s : Bool) (x : Box (s, 0)) :
    x.1.1 s [] • symmetry.extension.unit s = x.1 := by
  obtain ⟨⟨h1, -⟩, h2, e2⟩ := symmetry.mem_graded.1 x.2
  have h0 : x.1.2 s [] = 0 := by
    have h := congrFun (congrFun e2 s) []
    change x.1.2 s [] = -x.1.2 s [] at h
    linear_combination h / 2
  refine Prod.ext (funext fun v => funext fun l => ?_) (funext fun v => funext fun l => ?_)
  · show x.1.1 s [] * darts.unit s v l = x.1.1 v l
    by_cases h : v = s ∧ l = []
    · simp [h.1, h.2, DartGraph.unit, darts]
    · rw [DartGraph.eq_zero_of_not_isLoop h1 fun hl => h (eq_of_isLoop_zero hl)]
      show x.1.1 s [] * (if v = s ∧ l = [] then 1 else 0) = 0
      rw [if_neg h, mul_zero]
  · show x.1.1 s [] * 0 = x.1.2 v l
    by_cases h : v = s ∧ l = []
    · rw [h.1, h.2, h0, mul_zero]
    · rw [DartGraph.eq_zero_of_not_isLoop h2 fun hl => h (eq_of_isLoop_zero hl), mul_zero]

/-- Around the left and around the right a box has the same closure. -/
theorem eval_closeLeft_eq_closeRight {n : ℕ} {s : Bool} (z : Box (s, n))
    (hv1 : Valid (fun _ : Unit => ((s, n) : Colour)) (ShadedPlanar.shade s n) 0
      (mins 0 n ++ Slice.disc n () :: (maxes 0 n ++ maxes 0 n)) 0)
    (hv2 : Valid (fun _ : Unit => ((s, n) : Colour)) s 0 (Slice.disc 0 () :: maxes 0 n) 0) :
    (symmetry.extension.eval (fun _ : Unit => z.1)
        (mins 0 n ++ Slice.disc n () :: (maxes 0 n ++ maxes 0 n))
        (symmetry.extension.unit (ShadedPlanar.shade s n))).1 (ShadedPlanar.shade s n) [] =
      (symmetry.extension.eval (fun _ : Unit => z.1) (Slice.disc 0 () :: maxes 0 n)
        (symmetry.extension.unit s)).1 s [] := by
  let t := ShadedPlanar.shade s n
  let K := darts.starCalculus
  let y : darts.Space s := z.1.1
  have hy : y ∈ darts.graded s (2 * n) := (symmetry.mem_graded.1 z.2).1.1
  rw [symmetry.fst_eval (X := fun _ : Unit => ((s, n) : Colour)) (fun _ => z.2) hv1
      (symmetry.extension.unit_mem _),
    symmetry.fst_eval (X := fun _ : Unit => ((s, n) : Colour)) (fun _ => z.2) hv2
      (symmetry.extension.unit_mem _)]
  show K.eval (fun _ : Unit => y) (mins 0 n ++ Slice.disc n () :: (maxes 0 n ++ maxes 0 n))
    (K.unit t) t [] = K.eval (fun _ : Unit => y) (Slice.disc 0 () :: maxes 0 n) (K.unit s) s []
  conv_lhs => rw [SliceCalculus.eval_append, SliceCalculus.eval_cons, SliceCalculus.eval_append,
    K.eval_maxes (X := fun _ : Unit => ((s, n) : Colour)),
    K.eval_maxes (X := fun _ : Unit => ((s, n) : Colour)),
    K.eval_mins (X := fun _ : Unit => ((s, n) : Colour)) le_rfl (K.unit_mem t),
    PlanarEmbedding.shade_zero, K.ins_unit (K.idn_mem n)]
  conv_rhs => rw [SliceCalculus.eval_cons, K.eval_maxes (X := fun _ : Unit => ((s, n) : Colour))]
  show K.contract 0 n (K.contract 0 n (K.ins n y (K.idn t n))) t [] =
    K.contract 0 n (K.ins 0 y (K.unit s)) s []
  rw [K.ins_unit hy]
  refine (DartGraph.contract_append (G := darts) (b := n) _ t (a := []) [] rfl).trans ?_
  refine Eq.trans ?_ (DartGraph.contract_append (G := darts) (b := n) y s (a := []) [] rfl).symm
  simp only [wtProd_eq, one_mul, List.nil_append, List.append_nil, endV_nil]
  have hend : ∀ {a : Bool} {e : List (Bool × Bool)}, e ∈ walks darts.src darts.tgt a n →
      endV darts.tgt a e = ShadedPlanar.shade a n := fun {a e} he => by
    rw [mem_walks] at he
    have h := DartGraph.col_endV (G := darts) (v := a) he.2
    rw [he.1, ← sliceShade_eq] at h
    exact h
  have hss : ShadedPlanar.shade t n = s := by
    cases s <;> cases hn : n.bodd <;> simp [t, ShadedPlanar.shade, hn]
  have key : ∀ e ∈ walks darts.src darts.tgt t n,
      K.contract 0 n (K.ins n y (K.idn t n)) t (e ++ revWalk darts.rev e) =
        y s (revWalk darts.rev e ++ e) := fun e he => by
    refine (DartGraph.contract_append (G := darts) (b := n) (K.ins n y (K.idn t n)) t (a := [])
      (e ++ revWalk darts.rev e) rfl).trans ?_
    simp only [wtProd_eq, one_mul, List.nil_append, endV_nil]
    rw [Finset.sum_eq_single e (fun f hf hne => ?_) fun h => absurd he h]
    all_goals rw [mem_walks] at he
    · rw [show e ++ (revWalk darts.rev e ++ (e ++ revWalk darts.rev e)) =
        e ++ ((revWalk darts.rev e ++ e) ++ revWalk darts.rev e) by simp]
      refine (DartGraph.ins_append (G := darts) hy (K.idn t n) t _ he.1
        (show (revWalk darts.rev e ++ e).length = 2 * n by simp [he.1, two_mul])).trans ?_
      have hn' := DartGraph.nest_append (G := darts) (s := t) (v := t) (a := e)
        (r := revWalk darts.rev e) rfl he.1 (by simp [he.1]) he.2
      rw [if_pos rfl, wtProd_eq] at hn'
      refine (congrArg (y (endV darts.tgt t e) _ * ·) hn').trans ?_
      rw [hend (mem_walks.2 he), hss, mul_one]
    · rw [mem_walks] at hf
      rw [show f ++ (revWalk darts.rev f ++ (e ++ revWalk darts.rev e)) =
        f ++ ((revWalk darts.rev f ++ e) ++ revWalk darts.rev e) by simp]
      refine (DartGraph.ins_append (G := darts) hy (K.idn t n) t _ hf.1
        (show (revWalk darts.rev f ++ e).length = 2 * n by simp [hf.1, he.1, two_mul])).trans ?_
      have hn' := DartGraph.nest_append (G := darts) (s := t) (v := t) (a := f)
        (r := revWalk darts.rev e) rfl hf.1 (by simp [he.1]) hf.2
      rw [if_neg fun h => hne (Function.LeftInverse.injective
        (revWalk_revWalk darts.rev_rev) h).symm] at hn'
      exact (congrArg (y (endV darts.tgt t f) _ * ·) hn').trans (mul_zero _)
  rw [Finset.sum_congr rfl key]
  have hwalk : ∀ {a : Bool} {e : List (Bool × Bool)}, e ∈ walks darts.src darts.tgt a n →
      revWalk darts.rev e ∈ walks darts.src darts.tgt (ShadedPlanar.shade a n) n := by
    intro a e he
    have h := hend he
    rw [mem_walks] at he ⊢
    exact ⟨by simp [he.1], h ▸ (isWalk_revWalk darts.src_rev darts.tgt_rev he.2).1⟩
  refine Finset.sum_nbij' (revWalk darts.rev) (revWalk darts.rev)
    (fun e he => by simpa [hss] using hwalk he) (fun e he => hwalk he)
    (fun e _ => revWalk_revWalk darts.rev_rev e) (fun e _ => revWalk_revWalk darts.rev_rev e)
    fun e _ => ?_
  rw [revWalk_revWalk darts.rev_rev]

/-- The function on loops of length two that tells the two edges apart. -/
def edgeSign : darts.Space false := fun v l =>
  if v = false ∧ l = [(false, false), (true, false)] then 1
  else if v = false ∧ l = [(false, true), (true, true)] then -1 else 0

/-- A box whose first part vanishes. -/
def nullBox : Box (false, 1) :=
  ⟨(0, edgeSign), symmetry.mem_graded.2 ⟨⟨zero_mem _, map_zero _⟩, fun v l h => by
    by_cases h1 : v = false ∧ l = [(false, false), (true, false)]
    · exact ⟨h1.1, by simp [h1.2], by simp [h1.1, h1.2, darts], by simp [h1.1, h1.2, darts]⟩
    · by_cases h2 : v = false ∧ l = [(false, true), (true, true)]
      · exact ⟨h2.1, by simp [h2.2], by simp [h2.1, h2.2, darts], by simp [h2.1, h2.2, darts]⟩
      · exact absurd (by simp [edgeSign, h1, h2]) h,
    funext fun v => funext fun l => by
      show edgeSign v (l.map flip) = -edgeSign v l
      rcases l with _ | ⟨⟨a, b⟩, _ | ⟨⟨c, d⟩, _ | ⟨e, r⟩⟩⟩ <;>
        cases v <;> simp [edgeSign, flip]
      cases a <;> cases b <;> cases c <;> cases d <;> simp⟩⟩

/-- It is not zero. -/
theorem nullBox_ne_zero : nullBox ≠ 0 := fun h => by
  have h1 := congrFun (congrFun (congrArg (fun x : Box (false, 1) => x.1.2) h) false)
    [(false, false), (true, false)]
  simp [nullBox, edgeSign] at h1

/-- Its reflection times itself vanishes. -/
theorem eval_star_mul_nullBox :
    symmetry.extension.eval (fun b : Bool => (bif b then nullBox else operations.star nullBox).1)
      (Slice.disc 0 false :: Slice.disc (2 * 1) true :: maxes 1 1)
      (symmetry.extension.unit false) = 0 := by
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons]
  have h : StarCalculus.Symmetry.insPair darts.starCalculus (2 * 1) nullBox.1
      (StarCalculus.Symmetry.insPair darts.starCalculus 0 (operations.star nullBox).1
        (symmetry.extension.unit false)) = 0 := by
    simp [StarCalculus.Symmetry.insPair_apply, operations, nullBox,
      StarCalculus.Symmetry.extension]
  exact (congrArg (symmetry.extension.eval _ (maxes 1 1)) h).trans (map_zero _)

/-- Hence the closure of that product vanishes. -/
theorem eval_closeRight_star_mul_nullBox :
    symmetry.extension.eval
      (fun _ : Unit => symmetry.extension.eval
        (fun b : Bool => (bif b then nullBox else operations.star nullBox).1)
        (Slice.disc 0 false :: Slice.disc (2 * 1) true :: maxes 1 1)
        (symmetry.extension.unit false))
      (Slice.disc 0 () :: maxes 0 1) (symmetry.extension.unit false) = 0 := by
  rw [eval_star_mul_nullBox, SliceCalculus.eval_cons]
  have h : symmetry.extension.ins (s := false) (t := false) 0 0 (symmetry.extension.unit false) =
      0 := by
    rw [map_zero, LinearMap.zero_apply]
  exact (congrArg (symmetry.extension.eval _ (maxes 0 1)) h).trans (map_zero _)

open Classical in
/-- The closure of the product of the reflected box with a box is not negative. -/
theorem exists_closure_star_mul_nonneg {n : ℕ} (x : Box (false, n))
    (hv : Valid (fun _ : Bool => ((false, n) : Colour)) false 0
      (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n) (2 * n))
    (hv2 : Valid (fun _ : Unit => ((false, n) : Colour)) false 0
      (Slice.disc 0 () :: maxes 0 n) 0) :
    ∃ r : ℝ, 0 ≤ r ∧
      (symmetry.extension.eval
        (fun _ : Unit => symmetry.extension.eval
          (fun b : Bool => (bif b then x else operations.star x).1)
          (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n)
          (symmetry.extension.unit false))
        (Slice.disc 0 () :: maxes 0 n) (symmetry.extension.unit false)).1 false [] = (r : ℂ) := by
  let K := darts.starCalculus
  let y : darts.Space false := x.1.1
  have hy : y ∈ darts.graded false (2 * n) := (symmetry.mem_graded.1 x.2).1.1
  have hprod := symmetry.extension.eval_mem (X := fun _ : Bool => ((false, n) : Colour))
    (x := fun b : Bool => (bif b then x else operations.star x).1)
    (fun b => (bif b then x else operations.star x).2) hv (symmetry.extension.unit_mem false)
  refine ⟨∑ e ∈ walks darts.src darts.tgt false n,
    ∑ f ∈ walks darts.src darts.tgt (endV darts.tgt false e) n,
      Complex.normSq (y false (revWalk darts.rev f ++ revWalk darts.rev e)),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _, ?_⟩
  rw [symmetry.fst_eval (X := fun _ : Unit => ((false, n) : Colour)) (fun _ => hprod) hv2
    (symmetry.extension.unit_mem _)]
  have hfst := symmetry.fst_eval (X := fun _ : Bool => ((false, n) : Colour))
    (x := fun b : Bool => (bif b then x else operations.star x).1)
    (fun b => (bif b then x else operations.star x).2) hv (symmetry.extension.unit_mem false)
  simp only [hfst]
  show K.eval (fun _ : Unit => K.eval (fun b : Bool => (bif b then x else operations.star x).1.1)
    (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n) (K.unit false))
    (Slice.disc 0 () :: maxes 0 n) (K.unit false) false [] = _
  rw [SliceCalculus.eval_cons, K.eval_maxes (X := fun _ : Unit => ((false, n) : Colour))]
  show K.contract 0 n (K.ins 0 (K.eval (fun b : Bool => (bif b then x else operations.star x).1.1)
    (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n) (K.unit false)) (K.unit false))
    false [] = _
  rw [K.ins_unit (j := 2 * n)
    (K.eval_mem (X := fun _ : Bool => ((false, n) : Colour))
      (fun b => (symmetry.mem_graded.1 (bif b then x else operations.star x).2).1.1) hv
      (K.unit_mem false))]
  refine (DartGraph.contract_append (G := darts) (b := n) _ false (a := []) [] rfl).trans ?_
  simp only [wtProd_eq, one_mul, List.nil_append, List.append_nil, endV_nil]
  push_cast
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := (mem_walks.1 he).1
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons,
    K.eval_maxes (X := fun _ : Bool => ((false, n) : Colour))]
  show K.contract n n (K.ins (2 * n) y (K.ins 0 (darts.adj y) (K.unit false))) false _ = _
  rw [K.ins_unit (DartGraph.adj_mem hy)]
  refine (DartGraph.contract_append (G := darts) (b := n) _ false (a := e) _ he').trans ?_
  simp only [wtProd_eq, one_mul]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hf' := (mem_walks.1 hf).1
  have hins := DartGraph.ins_append (G := darts) (t := false) hy (darts.adj y) false
    (a := e ++ f) (b := revWalk darts.rev f ++ revWalk darts.rev e) []
    (show (e ++ f).length = 2 * n by simp [he', hf', two_mul])
    (show (revWalk darts.rev f ++ revWalk darts.rev e).length = 2 * n by
      simp [he', hf', two_mul])
  simp only [List.append_nil, List.append_assoc] at hins
  refine hins.trans ?_
  have hend : endV darts.tgt false (e ++ f) = false := by
    have h := DartGraph.col_endV (G := darts) (v := false) (l := e ++ f)
      ((isWalk_append _ _ _).2 ⟨(mem_walks.1 he).2, (mem_walks.1 hf).2⟩)
    rw [List.length_append, he', hf', ← two_mul, PlanarEmbedding.shade_even _ (even_two_mul n)]
      at h
    exact h
  rw [DartGraph.adj_apply, revWalk_append, hend, Complex.mul_conj]

end PlanarEmbedding.DegenerateFlip

end
