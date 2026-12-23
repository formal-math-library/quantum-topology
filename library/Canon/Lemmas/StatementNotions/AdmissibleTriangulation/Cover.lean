import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Sheets
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Three open sets of the space of a triangulation

The space of a triangulation without its vertices is covered by the interiors of the tetrahedra, a
neighbourhood of the open faces and one of the open edges.  These sets and their intersections
consist of convex pieces of the tetrahedra, given by inequalities between the coordinates.

## Main definitions

* `TriangulatedSpace.tetSheets`, `TriangulatedSpace.faceSheets`, `TriangulatedSpace.edgeSheets`: the
  pieces of the three sets.
* `TriangulatedSpace.sideSheets`, `TriangulatedSpace.tetEdgeSheets`, `TriangulatedSpace.flagSheets`,
  `TriangulatedSpace.tetFlagSheets`: the pieces of their intersections.
-/

noncomputable section

open QuantumTeichmuller Topology TuraevViro

namespace StatementNotions

namespace TriangulatedSpace

/-- The points whose coordinates satisfy the strict inequalities of `r`, and are positive if `P`
holds. -/
def cone (r : Fin 4 → Fin 4 → Prop) (P : Prop) : Set (Fin 4 → ℝ) :=
  (⋂ (a : Fin 4) (b : Fin 4) (_ : r a b), {x | x a - x b < 0}) ∩
    ⋂ (_ : P) (a : Fin 4), {x | 0 < x a}

theorem mem_cone {r : Fin 4 → Fin 4 → Prop} {P : Prop} {x : Fin 4 → ℝ} :
    x ∈ cone r P ↔ (∀ a b, r a b → x a < x b) ∧ (P → ∀ a, 0 < x a) := by
  simp [cone, sub_neg]

theorem isOpen_cone (r : Fin 4 → Fin 4 → Prop) (P : Prop) : IsOpen (cone r P) := by
  refine IsOpen.inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop))
    (isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun a =>
      isOpen_lt (by fun_prop) (by fun_prop))

theorem convex_cone (r : Fin 4 → Fin 4 → Prop) (P : Prop) : Convex ℝ (cone r P) := by
  refine Convex.inter (convex_iInter fun a => convex_iInter fun b => convex_iInter fun _ => ?_)
    (convex_iInter fun _ => convex_iInter fun a => ?_)
  · exact convex_halfSpace_lt (f := fun x : Fin 4 → ℝ => x a - x b)
      ⟨fun x y => by simp only [Pi.add_apply]; ring, fun c x => by simp [mul_sub]⟩ 0
  · exact convex_halfSpace_gt (f := fun x : Fin 4 → ℝ => x a)
      ⟨fun x y => rfl, fun c x => rfl⟩ 0

/-- The coordinate `i` is smaller than the others. -/
def Least (i a b : Fin 4) : Prop :=
  a = i ∧ b ≠ i

/-- The coordinates of the edge `s` are larger than the others. -/
def Top (s : TetEdge) (a b : Fin 4) : Prop :=
  a ∉ s.1 ∧ b ∈ s.1

/-- The coordinate `i` is smaller than the others, and the coordinate of the `k`-th vertex of the
side opposite to `i` is smaller than the remaining two. -/
def Flag (i : Fin 4) (k : Fin 3) (a b : Fin 4) : Prop :=
  Least i a b ∨ a = i.succAbove k ∧ b ≠ i ∧ b ≠ i.succAbove k

/-- The point with the coordinate `u` at `i` and the other coordinates equal. -/
def leastCentre (u : Set.Icc (0 : ℝ) (1 / 8)) (i : Fin 4) : stdSimplex ℝ (Fin 4) :=
  ⟨i.insertNth (u : ℝ) fun _ => (1 - u) / 3, fun a => by
    obtain ⟨u, hu, hu'⟩ := u
    induction a using i.succAboveCases with
    | x => simpa using hu
    | p m => simp; linarith, by
    rw [Fin.sum_univ_succAbove _ i]
    simp
    ring⟩

theorem leastCentre_self (u : Set.Icc (0 : ℝ) (1 / 8)) (i : Fin 4) : leastCentre u i i = u :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i (u : ℝ) fun _ => (1 - u) / 3

theorem leastCentre_succAbove (u : Set.Icc (0 : ℝ) (1 / 8)) (i : Fin 4) (m : Fin 3) :
    leastCentre u i (i.succAbove m) = (1 - u) / 3 :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i (u : ℝ) (fun _ => (1 - u) / 3) m

/-- The point with the coordinate `u` off the edge `s` and equal coordinates on it. -/
def topCentre (u : Set.Icc (0 : ℝ) (1 / 8)) (s : TetEdge) : stdSimplex ℝ (Fin 4) :=
  ⟨fun a => if a ∈ s.1 then 1 / 2 - u else u, fun a => by
    obtain ⟨u, hu, hu'⟩ := u
    dsimp only
    split_ifs <;> linarith, by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, s.2, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_univ_sdiff, s.2]
    norm_num
    ring⟩

/-- The point with the coordinate `u` at `i`, `1 / 5` at the `k`-th vertex of the side opposite to
`i`, and two equal coordinates. -/
def flagCentre (u : Set.Icc (0 : ℝ) (1 / 8)) (i : Fin 4) (k : Fin 3) : stdSimplex ℝ (Fin 4) :=
  ⟨i.insertNth (u : ℝ) fun m => if m = k then 1 / 5 else (4 / 5 - u) / 2, fun a => by
    obtain ⟨u, hu, hu'⟩ := u
    induction a using i.succAboveCases with
    | x => simpa using hu
    | p m => simp only [Fin.insertNth_apply_succAbove]; split_ifs <;> linarith, by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    fin_cases k <;> simp [Fin.sum_univ_three] <;> ring⟩

theorem flagCentre_self (u : Set.Icc (0 : ℝ) (1 / 8)) (i : Fin 4) (k : Fin 3) :
    flagCentre u i k i = u :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i (u : ℝ)
    fun m => if m = k then 1 / 5 else (4 / 5 - u) / 2

theorem flagCentre_succAbove (u : Set.Icc (0 : ℝ) (1 / 8)) (i : Fin 4) (k m : Fin 3) :
    flagCentre u i k (i.succAbove m) = if m = k then 1 / 5 else (4 / 5 - (u : ℝ)) / 2 :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i (u : ℝ)
    (fun m => if m = k then 1 / 5 else (4 / 5 - u) / 2) m

theorem leastCentre_mem {u : Set.Icc (0 : ℝ) (1 / 8)} {P : Prop} (hP : P → 0 < (u : ℝ))
    (i : Fin 4) : (leastCentre u i : Fin 4 → ℝ) ∈ cone (Least i) P := by
  obtain ⟨u, hu, hu'⟩ := u
  refine mem_cone.2 ⟨?_, fun h a => ?_⟩
  · rintro a b ⟨rfl, hb⟩
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hb
    change a.insertNth (α := fun _ => ℝ) u (fun _ => (1 - u) / 3) a <
      a.insertNth (α := fun _ => ℝ) u (fun _ => (1 - u) / 3) (a.succAbove m)
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    linarith
  · change 0 < i.insertNth (α := fun _ => ℝ) u (fun _ => (1 - u) / 3) a
    induction a using i.succAboveCases with
    | x => simpa using hP h
    | p m => simp; linarith

theorem topCentre_mem {u : Set.Icc (0 : ℝ) (1 / 8)} {P : Prop} (hP : P → 0 < (u : ℝ))
    (s : TetEdge) : (topCentre u s : Fin 4 → ℝ) ∈ cone (Top s) P := by
  obtain ⟨u, hu, hu'⟩ := u
  refine mem_cone.2 ⟨?_, fun h a => ?_⟩
  · rintro a b ⟨ha, hb⟩
    change (if a ∈ s.1 then 1 / 2 - u else u) < if b ∈ s.1 then 1 / 2 - u else u
    rw [if_neg ha, if_pos hb]
    linarith
  · change 0 < if a ∈ s.1 then 1 / 2 - u else u
    have := hP h
    split_ifs
    · linarith
    · exact this

theorem flagCentre_mem {u : Set.Icc (0 : ℝ) (1 / 8)} {P : Prop} (hP : P → 0 < (u : ℝ))
    (i : Fin 4) (k : Fin 3) : (flagCentre u i k : Fin 4 → ℝ) ∈ cone (Flag i k) P := by
  obtain ⟨u, hu, hu'⟩ := u
  refine mem_cone.2 ⟨?_, fun h a => ?_⟩
  · rintro a b (⟨rfl, hb⟩ | ⟨rfl, hb, hb'⟩)
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hb
      change a.insertNth (α := fun _ => ℝ) u (fun m => if m = k then 1 / 5 else (4 / 5 - u) / 2) a <
        a.insertNth (α := fun _ => ℝ) u (fun m => if m = k then 1 / 5 else (4 / 5 - u) / 2)
          (a.succAbove m)
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      split_ifs <;> linarith
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hb
      change i.insertNth (α := fun _ => ℝ) u (fun m => if m = k then 1 / 5 else (4 / 5 - u) / 2)
          (i.succAbove k) <
        i.insertNth (α := fun _ => ℝ) u (fun m => if m = k then 1 / 5 else (4 / 5 - u) / 2)
          (i.succAbove m)
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, if_pos rfl,
        if_neg fun h : m = k => hb' (h ▸ rfl)]
      linarith
  · change 0 < i.insertNth (α := fun _ => ℝ) u (fun m => if m = k then 1 / 5 else (4 / 5 - u) / 2) a
    induction a using i.succAboveCases with
    | x => simpa using hP h
    | p m => simp only [Fin.insertNth_apply_succAbove]; split_ifs <;> linarith

theorem eq_of_mem_cone_least {i j : Fin 4} {P : Prop} {x : Fin 4 → ℝ} (hi : x ∈ cone (Least i) P)
    (hj : x ∈ cone (Least j) P) : i = j :=
  not_not.1 fun h => ((mem_cone.1 hi).1 i j ⟨rfl, Ne.symm h⟩).asymm ((mem_cone.1 hj).1 j i ⟨rfl, h⟩)

theorem eq_of_mem_cone_top {s s' : TetEdge} {P : Prop} {x : Fin 4 → ℝ} (hs : x ∈ cone (Top s) P)
    (hs' : x ∈ cone (Top s') P) : s = s' := by
  by_contra h
  have hc : s.1.card = s'.1.card := s.2.trans s'.2.symm
  obtain ⟨a, ha, ha'⟩ := Finset.not_subset.1 fun h' =>
    h (Subtype.ext (Finset.eq_of_subset_of_card_le h' hc.ge))
  obtain ⟨b, hb, hb'⟩ := Finset.not_subset.1 fun h' =>
    h (Subtype.ext (Finset.eq_of_subset_of_card_le h' hc.le).symm)
  exact ((mem_cone.1 hs).1 b a ⟨hb', ha⟩).asymm ((mem_cone.1 hs').1 a b ⟨ha', hb⟩)

theorem cone_flag_subset (i : Fin 4) (k : Fin 3) (P : Prop) :
    cone (Flag i k) P ⊆ cone (Least i) P :=
  fun _ hx => mem_cone.2 ⟨fun a b h => (mem_cone.1 hx).1 a b (.inl h), (mem_cone.1 hx).2⟩

theorem eq_of_mem_cone_flag {i j : Fin 4} {k l : Fin 3} {P : Prop} {x : Fin 4 → ℝ}
    (hi : x ∈ cone (Flag i k) P) (hj : x ∈ cone (Flag j l) P) : i = j ∧ k = l := by
  obtain rfl := eq_of_mem_cone_least (cone_flag_subset _ _ _ hi) (cone_flag_subset _ _ _ hj)
  refine ⟨rfl, not_not.1 fun h => ?_⟩
  exact ((mem_cone.1 hi).1 _ _ (.inr ⟨rfl, i.succAbove_ne l, fun e =>
    h (i.succAbove_right_injective e).symm⟩)).asymm ((mem_cone.1 hj).1 _ _
      (.inr ⟨rfl, i.succAbove_ne k, fun e => h (i.succAbove_right_injective e)⟩))

variable {X : OrderedTriangulation}

/-- Pieces inside the tetrahedra, where nothing is glued. -/
def interiorSheets {K : Type} (tet : K → X.Tet) (r : K → Fin 4 → Fin 4 → Prop)
    (c : K → stdSimplex ℝ (Fin 4)) (hc : ∀ k, (c k : Fin 4 → ℝ) ∈ cone (r k) True)
    (h : ∀ {k k' : K} {x : Fin 4 → ℝ}, tet k = tet k' → x ∈ cone (r k) True →
      x ∈ cone (r k') True → k = k') : Sheets X K where
  Piece := K
  tet := tet
  region k := cone (r k) True
  centre := c
  label := id
  isOpen_region _ := isOpen_cone _ _
  convex_region _ := convex_cone _ _
  centre_mem := hc
  eq_of_mem := h
  glue h _ hx := absurd h.2.1 ((mem_cone.1 hx).2 trivial _).ne'
  base k := ofPoint ⟨tet k, c k⟩
  base_label _ := rfl
  exists_label_eq j := ⟨j, rfl⟩

theorem GluesAlong.eq_of_mem_least {i j : Fin 4} {p q : Point X} {P : Prop}
    (h : GluesAlong X j p q) (hp : (p.2 : Fin 4 → ℝ) ∈ cone (Least i) P) : j = i :=
  not_not.1 fun hj => ((p.2.2.1 i).trans_lt ((mem_cone.1 hp).1 i j ⟨rfl, hj⟩)).ne h.2.1.symm

theorem GluesAlong.mem_least {i : Fin 4} {p q : Point X} (h : GluesAlong X i p q)
    (hp : (p.2 : Fin 4 → ℝ) ∈ cone (Least i) False) :
    (q.2 : Fin 4 → ℝ) ∈ cone (Least (X.partner (p.1, i)).2) False := by
  refine mem_cone.2 ⟨?_, False.elim⟩
  rintro a b ⟨rfl, hb⟩
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hb
  rw [h.2.2.1, h.2.2.2, ← h.2.1]
  exact (mem_cone.1 hp).1 _ _ ⟨rfl, i.succAbove_ne m⟩

theorem GluesAlong.mem_flag {i : Fin 4} {k : Fin 3} {p q : Point X} (h : GluesAlong X i p q)
    (hp : (p.2 : Fin 4 → ℝ) ∈ cone (Flag i k) False) :
    (q.2 : Fin 4 → ℝ) ∈ cone (Flag (X.partner (p.1, i)).2 k) False := by
  refine mem_cone.2 ⟨?_, False.elim⟩
  rintro a b (hab | ⟨rfl, hb, hb'⟩)
  · exact (mem_cone.1 (h.mem_least (cone_flag_subset _ _ _ hp))).1 a b hab
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hb
    rw [h.2.2.2, h.2.2.2]
    exact (mem_cone.1 hp).1 _ _ (.inr ⟨rfl, i.succAbove_ne m, fun e =>
      hb' (congrArg _ (i.succAbove_right_injective e))⟩)

theorem gluesAlong_leastCentre (s : X.Tet × Fin 4) : GluesAlong X s.2
    ⟨s.1, leastCentre ⟨0, by norm_num⟩ s.2⟩
    ⟨(X.partner s).1, leastCentre ⟨0, by norm_num⟩ (X.partner s).2⟩ :=
  ⟨rfl, leastCentre_self _ _, leastCentre_self _ _, fun k =>
    (leastCentre_succAbove _ _ k).trans (leastCentre_succAbove _ _ k).symm⟩

theorem gluesAlong_flagCentre (s : X.Tet × Fin 4) (k : Fin 3) : GluesAlong X s.2
    ⟨s.1, flagCentre ⟨0, by norm_num⟩ s.2 k⟩
    ⟨(X.partner s).1, flagCentre ⟨0, by norm_num⟩ (X.partner s).2 k⟩ :=
  ⟨rfl, flagCentre_self _ _ _, flagCentre_self _ _ _, fun m =>
    (flagCentre_succAbove _ _ k m).trans (flagCentre_succAbove _ _ k m).symm⟩

theorem face_partner (s : X.Tet × Fin 4) :
    X.face (X.partner s).1 (X.partner s).2 = X.face s.1 s.2 :=
  (Quot.sound (r := fun s s' => X.partner s = s') rfl).symm

variable (X) in
/-- The neighbourhoods of the open faces. -/
def faceSheets : Sheets X X.Face where
  Piece := X.Tet × Fin 4
  tet := Prod.fst
  region s := cone (Least s.2) False
  centre s := leastCentre ⟨0, by norm_num⟩ s.2
  label s := X.face s.1 s.2
  isOpen_region _ := isOpen_cone _ _
  convex_region _ := convex_cone _ _
  centre_mem s := leastCentre_mem False.elim s.2
  eq_of_mem h hx hx' := Prod.ext h (eq_of_mem_cone_least hx hx')
  glue {i p q s} h hs hp := by
    obtain ⟨t, j⟩ := s
    obtain rfl := h.eq_of_mem_least hp
    obtain rfl : t = p.1 := hs
    exact ⟨X.partner (p.1, i), h.1.symm, h.mem_least hp, face_partner (p.1, i),
      gluesAlong_leastCentre (p.1, i)⟩
  base := Quot.lift (fun s => ofPoint ⟨s.1, leastCentre ⟨0, by norm_num⟩ s.2⟩) (by
    rintro s _ rfl
    exact ofPoint_eq_ofPoint (gluesAlong_leastCentre s))
  base_label _ := rfl
  exists_label_eq j := Quot.exists_rep j

variable (X) in
/-- The neighbourhoods of the open faces, cut along the medians: the parts at the edges. -/
def flagSheets : Sheets X (X.Face × Fin 3) where
  Piece := (X.Tet × Fin 4) × Fin 3
  tet s := s.1.1
  region s := cone (Flag s.1.2 s.2) False
  centre s := flagCentre ⟨0, by norm_num⟩ s.1.2 s.2
  label s := (X.face s.1.1 s.1.2, s.2)
  isOpen_region _ := isOpen_cone _ _
  convex_region _ := convex_cone _ _
  centre_mem s := flagCentre_mem False.elim s.1.2 s.2
  eq_of_mem h hx hx' := Prod.ext (Prod.ext h (eq_of_mem_cone_flag hx hx').1)
    (eq_of_mem_cone_flag hx hx').2
  glue {i p q s} h hs hp := by
    obtain ⟨⟨t, j⟩, k⟩ := s
    obtain rfl := h.eq_of_mem_least (cone_flag_subset _ _ _ hp)
    obtain rfl : t = p.1 := hs
    exact ⟨(X.partner (p.1, i), k), h.1.symm, h.mem_flag hp,
      Prod.ext (face_partner (p.1, i)) rfl, gluesAlong_flagCentre (p.1, i) k⟩
  base j := Quot.lift (fun s => ofPoint ⟨s.1, flagCentre ⟨0, by norm_num⟩ s.2 j.2⟩) (by
    rintro s _ rfl
    exact ofPoint_eq_ofPoint (gluesAlong_flagCentre s j.2)) j.1
  base_label _ := rfl
  exists_label_eq j := by
    obtain ⟨⟨s⟩, k⟩ := j
    exact ⟨(s, k), rfl⟩

theorem topCentre_apply (u : Set.Icc (0 : ℝ) (1 / 8)) (s : TetEdge) (a : Fin 4) :
    topCentre u s a = if a ∈ s.1 then 1 / 2 - (u : ℝ) else u :=
  rfl

theorem succAbove_mem_pair {i : Fin 4} {j k m : Fin 3} :
    i.succAbove m ∈ ({i.succAbove j, i.succAbove k} : Finset (Fin 4)) ↔ m = j ∨ m = k := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.succAbove_right_inj]

theorem notMem_pair {i : Fin 4} {j k : Fin 3} :
    i ∉ ({i.succAbove j, i.succAbove k} : Finset (Fin 4)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨(i.succAbove_ne j).symm, (i.succAbove_ne k).symm⟩

theorem gluesAlong_topCentre {t : X.Tet} {i : Fin 4} {j k : Fin 3} {s s' : TetEdge}
    (hs : s.1 = {i.succAbove j, i.succAbove k})
    (hs' : s'.1 = {(X.partner (t, i)).2.succAbove j, (X.partner (t, i)).2.succAbove k}) :
    GluesAlong X i ⟨t, topCentre ⟨0, by norm_num⟩ s⟩
      ⟨(X.partner (t, i)).1, topCentre ⟨0, by norm_num⟩ s'⟩ := by
  refine ⟨rfl, ?_, ?_, fun m => ?_⟩
  · rw [topCentre_apply, if_neg (hs ▸ notMem_pair)]
  · rw [topCentre_apply, if_neg (hs' ▸ notMem_pair)]
  · simp only [topCentre_apply, hs, hs', succAbove_mem_pair]

theorem edge_partner {t : X.Tet} {i : Fin 4} {j k : Fin 3} {s s' : TetEdge}
    (hs : s.1 = {i.succAbove j, i.succAbove k})
    (hs' : s'.1 = {(X.partner (t, i)).2.succAbove j, (X.partner (t, i)).2.succAbove k}) :
    X.edge (X.partner (t, i)).1 s' = X.edge t s := by
  by_cases h : X.partner (t, i) = (t, i)
  · rw [h] at hs' ⊢
    rw [Subtype.ext (hs'.trans hs.symm)]
  · exact (Quot.sound (r := X.EdgeStep) (a := (t, s)) (b := ((X.partner (t, i)).1, s'))
      ⟨i, j, k, h, rfl, hs, hs'⟩).symm

theorem exists_eq_pair {i : Fin 4} {s : TetEdge} (hi : i ∉ s.1) :
    ∃ j k : Fin 3, j ≠ k ∧ s.1 = {i.succAbove j, i.succAbove k} := by
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s.2
  have ha : a ≠ i := fun h => hi (by simp [hs, h])
  have hb : b ≠ i := fun h => hi (by simp [hs, h])
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ha
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hb
  exact ⟨j, k, fun h => hab (h ▸ rfl), hs⟩

theorem GluesAlong.notMem_of_mem_top {i : Fin 4} {s : TetEdge} {p q : Point X} {P : Prop}
    (h : GluesAlong X i p q) (hp : (p.2 : Fin 4 → ℝ) ∈ cone (Top s) P) : i ∉ s.1 := by
  intro hi
  obtain ⟨a, ha⟩ : ∃ a, a ∉ s.1 := by
    by_contra! hall
    have := Finset.card_le_card (fun a _ => hall a : Finset.univ ⊆ s.1)
    rw [s.2] at this
    simp at this
  exact ((p.2.2.1 a).trans_lt ((mem_cone.1 hp).1 a i ⟨ha, hi⟩)).ne h.2.1.symm

theorem GluesAlong.mem_top {i : Fin 4} {j k : Fin 3} {s s' : TetEdge} {p q : Point X}
    (h : GluesAlong X i p q) (hp : (p.2 : Fin 4 → ℝ) ∈ cone (Top s) False)
    (hs : s.1 = {i.succAbove j, i.succAbove k})
    (hs' : s'.1 = {(X.partner (p.1, i)).2.succAbove j, (X.partner (p.1, i)).2.succAbove k}) :
    (q.2 : Fin 4 → ℝ) ∈ cone (Top s') False := by
  refine mem_cone.2 ⟨fun a b ⟨ha, hb⟩ => ?_, False.elim⟩
  have hb' : b ≠ (X.partner (p.1, i)).2 := fun e => notMem_pair (hs' ▸ e ▸ hb)
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hb'
  rw [hs', succAbove_mem_pair] at hb
  have hm : i.succAbove m ∈ s.1 := hs ▸ succAbove_mem_pair.2 hb
  rcases eq_or_ne a (X.partner (p.1, i)).2 with rfl | ha'
  · rw [h.2.2.1, h.2.2.2, ← h.2.1]
    exact (mem_cone.1 hp).1 _ _ ⟨h.notMem_of_mem_top hp, hm⟩
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq ha'
    rw [h.2.2.2, h.2.2.2]
    rw [hs', succAbove_mem_pair] at ha
    exact (mem_cone.1 hp).1 _ _ ⟨fun hl => ha (succAbove_mem_pair.1 (hs ▸ hl)), hm⟩

variable (X) in
/-- The neighbourhoods of the open edges. -/
def edgeSheets : Sheets X X.Edge where
  Piece := X.Tet × TetEdge
  tet := Prod.fst
  region s := cone (Top s.2) False
  centre s := topCentre ⟨0, by norm_num⟩ s.2
  label s := X.edge s.1 s.2
  isOpen_region _ := isOpen_cone _ _
  convex_region _ := convex_cone _ _
  centre_mem s := topCentre_mem False.elim s.2
  eq_of_mem h hx hx' := Prod.ext h (eq_of_mem_cone_top hx hx')
  glue {i p q s} h hs hp := by
    obtain ⟨t, s⟩ := s
    obtain rfl : t = p.1 := hs
    obtain ⟨j, k, hjk, e⟩ := exists_eq_pair (h.notMem_of_mem_top hp)
    let s' : TetEdge := ⟨{(X.partner (p.1, i)).2.succAbove j, (X.partner (p.1, i)).2.succAbove k},
      Finset.card_pair fun e => hjk (Fin.succAbove_right_injective e)⟩
    exact ⟨((X.partner (p.1, i)).1, s'), h.1.symm, h.mem_top hp e rfl, edge_partner e rfl,
      gluesAlong_topCentre e rfl⟩
  base := Quot.lift (fun s => ofPoint ⟨s.1, topCentre ⟨0, by norm_num⟩ s.2⟩) (by
    rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨i, j, k, -, h1, h2, h3⟩
    obtain rfl : t' = (X.partner (t, i)).1 := h1
    exact ofPoint_eq_ofPoint (gluesAlong_topCentre h2 h3))
  base_label _ := rfl
  exists_label_eq j := by
    obtain ⟨s, hs⟩ := Quot.exists_rep j
    exact ⟨s, hs⟩

variable (X) in
/-- The interiors of the tetrahedra. -/
def tetSheets : Sheets X X.Tet :=
  interiorSheets id (fun _ _ _ => False) (fun _ => leastCentre ⟨1 / 10, by norm_num⟩ 0)
    (fun _ => mem_cone.2 ⟨fun _ _ => False.elim,
      (mem_cone.1 (leastCentre_mem (P := True) (fun _ => by norm_num) 0)).2⟩) fun h _ _ => h

variable (X) in
/-- The parts of the interiors of the tetrahedra at the sides. -/
def sideSheets : Sheets X (X.Tet × Fin 4) :=
  interiorSheets Prod.fst (fun s => Least s.2) (fun s => leastCentre ⟨1 / 10, by norm_num⟩ s.2)
    (fun s => leastCentre_mem (fun _ => by norm_num) s.2) fun h hx hx' =>
      Prod.ext h (eq_of_mem_cone_least hx hx')

variable (X) in
/-- The parts of the interiors of the tetrahedra at the edges. -/
def tetEdgeSheets : Sheets X (X.Tet × TetEdge) :=
  interiorSheets Prod.fst (fun s => Top s.2) (fun s => topCentre ⟨1 / 10, by norm_num⟩ s.2)
    (fun s => topCentre_mem (fun _ => by norm_num) s.2) fun h hx hx' =>
      Prod.ext h (eq_of_mem_cone_top hx hx')

variable (X) in
/-- The parts of the interiors of the tetrahedra at a side and at an edge of it. -/
def tetFlagSheets : Sheets X ((X.Tet × Fin 4) × Fin 3) :=
  interiorSheets (fun s => s.1.1) (fun s => Flag s.1.2 s.2)
    (fun s => flagCentre ⟨1 / 10, by norm_num⟩ s.1.2 s.2)
    (fun s => flagCentre_mem (fun _ => by norm_num) s.1.2 s.2) fun h hx hx' =>
      Prod.ext (Prod.ext h (eq_of_mem_cone_flag hx hx').1) (eq_of_mem_cone_flag hx hx').2

end TriangulatedSpace

end StatementNotions

end
