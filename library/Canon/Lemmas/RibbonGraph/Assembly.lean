/-
Ribbon diagrams assembled from pieces of ribbons joined end to end.
-/
import Canon.Lemmas.RibbonGraph.Merge
import Canon.Lemmas.RibbonGraph.Straighten

/-!
# Diagrams assembled from pieces of ribbons

A ribbon diagram may be given by coupons and pieces of ribbons, some of whose bases are joined in
pairs so that the pieces fit together smoothly. This file assembles the pieces: the chains of
pieces are the ribbons of a diagram, and the figure of that diagram is computed from the pieces.

## Main definitions

* `RibbonGraphB.Assembly`: coupons and pieces of ribbons in the cube, joined end to end.
* `RibbonGraphB.Assembly.diagram`: the diagram that they form.
* `RibbonGraphB.Assembly.copy`: an assembly with the data that it is known to have.

## Main results

* `RibbonGraphB.Assembly.figure_diagram`: the figure of the diagram of an assembly.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

open Chain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Parameters of a piece read from one of its bases -/

theorem trav_eq_fromEnd {P E : Type*} (γ : P → ℝ → E) (x : P × Bool) (u : ℝ) :
    trav γ x u = γ x.1 (fromEnd x.2 (-u)) := by
  rcases x with ⟨p, e⟩
  cases e
  · simp [trav, fromEnd, level, outward]
  · simp only [trav, fromEnd, level, outward, if_true]
    congr 1
    ring

/-- A parameter of a piece, counted from its base `e`, is at the base `e'` only at one of the
two ends of the piece. -/
theorem eq_zero_or_one_of_eq_level {e e' : Bool} {u : ℝ}
    (h : (if e then 1 - u else u) = level e') : (e' = e ∧ u = 0) ∨ (e' = !e ∧ u = 1) := by
  cases e <;> cases e' <;> simp [level] at h ⊢ <;> linarith

theorem ite_sub_mem_Icc (e : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (if e then 1 - u else u) ∈ Icc (0 : ℝ) 1 := by
  cases e
  · simpa using hu
  · simp only [if_true, mem_Icc]
    constructor <;> linarith [hu.1, hu.2]

/-- The object that a base of a piece of ribbon contributes to a coupon: the colour of the piece
if it is directed upwards there, and its dual otherwise. -/
def pieceColour {P : Type} (dir : P → Bool) (col : P → C) (below : Bool) (z : P × Bool) : C :=
  if ((z.2 == dir z.1) == below) then col z.1 else (col z.1)ᘁ

/-- Coupons `c : K` and pieces of ribbons `p : P` in the cube, with bottom `A` and top `D`.
The pieces are directed, coloured and framed curves. Some of their bases are joined in pairs by
the matching `M`, where the two pieces fit together smoothly, with the same colour and direction;
other bases are attached to the coupons, and the remaining ones lie on the bottom and top faces
at the points of `A` and `D`. Otherwise the pieces and coupons satisfy the conditions of a
ribbon diagram. -/
structure Assembly (A D : Boundary C) (P K : Type) [Finite P] [Finite K] where
  /-- The matching of the joined bases. -/
  M : Matching P
  /-- The directions of the pieces. -/
  dir : P → Bool
  /-- The colours of the pieces. -/
  col : P → C
  /-- The bases attached to the bottom or top base of a coupon, in order. -/
  legs : K → Bool → List (P × Bool)
  /-- The colours of the coupons. -/
  arrow : K → Arrow C
  /-- The core curves of the pieces. -/
  curve : P → ℝ → ℝ × ℝ × ℝ
  /-- The framings of the pieces. -/
  frame : P → ℝ → ℝ × ℝ × ℝ
  /-- The squares of the coupons. -/
  plaque : K → ℝ × ℝ → ℝ × ℝ × ℝ
  legs_nodup : ∀ c top, (legs c top).Nodup
  legs_disjoint : ∀ c top c' top', (c, top) ≠ (c', top') → (legs c top).Disjoint (legs c' top')
  legs_unmatched : ∀ c top, ∀ z ∈ legs c top, M.mate z = z
  mate_col : ∀ z, col (M.mate z).1 = col z.1
  mate_dir : ∀ z, M.mate z ≠ z → (dir (M.mate z).1 == !(M.mate z).2) = (dir z.1 == z.2)
  arrow_left : ∀ c, (arrow c).left = tensorList ((legs c false).map (pieceColour dir col true))
  arrow_right : ∀ c, (arrow c).right = tensorList ((legs c true).map (pieceColour dir col false))
  curve_contDiff : ∀ p, ContDiff ℝ ∞ (curve p)
  frame_contDiff : ∀ p, ContDiff ℝ ∞ (frame p)
  plaque_contDiff : ∀ c, ContDiff ℝ ∞ (plaque c)
  fits_curve : M.Fits curve
  fits_frame : M.Fits frame
  independent : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (curve p) s, frame p s]
  curve_injective : ∀ p p' s s', s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
    curve p s = curve p' s' → (p = p' ∧ s = s') ∨
      ∃ e e', s = level e ∧ s' = level e' ∧ M.mate (p, e) = (p', e') ∧ (p, e) ≠ (p', e')
  plaque_upward : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (plaque c) q (0, 1)).2.2
  plaque_immersion : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (plaque c) q)
  plaque_injective : ∀ c c' q q', q ∈ unitSquare → q' ∈ unitSquare →
    plaque c q = plaque c' q' → c = c' ∧ q = q'
  plaque_mem_openCube : ∀ c, ∀ q ∈ unitSquare, plaque c q ∈ openCube
  curve_plaque : ∀ p c s q, s ∈ Icc (0 : ℝ) 1 → q ∈ unitSquare → curve p s = plaque c q →
    ∃ e top, (p, e) ∈ legs c top ∧ s = level e ∧ q.2 = level top
  legs_attached : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun z x => IsLegAt (curve z.1) (frame z.1) (plaque c) z.2 top x) (legs c top) xs
  curve_mem_openCube : ∀ p s, s ∈ Icc (0 : ℝ) 1 →
    (∀ e, M.mate (p, e) = (p, e) → (∀ c top, (p, e) ∉ legs c top) → s ≠ level e) →
      curve p s ∈ openCube
  outer_end : ∀ z, M.mate z = z → (∀ c top, z ∉ legs c top) →
    ∃ top, ∃ a ∈ (if top then D else A).pts, col z.1 = a.2.2.1 ∧
      a.2.2.2 = ((z.2 == dir z.1) == top) ∧
        IsVerticalEnd (curve z.1) (frame z.1) z.2 top a.1 a.2.1
  boundary_covered : ∀ top, ∀ a ∈ (if top then D else A).pts, ∃ z, M.mate z = z ∧
    (∀ c top, z ∉ legs c top) ∧ curve z.1 (level z.2) = (a.1.1, a.1.2, level top)

namespace Assembly

variable {A D : Boundary C} {P K : Type} [Finite P] [Finite K] (T : Assembly A D P K)

/-! ### The ribbon graph of the chains -/

/-- Whether a piece is run through in its direction when it is traversed from the base
`x.2`. -/
def fwd (x : P × Bool) : Bool :=
  T.dir x.1 == !x.2

theorem col_piece (R : T.M.Chain) (j : ℕ) :
    T.col (T.M.piece R j).1 = T.col (T.M.start R).1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [T.M.piece_succ, T.mate_col]
    exact ih

theorem fwd_piece (R : T.M.Chain) {j : ℕ} (hj : j < T.M.len R) :
    T.fwd (T.M.piece R j) = T.fwd (T.M.start R) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := T.M.mate_turn_piece_ne (R := R) (j := j) (Or.inl hj)
    have h2 := T.mate_dir _ h1
    rw [T.M.piece_succ, ← ih (by omega)]
    unfold fwd
    rw [h2]
    simp [turn]

/-- The chains of pieces, numbered. -/
noncomputable def chain (r : Fin (Nat.card T.M.Chain)) : T.M.Chain :=
  (Finite.equivFin _).symm r

/-- The number of a chain. -/
noncomputable def idx (R : T.M.Chain) : Fin (Nat.card T.M.Chain) :=
  Finite.equivFin _ R

@[simp]
theorem chain_idx (R : T.M.Chain) : T.chain (T.idx R) = R :=
  Equiv.symm_apply_apply _ _

@[simp]
theorem idx_chain (r : Fin (Nat.card T.M.Chain)) : T.idx (T.chain r) = r :=
  Equiv.apply_symm_apply _ _

open Classical in
/-- The base of a ribbon at an unmatched base of a piece: the bottom base if the piece is the
first one of its chain, traversed from that base, and the top base otherwise. -/
noncomputable def endMap (z : P × Bool) : Fin (Nat.card T.M.Chain) × Bool :=
  (T.idx (T.M.chainOf z), decide (z ≠ T.M.piece (T.M.chainOf z) 0))

open Classical in
theorem endMap_cases {z : P × Bool} (hz : T.M.mate z = z) :
    (z = T.M.piece (T.M.chainOf z) 0 ∧ T.endMap z = (T.idx (T.M.chainOf z), false)) ∨
      (z = turn (T.M.piece (T.M.chainOf z) (T.M.len (T.M.chainOf z) - 1)) ∧
        T.endMap z = (T.idx (T.M.chainOf z), true)) := by
  rcases T.M.eq_piece_of_mate_eq hz with h | h
  · refine Or.inl ⟨h, ?_⟩
    unfold endMap
    rw [decide_eq_false (not_not.2 h)]
  · refine Or.inr ⟨h, ?_⟩
    have hne : z ≠ T.M.piece (T.M.chainOf z) 0 := fun h0 =>
      T.M.turn_piece_last_ne_piece_zero (T.M.chainOf z) (h.symm.trans h0)
    unfold endMap
    rw [decide_eq_true hne]

theorem endMap_inj {z z' : P × Bool} (hz : T.M.mate z = z) (hz' : T.M.mate z' = z')
    (h : T.endMap z = T.endMap z') : z = z' := by
  have hR : T.M.chainOf z = T.M.chainOf z' :=
    (Finite.equivFin _).injective (congrArg Prod.fst h)
  rcases T.endMap_cases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases T.endMap_cases hz' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact h1.trans ((by rw [hR] : T.M.piece (T.M.chainOf z) 0 = _).trans h1'.symm)
  · have := congrArg Prod.snd (h2.symm.trans (h.trans h2'))
    simp at this
  · have := congrArg Prod.snd (h2.symm.trans (h.trans h2'))
    simp at this
  · exact h1.trans ((by rw [hR] : turn (T.M.piece (T.M.chainOf z) _) = _).trans h1'.symm)

open Classical in
/-- The ribbon graph formed by the chains of pieces and the coupons. -/
noncomputable abbrev graph : RibbonGraphB where
  ribbons := Nat.card T.M.Chain
  coupons := Nat.card K
  dir r := T.fwd (T.M.start (T.chain r))
  annular r := decide (¬T.M.IsPath (T.chain r))
  legs c top := (T.legs ((Finite.equivFin K).symm c) top).map T.endMap
  legs_nodup c top := (T.legs_nodup _ _).map_on fun z hz z' hz' h =>
    T.endMap_inj (T.legs_unmatched _ _ z hz) (T.legs_unmatched _ _ z' hz') h
  legs_disjoint c top c' top' hne := by
    intro b hb hb'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
    obtain ⟨z', hz', hzz⟩ := List.mem_map.1 hb'
    have := T.endMap_inj (T.legs_unmatched _ _ z' hz') (T.legs_unmatched _ _ z hz) hzz
    subst this
    refine T.legs_disjoint ((Finite.equivFin K).symm c) top ((Finite.equivFin K).symm c') top'
      ?_ hz hz'
    intro h
    apply hne
    rw [(Finite.equivFin K).symm.injective (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  annular_not_leg r e c top hr hmem := by
    obtain ⟨z, hz, hzr⟩ := List.mem_map.1 hmem
    have hpath := T.M.isPath_of_mate_eq (T.legs_unmatched _ _ z hz)
    have hr' : T.idx (T.M.chainOf z) = r := congrArg Prod.fst hzr
    rw [← hr', T.chain_idx] at hr
    simp [hpath] at hr

theorem annular_iff (r : Fin (Nat.card T.M.Chain)) :
    T.graph.annular r = true ↔ ¬T.M.IsPath (T.chain r) := by
  simp

/-- A base of a piece that is joined to nothing: not to another piece and not to a coupon. -/
def OuterFree (z : P × Bool) : Prop :=
  T.M.mate z = z ∧ ∀ c top, z ∉ T.legs c top

theorem isFree_endMap {z : P × Bool} (hz : T.OuterFree z) : T.graph.IsFree (T.endMap z) := by
  refine ⟨?_, fun c top hmem => ?_⟩
  · have hpath := T.M.isPath_of_mate_eq hz.1
    have h1 : ¬(T.graph.annular (T.idx (T.M.chainOf z)) = true) := by
      rw [T.annular_iff, T.chain_idx]
      exact not_not.2 hpath
    show T.graph.annular (T.idx (T.M.chainOf z)) = false
    simpa using h1
  · obtain ⟨z', hz', hzz⟩ := List.mem_map.1 hmem
    have := T.endMap_inj (T.legs_unmatched _ _ z' hz') hz.1 hzz
    subst this
    exact hz.2 _ _ hz'

theorem exists_outerFree_of_isFree {b : Fin (Nat.card T.M.Chain) × Bool}
    (hb : T.graph.IsFree b) : ∃ z, T.OuterFree z ∧ T.endMap z = b := by
  obtain ⟨r, e⟩ := b
  have hpath : T.M.IsPath (T.chain r) := by
    by_contra h
    have h1 := (T.annular_iff r).2 h
    have h2 : T.graph.annular r = false := hb.1
    rw [h2] at h1
    exact Bool.false_ne_true h1
  have key : ∃ z, T.M.mate z = z ∧ T.endMap z = (r, e) := by
    cases e
    · have hm : T.M.mate (T.M.piece (T.chain r) 0) = T.M.piece (T.chain r) 0 := hpath
      refine ⟨T.M.piece (T.chain r) 0, hm, ?_⟩
      have hc : T.M.chainOf (T.M.piece (T.chain r) 0) = T.chain r := T.M.chainOf_piece _ _
      rcases T.endMap_cases hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [h2, hc, T.idx_chain]
      · rw [hc] at h1
        exact absurd h1.symm (T.M.turn_piece_last_ne_piece_zero _)
    · have hm := T.M.mate_turn_piece_last hpath
      refine ⟨turn (T.M.piece (T.chain r) (T.M.len (T.chain r) - 1)), hm, ?_⟩
      have hc : T.M.chainOf (turn (T.M.piece (T.chain r) (T.M.len (T.chain r) - 1))) =
          T.chain r := by
        rw [T.M.chainOf_turn, T.M.chainOf_piece]
      rcases T.endMap_cases hm with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [hc] at h1
        exact absurd h1 (T.M.turn_piece_last_ne_piece_zero _)
      · rw [h2, hc, T.idx_chain]
  obtain ⟨z, hz, hze⟩ := key
  refine ⟨z, ⟨hz, fun c top hmem => ?_⟩, hze⟩
  apply hb.2 (Finite.equivFin K c) top
  rw [← hze]
  have h1 : (Finite.equivFin K).symm (Finite.equivFin K c) = c := Equiv.symm_apply_apply _ _
  have h2 : T.endMap z ∈
      (T.legs ((Finite.equivFin K).symm (Finite.equivFin K c)) top).map T.endMap := by
    rw [h1]
    exact List.mem_map_of_mem hmem
  exact h2

/-! ### The curves of the chains -/

/-- The core curve of a ribbon: the curves of the pieces of its chain, one after the other. -/
noncomputable def strand (r : Fin (Nat.card T.M.Chain)) : ℝ → ℝ × ℝ × ℝ :=
  T.M.merged T.curve (T.chain r)

/-- The framing of a ribbon: the framings of the pieces of its chain, one after the other. -/
noncomputable def framing (r : Fin (Nat.card T.M.Chain)) : ℝ → ℝ × ℝ × ℝ :=
  T.M.merged T.frame (T.chain r)

theorem strand_apply (r : Fin (Nat.card T.M.Chain)) {j : ℕ} (hj : j < T.M.len (T.chain r))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    T.strand r ((j + u) / (T.M.len (T.chain r) : ℝ)) =
      T.curve (T.M.piece (T.chain r) j).1 (if (T.M.piece (T.chain r) j).2 then 1 - u else u) :=
  T.fits_curve.merged_apply (T.chain r) hj hu

theorem framing_apply (r : Fin (Nat.card T.M.Chain)) {j : ℕ} (hj : j < T.M.len (T.chain r))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    T.framing r ((j + u) / (T.M.len (T.chain r) : ℝ)) =
      T.frame (T.M.piece (T.chain r) j).1 (if (T.M.piece (T.chain r) j).2 then 1 - u else u) :=
  T.fits_frame.merged_apply (T.chain r) hj hu

theorem deriv_strand (r : Fin (Nat.card T.M.Chain)) {j : ℕ} (hj : j < T.M.len (T.chain r))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    deriv (T.strand r) ((j + u) / (T.M.len (T.chain r) : ℝ)) =
      ((T.M.len (T.chain r) : ℝ) * (if (T.M.piece (T.chain r) j).2 then -1 else 1)) •
        deriv (T.curve (T.M.piece (T.chain r) j).1)
          (if (T.M.piece (T.chain r) j).2 then 1 - u else u) :=
  (T.fits_curve.hasDerivAt_merged (T.chain r) hj hu
    (((T.curve_contDiff _).differentiable (by simp)) _).hasDerivAt).deriv

/-- Every point of a ribbon lies on a piece of its chain. -/
theorem exists_local (r : Fin (Nat.card T.M.Chain)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ j < T.M.len (T.chain r), ∃ u ∈ Icc (0 : ℝ) 1, s = (j + u) / (T.M.len (T.chain r) : ℝ) ∧
      T.strand r s = T.curve (T.M.piece (T.chain r) j).1
        (if (T.M.piece (T.chain r) j).2 then 1 - u else u) ∧
      T.framing r s = T.frame (T.M.piece (T.chain r) j).1
        (if (T.M.piece (T.chain r) j).2 then 1 - u else u) ∧
      deriv (T.strand r) s =
        ((T.M.len (T.chain r) : ℝ) * (if (T.M.piece (T.chain r) j).2 then -1 else 1)) •
          deriv (T.curve (T.M.piece (T.chain r) j).1)
            (if (T.M.piece (T.chain r) j).2 then 1 - u else u) := by
  obtain ⟨j, hj, u, hu, rfl⟩ := T.M.exists_eq_add_div (T.chain r) hs
  exact ⟨j, hj, u, hu, rfl, T.strand_apply r hj hu, T.framing_apply r hj hu,
    T.deriv_strand r hj hu⟩

/-- If a point of the `j`-th piece of a chain is an unmatched base of that piece, it is the
corresponding base of the ribbon. -/
theorem endMap_of_param (r : Fin (Nat.card T.M.Chain)) {j : ℕ} (hj : j < T.M.len (T.chain r))
    {u : ℝ} {e' : Bool}
    (hz : T.M.mate ((T.M.piece (T.chain r) j).1, e') = ((T.M.piece (T.chain r) j).1, e'))
    (hw : (if (T.M.piece (T.chain r) j).2 then 1 - u else u) = level e') :
    ∃ e, T.endMap ((T.M.piece (T.chain r) j).1, e') = (r, e) ∧
      (j + u) / (T.M.len (T.chain r) : ℝ) = level e := by
  have hc : T.M.chainOf ((T.M.piece (T.chain r) j).1, e') = T.chain r := by
    rcases eq_or_eq_turn_of_fst_eq (x := ((T.M.piece (T.chain r) j).1, e'))
      (y := T.M.piece (T.chain r) j) rfl with h | h
    · rw [h, T.M.chainOf_piece]
    · rw [h, T.M.chainOf_turn, T.M.chainOf_piece]
  have hLpos := T.M.len_pos (T.chain r)
  have hLr : (0 : ℝ) < (T.M.len (T.chain r) : ℝ) := by exact_mod_cast hLpos
  rcases T.endMap_cases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hc] at h1 h2
    rw [T.idx_chain] at h2
    refine ⟨false, h2, ?_⟩
    have hfst : (T.M.piece (T.chain r) j).1 = (T.M.piece (T.chain r) 0).1 := by
      have := congrArg Prod.fst h1
      exact this
    have hj0 : j = 0 := T.M.piece_fst_injective _ hj hLpos hfst
    subst hj0
    have he : e' = (T.M.piece (T.chain r) 0).2 := congrArg Prod.snd h1
    rcases eq_zero_or_one_of_eq_level hw with ⟨-, hu0⟩ | ⟨he', -⟩
    · rw [hu0]
      simp [level]
    · exfalso
      rw [he] at he'
      cases h : (T.M.piece (T.chain r) 0).2 <;> simp [h] at he'
  · rw [hc] at h1 h2
    rw [T.idx_chain] at h2
    refine ⟨true, h2, ?_⟩
    have hfst : (T.M.piece (T.chain r) j).1 =
        (T.M.piece (T.chain r) (T.M.len (T.chain r) - 1)).1 := by
      have := congrArg Prod.fst h1
      exact this
    have hj1 : j = T.M.len (T.chain r) - 1 :=
      T.M.piece_fst_injective _ hj (by omega) hfst
    have he : e' = !(T.M.piece (T.chain r) (T.M.len (T.chain r) - 1)).2 := congrArg Prod.snd h1
    rcases eq_zero_or_one_of_eq_level hw with ⟨he', -⟩ | ⟨-, hu1⟩
    · exfalso
      rw [hj1, he] at he'
      cases h : (T.M.piece (T.chain r) (T.M.len (T.chain r) - 1)).2 <;> simp [h] at he'
    · rw [hu1, hj1, Nat.cast_sub hLpos]
      simp only [Nat.cast_one, sub_add_cancel, level, if_true]
      exact div_self hLr.ne'

/-- The parameter on a piece that corresponds, near an unmatched base `z` of the piece, to the
parameter `s` of the ribbon. -/
noncomputable def endPar (z : P × Bool) (s : ℝ) : ℝ :=
  fromEnd z.2 ((T.M.len (T.M.chainOf z) : ℝ) * toEnd (T.endMap z).2 s)

theorem endPar_level (z : P × Bool) : T.endPar z (level (T.endMap z).2) = level z.2 := by
  rw [endPar, toEnd_level, mul_zero, fromEnd_zero]

theorem hasDerivAt_endPar (z : P × Bool) (s : ℝ) :
    HasDerivAt (T.endPar z)
      (outward z.2 * ((T.M.len (T.M.chainOf z) : ℝ) * outward (T.endMap z).2)) s := by
  have h1 := HasDerivAt.const_mul (T.M.len (T.M.chainOf z) : ℝ)
    (hasDerivAt_toEnd (T.endMap z).2 s)
  have h2 := (hasDerivAt_fromEnd z.2 ((T.M.len (T.M.chainOf z) : ℝ) * toEnd (T.endMap z).2 s))
  have h3 : HasDerivAt (T.endPar z)
      (((T.M.len (T.M.chainOf z) : ℝ) * outward (T.endMap z).2) • outward z.2) s :=
    h2.scomp s h1
  rw [smul_eq_mul, mul_comm] at h3
  exact h3

theorem continuous_endPar (z : P × Bool) : Continuous (T.endPar z) :=
  (continuous_fromEnd z.2).comp (continuous_const.mul (continuous_toEnd _))

theorem eventually_endPar_mem (z : P × Bool) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level (T.endMap z).2), T.endPar z s ∈ Icc (0 : ℝ) 1 := by
  have hLpos := T.M.len_pos (T.M.chainOf z)
  have hLr : (0 : ℝ) < (T.M.len (T.M.chainOf z) : ℝ) := by exact_mod_cast hLpos
  have hc : Continuous fun s : ℝ => (T.M.len (T.M.chainOf z) : ℝ) * toEnd (T.endMap z).2 s :=
    continuous_const.mul (continuous_toEnd _)
  have h0 : (-1 : ℝ) < (T.M.len (T.M.chainOf z) : ℝ) * toEnd (T.endMap z).2
      (level (T.endMap z).2) := by
    rw [toEnd_level, mul_zero]
    norm_num
  have h1 : ∀ᶠ s in 𝓝 (level (T.endMap z).2),
      (-1 : ℝ) < (T.M.len (T.M.chainOf z) : ℝ) * toEnd (T.endMap z).2 s :=
    hc.continuousAt.eventually (lt_mem_nhds h0)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs'
  apply fromEnd_mem
  refine ⟨hs.le, ?_⟩
  have := (toEnd_mem (e := (T.endMap z).2) hs').2
  exact mul_nonpos_of_nonneg_of_nonpos hLr.le this

/-- Near an unmatched base of a piece, the curve of the chain is the curve of the piece. -/
theorem merged_eventually_eq_endPar {E : Type*} {γ : P → ℝ → E} (hγ : T.M.Fits γ)
    {z : P × Bool} (hz : T.M.mate z = z) :
    ∀ᶠ s in 𝓝 (level (T.endMap z).2),
      T.M.merged γ (T.M.chainOf z) s = γ z.1 (T.endPar z s) := by
  have hLpos := T.M.len_pos (T.M.chainOf z)
  have hLr : (0 : ℝ) < (T.M.len (T.M.chainOf z) : ℝ) := by exact_mod_cast hLpos
  unfold endPar
  rcases T.endMap_cases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    have h3 := hγ.merged_eventually_eq_piece (T.M.chainOf z) hLpos (u := 0)
      ⟨le_rfl, zero_le_one⟩
    have e0 : (((0 : ℕ) : ℝ) + 0) / (T.M.len (T.M.chainOf z) : ℝ) = level false := by
      simp [level]
    rw [e0] at h3
    filter_upwards [h3] with s hs
    rw [hs, ← h1, trav_eq_fromEnd]
    congr 2
    simp [toEnd, level, outward]
  · rw [h2]
    have h3 := hγ.merged_eventually_eq_piece (T.M.chainOf z)
      (j := T.M.len (T.M.chainOf z) - 1) (by omega) (u := 1) ⟨zero_le_one, le_rfl⟩
    have e0 : (((T.M.len (T.M.chainOf z) - 1 : ℕ) : ℝ) + 1) / (T.M.len (T.M.chainOf z) : ℝ) =
        level true := by
      rw [Nat.cast_sub hLpos]
      simp only [Nat.cast_one, sub_add_cancel, level, if_true]
      exact div_self hLr.ne'
    rw [e0] at h3
    have h1' : T.M.piece (T.M.chainOf z) (T.M.len (T.M.chainOf z) - 1) = turn z := by
      have := congrArg turn h1
      rw [turn_turn] at this
      exact this.symm
    filter_upwards [h3] with s hs
    rw [hs, h1', trav_turn, trav_eq_fromEnd]
    congr 2
    rw [Nat.cast_sub hLpos]
    simp only [toEnd, level, outward, if_true, Nat.cast_one]
    ring

theorem strand_eventually_eq {z : P × Bool} (hz : T.M.mate z = z) :
    ∀ᶠ s in 𝓝 (level (T.endMap z).2),
      T.strand (T.endMap z).1 s = T.curve z.1 (T.endPar z s) ∧
        T.framing (T.endMap z).1 s = T.frame z.1 (T.endPar z s) := by
  have h1 := T.merged_eventually_eq_endPar T.fits_curve hz
  have h2 := T.merged_eventually_eq_endPar T.fits_frame hz
  have hc : T.chain (T.endMap z).1 = T.M.chainOf z := T.chain_idx _
  filter_upwards [h1, h2] with s hs1 hs2
  unfold strand framing
  rw [hc]
  exact ⟨hs1, hs2⟩

theorem strand_endMap {z : P × Bool} (hz : T.M.mate z = z) :
    T.strand (T.endMap z).1 (level (T.endMap z).2) = T.curve z.1 (level z.2) := by
  have := (T.strand_eventually_eq hz).self_of_nhds.1
  rwa [T.endPar_level] at this

theorem framing_endMap {z : P × Bool} (hz : T.M.mate z = z) :
    T.framing (T.endMap z).1 (level (T.endMap z).2) = T.frame z.1 (level z.2) := by
  have := (T.strand_eventually_eq hz).self_of_nhds.2
  rwa [T.endPar_level] at this

theorem deriv_strand_endMap {z : P × Bool} (hz : T.M.mate z = z) :
    deriv (T.strand (T.endMap z).1) (level (T.endMap z).2) =
      (outward z.2 * ((T.M.len (T.M.chainOf z) : ℝ) * outward (T.endMap z).2)) •
        deriv (T.curve z.1) (level z.2) := by
  have h1 : T.strand (T.endMap z).1 =ᶠ[𝓝 (level (T.endMap z).2)]
      fun s => T.curve z.1 (T.endPar z s) := by
    filter_upwards [T.strand_eventually_eq hz] with s hs using hs.1
  rw [h1.deriv_eq]
  have h2 : HasDerivAt (T.curve z.1) (deriv (T.curve z.1) (level z.2))
      (T.endPar z (level (T.endMap z).2)) := by
    rw [T.endPar_level]
    exact (((T.curve_contDiff _).differentiable (by simp)) _).hasDerivAt
  exact (h2.scomp _ (T.hasDerivAt_endPar z _)).deriv

/-! ### The free bases and the legs of the chains -/

theorem isVerticalEnd_endMap {z : P × Bool} (hz : T.M.mate z = z) {top : Bool} {p v : ℝ × ℝ}
    (h : IsVerticalEnd (T.curve z.1) (T.frame z.1) z.2 top p v) :
    IsVerticalEnd (T.strand (T.endMap z).1) (T.framing (T.endMap z).1) (T.endMap z).2 top p v := by
  refine ⟨by rw [T.strand_endMap hz, h.1], by rw [T.framing_endMap hz, h.2.1], ?_⟩
  have ht : Tendsto (T.endPar z) (𝓝[Icc (0 : ℝ) 1] (level (T.endMap z).2))
      (𝓝[Icc (0 : ℝ) 1] (level z.2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, T.eventually_endPar_mem z⟩
    have := ((T.continuous_endPar z).continuousAt (x := level (T.endMap z).2)).tendsto
    rw [T.endPar_level] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h.2.2,
    (T.strand_eventually_eq hz).filter_mono nhdsWithin_le_nhds] with s hs hs'
  rw [hs'.1, hs'.2, T.framing_endMap hz]
  exact hs

theorem isLegAt_endMap {z : P × Bool} (hz : T.M.mate z = z) {κ : ℝ × ℝ → ℝ × ℝ × ℝ}
    {top : Bool} {x : ℝ} (h : IsLegAt (T.curve z.1) (T.frame z.1) κ z.2 top x) :
    IsLegAt (T.strand (T.endMap z).1) (T.framing (T.endMap z).1) κ (T.endMap z).2 top x := by
  have hLpos := T.M.len_pos (T.M.chainOf z)
  have hLr : (0 : ℝ) < (T.M.len (T.M.chainOf z) : ℝ) := by exact_mod_cast hLpos
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  refine ⟨by rw [T.strand_endMap hz, h1], ⟨(T.M.len (T.M.chainOf z) : ℝ) * a,
    (T.M.len (T.M.chainOf z) : ℝ) * b, mul_pos hLr hb, ?_⟩, by rw [T.framing_endMap hz]; exact h3⟩
  rw [T.deriv_strand_endMap hz, smul_smul]
  have e1 : -outward (T.endMap z).2 *
      (outward z.2 * ((T.M.len (T.M.chainOf z) : ℝ) * outward (T.endMap z).2)) =
      (T.M.len (T.M.chainOf z) : ℝ) * -outward z.2 := by
    have := outward_mul_self (T.endMap z).2
    linear_combination (-(outward z.2 * (T.M.len (T.M.chainOf z) : ℝ))) * this
  rw [e1, mul_smul, h2, smul_add, smul_smul, smul_smul, mul_assoc]

/-- The colour of a ribbon: the colour of the pieces of its chain. -/
noncomputable def ribbonCol (r : Fin (Nat.card T.M.Chain)) : C :=
  T.col (T.M.start (T.chain r)).1

theorem ribbonCol_endMap (z : P × Bool) : T.ribbonCol (T.endMap z).1 = T.col z.1 := by
  have hc : T.chain (T.endMap z).1 = T.M.chainOf z := T.chain_idx _
  unfold ribbonCol
  rw [hc]
  obtain ⟨j, -, h | h⟩ := T.M.exists_piece z
  · have h1 : z.1 = (T.M.piece (T.M.chainOf z) j).1 := congrArg Prod.fst h
    rw [h1, T.col_piece]
  · have h1 : z.1 = (T.M.piece (T.M.chainOf z) j).1 := by
      have := congrArg Prod.fst h
      exact this
    rw [h1, T.col_piece]

theorem upward_endMap {z : P × Bool} (hz : T.M.mate z = z) (below : Bool) :
    T.graph.upward (T.endMap z) below = ((z.2 == T.dir z.1) == below) := by
  have hLpos := T.M.len_pos (T.M.chainOf z)
  unfold RibbonGraphB.upward
  rcases T.endMap_cases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    simp only
    rw [T.chain_idx]
    have h3 : T.fwd (T.M.start (T.M.chainOf z)) = (T.dir z.1 == !z.2) := by
      conv_rhs => rw [h1]
      rfl
    rw [h3]
    cases z.2 <;> cases T.dir z.1 <;> rfl
  · rw [h2]
    simp only
    rw [T.chain_idx, ← T.fwd_piece (T.M.chainOf z) (j := T.M.len (T.M.chainOf z) - 1) (by omega)]
    have h3 : T.fwd (T.M.piece (T.M.chainOf z) (T.M.len (T.M.chainOf z) - 1)) =
        (T.dir z.1 == z.2) := by
      conv_rhs => rw [h1]
      simp [fwd, turn]
    rw [h3]
    cases z.2 <;> cases T.dir z.1 <;> rfl

theorem legColour_endMap {z : P × Bool} (hz : T.M.mate z = z) (below : Bool) :
    T.graph.legColour T.ribbonCol below (T.endMap z) = pieceColour T.dir T.col below z := by
  unfold RibbonGraphB.legColour pieceColour
  rw [T.upward_endMap hz, T.ribbonCol_endMap]

theorem baseColour_false (c : Fin (Nat.card K)) :
    T.graph.baseColour T.ribbonCol c false = (T.arrow ((Finite.equivFin K).symm c)).left := by
  rw [T.arrow_left]
  unfold RibbonGraphB.baseColour
  show tensorList (((T.legs ((Finite.equivFin K).symm c) false).map T.endMap).map _) = _
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro z hz
  exact T.legColour_endMap (T.legs_unmatched _ _ z hz) _

theorem baseColour_true (c : Fin (Nat.card K)) :
    T.graph.baseColour T.ribbonCol c true = (T.arrow ((Finite.equivFin K).symm c)).right := by
  rw [T.arrow_right]
  unfold RibbonGraphB.baseColour
  show tensorList (((T.legs ((Finite.equivFin K).symm c) true).map T.endMap).map _) = _
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro z hz
  exact T.legColour_endMap (T.legs_unmatched _ _ z hz) _

/-! ### The conditions of a diagram -/

/-- The base of a piece of a chain that is joined to another piece: the other piece is the
neighbour in the chain, and the two bases are at the same time of the chain, or at the times
`0` and `1` of a cycle. -/
theorem exists_piece_of_mate (R : T.M.Chain) {j : ℕ} (hj : j < T.M.len R) {u : ℝ} {e : Bool}
    (hw : (if (T.M.piece R j).2 then 1 - u else u) = level e) {z' : P × Bool}
    (hm : T.M.mate ((T.M.piece R j).1, e) = z') (hne : ((T.M.piece R j).1, e) ≠ z') :
    ∃ i < T.M.len R, ∃ v : ℝ, (T.M.piece R i).1 = z'.1 ∧
      (if (T.M.piece R i).2 then 1 - v else v) = level z'.2 ∧
      ((j + u) / (T.M.len R : ℝ) = (i + v) / (T.M.len R : ℝ) ∨
        (¬T.M.IsPath R ∧ |(j + u) / (T.M.len R : ℝ) - (i + v) / (T.M.len R : ℝ)| = 1)) := by
  have hLpos := T.M.len_pos R
  have hLr : (0 : ℝ) < (T.M.len R : ℝ) := by exact_mod_cast hLpos
  have hlev : ∀ b : Bool, (if b then (1 : ℝ) - 0 else 0) = level b := by
    intro b; cases b <;> simp [level]
  have hlev' : ∀ b : Bool, (if b then (1 : ℝ) - 1 else 1) = level (!b) := by
    intro b; cases b <;> simp [level]
  rcases eq_zero_or_one_of_eq_level hw with ⟨he, hu0⟩ | ⟨he, hu1⟩
  · have hx : ((T.M.piece R j).1, e) = T.M.piece R j := by rw [he]
    rw [hx] at hm hne
    rcases T.M.mate_piece_eq (by rw [hm]; exact hne.symm) with ⟨hj1, h⟩ | ⟨hpath, hj0, h⟩
    · rw [hm] at h
      refine ⟨j - 1, by omega, 1, by rw [h]; rfl, by rw [h]; exact hlev' _, Or.inl ?_⟩
      rw [hu0, Nat.cast_sub hj1]
      simp
    · subst hj0
      rw [hm] at h
      refine ⟨T.M.len R - 1, by omega, 1, by rw [h]; rfl, by rw [h]; exact hlev' _,
        Or.inr ⟨hpath, ?_⟩⟩
      rw [hu0, Nat.cast_sub hLpos]
      simp only [Nat.cast_zero, add_zero, zero_div, Nat.cast_one, sub_add_cancel, zero_sub,
        abs_neg]
      rw [div_self hLr.ne', abs_one]
  · have hx : ((T.M.piece R j).1, e) = turn (T.M.piece R j) := by rw [he]; rfl
    rw [hx] at hm hne
    rcases T.M.mate_turn_piece_eq hj (by rw [hm]; exact hne.symm) with ⟨hj1, h⟩ | ⟨hpath, hj1, h⟩
    · rw [hm] at h
      refine ⟨j + 1, hj1, 0, by rw [h], by rw [h]; exact hlev _, Or.inl ?_⟩
      rw [hu1]
      push_cast
      ring
    · rw [hm] at h
      refine ⟨0, hLpos, 0, by rw [h], by rw [h]; exact hlev _, Or.inr ⟨hpath, ?_⟩⟩
      rw [hu1]
      have : (j : ℝ) + 1 = (T.M.len R : ℝ) := by exact_mod_cast hj1
      rw [this, div_self hLr.ne']
      simp

theorem strand_inj (r r' : Fin (Nat.card T.M.Chain)) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : T.strand r s = T.strand r' s') :
    r = r' ∧ (s = s' ∨ T.graph.annular r = true ∧ |s - s'| = 1) := by
  obtain ⟨j, hj, u, hu, rfl, hst, -, -⟩ := T.exists_local r hs
  obtain ⟨j', hj', u', hu', rfl, hst', -, -⟩ := T.exists_local r' hs'
  rw [hst, hst'] at h
  have chain_inj : ∀ {a b : Fin (Nat.card T.M.Chain)}, T.chain a = T.chain b → a = b := by
    intro a b hab
    have := congrArg T.idx hab
    simpa using this
  rcases T.curve_injective _ _ _ _ (ite_sub_mem_Icc _ hu) (ite_sub_mem_Icc _ hu') h with
    ⟨hp, hw⟩ | ⟨e, e', hw, hw', hm, hne⟩
  · have hrr : r = r' := chain_inj (T.M.eq_of_piece_fst_eq hp)
    subst hrr
    have hjj : j = j' := T.M.piece_fst_injective _ hj hj' hp
    subst hjj
    refine ⟨rfl, Or.inl ?_⟩
    have huu : u = u' := by
      cases hb : (T.M.piece (T.chain r) j).2 <;> simp only [hb] at hw
      · simpa using hw
      · simp only [if_true] at hw
        linarith
    rw [huu]
  · obtain ⟨i, hi, v, hp', hv, hpos⟩ := T.exists_piece_of_mate (T.chain r) hj hw hm hne
    have hrr : r = r' := chain_inj (T.M.eq_of_piece_fst_eq hp')
    subst hrr
    have hij : i = j' := T.M.piece_fst_injective _ hi hj' hp'
    subst hij
    have hvu : v = u' := by
      have h1 := hv.trans hw'.symm
      cases hb : (T.M.piece (T.chain r) i).2 <;> simp only [hb] at h1
      · simpa using h1
      · simp only [if_true] at h1
        linarith
    subst hvu
    refine ⟨rfl, ?_⟩
    rcases hpos with hpos | ⟨hpath, hpos⟩
    · exact Or.inl hpos
    · exact Or.inr ⟨(T.annular_iff r).2 hpath, hpos⟩

theorem strand_plaque (r : Fin (Nat.card T.M.Chain)) (c : K) {s : ℝ} {q : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : T.strand r s = T.plaque c q) :
    ∃ e top, (r, e) ∈ (T.legs c top).map T.endMap ∧ s = level e ∧ q.2 = level top := by
  obtain ⟨j, hj, u, hu, rfl, hst, -, -⟩ := T.exists_local r hs
  rw [hst] at h
  obtain ⟨e', top, hmem, hw, hq2⟩ := T.curve_plaque _ _ _ _ (ite_sub_mem_Icc _ hu) hq h
  obtain ⟨e, he, hpos⟩ := T.endMap_of_param r hj (T.legs_unmatched _ _ _ hmem) hw
  refine ⟨e, top, ?_, hpos, hq2⟩
  rw [← he]
  exact List.mem_map_of_mem hmem

theorem strand_mem_openCube (r : Fin (Nat.card T.M.Chain)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, T.graph.IsFree (r, e) → s ≠ level e) : T.strand r s ∈ openCube := by
  obtain ⟨j, hj, u, hu, rfl, hst, -, -⟩ := T.exists_local r hs
  rw [hst]
  apply T.curve_mem_openCube _ _ (ite_sub_mem_Icc _ hu)
  intro e' hz hlegs hw
  obtain ⟨e, he, hpos⟩ := T.endMap_of_param r hj hz hw
  refine h e ?_ hpos
  rw [← he]
  exact T.isFree_endMap ⟨hz, hlegs⟩

theorem framing_independent (r : Fin (Nat.card T.M.Chain)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (T.strand r) s, T.framing r s] := by
  obtain ⟨j, hj, u, hu, rfl, -, hfr, hd⟩ := T.exists_local r hs
  have hLpos := T.M.len_pos (T.chain r)
  have hLr : (0 : ℝ) < (T.M.len (T.chain r) : ℝ) := by exact_mod_cast hLpos
  rw [hfr, hd]
  refine Diagram.Reparam.linearIndependent_smul_left
    (T.independent _ _ (ite_sub_mem_Icc _ hu)) (mul_ne_zero hLr.ne' ?_)
  split_ifs <;> norm_num

theorem legs_attached' (c : K) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (T.strand b.1) (T.framing b.1) (T.plaque c) b.2 top x)
        ((T.legs c top).map T.endMap) xs := by
  obtain ⟨xs, h1, h2, h3⟩ := T.legs_attached c top
  refine ⟨xs, h1, h2, ?_⟩
  rw [List.forall₂_map_left_iff]
  have key : ∀ (l : List (P × Bool)) (ys : List ℝ), (∀ z ∈ l, T.M.mate z = z) →
      List.Forall₂ (fun z x => IsLegAt (T.curve z.1) (T.frame z.1) (T.plaque c) z.2 top x) l ys →
      List.Forall₂ (fun z x => IsLegAt (T.strand (T.endMap z).1) (T.framing (T.endMap z).1)
        (T.plaque c) (T.endMap z).2 top x) l ys := by
    intro l ys hl hF
    induction hF with
    | nil => exact List.Forall₂.nil
    | cons hab _ ih =>
      exact List.Forall₂.cons (T.isLegAt_endMap (hl _ List.mem_cons_self) hab)
        (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
  exact key _ _ (T.legs_unmatched c top) h3

theorem boundary_covered' (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (ha : a ∈ (if top then D else A).pts) :
    ∃ b : Fin (Nat.card T.M.Chain) × Bool, T.graph.IsFree b ∧
      T.strand b.1 (level b.2) = (a.1.1, a.1.2, level top) := by
  obtain ⟨z, hz, hlegs, hpt⟩ := T.boundary_covered top a ha
  exact ⟨T.endMap z, T.isFree_endMap ⟨hz, hlegs⟩, by rw [T.strand_endMap hz, hpt]⟩

theorem free_end' (b : Fin (Nat.card T.M.Chain) × Bool) (hb : T.graph.IsFree b) :
    ∃ top, ∃ a ∈ (if top then D else A).pts, T.ribbonCol b.1 = a.2.2.1 ∧
      a.2.2.2 = T.graph.upward b top ∧
        IsVerticalEnd (T.strand b.1) (T.framing b.1) b.2 top a.1 a.2.1 := by
  obtain ⟨z, hz, rfl⟩ := T.exists_outerFree_of_isFree hb
  obtain ⟨top, a, ha, hcol, hdir, hv⟩ := T.outer_end z hz.1 hz.2
  exact ⟨top, a, ha, by rw [T.ribbonCol_endMap, hcol], by rw [T.upward_endMap hz.1, hdir],
    T.isVerticalEnd_endMap hz.1 hv⟩

/-! ### The diagram of an assembly -/

/-- The diagram formed by the chains of pieces, as its ribbons, and the coupons. -/
noncomputable def diagram : Diagram A D where
  graph := T.graph
  colouring :=
    { ribbon := T.ribbonCol
      coupon := fun c => eqToHom (T.baseColour_false c) ≫
        (T.arrow ((Finite.equivFin K).symm c)).hom ≫ eqToHom (T.baseColour_true c).symm }
  strand := T.strand
  framing := T.framing
  plaque := fun c => T.plaque ((Finite.equivFin K).symm c)
  boundary_covered := T.boundary_covered'
  plaque_upward := fun _ q hq => T.plaque_upward _ q hq
  strand_contDiff := fun _ => T.fits_curve.contDiff_merged T.curve_contDiff _
  framing_contDiff := fun _ => T.fits_frame.contDiff_merged T.frame_contDiff _
  plaque_contDiff := fun _ => T.plaque_contDiff _
  framing_independent := fun r _ hs => T.framing_independent r hs
  plaque_immersion := fun _ q hq => T.plaque_immersion _ q hq
  annular_periodic := fun r hr =>
    ⟨fun s => Matching.merged_add_one ((T.annular_iff r).1 hr) s,
      fun s => Matching.merged_add_one ((T.annular_iff r).1 hr) s⟩
  strand_injective := fun r r' _ _ hs hs' h => T.strand_inj r r' hs hs' h
  plaque_injective := fun _ _ _ _ hq hq' h =>
    ⟨(Finite.equivFin K).symm.injective (T.plaque_injective _ _ _ _ hq hq' h).1,
      (T.plaque_injective _ _ _ _ hq hq' h).2⟩
  strand_plaque := fun r _ _ _ hs hq h => T.strand_plaque r _ hs hq h
  legs_attached := fun _ top => T.legs_attached' _ top
  strand_mem_openCube := fun r _ hs h => T.strand_mem_openCube r hs h
  plaque_mem_openCube := fun _ q hq => T.plaque_mem_openCube _ q hq
  free_end := T.free_end'

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem arrow_mk_eqToHom {X X' Y Y' : C} (h₁ : X' = X) (h₂ : Y = Y') (f : X ⟶ Y) :
    Arrow.mk (eqToHom h₁ ≫ f ≫ eqToHom h₂) = Arrow.mk f := by
  subst h₁ h₂
  simp

/-- The figure of the diagram of an assembly: the points of the pieces with their tangent and
framing directions and their colours, and the coupons. -/
theorem figure_diagram : T.diagram.figure =
    ({w | ∃ p, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        w = (T.curve p s, (a * outward (T.dir p)) • deriv (T.curve p) s,
          b • T.frame p s + c • deriv (T.curve p) s, T.col p)},
      range fun κ => (unitSquare.domRestrict (T.plaque κ), T.arrow κ)) := by
  have hdir : ∀ (r : Fin (Nat.card T.M.Chain)) {j : ℕ}, j < T.M.len (T.chain r) →
      outward (T.fwd (T.M.start (T.chain r))) *
        (if (T.M.piece (T.chain r) j).2 then -1 else 1) =
        outward (T.dir (T.M.piece (T.chain r) j).1) := by
    intro r j hj
    rw [← T.fwd_piece _ hj]
    unfold fwd
    cases (T.M.piece (T.chain r) j).2 <;> cases T.dir (T.M.piece (T.chain r) j).1 <;>
      simp [outward]
  refine Prod.ext ?_ ?_
  · ext w
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨j, hj, u, hu, rfl, hst, hfr, hd⟩ := T.exists_local r hs
      have hLpos := T.M.len_pos (T.chain r)
      have hLr : (0 : ℝ) < (T.M.len (T.chain r) : ℝ) := by exact_mod_cast hLpos
      refine ⟨(T.M.piece (T.chain r) j).1, (if (T.M.piece (T.chain r) j).2 then 1 - u else u),
        ite_sub_mem_Icc _ hu, a * (T.M.len (T.chain r) : ℝ), mul_pos ha hLr, b, hb,
        c * ((T.M.len (T.chain r) : ℝ) * (if (T.M.piece (T.chain r) j).2 then -1 else 1)), ?_⟩
      show (T.strand r _, (a * outward (T.fwd (T.M.start (T.chain r)))) • deriv (T.strand r) _,
        b • T.framing r _ + c • deriv (T.strand r) _, T.ribbonCol r) = _
      rw [hst, hfr, hd, smul_smul, smul_smul]
      have e1 : a * outward (T.fwd (T.M.start (T.chain r))) *
          ((T.M.len (T.chain r) : ℝ) * (if (T.M.piece (T.chain r) j).2 then -1 else 1)) =
          a * (T.M.len (T.chain r) : ℝ) * outward (T.dir (T.M.piece (T.chain r) j).1) := by
        rw [← hdir r hj]
        ring
      have e2 : T.ribbonCol r = T.col (T.M.piece (T.chain r) j).1 := (T.col_piece _ j).symm
      rw [e1, e2]
    · rintro ⟨p, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨R, j, hj, rfl⟩ := T.M.exists_piece_fst p
      obtain ⟨r, rfl⟩ : ∃ r, T.chain r = R := ⟨T.idx R, T.chain_idx R⟩
      have hLpos := T.M.len_pos (T.chain r)
      have hLr : (0 : ℝ) < (T.M.len (T.chain r) : ℝ) := by exact_mod_cast hLpos
      have hu : (if (T.M.piece (T.chain r) j).2 then 1 - s else s) ∈ Icc (0 : ℝ) 1 :=
        ite_sub_mem_Icc _ hs
      have hus : (if (T.M.piece (T.chain r) j).2 then
          1 - (if (T.M.piece (T.chain r) j).2 then 1 - s else s)
          else (if (T.M.piece (T.chain r) j).2 then 1 - s else s)) = s := by
        cases (T.M.piece (T.chain r) j).2 <;> simp
      have hσ : (if (T.M.piece (T.chain r) j).2 then (-1 : ℝ) else 1) ≠ 0 := by
        split_ifs <;> norm_num
      have hs' : ((j : ℝ) + (if (T.M.piece (T.chain r) j).2 then 1 - s else s)) /
          (T.M.len (T.chain r) : ℝ) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg j) hu.1) hLr.le, (div_le_one hLr).2 ?_⟩
        have : (j : ℝ) + 1 ≤ (T.M.len (T.chain r) : ℝ) := by exact_mod_cast hj
        linarith [hu.2]
      refine ⟨r, ((j : ℝ) + (if (T.M.piece (T.chain r) j).2 then 1 - s else s)) /
          (T.M.len (T.chain r) : ℝ), hs', a / (T.M.len (T.chain r) : ℝ), div_pos ha hLr, b, hb,
        c / ((T.M.len (T.chain r) : ℝ) * (if (T.M.piece (T.chain r) j).2 then -1 else 1)), ?_⟩
      show _ = (T.strand r _, (a / (T.M.len (T.chain r) : ℝ) *
        outward (T.fwd (T.M.start (T.chain r)))) • deriv (T.strand r) _,
        b • T.framing r _ + (c / ((T.M.len (T.chain r) : ℝ) *
          (if (T.M.piece (T.chain r) j).2 then -1 else 1))) • deriv (T.strand r) _,
        T.ribbonCol r)
      rw [T.strand_apply r hj hu, T.framing_apply r hj hu, T.deriv_strand r hj hu, hus,
        smul_smul, smul_smul]
      have e1 : a / (T.M.len (T.chain r) : ℝ) * outward (T.fwd (T.M.start (T.chain r))) *
          ((T.M.len (T.chain r) : ℝ) * (if (T.M.piece (T.chain r) j).2 then -1 else 1)) =
          a * outward (T.dir (T.M.piece (T.chain r) j).1) := by
        rw [← hdir r hj]
        field_simp
      have e2 : T.ribbonCol r = T.col (T.M.piece (T.chain r) j).1 := (T.col_piece _ j).symm
      have e3 : c / ((T.M.len (T.chain r) : ℝ) *
          (if (T.M.piece (T.chain r) j).2 then -1 else 1)) *
          ((T.M.len (T.chain r) : ℝ) * (if (T.M.piece (T.chain r) j).2 then -1 else 1)) = c :=
        div_mul_cancel₀ c (mul_ne_zero hLr.ne' hσ)
      rw [e1, e2, e3]
  · ext w
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨(Finite.equivFin K).symm c, Prod.ext rfl (arrow_mk_eqToHom _ _ _).symm⟩
    · rintro ⟨κ, rfl⟩
      obtain ⟨c, rfl⟩ : ∃ c, (Finite.equivFin K).symm c = κ :=
        ⟨Finite.equivFin K κ, Equiv.symm_apply_apply _ _⟩
      exact ⟨c, Prod.ext rfl (arrow_mk_eqToHom _ _ _)⟩

end Assembly

/-! ### Assemblies with prescribed data -/

namespace Assembly

variable {A D : Boundary C} {P K : Type} [Finite P] [Finite K]

/-- The assembly `T`, with the data that it is known to have in place of its own. -/
def copy (T : Assembly A D P K) (M : Matching P) (dir : P → Bool) (col : P → C)
    (legs : K → Bool → List (P × Bool)) (arrow : K → Arrow C) (curve frame : P → ℝ → ℝ × ℝ × ℝ)
    (plaque : K → ℝ × ℝ → ℝ × ℝ × ℝ)
    (h : T.M = M ∧ T.dir = dir ∧ T.col = col ∧ T.legs = legs ∧ T.arrow = arrow ∧
      T.curve = curve ∧ T.frame = frame ∧ T.plaque = plaque) : Assembly A D P K where
  M := M
  dir := dir
  col := col
  legs := legs
  arrow := arrow
  curve := curve
  frame := frame
  plaque := plaque
  legs_nodup := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.legs_nodup
  legs_disjoint := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.legs_disjoint
  legs_unmatched := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.legs_unmatched
  mate_col := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.mate_col
  mate_dir := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.mate_dir
  arrow_left := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.arrow_left
  arrow_right := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.arrow_right
  curve_contDiff := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.curve_contDiff
  frame_contDiff := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.frame_contDiff
  plaque_contDiff := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.plaque_contDiff
  fits_curve := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.fits_curve
  fits_frame := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.fits_frame
  independent := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.independent
  curve_injective := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.curve_injective
  plaque_upward := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.plaque_upward
  plaque_immersion := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.plaque_immersion
  plaque_injective := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.plaque_injective
  plaque_mem_openCube := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.plaque_mem_openCube
  curve_plaque := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.curve_plaque
  legs_attached := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.legs_attached
  curve_mem_openCube := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.curve_mem_openCube
  outer_end := by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.outer_end
  boundary_covered := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact T.boundary_covered

/-- The copy of an assembly with the data that it is known to have is the assembly itself. -/
theorem copy_eq (T : Assembly A D P K) (M : Matching P) (dir : P → Bool) (col : P → C)
    (legs : K → Bool → List (P × Bool)) (arrow : K → Arrow C) (curve frame : P → ℝ → ℝ × ℝ × ℝ)
    (plaque : K → ℝ × ℝ → ℝ × ℝ × ℝ)
    (h : T.M = M ∧ T.dir = dir ∧ T.col = col ∧ T.legs = legs ∧ T.arrow = arrow ∧
      T.curve = curve ∧ T.frame = frame ∧ T.plaque = plaque) :
    T.copy M dir col legs arrow curve frame plaque h = T := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

end Assembly

end RibbonGraphB
