/-
The part of a surface diagram between two straight levels, as a diagram.
-/
import Canon.Lemmas.RibbonGraph.Surface.Slicing.SlabCurves

/-!
# Slab pieces of a diagram

The part of a diagram over a surface between two straight levels `a < b` in `[0, 1]`, stretched to
the heights from `0` to `1`, is a diagram from the boundary at the level `a` to the boundary at the
level `b`. Its ribbons are the arcs and the annuli of the ribbons of the diagram between the
levels, and its coupons are the coupons between them.

## Main definitions

* `RibbonGraphB.SurfaceDiagram.IsSlab`: two straight levels `0 ≤ a < b ≤ 1`.
* `RibbonGraphB.SurfaceDiagram.slabGraph`, `RibbonGraphB.SurfaceDiagram.slab`: the piece.

## Main statements

* `RibbonGraphB.SurfaceDiagram.figure_slab`: its figure is the stretched figure in the slab.
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Changing the source and the target of a morphism by equalities keeps its arrow. -/
theorem arrowMk_eqToHom_comp_eqToHom {X X' Y Y' : C} (h : X' = X) (f : X ⟶ Y) (h' : Y = Y') :
    Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
  subst h h'
  simp

namespace SurfaceDiagram

variable {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S : SurfaceDiagram U A B)
  {a b : ℝ}

/-- The velocity along an annulus has period one. -/
theorem spaceDeriv_add_int {r : Fin S.graph.ribbons} (hr : S.graph.annular r = true) (x : ℝ)
    (n : ℤ) : spaceDeriv (S.strand r) (x + n) 1 = spaceDeriv (S.strand r) x 1 := by
  have e : (fun y => S.strand r (y + n)) = S.strand r :=
    funext fun y => (S.annular_add_int hr y n).1
  have hadd : HasDerivAt (fun y : ℝ => y + n) 1 x := (hasDerivAt_id x).add_const _
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (S.strand r (y + n)).1) x =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (S.strand r y).1) (x + n)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => y + n) x) :=
    mfderiv_comp x ((S.strand_contMDiff r).1.mdifferentiableAt (by simp))
      hadd.differentiableAt.mdifferentiableAt
  have h3 : fderiv ℝ (fun y : ℝ => y + n) x (1 : ℝ) = 1 := by
    rw [fderiv_apply_one_eq_deriv, hadd.deriv]
  conv_rhs => rw [← e]
  unfold spaceDeriv
  rw [h1, mfderiv_eq_fderiv]
  let L : ℝ →L[ℝ] ℝ × ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (S.strand r y).1) (x + n)
  have h4 : L 1 = (L.comp (fderiv ℝ (fun y : ℝ => y + n) x)) (1 : ℝ) := (congrArg L h3).symm
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg Prod.fst h4 :)
  · exact (congrArg Prod.snd h4 :)
  · exact (congrArg (fun f => f (1 : ℝ))
      (fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : ℝ => (S.strand r y).2) (n : ℝ)
        (x := x)).symm :)

variable (a b) in
/-- Two straight levels in `[0, 1]`, the first below the second. -/
structure IsSlab : Prop where
  bottom : S.IsStraightLevel a
  top : S.IsStraightLevel b
  nonneg : 0 ≤ a
  le_one : b ≤ 1
  lt : a < b

/-- The pieces of the ribbons in a slab. -/
abbrev SlabPiece (a b : ℝ) : Type :=
  {q : Fin S.graph.ribbons × ℝ × ℝ // S.IsPiece a b q.1 q.2}

/-- The coupons in a slab. -/
abbrev SlabCoupon (a b : ℝ) : Type :=
  {c : Fin S.graph.coupons // ∀ q ∈ unitSquare, (S.plaque c q).2 ∈ Ioo a b}

variable {S}

/-- The point of a leg lies on its coupon. -/
theorem exists_height_leg {c : Fin S.graph.coupons} {top : Bool}
    {l : Fin S.graph.ribbons × Bool} (hl : l ∈ S.graph.legs c top) :
    ∃ q ∈ unitSquare, S.strand l.1 (level l.2) = S.plaque c q := by
  obtain ⟨x, hx, h⟩ := S.exists_isSurfaceLegAt hl
  exact ⟨(x, level top), ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩, h.1⟩

namespace IsSlab

variable (h : S.IsSlab a b)
include h

theorem finite_slabPiece : Finite (S.SlabPiece a b) :=
  (finite_pieces h.bottom.toIsRegularLevel h.top.toIsRegularLevel).to_subtype

/-- An enumeration of the pieces. -/
def piece : Fin (Nat.card (S.SlabPiece a b)) ≃ S.SlabPiece a b :=
  haveI := h.finite_slabPiece
  (Finite.equivFin _).symm

omit h in
theorem finite_slabCoupon : Finite (S.SlabCoupon a b) :=
  Subtype.finite

omit h in
/-- An enumeration of the coupons. -/
def coupon : Fin (Nat.card (S.SlabCoupon a b)) ≃ S.SlabCoupon a b :=
  haveI := finite_slabCoupon (S := S) (a := a) (b := b)
  (Finite.equivFin _).symm

/-- A leg of a coupon in the slab is the end of a piece. -/
theorem exists_legPiece {c : S.SlabCoupon a b} {top : Bool} {l : Fin S.graph.ribbons × Bool}
    (hl : l ∈ S.graph.legs c.1 top) :
    ∃ q : S.SlabPiece a b, q.1.1 = l.1 ∧ pieceEnd q.1.2 l.2 = level l.2 := by
  obtain ⟨y, hy, hy'⟩ := exists_height_leg hl
  have hin : (S.strand l.1 (level l.2)).2 ∈ Icc a b := hy' ▸ Ioo_subset_Icc_self (c.2 y hy)
  have hr : S.graph.annular l.1 = false := by
    by_contra hr
    exact S.graph.annular_not_leg l.1 l.2 c.1 top (by simpa using hr) hl
  obtain ⟨p, hp, n, hn, hmem⟩ := exists_isPiece_of_mem h.bottom.toIsRegularLevel
    h.top.toIsRegularLevel h.nonneg h.le_one h.lt
    (S.Icc_subset_domain l.1 (level_mem_Icc l.2)) hin
  refine ⟨⟨(l.1, p), hp⟩, rfl, ?_⟩
  obtain rfl := hn hr
  rw [Int.cast_zero, add_zero] at hmem
  have hd := hp.Icc_subset_domain
  rw [S.domain_eq_Icc hr] at hd
  have h1 := hd (left_mem_Icc.2 hp.lt.le)
  have h2 := hd (right_mem_Icc.2 hp.lt.le)
  cases hl2 : l.2 <;> rw [hl2] at hmem <;> simp only [level, Bool.false_eq_true, ↓reduceIte] at hmem <;>
    simp only [pieceEnd, level, Bool.false_eq_true, ↓reduceIte] <;>
    linarith [hmem.1, hmem.2, h1.1, h2.2]

/-- The piece of a leg. -/
def legPiece {c : S.SlabCoupon a b} {top : Bool} {l : Fin S.graph.ribbons × Bool}
    (hl : l ∈ S.graph.legs c.1 top) : S.SlabPiece a b :=
  (h.exists_legPiece hl).choose

/-- Pieces with an end at the same base of a ribbon are equal. -/
theorem piece_ext {q q' : S.SlabPiece a b} {e : Bool} (hr : q.1.1 = q'.1.1)
    (hq : pieceEnd q.1.2 e = level e) (hq' : pieceEnd q'.1.2 e = level e) : q = q' := by
  obtain ⟨⟨r, p⟩, hp⟩ := q
  obtain ⟨⟨r', p'⟩, hp'⟩ := q'
  dsimp only at hr hq hq'
  subst hr
  have hm : ∀ {p : ℝ × ℝ}, S.IsPiece a b r p → pieceEnd p e = level e → level e ∈ Icc p.1 p.2 :=
    fun hp he => by
      rw [← he, ← pieceParam_level]
      exact hp.param_mem (level_mem_Icc e)
  obtain ⟨rfl, -⟩ := hp.eq_of_mem h.bottom.toIsRegularLevel h.top.toIsRegularLevel hp'
    (hm hp hq) (hm hp' hq') ⟨0, by simp, fun _ => rfl⟩
  rfl

/-- The legs of the piece. -/
def legs (c : Fin (Nat.card (S.SlabCoupon a b))) (top : Bool) :
    List (Fin (Nat.card (S.SlabPiece a b)) × Bool) :=
  (S.graph.legs (coupon c).1 top).attach.map fun l => (h.piece.symm (h.legPiece l.2), l.1.2)

theorem mem_legs {c : Fin (Nat.card (S.SlabCoupon a b))} {top : Bool}
    {i : Fin (Nat.card (S.SlabPiece a b))} {e : Bool} :
    (i, e) ∈ h.legs c top ↔ ((h.piece i).1.1, e) ∈ S.graph.legs (coupon c).1 top ∧
      pieceEnd (h.piece i).1.2 e = level e := by
  unfold legs
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨⟨r, e'⟩, hl⟩, -, hie⟩
    simp only [Prod.mk.injEq] at hie
    obtain ⟨rfl, rfl⟩ := hie
    rw [Equiv.apply_symm_apply]
    obtain ⟨h1, h2⟩ := (h.exists_legPiece hl).choose_spec
    exact ⟨by rw [legPiece, h1]; exact hl, h2⟩
  · rintro ⟨hl, he⟩
    refine ⟨⟨_, hl⟩, List.mem_attach _ _, Prod.ext ?_ rfl⟩
    rw [Equiv.symm_apply_eq]
    obtain ⟨h1, h2⟩ := (h.exists_legPiece hl).choose_spec
    exact h.piece_ext h1 h2 he

end IsSlab

open Classical in
variable (S) in
/-- The ribbon graph of a slab piece. -/
abbrev slabGraph (h : S.IsSlab a b) : RibbonGraphB where
  ribbons := Nat.card (S.SlabPiece a b)
  coupons := Nat.card (S.SlabCoupon a b)
  dir i := S.graph.dir (h.piece i).1.1
  annular i := decide (S.IsLoop a b (h.piece i).1.1)
  legs := h.legs
  legs_nodup c top := by
    refine List.Nodup.map (fun l l' e => ?_) (List.nodup_attach.2 (S.graph.legs_nodup _ _))
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
    refine Subtype.ext (Prod.ext ?_ e.2)
    rw [← (h.exists_legPiece l.2).choose_spec.1, ← (h.exists_legPiece l'.2).choose_spec.1]
    exact congrArg (fun q : S.SlabPiece a b => q.1.1) e.1
  legs_disjoint c top c' top' hne l hl hl' := by
    obtain ⟨i, e⟩ := l
    refine S.graph.legs_disjoint (IsSlab.coupon c).1 top (IsSlab.coupon c').1 top' (fun heq => ?_)
      (h.mem_legs.1 hl).1 (h.mem_legs.1 hl').1
    simp only [Prod.mk.injEq] at heq
    exact hne (by rw [IsSlab.coupon.injective (Subtype.ext heq.1), heq.2])
  annular_not_leg i e c top hi hl := by
    rw [decide_eq_true_eq] at hi
    exact S.graph.annular_not_leg _ e _ top hi.1 (h.mem_legs.1 hl).1

/-- The colour that a leg of a slab piece contributes is that of the leg of the diagram. -/
theorem legColour_slabGraph (h : S.IsSlab a b) (below : Bool)
    (c : Fin (Nat.card (S.SlabCoupon a b))) (top : Bool) :
    (h.legs c top).map ((S.slabGraph h).legColour
        (fun i => S.colouring.ribbon (h.piece i).1.1) below) =
      (S.graph.legs (IsSlab.coupon c).1 top).map (S.graph.legColour S.colouring.ribbon below) := by
  unfold IsSlab.legs
  conv_rhs => rw [← List.attach_map_subtype_val (S.graph.legs (IsSlab.coupon c).1 top)]
  rw [List.map_map, List.map_map]
  · refine List.map_congr_left fun l _ => ?_
    show RibbonGraphB.legColour (S.slabGraph h) _ below
        ((h.piece.symm (h.legPiece l.2), l.1.2) : Fin (S.slabGraph h).ribbons × Bool) =
      S.graph.legColour S.colouring.ribbon below l.1
    have e : (h.piece (h.piece.symm (h.legPiece l.2))).1.1 = l.1.1 := by
      rw [Equiv.apply_symm_apply]
      exact (h.exists_legPiece l.2).choose_spec.1
    exact congrArg (fun r => if ((l.1.2 == S.graph.dir r) == below)
      then S.colouring.ribbon r else (S.colouring.ribbon r)ᘁ) e

theorem baseColour_slabGraph (h : S.IsSlab a b) (c : Fin (Nat.card (S.SlabCoupon a b)))
    (top : Bool) :
    (S.slabGraph h).baseColour (fun i => S.colouring.ribbon (h.piece i).1.1) c top =
      S.graph.baseColour S.colouring.ribbon (IsSlab.coupon c).1 top :=
  congrArg tensorList (legColour_slabGraph h (!top) c top)

variable (S) in
/-- The colouring of a slab piece. -/
def slabColouring (h : S.IsSlab a b) : (S.slabGraph h).Colouring C where
  ribbon i := S.colouring.ribbon (h.piece i).1.1
  coupon c := eqToHom (baseColour_slabGraph h c false) ≫ S.colouring.coupon (IsSlab.coupon c).1 ≫
    eqToHom (baseColour_slabGraph h c true).symm

/-- The free bases of a slab piece are its ends on the levels. -/
theorem slabGraph_isFree_iff (h : S.IsSlab a b) (i : Fin (Nat.card (S.SlabPiece a b))) (e : Bool) :
    (S.slabGraph h).IsFree (i, e) ↔
      S.IsCutEnd a b (h.piece i).1.1 (h.piece i).1.2 e := by
  have hp : S.IsPiece a b (h.piece i).1.1 (h.piece i).1.2 := (h.piece i).2
  simp only [RibbonGraphB.IsFree, slabGraph, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hl, hfree⟩
    refine ⟨hl, ?_⟩
    rcases hp with ⟨hl', -⟩ | ⟨harc, -⟩
    · exact absurd hl' hl
    rcases harc.end_cases e with hc | hc | ⟨hr, he, hc⟩
    exacts [Or.inl hc, Or.inr hc, by
      exfalso
      rw [he] at hc
      rcases free_or_leg hr e with ⟨top, _, -, hv⟩ | ⟨c, top, hleg⟩
      · rw [hv.1] at hc
        cases top <;> simp [level] at hc <;> linarith [h.nonneg, h.le_one, hc.1, hc.2]
      · obtain ⟨q₀, hq₀, hq⟩ := exists_height_leg hleg
        dsimp only at hq
        have hmem : ∀ q ∈ unitSquare, (S.plaque c q).2 ∈ Ioo a b := fun q hq' =>
          plaque_mem_slab h.bottom.toIsRegularLevel h.top.toIsRegularLevel hq₀
            (hq ▸ Ioo_subset_Icc_self hc) hq'
        refine hfree (IsSlab.coupon.symm ⟨c, hmem⟩) top (h.mem_legs.2 ?_)
        rw [Equiv.apply_symm_apply]
        exact ⟨hleg, he⟩]
  · rintro ⟨hl, hc⟩
    refine ⟨hl, fun c top hmem => ?_⟩
    obtain ⟨hleg, he⟩ := h.mem_legs.1 hmem
    obtain ⟨q₀, hq₀, hq⟩ := exists_height_leg hleg
    dsimp only at hq
    rw [he, hq] at hc
    rcases hc with hc | hc
    exacts [((IsSlab.coupon c).2 q₀ hq₀).1.ne' hc, ((IsSlab.coupon c).2 q₀ hq₀).2.ne hc]

/-- The cut-off of a piece. -/
def IsSlab.cutoff (h : S.IsSlab a b) (i : Fin (Nat.card (S.SlabPiece a b))) : ℝ → ℝ :=
  (exists_cutoff h.bottom h.top (h.piece i).2).choose

theorem IsSlab.isCutoff (h : S.IsSlab a b) (i : Fin (Nat.card (S.SlabPiece a b))) :
    S.IsCutoff a b (h.piece i).1.1 (h.piece i).1.2 (h.cutoff i) :=
  (exists_cutoff h.bottom h.top (h.piece i).2).choose_spec

/-- A point of a ribbon on a level of the slab is a free end of a piece. -/
theorem IsSlab.exists_cutEnd (h : S.IsSlab a b) {r : Fin S.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hst : (S.strand r s).2 = a ∨ (S.strand r s).2 = b) :
    ∃ i e, (h.piece i).1.1 = r ∧ S.IsCutEnd a b r (h.piece i).1.2 e ∧
      S.strand r (pieceEnd (h.piece i).1.2 e) = S.strand r s := by
  obtain ⟨p, hp, n, hn, hmem⟩ := exists_isPiece_of_mem h.bottom.toIsRegularLevel
    h.top.toIsRegularLevel h.nonneg h.le_one h.lt (S.Icc_subset_domain r hs)
    (show (S.strand r s).2 ∈ Icc a b by rcases hst with e | e <;> rw [e] <;> simp [h.lt.le])
  have hsn : S.strand r (s + n) = S.strand r s := by
    cases hr : S.graph.annular r
    · simp [hn hr]
    · exact (S.annular_add_int hr s n).1
  have hpos : 0 < p.2 - p.1 := sub_pos.2 hp.lt
  have hs' : (s + n - p.1) / (p.2 - p.1) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hmem.1]) hpos.le, (div_le_one hpos).2 (by linarith [hmem.2])⟩
  have hparam : pieceParam p ((s + n - p.1) / (p.2 - p.1)) = s + n := by
    unfold pieceParam
    field_simp
    ring
  rcases hp.mem_Ioo_or hs' with hin | ⟨e, he, hcut⟩
  · rw [hparam, hsn] at hin
    rcases hst with e | e <;> rw [e] at hin <;> simp at hin
  · refine ⟨h.piece.symm ⟨(r, p), hp⟩, e, ?_, ?_, ?_⟩ <;> rw [Equiv.apply_symm_apply]
    exact hcut
    show S.strand r (pieceEnd p e) = _
    rw [← pieceParam_level, ← he, hparam, hsn]

/-- The height of a stretched level. -/
theorem IsSlab.slabMap_cut (h : S.IsSlab a b) (q : M × ℝ) (top : Bool)
    (hq : q.2 = if top then b else a) : slabMap a b q = (q.1, level top) :=
  Prod.ext rfl ((congrArg (fun t => (slabMap a b (q.1, t)).2) hq).trans
    (slabMap_snd_level h.lt top q.1))

variable (S) in
/-- **The piece of a diagram between two straight levels.** -/
def slab (h : S.IsSlab a b) :
    SurfaceDiagram U (S.levelBoundary h.bottom) (S.levelBoundary h.top) where
  graph := S.slabGraph h
  colouring := S.slabColouring h
  strand i := S.arcStrand a b (h.piece i).1.1 (h.piece i).1.2
  framing i := S.arcFraming a b (h.piece i).1.1 (h.piece i).1.2 (h.cutoff i)
  plaque c q := slabMap a b (S.plaque (IsSlab.coupon c).1 q)
  boundary_covered top x hx := by
    have key : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = (if top then b else a) →
        ∃ b₀ : Fin (Nat.card (S.SlabPiece a b)) × Bool, (S.slabGraph h).IsFree b₀ ∧
          S.arcStrand a b (h.piece b₀.1).1.1 (h.piece b₀.1).1.2 (level b₀.2) =
            ((S.strand r s).1, level top) := by
      intro r s hs hst
      obtain ⟨i, e, hi, hcut, hstr⟩ := h.exists_cutEnd (r := r) hs
        (by cases top <;> simp_all)
      refine ⟨(i, e), (slabGraph_isFree_iff h i e).2 (hi ▸ hcut), ?_⟩
      simp only [arcStrand, pieceParam_level, hi, hstr]
      exact h.slabMap_cut _ top hst
    cases top
    · obtain ⟨r, s, hs, hst, rfl⟩ := hx
      exact key r s hs hst
    · obtain ⟨r, s, hs, hst, rfl⟩ := hx
      exact key r s hs hst
  plaque_upward c q hq := by
    rw [spaceDeriv_slabMap ((S.plaque_contMDiff _).2.differentiable (by simp)).differentiableAt,
      slabDeriv_apply]
    exact mul_pos (inv_pos.2 (sub_pos.2 h.lt)) (S.plaque_upward _ q hq)
  strand_contMDiff i := by
    have haff : ContDiff ℝ ∞ (pieceParam (h.piece i).1.2) := by
      unfold pieceParam
      fun_prop
    exact ⟨(S.strand_contMDiff _).1.comp haff.contMDiff,
      (((S.strand_contMDiff _).2.comp haff).sub contDiff_const).div_const _⟩
  framing_contMDiff i := by
    have haff : ContDiff ℝ ∞ (pieceParam (h.piece i).1.2) := by
      unfold pieceParam
      fun_prop
    exact ⟨(S.framing_contMDiff _).1.comp haff.contMDiff,
      ((contDiff_const.sub (h.isCutoff i).contDiff).mul
        ((S.framing_contMDiff _).2.comp haff)).mul contDiff_const⟩
  plaque_contMDiff c :=
    ⟨(S.plaque_contMDiff _).1, (((S.plaque_contMDiff _).2).sub contDiff_const).div_const _⟩
  framing_independent i s hs := by
    obtain ⟨c, hc⟩ := (h.isCutoff i).exists_framing_eq (h.piece i).2 hs
    have hp := (h.piece i).2
    have hw : (h.piece i).1.2.2 - (h.piece i).1.2.1 ≠ 0 := (sub_pos.2 hp.lt).ne'
    obtain ⟨n, hn, h1, h2, -⟩ := S.exists_shift_mem_Icc
      (hp.Icc_subset_domain (hp.param_mem hs))
    have h3 : spaceDeriv (S.strand (h.piece i).1.1)
        (pieceParam (h.piece i).1.2 s + n) 1 =
        spaceDeriv (S.strand (h.piece i).1.1) (pieceParam (h.piece i).1.2 s) 1 := by
      cases hr : S.graph.annular (h.piece i).1.1
      · have hd := hp.Icc_subset_domain (hp.param_mem hs)
        rw [S.domain_eq_Icc hr] at hd
        have hn0 : (n : ℝ) = 0 ∨ (n : ℝ) ≠ 0 := em _
        rcases hn0 with hn0 | hn0
        · rw [hn0, add_zero]
        · exfalso
          obtain ⟨-, h5 | ⟨h5, -⟩⟩ := S.strand_injective _ _ _ _ hn hd h1
          · exact hn0 (by linarith)
          · exact absurd h5 (by simp [hr])
      · exact S.spaceDeriv_add_int hr _ n
    have hi := S.framing_independent (h.piece i).1.1 _ hn
    rw [h2, h3, LinearIndependent.pair_iff] at hi
    rw [hc, spaceDeriv_arcStrand, LinearIndependent.pair_iff]
    intro x y hxy
    simp only [smul_add, smul_smul] at hxy
    rw [← add_assoc, add_right_comm, ← add_smul, ← map_smul, ← map_smul, ← map_add] at hxy
    have h4 := slabDeriv_injective h.lt (hxy.trans (map_zero _).symm)

    obtain ⟨h5, rfl⟩ := hi _ _ h4
    simp only [zero_mul, add_zero, mul_eq_zero, or_iff_left hw] at h5
    exact ⟨h5, rfl⟩
  plaque_immersion c q hq := by
    have e : spaceDeriv (fun y => slabMap a b (S.plaque (IsSlab.coupon c).1 y)) q =
        slabDeriv a b ∘ spaceDeriv (S.plaque (IsSlab.coupon c).1) q :=
      funext fun w =>
        spaceDeriv_slabMap ((S.plaque_contMDiff _).2.differentiable (by simp)).differentiableAt w
    rw [e]
    exact (slabDeriv_injective h.lt).comp (S.plaque_immersion _ q hq)
  annular_periodic i hi := by
    have hl : S.IsLoop a b (h.piece i).1.1 := by simpa [slabGraph] using hi
    rcases (h.piece i).2 with ⟨-, hp⟩ | ⟨harc, -⟩
    · refine ⟨fun s => ?_, fun s => ?_⟩
      · simp only [arcStrand, hp, pieceParam, sub_zero, one_mul, zero_add,
          (S.annular_periodic _ hl.1).1 s]
      · simp only [arcFraming, hp, pieceParam, sub_zero, one_mul, zero_add,
          (S.annular_periodic _ hl.1).2 s, (h.isCutoff i).loop hl, Pi.zero_apply]
    · exact absurd hl harc.not_isLoop
  strand_injective i j s s' hs hs' heq := by
    have hp := (h.piece i).2
    have hp' := (h.piece j).2
    have heq' := slabMap_injective h.lt heq
    obtain ⟨n, hn, h1, -⟩ := S.exists_shift_mem_Icc (hp.Icc_subset_domain (hp.param_mem hs))
    obtain ⟨m, hm, h1', -⟩ := S.exists_shift_mem_Icc (hp'.Icc_subset_domain (hp'.param_mem hs'))
    obtain ⟨hr, hcase⟩ := S.strand_injective _ _ _ _ hn hm (h1.trans (heq'.trans h1'.symm))
    have hN : ∃ N : ℤ, pieceParam (h.piece j).1.2 s' = pieceParam (h.piece i).1.2 s + N ∧
        (S.graph.annular (h.piece i).1.1 = false → N = 0) := by
      cases han : S.graph.annular (h.piece i).1.1
      · have hd := hp.Icc_subset_domain (hp.param_mem hs)
        have hd' := hp'.Icc_subset_domain (hp'.param_mem hs')
        rw [S.domain_eq_Icc han] at hd
        rw [← hr, S.domain_eq_Icc han] at hd'
        obtain ⟨-, h5 | ⟨h5, -⟩⟩ := S.strand_injective _ (h.piece j).1.1 _ _ hd
          (by exact hd') heq'
        · exact ⟨0, by simp [h5], fun _ => rfl⟩
        · exact absurd h5 (by simp [han])
      · rcases hcase with h5 | ⟨-, h5⟩
        · exact ⟨n - m, by push_cast; linarith, fun h0 => by simp at h0⟩
        · rcases (abs_eq zero_le_one).1 h5 with h6 | h6
          · exact ⟨n - m - 1, by push_cast; linarith, fun h0 => by simp at h0⟩
          · exact ⟨n - m + 1, by push_cast; linarith, fun h0 => by simp at h0⟩
    obtain ⟨N, hN, hN0⟩ := hN
    rw [← hr] at hp'
    obtain ⟨hpeq, hy⟩ := hp.eq_of_mem h.bottom.toIsRegularLevel h.top.toIsRegularLevel hp'
      (hp.param_mem hs) (hp'.param_mem hs') ⟨N, hN, hN0⟩
    refine ⟨h.piece.injective (Subtype.ext (Prod.ext hr hpeq)), ?_⟩
    have hw : (h.piece i).1.2.2 - (h.piece i).1.2.1 ≠ 0 := (sub_pos.2 hp.lt).ne'
    rcases hy with hy | ⟨hl, hy⟩
    · refine Or.inl (mul_left_cancel₀ hw ?_)
      rw [← hpeq] at hy
      unfold pieceParam at hy
      linarith
    · refine Or.inr ⟨by simpa [slabGraph] using hl, ?_⟩
      rcases hp with ⟨-, hp1⟩ | ⟨harc, -⟩
      · rw [← hpeq, hp1] at hy
        simpa [pieceParam] using hy
      · exact absurd hl harc.not_isLoop
  plaque_injective c c' q q' hq hq' heq := by
    obtain ⟨h1, h2⟩ := S.plaque_injective _ _ q q' hq hq' (slabMap_injective h.lt heq)
    exact ⟨IsSlab.coupon.injective (Subtype.ext h1), h2⟩
  strand_plaque i c s q hs hq heq := by
    have hp := (h.piece i).2
    have heq' := slabMap_injective h.lt heq
    obtain ⟨n, hn, h1, -⟩ := S.exists_shift_mem_Icc (hp.Icc_subset_domain (hp.param_mem hs))
    obtain ⟨e, top, hleg, hlev, hq2⟩ := S.strand_plaque _ _ _ q hn hq (h1.trans heq')
    have han : S.graph.annular (h.piece i).1.1 = false := by
      by_contra h'
      exact S.graph.annular_not_leg _ e _ top (by simpa using h') hleg
    have hd := hp.Icc_subset_domain (hp.param_mem hs)
    rw [S.domain_eq_Icc han] at hd
    have hn0 : pieceParam (h.piece i).1.2 s = level e := by
      obtain ⟨-, h5 | ⟨h5, -⟩⟩ := S.strand_injective _ _ _ _ hd hn h1.symm
      · exact h5.trans hlev
      · exact absurd h5 (by simp [han])
    have hl := hp.Icc_subset_domain (left_mem_Icc.2 hp.lt.le)
    have hr := hp.Icc_subset_domain (right_mem_Icc.2 hp.lt.le)
    rw [S.domain_eq_Icc han] at hl hr
    have hend : pieceEnd (h.piece i).1.2 e = level e ∧ s = level e := by
      unfold pieceParam at hn0
      cases e <;> simp only [pieceEnd, level, Bool.false_eq_true, ↓reduceIte] at hn0 ⊢ <;>
        constructor <;> nlinarith [hp.lt, hs.1, hs.2, hl.1, hr.2]
    exact ⟨e, top, h.mem_legs.2 ⟨hleg, hend.1⟩, hend.2, hq2⟩
  legs_attached c top := by
    obtain ⟨xs, hsort, hxs, hall⟩ := S.legs_attached (IsSlab.coupon c).1 top
    refine ⟨xs, hsort, hxs, ?_⟩
    rw [← List.attach_map_subtype_val (S.graph.legs (IsSlab.coupon c).1 top),
      List.forall₂_map_left_iff] at hall
    show List.Forall₂ _ (h.legs c top) xs
    unfold IsSlab.legs
    rw [List.forall₂_map_left_iff]
    refine hall.imp fun l x hlx => ?_
    obtain ⟨hlr, hend⟩ := (h.exists_legPiece l.2).choose_spec
    set i := h.piece.symm (h.legPiece l.2) with hi
    have hpi : h.piece i = h.legPiece l.2 := Equiv.apply_symm_apply _ _
    have hr : (h.piece i).1.1 = l.1.1 := by rw [hpi]; exact hlr
    have he : pieceParam (h.piece i).1.2 (level l.1.2) = level l.1.2 := by
      rw [pieceParam_level, hpi]
      exact hend
    obtain ⟨hpos, ⟨α, β, hβ, hvel⟩, hdet⟩ := hlx
    have hw : 0 < (h.piece i).1.2.2 - (h.piece i).1.2.1 := sub_pos.2 (h.piece i).2.lt
    refine ⟨?_, ⟨((h.piece i).1.2.2 - (h.piece i).1.2.1) * α,
      ((h.piece i).1.2.2 - (h.piece i).1.2.1) * β, mul_pos hw hβ, ?_⟩, ?_⟩
    · simp only [arcStrand, he, hr, hpos]
    · rw [spaceDeriv_arcStrand, he, hr,
        spaceDeriv_slabMap ((S.plaque_contMDiff _).2.differentiable (by simp)).differentiableAt,
        spaceDeriv_slabMap ((S.plaque_contMDiff _).2.differentiable (by simp)).differentiableAt,
        smul_comm, ← map_smul, hvel, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
        mul_assoc]
    · have hnc : ¬ S.IsCutEnd a b (h.piece i).1.1 (h.piece i).1.2 l.1.2 := by
        rintro ⟨-, hc⟩
        obtain ⟨q₀, hq₀, hq⟩ := exists_height_leg l.2
        rw [← pieceParam_level, he, hr, hq] at hc
        rcases hc with hc | hc
        exacts [((IsSlab.coupon c).2 _ hq₀).1.ne' hc, ((IsSlab.coupon c).2 _ hq₀).2.ne hc]
      have hσ0 := (h.isCutoff i).eq_zero _ hnc
      rw [spaceDeriv_slabMap ((S.plaque_contMDiff _).2.differentiable (by simp)).differentiableAt,
        spaceDeriv_slabMap ((S.plaque_contMDiff _).2.differentiable (by simp)).differentiableAt]
      have e : S.arcFraming a b (h.piece i).1.1 (h.piece i).1.2 (h.cutoff i) (level l.1.2) =
          slabDeriv a b (S.framing l.1.1 (level l.1.2)) := by
        simp [arcFraming, slabDeriv_apply, hσ0, he, hr, mul_comm]
      rw [e, det3_slabDeriv]
      exact mul_pos (inv_pos.2 (sub_pos.2 h.lt)) hdet
  strand_mem i s hs hfree := by
    have hp := (h.piece i).2
    refine ⟨S.strand_fst_mem_domain (hp.Icc_subset_domain (hp.param_mem hs)), ?_⟩
    rcases hp.mem_Ioo_or hs with hin | ⟨e, rfl, hcut⟩
    · exact slabMap_snd_mem_Ioo h.lt hin
    · exact absurd rfl (hfree e ((slabGraph_isFree_iff h i e).2 hcut))
  plaque_mem c q hq :=
    ⟨(S.plaque_mem _ q hq).1, slabMap_snd_mem_Ioo h.lt ((IsSlab.coupon c).2 q hq)⟩
  free_end := by
    rintro ⟨i, e⟩ hfree
    have hcut := (slabGraph_isFree_iff h i e).1 hfree
    have hp := (h.piece i).2
    obtain ⟨harc, -⟩ := hp.resolve_left fun hl => hcut.1 hl.1
    have hxd : pieceEnd (h.piece i).1.2 e ∈ S.domain (h.piece i).1.1 := by
      rw [← pieceParam_level]
      exact hp.Icc_subset_domain (hp.param_mem (level_mem_Icc e))
    obtain ⟨top, htop⟩ : ∃ top : Bool, (S.strand (h.piece i).1.1
        (pieceEnd (h.piece i).1.2 e)).2 = if top then b else a :=
      hcut.2.elim (fun h' => ⟨false, h'⟩) fun h' => ⟨true, h'⟩
    obtain ⟨n, hn, h1, h2, h3⟩ := S.exists_shift_mem_Icc hxd
    have hst : S.IsStraightLevel (if top then b else a) := by
      cases top
      exacts [h.bottom, h.top]
    refine ⟨top, S.crossingPoint (h.piece i).1.1 (pieceEnd (h.piece i).1.2 e + n), ?_, rfl, ?_,
      ?_, ?_, ?_⟩
    · cases top <;> exact ⟨_, _, hn, by rw [h1]; exact htop, rfl⟩
    · have hsign := harc.speed_pos_iff h.bottom.toIsRegularLevel h.top.toIsRegularLevel
        (e := e) (top := top) htop
      show (if 0 < S.speed _ _ then _ else _) = ((e == S.graph.dir (h.piece i).1.1) == top)
      rw [h3, if_congr (show 0 < S.speed _ (pieceEnd _ e) ↔ _ from hsign) rfl rfl]
      cases e <;> cases top <;> cases S.graph.dir (h.piece i).1.1 <;> rfl
    · show S.arcStrand a b _ _ (level e) = ((S.strand _ (_ + (n : ℝ))).1, level top)
      rw [h1, arcStrand, pieceParam_level]
      exact h.slabMap_cut _ top htop
    · show S.arcFraming a b _ _ _ (level e) =
        ((S.framing _ (_ + (n : ℝ))).1, (S.framing _ (_ + (n : ℝ))).2.1, (0 : ℝ))
      rw [h2, arcFraming, pieceParam_level, ((h.isCutoff i).eq_one e hcut).self_of_nhds]
      simp
    · have ht : Tendsto (pieceParam (h.piece i).1.2) (𝓝[Icc (0 : ℝ) 1] (level e))
          (𝓝[S.domain (h.piece i).1.1] (pieceEnd (h.piece i).1.2 e)) := by
        rw [← pieceParam_level]
        exact ((by unfold pieceParam; fun_prop : Continuous (pieceParam (h.piece i).1.2))
          |>.continuousWithinAt).tendsto_nhdsWithin
            fun s hs => hp.Icc_subset_domain (hp.param_mem hs)
      filter_upwards [ht.eventually (hst.straight_domain hxd htop),
        ((h.isCutoff i).eq_one e hcut).filter_mono nhdsWithin_le_nhds] with y hy hσ
      refine ⟨?_, ?_⟩
      · show (S.strand _ (pieceParam _ y)).1 = (S.strand _ (_ + (n : ℝ))).1
        rw [h1]
        exact hy.1
      · show S.arcFraming a b _ _ _ y = S.arcFraming a b _ _ _ (level e)
        simp only [arcFraming, pieceParam_level, hσ,
          ((h.isCutoff i).eq_one e hcut).self_of_nhds, hy.2.1, hy.2.2, sub_self, zero_mul]

/-- The velocity of a piece, for a shifted parameter. -/
theorem IsPiece.spaceDeriv_shift {r : Fin S.graph.ribbons} {x : ℝ} (n : ℤ)
    (hn : S.graph.annular r = false → n = 0) :
    S.strand r (x + n) = S.strand r x ∧ S.framing r (x + n) = S.framing r x ∧
      spaceDeriv (S.strand r) (x + n) 1 = spaceDeriv (S.strand r) x 1 := by
  cases hr : S.graph.annular r
  · simp [hn hr]
  · obtain ⟨h1, h2, -⟩ := S.annular_add_int hr x n
    exact ⟨h1, h2, S.spaceDeriv_add_int hr x n⟩

/-- **The figure of a slab piece is the stretched figure in the slab.** -/
theorem figure_slab (h : S.IsSlab a b) :
    (S.slab h).figure =
      (S.figure.inside ((univ : Set M) ×ˢ Icc a b)).mapSpace (slabMap a b) := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · simp only [figure, SurfaceFigure.mapSpace, SurfaceFigure.inside, slab, mem_image,
      mem_ofPred_eq, mem_prod, mem_univ, true_and, spaceMapDeriv_slabMap]
    constructor
    · rintro ⟨i, s, hs, x, hx, y, hy, c, rfl⟩
      have hp := (h.piece i).2
      have hd := hp.Icc_subset_domain (hp.param_mem hs)
      obtain ⟨c', hc'⟩ := (h.isCutoff i).exists_framing_eq hp hs
      have hw : 0 < (h.piece i).1.2.2 - (h.piece i).1.2.1 := sub_pos.2 hp.lt
      have hN : ∃ n : ℤ, pieceParam (h.piece i).1.2 s + n ∈ Icc (0 : ℝ) 1 ∧
          (S.graph.annular (h.piece i).1.1 = false → n = 0) := by
        cases hr : S.graph.annular (h.piece i).1.1
        · rw [S.domain_eq_Icc hr] at hd
          exact ⟨0, by simpa using hd, fun _ => rfl⟩
        · obtain ⟨n, hn, -⟩ := S.exists_shift_mem_Icc hd
          exact ⟨n, hn, fun h0 => by simp at h0⟩
      obtain ⟨n, hn, hn0⟩ := hN
      obtain ⟨h1, h2, h3⟩ := IsPiece.spaceDeriv_shift (S := S)
        (x := pieceParam (h.piece i).1.2 s) n hn0
      refine ⟨(S.strand (h.piece i).1.1 (pieceParam (h.piece i).1.2 s + n),
        (x * ((h.piece i).1.2.2 - (h.piece i).1.2.1) * outward (S.graph.dir (h.piece i).1.1)) •
          spaceDeriv (S.strand (h.piece i).1.1) (pieceParam (h.piece i).1.2 s + n) 1,
        y • S.framing (h.piece i).1.1 (pieceParam (h.piece i).1.2 s + n) +
          ((y * c' + c) * ((h.piece i).1.2.2 - (h.piece i).1.2.1)) •
            spaceDeriv (S.strand (h.piece i).1.1) (pieceParam (h.piece i).1.2 s + n) 1,
        S.colouring.ribbon (h.piece i).1.1), ⟨⟨_, _, hn, _, mul_pos hx hw, y, hy, _, rfl⟩, ?_⟩, ?_⟩
      · show (S.strand _ _).2 ∈ Icc a b
        rw [h1]
        rcases hp.mem_Ioo_or hs with hin | ⟨e, rfl, hcut⟩
        · exact Ioo_subset_Icc_self hin
        · rw [pieceParam_level]
          rcases hcut.2 with e' | e' <;> rw [e'] <;> simp [h.lt.le]
      · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
        · show slabMap a b _ = S.arcStrand a b _ _ s
          rw [h1]
          rfl
        · show slabDeriv a b _ = (x * outward _) • spaceDeriv (S.arcStrand a b _ _) s 1
          rw [h3, map_smul, spaceDeriv_arcStrand, smul_smul]
          congr 1
          show _ = x * outward (S.graph.dir (h.piece i).1.1) * _
          ring
        · show slabDeriv a b _ = y • S.arcFraming a b _ _ _ s + c • _
          rw [h2, h3, map_add, map_smul, map_smul, hc', smul_add, spaceDeriv_arcStrand, smul_smul,
            smul_smul, smul_smul, add_assoc, ← add_smul]
          congr 2
          ring
    · rintro ⟨_, ⟨⟨r, s, hs, x, hx, y, hy, c, rfl⟩, hin⟩, rfl⟩
      obtain ⟨p, hp, n, hn0, hmem⟩ := exists_isPiece_of_mem h.bottom.toIsRegularLevel
        h.top.toIsRegularLevel h.nonneg h.le_one h.lt (S.Icc_subset_domain r hs) hin
      obtain ⟨h1, h2, h3⟩ := IsPiece.spaceDeriv_shift (S := S) (r := r) (x := s) n hn0
      set i := h.piece.symm ⟨(r, p), hp⟩ with hi
      have hpi : h.piece i = ⟨(r, p), hp⟩ := Equiv.apply_symm_apply _ _
      have hw : 0 < p.2 - p.1 := sub_pos.2 hp.lt
      set s' := (s + n - p.1) / (p.2 - p.1) with hs'
      have hs'm : s' ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hmem.1]) hw.le, (div_le_one hw).2 (by linarith [hmem.2])⟩
      have hparam : pieceParam p s' = s + n := by
        rw [hs']
        unfold pieceParam
        field_simp
        ring
      obtain ⟨c', hc'⟩ := (h.isCutoff i).exists_framing_eq (h.piece i).2 hs'm
      refine ⟨i, s', hs'm, x / (p.2 - p.1), div_pos hx hw, y, hy,
        c / (p.2 - p.1) - y * c', ?_⟩
      have hvel : spaceDeriv (S.arcStrand a b (h.piece i).1.1 (h.piece i).1.2) s' 1 =
          (p.2 - p.1) • slabDeriv a b (spaceDeriv (S.strand r) s 1) := by
        rw [hpi, spaceDeriv_arcStrand, hparam, h3]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · show slabMap a b (S.strand r s) = S.arcStrand a b _ _ s'
        rw [hpi]
        simp only [arcStrand, hparam, h1]
      · show slabDeriv a b _ = (x / _ * outward (S.graph.dir (h.piece i).1.1)) • _
        rw [hvel, hpi, map_smul, smul_smul]
        congr 1
        field_simp
      · show slabDeriv a b _ = y • S.arcFraming a b _ _ _ s' + _ • _
        rw [hc', hvel, hpi, hparam, h2, map_add, map_smul, map_smul, smul_add, smul_smul,
          smul_smul, smul_smul, add_assoc, ← add_smul]
        congr 2
        field_simp
        ring
      · show S.colouring.ribbon r = S.colouring.ribbon (h.piece i).1.1
        rw [hpi]
  · simp only [figure, SurfaceFigure.mapSpace, SurfaceFigure.inside, slab, mem_image, mem_range,
      mem_ofPred_eq]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨_, ⟨⟨(IsSlab.coupon c).1, rfl⟩,
        ⟨_, ⟨⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩⟩, rfl⟩,
          mem_univ _, Ioo_subset_Icc_self ((IsSlab.coupon c).2 _
            ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩)⟩⟩, ?_⟩
      exact Prod.ext rfl (arrowMk_eqToHom_comp_eqToHom _ _ _).symm
    · rintro ⟨_, ⟨⟨c, rfl⟩, _, ⟨q, rfl⟩, -, hin⟩, rfl⟩
      have hmem : ∀ q' ∈ unitSquare, (S.plaque c q').2 ∈ Ioo a b := fun q' hq' =>
        plaque_mem_slab h.bottom.toIsRegularLevel h.top.toIsRegularLevel q.2 hin hq'
      refine ⟨IsSlab.coupon.symm ⟨c, hmem⟩, Prod.ext ?_ ?_⟩
      · funext q'
        show slabMap a b (S.plaque (IsSlab.coupon (IsSlab.coupon.symm ⟨c, hmem⟩)).1 q') = _
        rw [Equiv.apply_symm_apply]
        rfl
      · refine (arrowMk_eqToHom_comp_eqToHom _ _ _).trans ?_
        rw [Equiv.apply_symm_apply]

end SurfaceDiagram

end RibbonGraphB

end
