/-
The pieces of cut ribbons as data outside the boxes at the middles.
-/
import Canon.Lemmas.RibbonGraph.Witness
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Reduction.CutGraph
import Canon.RibbonDiagram.Figure

/-!
# The pieces as data outside the boxes

The pieces of ribbons cut at their middles are, in any colours, data outside the boxes at the
middles, and with the axes of the boxes they have the coloured points of the uncut data.

## Main definitions

* `StandardForms.SkeinBaseChange.cutShape`: the pieces and the coupons.

## Main results

* `StandardForms.SkeinBaseChange.isOuter_cutShape`: they are data outside the boxes.
* `StandardForms.SkeinBaseChange.shapePoints_cutShape_subset`: where their points lie.
* `StandardForms.SkeinBaseChange.figure_cutShape_sup`: with the axes they are the uncut data.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonGraphB.Exists RibbonDiagramB
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

/-- The derivative of a curve of period `1` has period `1`. -/
theorem periodic_deriv {g : ℝ → ℝ × ℝ × ℝ} (h : Function.Periodic g 1) :
    Function.Periodic (deriv g) 1 := fun x => by
  rw [← deriv_comp_add_const, show (fun y => g (y + 1)) = g from funext h]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Shape C}
  {sgn : Fin S.graph.ribbons → Bool} {N : Set (ℝ × ℝ × ℝ)} (B : MiddleBoxes S sgn N)
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The parameter of a numbered piece. -/
def cutParam (i : Fin (Fintype.card (CutPiece S.graph))) : ℝ → ℝ :=
  pieceParam (pieceAt S.graph i) B.size_pos B.size_le

/-- The pieces of the ribbons outside the boxes, and the coupons. -/
def cutShape (K : (cutGraph S.graph).Colouring V) : Shape V :=
  Shape.mk (cutGraph S.graph) K
    (fun i t => S.strand (pieceRibbon _ (pieceAt S.graph i)) (cutParam B i t))
    (fun i t => B.size • S.framing (pieceRibbon _ (pieceAt S.graph i)) (cutParam B i t))
    S.plaque

/-- The curve of a piece. -/
theorem cutShape_strand (K : (cutGraph S.graph).Colouring V)
    (i : Fin (Fintype.card (CutPiece S.graph))) : (cutShape B K).strand i =
      fun t => S.strand (pieceRibbon _ (pieceAt S.graph i)) (cutParam B i t) :=
  rfl

/-- The framing of a piece. -/
theorem cutShape_framing (K : (cutGraph S.graph).Colouring V)
    (i : Fin (Fintype.card (CutPiece S.graph))) : (cutShape B K).framing i =
      fun t => B.size • S.framing (pieceRibbon _ (pieceAt S.graph i)) (cutParam B i t) :=
  rfl

variable (hS : S.IsLoose) {K : (cutGraph S.graph).Colouring V}

include hS in
/-- A point of a piece with its velocity and framing is a point of its ribbon. -/
theorem cutShape_point (i : Fin (Fintype.card (CutPiece S.graph))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ r s, pieceRibbon _ (pieceAt S.graph i) = r ∧ s ∈ Icc (0 : ℝ) 1 ∧
      B.size / 2 ≤ |s - 1 / 2| ∧ (S.graph.annular r = true → 0 < s) ∧
      pieceAt S.graph i = pieceOfParam r s ∧ cutParam B i t = liftParam S.graph r s ∧
      (cutShape B K).strand i t = S.strand r s ∧
      (cutShape B K).framing i t = B.size • S.framing r s ∧
      deriv ((cutShape B K).strand i) t = deriv (cutParam B i) t • deriv (S.strand r) s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exists_cutPoint (Γ := S.graph) (pieceAt S.graph i)
    B.size_pos B.size_le (pieceParam_mem (pieceAt S.graph i) B.size_pos B.size_le ht)
  refine ⟨_, _, rfl, h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · exact (apply_foldParam fun h => (hS.annular_periodic _ (h6 h)).1).symm
  · exact congrArg (B.size • ·) (apply_foldParam fun h => (hS.annular_periodic _ (h6 h)).2).symm
  · rw [apply_foldParam (g := deriv (S.strand _))
      fun h => periodic_deriv (hS.annular_periodic _ (h6 h)).1]
    exact (((hS.strand_contDiff _).differentiable (by simp) _).hasDerivAt.scomp t
      (((contDiff_pieceParam (pieceAt S.graph i) B.size_pos B.size_le).differentiable
        (by simp)) t).hasDerivAt).deriv

include hS in
/-- The pieces lie in every set that contains the uncut data. -/
theorem shapePoints_cutShape_subset (hN : shapePoints S ⊆ N) :
    shapePoints (cutShape B K) ⊆ N := by
  rintro p (hp | hp)
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨r, x, -, hx, -, -, -, -, hstrand, -, -⟩ := cutShape_point B hS (K := K) i ht
    rw [hstrand]
    exact hN (strand_mem_shapePoints r hx)
  · exact hN (Or.inr hp)

/-- The parameter at the cut end of a piece. -/
theorem pieceEnd_midBase (η : ℝ) (r : Fin S.graph.ribbons) (e : Bool) :
    pieceEnd S.graph η (endPiece S.graph r (!e)) e =
      ((if S.graph.annular r = true ∧ e = true then 1 else 0) + (1 / 2 - outward e * (η / 2)),
        η) := by
  cases e
  · cases h : S.graph.annular r
    · rw [Bool.not_false, endPiece_true _ h]
      simp [pieceEnd, outward]
    · rw [endPiece_of_annular _ h]
      simp [pieceEnd, h, outward]
  · rw [Bool.not_true, endPiece_false]
    cases h : S.graph.annular r <;> simp [pieceEnd, h, outward] <;> ring

/-- The parameter at the end of a piece at a coupon. -/
theorem pieceEnd_cutBase (η : ℝ) {r : Fin S.graph.ribbons} (h : S.graph.annular r = false)
    (e : Bool) : pieceEnd S.graph η (endPiece S.graph r e) e = (level e, 1) := by
  cases e
  · simp [endPiece_false, pieceEnd, h, level]
  · simp [endPiece_true _ h, pieceEnd, level]

include hS in
/-- The end of a piece at a middle leaves the box vertically. -/
theorem isOuterEnd_midBase (r : Fin S.graph.ribbons) (e : Bool) :
    IsOuterEnd (B.box r) ((cutShape B K).strand (midBase S.graph (r, e)).1)
      ((cutShape B K).framing (midBase S.graph (r, e)).1) e (e != sgn r) (1 / 2, 1 / 2) (1, 0) := by
  have ht : Tendsto (fromEnd e) (𝓝 0) (𝓝 (level e)) :=
    (continuous_fromEnd e).tendsto' 0 _ (fromEnd_zero e)
  have hp := ht.eventually (pieceParam_eventually (endPiece S.graph r (!e)) B.size_pos B.size_le e)
  filter_upwards [hp, Icc_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)] with t hx ht'
  set T := level (e != sgn r) - outward (e != sgn r) * t with hT
  have hTmem : T ∈ Icc (-1 : ℝ) 2 := by
    obtain ⟨h1, h2⟩ := ht'
    rw [hT]
    cases e <;> cases sgn r <;> simp [level, outward] <;> constructor <;> linarith
  have hμ : (pieceEnd S.graph B.size (endPiece S.graph r (!e)) e).1 +
        (pieceEnd S.graph B.size (endPiece S.graph r (!e)) e).2 * (fromEnd e t - level e) =
      (if S.graph.annular r = true ∧ e = true then (1 : ℝ) else 0) +
        middleParam B.size (sgn r) T := by
    rw [pieceEnd_midBase, hT, middleParam]
    cases e <;> cases sgn r <;> simp [fromEnd, level, outward] <;> ring
  have hcut : cutParam B (midBase S.graph (r, e)).1 =
      pieceParam (endPiece S.graph r (!e)) B.size_pos B.size_le := by
    simp only [cutParam, midBase, pieceAt_pieceIndex]
  have key : ∀ g : ℝ → ℝ × ℝ × ℝ, (S.graph.annular r = true → Function.Periodic g 1) →
      g (cutParam B (midBase S.graph (r, e)).1 (fromEnd e t)) =
        g (middleParam B.size (sgn r) T) := by
    intro g hg
    rw [hcut, hx, hμ]
    split
    · next h => rw [add_comm, hg h.1]
    · rw [zero_add]
  simp only [cutShape_strand, cutShape_framing, pieceRibbon_midBase]
  rw [B.box_axis r T hTmem, B.box_framing r T hTmem,
    key _ fun h => (hS.annular_periodic r h).1, key _ fun h => (hS.annular_periodic r h).2]
  exact ⟨rfl, rfl⟩

include hS in
/-- The end of a piece at a coupon is a leg as the end of its ribbon. -/
theorem isLegAt_cutBase {c : Fin S.graph.coupons} {top : Bool}
    {b : Fin S.graph.ribbons × Bool} (hb : b ∈ S.graph.legs c top) {x : ℝ}
    (h : IsLegAt (S.strand b.1) (S.framing b.1) (S.plaque c) b.2 top x) :
    IsLegAt ((cutShape B K).strand (cutBase S.graph b).1) ((cutShape B K).framing (cutBase S.graph b).1)
      (S.plaque c) b.2 top x := by
  obtain ⟨r, e⟩ := b
  have hann : S.graph.annular r = false :=
    Bool.eq_false_iff.2 fun h => S.graph.annular_not_leg r e c top h hb
  have hcut : cutParam B (cutBase S.graph (r, e)).1 =
      pieceParam (endPiece S.graph r e) B.size_pos B.size_le := by
    simp only [cutParam, cutBase, pieceAt_pieceIndex]
  have hval : cutParam B (cutBase S.graph (r, e)).1 (level e) = level e := by
    rw [hcut, pieceParam_level, pieceEnd_cutBase _ hann]
  have hder : deriv (cutParam B (cutBase S.graph (r, e)).1) (level e) = 1 := by
    rw [hcut, deriv_pieceParam_level, pieceEnd_cutBase _ hann]
  obtain ⟨h1, h2, h3⟩ := h
  simp only [IsLegAt, cutShape_strand, cutShape_framing, pieceRibbon_cutBase, hval]
  refine ⟨h1, ?_, ?_⟩
  · have hd : deriv (fun t => S.strand r (cutParam B (cutBase S.graph (r, e)).1 t)) (level e) =
        deriv (S.strand r) (level e) := by
      have h := ((hS.strand_contDiff r).differentiable (by simp) _).hasDerivAt.scomp (level e)
        ((contDiff_pieceParam (pieceAt S.graph (cutBase S.graph (r, e)).1) B.size_pos
          B.size_le).differentiable (by simp) (level e)).hasDerivAt
      have h' := h.deriv
      change deriv (fun t => S.strand r (cutParam B (cutBase S.graph (r, e)).1 t)) (level e) =
        deriv (cutParam B (cutBase S.graph (r, e)).1) (level e) •
          deriv (S.strand r) (cutParam B (cutBase S.graph (r, e)).1 (level e)) at h'
      rwa [hder, hval, one_smul] at h'
    rw [hd]
    exact h2
  · rw [det3_smul_right]
    exact mul_pos B.size_pos h3

variable {P Q : Fin S.graph.ribbons → V}

include hS in
/-- **The pieces are data outside the boxes**, when their colours at the middles are those of
the points of the boundaries. -/
theorem isOuter_cutShape
    (hcol : ∀ r e, K.ribbon (midBase S.graph (r, e)).1 = if (e != sgn r) then Q r else P r) :
    IsOuter B.box (fun r => boundary (.of (P r, S.graph.dir r == sgn r)))
      (fun r => boundary (.of (Q r, S.graph.dir r == sgn r))) (cutShape B K) where
  strand_contDiff i := (hS.strand_contDiff _).comp (contDiff_pieceParam _ B.size_pos B.size_le)
  framing_contDiff i :=
    ((hS.framing_contDiff _).comp (contDiff_pieceParam _ B.size_pos B.size_le)).const_smul _
  plaque_contDiff := hS.plaque_contDiff
  plaque_immersion := hS.plaque_immersion
  plaque_injective := hS.plaque_injective
  annular_periodic i h := by simp [cutShape, cutGraph] at h
  plaque_box j c q hq := B.plaque_notMem j c q hq
  framing_independent i t ht := by
    obtain ⟨r, s, -, hs, -, -, -, -, -, hf, hd⟩ := cutShape_point B hS (K := K) i ht
    rw [hf, hd]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [smul_smul, smul_smul] at hab
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 (hS.framing_independent r s hs) _ _ hab
    exact ⟨(mul_eq_zero.1 ha).resolve_right
        (deriv_pieceParam_pos (pieceAt S.graph i) B.size_pos B.size_le t).ne',
      (mul_eq_zero.1 hb).resolve_right B.size_pos.ne'⟩
  strand_injective i i' t ht t' ht' h := by
    obtain ⟨r, s, -, hs, -, hpos, hq, hx, hp, -, -⟩ := cutShape_point B hS (K := K) i ht
    obtain ⟨r', s', -, hs', -, hpos', hq', hx', hp', -, -⟩ := cutShape_point B hS (K := K) i' ht'
    rw [hp, hp'] at h
    obtain ⟨rfl, hss⟩ := hS.strand_injective r r' s hs s' hs' h
    obtain rfl : s = s' := by
      rcases hss with h | ⟨ha, h⟩
      · exact h
      · rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h <;>
          linarith [hs.1, hs.2, hs'.1, hs'.2, hpos ha, hpos' ha]
    obtain rfl : i = i' :=
      (Fintype.equivFin (CutPiece S.graph)).symm.injective (hq.trans hq'.symm)
    exact ⟨rfl, Or.inl ((strictMono_of_deriv_pos
      (deriv_pieceParam_pos (pieceAt S.graph i) B.size_pos B.size_le)).injective
      (hx.trans hx'.symm))⟩
  strand_plaque i c t ht q hq h := by
    obtain ⟨r, s, -, hs, -, -, hpc, hx, hp, -, -⟩ := cutShape_point B hS (K := K) i ht
    rw [hp] at h
    obtain ⟨e, top, hleg, rfl, hqt⟩ := hS.strand_plaque r c s hs q hq h
    have hann : S.graph.annular r = false :=
      Bool.eq_false_iff.2 fun h => S.graph.annular_not_leg r e c top h hleg
    have hpe : pieceAt S.graph i = endPiece S.graph r e := by
      rw [hpc, pieceOfParam]
      cases e <;> norm_num [level]
    refine ⟨e, top, List.mem_map.2 ⟨(r, e), hleg, ?_⟩, ?_, hqt⟩
    · exact Prod.ext ((congrArg _ hpe.symm).trans (pieceIndex_pieceAt S.graph i)) rfl
    · refine (strictMono_of_deriv_pos
        (deriv_pieceParam_pos (pieceAt S.graph i) B.size_pos B.size_le)).injective ?_
      rw [pieceParam_level]
      refine hx.trans ?_
      rw [hpe, pieceEnd_cutBase _ hann]
      simp [liftParam, hann]
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := hS.legs_attached c top
    refine ⟨xs, h1, h2, List.forall₂_map_left_iff.2 ?_⟩
    have key : ∀ (l : List (Fin S.graph.ribbons × Bool)) (xs : List ℝ),
        (∀ b ∈ l, b ∈ S.graph.legs c top) →
        List.Forall₂ (fun b x => IsLegAt (S.strand b.1) (S.framing b.1) (S.plaque c) b.2 top x)
          l xs →
        List.Forall₂ (fun b x => IsLegAt ((cutShape B K).strand (cutBase S.graph b).1)
          ((cutShape B K).framing (cutBase S.graph b).1) (S.plaque c) b.2 top x) l xs := by
      intro l xs hl hf
      induction hf with
      | nil => exact .nil
      | @cons b x l xs hb _ ih =>
        exact .cons (isLegAt_cutBase B hS (hl b (List.mem_cons_self ..)) hb)
          (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
    exact key _ _ (fun _ hb => hb) h3
  free_end z hz := by
    obtain ⟨⟨r, e⟩, rfl⟩ := (isFree_cutGraph_iff S.graph hS.closed z).1 hz
    refine ⟨r, e != sgn r,
      ((1 / 2, 1 / 2), (1, 0), (if (e != sgn r) then Q r else P r), S.graph.dir r == sgn r),
      ?_, hcol r e, ?_, isOuterEnd_midBase B hS r e⟩
    · cases (e != sgn r) <;> simp [boundary, point]
    · change _ = (cutGraph S.graph).upward (midBase S.graph (r, e)) _
      rw [upward_midBase]
      simp only [RibbonGraphB.upward]
      cases e <;> cases sgn r <;> cases S.graph.dir r <;> rfl
  boundary_covered r top a ha := by
    refine ⟨midBase _ (r, top != sgn r), (isFree_cutGraph_iff S.graph hS.closed _).2 ⟨_, rfl⟩,
      ?_⟩
    have h := (isOuterEnd_midBase B hS (K := K) r (top != sgn r)).apply_level
    rw [show ((top != sgn r) != sgn r) = top by cases top <;> cases sgn r <;> rfl] at h
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true, boundary, point,
      mem_singleton_iff] at ha <;> subst ha <;> exact h
  strand_box r i t ht h := by
    obtain ⟨r', s, -, hs, hge, hpos, hpc, hx, hp, -, -⟩ := cutShape_point B hS (K := K) i ht
    rw [hp] at h
    obtain ⟨rfl, hle⟩ := B.eq_of_mem r r' s hs h
    have hlt : B.size ≤ 1 / 8 := B.size_le
    have h0 := B.size_pos
    obtain ⟨e, he⟩ : ∃ e, s = 1 / 2 - outward e * (B.size / 2) := by
      rcases abs_choice (s - 1 / 2) with h | h
      · exact ⟨false, by simp [outward]; linarith⟩
      · exact ⟨true, by simp [outward]; linarith⟩
    have hpe : pieceAt S.graph i = endPiece S.graph r' (!e) := by
      rw [hpc, pieceOfParam]
      cases e <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at he <;>
        simp only [Bool.not_false, Bool.not_true]
      · rw [decide_eq_true (by linarith)]
      · rw [decide_eq_false (by linarith)]
    have hi : (i, e) = midBase S.graph (r', e) :=
      Prod.ext ((pieceIndex_pieceAt S.graph i).symm.trans (congrArg _ hpe)) rfl
    refine ⟨e, hi ▸ (isFree_cutGraph_iff S.graph hS.closed _).2 ⟨_, rfl⟩, ?_⟩
    refine (strictMono_of_deriv_pos
      (deriv_pieceParam_pos (pieceAt S.graph i) B.size_pos B.size_le)).injective ?_
    rw [pieceParam_level]
    refine hx.trans ?_
    rw [hpe, pieceEnd_midBase]
    unfold liftParam
    cases e <;> cases S.graph.annular r' <;>
      simp only [outward, Bool.false_eq_true, if_false, if_true, false_and, and_false, and_self,
        true_and, zero_add] at he ⊢
    · linarith
    · rw [if_neg (by linarith)]; linarith
    · linarith
    · rw [if_pos (by linarith)]; linarith

variable {K₀ : S.graph.Colouring V}

include hS in
/-- **The pieces with the axes of the boxes are the uncut data**, in any colours. -/
theorem figure_cutShape_sup (hr : ∀ i, K.ribbon i = K₀.ribbon (pieceRibbon _ (pieceAt S.graph i)))
    (hc : ∀ c, Arrow.mk (K.coupon c) = Arrow.mk (K₀.coupon c)) :
    shapeFigure (cutShape B K) ⊔
        ⨆ r, (boundary (.of (K₀.ribbon r, S.graph.dir r == sgn r))).cylinder.map (B.box r) =
      shapeFigure (Shape.mk S.graph K₀ S.strand S.framing S.plaque) := by
  have hd : ∀ r, Differentiable ℝ (S.strand r) := fun r =>
    (hS.strand_contDiff r).differentiable (by simp)
  have hη := B.size_pos
  have hsz := B.size_le
  have hsign : ∀ r, outward (S.graph.dir r == sgn r) * outward (sgn r) =
      outward (S.graph.dir r) := fun r => by
    cases S.graph.dir r <;> cases sgn r <;> simp [outward]
  have hbox : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v w : ℝ,
      fderiv ℝ (B.box r) (1 / 2, 1 / 2, t) (v, 0, w) =
        (v * B.size) • S.framing r (middleParam B.size (sgn r) t) +
          (w * (outward (sgn r) * B.size)) •
            deriv (S.strand r) (middleParam B.size (sgn r) t) := by
    intro r t ht v w
    have e : ((v, 0, w) : ℝ × ℝ × ℝ) = v • (1, 0, 0) + w • (0, 0, 1) := by simp
    rw [e, map_add, map_smul, map_smul, B.box_framing r t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      B.box_velocity (hd r) ⟨by linarith [ht.1], by linarith [ht.2]⟩, smul_smul, smul_smul]
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [shapeFigure, Boundary.cylinder, Figure.map, Prod.fst_sup, Prod.fst_iSup,
      iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion, mem_image, mem_ofPred_eq,
      RibbonDiagramB.boundary, point, mem_singleton_iff]
    constructor
    · rintro (⟨i, t, ht, a, ha, b, hb, c, rfl⟩ |
        ⟨r, _, ⟨_, rfl, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩)
      · obtain ⟨r, s, hri, hs, -, -, -, -, hp, hf, hdv⟩ := cutShape_point B hS (K := K) i ht
        refine ⟨r, s, hs, a * deriv (cutParam B i) t,
          mul_pos ha (deriv_pieceParam_pos _ hη hsz t), b * B.size, mul_pos hb hη,
          c * deriv (cutParam B i) t, ?_⟩
        refine Prod.ext hp (Prod.ext ?_ (Prod.ext ?_ ((hr i).trans (congrArg _ hri))))
        · simp only [hdv, smul_smul]
          refine congrArg (· • _) ?_
          change a * outward (S.graph.dir (pieceRibbon _ (pieceAt S.graph i))) * _ = _
          rw [hri]
          ring
        · simp only [hdv, hf, smul_smul]
      · have hm : middleParam B.size (sgn r) t ∈ Icc (0 : ℝ) 1 := by
          obtain ⟨h0, h1⟩ := ht
          cases sgn r <;> simp only [middleParam, outward, Bool.false_eq_true, if_false,
            if_true] <;> constructor <;> nlinarith
        refine ⟨r, middleParam B.size (sgn r) t, hm, x * B.size, mul_pos hx hη, y * B.size,
          mul_pos hy hη, w * (outward (sgn r) * B.size), ?_⟩
        refine Prod.ext (B.box_axis r t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (Prod.ext ?_ (Prod.ext ?_ rfl))
        · show fderiv ℝ (B.box r) _ _ = _
          rw [hbox r t ht, zero_mul, zero_smul, zero_add, ← hsign r]
          refine congrArg (· • _) ?_
          ring
        · show fderiv ℝ (B.box r) _ _ = _
          simp only [mul_zero, mul_one]
          rw [hbox r t ht]
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      by_cases hmid : |s - 1 / 2| ≤ B.size / 2
      · right
        have hσ : outward (sgn r) * outward (sgn r) = 1 := RibbonGraphB.outward_mul_self _
        set t := 1 / 2 + outward (sgn r) * (s - 1 / 2) / B.size with ht
        have htm : t ∈ Icc (0 : ℝ) 1 := by
          have h : |outward (sgn r) * (s - 1 / 2) / B.size| ≤ 1 / 2 := by
            rw [abs_div, abs_mul, abs_of_pos hη, div_le_iff₀ hη,
              show |outward (sgn r)| = 1 by cases sgn r <;> simp [outward], one_mul]
            linarith
          rw [abs_le] at h
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        have hts : middleParam B.size (sgn r) t = s := by
          rw [middleParam, ht, add_sub_cancel_left, mul_div_cancel₀ _ hη.ne', ← mul_assoc, hσ,
            one_mul, add_sub_cancel]
        refine ⟨r, ((1 / 2, 1 / 2, t), (0, 0, a / B.size * outward (S.graph.dir r == sgn r)),
          (b / B.size * 1, b / B.size * 0, c * outward (sgn r) / B.size), K₀.ribbon r),
          ⟨_, rfl, t, htm, a / B.size, div_pos ha hη, b / B.size, div_pos hb hη,
            c * outward (sgn r) / B.size, rfl⟩, ?_⟩
        refine Prod.ext ((B.box_axis r t ⟨by linarith [htm.1], by linarith [htm.2]⟩).trans
          (congrArg _ hts)) (Prod.ext ?_ (Prod.ext ?_ rfl))
        · show fderiv ℝ (B.box r) _ _ = _
          rw [hbox r t htm, hts, zero_mul, zero_smul, zero_add, ← hsign r]
          refine congrArg (· • _) ?_
          field_simp
        · show fderiv ℝ (B.box r) _ _ = _
          rw [mul_one, mul_zero, hbox r t htm, hts, div_mul_cancel₀ _ hη.ne']
          congr 2
          field_simp
          linear_combination c * hσ
      · left
        push Not at hmid
        set x := liftParam S.graph r s with hx
        set q := pieceOfParam r s with hq
        have hqx : x ∈ Icc (pieceEnd S.graph B.size q false).1 (pieceEnd S.graph B.size q true).1 ∧
            pieceRibbon _ q = r ∧ (∀ g : ℝ → ℝ × ℝ × ℝ,
              (S.graph.annular r = true → Function.Periodic g 1) → g x = g s) := by
          refine ⟨?_, pieceRibbon_endPiece _ _ _, fun g hg => ?_⟩
          · rw [hx, hq, liftParam, pieceOfParam]
            rcases lt_abs.1 hmid with h | h
            · rw [if_neg (fun h' => by linarith [h'.2]), decide_eq_true (by linarith)]
              cases han : S.graph.annular r
              · rw [endPiece_true _ han]
                exact ⟨by simp [pieceEnd]; linarith, by simpa [pieceEnd] using hs.2⟩
              · rw [endPiece_of_annular _ han]
                exact ⟨by simp [pieceEnd, han]; linarith,
                  by simp [pieceEnd, han]; linarith [hs.2]⟩
            · rw [decide_eq_false (by linarith), endPiece_false]
              cases han : S.graph.annular r
              · rw [if_neg (by simp)]
                exact ⟨by simpa [pieceEnd, han] using hs.1, by simp [pieceEnd, han]; linarith⟩
              · rw [if_pos ⟨rfl, by linarith⟩]
                exact ⟨by simp [pieceEnd, han]; linarith [hs.1],
                  by simp [pieceEnd, han]; linarith⟩
          · rw [hx, liftParam]
            split
            · next h => exact hg h.1 s
            · rfl
        obtain ⟨hqm, hqr, hper⟩ := hqx
        obtain ⟨t, ht, htx⟩ := exists_pieceParam_eq q hη hsz hqm
        set i := pieceIndex S.graph q with hi
        have hpi : pieceAt S.graph i = q := pieceAt_pieceIndex _ _
        have hcx : cutParam B i t = x := by rw [cutParam, hpi, htx]
        have hri : pieceRibbon _ (pieceAt S.graph i) = r := by rw [hpi, hqr]
        have hh : 0 < deriv (cutParam B i) t := deriv_pieceParam_pos _ hη hsz t
        have hstr : (cutShape B K).strand i t = S.strand r s := by
          simp only [cutShape_strand, hri, hcx]
          exact hper _ fun h => (hS.annular_periodic r h).1
        have hfra : (cutShape B K).framing i t = B.size • S.framing r s := by
          simp only [cutShape_framing, hri, hcx]
          rw [hper _ fun h => (hS.annular_periodic r h).2]
        have hder : deriv ((cutShape B K).strand i) t =
            deriv (cutParam B i) t • deriv (S.strand r) s := by
          rw [← hper (deriv (S.strand r)) fun h => periodic_deriv (hS.annular_periodic r h).1,
            ← hcx]
          simp only [cutShape_strand, hri]
          exact (((hS.strand_contDiff r).differentiable (by simp) _).hasDerivAt.scomp t
            (((contDiff_pieceParam (pieceAt S.graph i) hη hsz).differentiable
              (by simp)) t).hasDerivAt).deriv
        refine ⟨i, t, ht, a / deriv (cutParam B i) t, div_pos ha hh, b / B.size, div_pos hb hη,
          c / deriv (cutParam B i) t, ?_⟩
        refine Prod.ext hstr.symm (Prod.ext ?_ (Prod.ext ?_
          ((congrArg K₀.ribbon hri.symm).trans (hr i).symm)))
        · rw [hder, smul_smul]
          refine congrArg (· • _) ?_
          change _ = _ / _ * outward (S.graph.dir (pieceRibbon _ (pieceAt S.graph i))) * _
          rw [hri]
          field_simp
        · simp only [hfra, hder, smul_smul, div_mul_cancel₀ _ hη.ne', div_mul_cancel₀ _ hh.ne']
  · simp only [shapeFigure, Figure.map, Boundary.cylinder, Prod.snd_sup, Prod.snd_iSup,
      iSup_eq_iUnion, sup_eq_union, image_empty, iUnion_empty, union_empty]
    exact congrArg range (funext fun c => congrArg (Prod.mk _) (hc c))

end StandardForms.SkeinBaseChange

end
