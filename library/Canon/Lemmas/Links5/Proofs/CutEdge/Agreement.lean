/-
Cutting an edge of a graph clasper in charts and in star charts.
-/
import Canon.Lemmas.Links5.Proofs.CutEdge.Ends
import Canon.Lemmas.Links5.Proofs.CutEdge.Pieces

/-!
# The two ways to cut an edge agree

`Canon.GraphClasper.cutEdge` cuts an edge of a graph clasper given by charts, by means of two maps
of space which cut the box of the edge.  `Published5.IsEdgeCut` describes the cut of an edge of a
graph clasper given by sets.  The first allows every pair of disjoint short edges with leaves; for
suitable maps, which link the leaves, the result is a cut in the second sense.

## Main result

* `Links5.CutEdge.exists_isEdgeCut_cutEdge`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Links5.CutEdge

open Canon.UnknotTube (V contDiff_coord)
open Canon.GraphClasper
open Canon.Clasper (Constituent edgeRegion leafPlace IsEdgeCut)
open Clasper Clasper.ModelBridge Clasper.StarModel
open Published5 (cutWindow uncutBand cutLeaf cutStub cutTurn IsWindowChart)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (P : Canon.GraphClasper o.toOther)

/-- The standard piece of a constituent, in its box. -/
def boxPiece : Constituent → Set V
  | .leaf => kindBack .leaf '' stdAnnulus
  | k => kindBack k '' stdDisc

/-- The constituents of one kind, as sets. -/
def pieces (k : Constituent) : Set (Set M) :=
  (fun v => P.constituentChart v '' boxPiece k) '' {v | P.kind v = k}

/-- An edge, as a set. -/
def edgePiece (e : Fin P.numEdges) : Set M :=
  P.edgeChart e '' (dataBack (edgeData P e) false '' stdBand)

section clasper

variable {nl nd nn : ℕ} (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents)
  (hf : ∀ c, P.kind (f c) = kindOf c)

theorem mem_backBody {k : Constituent} {z : ℝ × ℂ} (hz : z ∈ stdDisc)
    (hk : k = .leaf → z ∈ stdAnnulus) : z ∈ backBody k := by
  have h0 : |z.1| < 1 ∧ ‖z.2‖ < 3 :=
    ⟨by rw [hz.1]; simp, lt_of_le_of_lt hz.2.1 (by norm_num)⟩
  refine ⟨?_, fun j _ => lt_of_le_of_lt (hz.2.2 j) (by norm_num)⟩
  cases k
  · exact .inl h0
  · exact ⟨.inl h0, lt_of_lt_of_le (by norm_num) (hk rfl).2⟩
  · exact .inl h0

theorem boxPiece_subset (k : Constituent) : boxPiece k ⊆ k.region := by
  have h : ∀ S : Set (ℝ × ℂ), S ⊆ backBody k → kindBack k '' S ⊆ k.region := fun S hS =>
    image_subset_iff.2 fun z hz => mapsTo_kindBack k (hS hz)
  cases k
  · exact h _ fun z hz => mem_backBody hz (by simp)
  · exact h _ fun z hz => mem_backBody hz.1 fun _ => hz
  · exact h _ fun z hz => mem_backBody hz (by simp)

theorem image_chart (v : Fin P.numConstituents) {S : Set (ℝ × ℂ)} (hS : S ⊆ backBody (P.kind v)) :
    backModel.chart P v '' S = P.constituentChart v '' (kindBack (P.kind v) '' S) := by
  rw [image_image]
  exact image_congr fun z hz => backModel.chart_of_mem (hS hz)

include hf in
/-- The constituents of one kind in a numbering. -/
theorem range_eq_pieces {ι : Type*} (g : ι → Fin nl ⊕ Fin nd ⊕ Fin nn) {k : Constituent}
    (hg : ∀ c, kindOf c = k → c ∈ range g) (hg' : ∀ i, kindOf (g i) = k) {S : Set (ℝ × ℂ)}
    (hS : S ⊆ backBody k) (hk : boxPiece k = kindBack k '' S) :
    (range fun i => backModel.starChart P f (g i) '' S) = pieces P k := by
  have h : ∀ i, backModel.starChart P f (g i) '' S =
      P.constituentChart (f (g i)) '' boxPiece k := fun i => by
    have h1 : P.kind (f (g i)) = k := (hf _).trans (hg' i)
    refine (image_chart P (f (g i)) (by rwa [h1])).trans ?_
    rw [h1, hk]
  ext T
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨f (g i), (hf _).trans (hg' i), (h i).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨c, rfl⟩ := f.surjective v
    obtain ⟨i, rfl⟩ := hg c ((hf c).symm.trans hv)
    exact ⟨i, h i⟩

theorem range_constituents : range (backModel.clasper P f hf).leaf = pieces P .leaf ∧
    range (backModel.clasper P f hf).diskLeaf = pieces P .diskLeaf ∧
    range (backModel.clasper P f hf).node = pieces P .node := by
  refine ⟨range_eq_pieces P f hf Sum.inl ?_ (fun _ => rfl)
      (fun z hz => mem_backBody hz.1 fun _ => hz) rfl,
    range_eq_pieces P f hf (Sum.inr ∘ Sum.inl) ?_ (fun _ => rfl)
      (fun z hz => mem_backBody hz (by simp)) rfl,
    range_eq_pieces P f hf (Sum.inr ∘ Sum.inr) ?_ (fun _ => rfl)
      (fun z hz => mem_backBody hz (by simp)) rfl⟩ <;>
  rintro (l | c | v) h <;> simp [kindOf] at h ⊢

theorem edge_eq_edgePiece (e : Fin P.numEdges) :
    (backModel.clasper P f hf).edge e = edgePiece P e := by
  have h := backModel.image_band_eq P f hf ((starEnds P f hf).symm (e, false))
  have hx : P.endEquiv (endAt P f hf ((starEnds P f hf).symm (e, false))) = (e, false) :=
    (starEnds P f hf).apply_symm_apply (e, false)
  refine h.trans ?_
  rw [edgePiece, image_image]
  refine image_congr fun q _ => ?_
  rw [boxPoint, hx]
  rfl

end clasper

theorem edgePiece_subset (e : Fin P.numEdges) : edgePiece P e ⊆ P.edgeChart e '' edgeRegion :=
  image_mono (image_subset_iff.2 fun _ hz => endRead_mem _ _ _ _ _ (stdBand_subset_stdOverlap hz))

theorem edgePiece_injective : Injective (edgePiece P) := fun e e' h => by
  by_contra hne
  have hm : P.edgeChart e (dataBack (edgeData P e) false (0, 2)) ∈ edgePiece P e :=
    mem_image_of_mem _ (mem_image_of_mem _ two_mem_stdBand)
  exact disjoint_left.1 (P.edges_disjoint hne) (edgePiece_subset P e hm)
    (edgePiece_subset P e' (h ▸ hm))

theorem edgePiece_of_data {e : Fin P.numEdges} {D : Bool → Constituent × Bool}
    (h : edgeData P e = D) : edgePiece P e = P.edgeChart e '' (dataBack D false '' stdBand) :=
  h ▸ rfl

/-! ### The pieces of the cut clasper -/

variable (e : Fin P.numEdges) {K : Bool → V → V} (hK : IsEdgeCut K)

theorem pieces_cutEdge {k : Constituent} (hk : k ≠ .leaf) :
    pieces (P.cutEdge e hK) k = pieces P k := by
  ext S
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨s, rfl⟩ := P.cutConstituent.surjective v
    have hv' : Sum.elim P.kind (fun _ => .leaf) s = k := (P.cutKind_apply s).symm.trans hv
    rcases s with v | b
    · exact ⟨v, hv', by simp [cutEdge]⟩
    · exact absurd hv'.symm hk
  · rintro ⟨v, hv, rfl⟩
    exact ⟨P.cutConstituent (.inl v), (P.cutKind_apply _).trans hv, by simp [cutEdge]⟩

theorem pieces_cutEdge_leaf : pieces (P.cutEdge e hK) .leaf = pieces P .leaf ∪
    range fun b => P.edgeChart e '' (K b '' (leafPlace b '' boxPiece .leaf)) := by
  ext S
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨s, rfl⟩ := P.cutConstituent.surjective v
    have hv' : Sum.elim P.kind (fun _ => .leaf) s = .leaf := (P.cutKind_apply s).symm.trans hv
    rcases s with v | b
    · exact .inl ⟨v, hv', by simp [cutEdge]⟩
    · exact .inr ⟨b, by simp [cutEdge, image_image]⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨P.cutConstituent (.inl v), (P.cutKind_apply _).trans hv, by simp [cutEdge]⟩
    · exact ⟨P.cutConstituent (.inr b), P.cutKind_apply _, by simp [cutEdge, image_image]⟩

theorem edgePiece_cutPiece (b : Bool) : edgePiece (P.cutEdge e hK) (P.cutPiece e b) =
    P.edgeChart e '' (K b '' (dataBack (cutData (edgeData P e) b) false '' stdBand)) := by
  have h : edgeData (P.cutEdge e hK) (P.cutPiece e b) = cutData (edgeData P e) b := by
    funext β
    rcases eq_or_ne β b with rfl | hβ
    · have := edgeData_cutEnd P e hK (e, β)
      rw [cutEnd_self] at this
      rw [this, cutData, if_pos rfl]
    · obtain rfl : β = !b := by cases β <;> cases b <;> simp_all
      rw [edgeData_new, cutData, if_neg (by simp)]
  refine (edgePiece_of_data _ h).trans ?_
  show P.cutEdgeChart e K (P.cutPiece e b) '' _ = _
  rw [cutEdgeChart_piece, image_comp]

theorem edgePiece_castSucc {f : Fin P.numEdges} (hf : f ≠ e) :
    edgePiece (P.cutEdge e hK) f.castSucc = edgePiece P f := by
  have h : edgeData (P.cutEdge e hK) f.castSucc = edgeData P f := by
    funext β
    have := edgeData_cutEnd P e hK (f, β)
    rwa [cutEnd_of_ne (show (f, β).1 ≠ e from hf)] at this
  refine (edgePiece_of_data _ h).trans ?_
  show P.cutEdgeChart e K f.castSucc '' _ = _
  rw [P.cutEdgeChart_of_ne e K hf]
  rfl

/-! ### The window -/

/-- The chart of an edge gives coordinates on the window. -/
theorem isWindowChart (d : Bool → Constituent × Bool) {g : V → M}
    (hg : Canon.Clasper.IsPositiveEmbeddingOn o.toOther univ g) :
    IsWindowChart o (g ∘ edgeFlat d ∘ windowFlat) := by
  let A : V → V := fun q => !₂[13 / 5 + q 0 / 20, q 1, q 2]
  have hA : ContDiff ℝ ∞ A := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [contDiff_const.add ((contDiff_coord 0).div_const _), contDiff_coord 1, contDiff_coord 2]
  have hA' : ∀ q, PosDerivAt A q := fun q => by
    refine .of_triangular (hA.differentiable (by simp) q) (Equiv.refl _)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
    · fin_cases i
      · exact ⟨1 / 20, by norm_num, by simpa [A] using
          (((hasDerivAt_id (0 : ℝ)).const_add (q 0)).div_const 20).const_add (13 / 5)⟩
      · exact ⟨1, one_pos, by simpa [A] using (hasDerivAt_id (0 : ℝ)).const_add (q 1)⟩
      · exact ⟨1, one_pos, by simpa [A] using (hasDerivAt_id (0 : ℝ)).const_add (q 2)⟩
  have he : edgeFlat d ∘ windowFlat = (edgeFlat d ∘ A) ∘ planeChart.symm := rfl
  have hE := isPosEmbedding_edgeFlat d
  have h1 : ContDiff ℝ ∞ (edgeFlat d ∘ windowFlat) := by
    rw [he]
    exact ((contDiff_iff_contDiffAt.2 fun q => hE.contDiffAt q trivial).comp hA).comp
      planeChart.symm.contDiff
  have h2 : ∀ q, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g q := fun q => hg.contMDiffAt isOpen_univ (mem_univ q)
  refine ⟨fun p _ => ((h2 _).comp p h1.contMDiff.contMDiffAt).contMDiffWithinAt,
    fun p _ q _ h => ?_, fun p _ => ?_⟩
  · have h3 := injOn_univ.1 hE.injOn (hg.injOn (mem_univ _) (mem_univ _) h)
    have e0 := congrArg (fun v : V => v 0) h3
    have e1 := congrArg (fun v : V => v 1) h3
    have e2 := congrArg (fun v : V => v 2) h3
    simp [windowFlat] at e0 e1 e2
    exact Prod.ext e2 (Complex.ext e0 e1)
  · refine (preservesAt_of_isPositiveEmbeddingOn hg (mem_univ _)).comp
      (preservesAt_comp_planeChart_symm (g := edgeFlat d ∘ A)
        ((hE.posDerivAt _ trivial).comp (hA' _))) ((h2 _).mdifferentiableAt (by simp))
      (h1.contMDiff.contMDiffAt.mdifferentiableAt (by simp))

theorem image_cutLeaf (b : Bool) :
    windowFlat '' cutLeaf b = windowTurn b '' (windowFlat '' cutLeaf false) := by
  have h : cutLeaf b = cutTurn b '' cutLeaf false := by
    rw [cutLeaf, cutLeaf, image_image]
    rfl
  rw [h, image_image, image_image]
  exact image_congr fun p _ => windowFlat_cutTurn b p

theorem image_cutStub (b : Bool) :
    windowFlat '' cutStub b = windowTurn b '' (windowFlat '' cutStub false) := by
  have h : cutStub b = cutTurn b '' cutStub false := by
    rw [cutStub, cutStub, image_image]
    rfl
  rw [h, image_image, image_image]
  exact image_congr fun p _ => windowFlat_cutTurn b p

theorem image_windowTurn (b : Bool) :
    windowTurn b '' (windowFlat '' cutWindow) = windowFlat '' cutWindow :=
  Subset.antisymm (image_subset_iff.2 fun _ hq => windowTurn_mem.2 hq)
    fun q hq => ⟨_, windowTurn_mem.2 hq, windowTurn_windowTurn b q⟩

/-- The window lies in the box of the edge. -/
theorem window_mem_edgeRegion {w : V} (hw : w ∈ windowFlat '' cutWindow)
    (d : Bool → Constituent × Bool) : edgeFlat d w ∈ edgeRegion := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (mem_windowFlat.1 hw).2.1
  rw [edgeFlat_eq, comp_apply, sideTurn_mem_edgeRegion, mem_edgeRegion_iff]
  obtain ⟨a, b, c⟩ := edgeBack_bounds (d false).1 (d true).1 ((d false).2 == (d true).2) (q := w)
    (by linarith) (by linarith)
  exact ⟨a.le, b.le, c.le⟩

/-- The window does not meet the constituents. -/
theorem notMem_constituent {w : V} (hw : w ∈ windowFlat '' cutWindow) (v : Fin P.numConstituents)
    (d : Bool → Constituent × Bool) :
    P.edgeChart e (edgeFlat d w) ∉ P.constituentChart v '' (P.kind v).region := by
  intro h
  obtain ⟨h1, h2⟩ := abs_lt.1 (mem_windowFlat.1 hw).2.1
  obtain ⟨-, b, -, ⟨r, ⟨hr, -, -⟩, hrw⟩, -⟩ :=
    exists_joint_of_mem h (window_mem_edgeRegion hw d)
  have h3 : 4 ≤ |edgeFlat d w 0| := by
    rw [← hrw]
    cases b
    · show 4 ≤ |-r 0|
      rw [abs_neg]
      exact hr.1.trans (le_abs_self _)
    · exact hr.1.trans (le_abs_self _)
  have e : alongEdge (29 / 10) = 9 / 8 := by
    have := alongEdge_start
    rw [alongEdge, if_pos (by norm_num)] at this
    rw [alongEdge, if_neg (by norm_num), show (26 / 5 - 29 / 10 : ℝ) = 23 / 10 by norm_num]
    linarith
  have h4 := strictMono_alongEdge (by linarith : 23 / 10 < w 0)
  have h5 := strictMono_alongEdge (by linarith : w 0 < 29 / 10)
  rw [alongEdge_start] at h4
  rw [e] at h5
  rw [edgeFlat_zero] at h3
  linarith [abs_lt.2 ⟨by linarith, h5⟩]

/-! ### The agreement -/

/-- **The two ways to cut an edge agree.**  For suitable maps that cut the box of the edge, the
clasper with the edge cut, as a clasper over star charts, is made from the clasper by cutting the
edge. -/
theorem exists_isEdgeCut_cutEdge : ∃ (K : Bool → V → V) (hK : IsEdgeCut K),
    ∀ {nl nd nn nl' nd' nn' : ℕ} (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents)
      (hf : ∀ c, P.kind (f c) = kindOf c)
      (f' : Fin nl' ⊕ Fin nd' ⊕ Fin nn' ≃ Fin (P.cutEdge e hK).numConstituents)
      (hf' : ∀ c, (P.cutEdge e hK).kind (f' c) = kindOf c),
      Published5.IsEdgeCut (backModel.clasper P f hf) e
        (backModel.clasper (P.cutEdge e hK) f' hf') := by
  set d := edgeData P e with hd
  obtain ⟨K, hK, hσ⟩ := exists_isEdgeCut_image d
  choose σ hσ hband hleaf using hσ
  refine ⟨K, hK, fun {nl nd nn nl' nd' nn'} f hf f' hf' => ?_⟩
  set g := P.edgeChart e with hg
  have hgi : Injective g := edgeChart_injective e
  have hEi : Injective (edgeFlat d) := injOn_univ.1 (isPosEmbedding_edgeFlat d).injOn
  have hi : Injective (g ∘ edgeFlat d) := hgi.comp hEi
  have hκ : ∀ S, (g ∘ edgeFlat d ∘ windowFlat) '' S = (g ∘ edgeFlat d) '' (windowFlat '' S) :=
    fun S => image_comp (g ∘ edgeFlat d) windowFlat S
  have hold : edgePiece P e = (g ∘ edgeFlat d) '' flatBand := by
    rw [edgePiece, ← hd, image_dataBack, image_comp]
  have hnew : ∀ b, edgePiece (P.cutEdge e hK) (P.cutPiece e b) =
      (g ∘ edgeFlat d) '' (windowTurn b '' (bentPoint (σ b) '' flatBand)) := fun b => by
    rw [edgePiece_cutPiece, ← hd, hband, image_comp g]
  obtain ⟨r1, r2, r3⟩ := range_constituents P f hf
  obtain ⟨r1', r2', r3'⟩ := range_constituents (P.cutEdge e hK) f' hf'
  have hedge : (backModel.clasper P f hf).edge = edgePiece P :=
    funext fun h => edge_eq_edgePiece P f hf h
  have hedge' : (backModel.clasper (P.cutEdge e hK) f' hf').edge = edgePiece (P.cutEdge e hK) :=
    funext fun h => edge_eq_edgePiece (P.cutEdge e hK) f' hf' h
  have hwin := isWindowChart d (P.edgeChart_isPositiveEmbeddingOn e)
  have hsub : (g ∘ edgeFlat d ∘ windowFlat) '' uncutBand ⊆ edgePiece P e := by
    rw [hold, hκ, ← window_inter_flatBand]
    exact image_mono inter_subset_right
  refine ⟨P.cutPiece e, g ∘ edgeFlat d ∘ windowFlat, g ∘ edgeFlat d ∘ windowFlat, hwin, hwin,
    ⟨rfl, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, disjoint_empty _, ⟨?_, ?_⟩, ?_,
    ?_, ?_, ?_, fun b => ?_, ?_⟩
  · refine Subset.antisymm ?_ fun x hx => ⟨image_mono (fun _ h => h.1) hx,
      .inr (mem_iUnion.2 ⟨e, hedge ▸ hsub hx⟩)⟩
    rintro _ ⟨hx, hc⟩
    rw [hκ] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    have hp : ∀ {k : Constituent} {S : Set M}, S ∈ pieces P k → (g ∘ edgeFlat d) w ∉ S := by
      rintro _ _ ⟨v, rfl, rfl⟩ hm
      exact notMem_constituent P e hw v d (image_mono (boxPiece_subset _) hm)
    rcases hc with ((hc | hc) | hc) | hc <;> obtain ⟨i, hc⟩ := mem_iUnion.1 hc
    · exact absurd hc (hp (r1 ▸ mem_range_self i))
    · exact absurd hc (hp (r2 ▸ mem_range_self i))
    · exact absurd hc (hp (r3 ▸ mem_range_self i))
    · rw [hedge] at hc
      by_cases hie : i = e
      · subst hie
        rw [hold] at hc
        obtain ⟨q, hq, h⟩ := hc
        rw [hκ, ← window_inter_flatBand]
        exact mem_image_of_mem _ ⟨hw, hi h ▸ hq⟩
      · exact absurd (edgePiece_subset P i hc) (disjoint_left.1 (P.edges_disjoint (Ne.symm hie))
          (mem_image_of_mem g (window_mem_edgeRegion hw d)))
  · rw [hedge]
    exact hsub
  · rw [r1, r1', pieces_cutEdge_leaf]
    refine congrArg _ (congrArg range (funext fun b => ?_))
    rw [hκ, image_cutLeaf, ← image_bentPoint_leaf (hσ b), image_comp g, ← hleaf]
    rfl
  · rw [r2, r2', pieces_cutEdge P e hK (by simp)]
  · rw [r3, r3', pieces_cutEdge P e hK (by simp)]
  · rw [hedge, hedge']
    have hc : ∀ {h : Fin P.numEdges}, h ≠ e →
        edgePiece (P.cutEdge e hK) h.castSucc = edgePiece P h := edgePiece_castSucc P e hK
    have hinj := edgePiece_injective (P.cutEdge e hK)
    ext S
    constructor
    · rintro ⟨⟨i, rfl⟩, hi'⟩
      obtain ⟨b, rfl⟩ | ⟨h, hh, rfl⟩ := exists_eq_cutPiece_or_castSucc (e := e) i
      · exact absurd ⟨b, rfl⟩ hi'
      · exact ⟨⟨h, (hc hh).symm⟩, fun h' => hh (edgePiece_injective P ((hc hh).symm.trans h'))⟩
    · rintro ⟨⟨h, rfl⟩, hh⟩
      have hne : h ≠ e := fun h' => hh (h' ▸ rfl)
      exact ⟨⟨h.castSucc, hc hne⟩, fun ⟨b, hb⟩ =>
        cutPiece_ne_castSucc hne b (hinj (hb.trans (hc hne).symm))⟩
  · rw [hedge', hnew, hκ, hκ, ← image_inter hi, image_cutStub, ← window_inter_bentPoint (hσ b),
      image_inter (LeftInverse.injective (windowTurn_windowTurn b)), image_windowTurn]
  · rw [hedge', hedge, hnew, hnew, hold, hκ, ← image_union, ← image_sdiff hi, ← image_sdiff hi,
      ← union_bentPoint_diff (hσ false) (hσ true)]
    rw [show windowTurn false '' (bentPoint (σ false) '' flatBand) = bentPoint (σ false) '' flatBand
      from image_id' _]

end Links5.CutEdge
