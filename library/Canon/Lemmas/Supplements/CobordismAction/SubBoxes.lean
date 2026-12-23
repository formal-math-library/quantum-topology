import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Supplements.CobordismAction.PictureFunctor

/-!
# Boxes inside a cell

A box whose intervals lie in those of a cell is a framed bordism with a picture to the cell: the
inclusion of the part where strands may lie.  These simplices of the framed bordisms with pictures
restrict to the parameters and to selected intervals, and an operator of cells, along which boxes in
the first cell are boxes in the second, takes them to each other.  If all intervals in one of the
first two directions lie in the same interval of the cell, the picture is empty.

## Main definitions

* `Supplements.framedBox`: a family of boxes with its standard framing.
* `Supplements.IsBoxInside`: boxes inside a cell.
* `Supplements.boxPicture`: the picture of a box inside a cell.
-/

open scoped ContDiff Matrix Topology
open CategoryTheory HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l l' : ℕ} {k k' : Fin 3 → ℕ} {J K : Cell}

/-- The family of boxes spanned by the intervals `I`, framed by the coordinates. -/
def framedBox (I : ∀ i : Fin 3, IntSimplex (k i) l) : FramedTuple 1 k l :=
  ⟨(I, fun _ => (StrSimplex.box I PUnit.unit (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm).graphInf),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The vectors of a framed box, with their values in the framing. -/
theorem mem_framedBox (I : ∀ i : Fin 3, IntSimplex (k i) l) (β : Fin 1) (w : FramedGraph l) :
    w ∈ (framedBox I).1.2 β ↔ w.1.1.1 = 0 ∧ w.1.1.2 ∈ boxFamily I ∧ w.1.2.1 = 0 ∧
      w.2 = ⟨PUnit.unit, WithLp.toLp 2 w.1.2.2⟩ :=
  StrSimplex.mem_graphInf_box _ _ _ w

/-- The points of a framed box. -/
theorem mem_support_framedBox (I : ∀ i : Fin 3, IntSimplex (k i) l) (β : Fin 1) (x : TotalInf 3 l) :
    x ∈ FramedGraph.support ((framedBox I).1.2 β) ↔ x.1 = 0 ∧ x.2 ∈ boxFamily I := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨((mem_framedBox I β w).1 hw).1, ((mem_framedBox I β w).1 hw).2.1⟩
  · exact fun hx => ⟨((x, 0), ⟨PUnit.unit, 0⟩), (mem_framedBox I β _).2 ⟨hx.1, hx.2, rfl, rfl⟩, rfl⟩

/-- Restricting the parameters of a framed box restricts its intervals. -/
theorem framedBox_spatial (f : Fin (l' + 1) → Fin (l + 1)) (I : ∀ i : Fin 3, IntSimplex (k i) l) :
    (framedBox I).spatial f = framedBox fun i => (I i).spatial f :=
  Subtype.ext (Prod.ext rfl (funext fun _ => StrSimplex.preimage_graphInf_box f I _ _))

/-- The part of a framed box over selected intervals is their framed box. -/
theorem framedBox_reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (I : ∀ i : Fin 3, IntSimplex (k i) l) :
    (framedBox I).reindex g = framedBox fun i => (I i).reindex (g i) := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun w => ?_))
  refine (and_congr_left' (mem_framedBox I β w)).trans
    (Iff.trans ?_ (mem_framedBox (fun i => (I i).reindex (g i)) β w).symm)
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩,
    fun h => ⟨⟨h.1, HigherBord.boxFamily_reindex_subset I g h.2.1, h.2.2⟩, h.2.1⟩⟩

/-- The intervals `I` lie, over the operator `θ`, in the intervals of the cell `J` that `φ` assigns
to them. -/
def IsBoxInside (J : Cell) (I : ∀ i : Fin 3, IntSimplex (k i) l)
    (θ : Fin (l + 1) →o Fin (J.dim + 1)) (φ : ∀ i, Fin (k i + 1) →o Fin (J.len i + 1)) : Prop :=
  ∀ i j s, (J.I i).a (φ i j) (ExtSimplex.map θ s) ≤ (I i).a j s ∧
    (I i).b j s ≤ (J.I i).b (φ i j) (ExtSimplex.map θ s)

namespace IsBoxInside

variable {I : ∀ i : Fin 3, IntSimplex (k i) l} {θ : Fin (l + 1) →o Fin (J.dim + 1)}
  {φ : ∀ i, Fin (k i + 1) →o Fin (J.len i + 1)}

/-- The intervals of a cell lie in themselves. -/
theorem refl (J : Cell) : IsBoxInside J J.I OrderHom.id fun _ => OrderHom.id := fun i j s => by
  have hs : ExtSimplex.map (OrderHom.id : Fin (J.dim + 1) →o Fin (J.dim + 1)) s = s :=
    ExtSimplex.map_id s
  rw [hs]
  exact ⟨le_rfl, le_rfl⟩

/-- Restricting the parameters keeps a box inside the cell. -/
theorem spatial (h : IsBoxInside J I θ φ) (f : Fin (l' + 1) →o Fin (l + 1)) :
    IsBoxInside J (fun i => (I i).spatial f) (θ.comp f) φ := fun i j s => by
  rw [OrderHom.comp_coe, ExtSimplex.map_comp]
  exact h i j _

/-- Selected intervals of a box inside the cell are a box inside the cell. -/
theorem reindex (h : IsBoxInside J I θ φ) (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) :
    IsBoxInside J (fun i => (I i).reindex (g i)) θ fun i => (φ i).comp (g i) :=
  fun i j => h i (g i j)

/-- A box inside the source of an operator of cells is a box inside the target. -/
theorem comp (h : IsBoxInside J I θ φ) (e : CellOperator J K) :
    IsBoxInside K I (e.1.1.comp θ) fun i => (e.1.2 i).comp (φ i) := fun i j s => by
  have hs : ExtSimplex.map (e.1.1.comp θ) s = ExtSimplex.map e.1.1 (ExtSimplex.map θ s) :=
    ExtSimplex.map_comp θ e.1.1 s
  rw [hs]
  exact ⟨(e.2 i _ _).1.trans (h i j s).1, (h i j s).2.trans (e.2 i _ _).2⟩

/-- The largest boxes inside a cell consist of intervals of the cell. -/
theorem largest (J : Cell) (θ : Fin (l + 1) →o Fin (J.dim + 1))
    (φ : ∀ i, Fin (k i + 1) →o Fin (J.len i + 1)) :
    IsBoxInside J (fun i => ((J.I i).reindex (φ i)).spatial θ) θ φ :=
  fun _ _ _ => ⟨le_rfl, le_rfl⟩

/-- The boxes between two boxes inside the cell are inside the cell. -/
theorem conv {I' : ∀ i : Fin 3, IntSimplex (k i) l} (h : IsBoxInside J I θ φ)
    (h' : IsBoxInside J I' θ φ) (c : Fin (l + 1) → ℝ) :
    IsBoxInside J (fun i => IntSimplex.conv c (I i) (I' i)) θ φ := fun i j s => by
  have h0 := Real.smoothTransition.nonneg (ExtSimplex.affine c s)
  have h1 := Real.smoothTransition.le_one (ExtSimplex.affine c s)
  constructor
  · change _ ≤ (1 - Real.smoothTransition _) * _ + Real.smoothTransition _ * _
    nlinarith [(h i j s).1, (h' i j s).1]
  · change (1 - Real.smoothTransition _) * _ + Real.smoothTransition _ * _ ≤ _
    nlinarith [(h i j s).2, (h' i j s).2]

/-- The points of a box inside the cell are points of the box of the cell. -/
theorem map_box (h : IsBoxInside J I θ φ) {x : SpacePoint l} (hx : x ∈ boxFamily I) :
    ((x.1, ExtSimplex.map θ x.2) : SpacePoint J.dim) ∈ boxFamily J.I := fun i =>
  ⟨(((J.I i).a_mono _ _ (Fin.zero_le _) _).trans (h i 0 x.2).1).trans_lt (hx i).1,
    (hx i).2.trans_le ((h i _ x.2).2.trans ((J.I i).b_mono _ _ (Fin.le_last _) _))⟩

/-- The intervals of a box inside the cell lie in intervals of the cell. -/
theorem map_inSlab (h : IsBoxInside J I θ φ) {i : Fin 3} {x : TotalInf 3 l} (hx : InCut I i x) :
    J.InSlab i (x.2.1, ExtSimplex.map θ x.2.2) := by
  obtain ⟨j, hj⟩ := hx
  exact ⟨φ i j, (h i j x.2.2).1.trans hj.1, hj.2.trans (h i j x.2.2).2⟩

end IsBoxInside

/-- The picture of a box over an operator: the inclusion of the part where the strands of the cell
may lie. -/
def boxInclusion (J : Cell) (I : ∀ i : Fin 3, IntSimplex (k i) l)
    (θ : Fin (l + 1) →o Fin (J.dim + 1)) : Set (PicturePoint l) :=
  {z | z.1.1 = 0 ∧ z.1.2 ∈ boxFamily I ∧ z.target θ ∈ J.tubeSpace ∧
    z.2 = (z.1.2.1, ContinuousMap.const _ 1)}

/-- The times of a point over an operator depend continuously on it. -/
theorem continuous_boxPoint {d : ℕ} (θ : Fin (l + 1) →o Fin (d + 1)) :
    Continuous fun x : TotalInf 3 l => ((x.2.1, ExtSimplex.map θ x.2.2) : SpacePoint d) :=
  (continuous_fst.comp continuous_snd).prodMk
    ((ExtSimplex.continuous_map θ).comp (continuous_snd.comp continuous_snd))

section Picture

variable {I : ∀ i : Fin 3, IntSimplex (k i) l} {θ : Fin (l + 1) →o Fin (J.dim + 1)}
  {φ : ∀ i, Fin (k i + 1) →o Fin (J.len i + 1)}

/-- The inclusion of a box is smooth. -/
theorem isSmoothPictureAt_boxInclusion (β : Fin 1) {z : PicturePoint l}
    (hz : z ∈ boxInclusion J I θ) :
    IsSmoothPictureAt ((framedBox I).1.2 β) (boxInclusion J I θ) z := by
  obtain ⟨h0, hbox, htube, hz2⟩ := hz
  refine ⟨0, fun e => e.2.1, fun _ => ContinuousMap.const _ 1,
    Filter.Eventually.of_forall fun e => (contDiff_fst.comp contDiff_snd).contDiffAt,
    continuousAt_const, ?_, fun w hw hwz => ?_⟩
  · rw [PicturePoint.target, hz2] at htube
    filter_upwards [(continuous_boxPoint θ).continuousAt.eventually
      (J.isOpen_tubeSpace.mem_nhds htube)] with x hx hxI u
    obtain ⟨hx0, hxI⟩ := (mem_support_framedBox I β x).1 hxI
    constructor
    · exact fun hu => hu.2.2.2
    · rintro rfl
      exact ⟨hx0, hxI, hx, rfl⟩
  · obtain ⟨-, -, -, hw2⟩ := (mem_framedBox I β w).1 hw
    rw [hasFDerivAt_snd.fst.fderiv, frameValue, hw2, hz2]
    exact (Matrix.one_mulVec _).symm

/-- The inclusion of a box inside the cell is a picture. -/
theorem IsBoxInside.isPicture (h : IsBoxInside J I θ φ) (β : Fin 1) :
    IsPicture J θ I ((framedBox I).1.2 β) (boxInclusion J I θ) := by
  have hone : ∀ z ∈ boxInclusion J I θ, ∀ t, z.2.2 t = 1 := fun z hz t => by
    rw [hz.2.2.2]
    rfl
  have htarget : ∀ z ∈ boxInclusion J I θ, z.target θ = (z.1.2.1, ExtSimplex.map θ z.1.2.2) :=
    fun z hz => by rw [PicturePoint.target, hz.2.2.2]
  refine ⟨fun z hz => (mem_support_framedBox I β _).2 ⟨hz.1, hz.2.1⟩,
    fun z hz => isSmoothPictureAt_boxInclusion β hz, fun z hz => hz.2.2.1, fun z hz t _ => ?_,
    fun z hz => hone z hz 1, fun z hz w => ⟨w, ?_⟩, fun z hz h0 => ?_, fun z hz => ?_,
    fun z hz hcut => ?_, fun x hx hoff O hO hslab => ?_⟩
  · rw [hone z hz]
    simp
  · rw [hone z hz]
    simp
  · rw [hone z hz] at h0
    simp at h0
  · have := hz.2.2.1
    rw [htarget z hz] at this
    exact ⟨fun hc => this.2.1 (h.map_inSlab hc), fun hc => this.2.2 (h.map_inSlab hc)⟩
  · have key : ∀ w ∈ (framedBox I).1.2 β, z.2.2 0 *ᵥ frameValue w = w.1.2.2 := fun w hw => by
      rw [hone z hz, Matrix.one_mulVec, frameValue, ((mem_framedBox I β w).1 hw).2.2.2]
    rw [htarget z hz]
    refine ⟨h.map_inSlab hcut, fun w hw _ hw2 => by rw [key w hw, hw2], fun u => ?_⟩
    let w : FramedGraph l := ((z.1, 0, ![u 0, u 1, 0]), ⟨PUnit.unit, WithLp.toLp 2 ![u 0, u 1, 0]⟩)
    have hw : w ∈ (framedBox I).1.2 β := (mem_framedBox I β w).2 ⟨hz.1, hz.2.1, rfl, rfl⟩
    refine ⟨w, hw, rfl, rfl, ?_⟩
    rw [key w hw]
    exact ⟨rfl, rfl⟩
  · obtain ⟨hx0, hxI⟩ := (mem_support_framedBox I β x).1 hx
    have hbox := h.map_box hxI
    have hxO : ((x.2.1, ExtSimplex.map θ x.2.2) : SpacePoint J.dim) ∈ O := by
      refine hslab _ hbox ?_
      by_contra hc
      rw [not_or] at hc
      exact hoff (x, x.2.1, ContinuousMap.const _ 1) ⟨hx0, hxI, ⟨hbox, hc⟩, rfl⟩ rfl
    filter_upwards [(continuous_boxPoint θ).continuousAt.eventually (hO.mem_nhds hxO)]
      with x' hx' z hz hzx
    rw [htarget z hz, hzx]
    exact hx'

/-- A box inside a cell as a framed bordism with a picture to the cell. -/
def boxPicture (h : IsBoxInside J I θ φ) : PictureTuple J 1 k l :=
  ⟨(θ, framedBox I, fun _ => boxInclusion J I θ), h.isPicture⟩

/-- Restricting the parameters of the picture of a box restricts the box. -/
theorem boxPicture_spatial (h : IsBoxInside J I θ φ) (f : Fin (l' + 1) →o Fin (l + 1)) :
    (boxPicture h).spatial f = boxPicture (h.spatial f) := by
  refine PictureTuple.ext rfl (framedBox_spatial f I) (funext fun _ => Set.ext fun z => ?_)
  refine and_congr_right' (and_congr_right' (and_congr_left' ?_))
  rw [target_map]

/-- The part of the picture of a box over selected intervals is the picture of their box. -/
theorem boxPicture_reindex (h : IsBoxInside J I θ φ)
    (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) :
    (boxPicture h).reindex g = boxPicture (h.reindex g) :=
  PictureTuple.ext rfl (framedBox_reindex g I) (funext fun _ => Set.ext fun _ =>
    ⟨fun hz => ⟨hz.1.1, hz.2, hz.1.2.2⟩,
      fun hz => ⟨⟨hz.1, HigherBord.boxFamily_reindex_subset I g hz.2.1, hz.2.2⟩, hz.2.1⟩⟩)

/-- An operator of cells takes the picture of a box inside its source to the picture of the box
inside its target. -/
theorem boxPicture_push (h : IsBoxInside J I θ φ) (e : CellOperator J K) :
    (boxPicture h).push e.picture = boxPicture (h.comp e) := by
  have hpush : ∀ z ∈ boxInclusion J I θ, z.target θ ∈ e.tube.U →
      pushPoint e.picture θ z = z := fun z hz hzU => by
    refine Prod.ext rfl (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
    · exact Set.indicator_of_mem hzU _
    · change e.tube.U.indicator (1 : SpacePoint J.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)
        (z.target θ) t * z.2.2 t * rotationMatrix (1 : Matrix.rotationGroup 3)⁻¹ = z.2.2 t
      rw [Set.indicator_of_mem hzU, inv_one]
      exact (mul_one _).trans (one_mul _)
  refine PictureTuple.ext rfl (StableStrTuple.rotate_one _) (funext fun _ => Set.ext fun z => ?_)
  constructor
  · rintro ⟨z, ⟨hz, hzU⟩, rfl⟩
    have ht := target_pushPoint e.picture θ z
    change pushPoint e.picture θ z ∈ _
    rw [hpush z hz hzU] at ht ⊢
    exact ⟨hz.1, hz.2.1, ht ▸ e.tube.mapsTo _ hzU, hz.2.2.2⟩
  · intro hz
    have hbox : z.target θ ∈ boxFamily J.I := by
      rw [PicturePoint.target, hz.2.2.2]
      exact h.map_box hz.2.1
    have hzU : z.target θ ∈ e.tube.U := by
      refine ⟨hbox, ?_⟩
      have := hz.2.2.1
      rwa [PicturePoint.target, OrderHom.comp_coe, ExtSimplex.map_comp] at this
    have hzJ : z ∈ boxInclusion J I θ := ⟨hz.1, hz.2.1, e.tube.subset hzU, hz.2.2.2⟩
    exact ⟨z, ⟨hzJ, hzU⟩, hpush z hzJ hzU⟩

/-- If all intervals in one of the first two directions lie in one interval of the cell, then the
picture of the box is empty. -/
theorem boxPicture_eq_empty (h : IsBoxInside J I θ φ)
    (hφ : φ 0 0 = φ 0 (Fin.last _) ∨ φ 1 0 = φ 1 (Fin.last _)) :
    boxPicture h = PictureTuple.empty J θ (framedBox I) := by
  have key : ∀ i, φ i 0 = φ i (Fin.last _) → ∀ x ∈ boxFamily I,
      J.InSlab i (x.1, ExtSimplex.map θ x.2) := fun i hi x hx =>
    ⟨φ i 0, (h i 0 x.2).1.trans (hx i).1.le, (hx i).2.le.trans (hi ▸ (h i _ x.2).2)⟩
  refine PictureTuple.ext rfl rfl (funext fun _ => Set.eq_empty_of_forall_notMem fun z hz => ?_)
  have hz' := hz.2.2.1
  rw [PicturePoint.target, hz.2.2.2] at hz'
  exact hφ.elim (fun h0 => hz'.2.1 (key 0 h0 _ hz.2.1)) fun h1 => hz'.2.2 (key 1 h1 _ hz.2.1)

end Picture

end Supplements
