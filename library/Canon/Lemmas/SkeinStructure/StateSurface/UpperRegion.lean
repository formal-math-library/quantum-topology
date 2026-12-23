/-
The region above the projection plane, cut along an all-A state surface.
-/
import Canon.Knot.StateSurface
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.SkeinStructure.StateSurface.LiftHomeo
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# The upper region of a state surface

Above the projection plane a state surface has only the upper parts of its bands, fins over
disjoint boxes standing on the plane. The open upper half space less the surface is the union of
the set of points with nothing of the surface over them, which can be pushed up, and of two cells
for each box, under its fins. Each cell is contractible and meets the first set in a connected
set, so the union is simply connected.

## Main results

* `SkeinStructure.StateSurface.isSimplyConnected_pos_diff_bands`,
  `SkeinStructure.StateSurface.isSimplyConnected_neg_diff_bands`: the open upper, and lower, half
  space less finitely many bands over disjoint boxes is simply connected.
* `SkeinStructure.StateSurface.isSimplyConnected_setOf_pos_diff`: the open upper half space less
  an all-`A` state surface is simply connected.
* `SkeinStructure.StateSurface.isSimplyConnected_stereoInv_pos_diff`: the same in the sphere.
-/

noncomputable section

open Set Metric Diagram Diagram.PlaneDiagram
open scoped Manifold ContDiff Topology

namespace SkeinStructure.StateSurface

/-- Two homotopies that together contract a set make it simply connected. -/
theorem isSimplyConnected_of_continuousOn {X : Type*} [TopologicalSpace X] {S : Set X}
    {F G : ℝ × X → X} (hF : ContinuousOn F (Icc 0 1 ×ˢ S)) (hG : ContinuousOn G (Icc 0 1 ×ˢ S))
    (hFS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, F (t, x) ∈ S)
    (hGS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, G (t, x) ∈ S)
    (h0 : ∀ x ∈ S, F (0, x) = x) (h1 : ∀ x ∈ S, G (0, x) = F (1, x))
    {c : X} (hc : c ∈ S) (h2 : ∀ x ∈ S, G (1, x) = c) : IsSimplyConnected S := by
  have hF' : Continuous fun p : unitInterval × S => F (p.1, p.2) :=
    hF.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
  have hG' : Continuous fun p : unitInterval × S => G (p.1, p.2) :=
    hG.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
  have hm : Continuous fun x : S => F (1, x) :=
    hF.comp_continuous (by fun_prop) fun x => ⟨⟨zero_le_one, le_rfl⟩, x.2⟩
  let m : C(S, S) :=
    ⟨fun x => ⟨F (1, x), hFS 1 ⟨zero_le_one, le_rfl⟩ x x.2⟩, hm.subtype_mk _⟩
  have e1 : (ContinuousMap.id S).Homotopic m :=
    ⟨{ toFun := fun p => ⟨F (p.1, p.2), hFS p.1 p.1.2 p.2 p.2.2⟩
       continuous_toFun := hF'.subtype_mk _
       map_zero_left := fun x => Subtype.ext (by simpa using h0 x x.2)
       map_one_left := fun x => rfl }⟩
  have e2 : m.Homotopic (ContinuousMap.const S ⟨c, hc⟩) :=
    ⟨{ toFun := fun p => ⟨G (p.1, p.2), hGS p.1 p.1.2 p.2 p.2.2⟩
       continuous_toFun := hG'.subtype_mk _
       map_zero_left := fun x => Subtype.ext (by simpa [m] using h1 x x.2)
       map_one_left := fun x => Subtype.ext (by simpa using h2 x x.2) }⟩
  have : ContractibleSpace S :=
    (contractible_iff_id_nullhomotopic S).2 ⟨⟨c, hc⟩, e1.trans e2⟩
  exact SimplyConnectedSpace.ofContractible S

/-- An open simply connected set with finitely many disjoint open simply connected cells, each
meeting it in a path-connected set, is simply connected. -/
theorem isSimplyConnected_union_biUnion {X ι : Type*} [TopologicalSpace X] {A : Set X}
    {C : ι → Set X} (hA : IsOpen A) (hA1 : IsSimplyConnected A) (hC : ∀ i, IsOpen (C i))
    (hC1 : ∀ i, IsSimplyConnected (C i)) (hAC : ∀ i, IsPathConnected (A ∩ C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (s : Finset ι) :
    IsSimplyConnected (A ∪ ⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA1
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, union_comm (C i), ← union_assoc]
    refine isSimplyConnected_union (hA.union (isOpen_biUnion fun j _ => hC j)) (hC i) ih (hC1 i) ?_
    convert hAC i using 1
    rw [union_inter_distrib_right, union_eq_left]
    rintro x ⟨hx, hxi⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
    exact absurd hxi (disjoint_left.1 (hd (ne_of_mem_of_not_mem hj hi)) hxj)

/-- The vertical projection is continuous. -/
theorem continuous_vertProj : Continuous vertProj := by
  unfold vertProj
  fun_prop

/-- The vertical projection undoes a lift. -/
theorem vertProj_lift (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : vertProj (lift q t) = q := by
  ext k
  fin_cases k <;> simp [lift, vertProj]

/-- The point in space over the point of a box with slanted coordinates `(s, y)`, at a height. -/
def finPoint (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (p : (ℝ × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  lift (φ (p.1.1 + p.1.2, p.1.2)) p.2

/-- The height of the band over the slanted coordinates `(s, y)`, continued constantly in `y`
beyond the overcrossing arc. -/
def finHeight (a b : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - max 0 (-q.2) / q.1) * a q.1 + max 0 (-q.2) / q.1 * b (-q.1)

/-- The cell under a fin of a band, in slanted coordinates and height. -/
def finCell (a b : ℝ → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | 0 < p.1.1 ∧ p.1.1 < 1 ∧ -p.1.1 < p.1.2 ∧ p.1.2 < 1 - p.1.1 ∧ 0 < p.2 ∧
    p.2 < finHeight a b p.1}

section Cell

variable {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
  (hab : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < a s ∧ b s < 0)

/-- Where `0 ≤ y` the fin runs at the height of the overcrossing arc. -/
theorem finHeight_of_nonneg {q : ℝ × ℝ} (h : 0 ≤ q.2) : finHeight a b q = a q.1 := by
  simp [finHeight, max_eq_left (neg_nonpos.2 h)]

include hab in
/-- The height of a fin is monotone in `y`. -/
theorem finHeight_mono {s y y' : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (h : y ≤ y') :
    finHeight a b (s, y) ≤ finHeight a b (s, y') := by
  have h1 : max 0 (-y') / s ≤ max 0 (-y) / s :=
    div_le_div_of_nonneg_right (max_le_max le_rfl (neg_le_neg h)) hs0.le
  have ha' := (hab s ⟨by linarith, hs1⟩).1
  have hb' := (hab (-s) ⟨by linarith, by linarith⟩).2
  simp only [finHeight]
  nlinarith

include ha hb in
/-- The height of a fin is continuous where the slanted coordinate `s` is not zero. -/
theorem continuousOn_finHeight : ContinuousOn (finHeight a b) {q | q.1 ≠ 0} := by
  have hu : ContinuousOn (fun q : ℝ × ℝ => max 0 (-q.2) / q.1) {q | q.1 ≠ 0} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => hq
  exact ((continuousOn_const.sub hu).mul (by fun_prop : Continuous fun q : ℝ × ℝ =>
    a q.1).continuousOn).add (hu.mul (by fun_prop : Continuous fun q : ℝ × ℝ =>
    b (-q.1)).continuousOn)

include ha hb in
/-- The cell under a fin is open. -/
theorem isOpen_finCell : IsOpen (finCell a b) := by
  have hV : IsOpen {p : (ℝ × ℝ) × ℝ | 0 < p.1.1 ∧ p.1.1 < 1 ∧ -p.1.1 < p.1.2 ∧
      p.1.2 < 1 - p.1.1 ∧ 0 < p.2} := by
    refine (isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and
      ((isOpen_lt ?_ ?_).and (isOpen_lt ?_ ?_)))) <;> fun_prop
  have hc : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => finHeight a b p.1 - p.2)
      {p | 0 < p.1.1 ∧ p.1.1 < 1 ∧ -p.1.1 < p.1.2 ∧ p.1.2 < 1 - p.1.1 ∧ 0 < p.2} :=
    ((continuousOn_finHeight ha hb).comp continuous_fst.continuousOn
      fun p hp => hp.1.ne').sub continuous_snd.continuousOn
  convert hc.isOpen_inter_preimage hV isOpen_Ioi (t := Ioi 0) using 1
  ext p
  simp only [finCell, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]
  tauto

/-- The point to which the cell is contracted. -/
def cellCentre (a : ℝ → ℝ) : (ℝ × ℝ) × ℝ := ((1 / 2, 1 / 4), a (1 / 2) / 2)

include hab in
/-- The centre lies in the cell. -/
theorem cellCentre_mem : cellCentre a ∈ finCell a b := by
  have := (hab (1 / 2) ⟨by norm_num, by norm_num⟩).1
  refine ⟨by norm_num [cellCentre], by norm_num [cellCentre], by norm_num [cellCentre],
    by norm_num [cellCentre], by simp [cellCentre]; linarith, ?_⟩
  rw [finHeight_of_nonneg (by norm_num [cellCentre])]
  simp [cellCentre]
  linarith

/-- The first half of the contraction of a cell: out from under the fin. -/
def cellSlide (x : ℝ × ((ℝ × ℝ) × ℝ)) : (ℝ × ℝ) × ℝ :=
  ((x.2.1.1, (1 - x.1) * x.2.1.2 + x.1 * ((1 - x.2.1.1) / 2)), x.2.2)

/-- The second half of the contraction of a cell, outside the fin. -/
def cellShrink (a : ℝ → ℝ) (x : ℝ × ((ℝ × ℝ) × ℝ)) : (ℝ × ℝ) × ℝ :=
  (((1 - x.1) * x.2.1.1 + x.1 / 2, (1 - ((1 - x.1) * x.2.1.1 + x.1 / 2)) / 2),
    ((1 - x.1) * (x.2.2 / a x.2.1.1) + x.1 / 2) * a ((1 - x.1) * x.2.1.1 + x.1 / 2))

include hab in
/-- The first half of the contraction stays in the cell. -/
theorem cellSlide_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ finCell a b) : cellSlide (t, p) ∈ finCell a b := by
  obtain ⟨⟨s, y⟩, z⟩ := p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  simp only at h1 h2 h3 h4 h5 h6
  have e1 : -s < (1 - t) * y + t * ((1 - s) / 2) := by
    rcases le_total y ((1 - s) / 2) with h | h <;> nlinarith [ht.1, ht.2]
  have e2 : (1 - t) * y + t * ((1 - s) / 2) < 1 - s := by
    rcases le_total y ((1 - s) / 2) with h | h <;> nlinarith [ht.1, ht.2]
  refine ⟨h1, h2, e1, e2, h5, h6.trans_le ?_⟩
  rcases le_total y ((1 - s) / 2) with h | h
  · exact finHeight_mono hab h1 h2 (by nlinarith [ht.1, ht.2])
  · have hy : 0 ≤ y := by linarith
    have hy' : 0 ≤ (1 - t) * y + t * ((1 - s) / 2) := by nlinarith [ht.1, ht.2]
    simp only [cellSlide]
    rw [finHeight_of_nonneg (q := (s, (1 - t) * y + t * ((1 - s) / 2))) hy',
      finHeight_of_nonneg (q := (s, y)) hy]

include hab in
/-- A cell lies below the overcrossing arc. -/
theorem lt_of_mem_finCell {p : (ℝ × ℝ) × ℝ} (hp : p ∈ finCell a b) : p.2 < a p.1.1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  refine h6.trans_le ?_
  rw [← finHeight_of_nonneg (a := a) (b := b) (q := (p.1.1, max p.1.2 0)) (le_max_right _ _)]
  exact finHeight_mono hab h1 h2 (le_max_left _ _)

include hab in
/-- The second half of the contraction stays in the cell. -/
theorem cellShrink_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ finCell a b) : cellShrink a (t, p) ∈ finCell a b := by
  have hz := lt_of_mem_finCell hab hp
  obtain ⟨⟨s, y⟩, z⟩ := p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  simp only at h1 h2 h3 h4 h5 h6 hz
  have e1 : 0 < (1 - t) * s + t / 2 := by
    rcases eq_or_lt_of_le ht.1 with h | h <;> nlinarith [ht.2]
  have e2 : (1 - t) * s + t / 2 < 1 := by nlinarith [ht.1, ht.2]
  have ha' := (hab ((1 - t) * s + t / 2) ⟨by linarith, e2⟩).1
  have hr0 : 0 < z / a s := div_pos h5 (hab s ⟨by linarith, h2⟩).1
  have hr1 : z / a s < 1 := (div_lt_one (hab s ⟨by linarith, h2⟩).1).2 hz
  have l1 : 0 < (1 - t) * (z / a s) + t / 2 := by
    rcases eq_or_lt_of_le ht.1 with h | h <;> nlinarith [ht.2]
  have l2 : (1 - t) * (z / a s) + t / 2 < 1 := by nlinarith [ht.1, ht.2]
  refine ⟨e1, e2, by simp only [cellShrink]; linarith, by simp only [cellShrink]; linarith,
    mul_pos l1 ha', ?_⟩
  simp only [cellShrink]
  rw [finHeight_of_nonneg (by dsimp only; linarith)]
  exact mul_lt_of_lt_one_left ha' l2

include ha hab in
/-- The second half of the contraction is continuous on the cell. -/
theorem continuousOn_cellShrink : ContinuousOn (cellShrink a) (Icc 0 1 ×ˢ finCell a b) := by
  have hd : ContinuousOn (fun x : ℝ × ((ℝ × ℝ) × ℝ) => x.2.2 / a x.2.1.1)
      (Icc 0 1 ×ˢ finCell a b) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
      (hab _ ⟨by linarith [hx.2.1], hx.2.2.1⟩).1.ne'
  refine ContinuousOn.prodMk (by fun_prop) ?_
  exact (((continuous_const.sub continuous_fst).continuousOn.mul hd).add
    (by fun_prop : Continuous fun x : ℝ × ((ℝ × ℝ) × ℝ) => x.1 / 2).continuousOn).mul
    (by fun_prop : Continuous fun x : ℝ × ((ℝ × ℝ) × ℝ) =>
      a ((1 - x.1) * x.2.1.1 + x.1 / 2)).continuousOn

include ha hab in
/-- The cell under a fin is simply connected. -/
theorem isSimplyConnected_finCell : IsSimplyConnected (finCell a b) := by
  refine isSimplyConnected_of_continuousOn (F := cellSlide) (G := cellShrink a)
    (by unfold cellSlide; fun_prop) (continuousOn_cellShrink ha hab)
    (fun t ht x hx => cellSlide_mem hab ht hx) (fun t ht x hx => cellShrink_mem hab ht hx)
    (fun x _ => by simp [cellSlide]) (fun x hx => ?_) (cellCentre_mem hab) fun x _ => ?_
  · have : a x.1.1 ≠ 0 := (hab _ ⟨by linarith [hx.1], hx.2.1⟩).1.ne'
    simp [cellSlide, cellShrink, this]
  · simp [cellShrink, cellCentre]
    norm_num
    ring

include ha hab in
/-- The part of a cell with `0 < y` is path-connected. -/
theorem isPathConnected_finCell_pos :
    IsPathConnected (finCell a b ∩ {p | 0 < p.1.2}) := by
  refine (isSimplyConnected_of_continuousOn (F := cellSlide) (G := cellShrink a)
    (c := cellCentre a) (by unfold cellSlide; fun_prop)
    ((continuousOn_cellShrink ha hab).mono (prod_mono_right inter_subset_left))
    (fun t ht x hx => ⟨cellSlide_mem hab ht hx.1, ?_⟩)
    (fun t ht x hx => ⟨cellShrink_mem hab ht hx.1, ?_⟩)
    (fun x _ => by simp [cellSlide]) (fun x hx => ?_)
    ⟨cellCentre_mem hab, by norm_num [cellCentre]⟩ fun x _ => ?_).isPathConnected
  · have h1 : x.1.1 < 1 := hx.1.2.1
    have h2 : 0 < x.1.2 := hx.2
    simp only [cellSlide, mem_ofPred_eq]
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simpa using h2
    · nlinarith [ht.2]
  · have h1 := (cellShrink_mem hab ht hx.1).2.1
    simp only [cellShrink, mem_ofPred_eq] at h1 ⊢
    linarith
  · have : a x.1.1 ≠ 0 := (hab _ ⟨by linarith [hx.1.1], hx.1.2.1⟩).1.ne'
    simp [cellSlide, cellShrink, this]
  · simp [cellShrink, cellCentre]
    norm_num
    ring

end Cell

/-- The vertical unit vector. -/
def up : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- A multiple of the vertical unit vector adds its factor to the height. -/
theorem add_smul_up_two (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : (p + t • up) 2 = p 2 + t := by
  simp [up]

/-- The points of the upper half space with nothing of `K` over them. -/
def clearAbove (K : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 < p 2 ∧ ∀ t : ℝ, 0 ≤ t → p + t • up ∉ K}

/-- The points with nothing of a compact set over them form an open set. -/
theorem isOpen_clearAbove {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    IsOpen (clearAbove K) := by
  let g : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun x => x.1 - x.2 • up
  have hsh : IsClosed (g '' (K ×ˢ Ici 0)) := by
    have h1 : IsClosed ((fun t : ℝ => -(t • up)) '' Ici 0) := by
      simpa only [smul_neg] using (isClosedEmbedding_smul_left (c := -up) (by
        intro h
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
        simp [up] at this)).isClosedMap _ (isClosed_Ici (a := (0 : ℝ)))
    convert h1.add_left_of_isCompact hK using 1
    ext p
    simp only [g, mem_image, mem_prod, Prod.exists, mem_add, mem_Ici]
    constructor
    · rintro ⟨x, t, ⟨hx, ht⟩, rfl⟩
      exact ⟨x, hx, _, ⟨t, ht, rfl⟩, (sub_eq_add_neg _ _).symm⟩
    · rintro ⟨x, hx, _, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨x, t, ⟨hx, ht⟩, sub_eq_add_neg _ _⟩
  have hpos : IsOpen {p : EuclideanSpace ℝ (Fin 3) | 0 < p 2} :=
    isOpen_lt continuous_const (by fun_prop)
  convert hpos.inter hsh.isOpen_compl using 1
  ext p
  refine and_congr_right fun _ => ⟨?_, fun h t ht hpt => h ⟨(p + t • up, t), ⟨hpt, ht⟩, ?_⟩⟩
  · rintro h ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact h t ht (by simpa [g] using hx)
  · simp [g]

/-- The points with nothing of a compact set over them form a simply connected set. -/
theorem isSimplyConnected_clearAbove {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    IsSimplyConnected (clearAbove K) := by
  obtain ⟨B, hB⟩ := (hK.image (PiLp.continuous_apply 2 _ (2 : Fin 3))).bddAbove
  set H : ℝ := max B 0 + 1 with hH
  have high : ∀ p : EuclideanSpace ℝ (Fin 3), H ≤ p 2 → p ∈ clearAbove K := by
    intro p hp
    refine ⟨by linarith [le_max_right B 0], fun t ht hpt => ?_⟩
    have := hB ⟨_, hpt, rfl⟩
    simp only [add_smul_up_two] at this
    linarith [le_max_left B 0]
  refine isSimplyConnected_of_continuousOn
    (F := fun x : ℝ × EuclideanSpace ℝ (Fin 3) => x.2 + (x.1 * max (H - x.2 2) 0) • up)
    (G := fun x : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (1 - x.1) • (x.2 + max (H - x.2 2) 0 • up) + x.1 • (H • up))
    (c := H • up) (by fun_prop) (by fun_prop) (fun t ht p hp => ⟨?_, fun r hr hpr => ?_⟩)
    (fun t ht p _ => high _ ?_) (fun p _ => by simp) (fun p _ => by simp)
    (high _ (by simp [up])) (fun p _ => by simp)
  · rw [add_smul_up_two]
    nlinarith [hp.1, ht.1, le_max_right (H - p 2) 0]
  · rw [add_assoc, ← add_smul] at hpr
    exact hp.2 _ (by nlinarith [ht.1, le_max_right (H - p 2) 0]) hpr
  · have := le_max_left (H - p 2) 0
    simp [up]
    nlinarith [ht.1, ht.2]

section Box

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}

/-- A cell lies over the open square. -/
theorem mem_square_of_mem_finCell {p : (ℝ × ℝ) × ℝ} (hp : p ∈ finCell a b) :
    (p.1.1 + p.1.2, p.1.2) ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hp
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The open square lies in the square. -/
theorem Ioo_prod_subset_square : Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ square :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- The base of a band lies in the square. -/
theorem model_mem_square {s u : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    ((1 - u) * s, -(u * s)) ∈ square := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> nlinarith [hs.1, hs.2, hu.1, hu.2]

/-- The slanted coordinates and heights over the open square. -/
def boxDomain : Set ((ℝ × ℝ) × ℝ) :=
  (fun p => (p.1.1 + p.1.2, p.1.2)) ⁻¹' Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1

/-- The map from slanted coordinates and heights to space is continuous. -/
theorem continuous_finPoint (hφ : Continuous φ) : Continuous (finPoint φ) :=
  liftHomeo.continuous.comp ((hφ.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ =>
    (p.1.1 + p.1.2, p.1.2))).prodMk continuous_snd)

/-- A cell lies in the domain over the open square. -/
theorem finCell_subset_boxDomain : finCell a b ⊆ boxDomain := fun _ hp =>
  mem_square_of_mem_finCell hp

/-- A smooth map with non-zero Jacobian on the square takes open sets inside it to open sets. -/
theorem isOpen_image_box (hφ : ContDiff ℝ ∞ φ)
    (hdet : ∀ p ∈ square, planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1)) ≠ 0)
    {U : Set (ℝ × ℝ)} (hUV : U ⊆ Ioo (-1) 1 ×ˢ Ioo (-1) 1) (hU : IsOpen U) :
    IsOpen (φ '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  have hd := hdet w (Ioo_prod_subset_square (hUV hw))
  have hinj' : Function.Injective (fderiv ℝ φ w) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [e, map_add, map_smul, map_smul] at hv
    have c0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hv
    have c1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at c0 c1
    unfold planeDet at hd
    have m1 : v.1 * (fderiv ℝ φ w (1, 0) 0 * fderiv ℝ φ w (0, 1) 1 -
        fderiv ℝ φ w (1, 0) 1 * fderiv ℝ φ w (0, 1) 0) = 0 := by
      linear_combination fderiv ℝ φ w (0, 1) 1 * c0 - fderiv ℝ φ w (0, 1) 0 * c1
    have m2 : v.2 * (fderiv ℝ φ w (1, 0) 0 * fderiv ℝ φ w (0, 1) 1 -
        fderiv ℝ φ w (1, 0) 1 * fderiv ℝ φ w (0, 1) 0) = 0 := by
      linear_combination fderiv ℝ φ w (1, 0) 0 * c1 - fderiv ℝ φ w (1, 0) 1 * c0
    exact Prod.ext ((mul_eq_zero.1 m1).resolve_right hd)
      ((mul_eq_zero.1 m2).resolve_right hd)
  have hsurj : (fderiv ℝ φ w).range = ⊤ := LinearMap.range_eq_top.2
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj')
  rw [← (hφ.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hsurj]
  exact Filter.image_mem_map (hU.mem_nhds hw)

/-- A band is compact. -/
theorem isCompact_stateBand (hφ : Continuous φ) (ha : Continuous a) (hb : Continuous b) :
    IsCompact (band φ a b) := by
  have e : band φ a b = (fun q : ℝ × ℝ => lift (φ ((1 - q.2) * q.1, -(q.2 * q.1)))
      ((1 - q.2) * a q.1 + q.2 * b (-q.1))) '' (Icc (-1) 1 ×ˢ Icc 0 1) := by
    ext p
    exact ⟨fun ⟨s, hs, u, hu, e⟩ => ⟨(s, u), ⟨hs, hu⟩, e.symm⟩,
      fun ⟨⟨s, u⟩, ⟨hs, hu⟩, e⟩ => ⟨s, hs, u, hu, e.symm⟩⟩
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).image (liftHomeo.continuous.comp
    ((by fun_prop : Continuous fun q : ℝ × ℝ => φ ((1 - q.2) * q.1, -(q.2 * q.1))).prodMk
      (by fun_prop)))

/-- Over an open box, a smooth chart with non-zero Jacobian that is one-to-one on the square gives
an open embedding in slanted coordinates and height. -/
theorem isOpenEmbedding_finPoint (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ square)
    (hdet : ∀ p ∈ square, planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1)) ≠ 0) :
    Topology.IsOpenEmbedding (boxDomain.domRestrict (finPoint φ)) := by
  let V : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  let σ : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
    { toFun := fun p => ((p.1.1 + p.1.2, p.1.2), p.2)
      invFun := fun p => ((p.1.1 - p.1.2, p.1.2), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have h2 : Topology.IsOpenEmbedding (V.domRestrict φ) :=
    .of_continuous_injective_isOpenMap hφ.continuous.continuousOn.domRestrict
      (fun x y h => Subtype.ext (hinj (Ioo_prod_subset_square x.2) (Ioo_prod_subset_square y.2) h))
      fun U hU => by
        have e : V.domRestrict φ '' U = φ '' (Subtype.val '' U) := by rw [image_image]; rfl
        rw [e]
        exact isOpen_image_box hφ hdet (Subtype.coe_image_subset V U) (hV.isOpenMap_subtype_val U hU)
  refine .of_continuous_injective_isOpenMap
    (continuous_finPoint hφ.continuous).continuousOn.domRestrict ?_ ?_
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have h' := liftHomeo.injective (a₁ := (φ _, p.2)) (a₂ := (φ _, q.2)) h
    rw [Prod.mk.injEq] at h'
    have := hinj (Ioo_prod_subset_square hp) (Ioo_prod_subset_square hq) h'.1
    rw [Prod.mk.injEq] at this
    exact Subtype.ext (Prod.ext (Prod.ext (by linarith [this.1, this.2]) this.2) h'.2)
  · intro U hU
    have hS : IsOpen boxDomain := hV.preimage (by fun_prop)
    have h3 := (liftHomeo.isOpenMap.comp
      (h2.isOpenMap.prodMap (IsOpenMap.id (X := ℝ))))
    let j : boxDomain → V × ℝ :=
      fun p => (⟨_, p.2⟩, p.1.2)
    have hj : IsOpenMap j := by
      refine fun W hW => ?_
      have e : j '' W = (Prod.map Subtype.val id) ⁻¹' (σ '' (Subtype.val '' W)) := by
        ext ⟨⟨q, hq⟩, z⟩
        constructor
        · rintro ⟨p, hp, hpe⟩
          rw [← hpe]
          exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, hpe⟩
          refine ⟨p, hp, ?_⟩
          simp only [σ, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Prod.map_apply, id,
            Prod.mk.injEq] at hpe
          exact Prod.ext (Subtype.ext hpe.1) hpe.2
      rw [e]
      exact (σ.isOpenMap _ (hS.isOpenMap_subtype_val W hW)).preimage (by fun_prop)
    have e : boxDomain.domRestrict (finPoint φ) '' U =
        (⇑liftHomeo ∘ Prod.map (V.domRestrict φ) id) '' (j '' U) := by
      rw [image_image]; rfl
    rw [e]
    exact h3 _ (hj U hU)

/-- The cell under a fin is open in space. -/
theorem isOpen_image_finCell (ha : Continuous a) (hb : Continuous b) (hφ : ContDiff ℝ ∞ φ)
    (hinj : InjOn φ square)
    (hdet : ∀ p ∈ square, planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1)) ≠ 0) :
    IsOpen (finPoint φ '' finCell a b) := by
  have h := (isOpenEmbedding_finPoint hφ hinj hdet).isOpenMap _
    ((isOpen_finCell ha hb).preimage continuous_subtype_val)
  rw [← inter_eq_right.2 (finCell_subset_boxDomain (a := a) (b := b)),
    ← Subtype.image_preimage_coe, image_image]
  exact h

/-- The cell under a fin is simply connected in space. -/
theorem isSimplyConnected_image_finCell (ha : Continuous a)
    (hab : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < a s ∧ b s < 0) (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ square)
    (hdet : ∀ p ∈ square, planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1)) ≠ 0) :
    IsSimplyConnected (finPoint φ '' finCell a b) := by
  have h1 := isSimplyConnected_finCell ha hab
  rw [← inter_eq_right.2 (finCell_subset_boxDomain (a := a) (b := b)),
    ← Subtype.image_preimage_coe, Topology.IsEmbedding.subtypeVal.isSimplyConnected_image] at h1
  rw [← inter_eq_right.2 (finCell_subset_boxDomain (a := a) (b := b)),
    ← Subtype.image_preimage_coe, image_image]
  exact (isOpenEmbedding_finPoint hφ hinj hdet).isEmbedding.isSimplyConnected_image.2 h1

/-- The part of a cell with `0 < y` is path-connected in space. -/
theorem isPathConnected_image_finCell_pos (ha : Continuous a)
    (hab : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < a s ∧ b s < 0) (hφ : Continuous φ) :
    IsPathConnected (finPoint φ '' (finCell a b ∩ {p | 0 < p.1.2})) :=
  (isPathConnected_finCell_pos ha hab).image (continuous_finPoint hφ)

/-- A point of the band under which there is a point of the open upper half space is, in slanted
coordinates, on one of the two fins. -/
theorem exists_coords_of_mem_band (h1 : a (-1) = 0) (h2 : a 1 = 0) (h3 : b (-1) = 0) (h4 : b 1 = 0)
    (hab : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < a s ∧ b s < 0) {q : EuclideanSpace ℝ (Fin 2)} {z h : ℝ}
    (hz : 0 < z) (hzh : z < h) (hh : lift q h ∈ band φ a b) (hzb : lift q z ∉ band φ a b) :
    ∃ s u, s ∈ Ioo (-1 : ℝ) 1 ∧ s ≠ 0 ∧ 0 ≤ u ∧ u < 1 ∧ q = φ ((1 - u) * s, -(u * s)) ∧
      h = (1 - u) * a s + u * b (-s) := by
  obtain ⟨s, hs, u, hu, e⟩ := hh
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (liftHomeo.injective (a₁ := (q, h)) (a₂ := (φ _, _)) e)
  dsimp only at e1 e2
  have hlo : -1 < s := by
    refine lt_of_le_of_ne hs.1 fun hc => ?_
    subst hc
    rw [h1, neg_neg, h4] at e2
    linarith
  have hhi : s < 1 := by
    refine lt_of_le_of_ne hs.2 fun hc => ?_
    subst hc
    rw [h2, h3] at e2
    linarith
  obtain ⟨ha', -⟩ := hab s ⟨hlo, hhi⟩
  have hb' := (hab (-s) ⟨by linarith, by linarith⟩).2
  refine ⟨s, u, ⟨hlo, hhi⟩, ?_, hu.1, lt_of_le_of_ne hu.2 fun hc => ?_, e1, e2⟩
  · rintro rfl
    rw [neg_zero] at hb' e2
    refine hzb ⟨0, ⟨by norm_num, by norm_num⟩, (a 0 - z) / (a 0 - b 0), ?_, ?_⟩
    · have hle : h ≤ a 0 := by nlinarith [hu.1, hu.2]
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · have : a 0 - b 0 ≠ 0 := by linarith
      rw [e1, neg_zero]
      congr 1
      · simp
      · field_simp
        ring
  · subst hc
    rw [sub_self, zero_mul, zero_add, one_mul] at e2
    linarith

/-- In a cell, the band lies over the points with `y ≤ 0`, and at their heights. -/
theorem band_over_finCell (hinj : InjOn φ square) {p : (ℝ × ℝ) × ℝ} (hp : p ∈ finCell a b)
    {h : ℝ} (hh : lift (φ (p.1.1 + p.1.2, p.1.2)) h ∈ band φ a b) :
    p.1.2 ≤ 0 ∧ h = finHeight a b p.1 := by
  obtain ⟨s, hs, u, hu, e⟩ := hh
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (liftHomeo.injective (a₁ := (φ _, h)) (a₂ := (φ _, _)) e)
  dsimp only at e1 e2
  have hw : (((1 - u) * s, -(u * s)) : ℝ × ℝ) ∈ square := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> nlinarith [hs.1, hs.2, hu.1, hu.2]
  have e3 := hinj (Ioo_prod_subset_square (mem_square_of_mem_finCell hp)) hw e1
  rw [Prod.mk.injEq] at e3
  obtain rfl : p.1.1 = s := by linarith [e3.1, e3.2]
  have hy : p.1.2 ≤ 0 := by nlinarith [hp.1, hu.1, e3.2]
  refine ⟨hy, e2.trans ?_⟩
  have : max 0 (-p.1.2) / p.1.1 = u := by
    rw [max_eq_right (by linarith), e3.2, neg_neg, mul_div_assoc, div_self hp.1.ne', mul_one]
  rw [finHeight, this]

/-- Under a point of the cell with `y ≤ 0` there is the band, higher up. -/
theorem lift_finHeight_mem_band {p : (ℝ × ℝ) × ℝ} (hp : p ∈ finCell a b) (hy : p.1.2 ≤ 0) :
    lift (φ (p.1.1 + p.1.2, p.1.2)) (finHeight a b p.1) ∈ band φ a b := by
  obtain ⟨h1, h2, h3, -⟩ := hp
  refine ⟨p.1.1, ⟨by linarith, h2.le⟩, -p.1.2 / p.1.1,
    ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith)⟩, ?_⟩
  have hmul : -p.1.2 / p.1.1 * p.1.1 = -p.1.2 := div_mul_cancel₀ _ h1.ne'
  rw [finHeight, max_eq_right (neg_nonneg.2 hy)]
  congr 3
  · linear_combination hmul
  · linear_combination hmul

/-- Turning a box by a half turn keeps its band. -/
theorem band_neg (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ → ℝ) :
    band (fun w => φ (-w)) (fun s => a (-s)) (fun s => b (-s)) = band φ a b := by
  have key : ∀ (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ → ℝ),
      band φ a b ⊆ band (fun w => φ (-w)) (fun s => a (-s)) (fun s => b (-s)) := by
    rintro φ a b _ ⟨s, hs, u, hu, rfl⟩
    refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, u, hu, ?_⟩
    simp
  refine (key φ a b).antisymm' ?_
  simpa using key (fun w => φ (-w)) (fun s => a (-s)) fun s => b (-s)

/-- The square is symmetric about the origin. -/
theorem neg_mem_square {w : ℝ × ℝ} (hw : w ∈ square) : -w ∈ square :=
  ⟨⟨neg_le_neg hw.1.2, neg_le.2 hw.1.1⟩, neg_le_neg hw.2.2, neg_le.2 hw.2.1⟩

/-- Turning a box by a half turn keeps its image. -/
theorem image_neg_square (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) :
    (fun w => φ (-w)) '' square = φ '' square := by
  refine subset_antisymm ?_ ?_ <;> rintro _ ⟨w, hw, rfl⟩
  · exact ⟨-w, neg_mem_square hw, rfl⟩
  · exact ⟨-w, neg_mem_square hw, by simp⟩

/-- Turning a box by a half turn keeps its Jacobian determinant. -/
theorem planeDet_fderiv_neg (hφ : ContDiff ℝ ∞ φ) (w : ℝ × ℝ) :
    planeDet (fderiv ℝ (fun w => φ (-w)) w (1, 0)) (fderiv ℝ (fun w => φ (-w)) w (0, 1)) =
      planeDet (fderiv ℝ φ (-w) (1, 0)) (fderiv ℝ φ (-w) (0, 1)) := by
  have h := ((hφ.differentiable (by simp)) (-w)).hasFDerivAt.comp w (hasFDerivAt_id w).neg
  have e : fderiv ℝ (fun w => φ (-w)) w =
      (fderiv ℝ φ (-w)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) := h.fderiv
  rw [e]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, planeDet, PiLp.neg_apply]
  ring

end Box

/-- A box of a band: a smooth chart of the square, one-to-one with non-zero Jacobian, and two
height functions, positive and negative inside and zero at the ends. -/
structure IsFinBox (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  injOn : InjOn φ square
  det_ne_zero : ∀ p ∈ square, planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1)) ≠ 0
  continuous_over : Continuous a
  continuous_under : Continuous b
  over_neg_one : a (-1) = 0
  over_one : a 1 = 0
  under_neg_one : b (-1) = 0
  under_one : b 1 = 0
  signs : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < a s ∧ b s < 0

namespace IsFinBox

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}

/-- A box turned by a half turn is a box. -/
theorem neg (h : IsFinBox φ a b) :
    IsFinBox (fun w => φ (-w)) (fun s => a (-s)) (fun s => b (-s)) where
  contDiff := h.contDiff.comp contDiff_neg
  injOn p hp q hq e := neg_injective (h.injOn (neg_mem_square hp) (neg_mem_square hq) e)
  det_ne_zero p hp := by
    rw [planeDet_fderiv_neg h.contDiff]
    exact h.det_ne_zero _ (neg_mem_square hp)
  continuous_over := h.continuous_over.comp continuous_neg
  continuous_under := h.continuous_under.comp continuous_neg
  over_neg_one := by simp [h.over_one]
  over_one := h.over_neg_one
  under_neg_one := by simp [h.under_one]
  under_one := h.under_neg_one
  signs s hs := h.signs (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- The square is symmetric in the two coordinates. -/
theorem swap_mem_square {w : ℝ × ℝ} (hw : w ∈ square) : w.swap ∈ square := ⟨hw.2, hw.1⟩

/-- A box seen from below is a box: the branches change places. -/
theorem mirror (h : IsFinBox φ a b) :
    IsFinBox (fun w => φ w.swap) (fun s => -b s) (fun s => -a s) where
  contDiff := h.contDiff.comp (contDiff_snd.prodMk contDiff_fst)
  injOn p hp q hq e := Prod.swap_injective (h.injOn (swap_mem_square hp) (swap_mem_square hq) e)
  det_ne_zero p hp := by
    have hd := ((h.contDiff.differentiable (by simp)) p.swap).hasFDerivAt.comp p
      ((hasFDerivAt_snd (p := p)).prodMk (hasFDerivAt_fst (p := p)))
    have e : fderiv ℝ (fun w : ℝ × ℝ => φ w.swap) p = (fderiv ℝ φ p.swap).comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) := hd.fderiv
    rw [e]
    intro hc
    refine h.det_ne_zero _ (swap_mem_square hp) ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', planeDet] at hc ⊢
    linarith
  continuous_over := h.continuous_under.neg
  continuous_under := h.continuous_over.neg
  over_neg_one := by simp [h.under_neg_one]
  over_one := by simp [h.under_one]
  under_neg_one := by simp [h.over_neg_one]
  under_one := by simp [h.over_one]
  signs s hs := ⟨neg_pos.2 (h.signs s hs).2, neg_neg_iff_pos.2 (h.signs s hs).1⟩

/-- The band of a box is compact. -/
theorem isCompact_band (h : IsFinBox φ a b) : IsCompact (band φ a b) :=
  isCompact_stateBand h.contDiff.continuous h.continuous_over h.continuous_under

end IsFinBox

/-- The reflection of space in the projection plane. -/
def mirrorHomeo : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  liftHomeo.symm.trans (((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).trans liftHomeo)

/-- The reflection negates the height of a lifted point. -/
theorem mirrorHomeo_lift (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    mirrorHomeo (lift q z) = lift q (-z) := by
  have : liftHomeo.symm (lift q z) = (q, z) := liftHomeo.left_inv (q, z)
  simp only [mirrorHomeo, Homeomorph.trans_apply, this]
  rfl

/-- The reflection negates heights. -/
theorem mirrorHomeo_two (p : EuclideanSpace ℝ (Fin 3)) : mirrorHomeo p 2 = -p 2 := by
  simp [mirrorHomeo, liftHomeo, lift]

/-- The reflection of a band is the band of the box seen from below. -/
theorem image_mirrorHomeo_band (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ → ℝ) :
    mirrorHomeo '' band φ a b = band (fun w => φ w.swap) (fun s => -b s) (fun s => -a s) := by
  ext p
  constructor
  · rintro ⟨_, ⟨s, hs, u, hu, rfl⟩, rfl⟩
    refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, 1 - u,
      ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
    rw [mirrorHomeo_lift]
    congr 1
    · simp only [Prod.swap_prod_mk]; congr 1; ext <;> simp
    · simp only [neg_neg]; ring
  · rintro ⟨s, hs, u, hu, rfl⟩
    refine ⟨lift (φ (u * -s, (1 - u) * s)) ((1 - (1 - u)) * a (-s) + (1 - u) * b s),
      ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, 1 - u,
        ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩, ?_⟩
    · congr 1
      · congr 1; ext <;> simp
      · simp only [neg_neg]
    · rw [mirrorHomeo_lift]
      congr 1
      · simp only [Prod.swap_prod_mk]; congr 1; ext <;> simp
      · ring

/-- The open upper half space less finitely many bands over disjoint boxes is simply connected. -/
theorem isSimplyConnected_pos_diff_bands {ι : Type*} [Finite ι]
    {φ : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ι → ℝ → ℝ}
    (hbox : ∀ i, IsFinBox (φ i) (a i) (b i))
    (hdisj : Pairwise fun i j => Disjoint (φ i '' square) (φ j '' square)) :
    IsSimplyConnected
      ({q : EuclideanSpace ℝ (Fin 3) | 0 < q 2} \ ⋃ i, band (φ i) (a i) (b i)) := by
  have := Fintype.ofFinite ι
  set K : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i, band (φ i) (a i) (b i) with hK
  have hKc : IsCompact K := isCompact_iUnion fun i => (hbox i).isCompact_band
  -- the two charts of each box
  let ψ : ι × Bool → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun i => bif i.2 then fun w => φ i.1 (-w) else φ i.1
  let α : ι × Bool → ℝ → ℝ := fun i => bif i.2 then fun s => a i.1 (-s) else a i.1
  let β : ι × Bool → ℝ → ℝ := fun i => bif i.2 then fun s => b i.1 (-s) else b i.1
  have hband : ∀ i, band (ψ i) (α i) (β i) = band (φ i.1) (a i.1) (b i.1) := by
    rintro ⟨x, _ | _⟩
    · rfl
    · exact band_neg _ _ _
  have himg : ∀ i, ψ i '' square = φ i.1 '' square := by
    rintro ⟨x, _ | _⟩
    · rfl
    · exact image_neg_square _
  have hψ : ∀ i, IsFinBox (ψ i) (α i) (β i) := by
    rintro ⟨x, _ | _⟩
    · exact hbox x
    · exact (hbox x).neg
  let C : ι × Bool → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun i => finPoint (ψ i) '' finCell (α i) (β i)
  -- what of the surface lies over a point of a cell
  have hover : ∀ i, ∀ p ∈ finCell (α i) (β i), ∀ h : ℝ,
      lift (ψ i (p.1.1 + p.1.2, p.1.2)) h ∈ K → p.1.2 ≤ 0 ∧ h = finHeight (α i) (β i) p.1 := by
    intro i p hp h hh
    obtain ⟨y, hy⟩ := mem_iUnion.1 hh
    have hsq : ψ i (p.1.1 + p.1.2, p.1.2) ∈ ψ i '' square :=
      mem_image_of_mem _ (Ioo_prod_subset_square (mem_square_of_mem_finCell hp))
    obtain rfl : i.1 = y := by
      by_contra hne
      refine disjoint_left.1 (hdisj hne) (himg i ▸ hsq) ?_
      obtain ⟨s, hs, u, hu, e⟩ := hy
      have e1 : ψ i (p.1.1 + p.1.2, p.1.2) = φ y ((1 - u) * s, -(u * s)) :=
        (Prod.ext_iff.1 (liftHomeo.injective (a₁ := (ψ i _, h)) (a₂ := (φ y _, _)) e)).1
      rw [e1]
      refine mem_image_of_mem _ ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;>
        nlinarith [hs.1, hs.2, hu.1, hu.2]
    exact band_over_finCell (hψ i).injOn hp (hband i ▸ hy)
  have hnot : ∀ i, ∀ p ∈ finCell (α i) (β i), finPoint (ψ i) p ∉ K := fun i p hp hh =>
    hp.2.2.2.2.2.ne (hover i p hp p.2 hh).2
  -- the cells meet the clear part in their parts with `0 < y`
  have hAC : ∀ i, clearAbove K ∩ C i =
      finPoint (ψ i) '' (finCell (α i) (β i) ∩ {p | 0 < p.1.2}) := by
    intro i
    have hl : ∀ (p : (ℝ × ℝ) × ℝ) (t : ℝ), finPoint (ψ i) p + t • up =
        lift (ψ i (p.1.1 + p.1.2, p.1.2)) (p.2 + t) := by
      intro p t
      ext k; fin_cases k <;> simp [finPoint, lift, up]
    ext x
    constructor
    · rintro ⟨hA, p, hp, rfl⟩
      refine ⟨p, ⟨hp, show 0 < p.1.2 from not_le.1 fun hy => ?_⟩, rfl⟩
      refine hA.2 (finHeight (α i) (β i) p.1 - p.2) (by linarith [hp.2.2.2.2.2]) ?_
      rw [hl, add_sub_cancel]
      exact mem_iUnion.2 ⟨i.1, hband i ▸ lift_finHeight_mem_band hp hy⟩
    · rintro ⟨p, ⟨hp, hy⟩, rfl⟩
      refine ⟨⟨by simpa [finPoint, lift] using hp.2.2.2.2.1, fun t ht hh => ?_⟩, p, hp, rfl⟩
      rw [hl] at hh
      exact not_le.2 hy (hover i p hp _ hh).1
  -- the cells are disjoint
  have hCd : Pairwise fun i j => Disjoint (C i) (C j) := by
    rintro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e1 : ψ j (q.1.1 + q.1.2, q.1.2) = ψ i (p.1.1 + p.1.2, p.1.2) :=
      (Prod.ext_iff.1 (liftHomeo.injective (a₁ := (ψ j _, q.2)) (a₂ := (ψ i _, p.2)) e)).1
    have hp' := Ioo_prod_subset_square (mem_square_of_mem_finCell hp)
    have hq' := Ioo_prod_subset_square (mem_square_of_mem_finCell hq)
    obtain ⟨x, c⟩ := i
    obtain ⟨y, d⟩ := j
    obtain rfl : x = y := by
      by_contra hne
      refine disjoint_left.1 (hdisj hne) (himg (x, c) ▸ mem_image_of_mem _ hp') ?_
      rw [← e1]
      exact himg (y, d) ▸ mem_image_of_mem _ hq'
    have hi := (hbox x).injOn
    have hp1 := hp.2.2.1
    have hq1 := hq.2.2.1
    cases c <;> cases d
    · exact hij rfl
    · have h' := (Prod.ext_iff.1 (hi (neg_mem_square hq') hp' e1)).1
      simp only [Prod.fst_neg] at h'
      linarith
    · have h' := (Prod.ext_iff.1 (hi hq' (neg_mem_square hp') e1)).1
      simp only [Prod.fst_neg] at h'
      linarith
    · exact hij rfl
  convert isSimplyConnected_union_biUnion (isOpen_clearAbove hKc)
    (isSimplyConnected_clearAbove hKc)
    (fun i => isOpen_image_finCell (hψ i).continuous_over (hψ i).continuous_under
      (hψ i).contDiff (hψ i).injOn (hψ i).det_ne_zero)
    (fun i => isSimplyConnected_image_finCell (hψ i).continuous_over (hψ i).signs
      (hψ i).contDiff (hψ i).injOn (hψ i).det_ne_zero)
    (fun i => (hAC i).symm ▸ isPathConnected_image_finCell_pos (hψ i).continuous_over (hψ i).signs
      (hψ i).contDiff.continuous)
    hCd Finset.univ using 1
  ext p
  simp only [mem_sdiff, mem_ofPred_eq, mem_union, Finset.mem_univ, iUnion_true, mem_iUnion]
  constructor
  · rintro ⟨hp, hpF⟩
    have hpK : p ∉ K := hpF
    by_cases hA : ∀ t : ℝ, 0 ≤ t → p + t • up ∉ K
    · exact Or.inl ⟨hp, hA⟩
    simp only [not_forall, not_not] at hA
    obtain ⟨t, ht, hpt⟩ := hA
    obtain ⟨x, hx⟩ := mem_iUnion.1 hpt
    have ht0 : 0 < t := lt_of_le_of_ne ht fun h => hpK (by rw [← h] at hpt; simpa using hpt)
    have e0 : p + t • up = lift (vertProj p) (p 2 + t) := by
      ext k; fin_cases k <;> simp [lift, vertProj, up]
    have e1 : lift (vertProj p) (p 2) = p := by
      ext k; fin_cases k <;> simp [lift, vertProj]
    rw [e0] at hx
    obtain ⟨-, -, -, -, -, c1, c2, c3, c4, hab⟩ := hbox x
    obtain ⟨s, u, hs, hs0, hu0, hu1, eq, eh⟩ := exists_coords_of_mem_band c1 c2 c3 c4 hab hp
      (show p 2 < p 2 + t by linarith) hx
      (fun hh => hpK (mem_iUnion.2 ⟨x, e1 ▸ hh⟩))
    refine Or.inr ?_
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · refine ⟨(x, true), ((-s, u * s), p 2), ⟨by linarith, by linarith [hs.1], ?_, ?_, hp, ?_⟩, ?_⟩
      · show - -s < u * s
        nlinarith
      · show u * s < 1 - -s
        nlinarith [hs.1]
      · have : max 0 (-(u * s)) / -s = u := by
          rw [max_eq_right (by nlinarith)]
          field_simp
        show p 2 < finHeight (fun r => a x (-r)) (fun r => b x (-r)) (-s, u * s)
        rw [finHeight, this]
        simp only [neg_neg]
        linarith
      · have e2 : -((-s + u * s, u * s) : ℝ × ℝ) = ((1 - u) * s, -(u * s)) := by
          ext <;> simp
          ring
        show lift (φ x (-(-s + u * s, u * s))) (p 2) = p
        rw [e2, ← eq, e1]
    · refine ⟨(x, false), ((s, -(u * s)), p 2), ⟨hpos, hs.2, ?_, ?_, hp, ?_⟩, ?_⟩
      · show -s < -(u * s)
        nlinarith
      · show -(u * s) < 1 - s
        nlinarith [hs.2]
      · have : max 0 (u * s) / s = u := by
          rw [max_eq_right (by positivity), mul_div_assoc, div_self hpos.ne', mul_one]
        show p 2 < finHeight (a x) (b x) (s, -(u * s))
        rw [finHeight, neg_neg, this]
        linarith
      · show lift (φ x (s + -(u * s), -(u * s))) (p 2) = p
        rw [show s + -(u * s) = (1 - u) * s by ring, ← eq, e1]
  · rintro (hA | ⟨i, q, hq, rfl⟩)
    · exact ⟨hA.1, fun h => hA.2 0 le_rfl (by simpa using h)⟩
    · have hz : 0 < finPoint (ψ i) q 2 := by simpa [finPoint, lift] using hq.2.2.2.2.1
      exact ⟨hz, fun h => hnot i q hq h⟩

/-- The open lower half space less finitely many bands over disjoint boxes is simply connected. -/
theorem isSimplyConnected_neg_diff_bands {ι : Type*} [Finite ι]
    {φ : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ι → ℝ → ℝ}
    (hbox : ∀ i, IsFinBox (φ i) (a i) (b i))
    (hdisj : Pairwise fun i j => Disjoint (φ i '' square) (φ j '' square)) :
    IsSimplyConnected
      ({q : EuclideanSpace ℝ (Fin 3) | q 2 < 0} \ ⋃ i, band (φ i) (a i) (b i)) := by
  have hsq : ∀ i, (fun w => φ i w.swap) '' square = φ i '' square := fun i => by
    refine subset_antisymm ?_ ?_ <;> rintro _ ⟨w, hw, rfl⟩
    · exact ⟨w.swap, IsFinBox.swap_mem_square hw, rfl⟩
    · exact ⟨w.swap, IsFinBox.swap_mem_square hw, by simp⟩
  have h := isSimplyConnected_pos_diff_bands (fun i => (hbox i).mirror)
    (by simpa only [hsq] using hdisj)
  rw [← mirrorHomeo.isSimplyConnected_image, image_sdiff mirrorHomeo.injective, image_iUnion]
  simp only [image_mirrorHomeo_band]
  convert h using 2
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have : q 2 < 0 := hq
    show 0 < mirrorHomeo q 2
    rw [mirrorHomeo_two]
    linarith
  · intro hp
    refine ⟨mirrorHomeo.symm p, ?_, mirrorHomeo.apply_symm_apply p⟩
    have := mirrorHomeo_two (mirrorHomeo.symm p)
    rw [mirrorHomeo.apply_symm_apply] at this
    have hp' : 0 < p 2 := hp
    show mirrorHomeo.symm p 2 < 0
    linarith

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The open upper half space less an all-`A` state surface is simply connected. -/
theorem isSimplyConnected_setOf_pos_diff (h : D.IsAllAStateSurface L F) :
    IsSimplyConnected ({q : EuclideanSpace ℝ (Fin 3) | 0 < q 2} \ F) := by
  obtain ⟨-, φ, a, b, hbox, hdisj, -, m, Δ, -, -, -, hpl, -, -, rfl⟩ := h
  have : Finite D.crossings := D.finite_crossings.to_subtype
  convert isSimplyConnected_pos_diff_bands (φ := φ) (a := a) (b := b) (fun x => ?_) hdisj using 1
  · ext p
    refine and_congr_right fun hp => not_congr ⟨fun h => h.resolve_left fun hd => ?_, Or.inr⟩
    have hp' : 0 < p 2 := hp
    obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hd
    linarith [(hpl j z).1]
  · obtain ⟨-, hc, hi, hd, ha, hb, h1, h2, h3, h4, hab, -⟩ := hbox x
    exact ⟨hc, hi, fun p hp => (hd p hp).ne', ha, hb, h1, h2, h3, h4, hab⟩

/-- The part of the sphere above the projection plane, less an all-`A` state surface, is simply
connected. -/
theorem isSimplyConnected_stereoInv_pos_diff (h : D.IsAllAStateSurface L F) :
    IsSimplyConnected (Knot.stereoInv '' {q : EuclideanSpace ℝ (Fin 3) | 0 < q 2} \
      Knot.stereoInv '' F) := by
  rw [← image_sdiff Knot.stereoInv_injective]
  exact Knot.isOpenEmbedding_stereoInv.isEmbedding.isSimplyConnected_image.2
    (isSimplyConnected_setOf_pos_diff h)

end SkeinStructure.StateSurface
