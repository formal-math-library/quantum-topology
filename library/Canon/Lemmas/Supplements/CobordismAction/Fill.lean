import Canon.Lemmas.Supplements.CobordismAction.FillPicture
import Canon.Lemmas.Supplements.CobordismAction.FillTuple
import Canon.Lemmas.Supplements.CobordismAction.GapDatum
import Canon.Lemmas.Supplements.CobordismAction.PictureFunctor

/-!
# Filling strands and beads, with a picture

The bordisms of the singularity datum of a standard cell are framed three-manifolds with strands in
the gaps of the cell and beads on them.  When the strands and beads are filled, the discs and balls
have a picture to the cell, from which the strands and beads can be found again.

## Main definitions

* `Supplements.fillPicture`: the picture on a filled manifold.
* `Supplements.fillStrands len`: the map of `Γ`-objects from the bordisms with strands and beads
  to the framed bordisms with a picture.
-/

open CategoryTheory CobordismSingularities Function HigherBord HigherFusion Real
open scoped Topology

noncomputable section

namespace Supplements

variable {l m : ℕ} {len K : Fin 3 → ℕ}

/-- The picture on the manifold with the strands `G₂` and the beads `G₃` after filling. -/
def fillPicture (G₂ : Set (StratumGraph 3 2 (GapStrand len) l))
    (G₃ : Set (StratumGraph 3 3 (GapBead len) l)) : Set (PicturePoint l) :=
  levelPicture ![1, 2, 3, 4] capEquation capTube capPlace (fun _ => capScale) G₂ ∪
    {z | z ∈ levelPicture Fin.val ballEquation ballTube ballPlace (fun _ => ballScale) G₃ ∧
      z.1.1 0 ≤ 0}

/-- At the heights `-1` and `1` of a ball its map to space is that of the disc of the strand which
enters or leaves the bead there. -/
theorem ballPlace_eq_capPlace (e : GapBead len) {a x : ℝ} (v : Fin 4 → ℝ) (ha : 0 ≤ a)
    (hx : x ^ 2 = 1) :
    ballPlace e ![a, v 0, v 1, v 2, v 3, 0, x] =
        capPlace (if x < 0 then (e.1, e.2.castSucc) else (e.1, e.2.succ)) v ∧
      ballScale ![a, v 0, v 1, v 2, v 3, 0, x] = capScale v := by
  have h1 : 1 ≤ exp a := one_le_exp ha
  have h2 : (x - 1) * (x + 1) = 0 := by linear_combination hx
  rcases mul_eq_zero.1 h2 with h | h
  · obtain rfl : x = 1 := by linarith
    have h3 : 1 < (1 + 3 * (exp a * 1)) / 2 := by linarith
    have h4 : smoothTransition =ᶠ[𝓝 ((1 + 3 * (exp a * 1)) / 2)] fun _ => 1 :=
      Filter.mem_of_superset (Ioi_mem_nhds h3) fun t ht =>
        smoothTransition.one_of_one_le (le_of_lt ht)
    rw [if_neg (by norm_num)]
    constructor <;> funext i <;> fin_cases i
    · rfl
    · rfl
    · show 4 * ((e.2 : ℕ) : ℝ) - 2 + 4 * smoothTransition ((1 + 3 * (exp a * 1)) / 2) =
        4 * ((e.2.succ : ℕ) : ℝ) - 2
      rw [h4.self_of_nhds, Fin.val_succ]
      push_cast
      ring
    · rfl
    · rfl
    · show 6 * (deriv smoothTransition ((1 + 3 * (exp a * 1)) / 2) * exp a) = 0
      rw [h4.deriv_eq, deriv_const, zero_mul, mul_zero]
  · obtain rfl : x = -1 := by linarith
    have h3 : (1 + 3 * (exp a * -1)) / 2 < 0 := by linarith
    have h4 : smoothTransition =ᶠ[𝓝 ((1 + 3 * (exp a * -1)) / 2)] fun _ => 0 :=
      Filter.mem_of_superset (Iio_mem_nhds h3) fun t ht =>
        smoothTransition.zero_of_nonpos (le_of_lt ht)
    rw [if_pos (by norm_num)]
    constructor <;> funext i <;> fin_cases i
    · rfl
    · rfl
    · show 4 * ((e.2 : ℕ) : ℝ) - 2 + 4 * smoothTransition ((1 + 3 * (exp a * -1)) / 2) =
        4 * ((e.2.castSucc : ℕ) : ℝ) - 2
      rw [h4.self_of_nhds, Fin.val_castSucc, mul_zero, add_zero]
    · rfl
    · rfl
    · show 6 * (deriv smoothTransition ((1 + 3 * (exp a * -1)) / 2) * exp a) = 0
      rw [h4.deriv_eq, deriv_const, zero_mul, mul_zero]

/-- Near a bead the picture on the discs is the one on the ball. -/
theorem mem_levelPicture_ball_iff {G : Set (StratumGraph 3 3 (GapBead len) l)}
    (hG : ∀ z ∈ G, ∀ p < 7, z.1.1.1 p = 0) {z : PicturePoint l} (h0 : 0 ≤ z.1.1 0)
    (h1 : z.1.1 0 < 1) :
    z ∈ levelPicture Fin.val ballEquation ballTube ballPlace (fun _ => ballScale) G ↔
      z ∈ levelPicture ![1, 2, 3, 4] capEquation capTube capPlace (fun _ => capScale)
        ((gapDatum len).toShape.coneGraph 2 2 G) := by
  constructor
  · rintro ⟨zS, hS, v, hv, hv0, e1, e2⟩
    have hz0 : z.1.1 0 = v 0 := by
      rw [e1]
      show zS.1.1.1 0 + extend Fin.val v 0 ((0 : Fin 7) : ℕ) = v 0
      rw [hG zS hS 0 (by norm_num), Fin.val_injective.extend_apply, zero_add]
    rw [hz0] at h0 h1
    have hr : coneRise (v 0) = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, h1.le⟩)
    have hup : upperRise (v 1) = 0 := upperRise_eq_zero (by linarith [hv.2.1])
    have hl : lowerRise (v 1) = coneRise (v 1) := lowerRise_eq_coneRise (by linarith [hv.2.1])
    obtain ⟨hv2, hv5, hv3, hv6⟩ := (ballEquation_eq_zero_iff v).1 hv0
    rw [hl] at hv3
    rw [hr, hup] at hv6
    have hx : v 6 ^ 2 = 1 := by linarith
    have ev : v = ![v 0, v 1, 1, v 3, v 4, 0, v 6] := funext fun p => by
      fin_cases p <;> first | rfl | exact hv2 | exact hv5
    obtain ⟨k1, k2⟩ := ballPlace_eq_capPlace zS.2.proj.ofTopology ![v 1, 1, v 3, v 4] h0 hx
    refine ⟨_, (mem_coneGraph_poles_iff _ _ (((_, _), ⟨_, _⟩) :
      StratumGraph 3 2 (GapStrand len) l)).2 ⟨zS, hS, v 0, v 6, 0, h0, hx, rfl, rfl, rfl⟩,
      ![v 1, 1, v 3, v 4], hv.2, (capEquation_eq_zero_iff _).2 ⟨rfl, hv3⟩, ?_, ?_⟩
    · refine e1.trans (Prod.ext ?_ rfl)
      show zS.1.1.1 + extend Fin.val v 0 = zS.1.1.1 + extend Fin.val ![v 0, 0, 0, 0, 0, 0, v 6] 0 +
        extend ![1, 2, 3, 4] ![v 1, 1, v 3, v 4] 0
      rw [add_assoc, ← extend_ball_eq_add (v 0) (v 6) ![v 1, 1, v 3, v 4]]
      exact congrArg (fun w : Fin 7 → ℝ => zS.1.1.1 + extend Fin.val w 0) ev
    · exact e2.trans (Prod.ext ((congrArg (ballPlace _) ev).trans k1)
        (congrArg scalePath ((congrArg ballScale ev).trans k2)))
  · rintro ⟨zT, hT, v, hv, hv0, e1, e2⟩
    obtain ⟨zS, hS, a, x, b, ha, hx, f1, f2, f3⟩ := (mem_coneGraph_poles_iff _ _ zT).1 hT
    obtain ⟨hv1, hv2⟩ := (capEquation_eq_zero_iff v).1 hv0
    have e1' : z.1 = (zS.1.1.1 + extend Fin.val ![a, v 0, v 1, v 2, v 3, 0, x] 0, zS.1.1.2) := by
      rw [e1, f1, extend_ball_eq_add a x v, ← add_assoc]
    have hz0 : z.1.1 0 = a := by
      rw [e1']
      show zS.1.1.1 0 + extend Fin.val ![a, v 0, v 1, v 2, v 3, 0, x] 0 ((0 : Fin 7) : ℕ) = a
      rw [hG zS hS 0 (by norm_num), Fin.val_injective.extend_apply, zero_add]
      rfl
    rw [hz0] at h1
    have hr : coneRise a = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, h1.le⟩)
    have hup : upperRise (v 0) = 0 := upperRise_eq_zero (by linarith [hv.1])
    have hl : lowerRise (v 0) = coneRise (v 0) := lowerRise_eq_coneRise (by linarith [hv.1])
    obtain ⟨k1, k2⟩ := ballPlace_eq_capPlace zS.2.proj.ofTopology v ha hx
    refine ⟨zS, hS, ![a, v 0, v 1, v 2, v 3, 0, x], ⟨h1, hv⟩,
      (ballEquation_eq_zero_iff _).2 ⟨hv1, rfl, ?_, ?_⟩, e1', e2.trans (Prod.ext ?_ ?_)⟩
    · show lowerRise (v 0) ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1
      rw [hl, hv2]
    · show coneRise a ^ 2 + upperRise (v 0) ^ 2 + x ^ 2 = 1
      rw [hr, hup, hx]
      norm_num
    · rw [f3]
      exact k1.symm
    · exact congrArg scalePath k2.symm

section Member

variable (p : (gapDatum len).toShape.Tuple m K l) (β : Fin m)

/-- The picture on the discs of the strands lies at negative radial coordinates. -/
theorem radial_neg_of_mem_levelPicture_cap {z : PicturePoint l}
    (hz : z ∈ levelPicture ![1, 2, 3, 4] capEquation capTube capPlace (fun _ => capScale)
      (p.1.2 2 β)) : z.1.1 1 < 0 := by
  obtain ⟨y, hy, v, hv, -, e, -⟩ := hz
  have hL : Injective (![1, 2, 3, 4] : Fin 4 → ℕ) := by decide
  rw [e]
  show y.1.1.1 1 + extend ![1, 2, 3, 4] v 0 ((![1, 2, 3, 4] : Fin 4 → ℕ) 0) < 0
  have h0 : y.1.1.1 1 = 0 := strand_coordinates p β hy 0
  rw [h0, hL.extend_apply, zero_add]
  linarith [hv.1]

/-- Near the beads the picture on a filled member is the one on the balls. -/
theorem exists_mem_fillPicture_iff_ball : ∃ ε : (Fin 3 → ℝ) × ExtSimplex l → ℝ,
    ContinuousOn ε (boxFamily p.1.1) ∧ (∀ q ∈ boxFamily p.1.1, 0 < ε q ∧ ε q ≤ 1) ∧
      ∀ z : PicturePoint l, z.1.1 0 < ε z.1.2 → (z ∈ fillPicture (p.1.2 2 β) (p.1.2 3 β) ↔
        z ∈ levelPicture Fin.val ballEquation ballTube ballPlace (fun _ => ballScale)
          (p.1.2 3 β)) := by
  obtain ⟨ε, hc, hpos, hε⟩ := p.2.cones.2 2 2 β
  refine ⟨fun q => min (ε q) 1, ContinuousOn.inf hc continuousOn_const, fun q hq =>
    ⟨lt_min (hpos q hq) one_pos, min_le_right _ _⟩, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hz
  have h4 : ∀ v : Fin 4 → ℝ, (extend ![1, 2, 3, 4] v 0 : ℕ → ℝ) 0 = 0 := fun v =>
    extend_apply' _ _ _ (by decide)
  have hz0 : ∀ (y : StratumGraph 3 2 (GapStrand len) l) (v : Fin 4 → ℝ),
      z.1 = (y.1.1.1 + extend ![1, 2, 3, 4] v 0, y.1.1.2) → y.1.1.1 0 = z.1.1 0 := fun y v e => by
    rw [e]
    show y.1.1.1 0 = y.1.1.1 0 + (extend ![1, 2, 3, 4] v 0 : ℕ → ℝ) 0
    rw [h4, add_zero]
  have key : ∀ (y : StratumGraph 3 2 (GapStrand len) l) (v : Fin 4 → ℝ),
      z.1 = (y.1.1.1 + extend ![1, 2, 3, 4] v 0, y.1.1.2) →
        (y ∈ p.1.2 2 β ↔ y ∈ (gapDatum len).toShape.coneGraph 2 2 (p.1.2 3 β)) := fun y v e =>
    hε y (by
      show y.1.1.1 0 < ε y.1.1.2
      rw [hz0 y v e]
      rw [e] at h1 ⊢
      exact h1)
  have hb := fun h0 => mem_levelPicture_ball_iff (G := p.1.2 3 β)
    (fun z hz i hi => bead_coordinates p β hz hi) (z := z) h0 h2
  constructor
  · rintro (⟨y, hy, v, hv, hv0, e1, e2⟩ | h)
    · refine (hb ?_).2 ⟨y, (key y v e1).1 hy, v, hv, hv0, e1, e2⟩
      rw [← hz0 y v e1]
      exact (p.2.strata 2).radial_nonneg hy (by norm_num)
    · exact h.1
  · intro h
    rcases le_total (z.1.1 0) 0 with h0 | h0
    · exact Or.inr ⟨h, h0⟩
    · obtain ⟨y, hy, v, hv, hv0, e1, e2⟩ := (hb h0).1 h
      exact Or.inl ⟨y, (key y v e1).2 hy, v, hv, hv0, e1, e2⟩

/-- The discs of the strands of a member have a picture. -/
theorem isPicture_memberCaps {θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1)} :
    IsPicture (Cell.standard len) θ p.1.1
      {z | z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame (p.1.2 2 β) ∧ z.1.1.1 1 < 1}
      (levelPicture ![1, 2, 3, 4] capEquation capTube capPlace (fun _ => capScale)
        (p.1.2 2 β)) := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.strata 2
  obtain ⟨hI, hsym, hG⟩ := hσ β
  rw [← hI]
  refine isPicture_caps (w := 1) (σ β) hG fun x hx i => hG.extendZero_eq_zero hsym ?_
    (fun z hz => strand_coordinates p β hz i) hx
  fin_cases i <;> decide

/-- The balls of the beads of a member have a picture. -/
theorem isPicture_memberBalls {θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1)} :
    IsPicture (Cell.standard len) θ p.1.1
      {z | z ∈ levelProduct Fin.val ballEquation ballFrame (p.1.2 3 β) ∧ z.1.1.1 0 < 1}
      (levelPicture Fin.val ballEquation ballTube ballPlace (fun _ => ballScale)
        (p.1.2 3 β)) := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.strata 3
  obtain ⟨hI, hsym, hG⟩ := hσ β
  rw [← hI]
  exact isPicture_balls (w := 0) (σ β) hG fun x hx i => hG.extendZero_eq_zero hsym (Nat.zero_le _)
    (fun z hz => bead_coordinates p β hz i.2) hx

/-- The discs and balls of a filled member have a picture to the standard cell. -/
theorem isPicture_fillPicture {θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1)} :
    IsPicture (Cell.standard len) θ p.1.1 (fillMember p β)
      (fillPicture (p.1.2 2 β) (p.1.2 3 β)) := by
  obtain ⟨ε₂, c₂, l₂, m₂⟩ := exists_mem_fillMember_iff_cap p β
  obtain ⟨ε₃, c₃, l₃, m₃⟩ := exists_mem_fillMember_iff_ball p β
  obtain ⟨ε₄, c₄, l₄, m₄⟩ := exists_mem_fillPicture_iff_ball p β
  have hbox : IsOpen {x : TotalInf 3 l | x.2 ∈ boxFamily p.1.1} :=
    (PictureTuple.isOpen_boxFamily p.1.1).preimage continuous_snd
  have hco : ∀ i, Continuous fun x : TotalInf 3 l => x.1 i := fun i =>
    (continuous_apply i).comp continuous_fst
  have hop : ∀ {ε : (Fin 3 → ℝ) × ExtSimplex l → ℝ}, ContinuousOn ε (boxFamily p.1.1) → ∀ i,
      IsOpen {x : TotalInf 3 l | x.2 ∈ boxFamily p.1.1 ∧ x.1 i < ε x.2} := by
    intro ε hε i
    have h : IsOpen ({x : TotalInf 3 l | x.2 ∈ boxFamily p.1.1} ∩
        (fun x => ε x.2 - x.1 i) ⁻¹' Set.Ioi 0) :=
      ((hε.comp continuous_snd.continuousOn fun x hx => hx).sub
        (hco i).continuousOn).isOpen_inter_preimage hbox isOpen_Ioi
    refine (congrArg IsOpen (Set.ext fun x => ?_)).mpr h
    exact and_congr_right fun _ => sub_pos.symm
  have hid := totalInf_map_id (l := l)
  have hid' : ∀ w : FramedGraph l,
      GraphInf.map (OrderHom.id : Fin (l + 1) →o Fin (l + 1)) w = w := GraphInf.map_id
  refine IsPicture.of_local (f := OrderHom.id) (I := p.1.1) (ι := Fin 3)
    (G := ![strandComplement (p.1.2 0 β),
      {z | z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame (p.1.2 2 β) ∧ z.1.1.1 1 < 1},
      {z | z ∈ levelProduct Fin.val ballEquation ballFrame (p.1.2 3 β) ∧ z.1.1.1 0 < 1}])
    (P := ![∅, levelPicture ![1, 2, 3, 4] capEquation capTube capPlace (fun _ => capScale)
        (p.1.2 2 β), levelPicture Fin.val ballEquation ballTube ballPlace (fun _ => ballScale)
        (p.1.2 3 β)]) (fun i => ?_) (fun i x hx => ?_) (fun z hz => ?_) fun x hx => ?_
  · fin_cases i
    · exact isPicture_empty _ _ _ _
    · exact isPicture_memberCaps p β
    · exact isPicture_memberBalls p β
  · rw [hid]
    exact hx
  · rcases hz with hz | ⟨hz, hz0⟩
    · obtain ⟨w, hw, hwz⟩ := (isPicture_memberCaps (θ := θ) p β).support z hz
      refine ⟨w, Or.inl (Or.inr ⟨hw.1, ?_⟩), hwz⟩
      rw [show w.1.1 = z.1 from hwz]
      exact (radial_neg_of_mem_levelPicture_cap p β hz).le
    · obtain ⟨w, hw, hwz⟩ := (isPicture_memberBalls (θ := θ) p β).support z hz
      refine ⟨w, Or.inr ⟨hw.1, ?_⟩, hwz⟩
      rw [show w.1.1 = z.1 from hwz]
      exact hz0
  · obtain ⟨w, hw, rfl⟩ := hx
    have hq := fillMember_subset_box p β hw
    by_cases h0 : w.1.1.1 0 < min (ε₃ w.1.1.2) (ε₄ w.1.1.2)
    · obtain ⟨h0, h0'⟩ := lt_min_iff.1 h0
      have hU := ((hop c₃ 0).inter (hop c₄ 0)).mem_nhds
        (show w.1.1 ∈ _ from ⟨⟨hq, h0⟩, ⟨hq, h0'⟩⟩)
      refine ⟨2, ?_, ?_, fun v hv => ?_⟩
      · filter_upwards [hU] with y hy hyG
        obtain ⟨v, hv, rfl⟩ := hyG
        rw [hid]
        exact ⟨v, ⟨(m₃ v hy.1.2).1 hv, hy.1.2.trans_le (l₃ _ hy.1.1).2⟩, rfl⟩
      · filter_upwards [hU] with y hy u
        rw [hid]
        exact m₄ (y, u) hy.2.2
      · rw [hid']
        rw [← show v.1.1 = w.1.1 from hv] at h0 hq
        exact (m₃ v h0).trans (and_iff_left (h0.trans_le (l₃ _ hq).2)).symm
    have hpos0 := (lt_min (l₃ _ hq).1 (l₄ _ hq).1).trans_le (not_lt.1 h0)
    by_cases h1 : w.1.1.1 1 < ε₂ w.1.1.2
    · have hU := ((hop c₂ 1).inter (isOpen_lt continuous_const (hco 0))).mem_nhds
        (show w.1.1 ∈ _ from ⟨⟨hq, h1⟩, hpos0⟩)
      refine ⟨1, ?_, ?_, fun v hv => ?_⟩
      · filter_upwards [hU] with y hy hyG
        obtain ⟨v, hv, rfl⟩ := hyG
        rw [hid]
        exact ⟨v, ⟨(m₂ v hy.2 hy.1.2).1 hv, hy.1.2.trans_le (l₂ _ hy.1.1).2⟩, rfl⟩
      · filter_upwards [hU] with y hy u
        rw [hid]
        exact or_iff_left fun h => absurd h.2 (not_le.2 hy.2)
      · rw [hid']
        rw [← show v.1.1 = w.1.1 from hv] at h1 hq hpos0
        exact (m₂ v hpos0 h1).trans (and_iff_left (h1.trans_le (l₂ _ hq).2)).symm
    have hpos1 := (l₂ _ hq).1.trans_le (not_lt.1 h1)
    have hU := ((isOpen_lt continuous_const (hco 0)).inter
      (isOpen_lt continuous_const (hco 1))).mem_nhds (show w.1.1 ∈ _ from ⟨hpos0, hpos1⟩)
    refine ⟨0, ?_, ?_, fun v hv => ?_⟩
    · filter_upwards [hU] with y hy hyG
      obtain ⟨v, hv, rfl⟩ := hyG
      rw [hid]
      exact ⟨v, (mem_fillMember_iff_regular p β hy.1 hy.2).1 hv, rfl⟩
    · filter_upwards [hU] with y hy u
      rw [hid]
      exact iff_of_false (fun h => h.elim
        (fun h => absurd (radial_neg_of_mem_levelPicture_cap p β h) (not_lt.2 hy.2.le))
        fun h => absurd h.2 (not_le.2 hy.1)) id
    · rw [hid']
      rw [← show v.1.1 = w.1.1 from hv] at hpos0 hpos1
      exact mem_fillMember_iff_regular p β hpos0 hpos1

/-- A tuple of framed three-manifolds with strands and beads, filled, with its picture. -/
def fillPictureTuple : PictureTuple (Cell.standard len) m K l :=
  ⟨(⟨fun _ => 0, fun _ _ _ => le_rfl⟩, fillTuple p, fun β => fillPicture (p.1.2 2 β) (p.1.2 3 β)),
    fun β => isPicture_fillPicture p β⟩

end Member

/-! ### Naturality -/

section Natural

variable {l' j q c : ℕ} {A : Type} (L : Fin q → ℕ) (H : (Fin q → ℝ) → Fin c → ℝ)
  (O : Set (Fin q → ℝ)) (ψ δ : A → (Fin q → ℝ) → Fin 3 → ℝ)

/-- The picture on a product commutes with restriction along maps of extended simplices. -/
theorem levelPicture_preimage (f : Fin (l' + 1) → Fin (l + 1)) (G : Set (StratumGraph 3 j A l)) :
    levelPicture L H O ψ δ (GraphInf.map f ⁻¹' G) =
      {z | (TotalInf.map f z.1, z.2) ∈ levelPicture L H O ψ δ G} := by
  ext z
  constructor
  · rintro ⟨y, hy, s, hs, hs0, e1, e2⟩
    exact ⟨GraphInf.map f y, hy, s, hs, hs0, congrArg (TotalInf.map f) e1, e2⟩
  · rintro ⟨y, hy, s, hs, hs0, e1, e2⟩
    have e1' : (z.1.1, z.1.2.1, ExtSimplex.map f z.1.2.2) =
      ((y.1.1.1 + extend L s 0, y.1.1.2) : TotalInf 3 l) := e1
    obtain ⟨hx, ht⟩ := Prod.mk.inj e1'
    refine ⟨(((y.1.1.1, z.1.2), y.1.2), y.2), ?_, s, hs, hs0, Prod.ext hx rfl, e2⟩
    have : GraphInf.map f (((y.1.1.1, z.1.2), y.1.2), y.2) = y :=
      Prod.ext (Prod.ext (Prod.ext rfl ht) rfl) rfl
    exact this.symm ▸ hy

/-- The picture on a product commutes with cutting down in the times and the parameter. -/
theorem levelPicture_inter (B : Set ((Fin 3 → ℝ) × ExtSimplex l))
    (G : Set (StratumGraph 3 j A l)) :
    levelPicture L H O ψ δ (G ∩ {z | z.1.1.2 ∈ B}) =
      levelPicture L H O ψ δ G ∩ {z | z.1.2 ∈ B} := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hB⟩, s, hs, hs0, e1, e2⟩
    refine ⟨⟨y, hy, s, hs, hs0, e1, e2⟩, ?_⟩
    show z.1.2 ∈ B
    rw [e1]
    exact hB
  · rintro ⟨⟨y, hy, s, hs, hs0, e1, e2⟩, hB⟩
    refine ⟨y, ⟨hy, ?_⟩, s, hs, hs0, e1, e2⟩
    change z.1.2 ∈ B at hB
    rwa [e1] at hB

/-- The picture on a product commutes with unions. -/
theorem levelPicture_iUnion {ι : Sort*} (G : ι → Set (StratumGraph 3 j A l)) :
    levelPicture L H O ψ δ (⋃ β, G β) = ⋃ β, levelPicture L H O ψ δ (G β) := by
  ext z
  simp only [levelPicture, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, ⟨β, hy⟩, h⟩ => ⟨β, y, hy, h⟩, fun ⟨β, y, hy, h⟩ => ⟨y, ⟨β, hy⟩, h⟩⟩

end Natural

section Picture

variable {l' : ℕ} (G₂ : Set (StratumGraph 3 2 (GapStrand len) l))
  (G₃ : Set (StratumGraph 3 3 (GapBead len) l))

/-- The picture on a filled manifold commutes with restriction along maps of extended simplices. -/
theorem fillPicture_preimage (f : Fin (l' + 1) → Fin (l + 1)) :
    fillPicture (GraphInf.map f ⁻¹' G₂) (GraphInf.map f ⁻¹' G₃) =
      {z | (TotalInf.map f z.1, z.2) ∈ fillPicture G₂ G₃} := by
  rw [fillPicture, levelPicture_preimage, levelPicture_preimage]
  rfl

/-- The picture on a filled manifold commutes with cutting down in the times and the parameter. -/
theorem fillPicture_inter (B : Set ((Fin 3 → ℝ) × ExtSimplex l)) :
    fillPicture (G₂ ∩ {z | z.1.1.2 ∈ B}) (G₃ ∩ {z | z.1.1.2 ∈ B}) =
      fillPicture G₂ G₃ ∩ {z | z.1.2 ∈ B} := by
  rw [fillPicture, levelPicture_inter, levelPicture_inter]
  ext z
  constructor
  · rintro (⟨h, hB⟩ | ⟨⟨h, hB⟩, h'⟩)
    · exact ⟨Or.inl h, hB⟩
    · exact ⟨Or.inr ⟨h, h'⟩, hB⟩
  · rintro ⟨h | ⟨h, h'⟩, hB⟩
    · exact Or.inl ⟨h, hB⟩
    · exact Or.inr ⟨⟨h, hB⟩, h'⟩

/-- The picture on a filled manifold commutes with unions. -/
theorem fillPicture_iUnion {ι : Sort*} (G₂ : ι → Set (StratumGraph 3 2 (GapStrand len) l))
    (G₃ : ι → Set (StratumGraph 3 3 (GapBead len) l)) :
    fillPicture (⋃ β, G₂ β) (⋃ β, G₃ β) = ⋃ β, fillPicture (G₂ β) (G₃ β) := by
  rw [fillPicture, levelPicture_iUnion, levelPicture_iUnion]
  ext z
  simp only [fillPicture, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro (⟨β, h⟩ | ⟨⟨β, h⟩, h'⟩)
    · exact ⟨β, Or.inl h⟩
    · exact ⟨β, Or.inr ⟨h, h'⟩⟩
  · rintro ⟨β, h | ⟨h, h'⟩⟩
    · exact Or.inl ⟨β, h⟩
    · exact Or.inr ⟨⟨β, h⟩, h'⟩

end Picture

variable {l' m' : ℕ} {K' : Fin 3 → ℕ}

/-- Filling commutes with the spatial structure maps. -/
theorem fillPictureTuple_spatial (f : Fin (l' + 1) →o Fin (l + 1))
    (p : (gapDatum len).toShape.Tuple m K l) :
    fillPictureTuple (p.spatial f) = (fillPictureTuple p).spatial f :=
  PictureTuple.ext rfl (Subtype.ext (Prod.ext rfl (funext fun _ => fillGraph_preimage f _ _ _)))
    (funext fun _ => fillPicture_preimage _ _ f)

/-- Filling commutes with the simplicial structure maps. -/
theorem fillPictureTuple_reindex (g : ∀ i : Fin 3, Fin (K' i + 1) →o Fin (K i + 1))
    (p : (gapDatum len).toShape.Tuple m K l) :
    fillPictureTuple (p.reindex g) = (fillPictureTuple p).reindex g :=
  PictureTuple.ext rfl (Subtype.ext (Prod.ext rfl (funext fun _ => fillGraph_inter _ _ _ _)))
    (funext fun _ => fillPicture_inter _ _ _)

/-- Filling commutes with the action of pointed maps. -/
theorem fillPictureTuple_gamma (f : Fin (m + 1) → Fin (m' + 1))
    (p : (gapDatum len).toShape.Tuple m K l) :
    fillPictureTuple (p.gamma f) = (fillPictureTuple p).gamma f :=
  PictureTuple.ext rfl (Subtype.ext (Prod.ext rfl (funext fun _ =>
    (fillGraph_iUnion _ _ _).trans (Set.iUnion_congr fun _ => fillGraph_iUnion _ _ _))))
      (funext fun _ => (fillPicture_iUnion _ _).trans (Set.iUnion_congr fun _ =>
        fillPicture_iUnion _ _))

/-- **Filling strands and beads.**  The map of `Γ`-objects from the framed bordisms with strands in
the gaps of a standard cell and beads on them to the framed bordisms with a picture to the cell. -/
def fillStrands (len : Fin 3 → ℕ) : (gapDatum len).bord ⟶ pictureGamma (Cell.standard len) where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fillPictureTuple
          naturality := fun L L' f => by
            ext p : 3
            exact fillPictureTuple_spatial f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact fillPictureTuple_reindex (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact fillPictureTuple_gamma f.hom.toFun p

end Supplements
