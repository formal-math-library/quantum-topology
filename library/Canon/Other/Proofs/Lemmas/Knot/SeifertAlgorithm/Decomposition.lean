import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Carrier
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Combinatorics
import Canon.Other.Proofs.Lemmas.Topology.DiscsAndBands

/-!
# The surface of Seifert's algorithm as discs and bands

The domes are discs and each band is a square glued to them along two opposite sides. For a
connected diagram the graph of discs and bands is connected.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function

namespace Canon.LinkDiagram.ProjectionFrame

open SeifertBand (spacePoint width extent excess)

variable {D : LinkDiagram} {L : Link} (F : ProjectionFrame D L)

/-- A point of the parameter square with both coordinates clamped to `[-1, 1]`. -/
def clamp (v : ℝ × ℝ) : ℝ × ℝ :=
  (projIcc (-1 : ℝ) 1 (by norm_num) v.1, projIcc (-1 : ℝ) 1 (by norm_num) v.2)

lemma clamp_mem (v : ℝ × ℝ) : clamp v ∈ SeifertBand.square :=
  ⟨(projIcc (-1 : ℝ) 1 (by norm_num) v.1).2, (projIcc (-1 : ℝ) 1 (by norm_num) v.2).2⟩

lemma clamp_of_mem {v : ℝ × ℝ} (hv : v ∈ discBandSquare) : clamp v = v := by
  simp [clamp, projIcc_of_mem _ hv.1, projIcc_of_mem _ hv.2]

/-- The parametrisation of a band in the surface. -/
def bandParam (c : Fin D.numCrossings) (v : ℝ × ℝ) : F.seifertCarrier :=
  ⟨F.bandPoint c (SeifertBand.param (clamp v)),
    F.band_subset_seifertCarrier c
      ⟨_, SeifertBand.param_image ▸ mem_image_of_mem _ (clamp_mem v), rfl⟩⟩

/-- The dome over a circle as a part of the surface. -/
def disc (k : F.SeifertCircle) : Set F.seifertCarrier := Subtype.val ⁻¹' F.dome k

/-- The circle at an end of a band. -/
def endCircle (c : Fin D.numCrossings) (b : Bool) : F.SeifertCircle := F.circleThrough (c, b)

lemma param_mem_piece {v : ℝ × ℝ} (hv : v ∈ discBandSquare) :
    SeifertBand.param v ∈ SeifertBand.piece :=
  SeifertBand.param_image ▸ mem_image_of_mem _ hv

lemma bandParam_val {c : Fin D.numCrossings} {v : ℝ × ℝ} (hv : v ∈ discBandSquare) :
    (F.bandParam c v).1 = F.bandPoint c (SeifertBand.param v) := by
  show F.bandPoint c (SeifertBand.param (clamp v)) = _
  rw [clamp_of_mem hv]

lemma val_image_bandParam (c : Fin D.numCrossings) :
    Subtype.val '' (F.bandParam c '' discBandSquare) = F.band c := by
  rw [image_image, band, ← SeifertBand.param_image, image_image]
  exact image_congr fun v hv => F.bandParam_val hv

/-- A point of the square lands in a dome exactly on an end side. -/
lemma bandParam_mem_disc_iff {c : Fin D.numCrossings} {k : F.SeifertCircle} {v : ℝ × ℝ}
    (hv : v ∈ discBandSquare) :
    F.bandParam c v ∈ F.disc k ↔ ∃ b, F.endCircle c b = k ∧ v.2 = bandEnd b := by
  obtain ⟨m, s⟩ := v
  have hm : |m| ≤ 1 := abs_le.2 hv.1
  have hs : |s| ≤ 1 := abs_le.2 hv.2
  have hp := param_mem_piece hv
  obtain ⟨hw, hq2⟩ := mem_openSquare_of_mem_piece hp
  show (F.bandParam c (m, s)).1 ∈ F.dome k ↔ _
  rw [F.bandParam_val hv]
  constructor
  · intro h
    obtain ⟨b, q, hq, rfl, he⟩ := F.exists_corner_of_mem ⟨_, hp, rfl⟩ h
    refine ⟨b, rfl, ?_⟩
    have h1 := congrArg (F.bandCoord c) he
    rw [F.bandCoord_bandPoint c hw, show spacePoint (F.arc (c, b) q) 0 =
      F.bandPoint c (branchSign b * width q, q, 0) from rfl,
      F.bandCoord_bandPoint c (v := (branchSign b * width q, q, 0))
        (window_mem (by linarith))] at h1
    simp only [SeifertBand.param, Prod.mk.injEq] at h1
    obtain ⟨hp1, hp2, hz⟩ := h1
    have he0 : excess m (s * extent m) = 0 := by
      obtain ⟨h0, h1⟩ := SeifertBand.excess_mem hm hs
      rcases h0.eq_or_lt with h | h
      · simpa [(SeifertBand.one_add_half_pos hm).ne'] using h.symm
      · exact absurd hz (inv_ne_zero (Real.log_neg h h1).ne)
    have hext := SeifertBand.extent_pos hm
    have h2 : |s * extent m| = extent m := SeifertBand.eq_extent hm (abs_nonneg _)
      (by rw [abs_mul, abs_abs, ← abs_mul, hp2]; exact hq)
      (by rcases abs_choice (s * extent m) with h | h <;>
        simp [h, SeifertBand.excess_neg, he0])
    rw [abs_mul, abs_of_pos hext, mul_eq_right₀ hext.ne'] at h2
    have hwp := SeifertBand.width_pos q
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 h2 with rfl | rfl <;> cases b <;>
      simp [bandEnd, branchSign] at hp1 ⊢ <;> linarith
  · rintro ⟨b, rfl, rfl : s = bandEnd b⟩
    have hz : (SeifertBand.param (m, bandEnd b)).2.2 = 0 := by
      have : excess m (bandEnd b * extent m) = 0 := by
        cases b <;> simp [bandEnd, SeifertBand.excess_neg, (SeifertBand.extent_spec hm).2.2]
      simp [SeifertBand.param, this]
    obtain ⟨hw', hq⟩ := corner_of_mem_piece hp hz
    have he : (SeifertBand.param (m, bandEnd b)).1 =
        branchSign b * width (SeifertBand.param (m, bandEnd b)).2.1 := by
      rw [← hw']
      have := SeifertBand.extent_pos hm
      cases b <;> simp [SeifertBand.param, bandEnd, branchSign, abs_of_pos this]
    rw [bandPoint, hz, he]
    exact F.spacePoint_arc_mem_dome (c, b) hq2
      ⟨le_rfl, zero_le_one.trans (F.one_le_capStart _)⟩

lemma card_free :
    Nat.card {i : Fin L.numComponents // ∀ x, (F.strand x).1 ≠ i} = D.numFreeCircles :=
  F.isVia.2.2.2.2.symm

include F in
lemma numComponents_pos (hconn : D.toUnorientedDiagram.IsConnected) : 0 < L.numComponents := by
  rcases Nat.eq_zero_or_pos D.numCrossings with hn | hn
  · obtain ⟨⟨i, -⟩⟩ := (Nat.card_eq_one_iff_unique.1
      (F.card_free.trans (D.numFreeCircles_eq_one hconn hn))).2
    exact i.pos
  · exact (F.strand (⟨0, hn⟩, true)).1.pos

lemma card_seifertCircle : Nat.card F.SeifertCircle = D.numSeifertCircles := by
  rw [Nat.card_sum, F.card_free, D.card_seifertCycle_add_numFreeCircles]

lemma nonempty_seifertCircle (hconn : D.toUnorientedDiagram.IsConnected) :
    Nonempty F.SeifertCircle := by
  rcases Nat.eq_zero_or_pos D.numCrossings with hn | hn
  · obtain ⟨i⟩ := (Nat.card_eq_one_iff_unique.1
      (F.card_free.trans (D.numFreeCircles_eq_one hconn hn))).2
    exact ⟨.inr i⟩
  · exact ⟨F.circleThrough (⟨0, hn⟩, true)⟩

/-- The bands join all the circles of a connected diagram. -/
lemma eqvGen_endCircle (hconn : D.toUnorientedDiagram.IsConnected) (k k' : F.SeifertCircle) :
    Relation.EqvGen (fun k k' => ∃ c, F.endCircle c false = k ∧ F.endCircle c true = k') k k' := by
  rcases Nat.eq_zero_or_pos D.numCrossings with hn | hn
  · have hsub := (Nat.card_eq_one_iff_unique.1
      (F.card_free.trans (D.numFreeCircles_eq_one hconn hn))).1
    have hempty : IsEmpty D.SeifertCycle :=
      ⟨Quotient.ind fun v => by have := v.1.isLt; omega⟩
    rcases k with q | i
    · exact (hempty.false q).elim
    rcases k' with q | j
    · exact (hempty.false q).elim
    rw [Subsingleton.elim i j]
    exact .refl _
  · have hfree : IsEmpty {i : Fin L.numComponents // ∀ x, (F.strand x).1 ≠ i} :=
      (Finite.card_eq_zero_iff (α := {i : Fin L.numComponents // ∀ x, (F.strand x).1 ≠ i})).1
        (F.card_free.trans (D.numFreeCircles_eq_zero hconn hn))
    have hthrough : ∀ k, ∃ v, F.circleThrough v = k := by
      rintro (q | i)
      · exact ⟨q.out, congrArg Sum.inl (Quotient.out_eq q)⟩
      · exact (hfree.false i).elim
    obtain ⟨v, rfl⟩ := hthrough k
    obtain ⟨w, rfl⟩ := hthrough k'
    have h := D.eqvGen_seifertNext hconn v w
    induction h with
    | rel v w h =>
      rcases h with rfl | h
      · rw [F.circleThrough_seifertNext]
        exact .refl _
      · obtain ⟨c, b⟩ := v
        obtain ⟨c', b'⟩ := w
        simp only at h
        subst h
        cases b <;> cases b'
        exacts [.refl _, .rel _ _ ⟨c, rfl, rfl⟩, .symm _ _ (.rel _ _ ⟨c, rfl, rfl⟩), .refl _]
    | refl v => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The surface consists of the domes as discs joined by the bands. -/
lemma isDiscsAndBands (hconn : D.toUnorientedDiagram.IsConnected) :
    IsDiscsAndBands F.disc F.bandParam F.endCircle where
  isCompact_disc k := Topology.IsEmbedding.subtypeVal.isCompact_iff.2 (by
    rw [disc, Subtype.image_preimage_coe, inter_eq_right.2 (F.dome_subset_seifertCarrier k)]
    exact F.isCompact_dome k)
  contractible_disc k := by
    have := F.contractibleSpace_dome k
    let e : F.disc k ≃ₜ F.dome k :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, F.dome_subset_seifertCarrier k y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact e.contractibleSpace
  disjoint_disc _ _ h := (F.disjoint_dome h).preimage _
  continuousOn c := by
    refine Continuous.continuousOn (Continuous.subtype_mk ((F.continuous_bandPoint c).comp
      (SeifertBand.continuousOn_param.comp_continuous ?_ fun v => clamp_mem v)) _)
    unfold clamp
    exact ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  injOn c v hv w hw h := by
    have h1 := congrArg (fun x => F.bandCoord c x.1) h
    simp only [F.bandParam_val hv, F.bandParam_val hw,
      F.bandCoord_bandPoint c (mem_openSquare_of_mem_piece (param_mem_piece hv)).1,
      F.bandCoord_bandPoint c (mem_openSquare_of_mem_piece (param_mem_piece hw)).1] at h1
    exact SeifertBand.param_injOn hv hw h1
  disjoint_band c c' h := by
    have h' := (F.disjoint_band h).preimage (Subtype.val : F.seifertCarrier → _)
    rw [← F.val_image_bandParam, ← F.val_image_bandParam,
      Subtype.val_injective.preimage_image, Subtype.val_injective.preimage_image] at h'
    exact h'
  band_inter_disc c k := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, mem_image, mem_prod, mem_singleton_iff, exists_prop,
      mem_ofPred_eq]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hx⟩
      obtain ⟨b, hb, hvb⟩ := (F.bandParam_mem_disc_iff hv).1 hx
      exact ⟨b, hb, v, ⟨hv.1, hvb⟩, rfl⟩
    · rintro ⟨b, hb, v, ⟨hv1, hv2⟩, rfl⟩
      have hv : v ∈ discBandSquare := ⟨hv1, by rw [hv2]; cases b <;> simp [bandEnd]⟩
      exact ⟨⟨v, hv, rfl⟩, (F.bandParam_mem_disc_iff hv).2 ⟨b, hb, hv2⟩⟩
  cover x := by
    rcases F.mem_seifertCarrier.1 x.2 with ⟨c, hc⟩ | h
    · rw [← F.val_image_bandParam, Subtype.val_injective.mem_set_image] at hc
      exact Or.inr ⟨c, hc⟩
    · exact Or.inl h
  nonempty := F.nonempty_seifertCircle hconn
  connected := F.eqvGen_endCircle hconn

lemma isConnected_seifertCarrier (hconn : D.toUnorientedDiagram.IsConnected) :
    _root_.IsConnected F.seifertCarrier :=
  isConnected_iff_connectedSpace.2
    (F.isDiscsAndBands hconn).pathConnectedSpace.connectedSpace

end Canon.LinkDiagram.ProjectionFrame
