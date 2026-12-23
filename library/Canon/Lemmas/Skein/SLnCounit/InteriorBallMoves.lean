/-
The crossing, twist and trivial knot relations for the values of webs of the half-plane.
-/
import Canon.Lemmas.Skein.SLnCounit.InteriorBox
import Canon.Lemmas.Skein.SLnCounit.InteriorTransfer
import Canon.Lemmas.Skein.SLnCounit.InteriorTwist
import Canon.Lemmas.Skein.SLnCounit.InteriorUnknot

/-!
# The relations without vertices in the interior

A move in a ball without vertices becomes, in standard position, a move in a box of the cube in
which the webs have no special point.  There the resolved drawings consist of the pictures
themselves, so the relations between the values of the pictures in the cube are relations between
the values of the webs.

## Main results

* `Skein.SLnCounit.pictureInside_of_notMem`: without special points the part inside is the web.
* `Skein.SLnCounit.sum_webVal_eq_zero_of_ballPictures`: the transfer for a ball without vertices.
* `Skein.SLnCounit.sum_webVal_eq_zero_of_crossing`, `sum_webVal_eq_zero_of_twist`,
  `sum_webVal_eq_zero_of_unknot`: the three relations.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ)

/-- **Without special points in the box the part inside is the web itself.** -/
theorem pictureInside_of_notMem (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) {B : Set (ℝ × ℝ × ℝ)} (hB : IsClosed B)
    (hlevel : ∀ p ∈ B, p.2.2 < 1 / 2) {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hW : ∀ p ∈ specialPoints W, p ∉ B) :
    PictureInside v B W G fun _ =>
      ((fun z => (z.1, z.2.1, z.2.2, colour v)) '' (cubeFrames W ∩ {z | z.1 ∈ B}), ∅) := by
  intro N D C hgood hadapt hframes hspec _
  have hpos : ∀ x, D.reading.pos x ∉ B := fun x => hW _ (hspec ▸ mem_range_self x)
  obtain ⟨δ, r, hv⟩ := drawingVal_eq (R := ℤ) 1 hgood hadapt
  filter_upwards [hv, eventually_pieces_mem (C := C)
    (U := fun _ => Bᶜ) (fun x => hB.isOpen_compl.mem_nhds (hpos x))
    (V := fun _ => Bᶜ) (fun c => hB.isOpen_compl.mem_nhds (hpos (N.legEquiv c 0).1))]
    with η hη hnear T hT
  have hfit := hη.1
  obtain ⟨hpiece, hsquare⟩ := hnear δ r hfit
  have hη0 := hfit.pos
  have hη1 : 2 * η ≤ 1 / 3 := hfit.margin.trans hfit.margin_le
  have key : ∀ z, z ∈ resolvedPoints D C η ∧ z.1 ∈ B ↔ z ∈ cubeFrames W ∩ {z | z.1 ∈ B} := by
    intro z
    constructor
    · rintro ⟨hz, hzB⟩
      refine ⟨(hframes z hzB).1 ?_, hzB⟩
      rcases (hfit.mem_resolvedPoints_iff z).1 hz with ⟨i, s, hs, hp, hsf⟩ |
        ⟨j, s, hs, hp, hsf⟩ | ⟨x, u, hu, hp, hsf⟩
      · exact Or.inl (mem_iUnion.2 ⟨i, s, hs, hp, hsf⟩)
      · exact Or.inr (mem_iUnion.2
          ⟨j, s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hp, hsf⟩)
      · exfalso
        rcases le_or_gt 0 u with hu0 | hu0
        · exact (hpiece x u ⟨hu0, hu.2.le⟩).1 (hp ▸ hzB)
        · cases hxi : N.attach x with
          | inr c =>
            have h0 : startTime D x = 0 := by simp [startTime, hxi]
            linarith [hu.1]
          | inl i =>
            have hlev := hlevel _ hzB
            rw [hp, endPiece_of_inl D C η hxi] at hlev
            simp only [collarPoint] at hlev
            nlinarith [hfit.away_neg hxi]
    · rintro ⟨hz, hzB⟩
      refine ⟨(hfit.mem_resolvedPoints_iff z).2 ?_, hzB⟩
      rcases (hframes z hzB).2 hz with hz' | hz'
      · exact Or.inl (mem_iUnion.1 hz')
      obtain ⟨j, s, hs, hp, hsf⟩ := mem_iUnion.1 hz'
      by_cases hmid : s ∈ Icc (2 * η) (1 - 2 * η)
      · exact Or.inr (Or.inl ⟨j, s, hmid, hp, hsf⟩)
      exfalso
      obtain ⟨b, hb⟩ : ∃ b, intoTime b s < 2 * η := by
        rcases lt_or_ge s (2 * η) with h0 | h0
        · exact ⟨false, by rwa [intoTime_false]⟩
        · exact ⟨true, by rw [intoTime_true]; linarith [not_le.1 fun h1 => hmid ⟨h0, h1⟩]⟩
      have hu : 0 ≤ intoTime b s := by
        cases b <;> simp [intoTime, endTime, outward] <;> linarith [hs.1, hs.2]
      have hq := (hpiece (j, b) _ ⟨hu, hb.le⟩).2
      rw [intoTime_intoTime] at hq
      exact hq ((show z.1 = D.edge j s from hp) ▸ hzB)
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨hz, hzB⟩
    rw [strandFigure_eq_resolvedPoints v hT] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, (key w).1 ⟨hw, hzB⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw', hwB⟩ := (key w).2 hw
    exact ⟨strandFigure_eq_resolvedPoints v hT ▸ mem_image_of_mem _ hw', hwB⟩
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨hw, hdis⟩
    rw [couponFigure_eq v hT] at hw
    obtain ⟨c, rfl⟩ := hw
    refine hdis (disjoint_left.2 ?_)
    rintro _ ⟨q, rfl⟩ hq
    exact hsquare c q q.2 hq

/-- **A relation between pictures in a ball without vertices** is one between the values of the
webs.  The pictures are framed along fields `M i` of the first coordinate that are vertical where
it is beyond `±2`, and meet the ball's boundary only there. -/
theorem sum_webVal_eq_zero_of_ballPictures (hn : 2 ≤ n) {m : ℕ} (c : Fin m → R)
    {W : Fin m → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {A : Fin m → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    (h : FramedWeb.IsBallMove Skein.halfPlaneOrientation W A fun _ => ∅)
    (M : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hM2 : ∀ i t, 2 < |t| → M i t = EuclideanSpace.single (2 : Fin 3) 1)
    (hframe : ∀ i, ∀ x ∈ A i, x.1 ∈ standardBall →
      ∃ b e : ℝ, 0 < b ∧ M i (x.1 0) = b • x.2.2 + e • x.2.1)
    (hside : ∀ i, ∀ x ∈ A i, x.1 ∈ standardBall → |x.1 1| < 3 ∧ |x.1 2| < 3)
    {X Y : Boundary (VectorCat R n v)} (hX : X.IsCentred) (hY : Y.IsCentred)
    (E : Fin m → Diagram X Y)
    (hE : ∀ i, (E i).strandFigure = ballCubeFigure v (A i) ∧ (E i).couponFigure = ∅)
    (hsum : ∑ i, c i • (E i).presentedVal (VectorCat.isRibbon_twist v) hX hY = 0) :
    ∑ i, c i * webVal v (W i) = 0 := by
  obtain ⟨φ, r, W', hr, hr', hφ, hcoord, hiso, hpic, hagree⟩ := h.exists_standard
  simp only [fun i => webVal_eq_of_isotopic v hn (hiso i)]
  have hspec : ∀ i, ∀ p ∈ specialPoints (W' i), p ∉ box r := fun i =>
    notMem_box_of_hasPicture hcoord (hpic i)
  have hfig : ∀ i, cubeFrames (W' i) ∩ {z | z.1 ∈ box r} =
      boxFrame r '' (A i ∩ pairsOver standardBall) := fun i =>
    cubeFrames_inter_box hφ.1 hcoord (hpic i)
  have hlev : ∀ p ∈ box r, p.2.2 < 1 / 2 := fun p hp => box_lt_half hr hr' hp
  have hfst : ∀ x : EuclideanSpace ℝ (Fin 3), ((boxMap r (ballCube x)).2.2 - 1 / 4) / r = x 0 :=
    fun x => by
      rw [boxMap_apply, ballCube_apply]
      field_simp
      ring
  refine sum_webVal_eq_zero_of_pictureInside v c (B := box r) (isClosed_box r) hlev ?_
    (G := fun i p => (6 * r) • ballCubeLin (M i ((p.2.2 - 1 / 4) / r))) ?_
    (O := {p | 2 * r < |p.2.2 - 1 / 4|}) ?_ ?_ ?_ (fun i => Or.inl (hspec i))
    (isSurfaceCube_boxMap hr hr') (image_comp surfacePt (boxMap r) _).subset hX hY
    (fun i _ => boxFigure v r (A i)) ?_ (Eventually.of_forall fun η => ⟨E, ?_⟩)
  · intro i j
    rw [← image_standardBall_eq hcoord]
    exact hagree i j
  · intro i
    refine ⟨?_, fun z hz hzB => ?_, fun p hp hpB => absurd hpB (hspec i p ?_),
      fun p hp hpB => absurd hpB (hspec i p hp),
      fun p hp hf => hspec i p hp ((isClosed_box r).frontier_subset hf)⟩
    · exact (ballCubeLin.contDiff.comp ((hM i).comp
        ((contDiff_snd.snd.sub contDiff_const).div_const r))).const_smul _
    · obtain ⟨x, hx, rfl⟩ := (hfig i).subset ⟨hz, hzB⟩
      obtain ⟨b, e, hb, he⟩ := hframe i x hx.1 hx.2
      refine ⟨1, b, e, one_pos, hb, (one_smul ℝ _).symm, ?_⟩
      have hlin : ∀ p q : EuclideanSpace ℝ (Fin 3), (6 * r) • ballCubeLin (b • p + e • q) =
          b • (6 * r) • ballCubeLin p + e • (6 * r) • ballCubeLin q := fun p q => by
        rw [map_add, map_smul, map_smul]
        module
      simp only [boxFrame, hfst, he]
      exact hlin _ _
    · exact image_mono subset_union_right hp
  · exact isOpen_lt continuous_const ((continuous_snd.snd.sub continuous_const).abs)
  · intro i z hz hzf
    obtain ⟨x, hx, rfl⟩ := (hfig i).subset ⟨hz, (isClosed_box r).frontier_subset hzf⟩
    obtain ⟨h1, h2⟩ := hside i x hx.1 hx.2
    have := le_abs_of_mem_frontier_box hr hzf
    simp only [boxFrame, boxMap_apply, ballCube_apply, mem_ofPred_eq] at this ⊢
    rw [show 1 / 2 + 6 * r * ((x.1 2 + 3) / 6 - 1 / 2) - 1 / 2 = r * x.1 2 by ring,
      show 1 / 2 + 6 * r * ((3 - x.1 1) / 6 - 1 / 2) - 1 / 2 = r * -x.1 1 by ring,
      show 1 / 4 + 6 * r * ((x.1 0 + 3) / 6 - 1 / 2) - 1 / 4 = r * x.1 0 by ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos hr, abs_neg] at this
    rw [show 1 / 4 + 6 * r * ((x.1 0 + 3) / 6 - 1 / 2) - 1 / 4 = r * x.1 0 by ring, abs_mul,
      abs_of_pos hr]
    rcases this with e | e | e <;> nlinarith
  · intro i j p hp
    have : 2 < |(p.2.2 - 1 / 4) / r| := by
      rw [abs_div, abs_of_pos hr, lt_div_iff₀ hr]
      exact hp
    show (6 * r) • ballCubeLin (M i _) = (6 * r) • ballCubeLin (M j _)
    rw [hM2 i _ this, hM2 j _ this]
  · intro i N D C hgood hadapt hframes hrange hends
    refine (pictureInside_of_notMem v (fun p => (6 * r) • ballCubeLin (M i ((p.2.2 - 1 / 4) / r)))
      (isClosed_box r) hlev (hspec i) hgood hadapt hframes
      hrange hends).mono fun η h T hT => ?_
    rw [h T hT, hfig i]
    rfl
  · refine ⟨fun i => (boxFigure_toSurface v (A i) (Prod.ext (hE i).1 (hE i).2)).1,
      fun i j => ?_, hsum⟩
    rw [(boxFigure_toSurface v (A i) rfl).2, (boxFigure_toSurface v (A j) rfl).2]

/-! ### The three relations -/

/-- The framing of an oriented framed point of a curve framed along a field of the first
coordinate. -/
theorem exists_framing_of_mem_framedPoints
    {F : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {M : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} (hF : ∀ t ∈ s, (F t).2 = M ((F t).proj 0))
    {x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hx : x ∈ framedPoints F s) :
    ∃ b e : ℝ, 0 < b ∧ M (x.1 0) = b • x.2.2 + e • x.2.1 := by
  obtain ⟨t, ht, a, b, c, ha, hb, rfl⟩ := hx
  refine ⟨b⁻¹, -(c / (a * b)), inv_pos.2 hb, ?_⟩
  rw [← hF t ht]
  have hlin : ∀ p q : EuclideanSpace ℝ (Fin 3),
      p = b⁻¹ • (b • p + c • q) + (-(c / (a * b))) • a • q := fun p q => by
    match_scalars <;> field_simp
    ring
  exact hlin _ _

omit [NeZero n] in
/-- The points of a strand of a picture are off the sides of the ball. -/
theorem abs_lt_three_of_mem_strand {a b h : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hh : |h| ≤ 1)
    {x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hx : x ∈ WebPicture.strand a b h) :
    |x.1 1| < 3 ∧ |x.1 2| < 3 := by
  obtain ⟨t, -, _, _, _, -, -, rfl⟩ := hx
  have h1 : 0 ≤ hill t := Real.smoothTransition.nonneg _
  have h2 : hill t ≤ 1 := Real.smoothTransition.le_one _
  have h3 := Real.smoothTransition.nonneg ((t + 1) / 2)
  have h4 := Real.smoothTransition.le_one ((t + 1) / 2)
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  obtain ⟨hh1, hh2⟩ := abs_le.1 hh
  simp only [WebPicture.spaceCurve, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
    abs_lt]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

omit [NeZero n] in
/-- Strands are framed vertically. -/
theorem exists_framing_of_mem_strand {a b h : ℝ}
    {x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hx : x ∈ WebPicture.strand a b h) :
    ∃ p e : ℝ, 0 < p ∧
      (EuclideanSpace.single (2 : Fin 3) 1 : EuclideanSpace ℝ (Fin 3)) =
        p • x.2.2 + e • x.2.1 :=
  exists_framing_of_mem_framedPoints
    (M := fun _ => EuclideanSpace.single (2 : Fin 3) 1) (fun _ _ => rfl) hx

/-- **The crossing relation.** -/
theorem sum_webVal_eq_zero_of_crossing (hn : 2 ≤ n)
    {W : Fin 3 → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (h : FramedWeb.IsBallMove Skein.halfPlaneOrientation W
      ![WebPicture.crossing 1, WebPicture.crossing (-1), WebPicture.parallel] fun _ => ∅) :
    ((v ^ 2 : Rˣ) : R) * webVal v (W 0) - (((v ^ 2)⁻¹ : Rˣ) : R) * webVal v (W 1) -
      ((((v ^ 2) ^ n : Rˣ) : R) - ((((v ^ 2) ^ n)⁻¹ : Rˣ) : R)) * webVal v (W 2) = 0 := by
  obtain ⟨X, Y, hX, hY, E, hE, hsum⟩ :=
    exists_crossing_diagrams v (VectorCat.isRibbon_twist (R := R) (n := n) v)
  have key : ∀ (i : Fin 3), ∀ x ∈ (![WebPicture.crossing 1, WebPicture.crossing (-1),
      WebPicture.parallel] : Fin 3 → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) i,
      ∃ a b h : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ |h| ≤ 1 ∧ x ∈ WebPicture.strand a b h := by
    intro i x hx
    fin_cases i <;> rcases hx with hx | hx <;>
      exact ⟨_, _, _, by norm_num, by norm_num, by norm_num, hx⟩
  have := sum_webVal_eq_zero_of_ballPictures v hn _ h (fun _ _ => EuclideanSpace.single 2 1)
    (fun _ => contDiff_const) (fun _ _ _ => rfl)
    (fun i x hx _ => by
      obtain ⟨a, b, e, -, -, -, hx'⟩ := key i x hx
      exact exists_framing_of_mem_strand hx')
    (fun i x hx _ => by
      obtain ⟨a, b, e, ha, hb, he, hx'⟩ := key i x hx
      exact abs_lt_three_of_mem_strand ha hb he hx') hX hY E hE hsum
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
  linear_combination this

/-- The framing of the full twist. -/
def twistField (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, -Real.sin (2 * Real.pi * Real.smoothTransition ((t + 1) / 2)),
    Real.cos (2 * Real.pi * Real.smoothTransition ((t + 1) / 2))]

/-- **The twist relation.** -/
theorem sum_webVal_eq_zero_of_twist (hn : 2 ≤ n)
    {W : Fin 2 → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (h : FramedWeb.IsBallMove Skein.halfPlaneOrientation W
      ![WebPicture.twist, WebPicture.straight] fun _ => ∅) :
    webVal v (W 0) -
      ((-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R)) * webVal v (W 1) = 0 := by
  obtain ⟨X, hX, E, hE, hsum⟩ :=
    exists_twist_diagrams v (by omega) (VectorCat.isRibbon_twist (R := R) (n := n) v)
  have hsm : ContDiff ℝ ∞ twistField := by
    have hs : ContDiff ℝ ∞ fun t : ℝ =>
        2 * Real.pi * Real.smoothTransition ((t + 1) / 2) :=
      contDiff_const.mul
        (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · exact contDiff_const
    · exact hs.sin.neg
    · exact hs.cos
  have h2 : ∀ t : ℝ, 2 < |t| → twistField t = EuclideanSpace.single (2 : Fin 3) 1 := by
    intro t ht
    rcases lt_abs.1 ht with ht | ht
    · rw [twistField, Real.smoothTransition.one_of_one_le (by linarith)]
      ext j; fin_cases j <;> simp
    · rw [twistField, Real.smoothTransition.zero_of_nonpos (by linarith)]
      ext j; fin_cases j <;> simp
  have := sum_webVal_eq_zero_of_ballPictures v hn _ h
    ![twistField, fun _ => EuclideanSpace.single 2 1]
    (fun i => by fin_cases i; exacts [hsm, contDiff_const])
    (fun i t ht => by fin_cases i; exacts [h2 t ht, rfl])
    (fun i x hx _ => by
      fin_cases i
      · exact exists_framing_of_mem_framedPoints (fun t _ => by simp [twistField]; rfl) hx
      · exact exists_framing_of_mem_strand hx)
    (fun i x hx _ => by
      fin_cases i
      · obtain ⟨t, -, _, _, _, -, -, rfl⟩ := hx
        simp
      · exact abs_lt_three_of_mem_strand (by norm_num) (by norm_num) (by norm_num) hx)
    hX hX E hE hsum
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linear_combination this

/-- **The trivial knot relation.** -/
theorem sum_webVal_eq_zero_of_unknot (hn : 2 ≤ n)
    {W : Fin 2 → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (h : FramedWeb.IsBallMove Skein.halfPlaneOrientation W ![WebPicture.unknot, ∅] fun _ => ∅) :
    webVal v (W 0) - ((-1) ^ (n - 1) *
      ∑ k ∈ Finset.range n, ((((v ^ 2) ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R)) *
        webVal v (W 1) = 0 := by
  obtain ⟨E, hE, hsum⟩ :=
    exists_unknot_diagrams v (by omega) (VectorCat.isRibbon_twist (R := R) (n := n) v)
  have := sum_webVal_eq_zero_of_ballPictures v hn _ h (fun _ _ => EuclideanSpace.single 2 1)
    (fun _ => contDiff_const) (fun _ _ _ => rfl)
    (fun i x hx _ => by
      fin_cases i
      · exact exists_framing_of_mem_framedPoints
          (M := fun _ => EuclideanSpace.single (2 : Fin 3) 1) (fun _ _ => rfl) hx
      · exact hx.elim)
    (fun i x hx _ => by
      fin_cases i
      · obtain ⟨t, -, _, _, _, -, -, rfl⟩ := hx
        simp only [WebPicture.spaceCurve]
        refine ⟨?_, by simp⟩
        simpa using (Real.abs_sin_le_one (2 * Real.pi * t)).trans_lt (by norm_num : (1 : ℝ) < 3)
      · exact hx.elim) Boundary.isCentred_empty Boundary.isCentred_empty E hE hsum
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linear_combination this

end Skein.SLnCounit

end
