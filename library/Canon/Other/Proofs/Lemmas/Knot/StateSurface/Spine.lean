import Canon.Other.Proofs.Lemmas.Knot.StateSurface.CrossingsDehnHom
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Group
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.SurfaceCover
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoopValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The surface of an adequate state injects on fundamental groups

A Dehn labelling of an adequate code gives values of paths in the complement of the link. Along
the edges of the spine of the open surface these values are, between frames at the circles, free
generators, so only trivial loops of the surface have the value `1`, and no power of a meridian
has the value of a loop of the surface.

## Main results

* `Canon.StateSurface.Crossings.injective_map_openSurfaceMap`
* `Canon.StateSurface.Crossings.eq_zero_of_map_eq_meridianLoop_zpow`
-/

noncomputable section

open Set
open scoped Real
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

/-- Paths map to paths also on classes. -/
theorem map_trans_pathClass {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {a b c : X} (p : Quotient a b) (q : Quotient b c) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
    Path.Homotopic.Quotient.mk_trans]
  rfl

namespace StateSurface.Crossings

open LinkDiagram.Visits (quarterSlot)

variable {D : LinkDiagram} {L : Link} (X : Crossings D L)

/-- A point turned about the upper strand, in the coordinates across it: the offset and the drop
in height. -/
def meridianOffset (t : ℝ) : ℝ × ℝ :=
  (Real.cos (2 * π * t) / 6 + Real.sin (2 * π * t) / 2,
    Real.sin (2 * π * t) / 6 - Real.cos (2 * π * t) / 2)

/-- The turned point keeps its distance from the strand. -/
lemma meridianOffset_sq (t : ℝ) :
    (meridianOffset t).1 ^ 2 + (meridianOffset t).2 ^ 2 = 5 / 18 := by
  simp only [meridianOffset]
  linear_combination (5 / 18 : ℝ) * Real.sin_sq_add_cos_sq (2 * π * t)

/-- The point of space at an offset from the upper strand of a crossing. -/
def nearUpper (c : Fin D.numCrossings) (a : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  planeHeightHomeomorph (X.square c (1 / 2, a.1), 1 + a.2)

/-- A small offset keeps the point in the square. -/
lemma meridianOffset_mem (t : ℝ) :
    ((1 / 2, (meridianOffset t).1) : ℝ × ℝ) ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3 ∧
      |(meridianOffset t).2| < 1 := by
  have h := meridianOffset_sq t
  have h1 : |(meridianOffset t).1| < 1 := abs_lt_of_sq_lt_sq (by nlinarith) zero_le_one
  exact ⟨⟨⟨by norm_num, by norm_num⟩, by linarith [abs_lt.1 h1], by linarith [abs_lt.1 h1]⟩,
    abs_lt_of_sq_lt_sq (by nlinarith) zero_le_one⟩

/-- The turned point is off the link. -/
lemma nearUpper_mem_complement (c : Fin D.numCrossings) (t : ℝ) :
    X.nearUpper c (meridianOffset t) ∈ L.complement := fun h => by
  obtain ⟨i, s, hs, hz⟩ := planeHeight_mem_image_iff.1 h
  obtain ⟨hm, hw⟩ := meridianOffset_mem t
  rcases X.height_square (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hm) hs with
    ⟨h0, e⟩ | ⟨h0, -⟩
  · have h1 : (meridianOffset t).1 = 0 := h0
    have h2 : (meridianOffset t).2 = 0 := by
      simp only [e] at hz
      linarith
    have := meridianOffset_sq t
    rw [h1, h2] at this
    norm_num at this
  · norm_num at h0

/-- The meridian of the upper strand at a crossing through a point of the band. -/
def meridianLoop (c : Fin D.numCrossings) :
    Path (⟨X.nearUpper c (meridianOffset 0), X.nearUpper_mem_complement c 0⟩ : L.complement)
      ⟨X.nearUpper c (meridianOffset 0), X.nearUpper_mem_complement c 0⟩ where
  toFun t := ⟨X.nearUpper c (meridianOffset t), X.nearUpper_mem_complement c t⟩
  continuous_toFun := by
    have := X.continuous_square c
    unfold nearUpper meridianOffset
    fun_prop
  source' := by simp
  target' := by simp [meridianOffset]

/-- Where the meridian starts, as a point of the surface. -/
def meridianStart (c : Fin D.numCrossings) : X.openStateSurface :=
  ⟨X.cornerPoint c true (2 / 3) (1 / 2), by
    have h := cornerPoint_coord_mem (σ := true) (s := 2 / 3) (z := 1 / 2)
      ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [cornerPoint_eq_bandPoint]
    exact X.bandPoint_mem_openStateSurface h.1 (by norm_num)⟩

/-- The meridian starts on the surface. -/
lemma openSurfaceMap_meridianStart (c : Fin D.numCrossings) :
    X.openSurfaceMap (X.meridianStart c) =
      ⟨X.nearUpper c (meridianOffset 0), X.nearUpper_mem_complement c 0⟩ := by
  refine Subtype.ext ?_
  show planeHeightHomeomorph (X.cornerPoint c true (2 / 3) (1 / 2)) = _
  simp only [nearUpper, cornerPoint, meridianOffset, side, if_true, mul_zero, Real.cos_zero,
    Real.sin_zero]
  norm_num

variable {G : Type} [Group G] {R : Fin D.numCrossings × Fin 4 → G} {φ : ℝ × ℝ → G}
  {Φ : ∀ {a b : L.complement}, Quotient a b → G}

/-- Values of paths in the complement of the link that follow a Dehn labelling: `1` on paths seen
from above, quotients of face labels on paths seen from below and of the labels between the
strands on paths through a square there. -/
structure IsDehnValue (R : Fin D.numCrossings × Fin 4 → G) (φ : ℝ × ℝ → G)
    (Φ : ∀ {a b : L.complement}, Quotient a b → G) : Prop where
  faceLabel : X.toVisits.IsFaceLabel R φ
  mul : ∀ {a b c : L.complement} (p : Quotient a b) (q : Quotient b c),
    Φ (p.trans q) = Φ q * Φ p
  upper : ∀ {a b : L.complement} (p : Path a b), range p ⊆ L.upperRegion → Φ (cls p) = 1
  lower : ∀ {a b : L.complement} (p : Path a b), a ∈ L.upperRegion → b ∈ L.upperRegion →
    range p ⊆ L.lowerRegion → Φ (cls p) = φ (groundPoint b.1) * (φ (groundPoint a.1))⁻¹
  between : ∀ c {a b : L.complement} (p : Path a b), a ∈ L.upperRegion → b ∈ L.upperRegion →
    range p ⊆ (X.crossChart c).between →
    Φ (cls p) = (X.crossChart c).bridgeLabel R b * ((X.crossChart c).bridgeLabel R a)⁻¹

/-- A Dehn labelling of a connected code has values of paths. -/
theorem exists_isDehnValue (hconn : D.toUnorientedDiagram.IsConnected)
    (hface : ∀ x, R (D.turn (D.edge x)) = R x)
    (hdehn : ∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹) :
    ∃ (φ : ℝ × ℝ → G) (Φ : ∀ {a b : L.complement}, Quotient a b → G), X.IsDehnValue R φ Φ := by
  have : PathConnectedSpace ↥L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement
  have hU := L.isSimplyConnected_upperRegion
  obtain ⟨x₀, hx₀⟩ := hU.nonempty
  obtain ⟨φ, ψ, hφ, hψl, hψb⟩ := X.exists_dehnHom hconn hface hdehn hx₀
  obtain ⟨Φ, hΦ, hval⟩ := exists_pathValue_of_edgeLoops hU.isPathConnected hx₀ ψ
  refine ⟨φ, Φ, hφ, hΦ, fun p hp => ?_, fun p ha hb hp => ?_, fun c _ _ p ha hb hp => ?_⟩
  · obtain ⟨γ, hγ, e⟩ := hval p (hp ⟨0, p.source⟩) (hp ⟨1, p.target⟩)
    refine e.trans ?_
    rw [IsEdgeLoop.eq_one hU (hγ.mono hp) hU ((inter_self L.upperRegion).symm ▸
      (⟨p, fun t => hp ⟨t, rfl⟩⟩ : JoinedIn L.upperRegion _ _)), map_one]
  · obtain ⟨γ, hγ, e⟩ := hval p ha hb
    exact e.trans (hψl _ _ γ (hγ.mono hp))
  · obtain ⟨γ, hγ, e⟩ := hval p ha hb
    exact e.trans (hψb c _ _ γ (hγ.mono hp))

variable {X}

/-- The value of a reversed path is inverse. -/
theorem IsDehnValue.symm (h : X.IsDehnValue R φ Φ) {a b : L.complement} (p : Quotient a b) :
    Φ p.symm = (Φ p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.mul, Path.Homotopic.Quotient.trans_symm, value_refl_eq_one h.mul]

variable (hfree : ∀ i, ∃ x, X.comp x = i)
include hfree

/-- The value of a path from the centre of a circle to a point of a band near its end on it. -/
theorem IsDehnValue.exists_cornerPath (h : X.IsDehnValue R φ Φ)
    (hA : D.toUnorientedDiagram.IsAAdequate) (c : Fin D.numCrossings) (σ : Bool) {s z : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hz : |z| < 1) (hq : X.cornerPoint c σ s z ∈ X.openStateSurface) :
    ∃ p : Path ((X.surfaceCover hfree hA).centre ⟦cornerSlot c σ⟧) ⟨_, hq⟩,
      range p ⊆ (X.surfaceCover hfree hA).piece ⟦cornerSlot c σ⟧ ∧
        X.openSurfaceMap ⟨_, hq⟩ ∈ L.upperRegion ∧
        Φ (cls (p.map X.openSurfaceMap.continuous)) =
          R (c, if σ then 1 else 3) *
            (φ (X.centrePoint (⟦cornerSlot c σ⟧ : Vertex D).out).1)⁻¹ := by
  let f := X.openSurfaceMap
  have hupper : ∀ q : X.openStateSurface, (∀ i t, L.shadow i t ≠ q.1.1) → f q ∈ L.upperRegion :=
    fun q h i t ho => h i t (ho.1.trans (groundPoint_planeHeightHomeomorph q.1).1)
  have hground : ∀ q : X.openStateSurface, groundPoint (f q).1 = q.1.1 := fun q =>
    (groundPoint_planeHeightHomeomorph q.1).1
  have hoff : ∀ c {u : ℝ × ℝ}, u ∈ outerSquare → u.1 ≠ 0 → u.2 ≠ 0 →
      ∀ i t, L.shadow i t ≠ X.square c u := fun c u hu h1 h2 i t h => by
    rcases X.height_square hu h with ⟨e, -⟩ | ⟨e, -⟩
    exacts [h2 e, h1 e]
  obtain ⟨hf, hY, -, hne⟩ := X.centrePoint_mem hfree (⟦cornerSlot c σ⟧ : Vertex D).out
  obtain ⟨p, hp⟩ := exists_path_of_joinedIn (Y := X.openStateSurface)
    (X.exists_path_centre_cornerPoint hfree (X.stateCircle_out hfree (cornerSlot c σ)).symm hs hz)
    (fun q hq => hq.1.2) hY hq
  have hb := cornerPoint_coord_mem (σ := σ) (s := s) (Ioc_subset_Icc_self hs) hz.le
  obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
  have hpos : ∀ a : ℝ, 0 < a → 0 < side σ * (side σ * s * a / 2) := fun a ha => by
    rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, side_mul_side, one_mul]
    exact div_pos (mul_pos hs.1 ha) two_pos
  have h1 := hpos (1 + z) (by linarith)
  have h2 := hpos (1 - z) (by linarith)
  have hu1 : side σ * s * (1 + z) / 2 ≠ 0 := fun e => by simp [e] at h1
  have hu2 : side σ * s * (1 - z) / 2 ≠ 0 := fun e => by simp [e] at h2
  have huq : f ⟨_, hq⟩ ∈ L.upperRegion := hupper _
    (hoff c (mem_outerSquare_of_norm_le (abs_add_abs_le_of_mem_band hb.1)) hu1 hu2)
  refine ⟨p, fun q hq' => (hp hq').1.1, huq, ?_⟩
  refine (h.lower (p.map f.continuous) (hupper _ hne) huq ?_).trans ?_
  · rintro _ ⟨t, rfl⟩
    exact X.openSurfaceMap_mem_lowerRegion (hp ⟨t, rfl⟩).2
  have hu := mem_openSquare_of_mem_band hb.1
  rw [hground, hground]
  show φ (X.toVisits.scaledChart X.radius c _) * _ = _
  rw [X.faceLabel_scaledChart c h.faceLabel hu hu1 hu2]
  have d1 : decide (0 < side σ * s * (1 + z) / 2) = σ := by
    cases σ <;> simp only [side, if_true, Bool.false_eq_true, if_false] at h1 ⊢
    exacts [decide_eq_false (by linarith), decide_eq_true (by linarith)]
  have d2 : decide (side σ * s * (1 - z) / 2 < 0) = !σ := by
    cases σ <;> simp only [side, if_true, Bool.false_eq_true, if_false] at h2 ⊢
    exacts [decide_eq_true (by linarith), decide_eq_false (by linarith)]
  rw [d1, d2]
  cases σ <;> rfl

/-- Along an edge of the spine the value is, between the frames of the circles, the inverse of a
generator. -/
theorem IsDehnValue.exists_edgePath (h : X.IsDehnValue R φ Φ)
    (hA : D.toUnorientedDiagram.IsAAdequate) {κ : Fin D.numCrossings × Fin 4 → G}
    {ι : FreeGroup (Fin D.numCrossings) →* G}
    (hdehn : ∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹)
    (hκ : ∀ x y, D.toUnorientedDiagram.circleAt x = D.toUnorientedDiagram.circleAt y → κ x = κ y)
    (hedge : ∀ c, (R (c, 0))⁻¹ * R (c, 1) = κ (c, 3) * (ι (FreeGroup.of c))⁻¹ * (κ (c, 0))⁻¹)
    (c : Fin D.numCrossings) :
    let C := X.surfaceCover hfree hA
    ∃ (p : Path (C.centre (C.src c)) (C.middle c)) (q : Path (C.middle c) (C.centre (C.tgt c))),
      range p ⊆ C.piece (C.src c) ∧ range q ⊆ C.piece (C.tgt c) ∧
        Φ ((cls (p.trans q)).map X.openSurfaceMap) =
          φ (X.centrePoint (C.tgt c).out).1 * κ (C.tgt c).out * (ι (FreeGroup.of c))⁻¹ *
            (φ (X.centrePoint (C.src c).out).1 * κ (C.src c).out)⁻¹ := by
  intro C
  let f := X.openSurfaceMap
  have hκout : ∀ x, κ (Quotient.mk (D.toUnorientedDiagram.stateSetoid ∅) x).out = κ x := fun x =>
    hκ _ _ (UnorientedDiagram.circleAt_eq_iff_stateSetoid.2 (Quotient.mk_out x))
  have hquarter : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := ⟨by norm_num, le_rfl⟩
  have hmem : ∀ σ, X.cornerPoint c σ (1 / 4) 0 ∈ X.openStateSurface := fun σ =>
    (X.gateSet_subset c true (X.joinedIn_gateSet c hquarter).target_mem).1
  obtain ⟨p, hp, hpu, hpv⟩ : ∃ p : Path (C.centre (C.src c)) (C.middle c),
      range p ⊆ C.piece (C.src c) ∧ f (C.middle c) ∈ L.upperRegion ∧
        Φ (cls (p.map f.continuous)) = R (c, 1) * (φ (X.centrePoint (C.src c).out).1)⁻¹ :=
    h.exists_cornerPath hfree hA c true (s := 1 / 4) (z := 0) ⟨by norm_num, by norm_num⟩
      (by norm_num) (hmem true)
  obtain ⟨q, hq, hqu, hqv⟩ :
      ∃ q : Path (C.centre (C.tgt c)) ⟨X.cornerPoint c false (1 / 4) 0, hmem false⟩,
      range q ⊆ C.piece (C.tgt c) ∧ f ⟨_, hmem false⟩ ∈ L.upperRegion ∧
        Φ (cls (q.map f.continuous)) = R (c, 3) * (φ (X.centrePoint (C.tgt c).out).1)⁻¹ :=
    h.exists_cornerPath hfree hA c false (s := 1 / 4) (z := 0) ⟨by norm_num, by norm_num⟩
      (by norm_num) (hmem false)
  obtain ⟨m, hm⟩ : ∃ m : Path (C.middle c) ⟨X.cornerPoint c false (1 / 4) 0, hmem false⟩,
      range m ⊆ Subtype.val ⁻¹' X.gateSet c :=
    exists_path_of_joinedIn (X.joinedIn_gateSet c (σ := false) hquarter)
      ((X.gateSet_subset c true).trans inter_subset_left) (hmem true) (hmem false)
  refine ⟨p, m.trans q.symm, hp, ?_, ?_⟩
  · rw [Path.trans_range, Path.symm_range]
    exact union_subset (hm.trans fun r hr => (C.gate_subset c hr).2) hq
  have hmv : Φ (cls (m.map f.continuous)) = R (c, 2) * (R (c, 1))⁻¹ := by
    have hcoord : ∀ (r : X.openStateSurface) (w : (ℝ × ℝ) × ℝ), w ∈ band → |w.2| < 1 →
        X.bandPoint c w = r.1 →
        f r ∈ (X.crossChart c).between ∧ (X.crossChart c).bridgeLabel R (f r) =
          if w.1.2 < 0 then R (c, 2) * (R (c, 1))⁻¹ else 1 := by
      intro r w hw hz e
      obtain ⟨g1, g2⟩ := groundPoint_planeHeightHomeomorph r.1
      obtain ⟨hb, hcoord⟩ := X.mem_between c (q := f r) (mem_openSquare_of_mem_band hw)
        (g1.trans (by rw [← e]; rfl)) (by
          show |planeHeightHomeomorph r.1 2| < 1
          rw [g2, ← e]
          exact hz)
      exact ⟨hb, X.bridgeLabel_eq c R hcoord⟩
    rw [h.between c (m.map f.continuous) hpu hqu ?_]
    · have hb := fun σ => (cornerPoint_coord_mem (σ := σ) (s := 1 / 4) (z := 0)
        ⟨by norm_num, by norm_num⟩ (by norm_num)).1
      rw [(hcoord ⟨_, hmem false⟩ _ (hb false) (by norm_num) rfl).2,
        (hcoord (C.middle c) _ (hb true) (by norm_num) rfl).2]
      norm_num [side]
    · rintro _ ⟨t, rfl⟩
      obtain ⟨w, ⟨hw, -, hz⟩, e⟩ := hm ⟨t, rfl⟩
      exact (hcoord (m t) w hw hz e).1
  show Φ ((cls (p.trans (m.trans q.symm))).map f) = _
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, map_trans_pathClass,
    map_trans_pathClass, h.mul, h.mul, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map, hpv, hmv]
  have hsymm : Φ (cls (q.symm.map f.continuous)) = (Φ (cls (q.map f.continuous)))⁻¹ := by
    rw [← h.symm, ← Path.Homotopic.Quotient.mk_symm, Path.map_symm]
  rw [hsymm, hqv]
  simp only [C, surfaceCover, hκout, cornerSlot, if_true, Bool.false_eq_true, if_false]
  have h01 : κ (c, 0) = κ (c, 1) :=
    hκ _ _ (UnorientedDiagram.circleAt_eq_iff_stateSetoid.2
      (.rel _ _ (Or.inr (by simp [UnorientedDiagram.smoothPartner]))))
  have h20 : R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹ := hdehn c
  rw [show (ι (FreeGroup.of c))⁻¹ = (κ (c, 3))⁻¹ * ((R (c, 0))⁻¹ * R (c, 1)) * κ (c, 1) by
    rw [hedge, h01]; group, h20]
  group

omit hfree

/-- The value of the meridian at the upper strand. -/
theorem IsDehnValue.meridianLoop (h : X.IsDehnValue R φ Φ) (c : Fin D.numCrossings) :
    Φ (cls (X.meridianLoop c)) = R (c, 1) * (R (c, 2))⁻¹ := by
  let μ := X.meridianLoop c

  let τ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hpt : ∀ t : ℝ, groundPoint (X.nearUpper c (meridianOffset t)) =
      X.square c (1 / 2, (meridianOffset t).1) ∧
      X.nearUpper c (meridianOffset t) 2 = 1 + (meridianOffset t).2 := fun t =>
    groundPoint_planeHeightHomeomorph _
  have htrig : ∀ t : ℝ, t ∈ Icc 0 (3 / 4) → (meridianOffset t).2 ≤ 0 →
      (meridianOffset t).1 ≠ 0 := by
    intro t ⟨t0, t1⟩ hw hv
    simp only [meridianOffset] at hw hv
    have hsq := Real.sin_sq_add_cos_sq (2 * π * t)
    have hsin : Real.sin (2 * π * t) ≤ 0 := by linarith
    rcases le_total t (1 / 2) with h | h
    · have h0 := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * t) (by positivity)
        (by nlinarith [Real.pi_pos])
      have hs : Real.sin (2 * π * t) = 0 := le_antisymm hsin h0
      rw [hs] at hv hsq
      nlinarith
    · have hc : Real.cos (2 * π * t) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      nlinarith
  have htrig' : ∀ t : ℝ, t ∈ Icc (3 / 4) 1 → (meridianOffset t).2 < 0 := by
    intro t ⟨t0, t1⟩
    simp only [meridianOffset]
    have hsq := Real.sin_sq_add_cos_sq (2 * π * t)
    have hc : 0 ≤ Real.cos (2 * π * t) := by
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    have hs : Real.sin (2 * π * t) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    nlinarith
  have hupμ : ∀ t : unitInterval, (t : ℝ) ≤ 3 / 4 → μ t ∈ L.upperRegion := by
    rintro t ht i s ⟨hs, hz⟩
    change L.shadow i s = groundPoint (X.nearUpper c (meridianOffset t)) at hs
    change X.nearUpper c (meridianOffset t) 2 ≤ _ at hz
    rw [(hpt _).1] at hs
    rw [(hpt _).2] at hz
    rcases X.height_square (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      (meridianOffset_mem t).1) hs with ⟨h0, e⟩ | ⟨h0, -⟩
    · exact htrig t ⟨t.2.1, ht⟩ (by linarith) h0
    · norm_num at h0
  have hbetμ : ∀ t : unitInterval, 3 / 4 ≤ (t : ℝ) → μ t ∈ (X.crossChart c).between ∧
      (X.crossChart c).bridgeLabel R (μ t) =
        if (meridianOffset t).1 < 0 then R (c, 2) * (R (c, 1))⁻¹ else 1 := by
    intro t ht
    obtain ⟨hm, hw⟩ := meridianOffset_mem t
    obtain ⟨hb, hcoord⟩ := X.mem_between c (q := μ t) hm (hpt t).1 (by
      show |X.nearUpper c (meridianOffset t) 2| < 1
      rw [(hpt t).2, abs_lt]
      constructor <;> linarith [abs_lt.1 hw, htrig' t ⟨ht, t.2.2⟩])
    exact ⟨hb, X.bridgeLabel_eq c R hcoord⟩
  have hone : μ 1 ∈ L.upperRegion := by
    rw [μ.target, ← μ.source]
    exact hupμ 0 (by norm_num)
  have hcut : cls μ = ((cls (μ.subpath 0 τ)).trans (cls (μ.subpath τ 1))).cast
      μ.source.symm μ.target.symm := by
    rw [← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath μ 0 τ 1⟩,
          Path.subpath_zero_one]
    rfl
  have hcast : ∀ {a a' b b' : L.complement} (p : Quotient a b) (ha : a' = a) (hb : b' = b),
      Φ (p.cast ha hb) = Φ p := by
    rintro a a' b b' p rfl rfl
    simp
  show Φ (cls μ) = _
  rw [hcut, hcast, h.mul, h.upper (μ.subpath 0 τ) ?_, mul_one,
    h.between c (μ.subpath τ 1) (hupμ τ le_rfl) hone ?_, (hbetμ τ le_rfl).2,
    (hbetμ 1 (by norm_num)).2]
  · have e1 : (meridianOffset ((1 : unitInterval) : ℝ)).1 = 1 / 6 := by simp [meridianOffset]
    have e2 : (meridianOffset (τ : ℝ)).1 = -1 / 2 := by
      simp only [meridianOffset, τ]
      rw [show 2 * π * (3 / 4 : ℝ) = π + π / 2 by ring, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two]
      simp
    rw [e1, e2]
    norm_num
  · rintro _ ⟨t, rfl⟩
    refine (hbetμ _ ?_).1
    show 3 / 4 ≤ (1 - (t : ℝ)) * (3 / 4) + (t : ℝ) * 1
    nlinarith [t.2.1, t.2.2]
  · rintro _ ⟨t, rfl⟩
    refine hupμ _ ?_
    show (1 - (t : ℝ)) * 0 + (t : ℝ) * (3 / 4) ≤ 3 / 4
    nlinarith [t.2.1, t.2.2]

variable (X)

/-- The open surface injects on fundamental groups and no non-zero power of a meridian is a loop
in it. -/
theorem injective_map_and_meridian (hfree : ∀ i, ∃ x, X.comp x = i)
    (hP : D.toUnorientedDiagram.IsPlanar) (hA : D.toUnorientedDiagram.IsAAdequate)
    (hconn : D.toUnorientedDiagram.IsConnected) [Nonempty (Fin D.numCrossings)] :
    (∀ x, Function.Injective (FundamentalGroup.map X.openSurfaceMap x)) ∧
      ∀ c (j : ℤ) (g : FundamentalGroup X.openStateSurface (X.meridianStart c)),
        FundamentalGroup.mapOfEq X.openSurfaceMap (X.openSurfaceMap_meridianStart c) g =
          FundamentalGroup.fromPath (cls (X.meridianLoop c)) ^ j → j = 0 := by
  obtain ⟨G, _, R, κ, ι, hι, hface, hdehn, hκ, hedge, hmer⟩ :=
    UnorientedDiagram.IsPlanar.exists_dehnLabels hP hA
  obtain ⟨φ, Φ, h⟩ := X.exists_isDehnValue hconn hface hdehn
  have : PathConnectedSpace X.openStateSurface :=
    isPathConnected_iff_pathConnectedSpace.1 (X.isPathConnected_openStateSurface hfree hA hconn)
  let C := X.surfaceCover hfree hA
  let f := X.openSurfaceMap
  let κ' : Vertex D → G := fun v => φ (X.centrePoint v.out).1 * κ v.out
  let Φ' : ∀ {a b : X.openStateSurface}, Quotient a b → G := fun p => Φ (p.map f)
  have hΦ' : ∀ {a b c : X.openStateSurface} (p : Quotient a b) (q : Quotient b c),
      Φ' (p.trans q) = Φ' q * Φ' p := fun p q =>
    (congrArg Φ (map_trans_pathClass f p q)).trans (h.mul _ _)
  have hedges : ∀ e, ∃ (p : Path (C.centre (C.src e)) (C.middle e))
      (q : Path (C.middle e) (C.centre (C.tgt e))), range p ⊆ C.piece (C.src e) ∧
        range q ⊆ C.piece (C.tgt e) ∧
        Φ' (cls (p.trans q)) = κ' (C.tgt e) * (ι (FreeGroup.of e))⁻¹ * (κ' (C.src e))⁻¹ :=
    fun e => h.exists_edgePath hfree hA hdehn hκ hedge e
  have hℓ : Function.Injective (FreeGroup.lift fun e => (ι (FreeGroup.of e))⁻¹) := by
    have h : FreeGroup.lift (fun e => (ι (FreeGroup.of e))⁻¹) =
        ι.comp (FreeGroup.lift fun e => (FreeGroup.of e)⁻¹) :=
      FreeGroup.ext_hom _ _ fun e => by simp
    have hinv : ∀ w : FreeGroup (Fin D.numCrossings),
        FreeGroup.lift (fun e => (FreeGroup.of e)⁻¹)
          (FreeGroup.lift (fun e => (FreeGroup.of e)⁻¹) w) = w := fun w =>
      DFunLike.congr_fun (FreeGroup.ext_hom
        ((FreeGroup.lift fun e => (FreeGroup.of e)⁻¹).comp (FreeGroup.lift fun e =>
            (FreeGroup.of e)⁻¹))
        (MonoidHom.id _) fun e => by simp) w
    rw [h]
    exact hι.comp (Function.LeftInverse.injective hinv)
  refine ⟨fun x => (injective_iff_map_eq_one _).2 fun g hg => ?_, fun c j g hg => ?_⟩
  · refine C.eq_refl_of_value_eq_one (Φ := Φ') hΦ' hedges hℓ g ?_
    show Φ (Path.Homotopic.Quotient.map g f) = 1
    exact (congrArg Φ hg).trans (value_refl_eq_one h.mul _)
  -- the meridian, seen from the centre of the circle of the upper corner
  by_contra hj
  let val : FundamentalGroup ↥L.complement
      ⟨X.nearUpper c (meridianOffset 0), X.nearUpper_mem_complement c 0⟩ →* G :=
    MonoidHom.mk' (fun p => Φ p) fun p q => h.mul q p
  set v : Vertex D := ⟦cornerSlot c true⟧
  obtain ⟨η, hηv⟩ : ∃ η : Path (C.centre v) (X.meridianStart c),
      Φ (cls (η.map f.continuous)) = R (c, 1) * (φ (X.centrePoint v.out).1)⁻¹ :=
    let ⟨η, _, _, e⟩ := h.exists_cornerPath hfree hA c true (s := 2 / 3) (z := 1 / 2)
      ⟨by norm_num, by norm_num⟩ (by norm_num) (X.meridianStart c).2
    ⟨η, e⟩
  obtain ⟨w, hw, -⟩ := C.exists_word (Φ := Φ') hΦ' hedges v
    (((cls η).trans (g : Quotient (X.meridianStart c) (X.meridianStart c))).trans (cls η).symm)
  have hg' : Φ' (g : Quotient (X.meridianStart c) (X.meridianStart c)) =
      (R (c, 1) * (R (c, 2))⁻¹) ^ j := by
    rw [← h.meridianLoop c]
    show _ = val (FundamentalGroup.fromPath (cls (X.meridianLoop c))) ^ j
    rw [← map_zpow, ← hg, FundamentalGroup.mapOfEq_apply]
    show Φ (Path.Homotopic.Quotient.map g f) = Φ _
    generalize Path.Homotopic.Quotient.map g f = p
    have h : ∀ {a a' : L.complement} (p : Quotient a a) (ha : a' = a),
        Φ (p.cast ha ha) = Φ p := by
      rintro a a' p rfl
      simp
    exact (h p _).symm
  rw [hΦ', hΦ', hg'] at hw
  have hs : Φ' (cls η).symm = (Φ' (cls η))⁻¹ := by
    rw [← Path.Homotopic.Quotient.mk_symm]
    show Φ ((cls η.symm).map f) = (Φ ((cls η).map f))⁻¹
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map, ← h.symm,
      ← Path.Homotopic.Quotient.mk_symm, Path.map_symm]
  have hη : Φ' (cls η) = R (c, 1) * (φ (X.centrePoint v.out).1)⁻¹ := hηv
  rw [hs, hη] at hw
  have hout : κ v.out = κ (c, 1) :=
    hκ _ _ (UnorientedDiagram.circleAt_eq_iff_stateSetoid.2 (Quotient.mk_out _))
  simp only [κ', hout] at hw
  refine hmer c (-j) (FreeGroup.lift (fun e => (FreeGroup.of e)⁻¹) w) (neg_ne_zero.2 hj) ?_
  have hlift : FreeGroup.lift (fun e => (ι (FreeGroup.of e))⁻¹) w =
      ι (FreeGroup.lift (fun e => (FreeGroup.of e)⁻¹) w) :=
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun e => (ι (FreeGroup.of e))⁻¹)
      (ι.comp (FreeGroup.lift fun e => (FreeGroup.of e)⁻¹)) fun e => by simp) w
  rw [← hlift]
  set W := FreeGroup.lift (fun e => (ι (FreeGroup.of e))⁻¹) w
  set b := φ (X.centrePoint v.out).1
  calc ((R (c, 1))⁻¹ * R (c, 2)) ^ (-j)
      = ((R (c, 1))⁻¹ * (R (c, 1) * (R (c, 2))⁻¹) * ((R (c, 1))⁻¹)⁻¹) ^ j := by
        rw [zpow_neg, ← inv_zpow]
        group
    _ = (R (c, 1))⁻¹ * (R (c, 1) * (R (c, 2))⁻¹) ^ j * R (c, 1) := by rw [conj_zpow, inv_inv]
    _ = b⁻¹ * ((R (c, 1) * b⁻¹)⁻¹ * ((R (c, 1) * (R (c, 2))⁻¹) ^ j * (R (c, 1) * b⁻¹))) * b := by
        group
    _ = κ (c, 1) * W * (κ (c, 1))⁻¹ := by rw [hw]; group

/-- The open surface injects on fundamental groups. -/
theorem injective_map_openSurfaceMap (hfree : ∀ i, ∃ x, X.comp x = i)
    (hP : D.toUnorientedDiagram.IsPlanar) (hA : D.toUnorientedDiagram.IsAAdequate)
    (hconn : D.toUnorientedDiagram.IsConnected) [Nonempty (Fin D.numCrossings)]
    (x : X.openStateSurface) :
    Function.Injective (FundamentalGroup.map X.openSurfaceMap x) :=
  (X.injective_map_and_meridian hfree hP hA hconn).1 x

/-- A loop of the open surface at a point of a band is no non-zero power of the meridian there. -/
theorem eq_zero_of_map_eq_meridianLoop_zpow (hfree : ∀ i, ∃ x, X.comp x = i)
    (hP : D.toUnorientedDiagram.IsPlanar) (hA : D.toUnorientedDiagram.IsAAdequate)
    (hconn : D.toUnorientedDiagram.IsConnected) [Nonempty (Fin D.numCrossings)]
    (c : Fin D.numCrossings) {j : ℤ}
    {g : FundamentalGroup X.openStateSurface (X.meridianStart c)}
    (h : FundamentalGroup.mapOfEq X.openSurfaceMap (X.openSurfaceMap_meridianStart c) g =
      FundamentalGroup.fromPath (cls (X.meridianLoop c)) ^ j) : j = 0 :=
  (X.injective_map_and_meridian hfree hP hA hconn).2 c j g h

end StateSurface.Crossings

end Canon
