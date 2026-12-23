/-
Banded graphs in the plane and in the annulus, as examples.
-/
import Canon.Lemmas.Skein.LadderGraph
import Canon.Lemmas.Skein.RingGraph
import Canon.Lemmas.Skein.Algebra
import Canon.Skein.StripGraph

/-!
# Examples of banded graphs

* `Skein.StripGraphExamples.ladder n`: two boxes in the plane joined by `n ≤ 3` rungs.
* `Skein.StripGraphExamples.ring`: the loop of the round open annulus.
* `Skein.StripGraphExamples.dumbbell`: two loops in the plane joined by a stick.
* `Skein.StripGraphExamples.isColouredSkein_zero_iff`,
  `Skein.StripGraphExamples.exists_isColouredSkein_ring`: the skeins of a graph coloured by zeros
  and of the loop of the annulus coloured one.
-/

noncomputable section

namespace Skein.StripGraphExamples

open scoped Manifold ContDiff
open Set LadderGraph StripGraph

/-- Two boxes joined by `n ≤ 3` straight parallel strips. -/
def ladder (n : ℕ) (hn : n ≤ 3) : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 n where
  ends _ b := if b then 1 else 0
  disc v := side (4 * n) (decide (v = 1))
  strip e := rung (4 * e)
  valence_le := by interval_cases n <;> decide
  disc_homeomorph _ := side_homeomorph (by positivity) _
  disjoint_disc v w h := disjoint_side _ (by revert v w h; decide)
  contMDiffOn_strip _ := contMDiffOn_rung _
  mfderivWithin_strip_injective _ := mfderivWithin_rung_injective _
  strip_injective e e' q hq q' hq' h := (rung_eq_rung hq hq' h).imp_left Fin.ext
  strip_inter_disc e v := by
    have he : (4 * (e : ℕ) : ℝ) ≤ 4 * n := by
      have : (e : ℕ) ≤ n := e.2.le
      gcongr
    rw [rung_inter_side (by positivity) he]
    fin_cases v <;> simp

/-- The loop of the round annulus: its vertex is the right half ring and its strip the left
one. -/
def ring : StripGraph RingGraph.region 1 1 where
  ends _ _ := 0
  disc _ := RingGraph.half true '' (Icc 0 1 ×ˢ Icc (-1) 1)
  strip _ := RingGraph.half false
  valence_le := by decide
  disc_homeomorph _ := RingGraph.nonempty_homeomorph_image_half true
  disjoint_disc v w h := absurd (Subsingleton.elim v w) h
  contMDiffOn_strip _ := (RingGraph.contMDiff_half false).contMDiffOn
  mfderivWithin_strip_injective _ := RingGraph.mfderivWithin_half_injective false
  strip_injective e e' q hq q' hq' h :=
    ⟨Subsingleton.elim e e', (RingGraph.half_eq_half hq.1 hq'.1 h).1⟩
  strip_inter_disc e v := by
    rw [RingGraph.image_half_inter]
    exact Set.ext fun x => exists_congr fun b => (and_iff_right (Subsingleton.elim _ _)).symm

/-- The support of the loop is the closed ring. -/
theorem support_ring :
    ring.support =
      {x : RingGraph.region | ‖(x : EuclideanSpace ℝ (Fin 2))‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)} := by
  rw [← RingGraph.image_union, support]
  simp [ring, iUnion_const]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ}

/-- The only state of a graph coloured by zeros is the empty set. -/
theorem isState_zero_iff (G : StripGraph F nV nE) (D : Fin nE → TemperleyLiebB.Diagram 0 0)
    (C : Set F) : G.IsState (fun _ => 0) D C ↔ C = ∅ := by
  constructor
  · intro hC
    refine eq_empty_of_forall_notMem fun x hx => ?_
    rcases hC.1 hx with hd | hs
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hd
      obtain ⟨_, _, _, _, _, k, -⟩ := hC.2.2.2 v x ⟨hx, hv⟩
      exact k.elim0
    · obtain ⟨e, he⟩ := mem_iUnion.1 hs
      obtain ⟨a, -⟩ := hC.2.2.1 e x ⟨hx, he⟩
      exact a.elim (·.elim0) (·.elim0)
  · rintro rfl
    exact ⟨empty_subset _, fun e b => by simp, fun e x hx => hx.1.elim, fun v x hx => hx.1.elim⟩

/-- A graph coloured by zeros is the unit of the skein algebra, the empty link. -/
theorem isColouredSkein_zero_iff [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (G : StripGraph F nV nE)
    (x : SkeinModule (thickenedOrientation o) ℂ A) :
    G.IsColouredSkein o A (fun _ => 0) x ↔ x = 1 := by
  have key : ∀ L : (∀ _ : Fin nE, TemperleyLiebB.Diagram 0 0) →
      FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (∀ D, (L D : Set (F × ℝ)) = ∅) →
      (∑ D, (∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) 0).repr
          (TemperleyLiebB.jonesWenzl ℂ _ 0) (D e)) •
        SkeinModule.mk (thickenedOrientation o) ℂ A (L D)) = 1 := by
    intro L hL
    have : Subsingleton (TemperleyLiebB.Diagram 0 0) :=
      ⟨fun a b => Subtype.ext (funext fun i => i.elim (·.elim0) (·.elim0))⟩
    rw [Fintype.sum_subsingleton _ (fun _ => TemperleyLiebB.Diagram.id 0),
      show L _ = ∅ from SetLike.coe_injective ((hL _).trans (by simp)),
      Finset.prod_eq_one fun e _ => ?_, one_smul]
    · rfl
    · show (Finsupp.single (TemperleyLiebB.Diagram.id 0) (1 : ℂ)) (TemperleyLiebB.Diagram.id 0) = 1
      exact Finsupp.single_eq_same
  constructor
  · rintro ⟨L, hL, rfl⟩
    refine key L fun D => ?_
    obtain ⟨C, hC, hLC⟩ := hL D
    rw [hLC, (isState_zero_iff G D C).1 hC]
    simp
  · rintro rfl
    exact ⟨fun _ => ∅, fun D => ⟨∅, (isState_zero_iff G D ∅).2 rfl, by simp⟩,
      (key _ fun _ => by simp).symm⟩

/-- The vertex of a loop has two half-edges. -/
theorem card_halfEdges_ring : (ring.halfEdges 0).card = 2 := by
  simp only [halfEdges, ring]; decide

/-- The core circle is a state of the loop coloured one. -/
theorem isState_ring_core :
    ring.IsState (fun _ => 1) (fun _ => TemperleyLiebB.Diagram.id 1) RingGraph.core := by
  have hc : cableCentre 1 0 = 0 := by norm_num [cableCentre]
  have hnorm : ∀ (b : Bool) (q : ℝ × ℝ), RingGraph.half b q ∈ RingGraph.core ↔ q.2 = 0 :=
    fun b q => by
      show ‖RingGraph.halfPlane b q‖ = 2 ↔ _
      rw [RingGraph.norm_halfPlane, ← RingGraph.radius_zero]
      exact RingGraph.radius_strictMono.injective.eq_iff
  have hline : ∀ b, RingGraph.core ∩ RingGraph.half b '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      RingGraph.half b '' (Icc 0 1 ×ˢ {0}) := by
    intro b
    ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      exact ⟨q, ⟨hq.1, (hnorm b q).1 hx⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hnorm b q).2 hq.2, q, ⟨hq.1, by rw [show q.2 = 0 from hq.2]; norm_num⟩, rfl⟩
  have hcomp : ∀ b, ∀ x ∈ RingGraph.half b '' (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}),
      connectedComponentIn (RingGraph.half b '' (Icc 0 1 ×ˢ {0})) x =
        RingGraph.half b '' (Icc 0 1 ×ˢ {0}) := fun b x hx =>
    ((isPreconnected_Icc.prod isPreconnected_singleton).image _
      (RingGraph.contMDiff_half b).continuous.continuousOn).connectedComponentIn hx
  have hpt : ∀ (b e : Bool) (k : Fin 1), ring.endPoint (fun _ => 1) 0 e k ∈
      RingGraph.half b '' (Icc 0 1 ×ˢ {0}) := fun b e k =>
    ⟨(if e then 1 else 0, 0), ⟨by cases e <;> simp, rfl⟩, by
      rw [RingGraph.half_end b false e 0]; simp [endPoint, ring, Subsingleton.elim k 0, hc]⟩
  refine ⟨?_, fun e b => ?_, fun e x hx => ⟨Sum.inl 0, ?_⟩,
    fun v x hx => ⟨(0, false), ?_, (0, true), ?_, by simp, 0, 0, ?_⟩⟩
  · rw [support_ring]
    intro x hx
    show ‖(x : EuclideanSpace ℝ (Fin 2))‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)
    rw [show ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 2 from hx]
    norm_num
  · ext x
    constructor
    · rintro ⟨hx, s, -, rfl⟩
      exact ⟨0, by simp [endPoint, ring, hc, show s = 0 from (hnorm false _).1 hx]⟩
    · rintro ⟨k, rfl⟩
      refine ⟨(hnorm false _).2 (by simp [Subsingleton.elim k 0, hc]), 0, by norm_num, ?_⟩
      simp [endPoint, ring, Subsingleton.elim k 0, hc, Subsingleton.elim e 0]
  · have hx' : x ∈ RingGraph.core ∩ RingGraph.half false '' (Icc 0 1 ×ˢ Icc (-1) 1) := hx
    change connectedComponentIn (RingGraph.core ∩ RingGraph.half false '' (Icc 0 1 ×ˢ Icc (-1) 1)) x
      ∩ _ = _
    rw [hline] at hx' ⊢
    rw [hcomp false x hx', Subsingleton.elim e 0]
    ext y
    simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff, Sum.exists,
      diagramPoint, Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_one]
    constructor
    · rintro ⟨-, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hpt false false 0, Or.inl rfl⟩
      · exact ⟨hpt false true 0, Or.inr rfl⟩
  · simp [halfEdges, ring, Subsingleton.elim v 0]
  · simp [halfEdges, ring, Subsingleton.elim v 0]
  · have hx' : x ∈ RingGraph.core ∩ RingGraph.half true '' (Icc 0 1 ×ˢ Icc (-1) 1) := hx
    change connectedComponentIn (RingGraph.core ∩ RingGraph.half true '' (Icc 0 1 ×ˢ Icc (-1) 1)) x
      ∩ _ = _
    rw [hline] at hx' ⊢
    rw [hcomp true x hx']
    ext y
    constructor
    · rintro ⟨-, ⟨e, b⟩, -, k, rfl⟩
      rw [Subsingleton.elim e 0, Subsingleton.elim k 0]
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hpt true false 0, (0, false), by simp [halfEdges, ring, Subsingleton.elim v 0],
          0, rfl⟩
      · exact ⟨hpt true true 0, (0, true), by simp [halfEdges, ring, Subsingleton.elim v 0],
          0, rfl⟩

/-- The loop coloured one is the class of the vertical band over its core circle. -/
theorem exists_isColouredSkein_ring (o : Manifold.Orientation (𝓡 2) RingGraph.region) (A : ℂˣ) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (RingGraph.region × ℝ),
      (L : Set (RingGraph.region × ℝ)) = RingGraph.core ×ˢ Icc (-1) 1 ∧
      ring.IsColouredSkein o A (fun _ => 1) (SkeinModule.mk (thickenedOrientation o) ℂ A L) := by
  obtain ⟨L, hL⟩ := RingGraph.exists_framedLink_core
  have : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide)
  refine ⟨L, hL, fun _ => L, fun D => ⟨RingGraph.core,
    Subsingleton.elim (fun _ => TemperleyLiebB.Diagram.id 1) D ▸ isState_ring_core, hL⟩, ?_⟩
  rw [Fintype.sum_subsingleton _ (fun _ => TemperleyLiebB.Diagram.id 1),
    Finset.prod_eq_one fun e _ => ?_, one_smul]
  exact Finsupp.single_eq_same

/-- The centre of the loop of the dumbbell at the vertex `0` or `1`. -/
def centre (b : Bool) : EuclideanSpace ℝ (Fin 2) := !₂[3 * RingGraph.sign b, 0]

/-- The box of the dumbbell at the vertex on the left or on the right. -/
def post (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if b then box 1 3 (-3) 3 else box (-3) (-1) (-3) 3

/-- The loop of the dumbbell on the left or on the right: an outward half ring. -/
def arch (b : Bool) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  centre b + RingGraph.halfPlane b q

/-- The strips of the dumbbell: the two loops and the stick. -/
def dumbbellStrip : Fin 3 → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)
  | 0 => arch false
  | 1 => arch true
  | 2 => rung 0

/-- The first coordinate on the arches is at least `3` on the right and at most `-3` on the
left. -/
theorem three_le_arch (b : Bool) {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    3 ≤ RingGraph.sign b * arch b q 0 := by
  have hs : RingGraph.sign b ^ 2 = 1 := by cases b <;> simp [RingGraph.sign]
  have hsin : 0 ≤ Real.sin (Real.pi * q.1) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hq.1)
      (mul_le_of_le_one_right Real.pi_pos.le hq.2)
  have hr := (RingGraph.radius_mem_Ioo q.2).1
  have : RingGraph.sign b * arch b q 0 = RingGraph.sign b ^ 2 *
      (3 + RingGraph.radius q.2 * Real.sin (Real.pi * q.1)) := by
    simp [arch, centre, RingGraph.halfPlane_apply_zero]; ring
  nlinarith [mul_nonneg (zero_le_one.trans hr.le) hsin]

/-- An arch meets a post exactly in its two ends, and only the post on its side. -/
theorem arch_inter_post (b c : Bool) :
    arch b '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ post c =
      {x | b = c ∧ ∃ e : Bool, ∃ s ∈ Icc (-1 : ℝ) 1, arch b (if e then 1 else 0, s) = x} := by
  ext x
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hx⟩
    have h3 := three_le_arch b hq.1
    have hbc : b = c ∧ RingGraph.sign b * arch b q 0 = 3 := by
      cases b <;> cases c <;> simp [post, box, RingGraph.sign] at h3 hx ⊢ <;>
        linarith [hx.1.1, hx.1.2]
    refine ⟨hbc.1, ?_⟩
    have h0 : RingGraph.halfPlane b q 0 = 0 := by
      have h := hbc.2
      simp [arch, centre] at h
      cases b <;> simp [RingGraph.sign] at h ⊢ <;> linarith
    rw [RingGraph.halfPlane_apply_zero] at h0
    have hr : RingGraph.radius q.2 ≠ 0 :=
      (zero_lt_one.trans (RingGraph.radius_mem_Ioo _).1).ne'
    have hs : RingGraph.sign b ≠ 0 := by cases b <;> simp [RingGraph.sign]
    have hsin : Real.sin (Real.pi * q.1) = 0 := by simpa [hr, hs] using h0
    rcases hq.1.1.eq_or_lt with h | h
    · exact ⟨false, q.2, hq.2, congrArg _ (Prod.ext h rfl)⟩
    rcases hq.1.2.eq_or_lt with h' | h'
    · exact ⟨true, q.2, hq.2, congrArg _ (Prod.ext h'.symm rfl)⟩
    exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h)
      (mul_lt_of_lt_one_right Real.pi_pos h')).ne'
  · rintro ⟨rfl, e, s, hs, rfl⟩
    refine ⟨mem_image_of_mem _ ⟨by cases e <;> simp, hs⟩, ?_⟩
    have hr := RingGraph.image_radius ▸ mem_image_of_mem RingGraph.radius hs
    cases b <;> cases e <;>
      simp [post, box, arch, centre, RingGraph.halfPlane, RingGraph.sign] <;>
      constructor <;> linarith [hr.1, hr.2]

/-- The stick meets each post exactly in its end there. -/
theorem rung_inter_post (c : Bool) :
    rung 0 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ post c =
      {x | ∃ s ∈ Icc (-1 : ℝ) 1, rung 0 (if c then 1 else 0, s) = x} := by
  ext x
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hx⟩
    refine ⟨q.2, hq.2, congrArg _ (Prod.ext ?_ rfl)⟩
    cases c <;> simp [post, box] at hx ⊢
    · linarith [hx.1.2, hq.1.1]
    · linarith [hx.1.1, hq.1.2]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨mem_image_of_mem _ ⟨by cases c <;> simp, hs⟩, ?_⟩
    cases c <;> norm_num [post, box] <;> constructor <;> linarith [hs.1, hs.2]

/-- The arches are smooth. -/
theorem contMDiff_arch (b : Bool) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (arch b) :=
  (contDiff_const.add (RingGraph.contMDiff_halfPlane b).contDiff).contMDiff

/-- The arches are immersed. -/
theorem mfderivWithin_arch_injective (b : Bool) :
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (arch b) (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  intro q hq
  have hu := ((uniqueDiffOn_Icc (one_pos : (0 : ℝ) < 1)).prod
    (uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num)) q hq)
  rw [mfderivWithin_eq_fderivWithin,
    fderivWithin_eq_fderiv hu ((contMDiff_arch b).contDiff.differentiable (by simp) q),
    show fderiv ℝ (arch b) q = fderiv ℝ (RingGraph.halfPlane b) q from fderiv_const_add _]
  exact RingGraph.fderiv_halfPlane_injective b q

/-- Two points of strips of the dumbbell are equal only with equal edges and parameters. -/
theorem dumbbellStrip_eq {e e' : Fin 3} {q q' : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (h : dumbbellStrip e q = dumbbellStrip e' q') : e = e' ∧ q = q' := by
  have harch : ∀ b, arch b q = arch b q' → q = q' := fun b hb =>
    (RingGraph.half_eq_half (b := b) (b' := b) hq.1 hq'.1
      (Subtype.ext (add_left_cancel hb))).1
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have hl := three_le_arch false hq.1
  have hl' := three_le_arch false hq'.1
  have hr := three_le_arch true hq.1
  have hr' := three_le_arch true hq'.1
  simp [RingGraph.sign] at hl hl' hr hr'
  fin_cases e <;> fin_cases e' <;>
    first
      | exact ⟨rfl, harch _ h⟩
      | exact ⟨rfl, (rung_eq_rung (i := 0) (j := 0) hq hq'
          (by simpa using (show rung 0 q = rung 0 q' from h))).2⟩
      | (simp [dumbbellStrip] at h0; linarith [hq.1.1, hq.1.2, hq'.1.1, hq'.1.2])

/-- The dumbbell: two loops, at the two ends of a stick. -/
def dumbbell : StripGraph (EuclideanSpace ℝ (Fin 2)) 2 3 where
  ends e b := if e = 0 ∨ (e = 2 ∧ b = false) then 0 else 1
  disc v := post (decide (v = 1))
  strip := dumbbellStrip
  valence_le := by decide
  disc_homeomorph v := by
    generalize decide (v = 1) = c
    cases c
    · exact box_homeomorph (a₀ := -3) (a₁ := -1) (b₀ := -3) (b₁ := 3) (by norm_num) (by norm_num)
    · exact box_homeomorph (a₀ := 1) (a₁ := 3) (b₀ := -3) (b₁ := 3) (by norm_num) (by norm_num)
  disjoint_disc v w h := by
    rw [Set.disjoint_left]
    intro x hx hx'
    fin_cases v <;> fin_cases w <;> simp [post, box] at h hx hx' <;>
      linarith [hx.1.1, hx.1.2]
  contMDiffOn_strip e := by
    fin_cases e
    · exact (contMDiff_arch false).contMDiffOn
    · exact (contMDiff_arch true).contMDiffOn
    · exact contMDiffOn_rung 0
  mfderivWithin_strip_injective e := by
    fin_cases e
    · exact mfderivWithin_arch_injective false
    · exact mfderivWithin_arch_injective true
    · exact mfderivWithin_rung_injective 0
  strip_injective _ _ _ hq _ hq' h := dumbbellStrip_eq hq hq' h
  strip_inter_disc e v := by
    fin_cases e <;> simp only [dumbbellStrip] <;>
      (first | rw [arch_inter_post] | rw [rung_inter_post]) <;> fin_cases v <;> simp

end Skein.StripGraphExamples

end
