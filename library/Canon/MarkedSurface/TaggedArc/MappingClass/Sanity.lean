/-
Tests of the action of the mapping class group on the tagged arc complex.
-/
import Canon.MarkedSurface.TaggedArc.MappingClass
import Canon.Lemmas.MarkedSurface.TaggedArc.PlaneExample
import Canon.MarkedSurface.TaggedArc.Witnesses.DiscTurns
import Canon.MarkedSurface.TaggedArc.Witnesses.Digon
import Canon.MarkedSurface.TaggedArc.Arc.Sanity

/-!
# Tests of the mapping class group action

In the plane with two punctures the half turn is a nontrivial mapping class: it exchanges the
tagged versions of the segment notched at one end.  The mirror and the dilation are no mapping
classes, and the shear, isotopic to the identity relative to the punctures, gives the trivial
one.  On the disc with four marked points of its circle a quarter turn gives a class of order
dividing four that moves one diameter to the other, and on the disc with two punctures and one
marked boundary point the Dehn twist gives a nontrivial class fixing every marked point.  On the
once-punctured digon the half turn exchanges the two arcs to the puncture and their tagged
versions, the tag at the puncture staying there.
-/

noncomputable section

namespace MarkedSurface.MappingClassSanity

open Set PlaneExample
open scoped Manifold

/-- The half turn belongs to the group, although it fixes no marked point. -/
theorem turn_mem : turn.toHomeomorph ∈ markedHomeomorphGroup orientation marks :=
  ⟨turn_image, turn_preserves⟩

/-- The shear belongs to the group. -/
theorem shear_mem : PlaneExample.shear.toHomeomorph ∈ markedHomeomorphGroup orientation marks :=
  ⟨triangular_image _ _ _, shear_preserves⟩

/-- The mirror maps the marked points to themselves. -/
theorem mirror_image : mirror.toHomeomorph '' (marks : Set Plane) = marks :=
  triangular_image _ _ _

/-- The mirror, reversing orientation, is not in the group. -/
theorem mirror_not_mem : mirror.toHomeomorph ∉ markedHomeomorphGroup orientation marks :=
  fun h => mirror_not_preserves h.2

/-- A dilation preserves orientation and moves the marked points off the marked set. -/
theorem dilation_not_mem :
    ∃ L : Plane ≃L[ℝ] Plane, orientation.HomeomorphPreserves orientation L.toHomeomorph ∧
      L.toHomeomorph ∉ markedHomeomorphGroup orientation marks := by
  let L : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have hdet : LinearMap.det (L.toLinearEquiv : Plane →ₗ[ℝ] Plane) = 4 := by
    have e : (L.toLinearEquiv : Plane →ₗ[ℝ] Plane) = (2 : ℝ) • LinearMap.id := by
      ext x
      simp [L]
    rw [e, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨L, Manifold.Orientation.homeomorphPreserves_linear _ _ (by rw [hdet]; norm_num),
    fun h => ?_⟩
  have h1 : L a ∈ (marks : Set Plane) := h.1 ▸ mem_image_of_mem _ (by simp)
  rcases mem_marks.1 h1 with h2 | h2 <;>
    have := congrArg (fun v : Plane => v 0) h2 <;> simp [L, a, b] at this <;> linarith

/-- The class of the half turn. -/
def turnClass : MappingClassGroup orientation marks := QuotientGroup.mk ⟨_, turn_mem⟩

theorem turn_map_segment : PlaneExample.segment.map ⟨_, turn_mem⟩ = PlaneExample.segment := by
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  change turn.toHomeomorph '' range path = range path
  rw [← range_comp]
  have h : ∀ t, turn.toHomeomorph (path t) = path (unitInterval.symm t) := fun t =>
    ext_coords (by simp [turn, path]; ring) (by simp [turn, path])
  rw [show (turn.toHomeomorph ∘ path) = path ∘ unitInterval.symm from funext h, range_comp,
    (show range unitInterval.symm = univ from unitInterval.symmHomeomorph.surjective.range_eq),
    image_univ]

/-- The half turn carries the segment notched at `a` to the segment notched at `b`: the tag
travels with the end. -/
theorem turn_tagged :
    (taggedArcComplexAction orientation marks turnClass).1 (tagged {a} (by simp)) =
      tagged {b} (by simp) := by
  refine TaggedArc.ext turn_map_segment ?_
  change turn.toHomeomorph '' {a} = {b}
  rw [image_singleton]
  exact congrArg _ turn_a

/-- The plain segment is fixed. -/
theorem turn_plain :
    (taggedArcComplexAction orientation marks turnClass).1 (tagged ∅ (empty_subset _)) =
      tagged ∅ (empty_subset _) :=
  TaggedArc.ext turn_map_segment (image_empty _)

/-- The mapping class group is not trivial. -/
theorem turnClass_ne_one : turnClass ≠ 1 := fun h => by
  have h1 := turn_tagged
  rw [h, map_one] at h1
  exact a_ne_b (singleton_eq_singleton_iff.1 (congrArg TaggedArc.notched h1))

/-- Isotopic homeomorphisms give the same class: the shear, which is not the identity, gives the
trivial class. -/
theorem shearClass_eq_one :
    PlaneExample.shear.toHomeomorph ≠ Homeomorph.refl Plane ∧
      (QuotientGroup.mk ⟨_, shear_mem⟩ : MappingClassGroup orientation marks) = 1 :=
  ⟨shear_ne_refl, (QuotientGroup.eq_one_iff _).2 shear_isotopic⟩

/-- The action is through simplicial automorphisms: two tagged arcs are compatible exactly when
their images are. -/
theorem compatible_iff (c : MappingClassGroup orientation marks)
    (α β : TaggedArc (𝓡 2) marks) :
    α.Compatible β ↔ ((taggedArcComplexAction orientation marks c).1 α).Compatible
      ((taggedArcComplexAction orientation marks c).1 β) := by
  induction c using QuotientGroup.induction_on with
  | _ g =>
    refine ⟨fun h => h.map g, fun h => ?_⟩
    have := TaggedArc.Compatible.map h g⁻¹
    change ((α.map g).map g⁻¹).Compatible ((β.map g).map g⁻¹) at this
    rwa [← TaggedArc.map_mul, ← TaggedArc.map_mul, inv_mul_cancel, TaggedArc.map_one,
      TaggedArc.map_one] at this

open Classical in
/-- The action carries the edge joining the plain segment and the one notched at `a` to the one
with the notch at `b`. -/
theorem turn_edge :
    Finset.map (taggedArcComplexAction orientation marks turnClass).1.toEmbedding
        ({tagged ∅ (empty_subset _), tagged {a} (by simp)} : Finset _) =
      {tagged ∅ (empty_subset _), tagged {b} (by simp)} := by
  rw [Finset.map_insert, Finset.map_singleton]
  simp [turn_plain, turn_tagged]

section General

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S} {M : Finset S}

/-- On every surface, two homeomorphisms that differ by an isotopy fixing the marked points
throughout give the same mapping class. -/
theorem mk_eq_of_isotopic {g k : markedHomeomorphGroup o M}
    (h : (g.1⁻¹ * k.1 : S ≃ₜ S) ∈ isotopicToId (↑M : Set S)) :
    (QuotientGroup.mk g : MappingClassGroup o M) = QuotientGroup.mk k :=
  QuotientGroup.eq.2 h

/-- On every surface, the class of `g` carries the arc of the curve `C` to the arc of the image
curve and carries each notch to the image point. -/
theorem action_apply_mk (g : markedHomeomorphGroup o M) {C : Set S} (hC : IsSimpleArcCurve I M C)
    (α : TaggedArc I M) (hα : α.arc = Arc.mk C hC) :
    ((taggedArcComplexAction o M (QuotientGroup.mk g)).1 α).arc.IsRepresentative (g.1 '' C) ∧
      ∀ x, g.1 x ∈ ((taggedArcComplexAction o M (QuotientGroup.mk g)).1 α).notched ↔
        x ∈ α.notched :=
  ⟨(show α.arc.IsRepresentative C from ⟨hC, hα.symm⟩).map g,
    fun _ => g.1.injective.mem_set_image⟩

/-- The degenerate case: without marked points there are no tagged arcs, so every mapping class
acts trivially. -/
theorem isEmpty_taggedArc_and_action_eq_one :
    IsEmpty (TaggedArc I (∅ : Finset S)) ∧
      ∀ c, taggedArcComplexAction o (∅ : Finset S) c = 1 := by
  have he : IsEmpty (TaggedArc I (∅ : Finset S)) := ⟨fun α => by
    induction α.arc using Quot.ind with
    | mk C =>
      obtain ⟨⟨_, -, -, h0, -⟩, -⟩ := C.2
      exact absurd h0 (Finset.notMem_empty _)⟩
  exact ⟨he, fun c => Subtype.ext (Equiv.ext fun α => he.elim α)⟩

end General

section Disc

open DiscTurns
open SquareModel hiding twist

/-- The quarter turn of the square belongs to the group. -/
theorem quarter_mem :
    quarter ∈ markedHomeomorphGroup (Manifold.ClosedBall.orientation 2) SquareModel.marked :=
  ⟨quarter_image, rotation_preserves _ _⟩

/-- The class of the quarter turn. -/
def quarterClass : MappingClassGroup (Manifold.ClosedBall.orientation 2) SquareModel.marked :=
  QuotientGroup.mk ⟨_, quarter_mem⟩

/-- On the square, a bordered surface, the quarter turn moves one diameter to the other. -/
theorem quarter_moves_arc :
    (taggedArcComplexAction (Manifold.ClosedBall.orientation 2) SquareModel.marked quarterClass).1
        (plainDiameter 0) = plainDiameter 1 ∧
      plainDiameter 0 ≠ plainDiameter 1 :=
  ⟨TaggedArc.ext (congrArg (Quot.mk _) (Subtype.ext quarter_diameter)) (image_empty _),
    fun h => ArcSanity.diameterArc_ne (congrArg TaggedArc.arc h)⟩

/-- The quarter turn is a nontrivial class, and four of it make the trivial one. -/
theorem quarterClass_order : quarterClass ≠ 1 ∧ quarterClass ^ 4 = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := quarter_moves_arc
    rw [h, map_one] at h1
    exact h1.2 h1.1
  · rw [quarterClass, ← QuotientGroup.mk_pow]
    refine (congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))).trans (QuotientGroup.mk_one _)
    refine Manifold.ClosedBall.ext ?_
    change (quarter (quarter (quarter (quarter x)))).val = x.val
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [(quarter_val _).1, (quarter_val _).2]

/-- The Dehn twist belongs to the group of the disc with two punctures and a marked boundary
point. -/
theorem twist_mem :
    Manifold.ClosedBallTwist.twist 1 ∈
      markedHomeomorphGroup (Manifold.ClosedBall.orientation 2) twistMarks :=
  ⟨twist_image, DiscTurns.twist_preserves _ _⟩

/-- The Dehn twist fixes every marked point and is a nontrivial class, although it is joined to
the identity by twists: isotopies must fix the marked points throughout. -/
theorem twistClass_ne_one :
    (∀ x ∈ twistMarks, Manifold.ClosedBallTwist.twist 1 x = x) ∧
      (QuotientGroup.mk ⟨_, twist_mem⟩ :
        MappingClassGroup (Manifold.ClosedBall.orientation 2) twistMarks) ≠ 1 :=
  ⟨fun _ hx => twist_fix hx, fun h => twist_not_isotopic ((QuotientGroup.eq_one_iff _).1 h)⟩

end Disc

section PuncturedDigon

open DiscTurns
open SquareModel hiding twist
open scoped Topology

variable {σ : ℝ}

open Classical in
/-- The centre and two opposite points of the circle: the once-punctured digon. -/
def digonMarks : Finset Disc := {DiscTurns.centre, west, east}

theorem mem_digonMarks {y : Disc} : y ∈ digonMarks ↔
    (y.val 0 = 0 ∧ y.val 1 = 0) ∨ (y.val 0 = -1 ∧ y.val 1 = 0) ∨
      (y.val 0 = 1 ∧ y.val 1 = 0) := by
  classical
  simp only [digonMarks, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp [DiscTurns.centre, west, east]
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact Or.inl (ext_coords (by simp [DiscTurns.centre, h0]) (by simp [DiscTurns.centre, h1]))
    · exact Or.inr (Or.inl (ext_coords (by simp [west, h0]) (by simp [west, h1])))
    · exact Or.inr (Or.inr (ext_coords (by simp [east, h0]) (by simp [east, h1])))

theorem centre_isPuncture : IsPuncture (𝓡∂ 2) digonMarks DiscTurns.centre := by
  refine ⟨mem_digonMarks.2 (Or.inl ⟨rfl, rfl⟩),
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_⟩
  have := (mem_boundary_iff DiscTurns.centre).1 h
  norm_num [DiscTurns.centre] at this

/-- The point of the circle at the end of a spoke. -/
def spokeEnd (hσ : σ ^ 2 = 1) : Disc := point σ 0 (by nlinarith)

/-- The segment from the puncture to `(σ, 0)`. -/
def spoke (hσ : σ ^ 2 = 1) (t : unitInterval) : Disc :=
  point (σ * t) 0 (by rw [mul_pow, hσ]; nlinarith [t.2.1, t.2.2])

theorem mem_range_spoke (hσ : σ ^ 2 = 1) (y : Disc) :
    y ∈ range (spoke hσ) ↔ y.val 1 = 0 ∧ 0 ≤ σ * y.val 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨by simp [spoke], ?_⟩
    simp only [spoke, point_val_zero, ← mul_assoc, ← pow_two, hσ, one_mul]
    exact t.2.1
  · rintro ⟨h1, h0⟩
    have hs := sq_add_sq_le y
    refine ⟨⟨σ * y.val 0, h0, by nlinarith⟩, ext_coords ?_ ?_⟩
    · simp only [spoke, point_val_zero]
      linear_combination y.val 0 * hσ
    · simp [spoke, h1]

theorem isSimpleArcCurve_spoke (hσ : σ ^ 2 = 1) :
    IsSimpleArcCurve (𝓡∂ 2) digonMarks (range (spoke hσ)) := by
  have hne : σ ≠ 0 := fun h => by norm_num [h] at hσ
  have hab : |σ| = 1 := (abs_eq zero_le_one).2 (sq_eq_one_iff.1 hσ)
  refine ⟨⟨spoke hσ, ?_, rfl, ?_, ?_, fun s t h => Or.inl ?_, fun t n0 n1 => ?_⟩, ?_⟩
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  · exact mem_digonMarks.2 (Or.inl ⟨by simp [spoke], by simp [spoke]⟩)
  · rcases sq_eq_one_iff.1 hσ with e | e
    · exact mem_digonMarks.2 (Or.inr (Or.inr ⟨by simp [spoke, e], by simp [spoke]⟩))
    · exact mem_digonMarks.2 (Or.inr (Or.inl ⟨by simp [spoke, e], by simp [spoke]⟩))
  · have := congrArg (fun y : Disc => y.val 0) h
    simp [spoke, hne] at this
    exact Subtype.ext this
  · have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => n0 (Subtype.ext h.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)
    rw [mem_digonMarks, mem_boundary_iff]
    simp only [spoke, point_val_zero, point_val_one]
    refine ⟨?_, fun h => by rw [mul_pow, hσ] at h; nlinarith⟩
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;>
      rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> linarith
  · refine DiscModel.not_cutsOut_of_cover digonMarks (κ := Unit)
      (fun _ => {v | ‖v‖ < 1 ∧ ¬ (v 1 = 0 ∧ 0 ≤ σ * v 0)}) ?_ (fun _ => ?_) (fun _ => ?_) ?_
      fun _ => ⟨spokeEnd (σ := -σ) (by linear_combination hσ), ?_, ?_, ?_⟩
    · refine DigonModel.interior_image_eq_empty (v := EuclideanSpace.single 1 1)
        (K := {u | u 1 = 0}) ?_ fun u hu => ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact ((mem_range_spoke hσ y).1 hy).1
      · filter_upwards [self_mem_nhdsWithin] with r hr h
        simp [show u 1 = 0 from hu] at h
        exact hr h
    · rintro u ⟨hu, hn⟩
      refine ⟨Metric.mem_ball.2 (by simpa using hu), ?_⟩
      rintro ⟨y, hy, rfl⟩
      exact hn ((mem_range_spoke hσ y).1 hy)
    · let c : EuclideanSpace ℝ (Fin 2) := !₂[-(σ / 2), 0]
      have hc : ‖c‖ < 1 := by
        refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [norm_sq_coords]
        simp [c, abs_div, hab]
        norm_num
      have hmem : c ∈ {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ < 1 ∧ ¬ (v 1 = 0 ∧ 0 ≤ σ * v 0)} :=
        ⟨hc, fun h => by simp [c] at h; nlinarith⟩
      have hstar : StarConvex ℝ c
          {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ < 1 ∧ ¬ (v 1 = 0 ∧ 0 ≤ σ * v 0)} := by
        intro v ⟨hv, hn⟩ a b ha hb hab
        refine ⟨?_, fun ⟨h1, h0⟩ => ?_⟩
        · exact mem_ball_zero_iff.1 ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
            (mem_ball_zero_iff.2 hc) (mem_ball_zero_iff.2 hv) ha hb hab)
        · simp [c] at h1 h0
          rcases h1 with rfl | h1
          · nlinarith
          · have hv0 : σ * v 0 < 0 := lt_of_not_ge fun h => hn ⟨h1, h⟩
            rcases hb.eq_or_lt with rfl | hb'
            · nlinarith
            · nlinarith [mul_neg_of_pos_of_neg hb' hv0]
      exact (hstar.isPathConnected hmem).isConnected.isPreconnected
    · rintro u ⟨hu, hn⟩
      refine mem_iUnion.2 ⟨(), mem_ball_zero_iff.1 hu, fun h => hn ?_⟩
      exact ⟨Manifold.ClosedBall.mk u (mem_ball_zero_iff.1 hu).le,
        (mem_range_spoke hσ _).2 h, rfl⟩
    · rcases sq_eq_one_iff.1 hσ with e | e
      · exact mem_digonMarks.2 (Or.inr (Or.inl ⟨by simp [spokeEnd, e], by simp [spokeEnd]⟩))
      · exact mem_digonMarks.2 (Or.inr (Or.inr ⟨by simp [spokeEnd, e], by simp [spokeEnd]⟩))
    · rw [mem_range_spoke]
      simp [spokeEnd]
      nlinarith
    · refine mem_closure_of_tendsto
        (f := fun r : ℝ => r • (spokeEnd (σ := -σ) (by linear_combination hσ)).val)
        (b := 𝓝[<] (1 : ℝ)) ?_ ?_
      · have hc : Continuous fun r : ℝ =>
            r • (spokeEnd (σ := -σ) (by linear_combination hσ)).val := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
        refine ⟨?_, fun h => ?_⟩
        · refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_
          rw [norm_sq_coords]
          simp [spokeEnd, hab]
          exact abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
        · simp [spokeEnd] at h
          nlinarith [hr.1]

/-- The arc from the puncture to `(σ, 0)`. -/
def spokeArc (hσ : σ ^ 2 = 1) : Arc (𝓡∂ 2) digonMarks := Arc.mk _ (isSimpleArcCurve_spoke hσ)

theorem ends_spokeArc (hσ : σ ^ 2 = 1) :
    (spokeArc hσ).ends = {DiscTurns.centre, spokeEnd hσ} := by
  change range (spoke hσ) ∩ ↑digonMarks = _
  ext y
  rw [mem_inter_iff, Finset.mem_coe, mem_digonMarks, mem_range_spoke]
  constructor
  · rintro ⟨⟨-, h0⟩, ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩⟩
    · exact Or.inl (ext_coords e0 e1)
    all_goals
      refine Or.inr (ext_coords ?_ ?_)
      · simp only [spokeEnd, point_val_zero]
        rcases sq_eq_one_iff.1 hσ with e | e <;> nlinarith
      · simp [spokeEnd, e1]
  · rintro (rfl | rfl)
    · simp [DiscTurns.centre]
    · rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> norm_num [spokeEnd]

/-- The tagged spoke with the given tags, plain at the boundary. -/
def taggedSpoke (hσ : σ ^ 2 = 1) (T : Set Disc) (hT : T ⊆ {DiscTurns.centre}) :
    TaggedArc (𝓡∂ 2) digonMarks where
  arc := spokeArc hσ
  notched := T
  notched_subset x hx := by
    obtain rfl : x = DiscTurns.centre := hT hx
    exact ⟨by rw [ends_spokeArc]; exact Or.inl rfl, centre_isPuncture⟩
  not_monogon := fun ⟨_, hC, _, he, hcirc, _⟩ => by
    refine HalfPlaneExample.no_embedded_circle (fun h => ?_) (ends_spokeArc hσ) hC he hcirc
    have := congrArg (fun y : Disc => y.val 0) h
    simp [DiscTurns.centre, spokeEnd] at this
    norm_num [← this] at hσ

theorem half_val (x : Disc) :
    (rotation Real.pi x).val 0 = -x.val 0 ∧ (rotation Real.pi x).val 1 = -x.val 1 := by
  simp [rotation_val, Manifold.ClosedBallTwist.rot]

theorem half_mem :
    rotation Real.pi ∈ markedHomeomorphGroup (Manifold.ClosedBall.orientation 2) digonMarks := by
  refine ⟨?_, rotation_preserves _ _⟩
  ext y
  obtain ⟨x, rfl⟩ := (rotation Real.pi).surjective y
  rw [(rotation Real.pi).injective.mem_set_image, Finset.mem_coe, Finset.mem_coe, mem_digonMarks,
    mem_digonMarks, (half_val x).1, (half_val x).2]
  constructor <;> rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;>
    first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- On the once-punctured digon the half turn carries the spoke to the right, with either tag at
the puncture, to the spoke to the left with the same tag at the puncture, and this is another
tagged arc. -/
theorem half_tagged (T : Set Disc) (hT : T ⊆ {DiscTurns.centre}) :
    (taggedArcComplexAction (Manifold.ClosedBall.orientation 2) digonMarks
        (QuotientGroup.mk ⟨_, half_mem⟩)).1 (taggedSpoke (σ := 1) (one_pow 2) T hT) =
        taggedSpoke (σ := -1) neg_one_sq T hT ∧
      taggedSpoke (σ := 1) (one_pow 2) T hT ≠ taggedSpoke (σ := -1) neg_one_sq T hT := by
  have hc : rotation Real.pi DiscTurns.centre = DiscTurns.centre :=
    ext_coords (by rw [(half_val _).1]; simp [DiscTurns.centre])
      (by rw [(half_val _).2]; simp [DiscTurns.centre])
  refine ⟨TaggedArc.ext (congrArg (Quot.mk _) (Subtype.ext ?_)) ?_, fun h => ?_⟩
  · change rotation Real.pi '' range (spoke (σ := 1) (one_pow 2)) =
      range (spoke (σ := -1) neg_one_sq)
    rw [← range_comp]
    exact congrArg range (funext fun t => ext_coords (by simp [(half_val _).1, spoke])
      (by simp [(half_val _).2, spoke]))
  · change rotation Real.pi '' T = T
    exact (image_congr fun x hx => by rw [hT hx, hc]).trans (image_id' _)
  · have he : spokeEnd (σ := 1) (one_pow 2) ∈ (spokeArc (σ := -1) neg_one_sq).ends := by
      have h' : spokeArc (σ := 1) (one_pow 2) = spokeArc (σ := -1) neg_one_sq :=
        congrArg TaggedArc.arc h
      rw [← h', ends_spokeArc]
      exact Or.inr rfl
    rw [ends_spokeArc] at he
    rcases he with he | he <;>
      have := congrArg (fun y : Disc => y.val 0) he <;>
      norm_num [spokeEnd, DiscTurns.centre] at this

end PuncturedDigon

end MarkedSurface.MappingClassSanity

end
