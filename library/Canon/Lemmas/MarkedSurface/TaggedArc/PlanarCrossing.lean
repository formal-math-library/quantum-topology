/-
A loop and a segment of the punctured plane that cross.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcClass
import Canon.Lemmas.MarkedSurface.TaggedArc.PlanarCurves
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic

/-!
# Crossing arcs of the punctured plane

In the plane with the marked points `1`, `0`, `-1/2`, `-2` the unit circle is a loop at `1` with
two punctures inside and the segment from `-2` to `-1/2` is an arc which every isotopic copy of
the circle meets away from the marked points.
-/

open Set Metric
open scoped Manifold Topology

noncomputable section

namespace MarkedSurface.PlanarCrossing

open PlanarCurves

/-- Two curves of one arc are exchanged by a homeomorphism fixing the marked points. -/
theorem exists_homeomorph_of_mk_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {M : Finset S} {C C' : Set S} (hC : IsSimpleArcCurve I M C)
    (hC' : IsSimpleArcCurve I M C') (h : Arc.mk C hC = Arc.mk C' hC') :
    ∃ φ : S ≃ₜ S, (∀ x ∈ M, φ x = x) ∧ φ '' C = C' := by
  obtain ⟨φ, -, -, hfix, hCC⟩ := Arc.mk_eq_mk_iff.1 h
  exact ⟨φ 1, hfix 1, hCC⟩

/-- A disc mapped injectively inside, with its circle on a thin closed curve whose complement is
covered by preconnected sets missing the curve, contains one of these sets. -/
theorem exists_piece_subset_range {C : Set ℂ} {κ : Type*} (U : κ → Set ℂ) (hC : interior C = ∅)
    (hU : ∀ i, Disjoint (U i) C) (hUc : ∀ i, IsPreconnected (U i)) (hcover : Cᶜ ⊆ ⋃ i, U i)
    {e : closedBall (0 : ℂ) 1 → ℂ} (hc : Continuous e)
    (hinj : InjOn e {z | (z : ℂ) ∈ ball (0 : ℂ) 1})
    (hsub : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ C) : ∃ i, U i ⊆ range e := by
  classical
  let f : ℂ → ℂ := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then e ⟨z, h⟩ else 0
  have hf : ∀ z : closedBall (0 : ℂ) 1, f z = e z := fun z => dif_pos z.2
  have hfc : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun z => (hf z).symm
  have hinj' : InjOn f (ball 0 1) := by
    intro a ha b hb h
    lift a to closedBall (0 : ℂ) 1 using ball_subset_closedBall ha
    lift b to closedBall (0 : ℂ) 1 using ball_subset_closedBall hb
    rw [hf, hf] at h
    exact congrArg Subtype.val (hinj ha hb h)
  have hopen : IsOpen (f '' ball 0 1) := isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two
    Complex.finrank_real_complex Complex.finrank_real_complex isOpen_ball
    (hfc.mono ball_subset_closedBall) hinj'
  have hfR : f '' ball 0 1 ⊆ range e := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, ball_subset_closedBall hw⟩, (hf ⟨w, ball_subset_closedBall hw⟩).symm⟩
  obtain ⟨v, hv, hvC⟩ : ∃ v ∈ f '' ball 0 1, v ∉ C := by
    by_contra h
    push Not at h
    have h1 := interior_maximal h hopen
    rw [hC] at h1
    exact h1 (mem_image_of_mem f (mem_ball_self one_pos))
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hvC)
  refine ⟨i, fun w hw => ?_⟩
  by_contra hwK
  have hin : ∀ u ∈ U i, u ∈ range e → u ∈ f '' ball 0 1 := by
    rintro _ hu ⟨z, rfl⟩
    refine ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => ?_),
      hf z⟩
    exact Set.disjoint_left.1 (hU i) hu (hsub ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩)
  obtain ⟨u, -, hu1, hu2⟩ := hUc i _ (range e)ᶜ hopen (isCompact_range hc).isClosed.isOpen_compl
    (fun u hu => (em _).imp (hin u hu) id) ⟨v, hi, hv⟩ ⟨w, hw, hwK⟩
  exact hu2 (hfR hu1)

/-- A set holding a ray is not bounded. -/
theorem not_isBounded_of_ray {U : Set ℂ} (c w : ℂ) (hw : w ≠ 0)
    (h : ∀ n : ℕ, c + (n : ℝ) • w ∈ U) : ¬ Bornology.IsBounded U := by
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + ‖c‖) / ‖w‖)
  have h1 := hR _ (h n)
  have h2 : ‖(n : ℝ) • w‖ ≤ ‖c + (n : ℝ) • w‖ + ‖c‖ := by
    simpa using norm_sub_le (c + (n : ℝ) • w) c
  rw [norm_smul, Real.norm_natCast] at h2
  rw [div_lt_iff₀ (norm_pos_iff.2 hw)] at hn
  linarith

/-- The marked points `1`, `0`, `-1/2` and `-2`. -/
def crossMarks : Finset ℂ := {1, 0, ((-1 / 2 : ℝ) : ℂ), -2}

/-- The segment from `-2` to `-1/2`. -/
def segment : Set ℂ := realSegment (-2) (-1 / 2)

/-- A disc of the plane with its circle on the unit circle contains the open unit disc. -/
theorem ball_subset_range {e : closedBall (0 : ℂ) 1 → ℂ} (hc : Continuous e)
    (hinj : InjOn e {z | (z : ℂ) ∈ ball (0 : ℂ) 1})
    (hsub : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ sphere (0 : ℂ) 1) :
    ball (0 : ℂ) 1 ⊆ range e := by
  refine Exists.elim (exists_piece_subset_range
    (fun i : Bool => cond i (ball (0 : ℂ) 1) (closedBall 0 1)ᶜ) (interior_sphere _ one_ne_zero)
    (fun i => ?_) (fun i => ?_) ?_ hc hinj hsub) fun i hi => ?_
  · rw [Set.disjoint_left]
    intro z hz hz'
    rw [mem_sphere_zero_iff_norm] at hz'
    cases i <;> simp [hz'] at hz
  · cases i
    · have himg : (closedBall (0 : ℂ) 1)ᶜ =
          (fun p : ℝ × ℂ => p.1 • p.2) '' (Ioi (1 : ℝ) ×ˢ sphere (0 : ℂ) 1) := by
        ext z
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod, mem_Ioi,
          mem_sphere_zero_iff_norm]
        constructor
        · intro hz
          have hne : ‖z‖ ≠ 0 := by linarith
          exact ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz, by simp [norm_smul, hne]⟩, by simp [hne]⟩
        · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr), hu, mul_one]
          exact hr
      show IsPreconnected (closedBall (0 : ℂ) 1)ᶜ
      rw [himg]
      exact (isPreconnected_Ioi.prod (isPreconnected_sphere
        (by rw [Complex.rank_real_complex]; norm_num) 0 1)).image _ (by fun_prop)
    · exact (convex_ball (0 : ℂ) 1).isPreconnected
  · intro z hz
    rw [mem_compl_iff, mem_sphere_zero_iff_norm] at hz
    rcases lt_or_gt_of_ne hz with h | h
    · exact mem_iUnion.2 ⟨true, mem_ball_zero_iff.2 h⟩
    · exact mem_iUnion.2 ⟨false, fun hcl => h.not_ge (mem_closedBall_zero_iff.1 hcl)⟩
  · cases i
    · refine absurd ((isCompact_range hc).isBounded.subset hi) (not_isBounded_of_ray 2 1
        one_ne_zero fun n hcl => ?_)
      have h := Complex.abs_re_le_norm ((2 : ℂ) + (n : ℝ) • (1 : ℂ))
      rw [mem_closedBall_zero_iff] at hcl
      simp at h hcl
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith [abs_of_nonneg (show (0 : ℝ) ≤ 2 + n by linarith)]
    · exact hi

/-- The unit circle is an arc. -/
theorem isSimpleArcCurve_circle : IsSimpleArcCurve 𝓘(ℝ, ℂ) crossMarks (sphere (0 : ℂ) 1) := by
  obtain ⟨e0, e1⟩ := circlePath_ends
  have h1 : (1 : ℂ) ∈ crossMarks := by simp [crossMarks]
  refine ⟨⟨circlePath, continuous_circlePath, range_circlePath, e0 ▸ h1, e1 ▸ h1,
    fun s t h => circlePath_inj h, fun t n0 n1 => ⟨fun hm => ?_, ?_⟩⟩, ?_⟩
  · have hs : circlePath t ∈ sphere (0 : ℂ) 1 := range_circlePath ▸ mem_range_self t
    have h2 : circlePath t = 1 := by
      rw [mem_sphere_zero_iff_norm] at hs
      simp [crossMarks] at hm
      rcases hm with h | h | h | h <;> rw [h] at hs <;> norm_num at hs <;> exact h
    rcases circlePath_inj (h2.trans e0.symm) with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact n0 h
    · exact zero_ne_one h
    · exact n1 h
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact notMem_empty _
  · rintro ⟨e, hc, hinj, -, hsub, hM⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty] at hsub
    have hb : InjOn e {z | (z : ℂ) ∈ ball (0 : ℂ) 1} := by
      intro a ha b _ hab
      rcases hinj a b hab with h' | ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩
      · exact h'
      · simp [h'] at ha
      · simp [h'] at ha
    obtain ⟨z, hz⟩ := ball_subset_range hc hb hsub (mem_ball_self one_pos)
    have := (hM z (hz ▸ by simp [crossMarks])).2
    simp [hz] at this

/-- A disc mapped injectively inside does not have its circle on a segment of the real axis. -/
theorem not_circle_subset_realSegment {a b : ℝ} (hab : a < b) {e : closedBall (0 : ℂ) 1 → ℂ}
    (hc : Continuous e) (hb : InjOn e {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) :
    ¬ e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ realSegment a b := by
  intro hsub
  refine Exists.elim (exists_piece_subset_range (fun i : Fin 4 => ![{z : ℂ | 0 < z.im},
    {z | z.im < 0}, {z | b < z.re}, {z | z.re < a}] i) ?_ (fun i => ?_) (fun i => ?_)
    ?_ hc hb hsub) fun i hi => ?_
  · refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    have h1 := ((mem_realSegment_iff hab _).1 (interior_subset hz)).1
    have h2 := ((mem_realSegment_iff hab _).1 (interior_subset (hball (show
      z + ((r / 2 : ℝ) : ℂ) * Complex.I ∈ ball z r by
        simp [mem_ball, dist_eq_norm, abs_of_pos hr]; linarith)))).1
    simp [h1] at h2
    linarith
  · rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨h0, h1, h2⟩ := (mem_realSegment_iff hab z).1 hz'
    fin_cases i <;> simp at hz <;> linarith
  · refine Convex.isPreconnected ?_
    fin_cases i
    · exact convex_halfSpace_im_gt 0
    · exact convex_halfSpace_im_lt 0
    · exact convex_halfSpace_re_gt _
    · exact convex_halfSpace_re_lt _
  · intro z hz
    rw [mem_compl_iff, mem_realSegment_iff hab] at hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact mem_iUnion.2 ⟨1, h⟩
    · by_cases h1 : a ≤ z.re
      · exact mem_iUnion.2 ⟨2, not_le.1 fun h2 => hz ⟨h, h1, h2⟩⟩
      · exact mem_iUnion.2 ⟨3, not_le.1 h1⟩
    · exact mem_iUnion.2 ⟨0, h⟩
  · refine (not_isBounded_of_ray (![Complex.I, -Complex.I, ((b + 1 : ℝ) : ℂ),
      ((a - 1 : ℝ) : ℂ)] i) (![Complex.I, -Complex.I, 1, -1] i) ?_ fun n => ?_)
      ((isCompact_range hc).isBounded.subset hi)
    · fin_cases i <;> simp
    · have : (0 : ℝ) ≤ n := n.cast_nonneg
      fin_cases i <;> simp <;> linarith

/-- A segment of the real axis between two marked points with none strictly between is an
arc. -/
theorem isSimpleArcCurve_realSegment {a b : ℝ} (hab : a < b) (ha : (a : ℂ) ∈ crossMarks)
    (hb' : (b : ℂ) ∈ crossMarks) (hfree : ∀ x ∈ crossMarks, x.re ≤ a ∨ b ≤ x.re) :
    IsSimpleArcCurve 𝓘(ℝ, ℂ) crossMarks (realSegment a b) := by
  refine ⟨⟨segmentPath a b, continuous_segmentPath _ _, rfl, by simpa [segmentPath],
    by simpa [segmentPath], fun s t h => Or.inl ?_, fun t n0 n1 => ⟨fun hm => ?_, ?_⟩⟩, ?_⟩
  · have := congrArg Complex.re h
    simp [segmentPath] at this
    rcases this with h' | h'
    · exact Subtype.ext h'
    · linarith
  · have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => n0 (Subtype.ext h.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)
    have hre : (segmentPath a b t).re = a + t * (b - a) := by simp [segmentPath]
    rcases hfree _ hm with h | h <;> rw [hre] at h <;> nlinarith
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact notMem_empty _
  · rintro ⟨e, hc, hinj, -, hsub, -⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty] at hsub
    have hb : InjOn e {z | (z : ℂ) ∈ ball (0 : ℂ) 1} := by
      intro u hu v _ huv
      rcases hinj u v huv with h' | ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩
      · exact h'
      · simp [h'] at hu
      · simp [h'] at hu
    exact not_circle_subset_realSegment hab hc hb hsub

/-- The segment is an arc. -/
theorem isSimpleArcCurve_segment : IsSimpleArcCurve 𝓘(ℝ, ℂ) crossMarks segment := by
  refine isSimpleArcCurve_realSegment (by norm_num) (by simp [crossMarks]) (by simp [crossMarks])
    fun x hx => ?_
  simp [crossMarks] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

/-- The segment from `-1/2` to `0`, both ends of which are inside the loop, is an arc. -/
theorem isSimpleArcCurve_innerSegment :
    IsSimpleArcCurve 𝓘(ℝ, ℂ) crossMarks (realSegment (-1 / 2) 0) := by
  refine isSimpleArcCurve_realSegment (by norm_num) (by simp [crossMarks]) (by simp [crossMarks])
    fun x hx => ?_
  simp [crossMarks] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

/-- The loop around the two punctures `0` and `-1/2`. -/
def loopArc : Arc 𝓘(ℝ, ℂ) crossMarks := Arc.mk _ isSimpleArcCurve_circle

/-- The arc of the segment. -/
def segmentArc : Arc 𝓘(ℝ, ℂ) crossMarks := Arc.mk _ isSimpleArcCurve_segment

/-- The loop has the one end `1`. -/
theorem ends_loopArc : loopArc.ends = {1} := by
  show sphere (0 : ℂ) 1 ∩ ↑crossMarks = _
  ext z
  simp [crossMarks]
  constructor
  · rintro ⟨hz, rfl | rfl | rfl | rfl⟩ <;> simp_all
  · rintro rfl; simp

/-- The segment has the ends `-2` and `-1/2`. -/
theorem ends_segmentArc : segmentArc.ends = {-2, ((-1 / 2 : ℝ) : ℂ)} := by
  show segment ∩ ↑crossMarks = _
  ext z
  simp [crossMarks, segment, mem_realSegment_iff (show (-2 : ℝ) < -1 / 2 by norm_num)]
  constructor
  · rintro ⟨hz, rfl | rfl | rfl | rfl⟩ <;> simp [Complex.ext_iff] at hz ⊢ <;> norm_num at *
  · rintro (rfl | rfl) <;> norm_num

/-- Every representative of the loop is the image of the circle under a homeomorphism fixing the
marked points. -/
theorem exists_homeomorph_of_rep {C : Set ℂ} (h : loopArc.IsRepresentative C) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ x ∈ crossMarks, φ x = x) ∧ φ '' sphere (0 : ℂ) 1 = C := by
  obtain ⟨hC, he⟩ := h
  exact exists_homeomorph_of_mk_eq _ _ he.symm

/-- A disc bounded by a representative of the loop holds the two punctures `0`, `-1/2` inside,
so the loop cuts out no once-punctured monogon. -/
theorem two_inside {C : Set ℂ} (h : loopArc.IsRepresentative C)
    {e : closedBall (0 : ℂ) 1 → ℂ} (he : Topology.IsEmbedding e)
    (hcirc : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = C) :
    {0, ((-1 / 2 : ℝ) : ℂ)} ⊆ (range e ∩ ↑crossMarks) \ C := by
  obtain ⟨φ, hfix, rfl⟩ := exists_homeomorph_of_rep h
  have hsub : (φ.symm ∘ e) '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ sphere (0 : ℂ) 1 := by
    rw [image_comp, hcirc, ← image_comp]
    simp
  have hball := ball_subset_range (φ.symm.continuous.comp he.continuous)
    (φ.symm.injective.comp he.injective).injOn hsub
  intro x hx
  have hxM : x ∈ crossMarks := by rcases hx with rfl | rfl <;> simp [crossMarks]
  have hxb : x ∈ ball (0 : ℂ) 1 := by
    rcases hx with rfl | rfl
    · exact mem_ball_self one_pos
    · rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
  obtain ⟨z, hz⟩ := hball hxb
  refine ⟨⟨⟨z, ?_⟩, hxM⟩, fun hxC => ?_⟩
  · rw [← hfix x hxM, ← hz]; simp
  · obtain ⟨y, hy, hyx⟩ := hxC
    obtain rfl : y = x := φ.injective (hyx.trans (hfix x hxM).symm)
    rw [mem_ball_zero_iff] at hxb
    rw [mem_sphere_zero_iff_norm] at hy
    exact hxb.ne hy

/-- The loop is not compatible with an arc from `-2` to a marked point inside the circle: any two
of their representatives cross. -/
theorem not_compatible_of_ends {a : Arc 𝓘(ℝ, ℂ) crossMarks} {q : ℂ} (hq : q ∈ crossMarks)
    (hq1 : ‖q‖ < 1) (ha : a.ends = {-2, q}) : ¬ loopArc.Compatible a := by
  have h1q : (1 : ℂ) ∉ ({-2, q} : Set ℂ) := by
    rintro (e | e)
    · simp [Complex.ext_iff] at e; norm_num at e
    · rw [← mem_singleton_iff.1 e] at hq1; simp at hq1
  rintro (h | ⟨C, C', hC, ⟨hC', hC'e⟩, hdis⟩)
  · exact h1q (ha ▸ h ▸ ends_loopArc.symm ▸ rfl)
  have heC : C ∩ ↑crossMarks = {1} := by
    obtain ⟨hC, he⟩ := hC
    exact (congrArg Arc.ends he).trans ends_loopArc
  have heC' : C' ∩ ↑crossMarks = {-2, q} :=
    (congrArg Arc.ends hC'e).trans ha
  obtain ⟨φ, hfix, hCC⟩ := exists_homeomorph_of_rep hC
  obtain ⟨δ, hδ, hr, -, -, -, hin⟩ := hC'.1
  have key : ∀ x ∈ C' ∩ (crossMarks : Set ℂ), x = δ 0 ∨ x = δ 1 := by
    rintro x ⟨hx, hxM⟩
    obtain ⟨t, rfl⟩ := hr.symm ▸ hx
    by_contra hne
    push Not at hne
    exact (hin t (fun e => hne.1 (e ▸ rfl)) (fun e => hne.2 (e ▸ rfl))).1 hxM
  have hsep : ∀ γ : unitInterval → ℂ, Continuous γ → γ 0 = q → γ 1 = -2 →
      ∃ t, γ t ∈ C := fun γ hγ h0 h1 => by
    have f0 : φ.symm q = q :=
      φ.symm_apply_eq.2 (hfix _ hq).symm
    have f1 : φ.symm (-2) = -2 := φ.symm_apply_eq.2 (hfix _ (by simp [crossMarks])).symm
    have h01 : ‖φ.symm (γ 0)‖ ≤ 1 ∧ 1 ≤ ‖φ.symm (γ 1)‖ := by
      rw [h0, f0, h1, f1]
      exact ⟨hq1.le, by norm_num⟩
    obtain ⟨t, ht⟩ := intermediate_value_univ (X := unitInterval) 0 1
      (continuous_norm.comp (φ.symm.continuous.comp hγ)) h01
    exact ⟨t, hCC ▸ ⟨_, mem_sphere_zero_iff_norm.2 ht, by simp⟩⟩
  have hmeet : ∃ t, δ t ∈ C := by
    have hne : q ≠ -2 := fun e => by rw [e] at hq1; norm_num at hq1
    have hq : q ∈ C' ∩ ↑crossMarks := heC'.symm ▸ Or.inr rfl
    have hp : (-2 : ℂ) ∈ C' ∩ ↑crossMarks := heC'.symm ▸ Or.inl rfl
    rcases key _ hq with a | a <;> rcases key _ hp with b | b
    · exact absurd (a.trans b.symm) hne
    · exact hsep δ hδ a.symm b.symm
    · obtain ⟨t, ht⟩ := hsep (δ ∘ unitInterval.symm) (hδ.comp unitInterval.continuous_symm)
        (by simp [a]) (by simp [b])
      exact ⟨_, ht⟩
    · exact absurd (a.trans b.symm) hne
  obtain ⟨t, ht⟩ := hmeet
  have htC : δ t ∈ C' := hr ▸ mem_range_self t
  have h1 : δ t ∈ ({1} : Set ℂ) := heC ▸ ⟨ht, hdis ⟨ht, htC⟩⟩
  have h2 : δ t ∈ ({-2, q} : Set ℂ) := heC' ▸ ⟨htC, hdis ⟨ht, htC⟩⟩
  rw [mem_singleton_iff.1 h1] at h2
  exact h1q h2

/-- The loop and the segment are not compatible: any two of their representatives cross. -/
theorem not_compatible : ¬ loopArc.Compatible segmentArc :=
  not_compatible_of_ends (by simp [crossMarks]) (by rw [Complex.norm_real]; norm_num)
    ends_segmentArc

end MarkedSurface.PlanarCrossing
