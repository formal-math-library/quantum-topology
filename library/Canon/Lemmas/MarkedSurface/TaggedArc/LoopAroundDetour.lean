/-
A loop that encloses one of the two detours around a point of the plane and not the other.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.DetourArcs

/-!
# A loop around one detour

In the plane with the marked points `0`, `1/2` and `1` the two detours from `0` to `1`, above and
below `1/2`, have the same ends. The loop at `0` which is closely wrapped around the upper detour
cuts out a monogon with the sole puncture `1`; it encloses the upper detour and not the lower one.
So an enclosing loop is not determined by its base point and the puncture inside it.

## Main statements

* `MarkedSurface.PlanarCurves.aroundDisc_spec`: the loop bounds a disc with the upper detour.
* `MarkedSurface.PlanarCurves.not_subset_range`: such a disc does not contain the lower one.
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace MarkedSurface.PlanarCurves

/-- The plane with the unit disc moved over the upper detour: the point `1` of the circle goes to
`0` and `-2/3` goes to `1`. -/
def aroundDetour : ℂ ≃ₜ ℂ where
  toFun z := shear 1 (3 / 5 * (1 - z))
  invFun z := 1 - 5 / 3 * (shear 1).symm z
  left_inv z := by simp; ring
  right_inv z := by
    show shear 1 (3 / 5 * (1 - (1 - 5 / 3 * (shear 1).symm z))) = z
    rw [show (3 / 5 * (1 - (1 - 5 / 3 * (shear 1).symm z)) : ℂ) = (shear 1).symm z by ring]
    exact (shear 1).apply_symm_apply z
  continuous_toFun := (shear 1).continuous.comp (by fun_prop)
  continuous_invFun := continuous_const.sub (continuous_const.mul (shear 1).symm.continuous)

/-- A shear fixes `0`. -/
theorem shear_zero_right (c : ℝ) : shear c 0 = 0 := by simp [shear, Complex.ext_iff]

/-- A shear fixes `1`. -/
theorem shear_one_right (c : ℝ) : shear c 1 = 1 := by simp [shear, Complex.ext_iff]

/-- A shear brings the point `c` below `1/2` to `1/2`. -/
theorem shear_half (c : ℝ) : shear c (1 / 2 - c * Complex.I) = 1 / 2 := by
  apply Complex.ext
  · simp [shear]
  · simp [shear]
    rw [show Real.pi * 2⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring

/-- The loop is based at `0`. -/
theorem aroundDetour_one : aroundDetour 1 = 0 := by
  show shear 1 (3 / 5 * (1 - 1)) = 0
  rw [sub_self, mul_zero, shear_zero_right]

/-- The point `1` is inside the loop. -/
theorem aroundDetour_inner : aroundDetour (-2 / 3) = 1 := by
  show shear 1 (3 / 5 * (1 - -2 / 3)) = 1
  rw [show (3 / 5 * (1 - -2 / 3) : ℂ) = 1 by norm_num, shear_one_right]

/-- The point that comes to `1/2`. -/
theorem aroundDetour_outer : aroundDetour (1 / 6 + 5 / 3 * Complex.I) = 1 / 2 := by
  show shear 1 (3 / 5 * (1 - (1 / 6 + 5 / 3 * Complex.I))) = 1 / 2
  rw [show (3 / 5 * (1 - (1 / 6 + 5 / 3 * Complex.I)) : ℂ) = 1 / 2 - (1 : ℝ) * Complex.I by
    push_cast; ring, shear_half]

/-- The loop at `0` around the upper detour. -/
def aroundCurve : Set ℂ := aroundDetour '' sphere (0 : ℂ) 1

/-- The point `1/2` is outside the loop. -/
theorem norm_outer : 1 < ‖(1 / 6 + 5 / 3 * Complex.I : ℂ)‖ := by
  refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
  norm_num

/-- The loop has the one marked point `0`. -/
theorem aroundCurve_inter : aroundCurve ∩ ↑detourMarks = {0} := by
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    rw [mem_sphere_zero_iff_norm] at hw
    simp only [detourMarks, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz ⊢
    rcases hz with h | h | h
    · exact h
    · have := aroundDetour.injective (h.trans aroundDetour_outer.symm)
      exact absurd hw (this ▸ norm_outer.ne')
    · have := aroundDetour.injective (h.trans aroundDetour_inner.symm)
      rw [this] at hw
      norm_num at hw
  · rintro rfl
    exact ⟨⟨1, by simp, aroundDetour_one⟩, by simp [detourMarks]⟩

/-- A disc of the plane with its circle on the loop contains what the loop encloses. -/
theorem image_ball_subset_range {e : closedBall (0 : ℂ) 1 → ℂ} (hc : Continuous e)
    (hinj : InjOn e {z | (z : ℂ) ∈ ball (0 : ℂ) 1})
    (hsub : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ aroundCurve) :
    aroundDetour '' ball (0 : ℂ) 1 ⊆ range e := by
  have h := PlanarCrossing.ball_subset_range (aroundDetour.symm.continuous.comp hc)
    (aroundDetour.symm.injective.comp_injOn hinj) (by
      rw [image_comp]
      refine (image_mono hsub).trans ?_
      rw [aroundCurve, ← image_comp]
      simp)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw⟩ := h hz
  exact ⟨w, by simp [← hw]⟩

/-- The loop around the upper detour is an arc. -/
theorem isSimpleArcCurve_around : IsSimpleArcCurve 𝓘(ℝ, ℂ) detourMarks aroundCurve := by
  obtain ⟨e0, e1⟩ := circlePath_ends
  have h0 : (0 : ℂ) ∈ detourMarks := by simp [detourMarks]
  refine ⟨⟨aroundDetour ∘ circlePath, aroundDetour.continuous.comp continuous_circlePath, ?_, ?_,
    ?_, fun s t h => circlePath_inj (aroundDetour.injective h), fun t n0 n1 => ⟨fun hm => ?_, ?_⟩⟩,
    ?_⟩
  · rw [range_comp, range_circlePath]; rfl
  · simpa [e0, aroundDetour_one] using h0
  · simpa [e1, aroundDetour_one] using h0
  · have hs : aroundDetour (circlePath t) ∈ aroundCurve :=
      mem_image_of_mem _ (range_circlePath ▸ mem_range_self t)
    have h2 : aroundDetour (circlePath t) = aroundDetour 1 :=
      (mem_singleton_iff.1 (aroundCurve_inter ▸ (⟨hs, hm⟩ : _ ∈ aroundCurve ∩ ↑detourMarks))).trans
        aroundDetour_one.symm
    rcases circlePath_inj ((aroundDetour.injective h2).trans e0.symm) with h | ⟨-, h⟩ | ⟨h, -⟩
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
    obtain ⟨z, hz⟩ := image_ball_subset_range hc hb hsub
      (mem_image_of_mem _ (mem_ball_zero_iff.2 (by norm_num : ‖(-2 / 3 : ℂ)‖ < 1)))
    rw [aroundDetour_inner] at hz
    have h1 : e z ∈ aroundCurve ∩ ↑detourMarks :=
      ⟨(hM z (hz ▸ by simp [detourMarks])).2, hz ▸ by simp [detourMarks]⟩
    rw [aroundCurve_inter, hz] at h1
    exact one_ne_zero h1

/-- The detour on the side of `c` as an arc. -/
def detourArc (c : ℝ) (hc : c ≠ 0) : Arc 𝓘(ℝ, ℂ) detourMarks :=
  Arc.mk _ (isSimpleArcCurve_detour c hc)

/-- The loop around the upper detour as an arc. -/
def aroundArc : Arc 𝓘(ℝ, ℂ) detourMarks := Arc.mk _ isSimpleArcCurve_around

/-- A detour has the ends `0` and `1`. -/
theorem ends_detourArc (c : ℝ) (hc : c ≠ 0) : (detourArc c hc).ends = {0, 1} := by
  show detour c ∩ ↑detourMarks = _
  ext z
  constructor
  · rintro ⟨⟨_, ⟨t, rfl⟩, rfl⟩, hz⟩
    simp only [detourMarks, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz ⊢
    rcases hz with h | h | h
    · exact Or.inl h
    · have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp [shear, segmentPath] at hr hi
      rw [hr, show Real.pi * 2⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two] at hi
      simp [hc] at hi
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨⟨0, ⟨0, by simp [segmentPath]⟩, shear_zero_right c⟩, by simp [detourMarks]⟩
    · exact ⟨⟨1, ⟨1, by simp [segmentPath]⟩, shear_one_right c⟩, by simp [detourMarks]⟩

/-- The disc over the upper detour. -/
def aroundDisc (z : closedBall (0 : ℂ) 1) : ℂ := aroundDetour z

/-- The upper detour is in the disc. -/
theorem detour_subset_aroundDisc : detour 1 ⊆ range aroundDisc := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  have ht : ‖(1 - 5 / 3 * (t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [show (1 - 5 / 3 * (t : ℝ) : ℂ) = ((1 - 5 / 3 * (t : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]
  refine ⟨⟨_, mem_closedBall_zero_iff.2 ht⟩, ?_⟩
  show shear 1 (3 / 5 * (1 - (1 - 5 / 3 * (t : ℝ)))) = _
  rw [segmentPath]
  congr 1
  push_cast
  ring

/-- The disc is bounded by the loop, it contains the upper detour, and its marked point off the loop
is `1`. -/
theorem aroundDisc_spec : Topology.IsEmbedding aroundDisc ∧
    aroundDisc '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = aroundCurve ∧ detour 1 ⊆ range aroundDisc ∧
      (range aroundDisc ∩ ↑detourMarks) \ aroundCurve = {1} := by
  refine ⟨aroundDetour.isEmbedding.comp .subtypeVal, ?_, detour_subset_aroundDisc, ?_⟩
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_image_of_mem _ hw
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, sphere_subset_closedBall hw⟩, hw, rfl⟩
  · ext z
    constructor
    · rintro ⟨⟨⟨w, rfl⟩, hM⟩, hC⟩
      have hM' := hM
      simp only [detourMarks, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hM'
      rcases hM' with h | h | h
      · exact absurd (by rw [h]; exact ⟨1, by simp, aroundDetour_one⟩) hC
      · have := aroundDetour.injective (h.trans aroundDetour_outer.symm)
        exact absurd (mem_closedBall_zero_iff.1 w.2) (this ▸ norm_outer.not_ge)
      · exact h
    · rintro rfl
      refine ⟨⟨⟨⟨-2 / 3, mem_closedBall_zero_iff.2 (by norm_num)⟩, aroundDetour_inner⟩,
        by simp [detourMarks]⟩, fun h => ?_⟩
      have h1 : (1 : ℂ) ∈ aroundCurve ∩ ↑detourMarks := ⟨h, by simp [detourMarks]⟩
      rw [aroundCurve_inter] at h1
      exact one_ne_zero h1

/-- Every disc bounded by a copy of the loop holds a path that passes above `1/2`. -/
theorem passesAbove_range {C : Set ℂ} (h : aroundArc.IsRepresentative C)
    {e : closedBall (0 : ℂ) 1 → ℂ} (he : Topology.IsEmbedding e)
    (hcirc : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = C) : PassesAbove (range e) := by
  let inv : Arc 𝓘(ℝ, ℂ) detourMarks → Prop :=
    Quot.lift (fun C => ∀ e : closedBall (0 : ℂ) 1 → ℂ, Topology.IsEmbedding e →
      e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = C.1 → PassesAbove (range e)) fun C C' hiso => by
      obtain ⟨φ, hφ, hφ0, hfix, hCC⟩ := hiso
      refine propext ⟨fun H e he hc => ?_, fun H e he hc => ?_⟩
      · have := H ((φ 1).symm ∘ e) ((φ 1).symm.isEmbedding.comp he)
          (by rw [image_comp, hc, ← hCC, ← image_comp]; simp)
        rw [range_comp] at this
        have h2 := (passesAbove_image_iff φ hφ hφ0 hfix _).2 this
        rw [← image_comp] at h2
        simpa using h2
      · have := H (φ 1 ∘ e) ((φ 1).isEmbedding.comp he) (by rw [image_comp, hc, hCC])
        rw [range_comp] at this
        exact (passesAbove_image_iff φ hφ hφ0 hfix _).1 this
  have hinv : inv aroundArc := fun e he hc => by
    have hsub := image_ball_subset_range he.continuous he.injective.injOn hc.le
    have hcl : aroundDetour '' closedBall (0 : ℂ) 1 ⊆ range e :=
      (image_mono (closure_ball (0 : ℂ) one_ne_zero).ge).trans
        ((image_closure_subset_closure_image aroundDetour.continuous).trans
          (closure_minimal hsub (isCompact_range he.continuous).isClosed))
    obtain ⟨L, h0, h1, hL⟩ := passesAbove_detour
    refine ⟨L, h0, h1, fun t => hcl ?_⟩
    obtain ⟨z, hz⟩ := detour_subset_aroundDisc (hL t)
    exact ⟨z, z.2, hz⟩
  obtain ⟨hC, hC'⟩ := h
  exact (congrArg inv hC').mpr hinv e he hcirc

/-- A path in a disc off `1/2` between `0` and `1` passes `1/2` on the same side as the others. -/
theorem passesAbove_of_subset_range {C : Set ℂ} {e : closedBall (0 : ℂ) 1 → ℂ}
    (he : Topology.IsEmbedding e) (hhalf : (1 / 2 : ℂ) ∉ range e) (h : PassesAbove (range e))
    (hC : C ⊆ range e) {γ : unitInterval → ℂ} (hγ : Continuous γ) (hr : range γ ⊆ C)
    (h0 : γ 0 = 0) (h1 : γ 1 = 1) : PassesAbove C := by
  obtain ⟨L, a, b, hL⟩ := h
  let E := he.toHomeomorph
  let u : unitInterval → closedBall (0 : ℂ) 1 := fun t => E.symm ⟨Complex.exp (L t) + 1 / 2, hL t⟩
  let v : unitInterval → closedBall (0 : ℂ) 1 := fun t => E.symm ⟨γ t, hC (hr (mem_range_self t))⟩
  have hu : Continuous u := E.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have hv : Continuous v := E.symm.continuous.comp (hγ.subtype_mk _)
  have heu : ∀ t, e (u t) = Complex.exp (L t) + 1 / 2 := fun t =>
    congrArg Subtype.val (E.apply_symm_apply ⟨Complex.exp (L t) + 1 / 2, hL t⟩)
  have hev : ∀ t, e (v t) = γ t := fun t =>
    congrArg Subtype.val (E.apply_symm_apply ⟨γ t, hC (hr (mem_range_self t))⟩)
  let w : unitInterval × unitInterval → closedBall (0 : ℂ) 1 := fun x =>
    ⟨(1 - (x.1 : ℝ)) • (u x.2 : ℂ) + (x.1 : ℝ) • (v x.2 : ℂ),
      convex_closedBall (0 : ℂ) 1 (u x.2).2 (v x.2).2 (by linarith [x.1.2.2]) x.1.2.1 (by ring)⟩
  have hw : Continuous w := by
    refine Continuous.subtype_mk ?_ _
    have hu' : Continuous fun x : unitInterval × unitInterval => (u x.2 : ℂ) :=
      continuous_subtype_val.comp (hu.comp continuous_snd)
    have hv' : Continuous fun x : unitInterval × unitInterval => (v x.2 : ℂ) :=
      continuous_subtype_val.comp (hv.comp continuous_snd)
    fun_prop
  have hwc : ∀ t, u t = v t → ∀ s, w (s, t) = u t := fun t ht s => Subtype.ext (by
    simp only [w, ← ht, ← add_smul, sub_add_cancel, one_smul])
  have hend : Complex.exp (L 0) + 1 / 2 = 0 ∧ Complex.exp (L 1) + 1 / 2 = 1 := by
    rw [a, b, Complex.exp_add, Complex.exp_log (by norm_num), Complex.exp_pi_mul_I]
    norm_num
  have e0 : u 0 = v 0 := he.injective (by rw [heu, hev, h0, hend.1])
  have e1 : u 1 = v 1 := he.injective (by rw [heu, hev, h1, hend.2])
  have hw0 : ∀ t, w (0, t) = u t := fun t => Subtype.ext (by simp [w])
  have hw1 : ∀ t, w (1, t) = v t := fun t => Subtype.ext (by simp [w])
  obtain ⟨L', a', b', hL'⟩ := exists_lift_end ⟨fun x => e (w x), he.continuous.comp hw⟩
    (fun s t h => hhalf ⟨_, h⟩)
    (fun s => congrArg e ((hwc 0 e0 s).trans (hwc 0 e0 0).symm))
    (fun s => congrArg e ((hwc 1 e1 s).trans (hwc 1 e1 0).symm)) L
    (fun t => by
      show _ = e (w (0, t)) - 1 / 2
      rw [hw0, heu, add_sub_cancel_right])
  refine ⟨L', a'.trans a, b'.trans b, fun t => ?_⟩
  rw [hL' t]
  show e (w (1, t)) ∈ C
  rw [hw1, hev]
  exact hr (mem_range_self t)

/-- A representative of the lower detour does not pass above `1/2`. -/
theorem not_passesAbove_of_isRepresentative {C : Set ℂ}
    (h : (detourArc (-1) (by norm_num)).IsRepresentative C) : ¬ PassesAbove C := by
  let inv : Arc 𝓘(ℝ, ℂ) detourMarks → Prop :=
    Quot.lift (fun C => PassesAbove C.1) fun C C' hiso => by
      obtain ⟨φ, hφ, hφ0, hfix, hCC⟩ := hiso
      rw [← hCC]
      exact propext (passesAbove_image_iff φ hφ hφ0 hfix _).symm
  obtain ⟨hC, e⟩ := h
  exact fun hab => not_passesAbove_detour ((congrArg inv e).mp hab)

/-- A disc that is bounded by a copy of the loop and has the marked point `1` inside contains no copy
of the lower detour, which has the same ends as the upper one. -/
theorem not_subset_range {C C' : Set ℂ} (hC : aroundArc.IsRepresentative C)
    (hC' : (detourArc (-1) (by norm_num)).IsRepresentative C') {e : closedBall (0 : ℂ) 1 → ℂ}
    (he : Topology.IsEmbedding e) (hcirc : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = C)
    (hM : (range e ∩ ↑detourMarks) \ C = {1}) : ¬ C' ⊆ range e := fun hsub => by
  have hends : C' ∩ ↑detourMarks = {0, 1} := by
    obtain ⟨_, h⟩ := hC'
    exact (congrArg Arc.ends h).trans (ends_detourArc _ _)
  have hCends : C ∩ ↑detourMarks = {0} := by
    obtain ⟨_, h⟩ := hC
    exact (congrArg Arc.ends h).trans aroundCurve_inter
  have hhalf : (1 / 2 : ℂ) ∉ range e := fun h => by
    have hm : (1 / 2 : ℂ) ∈ detourMarks := by simp [detourMarks]
    by_cases hc : (1 / 2 : ℂ) ∈ C
    · have : (1 / 2 : ℂ) ∈ C ∩ ↑detourMarks := ⟨hc, hm⟩
      rw [hCends] at this
      norm_num at this
    · have : (1 / 2 : ℂ) ∈ (range e ∩ ↑detourMarks) \ C := ⟨⟨h, hm⟩, hc⟩
      rw [hM] at this
      norm_num at this
  refine not_passesAbove_of_isRepresentative hC' ?_
  obtain ⟨hsc, -⟩ := id hC'
  obtain ⟨δ, hδ, hr, -, -, -, hin⟩ := hsc.1
  have key : ∀ x ∈ ({0, 1} : Set ℂ), x = δ 0 ∨ x = δ 1 := by
    rw [← hends]
    rintro x ⟨hx, hxM⟩
    obtain ⟨t, rfl⟩ := hr.symm ▸ hx
    by_contra hne
    push Not at hne
    exact (hin t (fun e => hne.1 (e ▸ rfl)) (fun e => hne.2 (e ▸ rfl))).1 hxM
  have hp := passesAbove_range hC he hcirc
  rcases key 0 (Or.inl rfl) with h0 | h0 <;> rcases key 1 (Or.inr rfl) with h1 | h1
  · exact absurd (h0.trans h1.symm) zero_ne_one
  · exact passesAbove_of_subset_range he hhalf hp hsub hδ hr.le h0.symm h1.symm
  · exact passesAbove_of_subset_range he hhalf hp hsub (hδ.comp unitInterval.continuous_symm)
      ((range_comp_subset_range _ _).trans hr.le) (by simp [h0]) (by simp [h1])
  · exact absurd (h0.trans h1.symm) zero_ne_one

end MarkedSurface.PlanarCurves
