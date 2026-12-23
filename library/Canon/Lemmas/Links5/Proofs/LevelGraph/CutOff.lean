/-
Inessential arcs of meridional surfaces cut off discs.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsDiscSquare
import Canon.Lemmas.Links5.Proofs.LevelGraph.Setting
import Canon.Models.InvarianceOfDomain.Final

/-!
# Inessential arcs cut off discs

An arc of a meridional surface is inessential if it is parallel into the boundary.  The
rectangle between the arc and the boundary is then a disc of the sphere.  By invariance of domain it
meets the tube in three of its sides only.

## Main results

* `Links5.LevelGraph.exists_disc_square`: the disc as a square with one side on the upper half
  circle.
* `Links5.LevelGraph.exists_isCutOff`: an inessential arc cuts off a disc.

This file contains auxiliary lemmas only.
-/

open Set Topology Metric Filter FloerAnalysis.Cells
open Canon.SpherePair (SphereLevel)
open Published5 (IsTube MeridionalSurface)
open scoped Manifold

noncomputable section

namespace Links5.LevelGraph

/-- **The disc as a square**: one side lies on the upper half circle, and the other three on the
lower one. -/
theorem exists_disc_square : ∃ ρ : ℂ → ℝ × ℝ, ContinuousOn ρ (closedBall 0 1) ∧
    InjOn ρ (closedBall 0 1) ∧ MapsTo ρ (closedBall 0 1) (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ w ∈ closedBall (0 : ℂ) 1,
      (ρ w).1 = 0 ∨ (ρ w).1 = 1 ∨ (ρ w).2 = 1 ↔ ‖w‖ = 1 ∧ w.im ≤ 0) ∧
    ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → (ρ w).2 = 0 := by
  set F := boxHomeomorph 1 1 one_pos one_pos
  -- the half disc below, and the half square below
  set u : ℂ → ℂ := fun w => ⟨w.re, (w.im - √(1 - w.re ^ 2)) / 2⟩
  have hu : Continuous u := by
    refine Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun w : ℂ => (w.re, (w.im - √(1 - w.re ^ 2)) / 2)) ?_
    fun_prop
  have hui : Function.Injective u := fun v w h => by
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    change v.re = w.re at h1
    change (v.im - √(1 - v.re ^ 2)) / 2 = (w.im - √(1 - w.re ^ 2)) / 2 at h2
    rw [h1] at h2
    exact Complex.ext h1 (by linarith)
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hroot : ∀ w ∈ closedBall (0 : ℂ) 1, √(1 - w.re ^ 2) ^ 2 = 1 - w.re ^ 2 ∧
      |w.im| ≤ √(1 - w.re ^ 2) := fun w hw => by
    have h1 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw)
    rw [hnorm] at h1
    exact ⟨Real.sq_sqrt (by nlinarith [sq_nonneg w.im]), Real.abs_le_sqrt (by linarith)⟩
  have him : ∀ w ∈ closedBall (0 : ℂ) 1, (u w).im ≤ 0 := fun w hw => by
    have := (abs_le.1 (hroot w hw).2).2
    change (w.im - √(1 - w.re ^ 2)) / 2 ≤ 0
    linarith
  have hle : ∀ w ∈ closedBall (0 : ℂ) 1, ‖u w‖ ≤ 1 ∧ (‖u w‖ = 1 ↔ ‖w‖ = 1 ∧ w.im ≤ 0) := by
    intro w hw
    obtain ⟨h1, h2⟩ := hroot w hw
    have h2 := abs_le.1 h2
    have h3 := hnorm (u w)
    change ‖u w‖ ^ 2 = w.re ^ 2 + ((w.im - √(1 - w.re ^ 2)) / 2) ^ 2 at h3
    set s := √(1 - w.re ^ 2)
    have h4 : 1 - ‖u w‖ ^ 2 = (s + w.im) / 2 * ((3 * s - w.im) / 2) := by
      rw [h3]
      linear_combination (-1 : ℝ) * h1
    have h5 : ‖u w‖ = 1 ↔ s + w.im = 0 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
      constructor
      · intro h
        rw [h, sub_self, eq_comm, mul_eq_zero] at h4
        rcases h4 with h4 | h4 <;> linarith
      · intro h
        rw [h] at h4
        linarith
    refine ⟨(sq_le_one_iff₀ (norm_nonneg _)).1 ?_, h5.trans ?_⟩
    · have := mul_nonneg (by linarith : 0 ≤ (s + w.im) / 2) (by linarith : 0 ≤ (3 * s - w.im) / 2)
      linarith
    · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero, hnorm]
      constructor
      · intro h
        exact ⟨by nlinarith, by linarith⟩
      · rintro ⟨h6, h7⟩
        rcases mul_eq_zero.1 (show (s + w.im) * (s - w.im) = 0 by linarith) with h | h <;> linarith
  have hF : ∀ v : ℂ, ∃ r : ℝ, 0 < r ∧ v = r • F.symm v := fun v => by
    obtain ⟨r, hr, hv⟩ : ∃ r : ℝ, 0 ≤ r ∧ F (F.symm v) = r • F.symm v :=
      ⟨_, div_nonneg (gauge_nonneg _) (gauge_nonneg _), gaugeRescale_def _ _ _⟩
    rw [F.apply_symm_apply] at hv
    rcases hr.eq_or_lt with rfl | hr
    · rw [zero_smul] at hv
      have h0 : F.symm v = 0 := by
        rw [hv, F.symm_apply_eq]
        exact (gaugeRescale_zero _ _).symm
      exact ⟨1, one_pos, by rw [h0, hv, smul_zero]⟩
    · exact ⟨r, hr, hv⟩
  have hbox : ∀ w ∈ closedBall (0 : ℂ) 1, F.symm (u w) ∈ box 1 1 ∧
      (F.symm (u w) ∈ interior (box 1 1) ↔ ‖u w‖ < 1) := fun w hw => by
    constructor
    · rw [← F.injective.mem_set_image, F.apply_symm_apply, image_boxHomeomorph]
      exact mem_closedBall_zero_iff.2 (hle w hw).1
    · rw [← F.injective.mem_set_image, F.apply_symm_apply, image_boxHomeomorph_interior,
        mem_ball_zero_iff]
  have him' : ∀ w ∈ closedBall (0 : ℂ) 1, (F.symm (u w)).im ≤ 0 := fun w hw => by
    obtain ⟨r, hr, h⟩ := hF (u w)
    have h := congrArg Complex.im h
    rw [Complex.smul_im, smul_eq_mul] at h
    exact nonpos_of_mul_nonpos_right (h ▸ him w hw) hr
  refine ⟨fun w => (((F.symm (u w)).re + 1) / 2, -(F.symm (u w)).im), ?_, ?_, ?_, ?_, ?_⟩
  · exact (by fun_prop : Continuous _).continuousOn
  · intro v hv w hw h
    refine hui (F.symm.injective (Complex.ext ?_ ?_))
    · have := congrArg Prod.fst h
      dsimp only at this
      linarith
    · exact neg_injective (congrArg Prod.snd h)
  · intro w hw
    have h := mem_box.1 (hbox w hw).1
    have h1 := abs_le.1 h.1
    have h2 := abs_le.1 h.2
    have h3 := him' w hw
    exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, by dsimp only; linarith,
      by dsimp only; linarith⟩
  · intro w hw
    obtain ⟨h1, h2⟩ := mem_box.1 (hbox w hw).1
    have h3 := him' w hw
    have h4 := mem_interior_box.symm.trans (hbox w hw).2
    rw [← (hle w hw).2]
    constructor
    · intro h
      refine (hle w hw).1.antisymm (not_lt.1 fun hlt => ?_)
      obtain ⟨h5, h6⟩ := h4.2 hlt
      have h5 := abs_lt.1 h5
      have h6 := abs_lt.1 h6
      rcases h with h | h | h <;> linarith
    · intro h
      by_contra! hn
      refine (h4.1 ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, by linarith⟩⟩).ne h
      · exact (abs_le.1 h1).1.lt_of_ne fun h => hn.1 (by rw [← h]; norm_num)
      · exact (abs_le.1 h1).2.lt_of_ne fun h => hn.2.1 (by rw [h]; norm_num)
      · exact (abs_le.1 h2).1.lt_of_ne fun h => hn.2.2 (by rw [← h]; norm_num)
  · intro w hw hi
    have h1 : (u w).im = 0 := by
      have h := hnorm w
      rw [hw] at h
      change (w.im - √(1 - w.re ^ 2)) / 2 = 0
      rw [show 1 - w.re ^ 2 = w.im ^ 2 by linarith, Real.sqrt_sq hi.le, sub_self, zero_div]
    obtain ⟨r, hr, h⟩ := hF (u w)
    rw [h, Complex.smul_im, smul_eq_mul] at h1
    exact neg_eq_zero.2 ((mul_eq_zero.1 h1).resolve_left hr.ne')

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : Circle × ℂ → M} {e : X → M} {L : SphereLevel f}
  {P : MeridionalSurface (halfTube f) X}

/-- The boundary of the exterior is its part in the closed tube of radius one half. -/
theorem IsPunctured.mem_boundary_iff (hP : IsPunctured e L P) {x : X} :
    x ∈ TopManifold.boundary 3 X ↔ e x ∈ f '' (univ ×ˢ closedBall 0 (1 / 2)) := by
  constructor
  · intro hx
    obtain ⟨⟨z, w⟩, rfl⟩ := P.exists_torus_eq hx
    exact ⟨(z, w / 2), ⟨trivial, by simp [Circle.norm_coe]⟩, (hP.torus_eq z w).symm⟩
  · rintro ⟨⟨z, v⟩, ⟨-, hv⟩, hx⟩
    have hv1 : ‖v‖ = 1 / 2 := (mem_closedBall_zero_iff.1 hv).eq_of_not_lt fun h =>
      hP.range_eq.subset (mem_range_self x) (mem_openTube_halfTube.2 ⟨z, v, h, hx⟩)
    obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = 2 * v :=
      ⟨⟨2 * v, mem_sphere_zero_iff_norm.2 (by simp [hv1])⟩, rfl⟩
    have h : e (P.torus (z, w)) = e x := by
      rw [hP.torus_eq, hw, mul_div_cancel_left₀ v two_ne_zero, hx]
    exact hP.isEmbedding.injective h ▸ P.torus_mem_boundary _

/-- **An inessential arc of a meridional surface cuts off a disc** of the sphere. -/
theorem exists_isCutOff (hf : IsOpenEmbedding f) (hP : IsPunctured e L P) {α : ℝ → X}
    (hα : ContinuousOn α (Icc 0 1)) (hinj : InjOn α (Icc 0 1)) (hαP : MapsTo α (Icc 0 1) P.surface)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ TopManifold.boundary 3 X ↔ t = 0 ∨ t = 1)
    (h : P.IsInessential (α '' Icc 0 1)) : ∃ D, IsCutOff L (e '' (α '' Icc 0 1)) D := by
  obtain ⟨h, hh, h0, h1, hs⟩ := h
  -- the rectangle, as a map of the plane
  let A : ℝ → {x : P.surface | (x : X) ∈ α '' Icc 0 1} := fun t =>
    ⟨⟨α (projIcc 0 1 zero_le_one t), hαP (projIcc 0 1 zero_le_one t).2⟩,
      mem_image_of_mem α (projIcc 0 1 zero_le_one t).2⟩
  have hA : Continuous A := ((hα.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun t => (projIcc 0 1 zero_le_one t).2).subtype_mk _).subtype_mk _
  let H : ℝ × ℝ → P.surface := fun q => h (A q.1, projIcc 0 1 zero_le_one q.2)
  have hH : Continuous H := hh.continuous.comp
    ((hA.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  have hHi : InjOn H (Icc 0 1 ×ˢ Icc 0 1) := fun p hp q hq hpq => by
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hh.injective hpq)
    have h2 : α (projIcc 0 1 zero_le_one p.1) = α (projIcc 0 1 zero_le_one q.1) :=
      congrArg (fun x : {x : P.surface | (x : X) ∈ α '' Icc 0 1} => ((x : P.surface) : X)) h2
    have h3 : (projIcc 0 1 zero_le_one p.2 : ℝ) = projIcc 0 1 zero_le_one q.2 :=
      congrArg Subtype.val h3
    rw [projIcc_of_mem _ hp.1, projIcc_of_mem _ hq.1] at h2
    rw [projIcc_of_mem _ hp.2, projIcc_of_mem _ hq.2] at h3
    exact Prod.ext (hinj hp.1 hq.1 h2) h3
  have hA' : ∀ t ∈ Icc (0 : ℝ) 1, ((A t : P.surface) : X) = α t := fun t ht =>
    congrArg (fun t => α t) (congrArg Subtype.val (projIcc_of_mem zero_le_one ht))
  have hH0 : ∀ t ∈ Icc (0 : ℝ) 1, (H (t, 0) : X) = α t := fun t ht => by
    rw [← hA' t ht, ← h0 (A t)]
    exact congrArg (fun s => (h (A t, s) : X)) (projIcc_left zero_le_one)
  have hH1 : ∀ t, (H (t, 1) : X) ∈ TopManifold.boundary 3 X := fun t => by
    show (h (A t, projIcc 0 1 zero_le_one 1) : X) ∈ _
    rw [projIcc_right]
    exact h1 (A t)
  -- the rectangle in the sphere
  have hc : IsEmbedding fun y => L.collar (y, 0) :=
    L.collar_isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ q, L.collar (G q, 0) = e (H q) :=
    Classical.skolem.1 fun q => (L.side_eq_zero_iff _).1 ((hP.mem_surface_iff _).1 (H q).2)
  have hGc : Continuous G := hc.isInducing.continuous_iff.2 ((hP.isEmbedding.continuous.comp
    (continuous_subtype_val.comp hH)).congr fun q => (hG q).symm)
  have hGi : InjOn G (Icc 0 1 ×ˢ Icc 0 1) := fun p hp q hq hpq =>
    hHi hp hq (Subtype.ext (hP.isEmbedding.injective (by rw [← hG, ← hG, hpq])))
  have hside : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ((H q : X) ∈ TopManifold.boundary 3 X ↔ q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 1) := by
    rintro ⟨t, s⟩ ⟨ht, hs'⟩
    constructor
    · intro hb
      by_contra! hn
      obtain ⟨hn0, hn1, hn2⟩ := hn
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [hH0 t ht, hend t ht] at hb
        exact hb.elim hn0 hn1
      · -- a point inside has a neighbourhood in the sphere that avoids the open tube
        obtain ⟨⟨z, v⟩, ⟨-, hv⟩, hzv⟩ := hP.mem_boundary_iff.1 hb
        have hv := mem_closedBall_zero_iff.1 hv
        have hz : z ∈ L.points := (L.tube_mem_middle_iff z v (by linarith)).1
          ⟨G (t, s), (hG _).trans hzv.symm⟩
        have hO : IsOpen (G '' (Ioo 0 1 ×ˢ Ioo 0 1)) := InvarianceOfDomain.isOpen_image_of_charted
          (E := ℝ × ℝ) (F := EuclideanSpace ℝ (Fin 2)) (by simp) (isOpen_Ioo.prod isOpen_Ioo)
          hGc.continuousOn (hGi.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
        obtain ⟨W, hW, hWG⟩ := hc.isInducing.isOpen_iff.1 hO
        have hmem : G (t, s) ∈ G '' (Ioo 0 1 ×ˢ Ioo 0 1) := mem_image_of_mem G
          ⟨⟨ht.1.lt_of_ne' hn0, ht.2.lt_of_ne hn1⟩, hs'.1.lt_of_ne' hs0, hs'.2.lt_of_ne hn2⟩
        rw [← hWG, mem_preimage, hG, ← hzv] at hmem
        have hr : Tendsto (fun r : ℝ => f (z, r * v)) (𝓝 1) (𝓝 (f (z, v))) := by
          refine (hf.continuous.comp (by fun_prop :
            Continuous fun r : ℝ => (z, (r : ℂ) * v))).tendsto' _ _ ?_
          simp
        obtain ⟨r, hrW, hr0, hr1⟩ := (((hr.eventually (hW.mem_nhds hmem)).filter_mono
          nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT one_pos)).exists
        have hrv : ‖(r : ℂ) * v‖ < 1 / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          nlinarith [norm_nonneg v]
        obtain ⟨y, hy⟩ := (L.tube_mem_middle_iff z (r * v) (by linarith)).2 hz
        obtain ⟨p, -, rfl⟩ : y ∈ G '' (Ioo 0 1 ×ˢ Ioo 0 1) := by
          rw [← hWG, mem_preimage]
          exact (show L.collar (y, 0) = f (z, r * v) from hy) ▸ hrW
        exact hP.range_eq.subset (mem_range_self _)
          (mem_openTube_halfTube.2 ⟨z, r * v, hrv, hy.symm.trans (hG p)⟩)
    · rintro (rfl | rfl | rfl)
      · have h2 : ((A 0 : P.surface) : X) ∈ TopManifold.boundary 3 X := by
          rw [hA' 0 ht]
          exact (hend 0 ht).2 (.inl rfl)
        exact hs _ h2 _
      · have h2 : ((A 1 : P.surface) : X) ∈ TopManifold.boundary 3 X := by
          rw [hA' 1 ht]
          exact (hend 1 ht).2 (.inr rfl)
        exact hs _ h2 _
      · exact hH1 t
  obtain ⟨ρ, hρc, hρi, hρm, hρb, hρu⟩ := exists_disc_square
  refine ⟨G ∘ ρ, hGc.comp_continuousOn hρc, hGi.comp hρi hρm, fun w hw => ?_, fun w hw hi => ?_⟩
  · rw [← hρb w hw, ← hside _ (hρm hw), hP.mem_boundary_iff, ← hG]
    rfl
  · have hm := hρm (mem_closedBall_zero_iff.2 hw.le)
    refine ⟨H (ρ w), ⟨(ρ w).1, hm.1, ?_⟩, (hG _).symm⟩
    rw [← hH0 _ hm.1, ← hρu w hw hi]

end Links5.LevelGraph

end
