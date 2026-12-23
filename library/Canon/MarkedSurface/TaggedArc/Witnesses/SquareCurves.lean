/-
Simple curves of the square between marked points.
-/
import Canon.MarkedSurface.TaggedArc.Witnesses.Square
import Canon.Manifold3.Models.SolidTorus
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.MarkedSurface.ArcCurve.Chords
import Canon.Lemmas.MarkedSurface.DiscAlexander
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams

/-!
# Simple curves of the square between marked points

In the closed disc with four marked points on its boundary circle a closed simple curve at a
marked point bounds a monogon, by the Schoenflies theorem, and a simple curve between two marked
points is isotopic to the segment between them, by straightening and the Alexander trick.

## Main results

* `MarkedSurface.SquareModel.cutsOut_of_loop`: loops cut out unpunctured monogons.
* `MarkedSurface.SquareModel.exists_straightening`: the other curves are isotopic to segments.
-/

open Set Metric Manifold Module
open scoped Manifold Topology ContDiff

noncomputable section

namespace MarkedSurface.SquareModel

/-- The closed unit disc of the complex plane as the disc of the square. -/
def disc : closedBall (0 : ℂ) 1 ≃ₜ Disc := Manifold3.SolidTorus.complexDisc

/-- The complex number with the coordinates of a point of the disc. -/
def planePoint (x : Disc) : ℂ := (disc.symm x : ℂ)

/-- The coordinates of a point as a complex number. -/
theorem planePoint_eq (x : Disc) : planePoint x = ⟨x.val 0, x.val 1⟩ := by
  change Complex.orthonormalBasisOneI.repr.symm x.val = _
  simp [← OrthonormalBasis.sum_repr_symm, Complex.ext_iff]

/-- The norm is kept. -/
theorem norm_planePoint (x : Disc) : ‖planePoint x‖ = ‖x.val‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_coords, ← Complex.normSq_eq_norm_sq, planePoint_eq, Complex.normSq_apply]
  ring

/-- Boundary points are those of norm one. -/
theorem mem_boundary_iff_norm_planePoint (x : Disc) :
    x ∈ (𝓡∂ 2).boundary Disc ↔ ‖planePoint x‖ = 1 := by
  rw [ClosedBall.boundary_eq, norm_planePoint]
  rfl

/-- The reading in the plane is continuous. -/
theorem continuous_planePoint : Continuous planePoint :=
  continuous_subtype_val.comp disc.symm.continuous

/-- The reading in the plane is injective. -/
theorem injective_planePoint : Function.Injective planePoint :=
  Subtype.val_injective.comp disc.symm.injective

/-- A point is read in the closed disc. -/
theorem planePoint_mem (x : Disc) : planePoint x ∈ closedBall (0 : ℂ) 1 :=
  (disc.symm x).2

/-- A point of the plane in the disc, read back. -/
theorem planePoint_disc (z : closedBall (0 : ℂ) 1) : planePoint (disc z) = z := by
  simp [planePoint]

/-- A closed simple curve at a marked point cuts out an unpunctured monogon. -/
theorem cutsOut_of_loop (γ : unitInterval → Disc) (hc : Continuous γ)
    (hend : γ 0 = γ 1) (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hin : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ marked ∧ γ t ∉ (𝓡∂ 2).boundary Disc) :
    CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (range γ) := by
  -- the curve read in the plane, extended to the line
  set f : ℝ → ℂ := fun s => planePoint (γ (projIcc 0 1 zero_le_one s)) with hf
  have hfc : Continuous f := continuous_planePoint.comp (hc.comp continuous_projIcc)
  have hfI : ∀ s : unitInterval, f s = planePoint (γ s) := fun s => by simp [hf]
  have hf01 : f 0 = f 1 := by
    have h0' := hfI 0
    have h1' := hfI 1
    simp only [Icc.coe_zero, Icc.coe_one] at h0' h1'
    rw [h0', h1', hend]
  have hfinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, f a = f b →
      a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    intro a ha b hb h
    have h' : γ ⟨a, ha⟩ = γ ⟨b, hb⟩ :=
      injective_planePoint ((hfI ⟨a, ha⟩).symm.trans (h.trans (hfI ⟨b, hb⟩)))
    rcases hinj _ _ h' with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact Or.inl (congrArg Subtype.val e)
    · exact Or.inr (Or.inl ⟨congrArg Subtype.val e, congrArg Subtype.val e'⟩)
    · exact Or.inr (Or.inr ⟨congrArg Subtype.val e, congrArg Subtype.val e'⟩)
  -- its two halves form a Jordan curve
  have hA : Jordan.IsArc (f '' Icc 0 (1 / 2)) (f 0) (f (1 / 2)) := by
    refine ⟨fun s => f (s / 2), (hfc.comp (by fun_prop)).continuousOn, ?_, ?_, by simp, rfl⟩
    · intro a ha b hb h
      obtain ⟨a0, a1⟩ := ha
      obtain ⟨b0, b1⟩ := hb
      rcases hfinj (a / 2) ⟨by linarith, by linarith⟩ (b / 2) ⟨by linarith, by linarith⟩ h with
        e | ⟨e, e'⟩ | ⟨e, e'⟩ <;> linarith
    · ext z
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨2 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp⟩
  have hB : Jordan.IsArc (f '' Icc (1 / 2) 1) (f (1 / 2)) (f 0) := by
    refine ⟨fun s => f ((1 + s) / 2), (hfc.comp (by fun_prop)).continuousOn, ?_, ?_, by simp, ?_⟩
    · intro a ha b hb h
      obtain ⟨a0, a1⟩ := ha
      obtain ⟨b0, b1⟩ := hb
      rcases hfinj ((1 + a) / 2) ⟨by linarith, by linarith⟩ ((1 + b) / 2)
        ⟨by linarith, by linarith⟩ h with e | ⟨e, e'⟩ | ⟨e, e'⟩ <;> linarith
    · ext z
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨(1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨2 * s - 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring_nf⟩
    · rw [hf01]
      norm_num
  have hJ : Jordan.IsJordanCurve (planePoint '' range γ) := by
    have hU : planePoint '' range γ = f '' Icc 0 (1 / 2) ∪ f '' Icc (1 / 2) 1 := by
      rw [← image_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
      ext z
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, t.2, hfI t⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨_, ⟨⟨s, hs⟩, rfl⟩, (hfI ⟨s, hs⟩).symm⟩
    rw [hU]
    refine hA.isJordanCurve_union hB (Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      rcases hfinj b ⟨by linarith [hb.1], hb.2⟩ a ⟨ha.1, by linarith [ha.2]⟩ hab with
        e | ⟨e, e'⟩ | ⟨e, e'⟩
      · have : a = 1 / 2 := le_antisymm ha.2 (e ▸ hb.1)
        exact Or.inr (by rw [this]; rfl)
      · exact absurd hb.1 (by rw [e]; norm_num)
      · exact Or.inl (by rw [e'])
    · rintro _ (rfl | rfl)
      · exact ⟨⟨0, by norm_num, rfl⟩, ⟨1, by norm_num, hf01.symm⟩⟩
      · exact ⟨⟨1 / 2, by norm_num, rfl⟩, ⟨1 / 2, by norm_num, rfl⟩⟩
  -- the Schoenflies map, turned so that it sends the marked point to one
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  set u : ℂ := Ψ (planePoint (γ 0)) with hu
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1
    (hΨ ▸ mem_image_of_mem Ψ (mem_image_of_mem planePoint (mem_range_self 0)))
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
  have hcell : ∀ z : ℂ, ‖z‖ ≤ 1 → Ψ.symm z ∈ closedBall (0 : ℂ) 1 := by
    intro z hz
    by_contra hout
    -- the outside of the disc is connected, unbounded and off the curve
    have hpre : IsPreconnected (closedBall (0 : ℂ) 1)ᶜ := by
      have himg : (closedBall (0 : ℂ) 1)ᶜ =
          (fun p : ℝ × ℂ => p.1 • p.2) '' (Ioi (1 : ℝ) ×ˢ sphere (0 : ℂ) 1) := by
        ext w
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod, mem_Ioi,
          mem_sphere_zero_iff_norm]
        constructor
        · intro hw
          have hne : ‖w‖ ≠ 0 := by linarith
          exact ⟨(‖w‖, ‖w‖⁻¹ • w), ⟨hw, by simp [hne]⟩, by simp [hne]⟩
        · rintro ⟨⟨r, v⟩, ⟨hr, hv⟩, rfl⟩
          dsimp at hr hv ⊢
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr), hv,
            mul_one]
          exact hr
      rw [himg]
      exact (isPreconnected_Ioi.prod (isPreconnected_sphere
        (by rw [Complex.rank_real_complex]; norm_num) 0 1)).image _ (by fun_prop)
    have hmiss : ∀ w : ℂ, w ∉ closedBall (0 : ℂ) 1 → ‖Ψ w‖ ≠ 1 := by
      intro w hw h
      obtain ⟨_, ⟨x, -, rfl⟩, hy⟩ := hΨ.symm ▸ mem_sphere_zero_iff_norm.2 h
      exact hw (Ψ.injective hy ▸ planePoint_mem x)
    have hsub : (closedBall (0 : ℂ) 1)ᶜ ⊆ Ψ ⁻¹' ball 0 1 := by
      intro w hw
      rcases hpre.subset_or_subset (isOpen_ball.preimage Ψ.continuous)
        (isClosed_closedBall.isOpen_compl.preimage Ψ.continuous)
        (disjoint_left.2 fun x h1 h2 => h2 (ball_subset_closedBall h1)) (fun x hx => by
          rcases lt_trichotomy ‖Ψ x‖ 1 with h | h | h
          · exact Or.inl (mem_ball_zero_iff.2 h)
          · exact absurd h (hmiss x hx)
          · exact Or.inr fun h' => h.not_ge (mem_closedBall_zero_iff.1 h')) with h | h
      · exact h hw
      · refine absurd (mem_closedBall_zero_iff.2 ?_) (h hout)
        simpa using hz
    have hb : Bornology.IsBounded (Ψ ⁻¹' ball 0 1) := by
      refine ((isCompact_closedBall (0 : ℂ) 1).image Ψ.symm.continuous).isBounded.subset
        fun w hw => ⟨Ψ w, ball_subset_closedBall hw, by simp⟩
    obtain ⟨R, hR⟩ := (hb.subset hsub).exists_norm_le
    have hbig : (1 : ℝ) < |max R 1 + 1| :=
      lt_of_lt_of_le (by linarith [le_max_right R 1]) (le_abs_self _)
    have := hR ((max R 1 + 1 : ℝ) : ℂ) (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact hbig.not_ge)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith [le_max_left R 1, le_abs_self (max R 1 + 1)]
  have hmem : ∀ z : closedBall (0 : ℂ) 1, Ψ.symm (u * z) ∈ closedBall (0 : ℂ) 1 := fun z =>
    hcell _ (by rw [norm_mul, hu1, one_mul]; exact mem_closedBall_zero_iff.1 z.2)
  refine ⟨fun z => disc ⟨Ψ.symm (u * z), hmem z⟩, ?_, fun z w h => Or.inl ?_, ?_, ?_,
    fun z hz => ?_⟩
  · exact disc.continuous.comp (Continuous.subtype_mk (Ψ.symm.continuous.comp (by fun_prop)) _)
  · have h' : Ψ.symm (u * z) = Ψ.symm (u * w) := congrArg Subtype.val (disc.injective h)
    exact Subtype.ext (mul_left_cancel₀ hu0 (Ψ.symm.injective h'))
  · rintro _ ⟨t, rfl⟩
    have hz : ‖Ψ (planePoint (γ t))‖ = 1 := mem_sphere_zero_iff_norm.1
      (hΨ ▸ mem_image_of_mem Ψ (mem_image_of_mem planePoint (mem_range_self t)))
    have hn : ‖Ψ (planePoint (γ t)) / u‖ = 1 := by rw [norm_div, hz, hu1, div_one]
    refine ⟨⟨Ψ (planePoint (γ t)) / u, mem_closedBall_zero_iff.2 hn.le⟩,
      mem_sphere_zero_iff_norm.2 hn, injective_planePoint ?_⟩
    rw [planePoint_disc]
    simp [mul_div_cancel₀ _ hu0]
  · rintro _ ⟨z, hz, rfl⟩
    left
    have hn : u * z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, hu1, one_mul, mem_sphere_zero_iff_norm.1 hz]
    obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := hΨ.symm ▸ hn
    have : disc ⟨Ψ.symm (u * z), hmem z⟩ = x := injective_planePoint (by
      rw [planePoint_disc]
      simp [← hy])
    show disc ⟨Ψ.symm (u * z), hmem z⟩ ∈ range γ
    rw [this]
    exact hx
  · -- marked points are on the curve: inside the monogon the map is open
    have hzs : ‖(z : ℂ)‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun hlt => ?_)
      have hopen : IsOpen (Ψ.symm '' ball 0 1) := Ψ.symm.isOpenMap _ isOpen_ball
      have hsub : Ψ.symm '' ball 0 1 ⊆ ball 0 1 := by
        refine (interior_maximal ?_ hopen).trans (interior_closedBall _ one_ne_zero).le
        rintro _ ⟨w, hw, rfl⟩
        exact hcell w (mem_ball_zero_iff.1 hw).le
      have h1 : Ψ.symm (u * z) ∈ ball (0 : ℂ) 1 :=
        hsub ⟨_, mem_ball_zero_iff.2 (by rwa [norm_mul, hu1, one_mul]), rfl⟩
      have h2 := (mem_boundary_iff_norm_planePoint _).1 (marked_subset_boundary hz)
      rw [planePoint_disc] at h2
      exact (mem_ball_zero_iff.1 h1).ne h2
    have hn : u * z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, hu1, one_mul, hzs]
    obtain ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, hy⟩ := hΨ.symm ▸ hn
    have hx : disc ⟨Ψ.symm (u * z), hmem z⟩ = γ t := injective_planePoint (by
      rw [planePoint_disc]
      simp [← hy])
    refine ⟨Or.inl ?_, (congrArg (· ∈ range γ) hx).mpr (mem_range_self t)⟩
    change disc ⟨Ψ.symm (u * z), hmem z⟩ ∈ marked at hz
    rw [hx] at hz
    have ht : γ t = γ 0 := by
      by_contra hne
      exact (hin t (fun e => hne (e ▸ rfl)) (fun e => hne (e ▸ hend.symm))).1 hz
    rw [ht, ← hu] at hy
    exact mul_left_cancel₀ hu0 (by rw [← hy, mul_one])

/-- The segment between two points of the disc. -/
def segmentSet (p q : Disc) : Set Disc :=
  {x | planePoint x ∈ segment ℝ (planePoint p) (planePoint q)}

/-- A simple curve between two different marked points is isotopic to the segment between
them. -/
theorem exists_straightening (γ : unitInterval → Disc) (hc : Continuous γ) (h0 : γ 0 ∈ marked)
    (h1 : γ 1 ∈ marked) (hne : γ 0 ≠ γ 1)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hin : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ marked ∧ γ t ∉ (𝓡∂ 2).boundary Disc) :
    ∃ h : Disc ≃ₜ Disc, (∀ x ∈ (𝓡∂ 2).boundary Disc, h x = x) ∧
      h '' range γ = segmentSet (γ 0) (γ 1) ∧
      AmbientIsotopic (↑marked) (range γ) (h '' range γ) := by
  set L : Set ℂ := planePoint '' range γ with hL
  have hLI : ∀ s : unitInterval,
      planePoint (γ (projIcc 0 1 zero_le_one (s : ℝ))) = planePoint (γ s) := fun s => by simp
  have harc : Jordan.IsArc L (planePoint (γ 0)) (planePoint (γ 1)) := by
    refine ⟨fun s => planePoint (γ (projIcc 0 1 zero_le_one s)),
      (continuous_planePoint.comp (hc.comp continuous_projIcc)).continuousOn, ?_, ?_, by simp,
      by simp⟩
    · intro a ha b hb h
      have h' : γ ⟨a, ha⟩ = γ ⟨b, hb⟩ := injective_planePoint
        ((hLI ⟨a, ha⟩).symm.trans (h.trans (hLI ⟨b, hb⟩)))
      rcases hinj _ _ h' with e | ⟨e, e'⟩ | ⟨e, e'⟩
      · exact congrArg Subtype.val e
      · exact absurd (by rw [e, e'] at h'; exact h') hne
      · exact absurd (by rw [e, e'] at h'; exact h'.symm) hne
    · ext z
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨_, mem_range_self _, rfl⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, t.2, hLI t⟩
  have hb : ∀ t : unitInterval, t = 0 ∨ t = 1 ∨ ‖planePoint (γ t)‖ < 1 := by
    intro t
    by_cases e0 : t = 0
    · exact Or.inl e0
    by_cases e1 : t = 1
    · exact Or.inr (Or.inl e1)
    refine Or.inr (Or.inr (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (planePoint_mem _)) ?_))
    exact fun e => (hin t e0 e1).2 ((mem_boundary_iff_norm_planePoint _).2 e)
  have hnorm : ∀ x ∈ marked, ‖planePoint x‖ = 1 := fun x hx =>
    (mem_boundary_iff_norm_planePoint x).1 (marked_subset_boundary hx)
  obtain ⟨H, hH, hHL⟩ := Surface.TriangleDisc.exists_homeomorph_chords ({0} : Finset (Fin 1))
    (fun _ => L) (fun _ => planePoint (γ 0)) (fun _ => planePoint (γ 1)) (fun _ _ => harc)
    (fun _ _ => by
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      rcases hb t with rfl | rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (mem_ball_zero_iff.2 h))
    (fun _ _ => hnorm _ h0) (fun _ _ => hnorm _ h1)
    (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij)
    (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij)
  have hHd : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 ↔ H z ∈ closedBall (0 : ℂ) 1 := by
    intro z
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    constructor
    · intro hz
      by_contra h
      have := H.injective (hH (H z) (not_le.1 h).le)
      exact h (this.symm ▸ hz)
    · intro hz
      by_contra h
      exact h (hH z (not_le.1 h).le ▸ hz)
  set h₀ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 := H.subtype hHd with hh₀
  have hfix₀ : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → h₀ x = x := fun x hx =>
    Subtype.ext (hH _ hx.ge)
  refine ⟨(disc.symm.trans h₀).trans disc, fun x hx => ?_, ?_, ?_⟩
  · have := hfix₀ (disc.symm x) ((mem_boundary_iff_norm_planePoint x).1 hx)
    simp [this]
  · have hp : ∀ x : Disc, planePoint (((disc.symm.trans h₀).trans disc) x) = H (planePoint x) :=
      fun x => by simp [hh₀, planePoint, Homeomorph.subtype]
    ext y
    have hseg := hHL 0 (Finset.mem_singleton_self 0)
    constructor
    · rintro ⟨x, hx, rfl⟩
      show planePoint _ ∈ segment ℝ (planePoint (γ 0)) (planePoint (γ 1))
      rw [hp, ← hseg]
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · intro hy
      change planePoint y ∈ segment ℝ (planePoint (γ 0)) (planePoint (γ 1)) at hy
      rw [← hseg] at hy
      obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := (hy : planePoint y ∈ H '' (planePoint '' range γ))
      exact ⟨x, hx, injective_planePoint ((hp x).trans hxy)⟩
  · have h := (ambientIsotopic_image_of_forall_norm_eq_one
      (M := disc.symm '' ↑marked)
      (fun x hx => by obtain ⟨m, hm, rfl⟩ := hx; exact hnorm m hm) h₀ hfix₀
      (disc.symm '' range γ)).image disc
    simp only [image_image, Homeomorph.apply_symm_apply, image_id'] at h
    exact h

end MarkedSurface.SquareModel
