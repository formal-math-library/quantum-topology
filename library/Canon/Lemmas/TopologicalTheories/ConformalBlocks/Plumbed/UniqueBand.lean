/-
The band of a plumbed curve at any radius of plumbing.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommRecoordinate
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.BandData
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.PathPoints
import Canon.Lemmas.RiemannSurface.OpenMapping

/-!
# The band of a plumbed curve

The band over the discs of a plumbing is open, its coordinate is a chart of the plumbed curve
onto the annulus, and the parameter is at most the square of the inner radius, as the two
collars would meet otherwise.  The coordinate extends to every larger radius of plumbing by the
coordinate at the first point and by the parameter over that at the second.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_bandChart`: the chart of the band.
* `FarTopology.ConformalBlocks.PointedCurve.IsPlumbed.exists_data`: the data at larger radii.
-/

open BordismB BordismB.MarkedSurface Metric Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q g S'} {c : PointedCurve S m} {δ t : ℝ}

/-- A marked point lies in the preimage of every set of values around zero of its coordinate. -/
theorem marked_mem_coordPreimage (c : PointedCurve S m) (x : S.points) {U : Set ℂ}
    (hU : (0 : ℂ) ∈ U) : (x : S.surface.carrier) ∈ c.coordPreimage (Sum.inl x) U :=
  c.point_inl x ▸ c.point_mem_coordPreimage (Sum.inl x) hU

/-- The preimages of sets of values inside the closed disc at the two points are disjoint. -/
theorem IsPlumbingRadius.notMem_right (h : c.IsPlumbingRadius p q δ) {x : S.surface.carrier}
    {U V : Set ℂ} (hU : U ⊆ closedBall 0 δ) (hV : V ⊆ closedBall 0 δ)
    (hx : x ∈ c.coordPreimage (Sum.inl p) U) : x ∉ c.coordPreimage (Sum.inl q) V := fun hx' =>
  disjoint_left.1 h.2.2.2.1 ⟨hx.1, hU hx.2⟩ ⟨hx'.1, hV hx'.2⟩

/-- Every value in the punctured disc at the first point is taken over a point off the seam. -/
theorem IsPlumbingRadius.exists_collapse_left (h : c.IsPlumbingRadius p q δ)
    (G : S.Glueing p q g S') {z : ℂ} (hz : z ≠ 0) (hzδ : ‖z‖ ≤ δ) :
    ∃ y ∉ range G.seam, G.collapse y ∈ c.coordDomain (Sum.inl p) ∧
      c.coord (Sum.inl p) (G.collapse y) = z := by
  have hzt : z ∈ (c.insertion.coord (Sum.inl p)).target :=
    h.2.1 (mem_closedBall_zero_iff.2 hzδ)
  set x := (c.insertion.coord (Sum.inl p)).symm z
  have hx : x ∈ c.coordPreimage (Sum.inl p) (closedBall 0 δ) :=
    ⟨(c.insertion.coord (Sum.inl p)).map_target hzt, by
      show c.coord (Sum.inl p) x ∈ closedBall (0 : ℂ) δ
      rw [show c.coord (Sum.inl p) x = z from (c.insertion.coord (Sum.inl p)).right_inv hzt]
      exact mem_closedBall_zero_iff.2 hzδ⟩
  have hxz : c.coord (Sum.inl p) x = z := (c.insertion.coord (Sum.inl p)).right_inv hzt
  obtain ⟨y, hy, hyx⟩ := G.bijOn_collapse.surjOn (a := x) (by
    rintro (he | he)
    · refine hz ?_
      rw [← hxz, he, ← c.point_inl p]
      exact (c.insertion.2 (Sum.inl p)).2.2
    · exact h.notMem_right subset_rfl subset_rfl hx
        (he ▸ c.marked_mem_coordPreimage q (mem_closedBall_self h.1.le)))
  exact ⟨y, hy, hyx ▸ hx.1, hyx ▸ hxz⟩

/-- Every value in the punctured disc at the second point is taken over a point off the seam. -/
theorem IsPlumbingRadius.exists_collapse_right (h : c.IsPlumbingRadius p q δ)
    (G : S.Glueing p q g S') {z : ℂ} (hz : z ≠ 0) (hzδ : ‖z‖ ≤ δ) :
    ∃ y ∉ range G.seam, G.collapse y ∈ c.coordDomain (Sum.inl q) ∧
      c.coord (Sum.inl q) (G.collapse y) = z := by
  have hzt : z ∈ (c.insertion.coord (Sum.inl q)).target :=
    h.2.2.1 (mem_closedBall_zero_iff.2 hzδ)
  set x := (c.insertion.coord (Sum.inl q)).symm z
  have hxz : c.coord (Sum.inl q) x = z := (c.insertion.coord (Sum.inl q)).right_inv hzt
  have hx : x ∈ c.coordPreimage (Sum.inl q) (closedBall 0 δ) :=
    ⟨(c.insertion.coord (Sum.inl q)).map_target hzt, by
      show c.coord (Sum.inl q) x ∈ closedBall (0 : ℂ) δ
      rw [hxz]
      exact mem_closedBall_zero_iff.2 hzδ⟩
  obtain ⟨y, hy, hyx⟩ := G.bijOn_collapse.surjOn (a := x) (by
    rintro (he | he)
    · exact h.notMem_right subset_rfl subset_rfl
        (he ▸ c.marked_mem_coordPreimage p (mem_closedBall_self h.1.le)) hx
    · refine hz ?_
      rw [← hxz, he, ← c.point_inl q]
      exact (c.insertion.2 (Sum.inl q)).2.2)
  exact ⟨y, hy, hyx ▸ hx.1, hyx ▸ hxz⟩

/-- A point over a non-zero value of either coordinate is off the seam. -/
theorem notMem_seam_of_coord_ne_zero (G : S.Glueing p q g S') (c : PointedCurve S m)
    {y : S'.surface.carrier} (hy : c.coord (Sum.inl p) (G.collapse y) ≠ 0) :
    y ∉ range G.seam := fun hs => hy <| by
  rw [(G.mem_range_seam_iff y).1 hs, ← c.point_inl p]
  exact (c.insertion.2 (Sum.inl p)).2.2

/-- A point over a coordinate value at the second point is off the seam. -/
theorem IsPlumbingRadius.notMem_seam_right (h : c.IsPlumbingRadius p q δ) (G : S.Glueing p q g S')
    {y : S'.surface.carrier} {U : Set ℂ} (hU : U ⊆ closedBall 0 δ)
    (hy : G.collapse y ∈ c.coordPreimage (Sum.inl q) U) : y ∉ range G.seam := fun hs => by
  rw [(G.mem_range_seam_iff y).1 hs] at hy
  exact h.notMem_right subset_rfl hU (c.marked_mem_coordPreimage p (mem_closedBall_self h.1.le)) hy

/-- The open discs at the two points pull back to an open set. -/
theorem isOpen_band (G : S.Glueing p q g S') (c : PointedCurve S m) (hδ : 0 < δ) :
    IsOpen (G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ))) := by
  set U := c.coordPreimage (Sum.inl p) (ball 0 δ) ∪ c.coordPreimage (Sum.inl q) (ball 0 δ)
  have hU : IsOpen U :=
    ((c.insertion.coord (Sum.inl p)).isOpen_inter_preimage isOpen_ball).union
      ((c.insertion.coord (Sum.inl q)).isOpen_inter_preimage isOpen_ball)
  have hmem : ∀ x : S.points, (x = p ∨ x = q) → (x : S.surface.carrier) ∈ U := fun x hx => by
    rcases hx with rfl | rfl
    · exact Or.inl (c.marked_mem_coordPreimage _ (mem_ball_self hδ))
    · exact Or.inr (c.marked_mem_coordPreimage _ (mem_ball_self hδ))
  exact (isOpen_preimage_collapse G (T := Prod.snd ⁻¹' U) (hU.preimage continuous_snd)
    fun _ => iff_of_true (hmem p (Or.inl rfl)) (hmem q (Or.inr rfl))).preimage
      (f := fun y => ((0 : ℝ), y)) (by fun_prop)

/-- **The coordinate of the band is a chart** of the plumbed curve, smooth in both directions on
the surface. -/
theorem exists_bandChart (C : ComplexStructure S'.surface) [Nonempty S'.surface.carrier]
    {B : Set S'.surface.carrier} (hB : IsOpen B) {A : Set ℂ} {w : S'.surface.carrier → ℂ}
    (hw : BijOn w B A) (hhol : C.IsHolomorphicOn w B) :
    ∃ e : OpenPartialHomeomorph S'.surface.carrier ℂ, e.source = B ∧ e.target = A ∧
      (∀ y ∈ B, e y = w y) ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e B ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm A ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (M := ℂ) (M' := C.Curve) e.symm A := by
  have hdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) w B := fun y hy =>
    (hhol y hy).mdifferentiableWithinAt
  have hopen : IsOpenMap (B.domRestrict w) := fun T hT => by
    obtain ⟨T', hT', rfl⟩ := isOpen_induced_iff.1 hT
    rw [image_domRestrict]
    exact RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (M := C.Curve)
      (hT'.inter hB) (hdiff.mono inter_subset_right) (hw.injOn.mono inter_subset_right)
  have : Nonempty C.Curve := ‹Nonempty S'.surface.carrier›
  let e : OpenPartialHomeomorph C.Curve ℂ :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict hw.injOn.toPartialEquiv hdiff.continuousOn
      hopen hB
  have hatlas := C.mem_maximalAtlas_of_isHolomorphicOn (e := e) hhol
  have htarget : e.target = A := hw.image_eq
  have hsm := contMDiffOn_of_mem_maximalAtlas_curve C hatlas
  have hsym := contMDiffOn_symm_of_bijective (e := (e : OpenPartialHomeomorph S'.surface.carrier ℂ))
    hsm fun y hy => bijective_mfderiv_of_mem_maximalAtlas C hatlas hy
  refine ⟨e, rfl, htarget, fun y _ => rfl, hsm, htarget ▸ hsym, htarget ▸ ?_⟩
  exact StableMappingClass.Moduli.mdifferentiableOn_symm_of_holomorphic
    (fun y hy => (hhol y hy).mdifferentiableWithinAt)

/-- **The data of a plumbing extend to all larger radii**, and the parameter is at most the square
of the inner radius. -/
theorem IsPlumbed.exists_data {c' : PointedCurve S' m} (h : PointedCurve.IsPlumbed G c t c') :
    0 < t ∧ ∃ δ₂ ρ₂, c.IsPlumbingRadius p q δ₂ ∧ 0 < ρ₂ ∧ ρ₂ < δ₂ ∧ t ≤ ρ₂ ^ 2 ∧
      ∀ δ ρ, δ₂ ≤ δ → ρ₂ ≤ ρ → ρ < δ → c.IsPlumbingRadius p q δ → ∃ w : S'.surface.carrier → ℂ,
        (∀ y, G.collapse y ∉ c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
            c.coordPreimage (Sum.inl q) (closedBall 0 ρ) →
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
            (M' := c.complexStructure.Curve) G.collapse y) ∧
        (let band := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
          c.coordPreimage (Sum.inl q) (ball 0 δ))
        BijOn w band {z | t / δ < ‖z‖ ∧ ‖z‖ < δ} ∧ c'.complexStructure.IsHolomorphicOn w band) ∧
        (∀ y, G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ \ closedBall 0 ρ) →
          w y = c.coord (Sum.inl p) (G.collapse y)) ∧
        (∀ y, G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ \ closedBall 0 ρ) →
          w y = t / c.coord (Sum.inl q) (G.collapse y)) ∧
        (∀ y ∉ range G.seam,
          (G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ) →
            w y * conj (c.coord (Sum.inl p) (G.collapse y)) ∈ Complex.slitPlane) ∧
          (G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ) →
            w y * c.coord (Sum.inl q) (G.collapse y) ∈ Complex.slitPlane)) ∧
        (∀ (v : TangentSpace (𝓡 2) (p : S.surface.carrier)) (hv : v ≠ 0),
          w (G.seam (rayOfNeZero ℝ v hv)) *
            conj (coordinateDifferential (c.coord (Sum.inl p)) p v) ∈ Complex.slitPlane) := by
  obtain ⟨ht, δ₂, ρ₂, w, ⟨hρ₀, hρ₂⟩, hrad, hhol, ⟨hbij, hwhol⟩, hcp, hcq, hslit, hseam, -, -⟩ := h
  have hδ₂ : 0 < δ₂ := hrad.1
  have hsquare : t ≤ ρ₂ ^ 2 := by
    by_contra hlt
    obtain ⟨z, hz0, hz1, hz2, hz3, hz4⟩ : ∃ r : ℝ, 0 < r ∧ ρ₂ < r ∧ r < δ₂ ∧
        ρ₂ < t / r ∧ t / r < δ₂ := by
      have h1 : t / δ₂ < δ₂ := by
        obtain ⟨y, -, hy, hyz⟩ := hrad.exists_collapse_left G
          (z := ((δ₂ / 2 : ℝ) : ℂ)) (by simp [hδ₂.ne'])
          (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
        have hyB : G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ₂) := ⟨hy, by
          show c.coord (Sum.inl p) (G.collapse y) ∈ ball (0 : ℂ) δ₂
          rw [hyz, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith⟩
        obtain ⟨h2, h3⟩ := hbij.mapsTo (show y ∈ _ from Or.inl hyB)
        exact h2.trans h3
      have h2 : ρ₂ < t / ρ₂ := by
        rw [lt_div_iff₀ hρ₀, ← sq]
        exact not_le.1 hlt
      obtain ⟨r, hr1, hr2⟩ := exists_between (a₁ := max ρ₂ (t / δ₂)) (a₂ := min δ₂ (t / ρ₂))
        (max_lt (lt_min hρ₂ h2) (lt_min h1 (div_lt_div_of_pos_left ht hρ₀ hρ₂)))
      rw [max_lt_iff] at hr1
      rw [lt_min_iff] at hr2
      have hr0 := hρ₀.trans hr1.1
      exact ⟨r, hr0, hr1.1, hr2.1, (lt_div_comm₀ hr0 hρ₀).1 hr2.2, (div_lt_comm₀ hδ₂ hr0).1 hr1.2⟩
    obtain ⟨y, -, hy, hyz⟩ := hrad.exists_collapse_left G (z := (z : ℂ)) (by simp [hz0.ne'])
      (by rw [Complex.norm_real, Real.norm_of_nonneg hz0.le]; exact hz2.le)
    obtain ⟨y', -, hy', hyz'⟩ := hrad.exists_collapse_right G (z := ((t / z : ℝ) : ℂ))
      (by simp [hz0.ne', ht.ne'])
      (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hz4.le)
    have hyC : G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ₂ \ closedBall 0 ρ₂) :=
      ⟨hy, by simp [hyz, abs_of_pos hz0, hz1, hz2]⟩
    have hyC' : G.collapse y' ∈
        c.coordPreimage (Sum.inl q) (ball 0 δ₂ \ closedBall 0 ρ₂) :=
      ⟨hy', by simp [hyz', abs_of_pos hz0, abs_of_pos ht, hz3, hz4]⟩
    have he : w y = w y' := by
      rw [hcp y hyC, hcq y' hyC', hyz, hyz']
      push_cast
      field_simp [ht.ne', hz0.ne']
    have hsub : ball (0 : ℂ) δ₂ \ closedBall 0 ρ₂ ⊆ closedBall 0 δ₂ :=
      sdiff_subset.trans ball_subset_closedBall
    have := hbij.injOn (Or.inl ⟨hy, hyC.2.1⟩) (Or.inr ⟨hy', hyC'.2.1⟩) he
    subst this
    exact hrad.notMem_right hsub hsub hyC hyC'
  refine ⟨ht, δ₂, ρ₂, hrad, hρ₀, hρ₂, hsquare, fun δ ρ hle hρle hρδ hradδ => ?_⟩
  have hδ : 0 < δ := hradδ.1
  classical
  set Bp := c.coordPreimage (Sum.inl p) (ball 0 δ) with hBp
  set Bq := c.coordPreimage (Sum.inl q) (ball 0 δ) with hBq
  set B₂ := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ₂) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ₂)) with hB₂
  let W : S'.surface.carrier → ℂ := fun y =>
    if y ∈ B₂ then w y else if G.collapse y ∈ Bp then c.coord (Sum.inl p) (G.collapse y)
      else t / c.coord (Sum.inl q) (G.collapse y)
  have hbδ : ball (0 : ℂ) δ₂ ⊆ ball 0 δ := ball_subset_ball hle
  have hWp : ∀ y, G.collapse y ∈ Bp → ρ₂ < ‖c.coord (Sum.inl p) (G.collapse y)‖ →
      W y = c.coord (Sum.inl p) (G.collapse y) := fun y hy hn => by
    simp only [W]
    split_ifs with h
    · refine hcp y ?_
      rcases h with h | h
      · exact ⟨h.1, h.2, fun h' => (mem_closedBall_zero_iff.1 h').not_gt hn⟩
      · exact absurd h (hradδ.notMem_right (U := ball 0 δ) ball_subset_closedBall
          (ball_subset_closedBall.trans (closedBall_subset_closedBall hle)) hy)
    · rfl
  have hWq : ∀ y, G.collapse y ∈ Bq → ρ₂ < ‖c.coord (Sum.inl q) (G.collapse y)‖ →
      W y = t / c.coord (Sum.inl q) (G.collapse y) := fun y hy hn => by
    simp only [W]
    split_ifs with h h'
    · refine hcq y ?_
      rcases h with h | h
      · exact absurd hy (hradδ.notMem_right (V := ball 0 δ)
          (ball_subset_closedBall.trans (closedBall_subset_closedBall hle))
          ball_subset_closedBall h)
      · exact ⟨h.1, h.2, fun h' => (mem_closedBall_zero_iff.1 h').not_gt hn⟩
    · exact absurd hy (hradδ.notMem_right ball_subset_closedBall ball_subset_closedBall h')
    · rfl
  have hW₂ : ∀ y ∈ B₂, W y = w y := fun y hy => if_pos hy
  have hband : ∀ y ∈ G.collapse ⁻¹' (Bp ∪ Bq), y ∈ B₂ ∨
      (G.collapse y ∈ Bp ∧ δ₂ ≤ ‖c.coord (Sum.inl p) (G.collapse y)‖) ∨
      (G.collapse y ∈ Bq ∧ δ₂ ≤ ‖c.coord (Sum.inl q) (G.collapse y)‖) := fun y hy => by
    by_cases h : y ∈ B₂
    · exact Or.inl h
    rcases hy with hy | hy
    · exact Or.inr (Or.inl ⟨hy, not_lt.1 fun hn => h (Or.inl ⟨hy.1, mem_ball_zero_iff.2 hn⟩)⟩)
    · exact Or.inr (Or.inr ⟨hy, not_lt.1 fun hn => h (Or.inr ⟨hy.1, mem_ball_zero_iff.2 hn⟩)⟩)
  have hann : ∀ y ∈ B₂, t / δ₂ < ‖W y‖ ∧ ‖W y‖ < δ₂ := fun y hy => by
    rw [hW₂ y hy]; exact hbij.mapsTo hy
  have htδ : t / δ ≤ t / δ₂ := by gcongr
  have htδ₂ : t / δ₂ < δ₂ := by rw [div_lt_iff₀ hδ₂]; nlinarith
  refine ⟨W, fun y hy => hhol y fun h => hy (h.imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩),
    ⟨⟨fun y hy => ?_, fun y hy y' hy' he => ?_, fun z hz => ?_⟩, fun y hy => ?_⟩,
    fun y hy => hWp y ⟨hy.1, hy.2.1⟩ ?_, fun y hy => hWq y ⟨hy.1, hy.2.1⟩ ?_,
    fun y hy => ⟨fun h => ?_, fun h => ?_⟩, fun v hv => ?_⟩
  · exact closedBall_subset_closedBall (by linarith) h.2
  · exact closedBall_subset_closedBall (by linarith) h.2
  · rcases hband y hy with h | ⟨h, hn⟩ | ⟨h, hn⟩
    · obtain ⟨h1, h2⟩ := hann y h
      exact ⟨htδ.trans_lt h1, h2.trans_le hle⟩
    · show t / δ < ‖W y‖ ∧ ‖W y‖ < δ
      rw [hWp y h (by linarith)]
      exact ⟨htδ.trans_lt (htδ₂.trans_le hn), mem_ball_zero_iff.1 h.2⟩
    · show t / δ < ‖W y‖ ∧ ‖W y‖ < δ
      have h' := mem_ball_zero_iff.1 h.2
      have hn0 : 0 < ‖c.coord (Sum.inl q) (G.collapse y)‖ := hδ₂.trans_le hn
      rw [hWq y h (by linarith), norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
      refine ⟨div_lt_div_of_pos_left ht hn0 h', lt_of_le_of_lt
        (div_le_div_of_nonneg_left ht.le hδ₂ hn) (htδ₂.trans_le hle)⟩
  · -- the three parts of the band have values in three disjoint rings
    have hp' : ∀ y, G.collapse y ∈ Bp → δ₂ ≤ ‖c.coord (Sum.inl p) (G.collapse y)‖ →
        δ₂ ≤ ‖W y‖ := fun y h hn => by rw [hWp y h (by linarith)]; exact hn
    have hq' : ∀ y, G.collapse y ∈ Bq → δ₂ ≤ ‖c.coord (Sum.inl q) (G.collapse y)‖ →
        ‖W y‖ ≤ t / δ₂ := fun y h hn => by
      rw [hWq y h (by linarith), norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact div_le_div_of_nonneg_left ht.le hδ₂ hn
    have hnorm := congrArg (fun z : ℂ => ‖z‖) he
    rcases hband y hy with h | ⟨h, hn⟩ | ⟨h, hn⟩ <;>
      rcases hband y' hy' with h' | ⟨h', hn'⟩ | ⟨h', hn'⟩
    · exact hbij.injOn h h' (by rwa [hW₂ y h, hW₂ y' h'] at he)
    · linarith [(hann y h).2, hp' y' h' hn']
    · linarith [(hann y h).1, hq' y' h' hn']
    · linarith [(hann y' h').2, hp' y h hn]
    · rw [hWp y h (by linarith), hWp y' h' (by linarith)] at he
      have hoff : ∀ {y}, δ₂ ≤ ‖c.coord (Sum.inl p) (G.collapse y)‖ → y ∉ range G.seam :=
        fun {y} hn => notMem_seam_of_coord_ne_zero G c fun e => by simp [e] at hn; linarith
      exact G.bijOn_collapse.injOn (hoff hn) (hoff hn')
        ((c.insertion.coord (Sum.inl p)).injOn h.1 h'.1 he)
    · linarith [hp' y h hn, hq' y' h' hn']
    · linarith [(hann y' h').1, hq' y h hn]
    · linarith [hp' y' h' hn', hq' y h hn]
    · rw [hWq y h (by linarith), hWq y' h' (by linarith)] at he
      refine G.bijOn_collapse.injOn (hradδ.notMem_seam_right G ball_subset_closedBall h)
        (hradδ.notMem_seam_right G ball_subset_closedBall h')
        ((c.insertion.coord (Sum.inl q)).injOn h.1 h'.1 ?_)
      exact inv_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne')
        (by simpa [div_eq_mul_inv, PointedCurve.coord] using he))
  · obtain ⟨hz1, hz2⟩ := hz
    rcases lt_or_ge ‖z‖ δ₂ with h1 | h1
    · rcases lt_or_ge (t / δ₂) ‖z‖ with h2 | h2
      · obtain ⟨y, hy, rfl⟩ := hbij.surjOn ⟨h2, h1⟩
        exact ⟨y, hy.imp (fun h => ⟨h.1, hbδ h.2⟩) fun h => ⟨h.1, hbδ h.2⟩, hW₂ y hy⟩
      · have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hz1
        have hn : ‖(t : ℂ) / z‖ = t / ‖z‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have hlt : t / ‖z‖ < δ := by
          rw [div_lt_iff₀ hz0]; linarith [(div_lt_iff₀ hδ).1 hz1]
        have hge : δ₂ ≤ t / ‖z‖ := by
          rw [le_div_iff₀ hz0]; linarith [(le_div_iff₀ hδ₂).1 h2]
        have hzne : z ≠ 0 := norm_pos_iff.1 hz0
        obtain ⟨y, -, hy, hyz⟩ := hradδ.exists_collapse_right G (z := (t : ℂ) / z)
          (div_ne_zero (by simp [ht.ne']) hzne) (by rw [hn]; exact hlt.le)
        have hyB : G.collapse y ∈ Bq :=
          ⟨hy, by simp only [mem_preimage, hyz, mem_ball_zero_iff, hn]; exact hlt⟩
        refine ⟨y, Or.inr hyB, ?_⟩
        rw [hWq y hyB (by rw [hyz, hn]; linarith), hyz, div_div_cancel₀ (by simp [ht.ne'])]
    · obtain ⟨y, -, hy, hyz⟩ := hradδ.exists_collapse_left G (z := z)
        (norm_pos_iff.1 (hδ₂.trans_le h1)) hz2.le
      have hyB : G.collapse y ∈ Bp :=
        ⟨hy, by simp only [mem_preimage, hyz, mem_ball_zero_iff]; exact hz2⟩
      exact ⟨y, Or.inl hyB, (hWp y hyB (by rw [hyz]; linarith)).trans hyz⟩
  · -- holomorphy, on the old band and on the two open collars
    have hcomp : ∀ (x : S.points), G.collapse y ∈ c.coordDomain (Sum.inl x) →
        y ∉ range G.seam →
        G.collapse y ∉ c.coordPreimage (Sum.inl p) (closedBall 0 ρ₂) ∪
          c.coordPreimage (Sum.inl q) (closedBall 0 ρ₂) →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
          (fun y => c.coord (Sum.inl x) (G.collapse y)) y := fun x hx _ hout =>
      MDifferentiableAt.comp (M := c'.complexStructure.Curve) (M' := c.complexStructure.Curve) y
        (((contMDiffOn_of_mem_maximalAtlas (M := c.complexStructure.Curve)
          (c.insertion.2 (Sum.inl x)).1).contMDiffAt
            ((c.insertion.coord (Sum.inl x)).open_source.mem_nhds hx)).mdifferentiableAt
              (by simp)) (hhol y hout)
    rcases hband y hy with h | ⟨h, hn⟩ | ⟨h, hn⟩
    · refine (hwhol y h).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_band G c hδ₂).mem_nhds h] with y' hy' using hW₂ y' hy'
    · have hoff : y ∉ range G.seam :=
        notMem_seam_of_coord_ne_zero G c fun e => by simp [e] at hn; linarith
      refine (hcomp p h.1 hoff ?_).congr_of_eventuallyEq ?_
      · rintro (h' | h')
        · linarith [mem_closedBall_zero_iff.1 h'.2]
        · exact hradδ.notMem_right ball_subset_closedBall
            (closedBall_subset_closedBall (by linarith)) h h'
      · have hc : ContinuousAt G.collapse y := (G.contMDiffAt_collapse hoff).continuousAt
        have hev : ∀ᶠ x in 𝓝 (G.collapse y), x ∈ Bp ∧ ρ₂ < ‖c.coord (Sum.inl p) x‖ :=
          Filter.Eventually.and
            (((c.insertion.coord (Sum.inl p)).isOpen_inter_preimage isOpen_ball).mem_nhds h)
            ((((c.contMDiffOn_coord _).continuousOn.continuousAt
              ((c.insertion.coord (Sum.inl p)).open_source.mem_nhds h.1)).norm).eventually_const_lt
                (by linarith))
        filter_upwards [hc.eventually hev] with y' hy' using hWp y' hy'.1 hy'.2
    · have hoff : y ∉ range G.seam := hradδ.notMem_seam_right G ball_subset_closedBall h
      have hne : c.coord (Sum.inl q) (G.collapse y) ≠ 0 := fun e => by
        simp [e] at hn; linarith
      refine (MDifferentiableAt.comp (M := c'.complexStructure.Curve) y
        (show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => (t : ℂ) / z) _ from
          ((differentiableAt_const (t : ℂ)).fun_div differentiableAt_fun_id hne).mdifferentiableAt)
        (hcomp q h.1 hoff ?_)).congr_of_eventuallyEq ?_
      · rintro (h' | h')
        · exact hradδ.notMem_right (closedBall_subset_closedBall (by linarith))
            ball_subset_closedBall h' h
        · linarith [mem_closedBall_zero_iff.1 h'.2]
      · have hc : ContinuousAt G.collapse y := (G.contMDiffAt_collapse hoff).continuousAt
        have hev : ∀ᶠ x in 𝓝 (G.collapse y), x ∈ Bq ∧ ρ₂ < ‖c.coord (Sum.inl q) x‖ :=
          Filter.Eventually.and
            (((c.insertion.coord (Sum.inl q)).isOpen_inter_preimage isOpen_ball).mem_nhds h)
            ((((c.contMDiffOn_coord _).continuousOn.continuousAt
              ((c.insertion.coord (Sum.inl q)).open_source.mem_nhds h.1)).norm).eventually_const_lt
                (by linarith))
        filter_upwards [hc.eventually hev] with y' hy' using hWq y' hy'.1 hy'.2
  · have := hy.2.2
    rw [mem_closedBall_zero_iff, not_le] at this
    exact lt_of_le_of_lt (by linarith) this
  · have := hy.2.2
    rw [mem_closedBall_zero_iff, not_le] at this
    exact lt_of_le_of_lt (by linarith) this
  · rcases hband y (Or.inl h) with h' | ⟨-, hn⟩ | ⟨h', -⟩
    · rw [hW₂ y h']
      rcases h' with h' | h'
      · exact (hslit y hy).1 h'
      · exact absurd h' (hradδ.notMem_right ball_subset_closedBall
          (ball_subset_closedBall.trans (closedBall_subset_closedBall hle)) h)
    · rw [hWp y h (by linarith), Complex.mul_conj']
      exact Complex.mem_slitPlane_iff.2 (Or.inl (by norm_cast; nlinarith))
    · exact absurd h' (hradδ.notMem_right ball_subset_closedBall ball_subset_closedBall h)
  · rcases hband y (Or.inr h) with h' | ⟨h', -⟩ | ⟨-, hn⟩
    · rw [hW₂ y h']
      rcases h' with h' | h'
      · exact absurd h (hradδ.notMem_right
          (ball_subset_closedBall.trans (closedBall_subset_closedBall hle))
          ball_subset_closedBall h')
      · exact (hslit y hy).2 h'
    · exact absurd h (hradδ.notMem_right ball_subset_closedBall ball_subset_closedBall h')
    · have hne : c.coord (Sum.inl q) (G.collapse y) ≠ 0 := fun e => by simp [e] at hn; linarith
      rw [hWq y h (by linarith), div_mul_cancel₀ _ hne]
      exact Complex.ofReal_mem_slitPlane.2 ht
  · rw [hW₂ _ (Or.inl ?_)]
    · exact hseam v hv
    · rw [G.collapse_seam]
      exact c.marked_mem_coordPreimage p (mem_ball_self hδ₂)

end FarTopology.ConformalBlocks.PointedCurve

end
