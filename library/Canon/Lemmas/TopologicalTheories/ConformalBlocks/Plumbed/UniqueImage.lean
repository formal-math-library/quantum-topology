/-
Glued diffeomorphisms carry plumbed curves to plumbed curves.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommRecoordinate
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Image
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueGlued

/-!
# Images of plumbed curves

A glued diffeomorphism carries a curve adapted to one glueing map to a curve adapted to the
other, and a curve plumbed at one parameter to a plumbed curve when the coordinates at the two
points are carried over on the whole of their domains.  As images keep coordinates only as germs,
this is so after the coordinates at the two points are restricted.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsAdapted.of_isImage`: images are adapted.
* `FarTopology.ConformalBlocks.PointedCurve.IsPlumbed.map`: images are plumbed.
* `FarTopology.ConformalBlocks.PointedCurve.exists_restriction_isPlumbed_image`: with germs.
-/

open BordismB BordismB.MarkedSurface Metric Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S S' T T' : MarkedSurface} {m : ℕ} {p q : S.points} {p₂ q₂ : T.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {g₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}
  {G : S.Glueing p q g S'} {G₂ : T.Glueing p₂ q₂ g₂ T'}
  {h : Morphism.MarkedDiffeo S T} {h' : Morphism.MarkedDiffeo S' T'}
  {c : PointedCurve S m} {d : PointedCurve T m}

/-- The differential of the coordinate of an image, at the image of a marked point, is that of
the coordinate. -/
theorem IsImage.coordinateDifferential_map (hd : IsImage h c d) {x : S.points} {x₂ : T.points}
    (hx : h.1 x = x₂) (v : TangentSpace (𝓡 2) (x : S.surface.carrier)) :
    coordinateDifferential (d.coord (Sum.inl x₂)) (x₂ : T.surface.carrier)
        (mfderiv (𝓡 2) (𝓡 2) h.1 x v) =
      coordinateDifferential (c.coord (Sum.inl x)) (x : S.surface.carrier) v := by
  obtain ⟨x₂, hmem⟩ := x₂
  subst hx
  have hmem' : d.insertion.point (Sum.inl ⟨h.1 x, hmem⟩) ∈ d.coordDomain _ :=
    (d.insertion.2 (Sum.inl ⟨h.1 x, hmem⟩)).2.1
  rw [d.point_inl] at hmem'
  have hd' : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (d.coord (Sum.inl ⟨h.1 x, hmem⟩)) (h.1 x) :=
    ((d.contMDiffOn_coord _).contMDiffAt
      ((d.insertion.coord _).open_source.mem_nhds hmem')).mdifferentiableAt (by simp)
  refine (mfderiv_comp_apply (x := (x : S.surface.carrier)) hd'
    (h.1.mdifferentiable Morphism.infty_ne_zero _) v).symm.trans ?_
  exact DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℂ))
    (f₁ := d.coord (Sum.inl ⟨h.1 x, hmem⟩) ∘ h.1) (f := c.coord (Sum.inl x)) (hd.2.2.2 x)) v

/-- **A glued diffeomorphism carries adapted curves to adapted curves.** -/
theorem IsAdapted.of_isImage (G : S.Glueing p q g S') (G₂ : T.Glueing p₂ q₂ g₂ T')
    {h : Morphism.MarkedDiffeo S T} (h' : Morphism.MarkedDiffeo S' T')
    (hp : h.1 p = p₂) (hq : h.1 q = q₂)
    (hh : ∀ y ∉ range G.seam, G₂.collapse (h'.1 y) = h.1 (G.collapse y))
    {c : PointedCurve S m} {d : PointedCurve T m} (hd : IsImage h c d)
    (hc : c.IsAdapted g) : d.IsAdapted g₂ := by
  intro w hw w' hw' hg
  let Lp : TangentSpace (𝓡 2) (p : S.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (p₂ : T.surface.carrier) :=
    (h.1.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
      (p : S.surface.carrier)).toLinearEquiv
  obtain ⟨v, rfl⟩ := Lp.surjective w
  have hv : v ≠ 0 := Lp.map_ne_zero_iff.1 hw
  set v' := (g (rayOfNeZero ℝ v hv)).someVector
  have hv' : v' ≠ 0 := Module.Ray.someVector_ne_zero _
  have hgv : g (rayOfNeZero ℝ v hv) = rayOfNeZero ℝ v' hv' :=
    (Module.Ray.someVector_ray _).symm
  obtain ⟨a, ha, b, hb, rfl, rfl, hab, -⟩ :=
    Glueing.exists_seam_eq_of_glued G G₂ h h' hp hq hh v hv v' hv' hgv
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ :=
    ((ray_eq_iff hw' hb).1 (hg.symm.trans hab)).exists_pos hw' hb
  obtain ⟨r, hr0, he⟩ := hc v hv v' hv' hgv
  refine ⟨r₁⁻¹ * r₂ * r, by positivity, ?_⟩
  rw [show w' = r₁⁻¹ • (r₁ • w') from (inv_smul_smul₀ hr₁.ne' w').symm, hr, map_smul]
  erw [map_smul]
  show coordinateDifferential (d.coord (Sum.inl p₂)) (p₂ : T.surface.carrier)
      (mfderiv (𝓡 2) (𝓡 2) h.1 p v) * _ = _
  rw [hd.coordinateDifferential_map hp, hd.coordinateDifferential_map hq, Complex.real_smul,
    Complex.real_smul]
  push_cast
  linear_combination ((r₁ : ℂ)⁻¹ * r₂) * he

/-- Coordinates carried over on the whole domain carry the preimages of the values taken. -/
theorem mem_coordPreimage_map {f : S.surface.carrier → T.surface.carrier}
    (hf : Function.Injective f) {i : PointIndex S m} {j : PointIndex T m}
    (hag : ∀ y ∈ c.coordDomain i, f y ∈ d.coordDomain j ∧ d.coord j (f y) = c.coord i y)
    {B : Set ℂ} (hB : B ⊆ (c.insertion.coord i).target) {y : S.surface.carrier} :
    f y ∈ d.coordPreimage j B ↔ y ∈ c.coordPreimage i B := by
  refine ⟨fun hy => ?_, fun hy =>
    ⟨(hag y hy.1).1, show d.coord j (f y) ∈ B by rw [(hag y hy.1).2]; exact hy.2⟩⟩
  have hz : d.coord j (f y) ∈ B := hy.2
  set x := (c.insertion.coord i).symm (d.coord j (f y))
  have hx : x ∈ c.coordDomain i := (c.insertion.coord i).map_target (hB hz)
  have hxz : c.coord i x = d.coord j (f y) := (c.insertion.coord i).right_inv (hB hz)
  have he : f x = f y :=
    (d.insertion.coord j).injOn (hag x hx).1 hy.1 ((hag x hx).2.trans hxz)
  exact hf he ▸ ⟨hx, show c.coord i x ∈ B by rw [hxz]; exact hz⟩

/-- Coordinates carried over on the whole domain take all the values taken. -/
theorem target_subset_map {f : S.surface.carrier → T.surface.carrier}
    {i : PointIndex S m} {j : PointIndex T m}
    (hag : ∀ y ∈ c.coordDomain i, f y ∈ d.coordDomain j ∧ d.coord j (f y) = c.coord i y) :
    (c.insertion.coord i).target ⊆ (d.insertion.coord j).target := fun z hz => by
  have hx := (c.insertion.coord i).map_target hz
  have h := (d.insertion.coord j).map_source (hag _ hx).1
  have e : d.coord j (f ((c.insertion.coord i).symm z)) = z :=
    (hag _ hx).2.trans ((c.insertion.coord i).right_inv hz)
  exact e ▸ h

/-- **A glued diffeomorphism carries a plumbed curve to a plumbed curve**, when the coordinates
at the two points are carried over on their whole domains. -/
theorem IsPlumbed.map {t : ℝ} {c' : PointedCurve S' m} {d' : PointedCurve T' m}
    (h₀ : PointedCurve.IsPlumbed G c t c') (hp : h.1 p = p₂) (hq : h.1 q = q₂)
    (hh : ∀ y ∉ range G.seam, G₂.collapse (h'.1 y) = h.1 (G.collapse y))
    (hd : IsImage h c d)
    (hagp : ∀ y ∈ c.coordDomain (Sum.inl p), h.1 y ∈ d.coordDomain (Sum.inl p₂) ∧
      d.coord (Sum.inl p₂) (h.1 y) = c.coord (Sum.inl p) y)
    (hagq : ∀ y ∈ c.coordDomain (Sum.inl q), h.1 y ∈ d.coordDomain (Sum.inl q₂) ∧
      d.coord (Sum.inl q₂) (h.1 y) = c.coord (Sum.inl q) y)
    (hd' : IsImage h' c' d') : PointedCurve.IsPlumbed G₂ d t d' := by
  obtain ⟨ht, δ, ρ, w, hρ, hrad, hhol, ⟨hbij, hwhol⟩, hcp, hcq, hslit, hseam, hpm, hpk⟩ := h₀
  obtain ⟨hδ, htp, htq, hdisj, hpts⟩ := hrad
  have hseamiff := Glueing.mem_range_seam_iff_of_glued G G₂ h h' hp hq hh
  have hall : ∀ y, G₂.collapse (h'.1 y) = h.1 (G.collapse y) := fun y => by
    by_cases hy : y ∈ range G.seam
    · rw [(G.mem_range_seam_iff y).1 hy, hp, (G₂.mem_range_seam_iff _).1 ((hseamiff y).2 hy)]
    · exact hh y hy
  have hall' : ∀ z, G₂.collapse z = h.1 (G.collapse (h'.1.symm z)) := fun z => by
    rw [← hall, h'.1.apply_symm_apply]
  have hP : ∀ {B : Set ℂ}, B ⊆ closedBall 0 δ → ∀ {z : T'.surface.carrier},
      (G₂.collapse z ∈ d.coordPreimage (Sum.inl p₂) B ↔
        G.collapse (h'.1.symm z) ∈ c.coordPreimage (Sum.inl p) B) := fun {B} hB {z} => by
    rw [hall' z]
    exact mem_coordPreimage_map h.1.injective hagp (hB.trans htp)
  have hQ : ∀ {B : Set ℂ}, B ⊆ closedBall 0 δ → ∀ {z : T'.surface.carrier},
      (G₂.collapse z ∈ d.coordPreimage (Sum.inl q₂) B ↔
        G.collapse (h'.1.symm z) ∈ c.coordPreimage (Sum.inl q) B) := fun {B} hB {z} => by
    rw [hall' z]
    exact mem_coordPreimage_map h.1.injective hagq (hB.trans htq)
  have hinner : closedBall (0 : ℂ) ρ ⊆ closedBall 0 δ := closedBall_subset_closedBall hρ.2.le
  have hcollar : ball (0 : ℂ) δ \ closedBall 0 ρ ⊆ closedBall 0 δ :=
    sdiff_subset.trans ball_subset_closedBall
  have hband : G₂.collapse ⁻¹' (d.coordPreimage (Sum.inl p₂) (ball 0 δ) ∪
      d.coordPreimage (Sum.inl q₂) (ball 0 δ)) = h'.1.symm ⁻¹' (G.collapse ⁻¹'
        (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪ c.coordPreimage (Sum.inl q) (ball 0 δ))) :=
    Set.ext fun z => or_congr (hP ball_subset_closedBall) (hQ ball_subset_closedBall)
  have hvalp : ∀ {z}, G.collapse (h'.1.symm z) ∈ c.coordDomain (Sum.inl p) →
      d.coord (Sum.inl p₂) (G₂.collapse z) = c.coord (Sum.inl p) (G.collapse (h'.1.symm z)) :=
    fun {z} hz => by rw [hall' z]; exact (hagp _ hz).2
  have hvalq : ∀ {z}, G.collapse (h'.1.symm z) ∈ c.coordDomain (Sum.inl q) →
      d.coord (Sum.inl q₂) (G₂.collapse z) = c.coord (Sum.inl q) (G.collapse (h'.1.symm z)) :=
    fun {z} hz => by rw [hall' z]; exact (hagq _ hz).2
  have hsymm := hd'.mdifferentiable_symm
  have hoff : ∀ z, z ∉ range G₂.seam → h'.1.symm z ∉ range G.seam := fun z hz hs => hz <| by
    rw [← h'.1.apply_symm_apply z]
    exact (hseamiff _).2 hs
  refine ⟨ht, δ, ρ, w ∘ h'.1.symm, hρ,
    ⟨hδ, htp.trans (target_subset_map hagp), htq.trans (target_subset_map hagq), ?_, ?_⟩,
    fun z hz => ?_, ⟨?_, fun z hz => ?_⟩, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ⟨fun hzp => ?_, fun hzq => ?_⟩, fun v hv => ?_, fun y x hyx => ?_, fun k => ?_⟩
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨y, rfl⟩ : ∃ y, h.1 y = z := h.1.surjective z
    exact disjoint_left.1 hdisj ((mem_coordPreimage_map h.1.injective hagp htp).1 hz)
      ((mem_coordPreimage_map h.1.injective hagq htq).1 hz')
  · intro i hip hiq hi
    obtain ⟨i, rfl⟩ := (indexEquiv h m).surjective i
    have ep : indexEquiv h m (Sum.inl p) = Sum.inl p₂ := congrArg Sum.inl (Subtype.ext hp)
    have eq : indexEquiv h m (Sum.inl q) = Sum.inl q₂ := congrArg Sum.inl (Subtype.ext hq)
    refine hpts i (fun e => hip (e ▸ ep)) (fun e => hiq (e ▸ eq)) ?_
    rw [hd.point_eq] at hi
    exact hi.imp (mem_coordPreimage_map h.1.injective hagp htp).1
      (mem_coordPreimage_map h.1.injective hagq htq).1
  · have hz' : G.collapse (h'.1.symm z) ∉ c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
        c.coordPreimage (Sum.inl q) (closedBall 0 ρ) :=
      fun hm => hz (hm.imp (hP hinner).2 (hQ hinner).2)
    exact ((hd.1 _).comp (M := d'.complexStructure.Curve) z ((hhol _ hz').comp
      (M := d'.complexStructure.Curve) (M' := c'.complexStructure.Curve) z
        (hsymm z))).congr_of_eventuallyEq (.of_forall hall')
  · rw [hband]
    exact hbij.comp ⟨fun z hz => hz, h'.1.symm.injective.injOn,
      fun y hy => ⟨h'.1 y, by simpa using hy, h'.1.symm_apply_apply y⟩⟩
  · rw [hband] at hz
    exact (hwhol _ hz).comp (M := d'.complexStructure.Curve) (M' := c'.complexStructure.Curve)
      z (hsymm z)
  · have hz' := (hP hcollar).1 hz
    rw [Function.comp_apply, hcp _ hz', hvalp hz'.1]
  · have hz' := (hQ hcollar).1 hz
    rw [Function.comp_apply, hcq _ hz', hvalq hz'.1]
  · have hz' := (hP ball_subset_closedBall).1 hzp
    rw [Function.comp_apply, hvalp hz'.1]
    exact (hslit _ (hoff z hz)).1 hz'
  · have hz' := (hQ ball_subset_closedBall).1 hzq
    rw [Function.comp_apply, hvalq hz'.1]
    exact (hslit _ (hoff z hz)).2 hz'
  · let Lp : TangentSpace (𝓡 2) (p : S.surface.carrier) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (p₂ : T.surface.carrier) :=
      (h.1.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
        (p : S.surface.carrier)).toLinearEquiv
    obtain ⟨u, rfl⟩ := Lp.surjective v
    have hu : u ≠ 0 := Lp.map_ne_zero_iff.1 hv
    obtain ⟨a, ha, b, hb, rfl, rfl, -, hs⟩ := Glueing.exists_seam_eq_of_glued G G₂ h h' hp hq hh
      u hu _ (Module.Ray.someVector_ne_zero (g (rayOfNeZero ℝ u hu)))
      (Module.Ray.someVector_ray _).symm
    show (w ∘ h'.1.symm) (G₂.seam (rayOfNeZero ℝ (mfderiv (𝓡 2) (𝓡 2) h.1 p u) hv)) *
      conj (coordinateDifferential (d.coord (Sum.inl p₂)) (p₂ : T.surface.carrier)
        (mfderiv (𝓡 2) (𝓡 2) h.1 p u)) ∈ _
    rw [← hs, Function.comp_apply, h'.1.symm_apply_apply, hd.coordinateDifferential_map hp]
    exact hseam u hu
  · obtain ⟨y₁, rfl⟩ := (markedEquiv h').surjective y
    have hy₁ := (G.mem_points_iff _).1 y₁.2
    set x₁ : S.points := ⟨G.collapse y₁, hy₁.2⟩
    obtain rfl : markedEquiv h x₁ = x := Subtype.ext ((hall y₁).symm.trans hyx)
    have e2 := (G.contMDiffAt_collapse hy₁.1).continuousAt.eventually (hd.2.2.2 x₁)
    have hev : ∀ᶠ z in 𝓝 (y₁ : S'.surface.carrier),
        d'.coord (Sum.inl (markedEquiv h' y₁)) (h'.1 z) =
          d.coord (Sum.inl (markedEquiv h x₁)) (G₂.collapse (h'.1 z)) := by
      filter_upwards [hd'.2.2.2 y₁, hpm y₁ x₁ rfl, e2] with z hz₁ hz₂ hz₃
      rw [hall]
      exact hz₁.trans (hz₂.trans hz₃.symm)
    have ht' := h'.1.symm.continuous.tendsto (h'.1 (y₁ : S'.surface.carrier))
    rw [h'.1.symm_apply_apply] at ht'
    filter_upwards [ht'.eventually hev] with z hz
    rw [h'.1.apply_symm_apply] at hz
    exact hz
  · obtain ⟨hk1, hk2, hk3⟩ := hpk k
    rw [hd'.2.1 k, hall, hk2, ← hd.2.1 k]
    refine ⟨fun hs => hk1 ((hseamiff _).1 hs), rfl, ?_⟩
    have e2 := (G.contMDiffAt_collapse hk1).continuousAt.eventually
      (p := fun x => d.coord (Sum.inr k) (h.1 x) = c.coord (Sum.inr k) x) (by
        rw [hk2]; exact hd.2.2.1 k)
    have hev : ∀ᶠ z in 𝓝 (c'.point (Sum.inr k)),
        d'.coord (Sum.inr k) (h'.1 z) = d.coord (Sum.inr k) (G₂.collapse (h'.1 z)) := by
      filter_upwards [hd'.2.2.1 k, hk3, e2] with z hz₁ hz₂ hz₃
      rw [hall]
      exact hz₁.trans (hz₂.trans hz₃.symm)
    have ht' := h'.1.symm.continuous.tendsto (h'.1 (c'.point (Sum.inr k)))
    rw [h'.1.symm_apply_apply] at ht'
    filter_upwards [ht'.eventually hev] with z hz
    rw [h'.1.apply_symm_apply] at hz
    exact hz

/-- Germs of coordinates at the two points are enough after a restriction: a curve with smaller
domains of the coordinates there, whose plumbed curves are plumbed from the given one and are
carried to curves plumbed from its image. -/
theorem exists_restriction_isPlumbed_image (G : S.Glueing p q g S')
    (G₂ : T.Glueing p₂ q₂ g₂ T') {h : Morphism.MarkedDiffeo S T}
    (h' : Morphism.MarkedDiffeo S' T') (hp : h.1 p = p₂) (hq : h.1 q = q₂)
    (hh : ∀ y ∉ range G.seam, G₂.collapse (h'.1 y) = h.1 (G.collapse y))
    {c : PointedCurve S m} {d : PointedCurve T m} (hd : IsImage h c d) (hc : c.IsAdapted g) :
    ∃ c₀ : PointedCurve S m, c₀.IsAdapted g ∧ c₀.point = c.point ∧
      IsImage ⟨_, Morphism.isMarkedDiffeo_refl S⟩ c₀ c ∧
      ∀ (t : ℝ) (c' : PointedCurve S' m), PointedCurve.IsPlumbed G c₀ t c' →
        PointedCurve.IsPlumbed G c t c' ∧
          ∀ d' : PointedCurve T' m, IsImage h' c' d' → PointedCurve.IsPlumbed G₂ d t d' := by
  classical
  have hgood : ∀ (x : S.points) (x₂ : T.points), h.1 x = x₂ →
      ∃ W : Set S.surface.carrier, IsOpen W ∧ (x : S.surface.carrier) ∈ W ∧ ∀ y ∈ W,
        h.1 y ∈ d.coordDomain (Sum.inl x₂) ∧
          d.coord (Sum.inl x₂) (h.1 y) = c.coord (Sum.inl x) y := fun x x₂ hx => by
    obtain ⟨x₂, hmem⟩ := x₂
    subst hx
    have hmem' : d.insertion.point (Sum.inl ⟨h.1 x, hmem⟩) ∈ d.coordDomain _ :=
      (d.insertion.2 (Sum.inl ⟨h.1 x, hmem⟩)).2.1
    rw [d.point_inl] at hmem'
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1
      ((h.1.continuous.continuousAt.eventually_mem
        ((d.insertion.coord (Sum.inl ⟨h.1 x, hmem⟩)).open_source.mem_nhds hmem')).and
          (hd.2.2.2 x))
    exact ⟨W, hWo, hxW, fun y hy => hW y hy⟩
  obtain ⟨Wp, hWp, hpW, hagp⟩ := hgood p p₂ hp
  obtain ⟨Wq, hWq, hqW, hagq⟩ := hgood q q₂ hq
  let W : PointIndex S m → Set S.surface.carrier := fun i =>
    if i = Sum.inl p then Wp else if i = Sum.inl q then Wq else univ
  have hWo : ∀ i, IsOpen (W i) := fun i => by
    simp only [W]
    split_ifs
    · exact hWp
    · exact hWq
    · exact isOpen_univ
  have hWm : ∀ i, c.point i ∈ W i := fun i => by
    simp only [W]
    split_ifs with h1 h2
    · rw [h1, PointedCurve.point, c.point_inl]; exact hpW
    · rw [h2, PointedCurve.point, c.point_inl]; exact hqW
    · exact mem_univ _
  let e : PointIndex S m → OpenPartialHomeomorph S.surface.carrier ℂ := fun i =>
    OpenPartialHomeomorph.restrOpen (c.insertion.coord i) (W i) (hWo i)
  obtain ⟨c₀, hC, hpt, hco, hdom, -⟩ := c.exists_recoordinate c.complexStructure e
    (fun i => ⟨(c.insertion.2 i).2.1, hWm i⟩) (fun i => EventuallyEq.rfl) fun i y hy =>
      ((contMDiffOn_of_mem_maximalAtlas (M := c.complexStructure.Curve)
        (c.insertion.2 i).1).contMDiffAt
          ((c.insertion.coord i).open_source.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hcoord : ∀ i, c₀.coord i = c.coord i := fun i => hco i
  have hid : IsImage ⟨_, Morphism.isMarkedDiffeo_refl S⟩ c₀ c := by
    refine ⟨?_, fun k => (hpt _).symm, fun k => ?_, fun x => ?_⟩
    · show MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c₀.complexStructure.Curve)
        (M' := c.complexStructure.Curve) id
      rw [hC]
      exact mdifferentiable_id
    · exact Eventually.of_forall fun y => (congrFun (hcoord _) y).symm
    · exact Eventually.of_forall fun y => (congrFun (hcoord _) y).symm
  have hqp : (Sum.inl q : PointIndex S m) ≠ Sum.inl p := fun e =>
    G.isGlueingMap.1 (Sum.inl_injective e).symm
  have hdp : ∀ {y}, y ∈ c₀.coordDomain (Sum.inl p) →
      y ∈ c.coordDomain (Sum.inl p) ∧ y ∈ Wp := fun {y} hy => by
    rw [hdom] at hy
    exact ⟨hy.1, by simpa [W] using hy.2⟩
  have hdq : ∀ {y}, y ∈ c₀.coordDomain (Sum.inl q) →
      y ∈ c.coordDomain (Sum.inl q) ∧ y ∈ Wq := fun {y} hy => by
    rw [hdom] at hy
    exact ⟨hy.1, by simpa [W, hqp] using hy.2⟩
  refine ⟨c₀, ?_, funext hpt, hid, fun t c' hc' => ⟨?_, fun d' hd' => ?_⟩⟩
  · intro v hv v' hv' hg
    simpa only [hcoord] using hc v hv v' hv' hg
  · exact hc'.map (G₂ := G) (h' := ⟨_, Morphism.isMarkedDiffeo_refl S'⟩) rfl rfl
      (fun _ _ => rfl) hid (fun y hy => ⟨(hdp hy).1, (congrFun (hcoord _) y).symm⟩)
      (fun y hy => ⟨(hdq hy).1, (congrFun (hcoord _) y).symm⟩) (IsImage.refl c')
  · have hd0 : IsImage h c₀ d := by
      refine ⟨?_, fun k => by rw [hd.2.1 k, hpt], fun k => ?_, fun x => ?_⟩
      · rw [hC]; exact hd.1
      · rw [hpt, hcoord]; exact hd.2.2.1 k
      · rw [hcoord]; exact hd.2.2.2 x
    exact hc'.map (G₂ := G₂) (h' := h') hp hq hh hd0
      (fun y hy => ⟨(hagp y (hdp hy).2).1, by rw [hcoord]; exact (hagp y (hdp hy).2).2⟩)
      (fun y hy => ⟨(hagq y (hdq hy).2).1, by rw [hcoord]; exact (hagq y (hdq hy).2).2⟩) hd'

end FarTopology.ConformalBlocks.PointedCurve

end
