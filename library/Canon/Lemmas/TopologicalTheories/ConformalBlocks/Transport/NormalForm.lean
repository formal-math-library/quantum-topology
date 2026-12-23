/-
Two pointed curves with the same points are given the same germs at the points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Pushforward
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyChange
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Pointed
import Canon.Lemmas.Manifold.ImplantIsotopy
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Germ

/-!
# Normal form at the points

Of two pointed curves with the same points one is carried by a diffeomorphism of the marked
surface which fixes the points to a curve with the coordinates of the other near each point.  The
vacua of the carried curve have the dimension of those of the original one.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_markedDiffeo_coord`: the diffeomorphism.
* `FarTopology.ConformalBlocks.exists_pointedCurve_coord_eventuallyEq`: the carried curve.
-/

open BordismB BordismB.MarkedSurface Filter Set Function Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ}

namespace PointedCurve

/-- The inverse of a coordinate is a local diffeomorphism of the surface. -/
theorem isLocalDiffeomorphAt_coordInv (c : PointedCurve S m) (i : PointIndex S m) {z : ℂ}
    (hz : z ∈ (c.insertion.coord i).target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c.coordInv i) z := by
  let e : OpenPartialHomeomorph S.surface.carrier ℂ := c.insertion.coord i
  exact ⟨{ toPartialEquiv := e.symm.toPartialEquiv
           open_source := e.open_target
           open_target := e.open_source
           contMDiffOn_toFun := contMDiffOn_symm_of_bijective (e := e) (c.contMDiffOn_coord i)
             fun y hy => bijective_coordinateDifferential_of_preservesAt (c.preservesAt_coord hy)
           contMDiffOn_invFun := c.contMDiffOn_coord i }, hz, eqOn_refl _ _⟩

/-- **One germ**: a diffeomorphism supported near a common point of two curves which fixes it and
carries the coordinate there of the first curve to that of the second. -/
theorem exists_diffeomorph_coord (a b : PointedCurve S m) {i : PointIndex S m}
    (hi : a.point i = b.point i) {W : Set S.surface.carrier} (hW : IsOpen W)
    (hpW : a.point i ∈ W) :
    ∃ Ψ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      S.surface.orientation.Preserves S.surface.orientation Ψ ∧ (∀ x ∉ W, Ψ x = x) ∧
        Ψ (a.point i) = a.point i ∧ b.coord i ∘ Ψ =ᶠ[𝓝 (a.point i)] a.coord i := by
  let e : OpenPartialHomeomorph S.surface.carrier ℂ := b.insertion.coord i
  let q : ℂ → S.surface.carrier := b.coordInv i
  have hq0 : q 0 = a.point i := (b.coordInv_zero i).trans hi.symm
  have hs : a.point i ∈ b.coordDomain i := hi ▸ (b.insertion.2 i).2.1
  have he0 : e (a.point i) = 0 := hi ▸ (b.insertion.2 i).2.2
  have h0t : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hs
  have hq : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ q e.target := fun z hz =>
    ((b.isLocalDiffeomorphAt_coordInv i hz).contMDiffAt).contMDiffWithinAt
  set V := e.target ∩ q ⁻¹' (W ∩ a.coordDomain i)
  have hV : IsOpen V := hq.continuousOn.isOpen_inter_preimage e.open_target
    (hW.inter (a.insertion.coord i).open_source)
  have h0V : (0 : ℂ) ∈ V :=
    ⟨h0t, by rw [mem_preimage, hq0]; exact ⟨hpW, (a.insertion.2 i).2.1⟩⟩
  let G : ℂ → ℂ := fun z => a.coord i (q z)
  have hG : ContDiffOn ℝ ∞ G V := contMDiffOn_iff_contDiffOn.1
    ((a.contMDiffOn_coord i).comp (hq.mono inter_subset_left) fun z hz => hz.2.2)
  have hG0 : G 0 = 0 := (congrArg (a.coord i) hq0).trans (a.insertion.2 i).2.2
  have hev : G ∘ e =ᶠ[𝓝 (a.point i)] a.coord i := by
    filter_upwards [e.open_source.mem_nhds hs] with y hy
    exact congrArg (a.coord i) (e.left_inv hy)
  have hdet : 0 < (fderiv ℝ G 0).det := by
    have hGd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G 0 :=
      mdifferentiableAt_iff_differentiableAt.2
        ((hG.contDiffAt (hV.mem_nhds h0V)).differentiableAt (by simp))
    have h := Manifold.Orientation.PreservesAt.of_comp_right (ψ := G)
      (o'' := planeOrientation) (b.preservesAt_coord hs)
      ((a.preservesAt_coord (a.insertion.2 i).2.1).congr_of_eventuallyEq hev.symm)
      (by rw [show b.coord i (a.point i) = 0 from he0]; exact hGd)
      (((b.contMDiffOn_coord i).contMDiffAt (e.open_source.mem_nhds hs)).mdifferentiableAt
        (by simp))
    rw [show b.coord i (a.point i) = 0 from he0] at h
    exact det_fderiv_pos_of_preservesAt h
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.1 hV 0 h0V
  obtain ⟨Θ, hΘ, hΘ0, hΘG⟩ := Manifold.exists_supportedFamily_germ hV h0V hG hG0 hdet hR
  obtain ⟨C, hC, hCR, hid⟩ := hΘ.2.2.2
  have hsub : ball (0 : ℂ) R ⊆ e.target := fun z hz => (hRV hz).1
  obtain ⟨Ψ, hΨo, hΨfix, hΨ⟩ := Manifold.exists_diffeomorph_implantOn S.surface.orientation
    (q := q) isOpen_ball (fun z hz => b.isLocalDiffeomorphAt_coordInv i (hsub hz))
    (e.symm.injOn.mono hsub)
    (φ := Θ) ⟨hΘ.1, hΘ.2.1, hC, fun s p hp => hid s p hp, hΘ.bijective, hΘ.det_fderiv_pos⟩ hCR
  refine ⟨Ψ, hΨo, fun x hx => hΨfix x ?_, ?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact hx (hRV (hCR hz)).2.1
  · rw [← hq0, hΨ 0 (mem_ball_self hR), hΘ0]
  · have ht : Tendsto e (𝓝 (a.point i)) (𝓝 0) := he0 ▸ e.continuousAt hs
    filter_upwards [e.open_source.mem_nhds hs, ht.eventually hΘG,
      ht.eventually (ball_mem_nhds 0 hR), hev] with y hy hyG hyR hye
    have h1 : Θ 1 (e y) ∈ ball (0 : ℂ) R := hΘ.mapsTo 1 hyR
    have h2 : Ψ y = q (Θ 1 (e y)) := by rw [← hΨ (e y) hyR]; exact congrArg Ψ (e.left_inv hy).symm
    show b.coord i (Ψ y) = a.coord i y
    rw [h2]
    exact ((e.right_inv (hsub h1)).trans hyG).trans hye

/-- **All germs**: for two curves with the same points a diffeomorphism of the marked surface
which fixes the points and carries the coordinates of the first near each point to those of the
second. -/
theorem exists_markedDiffeo_coord {a b : PointedCurve S m} (h : a.point = b.point) :
    ∃ φ : Morphism.MarkedDiffeo S S, (∀ i, φ.1 (a.point i) = a.point i) ∧
      ∀ i, b.coord i ∘ φ.1 =ᶠ[𝓝 (a.point i)] a.coord i := by
  classical
  obtain ⟨U, hU, hdisj⟩ := (finite_range a.point).t2_separation
  have hinj : Injective a.point := a.insertion.1.1.injective
  choose Ψ hΨo hΨfix hΨp hΨc using fun i => exists_diffeomorph_coord a b (i := i) (congrFun h i)
    (hU (a.point i)).2 (hU (a.point i)).1
  have hne : ∀ {i j}, i ≠ j → ∀ y ∈ U (a.point i), y ∉ U (a.point j) := fun hij y hy hy' =>
    Set.disjoint_left.1 (hdisj (mem_range_self _) (mem_range_self _) (hinj.ne hij)) hy hy'
  have hstep : ∀ s : Finset (PointIndex S m),
      ∃ φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
        S.surface.orientation.Preserves S.surface.orientation φ ∧
        (∀ x, (∀ i ∈ s, x ∉ U (a.point i)) → φ x = x) ∧
        (∀ i, φ (a.point i) = a.point i) ∧
        ∀ i ∈ s, b.coord i ∘ φ =ᶠ[𝓝 (a.point i)] a.coord i := by
    intro s
    induction s using Finset.induction with
    | empty =>
      exact ⟨Diffeomorph.refl _ _ _, S.surface.orientation.preserves_diffeomorph_refl,
        fun x _ => rfl, fun i => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | @insert j s hj ih =>
      obtain ⟨φ, hφo, hφfix, hφp, hφc⟩ := ih
      have hjp : ∀ i, Ψ j (a.point i) = a.point i := fun i => by
        rcases eq_or_ne i j with rfl | hij
        · exact hΨp i
        · exact hΨfix j _ (hne hij _ (hU _).1)
      refine ⟨φ.trans (Ψ j), hφo.diffeomorph_trans (hΨo j), fun x hx => ?_, fun i => ?_,
        fun i hi => ?_⟩
      · show Ψ j (φ x) = x
        rw [hφfix x fun i hi => hx i (Finset.mem_insert_of_mem hi)]
        exact hΨfix j x (hx j (Finset.mem_insert_self j s))
      · show Ψ j (φ (a.point i)) = a.point i
        rw [hφp i, hjp i]
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · filter_upwards [(hU (a.point i)).2.mem_nhds (hU (a.point i)).1, hΨc i] with y hy hye
          show b.coord i (Ψ i (φ y)) = a.coord i y
          rw [hφfix y fun k hk => hne (ne_of_mem_of_not_mem hk hj).symm y hy]
          exact hye
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          have ht : Tendsto φ (𝓝 (a.point i)) (𝓝 (a.point i)) := by
            simpa only [hφp i] using φ.continuous.tendsto (a.point i)
          filter_upwards [ht.eventually ((hU (a.point i)).2.mem_nhds (hU (a.point i)).1),
            hφc i hi] with y hy hye
          show b.coord i (Ψ j (φ y)) = a.coord i y
          rw [hΨfix j _ (hne hij _ hy)]
          exact hye
  obtain ⟨φ, hφo, -, hφp, hφc⟩ := hstep Finset.univ
  have hfix : ∀ p : S.points, φ (p : S.surface.carrier) = p := fun p => by
    have := hφp (.inl p)
    rwa [show a.point (.inl p) = p from a.point_inl p] at this
  refine ⟨⟨φ, hφo, ?_, fun p hp => ?_⟩, hφp, fun i => hφc i (Finset.mem_univ i)⟩
  · exact (image_congr fun x hx => hfix ⟨x, hx⟩).trans (image_id' _)
  refine (Morphism.ray_congr S (hfix p) hp p.2).trans ?_
  set v := (S.ray p).someVector
  have hv0 : v ≠ 0 := (S.ray p).someVector_ne_zero
  set A := φ.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero (p : S.surface.carrier)
  show (S.ray p : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) =
    Module.Ray.map (A.toLinearEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (S.ray p)
  rw [← (S.ray p).someVector_ray, Module.Ray.map_apply]
  refine (ray_eq_iff _ _).2 ?_
  have hd : Bijective (coordinateDifferential (b.coord (.inl p)) (p : S.surface.carrier)) :=
    bijective_coordinateDifferential_of_preservesAt (b.preservesAt_coord (by
      rw [← b.point_inl p]; exact (b.insertion.2 (.inl p)).2.1))
  set D := coordinateDifferential (b.coord (.inl p)) (p : S.surface.carrier)
  have hb : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (b.coord (.inl p)) (φ (p : S.surface.carrier)) := by
    rw [hfix p]
    exact ((b.contMDiffOn_coord _).contMDiffAt ((b.insertion.coord _).open_source.mem_nhds
      (b.point_inl p ▸ (b.insertion.2 (.inl p)).2.1))).mdifferentiableAt (by simp)
  have hchain : D (A v) = coordinateDifferential (a.coord (.inl p)) (p : S.surface.carrier) v := by
    have he : b.coord (.inl p) ∘ φ =ᶠ[𝓝 (p : S.surface.carrier)] a.coord (.inl p) := by
      have := hφc (.inl p) (Finset.mem_univ _)
      rwa [show a.point (.inl p) = p from a.point_inl p] at this
    refine Eq.trans ?_ (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => T v) he.mfderiv_eq)
    refine Eq.trans ?_ (mfderiv_comp_apply (x := (p : S.surface.carrier)) hb
      (φ.mdifferentiable Morphism.infty_ne_zero _) v).symm
    exact congrArg (fun x => (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (b.coord (.inl p)) x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (A v)) (hfix p).symm
  obtain ⟨hai, har⟩ := a.coord_ray p v hv0 (S.ray p).someVector_ray
  obtain ⟨hbi, hbr⟩ := b.coord_ray p v hv0 (S.ray p).someVector_ray
  change (coordinateDifferential (a.coord (.inl p)) (p : S.surface.carrier) v).im = 0 at hai
  change 0 < (coordinateDifferential (a.coord (.inl p)) (p : S.surface.carrier) v).re at har
  change (D v).im = 0 at hbi
  change 0 < (D v).re at hbr
  rw [← hchain] at hai har
  have hAv : A v = ((D (A v)).re / (D v).re) • v := hd.1 (by
    rw [map_smul]
    apply Complex.ext
    · rw [Complex.smul_re, smul_eq_mul, div_mul_cancel₀ _ hbr.ne']
    · rw [Complex.smul_im, hbi, hai, smul_zero])
  rw [show (A.toLinearEquiv v) = A v from rfl, hAv]
  exact SameRay.sameRay_pos_smul_right v (div_pos har hbr)

end PointedCurve

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ}

/-- Vacua of a curve inject into those of an image under a diffeomorphism keeping the labels. -/
theorem finrank_vacua_le_of_isImage {φ : Morphism.MarkedDiffeo S S} {c c' : PointedCurve S m}
    (h : PointedCurve.IsImage φ c c') {l : S.points → Weight N K}
    (hl : ∀ p : S.points, l ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p) :
    finrank ℂ (vacua hN c l) ≤ finrank ℂ (vacua hN c' l) := by
  have := finiteDimensional_vacua hN c' l
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (pushForm hN φ l l hl).toLinearMap.restrict fun _ hΦ => pushForm_mem_vacua hl h hΦ)
    fun x y e => Subtype.ext ((pushForm hN φ l l hl).injective (congrArg Subtype.val e))

/-- **Normal form at the points**: for two curves with the same points there is a curve with the
points and the germs of coordinates of the first and vacua of the dimension of those of the
second. -/
theorem exists_pointedCurve_coord_eventuallyEq {a b : PointedCurve S m} (h : a.point = b.point) :
    ∃ b' : PointedCurve S m, b'.point = a.point ∧
      (∀ i, b'.coord i =ᶠ[𝓝 (a.point i)] a.coord i) ∧
        ∀ l : S.points → Weight N K, finrank ℂ (vacua hN b' l) = finrank ℂ (vacua hN b l) := by
  obtain ⟨φ, hφp, hφc⟩ := PointedCurve.exists_markedDiffeo_coord h
  let ψ : Morphism.MarkedDiffeo S S := ⟨φ.1.symm, φ.2.symm⟩
  have hfix : ∀ p : S.points, φ.1 (p : S.surface.carrier) = p := fun p => by
    have := hφp (.inl p)
    rwa [show a.point (.inl p) = p from a.point_inl p] at this
  have hψ : ∀ i, ψ.1 (a.point i) = a.point i := fun i =>
    φ.1.injective ((φ.1.apply_symm_apply _).trans (hφp i).symm)
  have hψp : ∀ p : S.points, ψ.1 (p : S.surface.carrier) = p := fun p =>
    φ.1.injective ((φ.1.apply_symm_apply _).trans (hfix p).symm)
  have hidx : ∀ i, indexEquiv ψ m i = i := by
    rintro (p | k)
    · exact congrArg Sum.inl (Subtype.ext (hψp p))
    · rfl
  have hb := b.isImage_image ψ
  have hpt : ∀ i, (b.image ψ).point i = a.point i := fun i => by
    have := hb.point_eq i
    rw [hidx i] at this
    rw [this, ← congrFun h i, hψ i]
  refine ⟨b.image ψ, funext hpt, fun i => ?_, fun l => ?_⟩
  · have h1 := hb.coord_eventuallyEq i
    rw [hidx i, ← congrFun h i] at h1
    have ht : Tendsto φ.1 (𝓝 (a.point i)) (𝓝 (a.point i)) := by
      simpa only [hφp i] using φ.1.continuous.tendsto (a.point i)
    filter_upwards [ht.eventually h1, hφc i] with y hy hye
    change (b.image ψ).coord i (φ.1.symm (φ.1 y)) = b.coord i (φ.1 y) at hy
    rw [φ.1.symm_apply_apply] at hy
    exact hy.trans hye
  · have hl : ∀ p : S.points, l ⟨ψ.1 p, (ψ.2.apply_mem_points_iff p).2 p.2⟩ = l p := fun p =>
      congrArg l (Subtype.ext (hψp p))
    refine le_antisymm (finrank_vacua_le_of_isImage hN hb.symm fun p => ?_)
      (finrank_vacua_le_of_isImage hN hb hl)
    exact congrArg l (Subtype.ext (φ.1.injective ((congrArg φ.1
      (show ψ.1.symm (p : S.surface.carrier) = φ.1 p from rfl)).trans
        (congrArg φ.1 (hfix p)))))

end FarTopology.ConformalBlocks

end
