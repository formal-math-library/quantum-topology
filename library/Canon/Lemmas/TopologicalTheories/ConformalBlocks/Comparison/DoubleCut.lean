/-
Two cuts along disjoint curves come from one double cut.
-/
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.Bordism.MarkedDiffeo
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Cuts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.DisjointCuts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.DoubleInduced
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Lagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.OfGlueing

/-!
# Double cuts

Two cuts of a marked surface along disjoint curves come from one surface cut along both curves:
up to the Lagrangian subgroups and up to diffeomorphisms which are glued from diffeomorphisms of
the cut surfaces, they are the two orders in which it is glued.

## Main results

* `FarTopology.ConformalBlocks.exists_doubleCut`: the double cut.
-/

open AlgebraicTopology Set Function Filter Topology Metric Manifold
open BordismB (MarkedSurface ClosedOrientedManifold pinchMap)
open BordismB.MarkedSurface (polar planeRay)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

open CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- **A diffeomorphism carries a cut to a cut**. -/
theorem CurveGlueing.IsCutAlong.comp_diffeomorph {M M' A : ClosedOrientedManifold 2}
    {φ : E₂ → M.carrier} {i : Bool → E₂ → A.carrier} {R ε : ℝ} {c : M.carrier → A.carrier}
    (hc : IsCutAlong M.orientation φ A.orientation i R ε c)
    (e : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier)
    (he : M'.orientation.Preserves M.orientation e.symm) :
    IsCutAlong M'.orientation (e ∘ φ) A.orientation i R ε (c ∘ e.symm) := by
  have hm : ∀ {y : M'.carrier}, y ∉ (e ∘ φ) '' sphere 0 1 → e.symm y ∉ φ '' sphere 0 1 :=
    fun {y} hy ⟨x, hx, h⟩ => hy ⟨x, hx, by simp [h]⟩
  refine ⟨hc.radius_pos, hc.width_pos, hc.isLocalDiffeomorphAt_disc, hc.injOn_disc,
    hc.preservesAt_disc, ?_, ?_, fun y hy => ?_, fun y hy => ?_, fun r θ hr hr' => ?_,
    fun r θ hr hr' => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hc.collapse_circle _ ⟨x, hx, rfl⟩
  · refine ⟨fun y hy => hc.bijOn_collapse.mapsTo (hm hy), fun y hy y' hy' h =>
      e.symm.injective (hc.bijOn_collapse.injOn (hm hy) (hm hy') h), fun a ha => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hc.bijOn_collapse.surjOn ha
    exact ⟨e z, fun ⟨x, hx, h⟩ => hz ⟨x, hx, e.injective h⟩, by simp⟩
  · exact (e.symm.isLocalDiffeomorph y).comp (𝓡 2) A.carrier
      (hc.isLocalDiffeomorphAt_collapse _ (hm hy))
  · exact (hc.preservesAt_collapse _ (hm hy)).comp (he y)
      ((hc.isLocalDiffeomorphAt_collapse _ (hm hy)).mdifferentiableAt (by simp))
      ((e.symm.isLocalDiffeomorph y).mdifferentiableAt (by simp))
  · simpa using hc.collapse_outer r θ hr hr'
  · simpa using hc.collapse_inner r θ hr hr'

/-- Rays pass through maps which factor near a point. -/
theorem exists_rayMap_eq_of_eventuallyEq {X : Type} [TopologicalSpace X] [ChartedSpace E₂ X]
    {Y Z : ClosedOrientedManifold 2} {f : X → Y.carrier} {g : Y.carrier → Z.carrier}
    {h : X → Z.carrier} {x : X} {y : Y.carrier} {z : Z.carrier} (hy : f x = y) (hz : h x = z)
    (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f x) (hg : MDifferentiableAt (𝓡 2) (𝓡 2) g y)
    (hfg : (fun w => g (f w)) =ᶠ[𝓝 x] h)
    {Df : TangentSpace (𝓡 2) x ≃ₗ[ℝ] TangentSpace (𝓡 2) y}
    (hDf : ∀ v, Df v = mfderiv (𝓡 2) (𝓡 2) f x v)
    {Dh : TangentSpace (𝓡 2) x ≃ₗ[ℝ] TangentSpace (𝓡 2) z}
    (hDh : ∀ v, Dh v = mfderiv (𝓡 2) (𝓡 2) h x v) {r : Module.RaySpace (TangentSpace (𝓡 2) x)} :
    g y = z ∧ ∃ D : TangentSpace (𝓡 2) y ≃ₗ[ℝ] TangentSpace (𝓡 2) z,
      (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) g y v) ∧
        Module.Ray.map D (Module.Ray.map Df r) = Module.Ray.map Dh r := by
  subst hy
  refine ⟨hfg.self_of_nhds.trans hz, Df.symm.trans Dh, fun v => ?_, ?_⟩
  · refine (hDh _).trans ?_
    rw [← hfg.mfderiv_eq]
    refine (mfderiv_comp_apply (x := x) hg hf (Df.symm v)).trans ?_
    rw [← hDf, LinearEquiv.apply_symm_apply]
  · rw [← rayMap_trans]
    induction r using Module.Ray.ind with
    | h v hv => simp [Module.Ray.map_apply]

/-- The differential of a composite at the origin of a disc. -/
theorem mfderiv_comp_disc {X Y : ClosedOrientedManifold 2} {P : E₂ → X.carrier}
    {g : X.carrier → Y.carrier} {x : X.carrier} (hx : P 0 = x)
    (hP : MDifferentiableAt (𝓡 2) (𝓡 2) P 0) (hg : MDifferentiableAt (𝓡 2) (𝓡 2) g x)
    {A : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) x} (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v)
    {y : Y.carrier} {D : TangentSpace (𝓡 2) x ≃ₗ[ℝ] TangentSpace (𝓡 2) y}
    (hD : ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) g x v) (v : E₂) :
    A.trans D v = mfderiv (𝓡 2) (𝓡 2) (fun u => g (P u)) 0 v := by
  subst hx
  refine (hD (A v)).trans ?_
  rw [hA]
  exact (mfderiv_comp_apply (x := (0 : E₂)) hg hP v).symm

/-- The induced subgroup does not depend on how the two points are written. -/
theorem induced_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {a a' b b' : X}
    (ha : a = a') (hb : b = b') {c : Y → X} (hc : Continuous fun y => pinchMap a b (c y))
    (hc' : Continuous fun y => pinchMap a' b' (c y))
    (L : Submodule ℤ (singularCohomologyB ℤ X ℤ 1)) :
    (L.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap a b))).map
        (singularCohomologyB.map ℤ ℤ 1 ⟨_, hc⟩) =
      (L.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap a' b'))).map
        (singularCohomologyB.map ℤ ℤ 1 ⟨_, hc'⟩) := by
  subst ha hb
  rfl

/-- **Cuts along disjoint curves come from one double cut.** -/
theorem exists_doubleCut {Y : MarkedSurface} (D D' : SurfaceCut Y)
    (hdisj : Disjoint D.curve D'.curve) :
    ∃ (S S₁ S₂ U : MarkedSurface) (p q a b : S.points) (a₁ b₁ : S₁.points) (p₂ q₂ : S₂.points)
      (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
      (d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier)))
      (d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier)))
      (c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier)))
      (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ U) (G₂ : S.Glueing a b d S₂)
      (G₂₁ : S₂.Glueing p₂ q₂ c₂ U) (k₁ : MarkedSurface.Morphism.MarkedDiffeo D.source S₁)
      (k₂ : MarkedSurface.Morphism.MarkedDiffeo D'.source S₂)
      (e : MarkedSurface.Morphism.MarkedDiffeo D.target U)
      (e' : MarkedSurface.Morphism.MarkedDiffeo D'.target U),
      G₁.collapse a₁ = a ∧ G₁.collapse b₁ = b ∧ G₂.collapse p₂ = p ∧ G₂.collapse q₂ = q ∧
      (∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
        G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y)) ∧
      MarkedSurface.Morphism.Isotopic (D.diffeo.trans e) (D'.diffeo.trans e') ∧
      D.glueing.IsGluedMorphism G₁₂ ⟨Quot.mk _ k₁, 0⟩ ⟨Quot.mk _ e, 0⟩ ∧
      D'.glueing.IsGluedMorphism G₂₁ ⟨Quot.mk _ k₂, 0⟩ ⟨Quot.mk _ e', 0⟩ := by
  classical
  set E : D'.target.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D.target.surface.carrier :=
    D'.diffeo.1.symm.trans D.diffeo.1 with hEdef
  have hE : MarkedSurface.Morphism.IsMarkedDiffeo D'.target D.target E :=
    D'.diffeo.2.symm.trans D.diffeo.2
  -- the two seams on one surface
  have hseams : Disjoint (range D.glueing.seam) (E '' range D'.glueing.seam) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨w, hw, rfl⟩ := hz'
    refine disjoint_left.1 hdisj ⟨_, hz, rfl⟩ ⟨w, hw, ?_⟩
    simp [hEdef]
  have hC'cp : IsCompact (E '' range D'.glueing.seam) :=
    D'.glueing.isClosed_range_seam.isCompact.image E.continuous
  obtain ⟨U₁, U₂, hU₁, hU₂, hsub₁, hsub₂, hU₁₂⟩ := SeparatedNhds.of_isCompact_isCompact
    D.glueing.isClosed_range_seam.isCompact hC'cp hseams
  set V : Set D.source.surface.carrier :=
    (D.glueing.collapse '' (E '' range D'.glueing.seam))ᶜ with hV
  have hVo : IsOpen V := ((hC'cp.image_of_continuousOn fun z hz =>
    (D.glueing.contMDiffAt_collapse (disjoint_right.1 hseams hz)).continuousAt
      |>.continuousWithinAt).isClosed).isOpen_compl
  have hVmem : ∀ x : D.source.surface.carrier,
      (x = D.fst ∨ x = D.snd) → x ∈ V := by
    rintro x hx ⟨z, hz, he⟩
    exact D.glueing.bijOn_collapse.mapsTo (disjoint_right.1 hseams hz) (by rw [he]; exact hx)
  obtain ⟨ψ, k, ε₁, h₁₂, hψ, hψi, hψU, hψsph, hkV, hk0, hk1, ⟨Dk, hDk, hDkr⟩,
    ⟨Dk', hDk', hDk'r⟩⟩ := exists_isCutAlong_of_glueing D.glueing hU₁ hsub₁ hVo
      (hVmem _ (Or.inl rfl)) (hVmem _ (Or.inr rfl)) (one_lt_two (α := ℝ))
  obtain ⟨φ', l, ε₂, h₂₁', hφ', hφ'i, hφ'U, hφ'sph, -, hl0, hl1, ⟨Dl, hDl, hDlr⟩,
    ⟨Dl', hDl', hDl'r⟩⟩ := exists_isCutAlong_of_glueing D'.glueing (hU₂.preimage E.continuous)
      (fun z hz => hsub₂ (mem_image_of_mem E hz)) isOpen_univ (mem_univ _) (mem_univ _)
      (one_lt_two (α := ℝ))
  set φ : E₂ → D.target.surface.carrier := E ∘ φ' with hφdef
  have h₂₁ := h₂₁'.comp_diffeomorph (M' := D.target.surface) E hE.symm.1
  set c₁₂ := D.glueing.collapse
  set c₂₁ := D'.glueing.collapse ∘ E.symm
  have hR : (1 : ℝ) < 2 := one_lt_two
  set Sh : Set E₂ := {x | (2 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < 2}
  have hφ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ Sh := fun x =>
    (hφ' x).comp (𝓡 2) D.target.surface.carrier (E.isLocalDiffeomorph _)
  have hφi : InjOn φ Sh := fun x hx y hy h => hφ'i hx hy (E.injective h)
  have hφsph : φ '' sphere 0 1 = E '' range D'.glueing.seam := by
    rw [← hφ'sph, ← image_comp]
  have hdisj' : Disjoint (φ '' Sh) (ψ '' Sh) := by
    refine (hU₁₂.mono ?_ ?_).symm
    · rintro _ ⟨x, hx, rfl⟩
      exact hψU hx
    · rintro _ ⟨x, hx, rfl⟩
      exact hφ'U hx
  have hsph : sphere (0 : E₂) 1 ⊆ Sh := sphere_subset_shell hR
  have hφψ : MapsTo φ Sh (ψ '' sphere 0 1)ᶜ := fun x hx h =>
    disjoint_left.1 hdisj' ⟨x, hx, rfl⟩ (image_mono hsph h)
  have hψφ : MapsTo ψ Sh (φ '' sphere 0 1)ᶜ := fun x hx h =>
    disjoint_left.1 hdisj' (image_mono hsph h) ⟨x, hx, rfl⟩
  obtain ⟨hφ₁, hφ₁i⟩ := h₁₂.shell_comp hφ hφi hφψ
  obtain ⟨hψ₂, hψ₂i⟩ := h₂₁.shell_comp hψ hψi hψφ
  obtain ⟨A, i, ε, c₁, h₁⟩ := exists_isCutAlong D.source.surface.orientation hR hφ₁ hφ₁i
  have hcC : ∀ {χ : E₂ → D.target.surface.carrier}, IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ χ Sh →
      ContinuousOn χ (sphere 0 1) := fun {χ} hχ x hx =>
    (hχ ⟨x, hsph hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hkoff : ∀ b, MapsTo (k b) (ball 0 2) ((c₁₂ ∘ φ) '' sphere 0 1)ᶜ := fun b x hx h => by
    rw [image_comp, hφsph] at h
    exact hkV b hx h
  obtain ⟨K, δ, h₂, hKW, hKl⟩ := exists_isCutAlong_square hR h₁₂ h₂₁ h₁ hdisj' hφi hψi
    (hcC hφ) (hcC hψ) hkoff
  -- the continuous collapses and the subgroups
  have hk₁₂ := h₁₂.continuous_pinch fun x hx => hψ ⟨x, hsph hx⟩
  have hk₂₁ := h₂₁.continuous_pinch fun x hx => hφ ⟨x, hsph hx⟩
  have hk₁ := h₁.continuous_pinch fun x hx => hφ₁ ⟨x, hsph hx⟩
  have hk₂ := h₂.continuous_pinch fun x hx => hψ₂ ⟨x, hsph hx⟩
  obtain ⟨L, hL⟩ := exists_isCupLagrangian A
  set L₁ := (L.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (i true 0) (i false 0)))).map
    (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk₁⟩)
  have hL₁ : D.source.surface.IsCupLagrangian L₁ :=
    h₁.isCupLagrangian_induced hR hφ₁ hφ₁i hk₁ hL
  set L₂ := (L.comap (singularCohomologyB.map ℤ ℤ 1
      (pinchMap (c₁ (k true 0)) (c₁ (k false 0))))).map
    (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk₂⟩)
  have hL₂ : D'.source.surface.IsCupLagrangian L₂ :=
    h₂.isCupLagrangian_induced hR hψ₂ hψ₂i hk₂ hL
  set LU := (L₁.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (k true 0) (k false 0)))).map
    (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk₁₂⟩)
  have hLU : D.target.surface.IsCupLagrangian LU :=
    h₁₂.isCupLagrangian_induced hR hψ hψi hk₁₂ hL₁
  have hdisjC : Disjoint (φ '' sphere 0 1) (ψ '' sphere 0 1) :=
    hdisj'.mono (image_mono hsph) (image_mono hsph)
  have hLUeq : LU = (L₂.comap (singularCohomologyB.map ℤ ℤ 1
      (pinchMap (l true 0) (l false 0)))).map (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk₂₁⟩) :=
    le_antisymm
      (induced_le_induced_of_square hR h₁₂ h₂₁ h₁ h₂ hφ hφi hψ hψi hφ₁ hφ₁i hψ₂ hψ₂i hdisjC
        hKW hk₁₂ hk₂₁ hk₁ hk₂ L)
      (induced_le_induced_of_square hR h₂₁ h₁₂ h₂ h₁ hψ hψi hφ hφi hψ₂ hψ₂i hφ₁ hφ₁i hdisjC.symm
        (fun y hy hy' => (hKW y hy' hy).symm) hk₂₁ hk₁₂ hk₂ hk₁ L)
  let S₁ : MarkedSurface := { D.source with lagrangian := L₁, isIntegralLagrangian := hL₁ }
  let S₂ : MarkedSurface := { D'.source with lagrangian := L₂, isIntegralLagrangian := hL₂ }
  let U : MarkedSurface := { D.target with lagrangian := LU, isIntegralLagrangian := hLU }
  have hrangeψ : range D.glueing.seam = ψ '' sphere 0 1 := hψsph.symm
  -- the glueing on the first side
  obtain ⟨G₁₂, hG₁₂c, hG₁₂r⟩ := h₁₂.exists_glueing_of (S := S₁) (S' := U) hR hψ hψi
    (p := D.fst) (q := D.snd) hk0 hk1 hDk hDkr hDk' hDk'r
    (fun y => by rw [← hrangeψ]; exact D.glueing.mem_points_iff y) D.glueing.ray_eq
    (by rw [← hk0, ← hk1]; exact hk₁₂)
    (induced_congr hk0 hk1 hk₁₂ _ L₁)
  -- the twice cut surface
  have hoff₁ : ∀ v ∈ sphere (0 : E₂) 1, (c₁₂ ∘ φ) v ∉ S₁.points := fun v hv hmem => by
    obtain ⟨z, hz, hz'⟩ : φ v ∈ E '' range D'.glueing.seam := hφsph ▸ mem_image_of_mem φ hv
    have hzD : φ v ∉ range D.glueing.seam := hrangeψ ▸ hφψ (hsph hv)
    have hzU : E z ∈ D.target.points := hz' ▸ (D.glueing.mem_points_iff _).2 ⟨hzD, hmem⟩
    exact ((D'.glueing.mem_points_iff z).1 ((hE.apply_mem_points_iff z).1 hzU)).1 hz
  obtain ⟨pts, ray, p, q, g₁, hp, hq, ⟨Di, hDi, hDir⟩, ⟨Di', hDi', hDi'r⟩, hglue⟩ :=
    h₁.exists_glueing S₁ hR hφ₁ hφ₁i hoff₁ hk₁
  obtain ⟨G₁, hG₁c, hG₁r⟩ := hglue L hL L₁ hL₁ rfl
  let S : MarkedSurface := ⟨A, pts, ray, L, hL⟩
  have hG₁c' : ∀ y, G₁.collapse y = c₁ y := fun y => congrFun hG₁c y
  have hfst₁ : (D.fst : D.source.surface.carrier) ∉ (c₁₂ ∘ φ) '' sphere 0 1 := by
    rw [← hk0]
    exact hkoff true (mem_ball_self h₁₂.radius_pos)
  have hsnd₁ : (D.snd : D.source.surface.carrier) ∉ (c₁₂ ∘ φ) '' sphere 0 1 := by
    rw [← hk1]
    exact hkoff false (mem_ball_self h₁₂.radius_pos)
  have hfmem : c₁ D.fst ∈ pts := hG₁c' D.fst ▸ ((G₁.mem_points_iff _).1 D.fst.2).2
  have hsmem : c₁ D.snd ∈ pts := hG₁c' D.snd ▸ ((G₁.mem_points_iff _).1 D.snd.2).2
  let a : S.points := ⟨c₁ D.fst, hfmem⟩
  let b : S.points := ⟨c₁ D.snd, hsmem⟩
  obtain ⟨D₁, hD₁, hD₁r⟩ := G₁.ray_eq D.fst a (hG₁c' _)
  obtain ⟨D₁', hD₁', hD₁'r⟩ := G₁.ray_eq D.snd b (hG₁c' _)
  have hc₁d : ∀ {x}, x ∉ (c₁₂ ∘ φ) '' sphere 0 1 → MDifferentiableAt (𝓡 2) (𝓡 2) c₁ x :=
    fun hx => (h₁.isLocalDiffeomorphAt_collapse _ hx).mdifferentiableAt (by simp)
  rw [hG₁c] at hD₁ hD₁'
  have h0 : (0 : E₂) ∈ ball (0 : E₂) 2 := mem_ball_self two_pos
  have hDp := mfderiv_comp_disc hk0
    ((h₁₂.isLocalDiffeomorphAt_disc true 0 h0).mdifferentiableAt (by simp)) (hc₁d hfst₁) hDk hD₁
  have hDq := mfderiv_comp_disc hk1
    ((h₁₂.isLocalDiffeomorphAt_disc false 0 h0).mdifferentiableAt (by simp)) (hc₁d hsnd₁) hDk' hD₁'
  have hmemU : ∀ z, z ∈ D.target.points ↔ E.symm z ∈ D'.target.points := fun z => by
    rw [← hE.apply_mem_points_iff (E.symm z), Diffeomorph.apply_symm_apply]
  have hrangeφ : ∀ z, z ∈ φ '' sphere 0 1 ↔ E.symm z ∈ range D'.glueing.seam := fun z => by
    rw [hφsph]
    exact ⟨fun ⟨w, hw, he⟩ => by rw [← he, Diffeomorph.symm_apply_apply]; exact hw,
      fun h => ⟨_, h, Diffeomorph.apply_symm_apply E z⟩⟩
  have hptsU : ∀ z, z ∈ D.target.points ↔ z ∉ φ '' sphere 0 1 ∧ c₂₁ z ∈ D'.source.points :=
    fun z => by rw [hmemU, hrangeφ]; exact D'.glueing.mem_points_iff _
  -- the glueing on the other side
  obtain ⟨G₂₁, hG₂₁c, hG₂₁r⟩ := h₂₁.exists_glueing_of (S := S₂) (S' := U) hR hφ hφi
    (p := D'.fst) (q := D'.snd) hl0 hl1 hDl hDlr hDl' hDl'r hptsU
    (fun y x hyx => by
      obtain ⟨z, hz⟩ : ∃ z : D'.target.points, E z = y :=
        ⟨⟨E.symm y, (hmemU _).1 y.2⟩, Diffeomorph.apply_symm_apply E _⟩
      obtain ⟨hmem, hr⟩ := hE.ray_eq z
      have hry : (D.target.ray y : Module.Ray ℝ E₂) = D.target.ray ⟨E z, hmem⟩ :=
        MarkedSurface.Morphism.ray_congr D.target hz.symm y.2 hmem
      have hzx : D'.glueing.collapse z = x := by
        rw [← hyx, ← hz]
        simp [c₂₁]
      obtain ⟨Dc, hDc, hDcr⟩ := D'.glueing.ray_eq z x hzx
      obtain ⟨-, T, hT, hTr⟩ := exists_rayMap_eq_of_eventuallyEq (f := E) (g := c₂₁) (z := x)
        (Y := D.target.surface) (Z := D'.source.surface) (r := D'.target.ray z) hz hzx
        (E.mdifferentiable (by simp) _)
        ((h₂₁.isLocalDiffeomorphAt_collapse _ ((hptsU y).1 y.2).1).mdifferentiableAt (by simp))
        (Eventually.of_forall fun w => by simp [c₂₁])
        (Df := (E.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv) (fun v => rfl) hDc
      refine ⟨T, hT, ?_⟩
      rw [← hDcr, ← hTr]
      exact congrArg (Module.Ray.map T) (hry.trans hr))
    (by rw [← hl0, ← hl1]; exact hk₂₁) (hLUeq.trans (induced_congr hl0 hl1 hk₂₁ _ L₂))
  -- the other order
  have hψc₂ : ∀ {z}, z ∉ φ '' sphere 0 1 →
      (c₂₁ z ∈ (c₂₁ ∘ ψ) '' sphere 0 1 ↔ z ∈ ψ '' sphere 0 1) := fun {z} hz => by
    refine ⟨fun ⟨x, hx, he⟩ => ⟨x, hx, h₂₁.bijOn_collapse.injOn (hψφ (hsph hx)) hz he⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact mem_image_of_mem _ hx
  have hclass : ∀ y ∉ (c₂₁ ∘ ψ) '' sphere 0 1, (∃ bl, y = l bl 0) ∨
      ∃ z, z ∉ φ '' sphere 0 1 ∧ z ∉ ψ '' sphere 0 1 ∧ c₂₁ z = y := fun y hy => by
    by_cases hc : ∃ bl, y = l bl 0
    · exact Or.inl hc
    · simp only [Bool.exists_bool, not_or] at hc
      obtain ⟨z, hz, rfl⟩ := h₂₁.bijOn_collapse.surjOn
        (show y ∈ ({l true 0, l false 0} : Set D'.source.surface.carrier)ᶜ by
          simp [hc.1, hc.2])
      exact Or.inr ⟨z, hz, fun h => hy ((hψc₂ hz).2 h), rfl⟩
  have hlpts : ∀ bl, l bl 0 ∈ D'.source.points ∧ l bl 0 ∉ (c₂₁ ∘ ψ) '' sphere 0 1 ∧
      K (l bl 0) ∈ pts := fun bl => by
    refine ⟨?_, ?_, ?_⟩
    · cases bl
      exacts [hl1 ▸ D'.snd.2, hl0 ▸ D'.fst.2]
    · rintro ⟨x, hx, he⟩
      refine h₂₁.bijOn_collapse.mapsTo (hψφ (hsph hx)) ?_
      rw [show c₂₁ (ψ x) = l bl 0 from he]
      cases bl <;> simp
    · rw [(hKl bl).1]
      cases bl
      exacts [hq ▸ q.2, hp ▸ p.2]
  have hpts₂ : ∀ y, y ∈ S₂.points ↔ y ∉ (c₂₁ ∘ ψ) '' sphere 0 1 ∧ K y ∈ S.points := by
    intro y
    refine ⟨fun hy => ?_, fun ⟨hy, hKy⟩ => ?_⟩
    · by_cases hc : ∃ bl, y = l bl 0
      · obtain ⟨bl, rfl⟩ := hc
        exact (hlpts bl).2
      · simp only [Bool.exists_bool, not_or] at hc
        obtain ⟨z, hz, rfl⟩ := h₂₁.bijOn_collapse.surjOn
          (show y ∈ ({l true 0, l false 0} : Set D'.source.surface.carrier)ᶜ by simp [hc.1, hc.2])
        have hzU : z ∈ D.target.points := (hptsU z).2 ⟨hz, hy⟩
        obtain ⟨hzD, hzS⟩ := (D.glueing.mem_points_iff z).1 hzU
        rw [hrangeψ] at hzD
        refine ⟨fun h => hzD ((hψc₂ hz).1 h), ?_⟩
        rw [hKW z hz hzD, ← hG₁c']
        exact ((G₁.mem_points_iff (c₁₂ z)).1 hzS).2
    · rcases hclass y hy with ⟨bl, rfl⟩ | ⟨z, hz, hz', rfl⟩
      · exact (hlpts bl).1
      · rw [hKW z hz hz', ← hG₁c'] at hKy
        have hz₁ : c₁₂ z ∉ range G₁.seam := by
          rw [hG₁r]
          rintro ⟨x, hx, he⟩
          exact hz ⟨x, hx, h₁₂.bijOn_collapse.injOn (hφψ (hsph hx)) hz' he⟩
        have hzS := (G₁.mem_points_iff (c₁₂ z)).2 ⟨hz₁, hKy⟩
        exact ((hptsU z).1 ((D.glueing.mem_points_iff z).2 ⟨hrangeψ ▸ hz', hzS⟩)).2
  have hray₂ : ∀ (y : S₂.points) (x : S.points), K y = x →
      ∃ T : TangentSpace (𝓡 2) (y : S₂.surface.carrier) ≃ₗ[ℝ]
          TangentSpace (𝓡 2) (x : S.surface.carrier),
        (∀ v, T v = mfderiv (𝓡 2) (𝓡 2) K y v) ∧ Module.Ray.map T (S₂.ray y) = S.ray x := by
    intro y x hyx
    have hKd : MDifferentiableAt (𝓡 2) (𝓡 2) K y :=
      (h₂.isLocalDiffeomorphAt_collapse _ ((hpts₂ y).1 y.2).1).mdifferentiableAt (by simp)
    rcases hclass y ((hpts₂ y).1 y.2).1 with ⟨bl, hbl⟩ | ⟨z, hz, hz', hzy⟩
    · cases bl
      · obtain rfl : y = D'.snd := Subtype.ext (hbl.trans hl1)
        have hx : x = q := Subtype.ext ((hyx.symm.trans ((congrArg K hl1.symm).trans
          (hKl false).1)).trans hq.symm)
        subst hx
        obtain ⟨-, T, hT, hTr⟩ := exists_rayMap_eq_of_eventuallyEq (Y := D'.source.surface)
          (Z := A) (f := l false) (g := K) (h := i false) (z := (x : A.carrier))
          (r := planeRay 0) hl1 hq.symm
          ((h₂₁.isLocalDiffeomorphAt_disc false 0 h0).mdifferentiableAt (by simp)) hKd
          (hKl false).2 hDl' hDi'
        exact ⟨T, hT, ((congrArg (Module.Ray.map T) hDl'r.symm).trans hTr).trans hDi'r⟩
      · obtain rfl : y = D'.fst := Subtype.ext (hbl.trans hl0)
        have hx : x = p := Subtype.ext ((hyx.symm.trans ((congrArg K hl0.symm).trans
          (hKl true).1)).trans hp.symm)
        subst hx
        obtain ⟨-, T, hT, hTr⟩ := exists_rayMap_eq_of_eventuallyEq (Y := D'.source.surface)
          (Z := A) (f := l true) (g := K) (h := i true) (z := (x : A.carrier))
          (r := planeRay 0) hl0 hp.symm
          ((h₂₁.isLocalDiffeomorphAt_disc true 0 h0).mdifferentiableAt (by simp)) hKd
          (hKl true).2 hDl hDi
        exact ⟨T, hT, ((congrArg (Module.Ray.map T) hDlr.symm).trans hTr).trans hDir⟩
    · have hzU : z ∈ D.target.points := (hptsU z).2 ⟨hz, hzy ▸ y.2⟩
      obtain ⟨hzD, hzS⟩ := (D.glueing.mem_points_iff z).1 hzU
      obtain ⟨D₁₂, hD₁₂, hD₁₂r⟩ := G₁₂.ray_eq ⟨z, hzU⟩ ⟨c₁₂ z, hzS⟩ (congrFun hG₁₂c z)
      obtain ⟨D₂₁, hD₂₁, hD₂₁r⟩ := G₂₁.ray_eq ⟨z, hzU⟩ y ((congrFun hG₂₁c z).trans hzy)
      have hcx : c₁ (c₁₂ z) = x := by rw [← hKW z hz hz', hzy, hyx]
      obtain ⟨D₁x, hD₁x, hD₁xr⟩ := G₁.ray_eq ⟨c₁₂ z, hzS⟩ x ((hG₁c' _).trans hcx)
      rw [hG₁₂c] at hD₁₂
      rw [hG₂₁c] at hD₂₁
      rw [hG₁c] at hD₁x
      have hev : (fun w => K (c₂₁ w)) =ᶠ[𝓝 z] c₁ ∘ c₁₂ := by
        filter_upwards [(((isCompact_sphere (0 : E₂) 1).image_of_continuousOn (hcC hφ)).union
          ((isCompact_sphere _ _).image_of_continuousOn (hcC hψ))).isClosed.isOpen_compl.mem_nhds
          (show z ∈ (φ '' sphere 0 1 ∪ ψ '' sphere 0 1)ᶜ from fun h => h.elim hz hz')] with w hw
        exact hKW w (fun h => hw (Or.inl h)) fun h => hw (Or.inr h)
      obtain ⟨-, T, hT, hTr⟩ := exists_rayMap_eq_of_eventuallyEq (X := D.target.surface.carrier)
        (Y := D'.source.surface) (Z := A) (f := c₂₁) (g := K) (z := (x : A.carrier))
        (r := D.target.ray ⟨z, hzU⟩) hzy hcx
        ((h₂₁.isLocalDiffeomorphAt_collapse _ hz).mdifferentiableAt (by simp)) hKd hev hD₂₁
        (Dh := D₁₂.trans D₁x) (fun v => by
          refine (hD₁x (D₁₂ v)).trans ?_
          rw [hD₁₂]
          exact (mfderiv_comp_apply (x := z)
            (hc₁d (hG₁r ▸ ((G₁.mem_points_iff _).1 hzS).1))
            ((h₁₂.isLocalDiffeomorphAt_collapse _ hz').mdifferentiableAt (by simp)) v).symm)
      refine ⟨T, hT, ?_⟩
      rw [← hD₂₁r, ← hD₁xr, ← hD₁₂r]
      exact hTr.trans (rayMap_trans _ _ _)
  have hk₂' : Continuous fun y => pinchMap (a : S.surface.carrier) b (K y) := by
    show Continuous fun y => pinchMap (c₁ D.fst) (c₁ D.snd) (K y)
    rw [← hk0, ← hk1]
    exact hk₂
  obtain ⟨G₂, hG₂c, hG₂r⟩ := h₂.exists_glueing_of (S := S) (S' := S₂) hR hψ₂ hψ₂i
    (p := a) (q := b) (congrArg c₁ hk0) (congrArg c₁ hk1) hDp
    (by rw [rayMap_trans, hDkr]; exact hD₁r) hDq (by rw [rayMap_trans, hDk'r]; exact hD₁'r)
    hpts₂ hray₂ hk₂' (induced_congr (congrArg c₁ hk0) (congrArg c₁ hk1) hk₂ _ L)
  -- the diffeomorphisms
  let k₁ : MarkedSurface.Morphism.MarkedDiffeo D.source S₁ :=
    ⟨_, MarkedSurface.Morphism.isMarkedDiffeo_refl D.source⟩
  let k₂ : MarkedSurface.Morphism.MarkedDiffeo D'.source S₂ :=
    ⟨_, MarkedSurface.Morphism.isMarkedDiffeo_refl D'.source⟩
  let e : MarkedSurface.Morphism.MarkedDiffeo D.target U :=
    ⟨_, MarkedSurface.Morphism.isMarkedDiffeo_refl D.target⟩
  let e' : MarkedSurface.Morphism.MarkedDiffeo D'.target U := ⟨E, hE⟩
  refine ⟨S, S₁, S₂, U, p, q, a, b, D.fst, D.snd, D'.fst, D'.snd, g₁, _, _, _, G₁, G₁₂, G₂, G₂₁,
    k₁, k₂, e, e', hG₁c' _, hG₁c' _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hG₂c]
    exact ((congrArg K hl0.symm).trans (hKl true).1).trans hp.symm
  · rw [hG₂c]
    exact ((congrArg K hl1.symm).trans (hKl false).1).trans hq.symm
  · intro y hy hy'
    rw [hG₁₂r] at hy
    rw [hG₁r, hG₁₂c] at hy'
    have hyφ : y ∉ φ '' sphere 0 1 := fun ⟨x, hx, he⟩ => hy' ⟨x, hx, congrArg c₁₂ he⟩
    rw [hG₁c', hG₁₂c, hG₂c, hG₂₁c]
    exact (hKW y hyφ hy).symm
  · have heq : D.diffeo.trans e = D'.diffeo.trans e' :=
      Subtype.ext (Diffeomorph.ext fun x => by
        show D.diffeo.1 x = D.diffeo.1 (D'.diffeo.1.symm (D'.diffeo.1 x))
        rw [Diffeomorph.symm_apply_apply])
    rw [heq]
    exact MarkedSurface.Morphism.Isotopic.refl _
  · exact ⟨rfl, k₁, e, rfl, rfl, rfl, rfl, fun y _ => congrFun hG₁₂c y⟩
  · refine ⟨rfl, k₂, e', rfl, rfl, rfl, rfl, fun y _ => ?_⟩
    rw [hG₂₁c]
    exact congrArg D'.glueing.collapse (Diffeomorph.symm_apply_apply E y)

end FarTopology.ConformalBlocks

end
