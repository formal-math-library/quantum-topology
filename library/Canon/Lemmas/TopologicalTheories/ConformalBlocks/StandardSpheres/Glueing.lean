/-
Two standard spheres glued at a point of each are a standard sphere.
-/
import Canon.Bordism.MarkedGlueing
import Canon.Bordism.MarkedMorphismComp
import Canon.Bordism.MarkedSurfaceUnion
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Collapse
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Homogeneity
import Canon.Lemmas.LinearAlgebra.PlaneMatrixEquiv

/-!
# Two spheres glued at a point of each are a sphere

For two marked spheres, a point of each and any glueing map at the two points, the glued surface
is a standard sphere, whatever numbering of the other marked points is asked.

## Main results

* `FarTopology.ConformalBlocks.StandardSpheres.exists_glueing_standardSphere`: any two marked
  spheres, any numbering.
* `FarTopology.ConformalBlocks.StandardSpheres.exists_glueing_standardSphere_concat`: two
  standard spheres, the numberings concatenated in cyclic order from the glued points.
-/

open scoped Manifold ContDiff Topology
open Manifold Set BordismB BordismB.SphereTorus BordismB.MarkedSurface AlgebraicTopology

noncomputable section

namespace FarTopology.ConformalBlocks.StandardSpheres

/-- An orientation-preserving differential of a map of the sphere carries the standard
orientation at a point to that at the image point. -/
theorem map_orientation_of_preservesAt {f : Sphere2 → Sphere2} {x y : Sphere2}
    (h : (sphereOrientation 2).PreservesAt (sphereOrientation 2) f x) (hy : f x = y)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) f x v) :
    Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
      ((sphereOrientation 2).toFun x) = (sphereOrientation 2).toFun y := by
  subst hy
  obtain ⟨A', hA', ho⟩ := h
  obtain rfl : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  exact (Orientation.reindex_finCongr_self rfl _).symm.trans ho

/-- Transport of orientations along a composite of two automorphisms of the plane. -/
theorem map_trans_apply (A B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    Orientation.map _ (A.trans B) o = Orientation.map _ B (Orientation.map _ A o) := by
  simpa only [Orientation.reindex_finCongr_self] using
    Orientation.PreservesAt.reindex_map_trans A B rfl rfl rfl o

/-- Glueing data are carried along a diffeomorphism of marked surfaces from the glued surface,
when the Lagrangian subgroup of the image surface is the induced one. -/
theorem exists_glueing_of_markedDiffeo_of_eq {S S' S'' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (f : Morphism.MarkedDiffeo S' S'')
    (hL : ∀ K : C(S''.surface.carrier, Pinch (p : S.surface.carrier) q),
      (∀ z, K z = pinchMap (p : S.surface.carrier) q (G.collapse (f.1.symm z))) →
      S''.lagrangian = (S.lagrangian.comap (singularCohomologyB.map ℤ ℤ 1
        (pinchMap (p : S.surface.carrier) q))).map (singularCohomologyB.map ℤ ℤ 1 K)) :
    ∃ G' : S.Glueing p q c S'', ∀ y, G'.collapse (f.1 y) = G.collapse y := by
  have hinv : ∀ y, f.1.symm (f.1 y) = y := f.1.symm_apply_apply
  have hrange : ∀ z, z ∈ range (f.1 ∘ G.seam) ↔ f.1.symm z ∈ range G.seam := fun z => by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, (hinv _).symm⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, (congrArg f.1 hu).trans (f.1.apply_symm_apply z)⟩
  have hmem : ∀ z, z ∈ S''.points ↔ f.1.symm z ∈ S'.points := fun z => by
    rw [← f.2.apply_mem_points_iff, f.1.apply_symm_apply]
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hc, hΨ, hΨ0, hpos, hneg⟩ :=
    G.exists_polar
  have hsymm := f.1.symm.contMDiff
  refine ⟨{
    isGlueingMap := G.isGlueingMap
    seam := f.1 ∘ G.seam
    collapse := G.collapse ∘ f.1.symm
    injective_seam := f.1.injective.comp G.injective_seam
    collapse_seam := fun u => (congrArg G.collapse (hinv _)).trans (G.collapse_seam u)
    bijOn_collapse := ⟨fun z hz => G.bijOn_collapse.mapsTo fun h => hz ((hrange z).2 h),
      fun z hz w hw h => f.1.symm.injective (G.bijOn_collapse.injOn
        (fun h' => hz ((hrange z).2 h')) (fun h' => hw ((hrange w).2 h')) h),
      fun x hx => by
        obtain ⟨y, hy, rfl⟩ := G.bijOn_collapse.surjOn hx
        exact ⟨f.1 y, fun h => hy (by simpa [hinv] using (hrange _).1 h),
          congrArg G.collapse (hinv y)⟩⟩
    contMDiffOn_collapse := G.contMDiffOn_collapse.comp hsymm.contMDiffOn
      fun z hz h => hz ((hrange z).2 h)
    preservesAt_collapse := fun z hz =>
      (G.preservesAt_collapse _ fun h => hz ((hrange z).2 h)).comp
        (f.2.1.diffeomorph_symm z)
        (((G.contMDiffOn_collapse.contMDiffAt (G.isClosed_range_seam.isOpen_compl.mem_nhds
          fun h => hz ((hrange z).2 h)))).mdifferentiableAt (by simp))
        ((hsymm z).mdifferentiableAt (by simp))
    exists_polar := ⟨P, Q, A, B, f.1 ∘ Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hc,
      fun θ => (hΨ θ).comp (𝓡 2) S''.surface.carrier (f.1.isLocalDiffeomorph _),
      fun θ => congrArg f.1 (hΨ0 θ),
      fun r θ h1 h2 => (congrArg G.collapse (hinv _)).trans (hpos r θ h1 h2),
      fun r θ h1 h2 => (congrArg G.collapse (hinv _)).trans (hneg r θ h1 h2)⟩
    continuous_pinch := G.continuous_pinch.comp f.1.symm.continuous
    mem_points_iff := fun z => by
      rw [hmem, G.mem_points_iff]
      exact and_congr_left' (not_congr (hrange z).symm)
    ray_eq := fun y x hyx => by
      obtain ⟨hy', hray⟩ := f.2.symm.ray_eq y
      obtain ⟨D, hD, hDr⟩ := G.ray_eq ⟨f.1.symm y, hy'⟩ x hyx
      have hns : f.1.symm y ∉ range G.seam := ((G.mem_points_iff _).1 hy').1
      let A₀ := (f.1.symm.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero y).toLinearEquiv
      refine ⟨A₀.trans D, fun v => ?_, ?_⟩
      · rw [LinearEquiv.trans_apply, hD]
        exact (mfderiv_comp_apply (x := (y : S''.surface.carrier))
          ((G.contMDiffOn_collapse.contMDiffAt
            (G.isClosed_range_seam.isOpen_compl.mem_nhds hns)).mdifferentiableAt (by simp))
          (f.1.symm.mdifferentiable Morphism.infty_ne_zero y) v).symm
      · rw [← hDr, hray]
        induction S''.ray y using Module.Ray.ind with
        | h v hv => simp only [Module.Ray.map_apply]; rfl
    lagrangian_eq := hL _ fun _ => rfl }, fun y => congrArg G.collapse (hinv y)⟩

/-- Glueing data are carried along a diffeomorphism of marked surfaces onto a surface with
vanishing first cohomology. -/
theorem exists_glueing_of_markedDiffeo {S S' S'' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (f : Morphism.MarkedDiffeo S' S'')
    [Subsingleton (singularCohomologyB ℤ S''.surface.carrier ℤ 1)] :
    ∃ G' : S.Glueing p q c S'', ∀ y, G'.collapse (f.1 y) = G.collapse y :=
  exists_glueing_of_markedDiffeo_of_eq G f fun K _ => by
    ext b
    rw [Subsingleton.elim b 0]
    simp

/-- Glueing data are carried along a diffeomorphism of marked surfaces from the glued surface
which carries its Lagrangian subgroup over. -/
theorem exists_glueing_of_markedDiffeo_of_push {S S' S'' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (f : Morphism.MarkedDiffeo S' S'')
    (hf : Morphism.push (Quot.mk _ f) S'.lagrangian = S''.lagrangian) :
    ∃ G' : S.Glueing p q c S'', ∀ y, G'.collapse (f.1 y) = G.collapse y := by
  refine exists_glueing_of_markedDiffeo_of_eq G f fun K hK => ?_
  let i : C(S'.surface.carrier, S''.surface.carrier) := ⟨f.1, f.1.continuous⟩
  let j : C(S''.surface.carrier, S'.surface.carrier) := ⟨f.1.symm, f.1.symm.continuous⟩
  have hi : Function.Injective (singularCohomologyB.map ℤ ℤ 1 i) := fun a b h => by
    have h' := congrArg (singularCohomologyB.map ℤ ℤ 1 j) h
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show i.comp j = ContinuousMap.id _ from ContinuousMap.ext f.1.apply_symm_apply,
      singularCohomologyB.map_id] at h'
  rw [← hf]
  refine Eq.trans ?_ (Submodule.comap_map_eq_of_injective hi _)
  show S'.lagrangian.comap (singularCohomologyB.map ℤ ℤ 1 i) = _
  rw [G.lagrangian_eq, ← Submodule.map_comp, ← singularCohomologyB.map_comp]
  refine congrArg (fun k => Submodule.comap _ (Submodule.map (singularCohomologyB.map ℤ ℤ 1 k) _))
    (ContinuousMap.ext fun y => ?_)
  show _ = K (f.1 y)
  rw [hK, f.1.symm_apply_apply]
  rfl

variable (P₁ P₂ : Finset (ClosedOrientedManifold.sphere 2).carrier)
  (r₁ : ∀ p : P₁, Module.RaySpace
    (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier)))
  (r₂ : ∀ p : P₂, Module.RaySpace
    (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier)))
  (a : P₁) (b : P₂)

/-- The two marked spheres together. -/
abbrev pair : MarkedSurface :=
  (markedSphere P₁ r₁).union (markedSphere P₂ r₂)

/-- The point of the first sphere at which the two are glued. -/
abbrev firstPoint : (pair P₁ P₂ r₁ r₂).points :=
  sumInl (markedSphere P₁ r₁) (markedSphere P₂ r₂) a

/-- The point of the second sphere at which the two are glued. -/
abbrev secondPoint : (pair P₁ P₂ r₁ r₂).points :=
  sumInr (markedSphere P₁ r₁) (markedSphere P₂ r₂) b

/-- The points at the two glued points are different. -/
theorem firstPoint_ne_secondPoint :
    firstPoint P₁ P₂ r₁ r₂ a ≠ secondPoint P₁ P₂ r₁ r₂ b :=
  fun h => Sum.inl_ne_inr (congrArg Subtype.val h)

/-- **Two marked spheres glued at a point of each are a marked sphere**, for every glueing
map. -/
theorem exists_glueing_markedSphere
    (c : Module.RaySpace (TangentSpace (𝓡 2)
        (firstPoint P₁ P₂ r₁ r₂ a : (pair P₁ P₂ r₁ r₂).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (secondPoint P₁ P₂ r₁ r₂ b : (pair P₁ P₂ r₁ r₂).surface.carrier)))
    (hc : (pair P₁ P₂ r₁ r₂).IsGlueingMap (firstPoint P₁ P₂ r₁ r₂ a)
      (secondPoint P₁ P₂ r₁ r₂ b) c) :
    ∃ (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
      (r : ∀ p : P, Module.RaySpace
        (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier))),
      Nonempty ((pair P₁ P₂ r₁ r₂).Glueing (firstPoint P₁ P₂ r₁ r₂ a)
        (secondPoint P₁ P₂ r₁ r₂ b) c (markedSphere P r)) := by
  classical
  have : PreconnectedSpace Sphere2 := isPreconnected_iff_preconnectedSpace.1
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0
      zero_le_one).isPreconnected
  obtain ⟨-, L₀, hcL, hLo, -⟩ := id hc
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := L₀
  let a' : Sphere2 := (a : (ClosedOrientedManifold.sphere 2).carrier)
  let b' : Sphere2 := (b : (ClosedOrientedManifold.sphere 2).carrier)
  obtain ⟨φ₁, hφ₁, hφ₁o, -⟩ := exists_diffeomorph_forall_apply_eq (I := 𝓡 2) (M := Sphere2)
    (by simp) (fun z => BoundarylessManifold.isInteriorPoint) (ι := Unit) (x := fun _ => north)
    (y := fun _ => a') (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
  obtain ⟨φ₀, hφ₀, hφ₀o, -⟩ := exists_diffeomorph_forall_apply_eq (I := 𝓡 2) (M := Sphere2)
    (by simp) (fun z => BoundarylessManifold.isInteriorPoint) (ι := Unit) (x := fun _ => south)
    (y := fun _ => b') (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
  let d₁ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (φ₁.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero north).toLinearEquiv
  let d₀ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (φ₀.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero south).toLinearEquiv
  let A := northFrame.trans d₁
  let B₀ := southFrame.trans d₀
  let B := (planeReflection.trans A).trans L
  let oe : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (Orientation.euclidean 2).toFun 0
  let oa : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (sphereOrientation 2).toFun a'
  let ob : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (sphereOrientation 2).toFun b'
  have hLo' : Orientation.map _ L oa = -ob := hLo
  have hAo : Orientation.map _ A oe = oa :=
    (map_trans_apply _ _ _).trans ((congrArg (Orientation.map _ d₁) map_northFrame).trans
      (map_orientation_of_preservesAt (hφ₁o _ north) (hφ₁ ()) d₁ fun v => rfl))
  have hB₀o : Orientation.map _ B₀ oe = ob :=
    (map_trans_apply _ _ _).trans ((congrArg (Orientation.map _ d₀) map_southFrame).trans
      (map_orientation_of_preservesAt (hφ₀o _ south) (hφ₀ ()) d₀ fun v => rfl))
  have hBo : Orientation.map _ B oe = ob := by
    have hR : Orientation.map _ planeReflection oe = -oe :=
      (LinearEquiv.orientationMap_ofPlaneMatrix_eq_neg_iff 1 0 0 (-1) (by norm_num) oe).2
        (by norm_num)
    rw [map_trans_apply, map_trans_apply, hR, Orientation.map_neg, hAo, Orientation.map_neg,
      hLo']
    exact neg_neg ob
  let K := B₀.symm.trans B
  have hK : 0 < LinearMap.det (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    refine (Orientation.map_eq_iff_det_pos ob K (by simp)).1 ?_
    conv_lhs => rw [← hB₀o, ← map_trans_apply]
    rw [show B₀.trans K = B from LinearEquiv.ext fun v => by simp [K], hBo]
  obtain ⟨g, hgo, -, hgb, hgd⟩ := exists_diffeomorph_mfderiv_eq_map (M := Sphere2) isOpen_univ
    (mem_univ b') (LinearMap.toContinuousLinearMap K.toLinearMap) hK
  let φ₂ := φ₀.trans g
  have hφ₂o : (sphereOrientation 2).Preserves (sphereOrientation 2) φ₂ :=
    (hgo _).comp (hφ₀o _) (g.contMDiff.mdifferentiable (by simp))
      (φ₀.contMDiff.mdifferentiable (by simp))
  have hφ₂ : φ₂ south = b' := (congrArg g (hφ₀ ())).trans hgb
  have hφ₂d : ∀ v : EuclideanSpace ℝ (Fin 2),
      (mfderiv (𝓡 2) (𝓡 2) φ₂ south (southFrame v) : EuclideanSpace ℝ (Fin 2)) = B v := fun v => by
    have h := mfderiv_comp_apply south (g.contMDiff.mdifferentiable (by simp) (φ₀ south))
      (φ₀.contMDiff.mdifferentiable (by simp) south) (southFrame v)
    rw [hφ₀ ()] at h
    refine h.trans ((hgd _).trans ?_)
    show K (B₀ v) = B v
    simp [K]
  let S := pair P₁ P₂ r₁ r₂
  let ψ : (Sphere2 ⊕ Sphere2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Sphere2 ⊕ Sphere2) :=
    ClosedOrientedManifold.sumCongr (M := ClosedOrientedManifold.sphere 2)
      (M' := ClosedOrientedManifold.sphere 2) (N := ClosedOrientedManifold.sphere 2)
      (N' := ClosedOrientedManifold.sphere 2) φ₁ φ₂
  let cS : Sphere2 → S.surface.carrier := fun x => ψ (collapse x)
  have hψN : ψ (Sum.inl north) = (Sum.inl a' : Sphere2 ⊕ Sphere2) := congrArg Sum.inl (hφ₁ ())
  have hψS : ψ (Sum.inr south) = (Sum.inr b' : Sphere2 ⊕ Sphere2) := congrArg Sum.inr hφ₂
  have hψo : ((sphereOrientation 2).sum (sphereOrientation 2)).Preserves
      ((sphereOrientation 2).sum (sphereOrientation 2)) ψ :=
    Orientation.Preserves.sumMap (hφ₁o _) hφ₂o
  have hbij : BijOn cS (range (seamAt A))ᶜ
      {(firstPoint P₁ P₂ r₁ r₂ a : S.surface.carrier), ↑(secondPoint P₁ P₂ r₁ r₂ b)}ᶜ := by
    rw [range_seamAt]
    have hψb : BijOn ψ {Sum.inl north, Sum.inr south}ᶜ {Sum.inl a', Sum.inr b'}ᶜ := by
      refine ⟨fun z hz h => hz ?_, ψ.injective.injOn, fun z hz => ?_⟩
      · rcases h with h | h
        · exact Or.inl (ψ.injective (h.trans hψN.symm))
        · exact Or.inr (ψ.injective (h.trans hψS.symm))
      · refine ⟨ψ.symm z, fun h => hz ?_, ψ.apply_symm_apply z⟩
        rcases h with h | h
        · exact Or.inl ((ψ.apply_symm_apply z).symm.trans ((congrArg ψ h).trans hψN))
        · exact Or.inr ((ψ.apply_symm_apply z).symm.trans ((congrArg ψ h).trans hψS))
    exact hψb.comp bijOn_collapse
  have hfin : {y : (ClosedOrientedManifold.sphere 2).carrier | y ∉ range (seamAt A) ∧
      cS y ∈ S.points}.Finite :=
    Set.Finite.of_finite_image
      (S.points.finite_toSet.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2))
      (hbij.injOn.mono fun y hy => hy.1)
  have hsm : ∀ {y : Sphere2}, y ∉ range (seamAt A) → ContMDiffAt (𝓡 2) (𝓡 2) ∞ cS y := fun hy => by
    rw [range_seamAt] at hy
    exact (ψ.contMDiff _).comp _ (contMDiffAt_collapse hy)
  have hor : ∀ {y : Sphere2}, y ∉ range (seamAt A) →
      (sphereOrientation 2).PreservesAt ((sphereOrientation 2).sum (sphereOrientation 2))
        cS y := fun hy => by
    rw [range_seamAt] at hy
    exact (hψo _).comp (preservesAt_collapse hy) ((ψ.contMDiff _).mdifferentiableAt (by simp))
      ((contMDiffAt_collapse hy).mdifferentiableAt (by simp))
  have hD' : ∀ y : hfin.toFinset, ∃ D : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) (M := Sphere2) cS y.1 v := fun y => by
    obtain ⟨D, hD, -⟩ := hor (y := y.1) ((hfin.mem_toFinset.1 y.2).1)
    exact ⟨D, hD⟩
  choose D hD using hD'
  let r : ∀ y : hfin.toFinset, Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun y =>
    Module.Ray.map (D y).symm (S.ray ⟨cS y.1, (hfin.mem_toFinset.1 y.2).2⟩)
  refine ⟨hfin.toFinset, r, ⟨{
    isGlueingMap := hc
    seam := seamAt A
    collapse := cS
    injective_seam := injective_seamAt A
    collapse_seam := fun u => ?_
    bijOn_collapse := hbij
    contMDiffOn_collapse := fun y hy => (hsm hy).contMDiffWithinAt
    preservesAt_collapse := fun y hy => hor hy
    exists_polar := ?_
    continuous_pinch := ?_
    mem_points_iff := fun y => hfin.mem_toFinset
    ray_eq := fun y x hyx => ⟨D y, hD y, ?_⟩
    lagrangian_eq := ?_ }⟩⟩
  · exact (congrArg ψ (collapse_of_height_eq_zero
      ((range_seamAt A).le (mem_range_self u)))).trans hψN
  · refine ⟨fun w => ψ (Sum.inl (northChart w)), fun w => ψ (Sum.inr (southChart w)), A, B,
      seamPolar, 1, one_pos, (ψ.contMDiff.comp (ContMDiff.inl.comp contMDiff_northChart)),
      (congrArg (fun z => ψ (Sum.inl z)) northChart_zero).trans hψN, fun v => ?_,
      (ψ.contMDiff.comp (ContMDiff.inr.comp contMDiff_southChart)),
      (congrArg (fun z => ψ (Sum.inr z)) southChart_zero).trans hψS, fun v => ?_, fun θ => ?_,
      fun θ => isLocalDiffeomorphAt_seamPolar θ, fun θ => (seamAt_map A θ).symm,
      fun ρ θ hρ _ => congrArg ψ (collapse_seamPolar_of_pos hρ θ),
      fun ρ θ _ hρ => congrArg ψ (collapse_seamPolar_of_neg hρ θ)⟩
    · have h1 := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2))
        (φ₁.contMDiff.mdifferentiable (by simp) (northChart 0))
        (contMDiff_northChart.mdifferentiableAt (by simp)) v
      rw [northChart_zero] at h1
      refine Eq.trans ?_ ((congrFun (congrArg DFunLike.coe
        (mfderiv_inl_comp (M' := Sphere2) (φ₁ ∘ northChart) 0)) v).symm)
      refine Eq.trans ?_ h1.symm
      show d₁ (northFrame v) = _
      rw [northFrame_apply]
      rfl
    · have h1 := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2))
        (φ₂.contMDiff.mdifferentiable (by simp) (southChart 0))
        (contMDiff_southChart.mdifferentiableAt (by simp)) v
      rw [southChart_zero] at h1
      refine Eq.trans ?_ ((congrFun (congrArg DFunLike.coe
        (mfderiv_inr_comp (M := Sphere2) (φ₂ ∘ southChart) 0)) v).symm)
      refine Eq.trans ?_ h1.symm
      exact (hφ₂d v).symm.trans (congrArg _ (southFrame_apply v))
    · rw [hcL, ← rayMap_planeRay_of_reflection planeReflection planeReflection_apply θ]
      obtain ⟨v, hv, hθ⟩ : ∃ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
          planeRay θ = rayOfNeZero ℝ v hv := ⟨_, _, rfl⟩
      rw [hθ]
      show Module.Ray.map L (Module.Ray.map A (rayOfNeZero ℝ v hv)) =
        Module.Ray.map B (Module.Ray.map planeReflection (rayOfNeZero ℝ v hv))
      simp only [Module.Ray.map_apply]
      congr 1
      show L (A v) = L (A (planeReflection (planeReflection v)))
      refine congrArg (fun w => L (A w)) ?_
      ext i
      fin_cases i <;> simp [planeReflection_apply]
  · refine continuous_comp_collapse (h := fun z => pinchMap
      (firstPoint P₁ P₂ r₁ r₂ a : S.surface.carrier) (secondPoint P₁ P₂ r₁ r₂ b) (ψ z))
      ((map_continuous (pinchMap _ _)).comp ψ.continuous) ?_
    show pinchMap _ _ (ψ (Sum.inl north)) = pinchMap _ _ (ψ (Sum.inr south))
    rw [hψN, hψS]
    exact pinchMap_left_eq_right _ _
  · obtain ⟨x, hx⟩ := x
    obtain rfl : cS y.1 = x := hyx
    exact (Module.Ray.map (D y)).apply_symm_apply _
  · have : Subsingleton (singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1) :=
      subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
    ext z
    rw [Subsingleton.elim (α := singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1)
      z 0]
    exact iff_of_true (zero_mem _) (zero_mem _)

/-- **Two marked spheres glued at a point of each are a standard sphere**, for every glueing map
and every numbering of the other marked points. -/
theorem exists_glueing_standardSphere
    (c : Module.RaySpace (TangentSpace (𝓡 2)
        (firstPoint P₁ P₂ r₁ r₂ a : (pair P₁ P₂ r₁ r₂).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (secondPoint P₁ P₂ r₁ r₂ b : (pair P₁ P₂ r₁ r₂).surface.carrier)))
    (hc : (pair P₁ P₂ r₁ r₂).IsGlueingMap (firstPoint P₁ P₂ r₁ r₂ a)
      (secondPoint P₁ P₂ r₁ r₂ b) c)
    {k : ℕ} (e : Fin k ≃ {x : (pair P₁ P₂ r₁ r₂).points //
      x ≠ firstPoint P₁ P₂ r₁ r₂ a ∧ x ≠ secondPoint P₁ P₂ r₁ r₂ b}) :
    ∃ G : (pair P₁ P₂ r₁ r₂).Glueing (firstPoint P₁ P₂ r₁ r₂ a) (secondPoint P₁ P₂ r₁ r₂ b) c
      (standardSphere k), ∀ j, G.collapse (standardPoint k j) = (e j).1.1 := by
  obtain ⟨P, r, ⟨G⟩⟩ := exists_glueing_markedSphere P₁ P₂ r₁ r₂ a b c hc
  have hto : ∀ y : P, (⟨G.collapse y.1, ((G.mem_points_iff y.1).1 y.2).2⟩ :
      (pair P₁ P₂ r₁ r₂).points) ≠ firstPoint P₁ P₂ r₁ r₂ a ∧
        (⟨G.collapse y.1, ((G.mem_points_iff y.1).1 y.2).2⟩ : (pair P₁ P₂ r₁ r₂).points) ≠
          secondPoint P₁ P₂ r₁ r₂ b := fun y => by
    have h := G.bijOn_collapse.mapsTo ((G.mem_points_iff y.1).1 y.2).1
    exact ⟨fun h' => h (Or.inl (congrArg Subtype.val h')),
      fun h' => h (Or.inr (congrArg Subtype.val h'))⟩
  let t : P → {x : (pair P₁ P₂ r₁ r₂).points //
      x ≠ firstPoint P₁ P₂ r₁ r₂ a ∧ x ≠ secondPoint P₁ P₂ r₁ r₂ b} := fun y => ⟨_, hto y⟩
  have ht : Function.Bijective t := by
    refine ⟨fun y y' h => Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff y.1).1 y.2).1
      ((G.mem_points_iff y'.1).1 y'.2).1 (congrArg (fun x => x.1.1) h)), fun x => ?_⟩
    have hx : (x.1.1 : (pair P₁ P₂ r₁ r₂).surface.carrier) ∈
        ({(firstPoint P₁ P₂ r₁ r₂ a : (pair P₁ P₂ r₁ r₂).surface.carrier),
          ↑(secondPoint P₁ P₂ r₁ r₂ b)} : Set _)ᶜ := fun h => h.elim
      (fun h => x.2.1 (Subtype.ext h)) fun h => x.2.2 (Subtype.ext h)
    obtain ⟨y, hy, hyx⟩ := G.bijOn_collapse.surjOn hx
    exact ⟨⟨y, (G.mem_points_iff y).2 ⟨hy, hyx ▸ x.1.2⟩⟩, Subtype.ext (Subtype.ext hyx)⟩
  let e' : Fin k ≃ P := e.trans (Equiv.ofBijective t ht).symm
  obtain ⟨f, hf⟩ := exists_markedDiffeo_standardSphere P r e'
  have : Subsingleton (singularCohomologyB ℤ (standardSphere k).surface.carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  obtain ⟨G', hG'⟩ := exists_glueing_of_markedDiffeo G f
  refine ⟨G', fun j => ?_⟩
  rw [← hf j]
  exact (hG' _).trans
    (congrArg (fun x => x.1.1) ((Equiv.ofBijective t ht).apply_symm_apply (e j)))

/-- A glueing map exists at a point of each of two marked spheres. -/
theorem exists_isGlueingMap_pair :
    ∃ c, (pair P₁ P₂ r₁ r₂).IsGlueingMap (firstPoint P₁ P₂ r₁ r₂ a)
      (secondPoint P₁ P₂ r₁ r₂ b) c := by
  obtain ⟨A, hA, hAo⟩ := LinearEquiv.exists_plane_rayMap_eq_and_orientationMap_eq
    ((pair P₁ P₂ r₁ r₂).surface.orientation.toFun (firstPoint P₁ P₂ r₁ r₂ a).1)
    (-(pair P₁ P₂ r₁ r₂).surface.orientation.toFun (secondPoint P₁ P₂ r₁ r₂ b).1)
    ((pair P₁ P₂ r₁ r₂).ray (firstPoint P₁ P₂ r₁ r₂ a))
    ((pair P₁ P₂ r₁ r₂).ray (secondPoint P₁ P₂ r₁ r₂ b))
  exact ⟨Module.Ray.map A, firstPoint_ne_secondPoint P₁ P₂ r₁ r₂ a b, A, fun _ => rfl, hAo, hA⟩

/-- **Standard spheres glued are a standard sphere**: the standard spheres with `m + 1` and
`n + 1` points glued at the points `i` and `j` give that with `m + n` points, the points of the
first before those of the second, each cyclically from the glued point. -/
theorem exists_glueing_standardSphere_concat {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1))
    (c : Module.RaySpace (TangentSpace (𝓡 2) (sumInl (standardSphere (m + 1))
        (standardSphere (n + 1)) (standardNumbering (m + 1) i) :
          ((standardSphere (m + 1)).union (standardSphere (n + 1))).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (sumInr (standardSphere (m + 1))
        (standardSphere (n + 1)) (standardNumbering (n + 1) j) :
          ((standardSphere (m + 1)).union (standardSphere (n + 1))).surface.carrier)))
    (hc : ((standardSphere (m + 1)).union (standardSphere (n + 1))).IsGlueingMap
      (sumInl _ _ (standardNumbering (m + 1) i)) (sumInr _ _ (standardNumbering (n + 1) j)) c) :
    ∃ G : ((standardSphere (m + 1)).union (standardSphere (n + 1))).Glueing
        (sumInl _ _ (standardNumbering (m + 1) i)) (sumInr _ _ (standardNumbering (n + 1) j)) c
        (standardSphere (m + n)),
      (∀ s : Fin m, G.collapse (standardPoint (m + n) (Fin.castAdd n s)) =
        Sum.inl (standardPoint (m + 1) (i + s.succ))) ∧
      ∀ t : Fin n, G.collapse (standardPoint (m + n) (Fin.natAdd m t)) =
        Sum.inr (standardPoint (n + 1) (j + t.succ)) := by
  let a := standardNumbering (m + 1) i
  let b := standardNumbering (n + 1) j
  let S := pair (standardPoints (m + 1)) (standardPoints (n + 1)) (standardRay (m + 1))
    (standardRay (n + 1))
  let p := firstPoint (standardPoints (m + 1)) (standardPoints (n + 1)) (standardRay (m + 1))
    (standardRay (n + 1)) a
  let q := secondPoint (standardPoints (m + 1)) (standardPoints (n + 1)) (standardRay (m + 1))
    (standardRay (n + 1)) b
  let t₁ : Fin m → {x : S.points // x ≠ p ∧ x ≠ q} := fun s =>
    ⟨sumInl _ _ (standardNumbering (m + 1) (i + s.succ)), fun h =>
      Fin.succ_ne_zero s (add_eq_left.1 (standardPoint_injective (m + 1)
        (Sum.inl_injective (congrArg Subtype.val h)))),
      fun h => Sum.inl_ne_inr (congrArg Subtype.val h)⟩
  let t₂ : Fin n → {x : S.points // x ≠ p ∧ x ≠ q} := fun t =>
    ⟨sumInr _ _ (standardNumbering (n + 1) (j + t.succ)),
      fun h => Sum.inr_ne_inl (congrArg Subtype.val h), fun h =>
      Fin.succ_ne_zero t (add_eq_left.1 (standardPoint_injective (n + 1)
        (Sum.inr_injective (congrArg Subtype.val h))))⟩
  have ht : Function.Bijective (Sum.elim t₁ t₂) := by
    refine ⟨?_, ?_⟩
    · rintro (s | s) (s' | s') h <;> have h' := congrArg (fun x => x.1.1) h
      · exact congrArg Sum.inl (Fin.succ_injective _ (add_left_cancel
          (standardPoint_injective (m + 1) (Sum.inl_injective h'))))
      · exact absurd h' Sum.inl_ne_inr
      · exact absurd h' Sum.inr_ne_inl
      · exact congrArg Sum.inr (Fin.succ_injective _ (add_left_cancel
          (standardPoint_injective (n + 1) (Sum.inr_injective h'))))
    · rintro ⟨⟨x | x, hx⟩, h1, h2⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 (Finset.inl_mem_disjSum.1 hx)
        obtain ⟨s, hs⟩ := Fin.exists_succ_eq.2 fun h : k - i = 0 =>
          h1 (Subtype.ext (congrArg (fun z => Sum.inl (standardPoint (m + 1) z)) (sub_eq_zero.1 h)))
        refine ⟨Sum.inl s, Subtype.ext (Subtype.ext ?_)⟩
        show Sum.inl (standardPoint (m + 1) (i + s.succ)) = _
        rw [hs, add_sub_cancel]
        rfl
      · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 (Finset.inr_mem_disjSum.1 hx)
        obtain ⟨t, ht⟩ := Fin.exists_succ_eq.2 fun h : k - j = 0 =>
          h2 (Subtype.ext (congrArg (fun z => Sum.inr (standardPoint (n + 1) z)) (sub_eq_zero.1 h)))
        refine ⟨Sum.inr t, Subtype.ext (Subtype.ext ?_)⟩
        show Sum.inr (standardPoint (n + 1) (j + t.succ)) = _
        rw [ht, add_sub_cancel]
        rfl
  let e : Fin (m + n) ≃ {x : S.points // x ≠ p ∧ x ≠ q} :=
    finSumFinEquiv.symm.trans (Equiv.ofBijective _ ht)
  obtain ⟨G, hG⟩ := exists_glueing_standardSphere (standardPoints (m + 1))
    (standardPoints (n + 1)) (standardRay (m + 1)) (standardRay (n + 1)) a b c hc e
  refine ⟨G, fun s => (hG _).trans ?_, fun t => (hG _).trans ?_⟩
  · simp only [e, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · simp only [e, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
    rfl

end FarTopology.ConformalBlocks.StandardSpheres

end
