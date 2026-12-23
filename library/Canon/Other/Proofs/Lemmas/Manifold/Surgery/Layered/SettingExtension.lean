import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Compare
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.NeutralNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LinkMap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SidesDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SphereSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SphereSideExtension

/-!
# A diffeomorphism of the surfaces of two settings which keeps both handlebodies

It extends over the two sides to an orientation-preserving diffeomorphism of the sphere which is
the product with the identity on any given band of levels, so it carries layered links to isotopic
ones.

## Main results

* `LayeredSetting.exists_diffeomorph_sphere`,
  `LayeredSetting.isKirbyEquivalent_map_of_neutralChain`.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

/-- The levels of a collar in space, in the sphere. -/
theorem LayerCollar.continuous_level {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (c : LayerCollar F) (t : ℝ) :
    Continuous fun p => toSphereThree (c.toFun (p, t)) :=
  continuous_toSphereThree.comp (c.isLocalDiffeomorph.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const))

namespace LayeredSetting

variable {g : ℕ}

/-- The curves bounding discs in a side in space bound discs in one in the sphere containing
its image. -/
theorem boundsSmoothDiscIn_toSphereThree {U : Set (EuclideanSpace ℝ (Fin 3))}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {V : Set SphereThree} (h : BoundsSmoothDiscIn U S)
    (hV : toSphereThree '' U ⊆ V) : BoundsSmoothDiscIn V (toSphereThree '' S) :=
  h.image isOpen_univ (subset_univ _)
    (fun _ _ => CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
    toSphereThree_injective.injOn fun _ hx => hV (mem_image_of_mem _ hx)

/-- Neutral chains keep the property that all curves bound discs in the closed side. -/
theorem exists_discs_of_neutralChain {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    {x y : CutVertex g S.carrier} (h : x.IsNeutralChain y) {X : Type*} [TopologicalSpace X]
    {f : S.carrier → X} {s : Set X} (hf : Continuous f) (hs : ∀ p, f p ∈ s)
    (hx : ∀ i, ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = f (x.curve i t)) :
    ∀ i, ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = f (y.curve i t) := by
  induction h with
  | refl => exact hx
  | tail _ hstep ih => exact hstep.exists_disc hf hs ih

/-- A diffeomorphism of the surfaces of two settings carrying both systems to systems joined by
neutral steps to those of the other extends over the sphere, as the product with the identity on
any given band of levels. -/
theorem exists_diffeomorph_sphere (s s' : LayeredSetting g)
    (φ : s.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ s'.surface.carrier)
    (hφ : IsOrientationPreserving s.surface.orientation s'.surface.orientation φ)
    (hlow : (s.low.map φ).IsNeutralChain s'.low) (hhigh : (s.high.map φ).IsNeutralChain s'.high)
    {T : ℝ} (hT : 0 < T) :
    ∃ Ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      (∀ x, PreservesOrientationAt (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
        Ψ x) ∧
      ∀ p t, |t| ≤ T →
        Ψ (toSphereThree (s.collar.toFun (p, t))) = toSphereThree (s'.collar.toFun (φ p, t)) := by
  have := s.connectedSpace
  have := s'.connectedSpace
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨V, hV, hin, hout⟩ := s.collar.exists_sphereSide s.isSideCollar
  obtain ⟨V', hV', hin', hout'⟩ := s'.collar.exists_sphereSide s'.isSideCollar
  set C := toSphereThree ∘ s.collar.toFun
  set C' := toSphereThree ∘ s'.collar.toFun
  have hclosed : ∀ {S : ClosedOrientedManifold 2} {K : S.carrier × ℝ → SphereThree}
      {W : Set SphereThree}, IsSideCollar K W → closure (closure W)ᶜ = Wᶜ := fun hW =>
    IsSideCollar.closure_compl_closure (N := orientedSphereThree) hW
  -- the discs below and above
  have hdl : ∀ i, BoundsSmoothDiscIn V ((fun p => C (p, 0)) '' (s.low.curve i).range) := fun i => by
    simpa only [C, C', comp_apply, image_image] using boundsSmoothDiscIn_toSphereThree
      (s.boundsDiscIn_low i) hin
  have hdl' : ∀ i, BoundsSmoothDiscIn V' ((fun p => C' (p, 0)) '' (s'.low.curve i).range) :=
    fun i => by
      simpa only [C, C', comp_apply, image_image] using boundsSmoothDiscIn_toSphereThree
        (s'.boundsDiscIn_low i) hin'
  have hdh : ∀ i, BoundsSmoothDiscIn (closure V)ᶜ
      ((fun p => C (p, -0)) '' (s.high.curve i).range) := fun i => by
    simpa only [C, C', comp_apply, image_image, neg_zero] using
      boundsSmoothDiscIn_toSphereThree (s.boundsDiscIn_high i) hout
  have hdh' : ∀ i, BoundsSmoothDiscIn (closure V')ᶜ
      ((fun p => C' (p, -0)) '' (s'.high.curve i).range) := fun i => by
    simpa only [C, C', comp_apply, image_image, neg_zero] using
      boundsSmoothDiscIn_toSphereThree (s'.boundsDiscIn_high i) hout'
  have htl := fun i => exists_discs_of_neutralChain hlow.symm (s'.collar.continuous_level 0)
    (fun p => (hV'.zero_mem_closure_diff p).1)
    (fun j => hV'.exists_coreDisc s'.surface.orientation (s'.low.curve j) (hdl' j)) i
  have hth := fun i => exists_discs_of_neutralChain hhigh.symm (s'.collar.continuous_level (-0))
    (fun p => (hV'.turn.zero_mem_closure_diff p).1)
    (fun j => hV'.turn.exists_coreDisc s'.surface.orientation (s'.high.curve j) (hdh' j)) i
  obtain ⟨Ψ₁, δ₁, hδ₁, hs₁, hi₁, hg₁⟩ := hV.exists_extension_sphere hV' φ s.low
    (fun i => hV.exists_coreDisc s.surface.orientation _ (hdl i)) htl
  obtain ⟨Ψ₂, δ₂, hδ₂, hs₂, hi₂, hg₂⟩ := hV.turn.exists_extension_sphere hV'.turn φ s.high
    (fun i => hV.turn.exists_coreDisc s.surface.orientation _ (hdh i)) hth
  rw [hclosed hV] at hs₂ hi₂
  rw [hclosed hV'] at hi₂
  obtain ⟨Φ, -, -, hΦ⟩ := hV.exists_diffeomorph_of_sides hV' φ.bijective hs₁ hi₁ hs₂ hi₂
    (lt_min hδ₁ hδ₂) (fun p t ht => hg₁ p t (ht.trans_le (min_le_left _ _)))
    fun p t ht => by simpa using hg₂ p (-t) (by simpa using ht.trans_le (min_le_right _ _))
  -- the band of levels is squeezed into the collar kept
  obtain ⟨θ, hθ, hθd, hθfix, hθT⟩ := exists_increasing_squeeze (l := -(T + 1)) (l' := -T) (m := 0)
    (r' := T) (r := T + 1) (by linarith) (by linarith) hT.le (by linarith) (lt_min hδ₁ hδ₂)
  obtain ⟨Θ, hΘ⟩ := hV.exists_timeChange hθ hθd hθfix
  obtain ⟨Θ', hΘ'⟩ := hV'.exists_timeChange hθ hθd hθfix
  set Ψ := (Θ.trans Φ).trans Θ'.symm
  have hΨ : ∀ p t, |t| ≤ T → Ψ (C (p, t)) = C' (φ p, t) := fun p t ht => by
    show Θ'.symm (Φ (Θ (C (p, t)))) = _
    rw [hΘ, hΦ p _ (by simpa using hθT t (abs_le.1 ht)), ← hΘ', Θ'.symm_apply_apply]
    rfl
  refine ⟨Ψ, fun x => ?_, hΨ⟩
  -- orientations at one point of the surface
  obtain ⟨p⟩ := (inferInstance : Nonempty s.surface.carrier)
  have hC : ∀ {S : LayeredSetting g}, IsOrientationPreserving
      (S.surface.orientation.prod ManifoldOrientation.real) (ManifoldOrientation.sphere 3)
      (toSphereThree ∘ S.collar.toFun) := fun {S} z =>
    PreservesOrientationAt.comp (preservesOrientationAt_toSphereThree _) (S.preservesOrientation z)
      (contMDiff_toSphereThree.mdifferentiable (by simp) _)
      (S.collar.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)
  have hev : Ψ ∘ C =ᶠ[𝓝 (p, 0)] C' ∘ Prod.map φ id := by
    filter_upwards [(isOpen_lt (continuous_snd.abs) continuous_const).mem_nhds
      (x := (p, (0 : ℝ))) (show |(0 : ℝ)| < T by simpa using hT)] with z hz
    exact hΨ z.1 z.2 hz.le
  have hprod : PreservesOrientationAt (s.surface.orientation.prod ManifoldOrientation.real)
      (ManifoldOrientation.sphere 3) (C' ∘ Prod.map φ id) (p, 0) :=
    PreservesOrientationAt.comp (hC (S := s') _)
      (hφ.prodMap (isOrientationPreserving_id ManifoldOrientation.real)
        (φ.mdifferentiable (by simp)) mdifferentiable_id (p, 0))
      (hV'.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)
      ((φ.mdifferentiable (by simp) p).prodMap mdifferentiable_id.mdifferentiableAt)
  have hΨd : MDifferentiable (𝓡 3) (𝓡 3) Ψ := Ψ.mdifferentiable (by simp)
  have : ConnectedSpace SphereThree := Subtype.connectedSpace (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  refine PreservesOrientationAt.of_isPreconnected (x := C (p, 0)) isPreconnected_univ
    (fun y _ => Ψ.contMDiff.contMDiffAt.of_le (by simp))
    (fun y _ => bijective_differential (Ψ.isLocalDiffeomorph y) (by simp)) (mem_univ _) ?_
    (mem_univ x)
  exact PreservesOrientationAt.of_comp_right (hC (S := s) (p, 0)) (hprod.congr hev) (hΨd _)
    (hV.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)

/-- A diffeomorphism of the surfaces of two settings carrying both systems to systems joined by
neutral steps to those of the other carries layered links to Kirby equivalent ones. -/
theorem isKirbyEquivalent_map_of_neutralChain (s s' : LayeredSetting g)
    (φ : s.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ s'.surface.carrier)
    (hφ : IsOrientationPreserving s.surface.orientation s'.surface.orientation φ)
    (hlow : (s.low.map φ).IsNeutralChain s'.low) (hhigh : (s.high.map φ).IsNeutralChain s'.high)
    (w : List (SignedBand s.surface.carrier)) :
    (s.collar.layeredLink w).IsKirbyEquivalent
      (s'.collar.layeredLink (w.map fun b => b.map φ)) := by
  obtain ⟨Ψ, hΨo, hΨ⟩ :=
    s.exists_diffeomorph_sphere s' φ hφ hlow hhigh (T := (w.length : ℝ) + 1) (by positivity)
  exact .rel _ _ (.inl (SpatialFramedLink.IsIsotopic.isIsotopicUnoriented
    (s.collar.isIsotopic_layeredLink_map s'.collar φ w Ψ.toHomeomorph finite_empty
      (fun _ h => h) (fun x _ => ⟨Ψ.isLocalDiffeomorph x, hΨo x⟩) hΨ)))

end LayeredSetting

end Canon

end
