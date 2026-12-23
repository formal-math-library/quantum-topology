import Canon.Other.Proofs.Lemmas.Manifold.Casson.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnionPresentation

/-!
# Tubes carried from one presentation to another

Two surgery gluings of one manifold identify open sets of space. Tubes in such a set are carried
to tubes, and the links formed by either presentation with the cores of the tubes present one
surgery of the manifold, whatever twists are given to the tubes.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_transferMap`
* `Canon.IsFramedLinkTubes.exists_framedCores`
* `Canon.SpatialFramedLink.isKirbyEquivalent_of_tubes`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree
open Link (tubeCover surjective_tubeCover onSolidTorus_tubeCover)
open Link.IsOpenTubeFamily (sphereTube)

private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace Link.IsSurgeryGluing

variable {L L' : Link} {τ : Fin L.numComponents → ℝ × ℂ → V} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {τ' : Fin L'.numComponents → ℝ × ℂ → V}
  {ψ' : SphereThree → M} {σ' : Fin L'.numComponents → ℝ × ℂ → M}

/-- Where the exterior map of one gluing misses the new cores and the added point of another,
the two compose to a map between open sets of space. -/
theorem exists_transferMap [T2Space M] (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') :
    ∃ (U : Set V) (χ : V → V), IsOpen U ∧
      (∀ x, x ∈ U ↔ x ∉ L.image ∧ ψ (toSphereThree x) ∉ tubeCores σ' ∧
        ψ (toSphereThree x) ≠ ψ' northPole) ∧
      InjOn χ U ∧ ∀ x ∈ U, χ x ∉ L'.image ∧ ψ' (toSphereThree (χ x)) = ψ (toSphereThree x) ∧
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x ∧
        PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) χ x := by
  obtain ⟨φ, -, hφ⟩ := g'.exists_exteriorInverse
  set U : Set V := {x | x ∉ L.image ∧ ψ (toSphereThree x) ∉ tubeCores σ' ∧
    ψ (toSphereThree x) ≠ ψ' northPole} with hUdef
  have hsph : ∀ x ∉ L.image, toSphereThree x ∉ L.sphereImage := fun x hx h =>
    hx (toSphereThree_injective.mem_set_image.1 h)
  have hd : ∀ x ∉ L.image, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x := fun x hx =>
    (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp _ _
      (g.exterior_localDiffeomorph _ (hsph x hx))
  have hU : IsOpen U := by
    rw [show U = L.imageᶜ ∩ (ψ ∘ toSphereThree) ⁻¹'
      ((tubeCores σ')ᶜ ∩ {ψ' northPole}ᶜ) from rfl]
    exact (continuousOn_of_forall_continuousAt fun x hx =>
      (hd x hx).contMDiffAt.continuousAt).isOpen_inter_preimage L.isCompact_image.isClosed.isOpen_compl
      (g'.isSurgeryExchange.target_tubes.isOpen_compl_tubeCores.inter isOpen_compl_singleton)
  have hne : ∀ x ∈ U, φ (ψ (toSphereThree x)) ≠ northPole := fun x hx e =>
    hx.2.2 (by rw [← (hφ _ hx.2.1).2.1, e])
  refine ⟨U, fun x => ofSphereThree (φ (ψ (toSphereThree x))), hU, fun x => Iff.rfl,
    fun x hx y hy e => ?_, fun x hx => ?_⟩
  · refine toSphereThree_injective (g.exterior_injective (hsph x hx.1) (hsph y hy.1) ?_)
    rw [← (hφ _ hx.2.1).2.1, ← (hφ _ hy.2.1).2.1, ← toSphereThree_ofSphereThree (hne x hx),
      ← toSphereThree_ofSphereThree (hne y hy)]
    exact congrArg (fun z => ψ' (toSphereThree z)) e
  obtain ⟨h1, h2, h3, h4⟩ := hφ _ hx.2.1
  obtain ⟨h5, h6⟩ := isLocalDiffeomorphAt_ofSphereThree (hne x hx)
  refine ⟨fun hm => h1 ⟨_, hm, toSphereThree_ofSphereThree (hne x hx)⟩,
    (congrArg ψ' (toSphereThree_ofSphereThree (hne x hx))).trans h2,
    ((hd x hx.1).comp _ _ h3).comp _ _ h5, ?_⟩
  exact h6.comp (f := φ ∘ ψ ∘ toSphereThree) (h4.comp (f := ψ ∘ toSphereThree)
    ((g.preservesOrientationAt_exterior (hsph x hx.1)
      L.isClosed_sphereImage).comp (preservesOrientationAt_toSphereThree x)
      ((g.exterior_localDiffeomorph _ (hsph x hx.1)).mdifferentiableAt (by simp))
      ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).mdifferentiableAt (by simp)))
    (h3.mdifferentiableAt (by simp)) ((hd x hx.1).mdifferentiableAt (by simp)))
    (h5.mdifferentiableAt (by simp)) (((hd x hx.1).comp _ _ h3).mdifferentiableAt (by simp))

end Link.IsSurgeryGluing

namespace IsFramedLinkTubes

variable {k : ℕ} {τ : Fin k → Circle × ℂ → V}

/-- Twisting the discs of the tubes of a framed link gives the tubes of a framed link. -/
theorem twist (hτ : IsFramedLinkTubes (standardOrientation 3) τ) (n : ℤ) :
    IsFramedLinkTubes (standardOrientation 3) fun i => τ i ∘ discTwist n := by
  refine ⟨fun i => ?_, fun i j hij => ?_, inferInstance⟩
  · have hc : coreCircle (τ i ∘ discTwist n) = coreCircle (τ i) :=
      congrArg range (funext fun z => congrArg (τ i) (by rw [discTwist_apply, mul_zero]))
    rw [hc]
    exact (hτ.tube i).comp_discTwist n
  · exact (hτ.disjoint hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

/-- The cores of positive tubes in space, framed along the tubes, form a framed link whose
numbers are the linking numbers with the longitudes, raised by the twist. -/
theorem exists_framedCores (hτ : IsFramedLinkTubes (standardOrientation 3) τ) :
    ∃ (K : SpatialFramedLink) (e : Fin k ≃ Fin K.numComponents), ∀ i,
      K.curve (e i) = (fun t => τ i (tubeCover (t, 0))) ∧
      K.framing (e i) = (fun t => fderiv ℝ (τ i ∘ tubeCover) (t, 0) (0, 1)) ∧
      ∀ (n : ℤ) (h : AreDisjointLoops (fun t => τ i (discTwist n (tubeCover (t, 0))))
          fun t => τ i (discTwist n (tubeCover (t, 1)))),
        Canon.linkingNumber h = K.framingNumber (e i) + n := by
  have hsys : IsTubeSystem fun i => τ i ∘ tubeCover :=
    isTubeSystem_comp_tubeCover (fun i => (hτ.tube i).isLocalDiffeomorph)
      (fun i => (hτ.tube i).isOpenEmbedding.injective) fun i j p q h => by
        by_contra hij
        exact disjoint_left.1 (hτ.disjoint hij) (mem_range_self p) ⟨q, h.symm⟩
  have hT := hsys.isOpenTubeFamily
  let K : SpatialFramedLink :=
    ⟨hsys.coreLink, Link.tubeVector (fun i => τ i ∘ tubeCover), hT.isFraming_tubeVector⟩
  refine ⟨K, Equiv.refl _, fun i => ⟨rfl, rfl, fun n h => ?_⟩⟩
  have hs : sphereTube (L := hsys.coreLink) (fun i => τ i ∘ tubeCover) i = toSphereThree ∘ τ i :=
    funext fun q => by
      obtain ⟨p, rfl⟩ := surjective_tubeCover q
      exact congrArg toSphereThree (onSolidTorus_tubeCover (hsys.periodic i) p)
  have ho : IsOrientedTube (ManifoldOrientation.sphere 3)
      (coreCircle (sphereTube (L := hsys.coreLink) (fun i => τ i ∘ tubeCover) i))
      (sphereTube (L := hsys.coreLink) (fun i => τ i ∘ tubeCover) i) := by
    rw [hs]
    exact (hτ.tube i).comp_of_subset (subset_univ _) toSphereThree_injective.injOn
      (fun p _ => CircleSurgery.isLocalDiffeomorphAt_toSphereThree p)
      fun p _ => preservesOrientationAt_toSphereThree p
  have hdj : ∀ j, AreDisjointLoops (hsys.coreLink.curve j) (fun t => τ j (tubeCover (t, 1))) :=
    fun j => by simpa using hT.areDisjointLoops j one_ne_zero
  have hd := hdj i
  have hfr : K.framingNumber i = Canon.linkingNumber hd :=
    K.framingNumber_eq_of_hasPushOffLinking i (Link.HasTubeFramings.hasPushOffLinking
      (f := fun j => Canon.linkingNumber (hdj j)) ⟨hT, fun j => ⟨hdj j, rfl⟩⟩ i)
  have hturn : ∀ (t : ℝ) (z : ℂ), discTwist n (tubeCover (t, z)) =
      tubeCover (t, Canon.unitPoint ((n : ℝ) * t) * z) := fun t z => by
    rw [discTwist_apply, tubeCover, tubeCover]
    refine Prod.ext rfl ?_
    rw [Canon.unitPoint, ← Circle.exp_zsmul, zsmul_eq_mul, mul_left_comm (n : ℝ)]
  simp only [hturn, mul_zero, mul_one] at h
  have hl := hT.linkingNumber_turned i ho n i h.symm hd.symm
  erw [if_pos rfl] at hl
  have hl := (linkingNumber_comm h).symm.trans
    (hl.trans (congrArg (· + n) (linkingNumber_comm hd)))
  refine Eq.trans ?_ (hl.trans (congrArg (· + n) hfr.symm))
  simp only [hturn, mul_zero, mul_one]

end IsFramedLinkTubes

namespace SpatialFramedLink

variable {F F' : SpatialFramedLink} {T : Fin F.numComponents → ℝ × ℂ → V} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {T' : Fin F'.numComponents → ℝ × ℂ → V}
  {ψ' : SphereThree → M} {σ' : Fin F'.numComponents → ℝ × ℂ → M}

/-- Two presentations with the cores of tubes that correspond under the gluings are Kirby
equivalent, the cores framed by the longitudes. -/
theorem isKirbyEquivalent_of_tubes (hT : F.toLink.HasTubeFramings T F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o T ψ σ) (hT' : F'.toLink.HasTubeFramings T' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing o T' ψ' σ') {ι : Type*} {τ τ' : ι → Circle × ℂ → V}
    (hτ : IsFramedLinkTubes (standardOrientation 3) τ)
    (hτ' : IsFramedLinkTubes (standardOrientation 3) τ')
    (hcomp : ∀ i p, ψ' (toSphereThree (τ' i p)) = ψ (toSphereThree (τ i p)))
    {C C' : Set V} (hC : IsCompact C) (hCF : Disjoint C F.toLink.image)
    (hτC : ∀ i, range (τ i) ⊆ C) (hC' : IsCompact C') (hCF' : Disjoint C' F'.toLink.image)
    (hτC' : ∀ i, range (τ' i) ⊆ C') {G G' : SpatialFramedLink}
    (e : Fin F.numComponents ⊕ ι ≃ Fin G.numComponents)
    (e' : Fin F'.numComponents ⊕ ι ≃ Fin G'.numComponents)
    (hF : ∀ j, range (G.curve (e (.inl j))) = range (F.curve j) ∧
      G.framingNumber (e (.inl j)) = F.framingNumber j)
    (hG : ∀ i, range (G.curve (e (.inr i))) = coreCircle (τ i) ∧
      ∀ h : AreDisjointLoops (fun t => τ i (tubeCover (t, 0))) (fun t => τ i (tubeCover (t, 1))),
        G.framingNumber (e (.inr i)) = Canon.linkingNumber h)
    (hF' : ∀ j, range (G'.curve (e' (.inl j))) = range (F'.curve j) ∧
      G'.framingNumber (e' (.inl j)) = F'.framingNumber j)
    (hG' : ∀ i, range (G'.curve (e' (.inr i))) = coreCircle (τ' i) ∧
      ∀ h : AreDisjointLoops (fun t => τ' i (tubeCover (t, 0))) (fun t => τ' i (tubeCover (t, 1))),
        G'.framingNumber (e' (.inr i)) = Canon.linkingNumber h) :
    G.IsKirbyEquivalent G' := by
  have := g.t2Space
  have := g.compactSpace
  have hoff : ∀ i, range (τ i) ⊆ F.toLink.imageᶜ := fun i x hx =>
    disjoint_left.1 hCF (hτC i hx)
  have hsph : ∀ x ∉ F.toLink.image, toSphereThree x ∉ F.toLink.sphereImage := fun x hx h =>
    hx (toSphereThree_injective.mem_set_image.1 h)
  have hinj : InjOn (ψ ∘ toSphereThree) F.toLink.imageᶜ := fun x hx y hy h =>
    toSphereThree_injective (g.exterior_injective (hsph x hx) (hsph y hy) h)
  have hd : ∀ x ∈ F.toLink.imageᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x :=
    fun x hx => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp _ _
      (g.exterior_localDiffeomorph _ (hsph x hx))
  have hP : IsFramedLinkTubes o fun i => ψ ∘ toSphereThree ∘ τ i := by
    refine ⟨fun i => (hτ.tube i).comp_of_subset (hoff i) hinj hd fun x hx => ?_,
      fun i j hij => ?_, hτ.finite⟩
    · exact (g.preservesOrientationAt_exterior (hsph x hx) F.toLink.isClosed_sphereImage).comp
        (preservesOrientationAt_toSphereThree x)
        ((g.exterior_localDiffeomorph _ (hsph x hx)).mdifferentiableAt (by simp))
        ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).mdifferentiableAt (by simp))
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      have := hinj (hoff j (mem_range_self q)) (hoff i (mem_range_self p)) hq
      exact disjoint_left.1 (hτ.disjoint hij) (mem_range_self p) ⟨q, this⟩
  obtain ⟨N, hN⟩ := hP.exists_isFramedSurgery
  have hN' : IsFramedSurgery o N.orientation fun i => ψ' ∘ toSphereThree ∘ τ' i := by
    rw [show (fun i => ψ' ∘ toSphereThree ∘ τ' i) = fun i => ψ ∘ toSphereThree ∘ τ i from
      funext fun i => funext fun p => hcomp i p]
    exact hN
  have h₁ := g.isSurgeryPresentation_union hT hτ hC hCF hτC hN e hF hG
  have h₂ := g'.isSurgeryPresentation_union hT' hτ' hC' hCF' hτC' hN' e' hF' hG'
  exact (h₁.areOrientedHomeomorphic_iff_isKirbyEquivalent h₂).1
    ⟨Homeomorph.refl _, isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
      (isOrientationPreserving_id _)⟩

end SpatialFramedLink

end Canon

end
