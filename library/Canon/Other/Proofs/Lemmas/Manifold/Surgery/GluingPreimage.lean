import Canon.Other.Proofs.Lemmas.Manifold.Casson.SpatialTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy

/-!
# Tubes pulled back along a gluing and read in space

An oriented tube in a surgered manifold that misses the new cores comes from an oriented tube off
the link. Surgery on tubes in the sphere that miss the north pole is surgery on a framed link in
space, framed by the linking numbers of the longitudes of the tubes.

## Main results

* `Canon.IsFramedSurgeryGluing.exists_rightInverse`,
  `Canon.IsFramedSurgeryGluing.exists_preimageTube`
* `Canon.IsFramedSurgeryGluing.exists_spatialFramedLink_tubes`,
  `Canon.IsFramedSurgeryGluing.exists_spatialFramedLink`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Canon

open Link.IsOpenTubeFamily (sphereTube)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace IsFramedSurgeryGluing

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N} {ι : Type*}
  {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- Off the new cores the gluing has a smooth inverse, which preserves orientations and takes
its values off the link. -/
theorem exists_rightInverse [Nonempty M] (h : IsFramedSurgeryGluing o o₁ τ σ ψ) :
    ∃ f : N → M, (∀ y ∈ (⋃ i, coreCircle (σ i))ᶜ, f y ∈ (⋃ i, coreCircle (τ i))ᶜ ∧ ψ (f y) = y ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y ∧ PreservesOrientationAt o₁ o f y) ∧
      ∀ x ∈ (⋃ i, coreCircle (τ i))ᶜ, f (ψ x) = x := by
  set U : Set M := (⋃ i, coreCircle (τ i))ᶜ
  set V : Set N := (⋃ i, coreCircle (σ i))ᶜ
  set f := invFunOn ψ U
  have hf : ∀ y ∈ V, f y ∈ U ∧ ψ (f y) = y := fun y hy => invFunOn_pos (h.image_compl.ge hy)
  have hleft : ∀ x ∈ U, f (ψ x) = x := fun x hx => h.injOn.leftInvOn_invFunOn hx
  have hloc : ∀ y ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y := fun y hy => by
    obtain ⟨hx, he⟩ := hf y hy
    have hd := h.isLocalDiffeomorphAt hx
    rw [← he]
    refine hd.of_comp_right
      (((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph (f y)).congr_of_eventuallyEq ?_)
    filter_upwards [h.isOpen_compl_core.mem_nhds hx] with z hz using hleft z hz
  have hpres : ∀ y ∈ V, PreservesOrientationAt o₁ o f y := fun y hy => by
    obtain ⟨hx, he⟩ := hf y hy
    have key : PreservesOrientationAt o₁ o f (ψ (f y)) :=
      (h.preservesOrientationAt hx).of_comp_right
        ((preservesOrientationAt_id _).congr (by
          filter_upwards [h.isOpen_compl_core.mem_nhds hx] with z hz using hleft z hz))
        ((hloc _ (he.symm ▸ hy)).mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorphAt hx).mdifferentiableAt (by simp))
    rwa [he] at key
  exact ⟨f, fun y hy => ⟨(hf y hy).1, (hf y hy).2, hloc y hy, hpres y hy⟩, hleft⟩

/-- An oriented tube in the surgered manifold off the new cores is the image of one off the link. -/
theorem exists_preimageTube (h : IsFramedSurgeryGluing o o₁ τ σ ψ) {K : Set N}
    {T : Circle × ℂ → N} (hT : IsOrientedTube o₁ K T)
    (hU : range T ⊆ (⋃ i, coreCircle (σ i))ᶜ) :
    ∃ T' : Circle × ℂ → M, IsOrientedTube o (coreCircle T') T' ∧
      range T' ⊆ (⋃ i, coreCircle (τ i))ᶜ ∧ ψ ∘ T' = T := by
  obtain ⟨x₀, -⟩ := h.image_compl.ge (hU (mem_range_self (1, 0)))
  have : Nonempty M := ⟨x₀⟩
  obtain ⟨f, hf, -⟩ := h.exists_rightInverse
  refine ⟨f ∘ T, hT.comp_of_subset hU (fun a ha b hb e => ?_) (fun y hy => (hf y hy).2.2.1)
    (fun y hy => (hf y hy).2.2.2), ?_, funext fun p => (hf _ (hU (mem_range_self p))).2.1⟩
  · rw [← (hf a ha).2.1, e, (hf b hb).2.1]
  · rintro _ ⟨p, rfl⟩
    exact (hf _ (hU (mem_range_self p))).1

/-- Surgery on tubes in the sphere that miss the north pole is surgery on a framed link in space
with as many components, the framing numbers being the linking numbers of the longitudes; the
tubes of the link are the given ones. -/
theorem exists_spatialFramedLink_tubes {n : ℕ} {T : Fin n → Circle × ℂ → SphereThree}
    {σ : Fin n → Circle × ℂ → N} {ψ : SphereThree → N}
    (h : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) o₁ T σ ψ)
    (hN : ∀ i q, T i q ≠ SphereThree.northPole) :
    ∃ (L : SpatialFramedLink) (hn : L.numComponents = n)
      (τ : Fin L.numComponents → ℝ × ℂ → E3),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
        L.toLink.IsSurgeryGluing o₁ τ ψ (fun i => σ (Fin.cast hn i) ∘ Link.tubeCover) ∧
        ∀ i, sphereTube (L := L.toLink) τ i = T (Fin.cast hn i) := by
  have hsys : IsTubeSystem fun i => T i ∘ Link.tubeCover :=
    isTubeSystem_comp_tubeCover (fun i => (h.link.tube i).isLocalDiffeomorph)
      (fun i => (h.link.tube i).isOpenEmbedding.injective) fun i j p q e => by
        by_contra hij
        exact disjoint_left.1 (h.link.disjoint hij) (mem_range_self p) (e ▸ mem_range_self q)
  have hav : ∀ i p, (T i ∘ Link.tubeCover) p ≠ SphereThree.northPole := fun i p => hN i _
  have hT := (hsys.ofSphereThree hav).isOpenTubeFamily
  set τ : Fin n → ℝ × ℂ → E3 := fun i p => ofSphereThree ((T i ∘ Link.tubeCover) p)
  have hsph : ∀ i, sphereTube (L := (hsys.ofSphereThree hav).coreLink) τ i = T i := fun i =>
    funext fun q => by
      obtain ⟨p, rfl⟩ := Link.surjective_tubeCover q
      exact (congrArg toSphereThree (Link.onSolidTorus_tubeCover (hT.periodic i) p)).trans
        (toSphereThree_ofSphereThree (hav i p))
  have hd : ∀ i, AreDisjointLoops ((hsys.ofSphereThree hav).coreLink.curve i)
      fun t => τ i (t, 1) := fun i => by
    simpa [τ] using hT.areDisjointLoops i one_ne_zero
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply
    (hsys.ofSphereThree hav).coreLink fun i => linkingNumber (hd i)
  refine ⟨⟨(hsys.ofSphereThree hav).coreLink, v, hv⟩, rfl, τ,
    ⟨hT, fun i => ⟨hd i, (hn i).symm⟩⟩,
    hT.isSurgeryGluing_of_isFramedSurgeryGluing ?_, hsph⟩
  show IsFramedSurgeryGluing _ o₁ (sphereTube (L := (hsys.ofSphereThree hav).coreLink) τ) σ ψ
  rw [show sphereTube (L := (hsys.ofSphereThree hav).coreLink) τ = T from funext hsph]
  exact h

/-- Surgery on tubes in the sphere that miss the north pole is surgery on a framed link in space
with as many components, the framing numbers being the linking numbers of the longitudes. -/
theorem exists_spatialFramedLink {n : ℕ} {T : Fin n → Circle × ℂ → SphereThree}
    {σ : Fin n → Circle × ℂ → N} {ψ : SphereThree → N}
    (h : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) o₁ T σ ψ)
    (hN : ∀ i q, T i q ≠ SphereThree.northPole) :
    ∃ (L : SpatialFramedLink) (hn : L.numComponents = n)
      (τ : Fin L.numComponents → ℝ × ℂ → E3),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
        L.toLink.IsSurgeryGluing o₁ τ ψ fun i => σ (Fin.cast hn i) ∘ Link.tubeCover :=
  let ⟨L, hn, τ, hτ, g, _⟩ := h.exists_spatialFramedLink_tubes hN
  ⟨L, hn, τ, hτ, g⟩

end IsFramedSurgeryGluing

/-- The central curve of a solid torus mapped by a local diffeomorphism is regular. -/
theorem curveVelocity_core_ne_zero {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    {g : ℝ × ℂ → M} {t : ℝ}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g (t, 0)) :
    curveVelocity (𝓡 3) (fun s => g (s, 0)) t ≠ 0 := fun hv => by
  have hline : HasFDerivAt (fun s : ℝ => (s, (0 : ℂ)))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t)
  have hd : curveVelocity (𝓡 3) (fun s => g (s, 0)) t =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g (t, 0) ((1 : ℝ), (0 : ℂ)) := by
    rw [curveVelocity, show (fun s => g (s, 0)) = g ∘ fun s : ℝ => (s, (0 : ℂ)) from rfl,
      mfderiv_comp t (hg.mdifferentiableAt (by simp)) hline.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hline.fderiv]
    rfl
  have h0 := (bijective_differential hg (by simp)).1
    ((hd.symm.trans hv).trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g (t, 0))).symm)
  exact one_ne_zero (congrArg Prod.fst h0 :)

end Canon

end
