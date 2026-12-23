/-
Smooth paths, motions and normalised connections on a part of a marked surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.PathPoints
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Restrict

/-!
# Restricting paths, motions and connections to parts of surfaces

The points of a smooth path of pointed curves stay in the part in which they start.  So a smooth
path restricts to a smooth path on a part, its motions to motions with the same series, and the
normalised projective connection to that of the part.

## Main results

* `FarTopology.ConformalBlocks.IsPiece.isSmoothPath_restrictCurve`.
* `FarTopology.ConformalBlocks.IsPiece.isMotion_restrictCurve`.
* `FarTopology.ConformalBlocks.IsPiece.isNormalisedConnectionAt_restrictCurve`.
-/

open Set Filter Function Topology BordismB CFT
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.IsPiece

variable {A W : MarkedSurface} {ι : A.surface.carrier → W.surface.carrier}
  {e : A.points → W.points} {n k : ℕ} {j : Fin k ↪ Fin n}

/-- The restriction of a one-form to a part. -/
def restrictForm (_h : IsPiece ι e) (η : CovectorField W.surface.carrier) :
    CovectorField A.surface.carrier :=
  fun x => η (ι x)

/-- The integral of a restricted form along a path is that of the form along the image. -/
theorem pathIntegral_restrictForm (h : IsPiece ι e) (η : CovectorField W.surface.carrier)
    (γ : ℝ → A.surface.carrier) :
    pathIntegral (h.restrictForm η) γ = pathIntegral η (ι ∘ γ) := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  show η (ι (γ t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) =
    η (ι (γ t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (ι ∘ γ) t (1 : ℝ))
  rw [h.mfderiv_path γ t]
  rfl

/-- A form with zero periods restricts to a form with zero periods. -/
theorem hasZeroPeriods_restrictForm (h : IsPiece ι e) {η : CovectorField W.surface.carrier}
    {U : Set W.surface.carrier} (hη : HasZeroPeriods W.surface η U W.lagrangian) :
    HasZeroPeriods A.surface (h.restrictForm η) (ι ⁻¹' U) A.lagrangian := fun a ha γ hγ hU => by
  obtain ⟨a', ha', hd⟩ := h.exists_dualLoop a ha γ hγ
  rw [h.pathIntegral_restrictForm]
  exact hη a' ha' _ hd (by rw [range_comp]; exact image_subset_iff.2 hU)

/-- A holomorphic form restricts to a holomorphic form. -/
theorem isHolomorphicFormOn_restrictForm (h : IsPiece ι e) (C : ComplexStructure W.surface)
    {η : CovectorField W.surface.carrier} {U : Set W.surface.carrier}
    (hη : letI := C.chartedSpace; IsHolomorphicFormOn η U) :
    letI := (h.restrictStructure C).chartedSpace
    IsHolomorphicFormOn (h.restrictForm η) (ι ⁻¹' U) := by
  intro φ hφ
  rcases isEmpty_or_nonempty A.surface.carrier with hA | hA
  · exact ⟨0, differentiableOn_const 0, fun x => isEmptyElim x⟩
  have : Nonempty (h.restrictStructure C).Curve := hA
  set ψ := (φ : OpenPartialHomeomorph (h.restrictStructure C).Curve ℂ).lift_openEmbedding
    (f := (ι : (h.restrictStructure C).Curve → C.Curve)) h.isOpenEmbedding
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve :=
    StableMappingClass.Recon.lift_openEmbedding_mem_maximalAtlas (h.mdifferentiable C) _ hφ
  obtain ⟨f, hf, heq⟩ := hη ψ hψ
  have hψφ : ∀ x, ψ (ι x) = φ x := fun x => OpenPartialHomeomorph.lift_openEmbedding_apply _ _
  refine ⟨f, hf.mono ?_, fun x hx v => ?_⟩
  · rintro _ ⟨x, ⟨hx, hxU⟩, rfl⟩
    exact ⟨ι x, ⟨mem_image_of_mem ι hx, hxU⟩, hψφ x⟩
  · have hd : coordinateDifferential (ψ : W.surface.carrier → ℂ) (ι x) =
        coordinateDifferential (φ : A.surface.carrier → ℂ) x :=
      (h.mfderiv_comp ψ x).symm.trans (by congr 1; exact funext hψφ)
    refine (heq (ι x) ⟨mem_image_of_mem ι hx.1, hx.2⟩ v).trans ?_
    rw [hd, hψφ]
    rfl

variable {c : PointedCurve W n}

/-- **The normalised connection restricts to that of a part.** -/
theorem isNormalisedConnectionAt_restrictCurve (h : IsPiece ι e)
    (hj : ∀ i, c.point (Sum.inr i) ∈ range ι ↔ i ∈ range j)
    {σ : PointIndex W n → LaurentSeries ℂ} (hσ : IsNormalisedConnectionAt c σ) :
    IsNormalisedConnectionAt (h.restrictCurve c j hj) fun i => σ (i.map e j) := by
  intro i
  obtain ⟨-, η, s, hη, hneg, hsum⟩ := hσ (i.map e j)
  refine ⟨(h.restrictCurve c j hj).insertion.2 i, fun m => h.restrictForm (η m), s,
    fun m => ?_, hneg, hsum⟩
  obtain ⟨hol, hper, hs, f, hf, hnear⟩ := hη m
  have hp := h.map_point hj i
  have hpre : ι ⁻¹' {c.point (i.map e j)}ᶜ = {(h.restrictCurve c j hj).point i}ᶜ := by
    ext x
    show ¬ ι x = c.point (i.map e j) ↔ ¬ x = _
    rw [← hp, h.isOpenEmbedding.injective.eq_iff]
  refine ⟨hpre ▸ h.isHolomorphicFormOn_restrictForm c.complexStructure hol,
    hpre ▸ h.hasZeroPeriods_restrictForm hper, hs, f, hf, fun y hy v => ?_⟩
  have hy' : ι y ∈ (c.insertion.coord (i.map e j)).source \ {c.point (i.map e j)} :=
    ⟨hy.1.2, fun e' => hy.2 (h.isOpenEmbedding.injective ((mem_singleton_iff.1 e').trans hp.symm))⟩
  refine (hnear (ι y) hy' v).trans ?_
  exact congrArg (fun d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ =>
    f (c.insertion.coord (i.map e j) (ι y)) * d v)
    (h.mfderiv_comp (c.insertion.coord (i.map e j)) y).symm

variable {c : ℝ → PointedCurve W n}

/-- The points of a smooth path stay in the part in which they are at one time. -/
theorem point_mem_range_iff (h : IsPiece ι e) (hc : PointedCurve.IsSmoothPath c)
    (i : PointIndex W n) (τ τ' : ℝ) :
    (c τ).point i ∈ range ι ↔ (c τ').point i ∈ range ι := by
  have hcl : IsClopen {τ | (c τ).point i ∈ range ι} :=
    IsClopen.preimage ⟨h.isClosed_range, h.isOpenEmbedding.isOpen_range⟩ (hc.continuous_point i)
  have key : ∀ a b : ℝ, (c a).point i ∈ range ι → (c b).point i ∈ range ι := fun a b ha => by
    have hu := hcl.eq_univ ⟨a, ha⟩
    exact (Set.ext_iff.1 hu b).2 (mem_univ b)
  exact ⟨key τ τ', key τ' τ⟩

/-- The product with the parameters of the inclusion is smooth. -/
theorem contMDiff_prodMap (h : IsPiece ι e) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × A.surface.carrier => (q.1, ι q.2)) :=
  contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd)

variable (hj : ∀ τ i, (c τ).point (Sum.inr i) ∈ range ι ↔ i ∈ range j)

/-- A coordinate family restricts to a part. -/
theorem isCoordinateFamilyAt_restrictCurve (h : IsPiece ι e) {z : ℝ → W.surface.carrier → ℂ}
    {t : ℝ} {x : A.surface.carrier} (hz : PointedCurve.IsCoordinateFamilyAt c z t (ι x)) :
    PointedCurve.IsCoordinateFamilyAt (fun τ => h.restrictCurve (c τ) j (hj τ))
      (fun τ => z τ ∘ ι) t x := by
  obtain ⟨U, hU, hs, hh, hb⟩ := hz
  refine ⟨(fun q : ℝ × A.surface.carrier => (q.1, ι q.2)) ⁻¹' U,
    h.contMDiff_prodMap.continuous.continuousAt.preimage_mem_nhds hU,
    hs.comp h.contMDiff_prodMap.contMDiffOn subset_rfl, fun τ => h.isHolomorphicOn_comp (hh τ), ?_⟩
  rw [h.mfderiv_comp]
  exact hb

/-- **A smooth path restricts to a smooth path on a part.** -/
theorem isSmoothPath_restrictCurve (h : IsPiece ι e) (hc : PointedCurve.IsSmoothPath c) :
    PointedCurve.IsSmoothPath fun τ => h.restrictCurve (c τ) j (hj τ) := by
  refine ⟨fun t x => ?_, fun t i => ?_⟩
  · obtain ⟨z, hz⟩ := hc.1 t (ι x)
    exact ⟨_, h.isCoordinateFamilyAt_restrictCurve hj hz⟩
  · obtain ⟨U, hU, hd, hs⟩ := hc.2 t (i.map e j)
    refine ⟨(fun q : ℝ × A.surface.carrier => (q.1, ι q.2)) ⁻¹' U,
      h.contMDiff_prodMap.continuous.continuousAt.preimage_mem_nhds
        (by rw [h.map_point (hj t) i]; exact hU),
      fun q hq => (h.mem_coordDomain_restrictCurve (hj q.1)).2 (hd _ hq),
      hs.comp h.contMDiff_prodMap.contMDiffOn subset_rfl⟩

/-- The speed of a restricted family along the restricted field is the restricted speed. -/
theorem flowSpeed_restrict (h : IsPiece ι e) (z : ℝ → W.surface.carrier → ℂ) (t : ℝ)
    (V : ∀ y : W.surface.carrier, TangentSpace (𝓡 2) y) (x : A.surface.carrier) :
    PointedCurve.flowSpeed (fun τ => z τ ∘ ι) t (fun y => V (ι y)) x =
      PointedCurve.flowSpeed z t V (ι x) := by
  simp only [PointedCurve.flowSpeed, h.mfderiv_comp]
  rfl

/-- **A motion restricts to a motion on a part**, with the same series. -/
theorem isMotion_restrictCurve (h : IsPiece ι e) {t : ℝ}
    {V : ∀ y : W.surface.carrier, TangentSpace (𝓡 2) y} {ℓ : PointIndex W n → LaurentSeries ℂ}
    (hV : PointedCurve.IsMotion c t V ℓ) :
    PointedCurve.IsMotion (fun τ => h.restrictCurve (c τ) j (hj τ)) t (fun y => V (ι y))
      fun i => ℓ (i.map e j) := by
  refine ⟨fun x hx => ?_, fun i => ?_⟩
  · have hx' : ι x ∉ range (c t).point := by
      rintro ⟨i, hi⟩
      obtain ⟨i', rfl⟩ := h.exists_map_eq (hj t) i (hi ▸ mem_range_self x)
      exact hx ⟨i', h.isOpenEmbedding.injective ((h.map_point (hj t) i').trans hi)⟩
    obtain ⟨z, hz, W', hW', hh⟩ := hV.1 _ hx'
    refine ⟨_, h.isCoordinateFamilyAt_restrictCurve hj hz, ι ⁻¹' W',
      h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds hW', ?_⟩
    rw [show PointedCurve.flowSpeed (fun τ => z τ ∘ ι) t (fun y => V (ι y)) =
      PointedCurve.flowSpeed z t V ∘ ι from funext fun y => h.flowSpeed_restrict z t V y]
    exact h.isHolomorphicOn_comp hh
  · refine (hV.2 (i.map e j)).of_eventuallyEq ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h.eventually_map_coordInv (hj t) i)] with s hs
    exact ((h.flowSpeed_restrict (fun τ => (c τ).coord (i.map e j)) t V _).trans
      (congrArg _ hs)).symm

end FarTopology.ConformalBlocks.IsPiece

end
