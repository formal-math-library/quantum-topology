/-
The surface of a surgery on a binding, carried to another Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingFrameExists
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.BookFrame

/-!
# The surface of a surgery on a binding, carried along

The surface of a surgery on a binding, with its upper bands, is one smooth oriented surface with
circles and bands.  A diffeomorphism with positive Jacobian to another Riemann surface carries it
there, with its frames for winding diagrams and the tips of fingers beside their longitudes.

## Main definitions

* `RefinedNotions.OpenBookClass.carriedBook`: the surface carried along.

## Main results

* `RefinedNotions.OpenBookClass.isFrame_carriedBook`: its frames.
* `RefinedNotions.OpenBookClass.hasTipsBeside_transport`: tips beside the longitude.
-/

open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy HeegaardFloer FurtherProofs.ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- **Tips beside the longitude** of a frame carried along. -/
theorem hasTipsBeside_transport {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {n : ℕ}
    {F : WindingFrame S n} {i₀ : Fin n} {N : ℕ} (h : HasTipsBeside F i₀ N)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) :
    HasTipsBeside (F.transport e he) i₀ N := by
  obtain ⟨s, hs, hlev, h⟩ := h
  refine ⟨s, hs, hlev, fun t ht => (h t ht).comp e.toHomeomorph fun x hx => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu⟩
    exact hx.1 ⟨u, e.injective hu⟩
  · exact fun j q hq hqx => hx.2 j q hq (e.injective hqx)

section Bands

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d : ℕ}
  {T : Knot.Tube K} {φ : Fin d → EuclideanSpace ℝ (Fin 3) → M} {ι : S → M} {ι' : S' → M}
  {a₀ θ₀ δ : ℝ} {α : Fin (d + 1) → Circle → S} {B : Fin (d + 1) → ℝ × ℝ → S} {c : Circle → S}
  {σ : ℝ × ℝ → ℝ} (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
  (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) (hι : ∀ x, ι' (e x) = ι x)

include he hι

/-- Radial bands carried along. -/
private theorem isRadialBands_comp (h : IsRadialBands T φ ι a₀ θ₀ α B c δ σ) :
    IsRadialBands T φ ι' a₀ θ₀ (fun i => e ∘ α i) (fun j => e ∘ B j) (e ∘ c) δ σ := by
  have hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i) := fun i =>
    (h.isRadial 0).isSmoothEmbedding (some i)
  have hel : ∀ o : Option (Fin (d + 1)),
      o.elim (⇑e ∘ c) (fun i => ⇑e ∘ α i) = e ∘ o.elim c α := fun o => by
    cases o <;> rfl
  have hmem : ∀ (k : Circle → S) (x : S), e x ∈ range (e ∘ k) ↔ x ∈ range k := fun k x => by
    rw [range_comp]
    exact Injective.mem_set_image (f := ⇑e) e.injective
  refine
    { isBand := fun j => isBand_diffeomorph_comp e (h.isBand j)
      band_pos := fun j p hp => ?_
      band_disjoint := fun i j p q hp hq hpq => h.band_disjoint i j p q hp hq (e.injective hpq)
      notMem_torus := fun i p hp => by
        rw [comp_apply, hι]
        exact h.notMem_torus i p hp
      pos := h.pos
      le_one := h.le_one
      notMem_feet := h.notMem_feet
      parallel_notMem_feet := h.parallel_notMem_feet
      contDiff_angle := h.contDiff_angle
      angle_add_two_pi := h.angle_add_two_pi
      angle_zero := h.angle_zero
      level_band := fun p hp => (hι _).trans (h.level_band p hp)
      level_core := fun j => ?_
      level_long := (congrArg range (funext fun u => hι (c u))).trans h.level_long
      isSmoothEmbedding_long := h.isSmoothEmbedding_long.diffeomorph_comp e
      long_zero := (hmem _ _).2 h.long_zero
      isRadial := fun j => ?_
      lower_disjoint := fun i j hij => by
        simp only [range_comp]
        exact (disjoint_image_iff e.injective).2 (h.lower_disjoint hij)
      crosses_core := ?_
      crosses_long := fun i u v huv => ?_
      zero_notMem := fun j i m hm => h.zero_notMem j i m ((hmem _ _).1 hm) }
  · rw [bandDeriv, mfderiv_comp p (e.mdifferentiable (by simp) _)
      ((h.isBand j).contMDiff.mdifferentiableAt (by simp))]
    have e1 : ∀ u v : ℂ, signedArea u v = ((starRingEnd ℂ) u * v).im := fun u v => by
      simp [signedArea, Complex.mul_im]
      ring
    have h1 := MOV.im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (B j p) : ℂ →L[ℝ] ℂ)
      (bandDeriv (B j) p (1, 0)) (bandDeriv (B j) p (0, 1))
    rw [← e1, ← e1] at h1
    exact (mul_pos (he _) (h.band_pos j p hp)).trans_eq h1.symm
  · rw [← diffeomorph_comp_graphCircle, range_comp, ← image_comp, ← h.level_core j]
    exact image_congr fun x _ => hι x
  · refine ⟨fun o => ?_, fun o p hp => ?_, fun o x hx => ?_⟩
    · rw [hel]
      exact ((h.isRadial j).isSmoothEmbedding o).diffeomorph_comp e
    · have h1 := (h.isRadial j).mem_iff o p hp
      simp only [hel, comp_apply, hmem] at h1 ⊢
      exact h1
    · simp only [hel, comp_apply, hmem] at hx ⊢
      exact (h.isRadial j).discrete o x hx
  · exact MOV.crosses_comp e (fun i => (hα i).contMDiff)
      (fun j => ((h.isBand j).isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl)
        fun _ => by simp).contMDiff) h.crosses_core
  · have huv' : α i u = c v := e.injective huv
    rw [MOV.velocity_comp (hα i).contMDiff e.contMDiff,
      MOV.velocity_comp h.isSmoothEmbedding_long.contMDiff e.contMDiff, ← huv']
    exact (MOV.im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (α i u) : ℂ →L[ℝ] ℂ)
      (velocity (α i) u) (velocity c v)).trans_ne
        (mul_ne_zero (MOV.det_mfderiv_ne_zero e _) (h.crosses_long i u v huv'))

/-- Upper bands carried along. -/
private theorem isUpperBands_comp {θ : M → ℂ} (h : IsUpperBands θ T φ ι a₀ θ₀ α B c δ σ) :
    IsUpperBands θ T φ ι' a₀ θ₀ (fun i => e ∘ α i) (fun j => e ∘ B j) (e ∘ c) δ σ := by
  have hmem : ∀ (k : Circle → S) (x : S), e x ∈ range (e ∘ k) ↔ x ∈ range k := fun k x => by
    rw [range_comp]
    exact Injective.mem_set_image (f := ⇑e) e.injective
  refine ⟨isRadialBands_comp e he hι h.isRadialBands, h.angle_mem, ?_, fun i => ?_, fun x => ?_,
    fun i j x u hu hx => ?_, fun i s hs hm => h.notMem_meridian i s hs ((hmem _ _).1 hm)⟩
  · have h1 : (⋃ i, range (⇑e ∘ α i))ᶜ = e '' (⋃ i, range (α i))ᶜ := by
      rw [image_compl_eq (f := ⇑e) e.bijective, image_iUnion]
      simp only [range_comp]
    rw [h1]
    exact h.isPreconnected_compl.image _ e.continuous.continuousOn
  · have h1 : ι' '' range (⇑e ∘ α i) = ι '' range (α i) := by
      rw [range_comp, ← image_comp]
      exact image_congr fun x _ => hι x
    exact h1 ▸ h.boundsSingularDisc i
  · obtain ⟨y, rfl⟩ : ∃ y, e y = x := e.surjective x
    rw [hmem, hι, h.mem_last_iff]
  · obtain ⟨y, rfl⟩ : ∃ y, e y = x := e.surjective x
    rw [hmem]
    exact h.mem_top_iff i j y u hu ((hι y).symm.trans hx)

end Bands

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} (B : BookFrame S) {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] (φ : B.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
  (hφ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det)

/-- The surface of the surgery on the binding, carried to the Riemann surface `T`. -/
abbrev carriedBook : BookFrame S :=
  { B with
    Surface := T
    topologicalSpace := inferInstance
    chartedSpace := inferInstance
    riemannSurface := inferInstance
    isOfType := B.isOfType.of_homeomorph φ.toHomeomorph
    toLevel := φ.symm.trans B.toLevel
    complexOrientation := (Diag.exists_complexPositive_orientation T).choose
    complexOrientation_eq := (Diag.exists_complexPositive_orientation T).choose_spec
    preserves := fun x => (B.preserves (φ.symm x)).comp
      (Manifold.Orientation.preservesAt_of_det_mfderiv_pos
        ((Diag.exists_complexPositive_orientation T).choose_spec x)
        (B.complexOrientation_eq (φ.symm x)) rfl (BP.det_mfderiv_symm_pos φ hφ x))
      (B.toLevel.mdifferentiable (by simp) _) (φ.symm.mdifferentiable (by simp) _)
    lower := fun i => φ ∘ B.lower i
    band := fun j => φ ∘ B.band j
    parallel := φ ∘ B.parallel
    isUpperBands := isUpperBands_comp φ hφ (fun x => congrArg B.inclusion (φ.symm_apply_apply x))
      B.isUpperBands }

/-- **Frames carried along.** -/
theorem isFrame_carriedBook {F : WindingFrame B.Surface (B.number + 1)} (hF : B.IsFrame F) :
    (carriedBook B φ hφ).IsFrame (F.transport φ hφ) := by
  obtain ⟨⟨δ, σ, hT⟩, hs₀, hband, hlong, htor, ⟨D, hlow, r, hr, hr2, hmap⟩, hfar⟩ := hF
  have hs : ∀ x, φ.symm (φ x) = x := φ.symm_apply_apply
  have hs' : ∀ x, φ (φ.symm x) = x := φ.apply_symm_apply
  have hι : ∀ x, (carriedBook B φ hφ).inclusion (φ x) = B.inclusion x := fun x =>
    congrArg B.inclusion (hs x)
  have hfix : ∀ x ∈ range ((carriedBook B φ hφ).lower (Fin.last B.number)) ∪
      upperArcs ρ (carriedBook B φ hφ).inclusion (carriedBook B φ hφ).band ∪
        (carriedBook B φ hφ).band (Fin.last B.number) '' (Icc B.angle (2 * π) ×ˢ {0}),
      φ.symm x ∈ range (B.lower (Fin.last B.number)) ∪ upperArcs ρ B.inclusion B.band ∪
        B.band (Fin.last B.number) '' (Icc B.angle (2 * π) ×ˢ {0}) := by
    rintro x ((⟨u, rfl⟩ | ⟨hx, hx'⟩) | ⟨p, hp, rfl⟩)
    · exact Or.inl (Or.inl ⟨u, (hs _).symm⟩)
    · obtain ⟨j, u, hu⟩ := mem_iUnion.1 hx'
      exact Or.inl (Or.inr ⟨hx, mem_iUnion.2 ⟨j, u, ((congrArg φ.symm hu).symm.trans (hs _)).symm⟩⟩)
    · exact Or.inr ⟨p, hp, (hs _).symm⟩
  refine ⟨⟨δ, σ, hT.transport φ hφ (funext hι)⟩, hs₀, fun j s => congrArg φ (hband j s), ?_,
    fun i p hp => ?_, ⟨⟨fun t => (φ.symm.trans (D.map t)).trans φ, ?_, ?_, fun x => ?_,
      fun t x hx => ?_⟩, ?_, r, hr, hr2, fun p s hp => ?_⟩, hfar.transport φ hφ⟩
  · show range (φ ∘ F.long) = range (φ ∘ B.parallel)
    rw [range_comp, range_comp, hlong]
  · show (carriedBook B φ hφ).inclusion (φ (F.band i.castSucc p)) ∉ _
    rw [hι]
    exact htor i p hp
  · exact φ.contMDiff.comp (D.contMDiff_map.comp
      (contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd)))
  · exact φ.contMDiff.comp (D.contMDiff_symm.comp
      (contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd)))
  · exact (congrArg φ (D.map_zero (φ.symm x))).trans (hs' x)
  · exact (congrArg φ (D.map_eq_self t _ (hfix x hx))).trans (hs' x)
  · funext i u
    show φ (F.lower i u) = φ (D.map 1 (φ.symm (φ (B.lower i u))))
    rw [hs, hlow]
    rfl
  · show F.map (φ.symm (φ (D.map 1 (φ.symm p)))) = _
    rw [hs]
    exact hmap _ s hp

end RefinedNotions.OpenBookClass

end
