/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Defs
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Inclusion
import Canon.Lemmas.Skein.MullerBasisProof.Straighten.Transverse
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.Closure.EndNumbering
import Canon.Lemmas.Surface.NormalRealisation.Exists

/-!
# A transverse end continues to a crossing arc of the closure

An arc of a glued space which ends transversally on a boundary side is, read in a chart of the
closure in which this side is a line, a curve with a smooth extension beyond its end.  A short
piece of the extension, run through by the whole line, crosses the side and meets no other edge.

## Main statement

* `Skein.MullerSmoothing.IsTransverseEnd.exists_crossingArc`: the crossing arc.
-/

universe u t

open scoped Manifold ContDiff Topology
open Set Skein.KRel Surface Surface.ClosurePattern Surface.IdealRealization

noncomputable section

namespace Skein.MullerSmoothing

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {m : ℕ}

/-- **A crossing arc at a transverse end.**  An arc which ends transversally on a boundary side
is, read from this end, the beginning of a crossing arc of the closure. -/
theorem IsTransverseEnd.exists_crossingArc (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {γ : Fin m → ℝ → IdealRealization side₀} {q : Fin m × Bool}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ q.1) (Icc 0 1))
    (h : IsTransverseEnd (orientation (side := side₀)) γ q) {b : BoundarySide side₀}
    (hb : IdealTriangulation.arcEnd γ q 0 ∈ sideSet b) :
    ∃ (w : ℝ → IdealRealization P.side) (δ : ℝ), 0 < δ ∧
      (P.triangulation hsurj).IsCrossingArc w ∧
        ∀ x ∈ Icc (0 : ℝ) δ, w x = P.incl (IdealTriangulation.arcEnd γ q x) := by
  classical
  obtain ⟨ψ, w₀, X, Y, hψ, hw₀, hX, hY, hX0, hX', hwin⟩ := h
  have harc : ∀ x, IdealTriangulation.arcEnd γ q x = γ q.1 (fromEnd q.2 x) := by
    intro x
    rcases q with ⟨k, e⟩
    cases e <;> simp [IdealTriangulation.arcEnd]
  set lam := P.triangulation hsurj
  have := lam.finite_edges
  have hsm := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  have hbl : BoundarylessManifold (𝓡∂ 2) (IdealRealization P.side) :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty P.boundary_eq_empty
  set l : P.Label := Label.old (side₀ b.1.1 b.1.2)
  have hedge : ∀ z ∈ sideSet b, P.incl z ∈ lam.edgeSet l := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Sum.inl b.1.1, b.1.2, x, rfl, hx, rfl⟩
  set p := P.incl (IdealTriangulation.arcEnd γ q 0) with hp
  set Z : Set (IdealRealization P.side) := ⋃ e' : {e' : P.Label // e' ≠ l}, lam.edgeSet e'.1
  have hZc : IsClosed Z := isClosed_iUnion_of_finite fun e' => lam.isClosed_edgeSet e'.1
  have hpZ : p ∉ Z := fun hz => by
    obtain ⟨e', he'⟩ := mem_iUnion.1 hz
    exact Set.disjoint_left.1 (lam.edgeSet_disjoint e'.2) he' (hedge _ hb)
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hl : ¬ lam.IsBoundaryEdge l := IdealTriangulation.not_isBoundaryEdge_of_boundaryless l
  obtain ⟨κ, hpκ, hκp, hκZ, hκt, hκs, hκsymm, -, hκW⟩ :=
    (hsm.isWallCurve_edgeSet hl).exists_openPartialHomeomorph hE (hedge _ hb)
      (hZc.isOpen_compl.mem_nhds hpZ)
  have hright : ∀ v, κ (κ.symm v) = v := fun v => κ.right_inv (by rw [hκt]; exact mem_univ v)
  have hsrc : ∀ v, κ.symm v ∈ κ.source := fun v => κ.map_target (by rw [hκt]; exact mem_univ v)
  -- the chart of the closure read in the chart at the boundary
  set x₀ : EuclideanHalfSpace 2 := HalfPlaneBand.pt (X 0) (Y 0) with hx₀
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) w₀ := ⟨le_rfl, hw₀.le⟩
  have hψ0 : P.incl (ψ x₀) = p := by
    rw [hp, harc 0, (hwin 0 h00).2, halfPlanePt_eq_pt]
  have hκat : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) κ p :=
    (hκs.contMDiffAt (κ.open_source.mem_nhds hpκ)).mdifferentiableAt (by simp)
  have hinclat : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) P.incl (ψ x₀) :=
    P.contMDiff_incl.mdifferentiableAt (by simp)
  have hψat : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ x₀ := hψ.1.mdifferentiableAt (by simp)
  set H : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2) := fun x => κ (P.incl (ψ x)) with hH
  set A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) H x₀ with hA
  have hHat : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) H x₀ :=
    (hψ0.symm ▸ hκat).comp x₀ (hinclat.comp x₀ hψat)
  have hAsurj : Function.Surjective A := by
    have hκi : Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) κ p) := by
      have h1 := mfderiv_comp p (hκsymm.mdifferentiableAt (by simp) (x := κ p)) hκat
      have h2 : (κ.symm ∘ κ) =ᶠ[𝓝 p] id := by
        filter_upwards [κ.open_source.mem_nhds hpκ] with z hz using κ.left_inv hz
      rw [h2.mfderiv_eq, mfderiv_id] at h1
      intro v v' hvv
      have h3 : ∀ z, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) κ.symm (κ p)
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) κ p z) = z := fun z =>
        (DFunLike.congr_fun h1 z).symm
      rw [← h3 v, ← h3 v', hvv]
    have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) H x₀ =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) κ p).comp
          ((mfderiv (𝓡∂ 2) (𝓡∂ 2) P.incl (ψ x₀)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x₀)) := by
      rw [← mfderiv_comp x₀ hinclat hψat, ← hψ0]
      exact mfderiv_comp x₀ (hψ0.symm ▸ hκat) (hinclat.comp x₀ hψat)
    have hinj : Function.Injective A := by
      intro v v' hvv
      rw [hA, h1] at hvv
      exact (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hψ.2.1 x₀).1
        (P.mfderiv_incl_injective _ (hκi hvv))
    exact LinearMap.surjective_of_injective (f := A.toLinearMap) hinj
  -- the derivative of `H` along a curve of the half-plane
  have hchain : ∀ {D : Set ℝ} {τ₀ : ℝ} {X₁ Y₁ : ℝ → ℝ}, τ₀ ∈ D → ContDiff ℝ ∞ X₁ →
      ContDiff ℝ ∞ Y₁ → (∀ τ ∈ D, 0 ≤ X₁ τ) → HalfPlaneBand.pt (X₁ τ₀) (Y₁ τ₀) = x₀ →
      HasDerivWithinAt (fun τ => H (HalfPlaneBand.pt (X₁ τ) (Y₁ τ)))
        (A (HalfPlaneBand.planeMap
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv X₁ τ₀))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv Y₁ τ₀)) (1 : ℝ))) D τ₀ := by
    intro D τ₀ X₁ Y₁ hτ hX₁ hY₁ hnn hx
    have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasFDerivWithinAt f
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f τ₀)) D τ₀ := fun hf =>
      (hf.differentiable (by simp) τ₀).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
    have hq := HalfPlaneBand.hasMFDerivWithinAt_pt hτ (hd hX₁) (hd hY₁) hnn
    have hh : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) H
        (HalfPlaneBand.pt (X₁ τ₀) (Y₁ τ₀)) A := by
      rw [hx]
      exact hHat.hasMFDerivAt
    have h1 := hh.comp_hasMFDerivWithinAt τ₀ hq
    have h2 : HasFDerivWithinAt (H ∘ fun τ => HalfPlaneBand.pt (X₁ τ) (Y₁ τ))
        (A.comp (HalfPlaneBand.planeMap
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv X₁ τ₀))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv Y₁ τ₀)))) D τ₀ :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
    exact h2.hasDerivWithinAt
  -- the chart is flat along the boundary line
  have he₁ : A (HalfPlaneBand.planeMap
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) (1 : ℝ)) 0 = 0 := by
    have h1 := hchain (D := univ) (τ₀ := Y 0) (X₁ := fun _ => 0) (Y₁ := id) (mem_univ _)
      contDiff_const contDiff_id (fun _ _ => le_rfl) (by rw [hx₀, hX0]; rfl)
    simp only [deriv_const, deriv_id] at h1
    rw [hasDerivWithinAt_univ] at h1
    have h2 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt (Y 0) h1
    have hbd : ψ x₀ ∈ (𝓡∂ 2).boundary (IdealRealization side₀) := by
      rw [hψ.2.2.2, hx₀, HalfPlaneBand.pt_val_zero, hX0, max_self]
    have hev : (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∘
        (fun τ => H (HalfPlaneBand.pt 0 (id τ))) =ᶠ[𝓝 (Y 0)] fun _ => 0 := by
      have hc : ContinuousAt (fun τ => P.incl (ψ (HalfPlaneBand.pt 0 τ))) (Y 0) :=
        (P.contMDiff_incl.continuous.comp (hψ.1.continuous.comp
          ((HalfPlaneBand.contMDiffOn_pt (n := ∞) (T := univ) contDiff_const.contDiffOn
            contDiff_id.contDiffOn fun _ _ => le_rfl).continuousOn.comp_continuous continuous_id
              fun _ => mem_univ _))).continuousAt
      filter_upwards [hc.preimage_mem_nhds (κ.open_source.mem_nhds (by
        show P.incl (ψ (HalfPlaneBand.pt 0 (Y 0))) ∈ κ.source
        rw [show HalfPlaneBand.pt 0 (Y 0) = x₀ by rw [hx₀, hX0], hψ0]
        exact hpκ))] with τ hτ
      obtain ⟨b', hb'⟩ := mem_iUnion.1 (boundary_eq_iUnion_sideSet (side₀ := side₀) ▸
        ((hψ.2.2.2 (HalfPlaneBand.pt 0 τ)).2 (by rw [HalfPlaneBand.pt_val_zero, max_self])))
      have he : P.incl (ψ (HalfPlaneBand.pt 0 τ)) ∈ lam.edgeSet
          (Label.old (side₀ b'.1.1 b'.1.2)) := by
        obtain ⟨x, hx, hxe⟩ := hb'
        rw [← hxe]
        exact ⟨Sum.inl b'.1.1, b'.1.2, x, rfl, hx, rfl⟩
      by_cases hll : Label.old (side₀ b'.1.1 b'.1.2) = l
      · exact (hκW _ hτ).1 (hll ▸ he)
      · exact absurd (mem_iUnion.2 ⟨⟨_, hll⟩, he⟩) (hκZ hτ)
    exact h2.unique ((hasDerivAt_const (Y 0) (0 : ℝ)).congr_of_eventuallyEq hev)
  -- the coordinates of the arc in the chart of the closure
  obtain ⟨r, hr, hrs⟩ := exists_pos_forall_Icc_of_eventually
    (((P.contMDiff_incl.continuous.comp (hψ.1.continuous.comp (continuous_halfPlanePt.comp
      (hX.continuous.prodMk hY.continuous)))).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (κ.open_source.mem_nhds (by
          show P.incl (ψ (halfPlanePt (X 0) (Y 0))) ∈ κ.source
          rw [halfPlanePt_eq_pt, ← hx₀, hψ0]
          exact hpκ)))
  set w₁ : ℝ := min w₀ r with hw₁def
  have hw₁ : 0 < w₁ := lt_min hw₀ hr
  have hw₁r : w₁ ≤ r := min_le_right _ _
  have hw₁w : w₁ ≤ w₀ := min_le_left _ _
  set f : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => H (HalfPlaneBand.pt (X τ) (Y τ)) with hf
  have hfs : ContDiffOn ℝ ∞ f (Icc 0 w₁) := by
    refine contMDiffOn_iff_contDiffOn.1 (hκs.comp ((P.contMDiff_incl.comp hψ.1).comp_contMDiffOn
      (HalfPlaneBand.contMDiffOn_pt hX.contDiffOn hY.contDiffOn fun τ hτ =>
        (hwin τ ⟨hτ.1, hτ.2.trans hw₁w⟩).1)) fun τ hτ => ?_)
    have h1 := hrs τ ⟨hτ.1, hτ.2.trans hw₁r⟩
    show P.incl (ψ (HalfPlaneBand.pt (X τ) (Y τ))) ∈ κ.source
    rw [← halfPlanePt_eq_pt]
    exact h1
  have hfc : ∀ i, ContDiffOn ℝ ∞ (fun τ => f τ i) (Icc 0 w₁) := fun i =>
    (contDiff_euclideanCoord i).comp_contDiffOn hfs
  obtain ⟨F₀, hF₀, hF₀e⟩ := KRel.exists_contDiff_extension_Icc hw₁ (hfc 0)
  obtain ⟨F₁, hF₁, hF₁e⟩ := KRel.exists_contDiff_extension_Icc hw₁ (hfc 1)
  have h0w₁ : (0 : ℝ) ∈ Icc (0 : ℝ) w₁ := ⟨le_rfl, hw₁.le⟩
  have hf0 : f 0 = 0 := by
    show κ (P.incl (ψ x₀)) = 0
    rw [hψ0, hκp]
  have hF00 : F₀ 0 = 0 := by rw [hF₀e 0 h0w₁, hf0]; rfl
  -- the coordinate across the side has non-zero derivative
  have hF' : deriv F₀ 0 ≠ 0 := by
    intro h0
    have h1 := hchain (D := Icc 0 w₁) h0w₁ hX hY (fun τ hτ => (hwin τ ⟨hτ.1, hτ.2.trans hw₁w⟩).1)
      hx₀.symm
    have h2 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt (0 : ℝ) h1
    have h3 : HasDerivWithinAt F₀ 0 (Icc 0 w₁) 0 := by
      have := (hF₀.differentiable (by simp) 0).hasDerivAt
      rw [h0] at this
      exact this.hasDerivWithinAt
    have h4 := (uniqueDiffOn_Icc hw₁ 0 h0w₁).eq_deriv _ h2
      (h3.congr (fun τ hτ => (hF₀e τ hτ).symm) (hF₀e 0 h0w₁).symm)
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    set e₁ : EuclideanSpace ℝ (Fin 2) := HalfPlaneBand.planeMap
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) (1 : ℝ)
    have hdec : ∀ v : EuclideanSpace ℝ (Fin 2), v = v 0 • e₀ + v 1 • e₁ := by
      intro v
      ext i
      fin_cases i <;>
        simp [e₀, e₁, HalfPlaneBand.planeMap_apply_zero, HalfPlaneBand.planeMap_apply_one]
    have hA0 : ∀ v, A v 0 = v 0 * A e₀ 0 := fun v => by
      have he : A e₁ 0 = 0 := he₁
      conv_lhs => rw [hdec v]
      rw [map_add, map_smul, map_smul]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he, mul_zero, add_zero]
    have hAe : A e₀ 0 = 0 := by
      have h5 : A (HalfPlaneBand.planeMap
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv X 0))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv Y 0)) (1 : ℝ)) 0 = 0 := h4
      rw [hA0, HalfPlaneBand.planeMap_apply_zero] at h5
      simpa [hX'] using h5
    obtain ⟨v, hv⟩ := hAsurj e₀
    have h6 := hA0 v
    rw [hv, hAe, mul_zero] at h6
    simp [e₀] at h6
  obtain ⟨r', hr', hr'd⟩ := Metric.eventually_nhds_iff.1
    ((hF₀.continuous_deriv (by simp)).continuousAt.eventually_ne hF')
  set η : ℝ := r' / 2 with hη
  have hηpos : 0 < η := by positivity
  have hdη : ∀ x ∈ Icc (-η) η, deriv F₀ x ≠ 0 := fun x hx => hr'd (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2])
  have hinjF : InjOn F₀ (Icc (-η) η) := injOn_Icc_of_deriv_ne_zero hF₀ hdη
  -- the whole line runs through a short piece
  set a : ℝ := η / 4 with ha
  have hapos : 0 < a := by positivity
  set σ : ℝ → ℝ := fun x => a * compressLine 1 (x / a) with hσ
  have hσs : ContDiff ℝ ∞ σ :=
    contDiff_const.mul ((contDiff_compressLine 1).comp (contDiff_id.div_const a))
  have hση : ∀ x, σ x ∈ Icc (-η) η := fun x => by
    have h1 := abs_lt.1 (abs_compressLine_lt one_pos (x / a))
    constructor <;> simp only [hσ] <;> nlinarith [h1.1, h1.2, show η = a * 4 by rw [ha]; ring]
  have hσd : ∀ x, 0 < deriv σ x := fun x => by
    have hd := (((contDiff_compressLine 1).differentiable (by simp) (x / a)).hasDerivAt.comp x
      ((hasDerivAt_id x).div_const a)).const_mul a
    rw [show σ = fun x => a * (compressLine 1 ∘ fun x => id x / a) x from rfl, hd.deriv]
    exact mul_pos hapos (mul_pos (deriv_compressLine_pos one_pos _) (by positivity))
  have hσinj : Function.Injective σ := (strictMono_of_deriv_pos hσd).injective
  have hσid : ∀ x, |x| ≤ 3 * a → σ x = x := fun x hx => by
    simp only [hσ]
    rw [compressLine_of_abs_le one_pos
        (by rw [abs_div, abs_of_pos hapos, div_le_iff₀ hapos]; linarith)]
    field_simp
  have hσ0 : σ 0 = 0 := hσid 0 (by rw [abs_zero]; positivity)
  set G : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => !₂[F₀ (σ x), F₁ (σ x)] with hG
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hF₀.comp hσs
    · exact hF₁.comp hσs
  set w : ℝ → IdealRealization P.side := fun x => κ.symm (G x) with hw
  have hκw : ∀ x, κ (w x) 0 = F₀ (σ x) := fun x => by rw [hw, hright]; rfl
  have hwsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ w := hκsymm.comp hGs.contMDiff
  have hmeet : ∀ x e', w x ∈ lam.edgeSet e' → e' = l ∧ x = 0 := by
    intro x e' hx
    have hee : e' = l := by
      by_contra hne
      exact hκZ (hsrc _) (mem_iUnion.2 ⟨⟨e', hne⟩, hx⟩)
    refine ⟨hee, hσinj ?_⟩
    rw [hσ0]
    refine hinjF (hση x) ⟨by linarith, hηpos.le⟩ ?_
    rw [hF00, ← hκw]
    exact (hκW (w x) (hsrc _)).1 (hee ▸ hx)
  set φ : IdealRealization P.side → ℝ := fun z => κ z 0 with hφ
  have hφsm : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ φ κ.source :=
    (contDiff_euclideanCoord 0).contMDiff.comp_contMDiffOn hκs
  have hφw : φ ∘ w = F₀ ∘ σ := funext hκw
  have hφd : ∀ x, HasDerivAt (φ ∘ w) (deriv F₀ (σ x) * deriv σ x) x := fun x => by
    rw [hφw]
    exact (hF₀.differentiable (by simp) (σ x)).hasDerivAt.comp x
      (hσs.differentiable (by simp) x).hasDerivAt
  refine ⟨w, min w₁ (3 * a), lt_min hw₁ (by positivity), ⟨hwsm, fun x h0 => ?_, fun t e' hte => ?_,
    fun x hx e' hxe => hx (hmeet x e' hxe).2⟩, fun x hx => ?_⟩
  · have hκat' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) φ (w x) :=
      (hφsm.contMDiffAt (κ.open_source.mem_nhds (hsrc _))).mdifferentiableAt (by simp)
    have hc := mfderiv_comp x hκat' (hwsm.mdifferentiableAt (by simp) (x := x))
    rw [h0, mfderiv_eq_fderiv, (hφd x).hasFDerivAt.fderiv] at hc
    have h2 := DFunLike.congr_fun hc (1 : ℝ)
    have h3 : (1 : ℝ) * (deriv F₀ (σ x) * deriv σ x) = 0 :=
      h2.trans (map_zero (mfderiv (𝓡∂ 2) 𝓘(ℝ) φ (w x)))
    rw [one_mul] at h3
    exact mul_ne_zero (hdη _ (hση x)) (hσd x).ne' h3
  · obtain ⟨rfl, rfl⟩ := hmeet t e' hte
    refine ⟨κ.source, κ.open_source.mem_nhds (hsrc _), φ, hφsm, ?_, _,
      mul_ne_zero (hdη _ (hση 0)) (hσd 0).ne', hφd 0⟩
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      exact ⟨hzs, (hκW z hzs).1 hz⟩
    · rintro ⟨hzs, hz⟩
      exact ⟨(hκW z hzs).2 hz, hzs⟩
  · have hxa : σ x = x := hσid x (by rw [abs_of_nonneg hx.1]; exact hx.2.trans (min_le_right _ _))
    have hx₁ : x ∈ Icc (0 : ℝ) w₁ := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
    have hGx : G x = f x := by
      ext i
      fin_cases i
      · show F₀ (σ x) = _
        rw [hxa, hF₀e x hx₁]
        rfl
      · show F₁ (σ x) = _
        rw [hxa, hF₁e x hx₁]
        rfl
    have hsrcx : P.incl (ψ (HalfPlaneBand.pt (X x) (Y x))) ∈ κ.source := by
      have := hrs x ⟨hx.1, hx.2.trans ((min_le_left _ _).trans hw₁r)⟩
      rw [← halfPlanePt_eq_pt]
      exact this
    show κ.symm (G x) = _
    rw [hGx, harc x, (hwin x ⟨hx.1, hx.2.trans ((min_le_left _ _).trans hw₁w)⟩).2,
        halfPlanePt_eq_pt]
    exact κ.left_inv hsrcx

end Skein.MullerSmoothing
