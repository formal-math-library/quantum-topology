/-
A path of perturbations off the wall, and the wall along frames with one direction.
-/
import Canon.Lemmas.Manifold.FrameHodge.Betti
import Canon.Lemmas.SeibergWitten.ClosedTwoForms
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsOrientation

/-!
# A path of perturbations off the wall

A reducible monopole exists exactly when the form `area - η`, with `area` the pull-back of the
area form of the sphere by the direction of the field, is orthogonal to the harmonic forms, and
this does not depend on the frame as long as the direction is the same.  When the harmonic forms
have dimension at least two the wall is avoided by a path between any two perturbations off it.

## Main results

* `SeibergWitten.restrictedPerturbations_eq_of_direction_eq`: frames with one direction.
* `SeibergWitten.exists_reducible_iff_wallCoord`: the wall in harmonic coordinates.
* `SeibergWitten.exists_perturbationPath`: the path.
-/

open Set MeasureTheory Quaternion Manifold Matrix
open Manifold.FrameHodge Manifold.SobolevEmbedding
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x} {u u' : (x : M) → TangentSpace I x}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  [T2Space M] [CompactSpace M] in
/-- In two frames in which two fields have one direction the curvature is one two-form. -/
theorem curvature_of_frames_of_direction_eq (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdir : direction he' u' = direction he u)
    (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    curvature he' u' x (fun m => ∑ n, frameMatrix he e' x m n * a n)
        (fun i j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * a l
          + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * da k l)) i j =
      ∑ k, ∑ l, frameMatrix he e' x i k * frameMatrix he e' x j l *
        curvature he u x a da k l := by
  have h1 := frameExteriorDerivative_of_frames he he' a da i j x
  have h2 : direction he' u' x ⬝ᵥ (frameDeriv e' i (direction he' u') x ⨯₃
        frameDeriv e' j (direction he' u') x) =
      ∑ k, ∑ l, frameMatrix he e' x i k * frameMatrix he e' x j l *
        (direction he u x ⬝ᵥ (frameDeriv e k (direction he u) x ⨯₃
            frameDeriv e l (direction he u) x)) := by
    rw [hdir, frameDeriv_eq_sum_frameMatrix_smul he e' i, frameDeriv_eq_sum_frameMatrix_smul he e' j,
      dotProduct_cross_sum_smul_sum_smul]
  unfold curvature
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => (mul_sub _ _ _).symm

/-- **A reducible monopole in a second frame with the same direction.** -/
theorem exists_reducible_of_direction_eq (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdir : direction he' u' = direction he u)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0) :
    ∃ a' : ↥(frameSobolevJets (Fin 3 → ℝ) he'), ∀ᵐ x ∂frameVolume e', ∀ i : Fin 3,
      curvature he' u' x (a'.1 x).1 (a'.1 x).2 (i + 1) (i + 2)
        + η x ![e' (i + 1) x, e' (i + 2) x] = 0 := by
  obtain ⟨a, ha⟩ := h
  have hswap : ∀ (x : M) (v w : TangentSpace I x), η x ![w, v] = -η x ![v, w] := by
    intro x v w
    have h1 := (η x).map_swap ![v, w] (i := 0) (j := 1) (by decide)
    have h2 : ![v, w] ∘ (Equiv.swap (0 : Fin 2) 1) = ![w, v] := by
      funext i
      fin_cases i <;> simp
    rw [h2] at h1
    exact h1
  have hall : ∀ᵐ x ∂frameVolume e, ∀ k l : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 k l + η x ![e k x, e l x] = 0 := by
    filter_upwards [ha] with x hx
    exact eq_zero_of_cyclic
      (F := fun k l => curvature he u x (a.1 x).1 (a.1 x).2 k l + η x ![e k x, e l x])
      (fun k l => by
        rw [curvature_swap he u x _ _ k l, hswap x (e k x) (e l x)]
        ring) hx
  obtain ⟨a', ha', hae⟩ := exists_mem_frameSobolevJets_sum_frameMatrix_mul he he' a.2
  refine ⟨⟨a', ha'⟩, ?_⟩
  filter_upwards [hae, (frameVolume_absolutelyContinuous_of_frames he he').ae_le hall]
    with x hx hx2 i
  rw [hx]
  simp only
  rw [curvature_of_frames_of_direction_eq he he' hdir x]
  conv_lhs =>
    rw [← sum_frameMatrix_smul he e' (i + 1) x, ← sum_frameMatrix_smul he e' (i + 2) x]
  rw [apply_sum_smul_sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← mul_add, hx2 k l, mul_zero]

/-- **The restricted perturbations of two frames with one direction are the same.** -/
theorem restrictedPerturbations_eq_of_direction_eq (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdir : direction he' u' = direction he u) (k : ℕ) :
    restrictedPerturbations he' u' k = restrictedPerturbations he u k := by
  ext η
  refine and_congr (by rw [closedTwoForms_eq_of_frames he he' k]) (not_congr ?_)
  exact ⟨exists_reducible_of_direction_eq he' he hdir.symm,
    exists_reducible_of_direction_eq he he' hdir⟩

/-- The components of `area - η`, where `area` is the pull-back of the area form of the sphere
by the direction of the field. -/
def wallForm (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) : Fin 3 → ℝ := fun k =>
  areaComponent e (direction he u) (k + 1) (k + 2) x - η x ![e (k + 1) x, e (k + 2) x]

/-- The pairing of `area - η` with a one-form. -/
def wallCoord (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (b : M → Fin 3 → ℝ) : ℝ :=
  ∫ x, ∑ k, wallForm he u η x k * b x k ∂frameVolume e

/-- The form `area - η` is square integrable and closed. -/
theorem memLp_wallForm_and_closed (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) :
    MemLp (wallForm he u η) 2 (frameVolume e) ∧
      ∀ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g →
        ∫ x, ∑ i, frameDeriv e i g x * wallForm he u η x i ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := contMDiff_direction he u hu hu0
  have hA : ∀ i : Fin 3, ContMDiff I 𝓘(ℝ) ∞
      (areaComponent e (direction he u) (i + 1) (i + 2)) := fun i =>
    contMDiff_areaComponent he hn _ _
  refine ⟨memLp_pi_iff.2 fun i => ((hA i).continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).sub (hη.1 _ _).memLp, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := hη.2 g hg (HasCompactSupport.of_compactSpace _)
  obtain ⟨h3, h4⟩ := integral_sum_frameDeriv_mul_eq_zero he hg hA fun x =>
    sum_frameDeriv_areaComponent he hn
      (Filter.Eventually.of_forall fun y => dotProduct_direction_self he u (hu0 y))
  have hfun : (fun x => ∑ i, frameDeriv e i g x * wallForm he u η x i) = fun x =>
      ∑ i, frameDeriv e i g x * areaComponent e (direction he u) (i + 1) (i + 2) x -
        ∑ i : Fin 3, frameDeriv e i g x * η x ![e (i + 1) x, e (i + 2) x] := by
    funext x
    simp only [wallForm, mul_sub, Finset.sum_sub_distrib]
  rw [hfun, integral_sub h3 h1, h2, h4, sub_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- A gauge field has curvature `-η` exactly where the exterior derivative of its form is
`area - η`. -/
theorem curvature_add_eq_zero_iff (he : IsLocalFrameOn I E ∞ e univ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) (a : Fin 3 → ℝ)
    (da : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    curvature he u x a da (i + 1) (i + 2) + η x ![e (i + 1) x, e (i + 2) x] = 0 ↔
      imCoord i (signatureAt he x (imQCLM a, fun j => imQCLM (da j))) =
        wallForm he u η x i := by
  rw [imCoord_signatureAt]
  simp only [reCoord_imQCLM, imCoord_imQCLM, zero_add, wallForm, curvature, areaComponent]
  constructor <;> intro h <;> linarith

/-- **The wall in harmonic coordinates.** -/
theorem exists_reducible_iff_wallCoord (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) :
    (∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0) ↔
      ∀ b ∈ harmonicForms he, wallCoord he u η b = 0 := by
  obtain ⟨hκ, hκcl⟩ := memLp_wallForm_and_closed he hu hu0 hη
  constructor
  · rintro ⟨a, ha⟩ b hb
    obtain ⟨hbs, hSb⟩ := contMDiff_and_signature_eq_zero hb
    obtain ⟨Q', hQ'⟩ := exists_jetComp he imQCLM
    have h := integral_inner_signatureAt he (Q' a) (contMDiff_imQCLM hbs)
    simp only [hSb, inner_zero_right, integral_zero] at h
    rw [wallCoord, ← h]
    refine integral_congr_ae ?_
    filter_upwards [ha, hQ' a] with x hx hQ
    simp only [inner_eq_coord, reCoord_imQCLM, imCoord_imQCLM, mul_zero, zero_add, hQ]
    exact Finset.sum_congr rfl fun i _ => by rw [← (curvature_add_eq_zero_iff he η x _ _ i).1 (hx i)]
  · intro horth
    have hy : MemLp (fun x => imQCLM (wallForm he u η x)) 2 (frameVolume e) :=
      imQCLM.comp_memLp' hκ
    obtain ⟨v, q, hq, hSq, hv⟩ := exists_signature_decomposition he hy
    -- the part in the kernel vanishes
    obtain ⟨-, hqb⟩ := frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hq hSq
    have hq0 : ∀ x, q x = 0 := by
      refine eq_zero_of_integral_inner_self he hq.continuous ?_
      have h := integral_inner_signatureAt he v hq
      simp only [hSq, inner_zero_right, integral_zero] at h
      have h' : ∫ x, ⟪imQCLM (wallForm he u η x), q x⟫ ∂frameVolume e = 0 := by
        rw [← horth _ hqb, wallCoord]
        exact integral_congr_ae (ae_of_all _ fun x => by
          simp [inner_eq_coord])
      rw [← h', ← sub_zero (∫ x, ⟪imQCLM (wallForm he u η x), q x⟫ ∂frameVolume e), ← h,
        ← integral_sub (integrable_inner_continuous he hy hq.continuous)
          (integrable_inner_continuous he (memLp_signatureAt he v) hq.continuous)]
      exact integral_congr_ae (hv.mono fun x hx => by
        simp only [← hx, inner_add_left, add_sub_cancel_left])
    have hv' : ∀ᵐ x ∂frameVolume e,
        signatureAt he x (v.1 x) = imQCLM (wallForm he u η x) := by
      filter_upwards [hv] with x hx
      rwa [hq0 x, add_zero] at hx
    -- the differential of the function part is harmonic
    obtain ⟨R', hR'⟩ := exists_jetComp he rePart
    have hwm : MemLp (fun x => imQCLM fun l => reCoord ((v.1 x).2 l)) 2 (frameVolume e) :=
      (memLp_congr_ae ((hR' v).mono fun x hx => by rw [hx, signatureAt_rePart])).1
        (memLp_signatureAt he (R' v))
    have hgrad : ∀ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g →
        ∫ x, ⟪imQCLM fun l => reCoord ((v.1 x).2 l), imQCLM fun l => frameDeriv e l g x⟫
          ∂frameVolume e = 0 := fun g hg => by
      rw [integral_inner_realDeriv_frameDeriv he v hg, ← hκcl g hg]
      exact integral_congr_ae (hv'.mono fun x hx => by
        simp [hx, inner_eq_coord, mul_comm])
    have hdm : MemLp (fun x l => reCoord ((v.1 x).2 l)) 2 (frameVolume e) := by
      refine memLp_pi_iff.2 fun l => ?_
      simpa [Function.comp_def] using (imCoord l).comp_memLp' hwm
    obtain ⟨b, hb, hdb⟩ := exists_mem_harmonicForms_ae_eq he hdm fun φ hφ => by
      have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => imCoords (φ x) :=
        imCoords.contMDiff.comp hφ
      have hg : ContMDiff I 𝓘(ℝ) ∞ fun x => reCoord (φ x) := reCoord.contMDiff.comp hφ
      have hsig : ∀ x, ⟪imQCLM fun l => reCoord ((v.1 x).2 l), signature he φ x⟫ =
          ⟪imQCLM fun l => reCoord ((v.1 x).2 l),
              imQCLM fun l => frameCurl he (fun i y => imCoords (φ y) i) l x⟫ +
            ⟪imQCLM fun l => reCoord ((v.1 x).2 l),
              imQCLM fun l => frameDeriv e l (fun y => reCoord (φ y)) x⟫ := fun x => by
        rw [signature_eq_mk he (hφ.mdifferentiableAt (by simp))]
        simp only [inner_eq_coord, reCoord_mk, imCoord_mk, reCoord_imQCLM, imCoord_imQCLM,
          imCoords_apply, zero_mul, zero_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [integral_congr_ae (ae_of_all _ hsig), integral_add
        (integrable_inner_continuous he hwm
          (contMDiff_imQCLM (contMDiff_frameCurl_pi he hc)).continuous)
        (integrable_inner_continuous he hwm
          (contMDiff_imQCLM (contMDiff_frameDeriv_pi he hg)).continuous),
        integral_inner_realDeriv_frameCurl he v hc, hgrad _ hg, add_zero]
    obtain ⟨hbs, hSb⟩ := contMDiff_and_signature_eq_zero hb
    obtain ⟨I', hI'⟩ := exists_jetComp he (imQCLM ∘L imCoords)
    have hb0 : ∀ x, imQCLM (b x) = 0 := by
      refine eq_zero_of_integral_inner_self he (contMDiff_imQCLM hbs).continuous ?_
      have hsplit : ∀ᵐ x ∂frameVolume e, ⟪imQCLM (b x), imQCLM (b x)⟫ =
          ⟪signatureAt he x (v.1 x), imQCLM (b x)⟫ -
            ⟪signatureAt he x ((I' v).1 x), imQCLM (b x)⟫ := by
        filter_upwards [hdb, hI' v] with x hx hI
        rw [hI, signatureAt_eq_add he x (v.1 x), inner_add_left, add_sub_cancel_right,
          signatureAt_rePart]
        exact congrArg (fun p => ⟪imQCLM p, imQCLM (b x)⟫) hx.symm
      have h0 := integral_inner_signatureAt he (I' v) (contMDiff_imQCLM hbs)
      simp only [hSb, inner_zero_right, integral_zero] at h0
      rw [integral_congr_ae hsplit, integral_sub
        (integrable_inner_continuous he (memLp_signatureAt he v) (contMDiff_imQCLM hbs).continuous)
        (integrable_inner_continuous he (memLp_signatureAt he (I' v))
          (contMDiff_imQCLM hbs).continuous), h0, sub_zero, ← horth b hb, wallCoord]
      exact integral_congr_ae (hv'.mono fun x hx => by simp [hx, inner_eq_coord])
    obtain ⟨P', hP'⟩ := exists_jetComp he imCoords
    refine ⟨P' v, ?_⟩
    filter_upwards [hP' v, hdb, hv'] with x hP hd hx i
    refine (curvature_add_eq_zero_iff he η x _ _ i).2 ?_
    have hdi : reCoord ((v.1 x).2 i) = 0 := by
      rw [show reCoord ((v.1 x).2 i) = b x i from congrFun hd i]
      simpa using congrArg (imCoord i) (hb0 x)
    have h1 := congrArg (imCoord i) hx
    rw [imCoord_signatureAt, hdi, zero_add, imCoord_imQCLM] at h1
    rw [← h1, hP, imCoord_signatureAt]
    simp

end Frames

/-- A segment with a bump in a space of dimension at least two avoids the origin. -/
theorem exists_bump_avoiding {n : ℕ} (hn : 2 ≤ n) {v₀ v₁ : Fin n → ℝ} (h₀ : v₀ ≠ 0)
    (h₁ : v₁ ≠ 0) : ∃ w : Fin n → ℝ, ∀ t : ℝ,
      (1 - t) • v₀ + t • v₁ + (t * (1 - t)) • w ≠ 0 := by
  by_cases hind : LinearIndependent ℝ ![v₀, v₁]
  · refine ⟨0, fun t h => ?_⟩
    rw [smul_zero, add_zero] at h
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hind _ _ h
    linarith
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c • v₀ = v₁ := by
      by_contra hne
      exact hind ((LinearIndependent.pair_iff' h₀).2 fun c hc => hne ⟨c, hc⟩)
    obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, w ∉ Submodule.span ℝ {v₀} := by
      by_contra! hall
      have h1 : Submodule.span ℝ {v₀} = ⊤ := eq_top_iff.2 fun x _ => hall x
      have h2 := finrank_span_singleton (K := ℝ) h₀
      rw [h1, finrank_top, Module.finrank_fin_fun] at h2
      omega
    refine ⟨w, fun t h => ?_⟩
    rw [← hc, smul_smul, ← add_smul] at h
    have hs : t * (1 - t) = 0 := by
      by_contra hne
      refine hw (Submodule.mem_span_singleton.2 ⟨-((1 - t) + t * c) / (t * (1 - t)), ?_⟩)
      rw [div_eq_inv_mul, mul_smul, neg_smul, eq_neg_of_add_eq_zero_left h, neg_neg,
        inv_smul_smul₀ hne]
    rw [hs, zero_smul, add_zero, smul_eq_zero, or_iff_left h₀] at h
    have hc0 : c ≠ 0 := fun h => h₁ (by rw [← hc, h, zero_smul])
    rcases mul_eq_zero.1 hs with ht | ht
    · subst ht
      norm_num at h
    · obtain rfl : t = 1 := by linarith
      exact hc0 (by linarith)

section Path

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- **A path of perturbations off the wall.** -/
theorem exists_perturbationPath (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M) {k : ℕ}
    {η₀ η₁ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈ restrictedPerturbations he u k) (h₁ : η₁ ∈ restrictedPerturbations he u k) :
    ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, ζ ∈ closedTwoForms he k ∧
      ∀ t : ℝ, (1 - t) • η₀ + t • η₁ + (t * (1 - t)) • ζ ∈ restrictedPerturbations he u k := by
  obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  have hn := two_le_of_two_le_bettiNumber he hb hh horth hexp
  have := isLocallyFiniteMeasure_frameVolume he
  have hs : ∀ l, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (h l) := fun l =>
    (contMDiff_and_signature_eq_zero (hh l)).1
  have hprod : ∀ {κ : M → Fin 3 → ℝ}, MemLp κ 2 (frameVolume e) → ∀ l,
      Integrable (fun x => ∑ i, κ x i * h l x i) (frameVolume e) := fun {κ} hκ l =>
    integrable_finsetSum _ fun i _ => (memLp_pi_iff.1 hκ i).integrable_mul
      (((continuous_apply i).comp (hs l).continuous).memLp_of_hasCompactSupport
        (p := 2) (HasCompactSupport.of_compactSpace _))
  set coord : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) → Fin n → ℝ :=
    fun η l => wallCoord he u η (h l)
  have hiff : ∀ {η}, η ∈ closedTwoForms he k →
      (η ∈ restrictedPerturbations he u k ↔ coord η ≠ 0) := fun {η} hη => by
    refine (and_iff_right hη).trans (not_congr ((exists_reducible_iff_wallCoord he hu hu0 hη).trans
      ⟨fun hall => funext fun l => hall _ (hh l), fun h0 b hb => ?_⟩))
    obtain ⟨hκ, -⟩ := memLp_wallForm_and_closed he hu hu0 hη
    have hfun : (fun x => ∑ i, wallForm he u η x i * b x i) = fun x => ∑ l,
        (∫ y, ∑ i, b y i * h l y i ∂frameVolume e) * ∑ i, wallForm he u η x i * h l x i := by
      funext x
      conv_lhs => rw [hexp b hb]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    rw [wallCoord, hfun, integral_finsetSum _ fun l _ => (hprod hκ l).const_mul _]
    simp only [integral_const_mul]
    exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (congrFun h0 l)
  obtain ⟨w, hw⟩ := exists_bump_avoiding hn ((hiff h₀.1).1 h₀) ((hiff h₁.1).1 h₁)
  -- the closed form whose coordinates correct the segment
  set c : M → Fin 3 → ℝ := fun x i => -∑ l, w l * h l x i
  have hcs : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => c x i := fun i =>
    (ContMDiff.sum fun l _ => contMDiff_const.mul (contMDiff_pi_space.1 (hs l) i)).neg
  have hcmem : c ∈ harmonicForms he := by
    have heq : c = -∑ l, w l • h l := by
      funext x i
      simp [c, Finset.sum_apply]
    rw [heq]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hh l))
  set ζ := frameTwoForm he c
  have hζ : ζ ∈ closedTwoForms he k := by
    refine ⟨fun i l => memFrameL2Sobolev_frameTwoForm he
      (fun m => memFrameL2Sobolev_of_contMDiff he k (hcs m)) i l, fun g hg _ => ?_⟩
    simp only [ζ, frameTwoForm_apply_succ]
    refine integral_sum_frameDeriv_mul_eq_zero he hg (κ := fun i x => c x i) hcs fun x => ?_
    have hx := ((mem_harmonicForms he).1 hcmem).2.2 x
    rwa [codifferential, neg_eq_zero] at hx
  have hζc : ∀ l, ∫ x, ∑ i, c x i * h l x i ∂frameVolume e = -w l := fun l => by
    have hfun : (fun x => ∑ i, c x i * h l x i) = fun x =>
        -∑ m, w m * ∑ i, h m x i * h l x i := by
      funext x
      simp only [c, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, neg_inj]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hfun, integral_neg, integral_finsetSum _ fun m _ => (hprod
      ((hs m).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      l).const_mul _]
    simp [integral_const_mul, horth]
  refine ⟨ζ, hζ, fun t => ?_⟩
  have hmem : (1 - t) • η₀ + t • η₁ + (t * (1 - t)) • ζ ∈ closedTwoForms he k := by
    have h12 := smul_add_smul_mem_closedTwoForms (1 - t) t h₀.1 h₁.1
    simpa using smul_add_smul_mem_closedTwoForms 1 (t * (1 - t)) h12 hζ
  refine (hiff hmem).2 fun h0 => hw t (funext fun l => ?_)
  obtain ⟨hκ₀, -⟩ := memLp_wallForm_and_closed he hu hu0 h₀.1
  obtain ⟨hκ₁, -⟩ := memLp_wallForm_and_closed he hu hu0 h₁.1
  have hc2 : MemLp c 2 (frameVolume e) :=
    (contMDiff_pi_space.2 hcs).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfun : (fun x => ∑ i,
      wallForm he u ((1 - t) • η₀ + t • η₁ + (t * (1 - t)) • ζ) x i * h l x i) = fun x =>
      (1 - t) * ∑ i, wallForm he u η₀ x i * h l x i + t * ∑ i, wallForm he u η₁ x i * h l x i
        - t * (1 - t) * ∑ i, c x i * h l x i := by
    funext x
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wallForm, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, ζ, frameTwoForm_apply_succ]
    ring
  have hl : coord ((1 - t) • η₀ + t • η₁ + (t * (1 - t)) • ζ) l =
      (1 - t) * coord η₀ l + t * coord η₁ l + t * (1 - t) * w l := by
    simp only [coord, wallCoord]
    have i01 := ((hprod hκ₀ l).const_mul (1 - t)).fun_add ((hprod hκ₁ l).const_mul t)
    rw [hfun, integral_sub i01 ((hprod hc2 l).const_mul (t * (1 - t))),
      integral_add ((hprod hκ₀ l).const_mul (1 - t)) ((hprod hκ₁ l).const_mul t),
      integral_const_mul, integral_const_mul, integral_const_mul, hζc]
    ring
  rw [congrFun h0 l] at hl
  simpa using hl.symm

end Path

end SeibergWitten

end
