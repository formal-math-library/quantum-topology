import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.EndsExtend
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The ends of an embedding with product ends

Both ends are read alike, the time being measured from the end into the bordism. Straightening the
time along the collar, or afterwards pulling the position back along the squeezed collar, keeps the
differential injective on the boundary: the time cannot decrease into the bordism.

## Main definitions

* `Canon.Bordism.IsEnd`: the product condition at one end.

## Main results

* `Canon.Bordism.IsEnd.injective_mfderiv_straightening`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold

variable {d : ℕ} {M N Z : ClosedManifold d} (W : UnorientedBordism M N)

/-- Along the collar `c` the map `ι` ends at the time `b`, into which it grows with sign `σ`, as
a product of width `η`. -/
structure IsEnd (c : Z.Collar → W.carrier) (e : Z.carrier → ℕ → ℝ) (b σ η : ℝ)
    (ι : W.carrier → (ℕ → ℝ) × ℝ) : Prop where
  isOpenEmbedding : IsOpenEmbedding c
  isLocalDiffeomorph : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c
  mul_self : σ * σ = 1
  apply_zero : ∀ z, ι (c (z, 0)) = (e z, b)
  nonneg : ∀ w, 0 ≤ σ * ((ι w).2 - b)
  product : ∀ z, ∀ u ∈ Ico 0 η, ∃ w, ι w = (e z, b + σ * u)
  slice : ∀ w, σ * ((ι w).2 - b) < η → (ι w).1 ∈ range e

variable {W} {R : ℕ} {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ} {c₀ c₁ η : ℝ}
  {ι : W.carrier → (ℕ → ℝ) × ℝ}

/-- The incoming end of a map with product ends, as an end. -/
theorem IsProductEnded.isEnd_in (h : IsProductEnded W e₀ e₁ c₀ c₁ η ι) :
    IsEnd W W.inCollar e₀ c₀ 1 η ι where
  isOpenEmbedding := W.isOpenEmbedding_inCollar
  isLocalDiffeomorph := W.isLocalDiffeomorph_inCollar
  mul_self := one_mul 1
  apply_zero := h.apply_in
  nonneg w := by linarith [(h.time_mem w).1]
  product z u hu := by
    obtain ⟨w, hw⟩ := h.product_in z (c₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨w, by rw [hw, one_mul]⟩
  slice w hw := h.slice_in w (by linarith)

/-- The outgoing end of a map with product ends, as an end with sign `-1`. -/
theorem IsProductEnded.isEnd_out (h : IsProductEnded W e₀ e₁ c₀ c₁ η ι) :
    IsEnd W W.outCollar e₁ c₁ (-1) η ι where
  isOpenEmbedding := W.isOpenEmbedding_outCollar
  isLocalDiffeomorph := W.isLocalDiffeomorph_outCollar
  mul_self := by norm_num
  apply_zero := h.apply_out
  nonneg w := by linarith [(h.time_mem w).2]
  product z u hu := by
    obtain ⟨w, hw⟩ := h.product_out z (c₁ - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ⟨w, by rw [hw]; ring_nf⟩
  slice w hw := h.slice_out w (by linarith)

namespace IsEnd

variable {c : Z.Collar → W.carrier} {e : Z.carrier → ℕ → ℝ} {b σ : ℝ}

/-- Beyond the bound of the map the end embedding vanishes. -/
theorem eq_zero (h : IsEnd W c e b σ η ι) (hi : IsImmersedIn W R ι) (z : Z.carrier) (j : ℕ)
    (hj : R ≤ j) : e z j = 0 := by
  simpa [h.apply_zero z] using hi.eq_zero (c (z, 0)) j hj

/-- The time at the end is attained only on the boundary. -/
theorem eq_of_time_eq (h : IsEnd W c e b σ η ι) (hι : Injective ι) (hη : 0 < η) {w : W.carrier}
    (hw : (ι w).2 = b) : ∃ z, c (z, 0) = w := by
  obtain ⟨z, hz⟩ := h.slice w (by simpa [hw] using hη)
  exact ⟨z, hι (by rw [h.apply_zero, hz, ← hw])⟩

/-- In the collar, the map with time moved towards unit speed by `k` and position read at the
collar coordinate scaled by `θ`. -/
def straightening (R : ℕ) (c : Z.Collar → W.carrier) (ι : W.carrier → (ℕ → ℝ) × ℝ)
    (b σ θ k : ℝ) (p : Z.Collar) : (Fin R → ℝ) × ℝ :=
  ((truncate R (ι (c (collarSqueeze θ p)))).1,
    (1 - k) * (ι (c p)).2 + k * (b + σ * halfLineCoord p.2))

/-- With one of the two straightenings complete, the differential on the boundary is injective. -/
theorem injective_mfderiv_straightening (h : IsEnd W c e b σ η ι)
    (hi : IsImmersedIn W R ι) {θ k : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1)
    (hθk : θ = 1 ∨ k = 1) (z : Z.carrier) :
    Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ)
      (straightening R c ι b σ θ k) (z, 0)) := by
  set f : Z.Collar → (Fin R → ℝ) × ℝ := fun p ↦ truncate R (ι (c p))
  have hf : ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ f :=
    hi.contMDiff.comp h.isLocalDiffeomorph.contMDiff
  have hfd := (hf (z, (0 : EuclideanHalfSpace 1))).mdifferentiableAt (by simp)
  set L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1)))
  have hH : ∀ p : Z.Collar, HasMFDerivAt (collarModel d) 𝓘(ℝ)
      (fun u : Z.Collar ↦ halfLineCoord u.2) p L := fun p ↦
    (((EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp p.2
        (𝓡∂ 1).hasMFDerivAt).comp p (hasMFDerivAt_snd p)
  have hg : ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞
      (straightening R c ι b σ θ k) := by
    have hsq : ContMDiff (collarModel d) (collarModel d) ∞ (collarSqueeze (Z := Z) θ) :=
      (contMDiff_collarSqueeze (θ := fun _ ↦ θ) contDiff_const fun _ ↦ hθ).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
    have hA : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ (1 - k) * x.1 + k * (b + σ * x.2) := by fun_prop
    exact (contDiff_fst.contMDiff.comp (hf.comp hsq)).prodMk_space
      (hA.contMDiff.comp ((contDiff_snd.contMDiff.comp hf).prodMk_space
        (contMDiff_halfLineCoord.comp contMDiff_snd)))
  have hgd := (hg (z, (0 : EuclideanHalfSpace 1))).mdifferentiableAt (by simp)
  -- the differentials on the model spaces
  let Df : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin R → ℝ) × ℝ :=
    mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) f (z, 0)
  let Dg : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin R → ℝ) × ℝ :=
    mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (straightening R c ι b σ θ k) (z, 0)
  have hDf : HasMFDerivAt (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) f (z, 0) Df := hfd.hasMFDerivAt
  have hDg : HasMFDerivAt (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (straightening R c ι b σ θ k)
      (z, 0) Dg := hgd.hasMFDerivAt
  have hfi : Injective Df := by
    show Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ((truncate R ∘ ι) ∘ c) (z, 0))
    rw [mfderiv_comp _ ((hi.contMDiff _).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorph (z, 0)).mdifferentiableAt (by simp))]
    exact (hi.injective_mfderiv _).comp
      (bijective_differential (h.isLocalDiffeomorph (z, 0)) (by simp)).1
  -- along the boundary the position is the end embedding and the time stays
  let inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1))
  have hincl : HasMFDerivAt (𝓡 d) (collarModel d)
      (fun y : Z.carrier ↦ ((y, 0) : Z.Collar)) z inl :=
    (hasMFDerivAt_id z).prodMk (hasMFDerivAt_const (0 : EuclideanHalfSpace 1) z)
  have hbd : ∀ y, straightening R c ι b σ θ k (y, 0) = f (y, 0) := fun y ↦ by
    have hs : collarSqueeze θ ((y, 0) : Z.Collar) = (y, 0) := by
      rw [collarSqueeze_of_le (by simp)]
      exact Prod.ext rfl (halfLineCoord_injective (by simp))
    simp only [straightening, f, hs]
    refine Prod.ext rfl ?_
    simp [truncate, h.apply_zero y]
    ring
  have hfz : HasMFDerivAt (𝓡 d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (fun y ↦ f (y, 0)) z (Df.comp inl) :=
    hDf.comp z hincl
  have hgz : HasMFDerivAt (𝓡 d) 𝓘(ℝ, (Fin R → ℝ) × ℝ)
      (fun y ↦ straightening R c ι b σ θ k (y, 0)) z (Dg.comp inl) := hDg.comp z hincl
  have hbdv : ∀ v, Df (inl v) = Dg (inl v) := fun v ↦
    DFunLike.congr_fun (hasMFDerivAt_unique hfz (hgz.congr_of_eventuallyEq
      (.of_forall fun y ↦ (hbd y).symm))) v
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  obtain ⟨v, r⟩ := u
  have hv : Dg (v, r) = 0 := hu
  suffices hr : r = 0 by
    subst hr
    exact (injective_iff_map_eq_zero _).1 hfi _ ((hbdv v).trans hv)
  -- the differential of the time
  have hT : HasMFDerivAt (collarModel d) 𝓘(ℝ) (fun p ↦ (ι (c p)).2) (z, 0)
      ((ContinuousLinearMap.snd ℝ (Fin R → ℝ) ℝ).comp Df) :=
    (ContinuousLinearMap.snd ℝ (Fin R → ℝ) ℝ).hasFDerivAt.hasMFDerivAt.comp _ hDf
  have hA : HasFDerivAt (fun x : ℝ × ℝ ↦ (1 - k) * x.1 + k * (b + σ * x.2))
      ((1 - k) • ContinuousLinearMap.fst ℝ ℝ ℝ + k • σ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((ι (c (z, 0))).2, halfLineCoord (0 : EuclideanHalfSpace 1)) :=
    (hasFDerivAt_fst.const_mul (1 - k)).add
      (((hasFDerivAt_snd.const_mul σ).const_add b).const_mul k)
  have hpair : HasMFDerivAt (collarModel d) 𝓘(ℝ, ℝ × ℝ)
      (fun p : Z.Collar ↦ ((ι (c p)).2, halfLineCoord p.2)) (z, 0)
      (((ContinuousLinearMap.snd ℝ (Fin R → ℝ) ℝ).comp Df).prod L) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hT.prodMk (hH _)
  have hsnd' : (1 - k) * (Df (v, r)).2 + k * (σ * r 0) = 0 :=
    (DFunLike.congr_fun (hasMFDerivAt_unique
      ((HasFDerivAt.hasMFDerivAt hA).comp (z, (0 : EuclideanHalfSpace 1)) hpair)
      ((ContinuousLinearMap.snd ℝ (Fin R → ℝ) ℝ).hasFDerivAt.hasMFDerivAt.comp _ hDg))
      (v, r) :).trans (congrArg Prod.snd hv)
  have hr0 : r 0 = 0 → r = 0 := fun h0 ↦ by
    ext j
    rw [Subsingleton.elim j 0, h0]
    rfl
  have hσ0 : σ ≠ 0 := fun h0 ↦ by simpa [h0] using h.mul_self
  rcases eq_or_ne k 1 with rfl | hk1
  · exact hr0 ((mul_eq_zero.1 (by linarith : σ * r 0 = 0)).resolve_left hσ0)
  have hθ1 : θ = 1 := hθk.resolve_right hk1
  subst hθ1
  -- the position does not change
  have hP : (Df (v, r)).1 = 0 :=
    (DFunLike.congr_fun (hasMFDerivAt_unique
      ((ContinuousLinearMap.fst ℝ (Fin R → ℝ) ℝ).hasFDerivAt.hasMFDerivAt.comp _ hDf)
      (((ContinuousLinearMap.fst ℝ (Fin R → ℝ) ℝ).hasFDerivAt.hasMFDerivAt.comp _
      hDg).congr_of_eventuallyEq (f₁ := fun p ↦ (f p).1)
        (.of_forall fun p ↦ by simp [straightening, collarSqueeze_one, f]))) (v, r) :).trans
      (congrArg Prod.fst hv)
  rcases eq_or_ne k 0 with rfl | hk0
  · have h0 : Df (v, r) = 0 := Prod.ext hP (by simpa using hsnd')
    exact congrArg Prod.snd ((injective_iff_map_eq_zero _).1 hfi _ h0)
  -- the time does not decrease into the bordism
  set e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hr : r = r 0 • e1 := by
    ext j
    rw [Subsingleton.elim j 0]
    simp [e1]
  have hv0 : (Df (v, 0)).2 = 0 := by
    have hconst : HasMFDerivAt (𝓡 d) 𝓘(ℝ) (fun y ↦ (ι (c (y, 0))).2) z
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      (hasMFDerivAt_const b z).congr_of_eventuallyEq (.of_forall fun y ↦ by simp [h.apply_zero y])
    exact DFunLike.congr_fun (hasMFDerivAt_unique (hT.comp z hincl) hconst) v
  have hsplit : (Df (v, r)).2 = r 0 * (Df (0, e1)).2 := by
    rw [show ((v, r) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) =
      (v, 0) + r 0 • (0, e1) by rw [Prod.smul_mk, ← hr]; simp]
    simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hv0, zero_add]
  have hmono : 0 ≤ σ * (Df (0, e1)).2 := by
    set φ : EuclideanHalfSpace 1 → ℝ := fun s ↦ σ * ((ι (c (z, s))).2 - b)
    let inr := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1))
    have hincr : HasMFDerivAt (𝓡∂ 1) (collarModel d)
        (fun s : EuclideanHalfSpace 1 ↦ ((z, s) : Z.Collar)) 0 inr :=
      (hasMFDerivAt_const z _).prodMk (hasMFDerivAt_id _)
    have hB : HasFDerivAt (fun x : ℝ ↦ σ * (x - b)) (σ • ContinuousLinearMap.id ℝ ℝ)
        (ι (c (z, 0))).2 := ((hasFDerivAt_id _).sub_const b).const_mul σ
    have hinner : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun s ↦ (ι (c (z, s))).2) 0
        (((ContinuousLinearMap.snd ℝ (Fin R → ℝ) ℝ).comp Df).comp inr) := hT.comp _ hincr
    have hφ : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) φ 0 ((σ • ContinuousLinearMap.id ℝ ℝ).comp
        (((ContinuousLinearMap.snd ℝ (Fin R → ℝ) ℝ).comp Df).comp inr)) :=
      HasMFDerivAt.comp (f := fun s ↦ (ι (c (z, s))).2) (g := fun x : ℝ ↦ σ * (x - b))
        (0 : EuclideanHalfSpace 1) (HasFDerivAt.hasMFDerivAt hB) hinner
    have hw : HasFDerivWithinAt (φ ∘ (𝓡∂ 1).symm) _ (range (𝓡∂ 1)) ((𝓡∂ 1) 0) := hφ.2
    have hmin : IsMinOn (φ ∘ (𝓡∂ 1).symm) (range (𝓡∂ 1)) ((𝓡∂ 1) 0) := by
      rintro _ ⟨s, rfl⟩
      simp only [comp_apply, ModelWithCorners.left_inv, mem_ofPred_eq, φ, h.apply_zero, sub_self,
        mul_zero]
      exact h.nonneg _
    have h0 : ((𝓡∂ 1) (0 : EuclideanHalfSpace 1)) + e1 = e1 := by
      have : ((𝓡∂ 1) (0 : EuclideanHalfSpace 1)) = 0 := rfl
      rw [this, zero_add]
    have hseg : segment ℝ ((𝓡∂ 1) 0) ((𝓡∂ 1) 0 + e1) ⊆ range (𝓡∂ 1) :=
      (𝓡∂ 1).convex_range.segment_subset (mem_range_self _)
        ⟨⟨e1, by simp [e1]⟩, h0.symm⟩
    exact hmin.localize.hasFDerivWithinAt_nonneg hw
      (mem_posTangentConeAt_of_segment_subset hseg)
  refine hr0 ?_
  have hs : r 0 * ((1 - k) * (σ * (Df (0, e1)).2) + k) = 0 := by
    have := congrArg (fun x ↦ σ * x) hsnd'
    rw [hsplit] at this
    simp only [mul_add, mul_zero] at this
    rw [show σ * (k * (σ * r 0)) = k * r 0 * (σ * σ) by ring, h.mul_self] at this
    linarith
  refine (mul_eq_zero.1 hs).resolve_right (ne_of_gt ?_)
  have := mul_nonneg (sub_nonneg.2 hk.2) hmono
  linarith [lt_of_le_of_ne hk.1 (Ne.symm hk0)]

end IsEnd

end Canon.Bordism
