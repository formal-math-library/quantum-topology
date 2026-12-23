/-
One side of a neck in a closed four-manifold, as a bounding manifold with a framed boundary.
-/
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.Pontryagin.CollarCoframe
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Capping one side of a neck

Let a filling of a three-manifold, the interior of a bounding manifold `W`, be embedded in a closed
four-manifold `V` with data constant in the coframe of `∂_t` and of a framing along a neck of the
end.  The data pulled back to `W` continue to data constant in the collar coframe of weight one
near the boundary, so the part of the form of `V` on that side of the neck has as integral the
Pontryagin integral of a connection on `W` which makes the framing parallel near the boundary.

## Main results

* `Manifold.TangentData.exists_capped_data`: the data on the bounding manifold.
* `Manifold.TangentData.exists_connection_integral_eq`: the integral.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Module TopologicalSpace
open BordismPresentation.Signature (Filling IsInterior)

noncomputable section

namespace Manifold

/-- The weight of the collar: one near the boundary and the inverse of the coordinate far from
it. -/
def collarWeight (s : ℝ) : ℝ :=
  (1 + Real.smoothTransition (4 * s - 1) * (s - 1))⁻¹

/-- The denominator of the weight is positive. -/
theorem collarWeight_den_pos (s : ℝ) : 0 < 1 + Real.smoothTransition (4 * s - 1) * (s - 1) := by
  rcases le_or_gt (4 * s - 1) 0 with h | h
  · simp [Real.smoothTransition.zero_of_nonpos h]
  · have h0 := Real.smoothTransition.nonneg (4 * s - 1)
    have h1 := Real.smoothTransition.le_one (4 * s - 1)
    nlinarith

/-- The weight is smooth. -/
theorem contDiff_collarWeight : ContDiff ℝ ∞ collarWeight := by
  refine ContDiff.inv (contDiff_const.add ?_) fun s => (collarWeight_den_pos s).ne'
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_id.sub contDiff_const)

/-- The weight is not zero. -/
theorem collarWeight_ne_zero (s : ℝ) : collarWeight s ≠ 0 :=
  inv_ne_zero (collarWeight_den_pos s).ne'

/-- Near the boundary the weight is one. -/
theorem collarWeight_of_lt {s : ℝ} (h : s < 1 / 4) : collarWeight s = 1 := by
  simp [collarWeight, Real.smoothTransition.zero_of_nonpos (show 4 * s - 1 ≤ 0 by linarith)]

/-- Far from the boundary it is the inverse of the coordinate. -/
theorem collarWeight_of_one_le {s : ℝ} (h : 1 ≤ s) : collarWeight s = s⁻¹ := by
  rw [collarWeight, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]

variable {Y : BordismB.ClosedOrientedManifold 3}
  (τ : (p : Y.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

/-- The point of the collar at a time of the end. -/
def collarTime (q : ℝ × Y.carrier) : EuclideanHalfSpace 1 × Y.carrier :=
  (halfLineMk (Real.exp (-q.1)), q.2)

/-- The differential of the passage from times of the end to points of the collar. -/
theorem hasMFDerivAt_collarTime (q : ℝ × Y.carrier) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners collarTime q
      (((-Real.exp (-q.1)) • ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun t : ℝ => halfLineMk (Real.exp (-t))) q.1
      ((-Real.exp (-q.1)) • ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) := by
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-q.1)) q.1 := by
      simpa using (hasDerivAt_neg q.1).exp
    have h := HasMFDerivAt.comp (g := halfLineMk) (f := fun t : ℝ => Real.exp (-t)) q.1
      (hasMFDerivAt_halfLineMk (Real.exp_pos _)) he.hasFDerivAt.hasMFDerivAt
    refine h.congr_mfderiv (ContinuousLinearMap.ext fun u => ?_)
    show ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
        ((show ℝ from u) • -Real.exp (-q.1)) = -Real.exp (-q.1) •
      ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
        (show ℝ from u)
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul, map_smul]
  refine HasMFDerivAt.congr_mfderiv (h1.prodMap (hasMFDerivAt_id (I := 𝓡 3) q.2)) ?_
  rw [h1.mfderiv, mfderiv_id]
  rfl

/-- In the collar coframe the passage from times of the end to points of the collar is the neck
coframe, where the weight is the inverse of the coordinate. -/
theorem collarCoframe_comp_collarTime {q : ℝ × Y.carrier} (hq : q.1 ≤ 0) :
    (collarCoframe τ collarWeight (collarTime q)).comp
        (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] BoundingModel from
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners collarTime q) = neckCoframe τ q := by
  rw [show (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] BoundingModel from
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners collarTime q) = _ from
      (hasMFDerivAt_collarTime q).mfderiv]
  have hw : collarWeight ((collarTime q).1.1 0) = (Real.exp (-q.1))⁻¹ := by
    have hs : (collarTime q).1.1 0 = Real.exp (-q.1) :=
      halfLineCoord_mk_of_nonneg (Real.exp_pos _).le
    rw [hs, collarWeight_of_one_le (Real.one_le_exp (by linarith))]
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · simp [collarCoframe, neckCoframe, prodCoframe, collarTime] at hw ⊢
    rw [hw]
    field_simp
  · rfl

variable (W : BordismB.Bounding (𝓡 3) Y.carrier Y.orientation) {A : Filling Y}
  {j : A.carrier → W.carrier}
  {V : BordismB.ClosedOrientedManifold 4} {ι : A.carrier → V.carrier}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : TangentData (𝓡 4) V.carrier F}

variable {τ W} [Nonempty Y.carrier]

/-- **The data on the bounding manifold.**  Data on `V` constant in the neck coframe along the
times `|t| < 1` of the end give data on `W` which are constant in the weighted collar coframe up
to the coordinate two and are their pull-back beyond the coordinate `3/2`. -/
theorem TangentData.exists_capped_data
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    (hA : IsInterior W univ id A j) (hι : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ι)
    (hD : D.IsConstantIn (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (ι ∘ A.endMap) (neckCoframe τ)
      {q | |q.1| < 1}) :
    ∃ (f : W.carrier → V.carrier) (D' : TangentData boundingCorners W.carrier F),
      (∀ z, f (j z) = ι z) ∧
      (∀ x ∈ range j, IsLocalDiffeomorphAt boundingCorners (𝓡 4) ∞ f x) ∧
      D'.IsConstantIn (J := boundingCorners) W.collar (collarCoframe τ collarWeight)
        {p | p.1.1 0 < 2} ∧
      ∀ x ∉ W.collar '' {p | p.1.1 0 ≤ 3 / 2},
        D'.incl x = (D.incl (f x)).comp (show BoundingModel →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv boundingCorners (𝓡 4) f x) ∧
        D'.proj x = (show BoundingModel →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv boundingCorners (𝓡 4) f x).inverse.comp (D.proj (f x)) := by
  classical
  obtain ⟨A₀, B₀, hAB⟩ := hD
  -- the map from the interior of `W` into `V`
  have : Nonempty A.carrier := ⟨A.endMap (0, Classical.arbitrary _)⟩
  obtain ⟨Φ, hΦ, hΦh⟩ := exists_pushforward_coframe (I := boundingCorners) (J := boundingCorners)
    W.isLocalDiffeomorph_collar W.injective_collar
    (isSmoothCoframeAt_collarCoframe hτ contDiff_collarWeight)
    fun p => isInvertible_collarCoframe τ (collarWeight_ne_zero _)
  set f : W.carrier → V.carrier := ι ∘ invFun j
  have hfj : ∀ z, f (j z) = ι z := fun z =>
    congrArg ι (leftInverse_invFun hA.injective z)
  have hf : ∀ x ∈ range j, IsLocalDiffeomorphAt boundingCorners (𝓡 4) ∞ f x := by
    rintro _ ⟨z, rfl⟩
    have hz := hA.isLocalDiffeomorph z
    have hinv : IsLocalDiffeomorphAt boundingCorners (𝓡 4) ∞ hz.localInverse (j z) :=
      hz.localInverse_isLocalDiffeomorphAt
    have heq : invFun j =ᶠ[𝓝 (j z)] hz.localInverse := by
      filter_upwards [hz.localInverse.open_source.mem_nhds hz.localInverse_mem_source] with y hy
      conv_lhs => rw [← hz.localInverse_right_inv hy]
      exact leftInverse_invFun hA.injective _
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hinv.comp _ _ (hι _) : IsLocalDiffeomorphAt boundingCorners (𝓡 4) ∞ (ι ∘ hz.localInverse) (j z)))
      (heq.fun_comp ι).symm
  have hjopen : IsOpen (range j) := hA.isLocalDiffeomorph.isOpenMap.isOpen_range
  have := W.compactSpace_boundary
  set Z : Set W.carrier := W.collar '' {p | p.1.1 0 < 2}
  set O : Set W.carrier := (W.collar '' {p | p.1.1 0 ≤ 3 / 2})ᶜ
  have hZ : IsOpen Z := isOpen_collarNhd W 2
  have hO : IsOpen O :=
    (isClosed_image_halfLineCoord_le W.isLocalDiffeomorph_collar.contMDiff.continuous _).isOpen_compl
  have hOj : O ⊆ range j := fun x hx => by
    rw [hA.range_eq]
    refine ⟨mem_univ x, fun hb => hx ?_⟩
    obtain ⟨p, hp, rfl⟩ := W.boundary_eq.le hb
    exact ⟨p, (le_of_eq (show p.1.1 0 = 0 from hp)).trans (by norm_num), rfl⟩
  -- the two formulas agree on the overlap
  set i₁ : W.carrier → BoundingModel →L[ℝ] F := fun x => A₀.comp (Φ x)
  set p₁ : W.carrier → F →L[ℝ] BoundingModel := fun x => (Φ x).inverse.comp B₀
  set i₂ : W.carrier → BoundingModel →L[ℝ] F := fun x => (D.incl (f x)).comp
    (show BoundingModel →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv boundingCorners (𝓡 4) f x)
  set p₂ : W.carrier → F →L[ℝ] BoundingModel := fun x =>
    (show BoundingModel →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv boundingCorners (𝓡 4) f x).inverse.comp (D.proj (f x))
  have hover : ∀ x ∈ Z, x ∈ O → i₁ x = i₂ x ∧ p₁ x = p₂ x := by
    rintro _ ⟨p, hp2, rfl⟩ hxO
    have hp32 : 3 / 2 < p.1.1 0 := lt_of_not_ge fun h => hxO ⟨p, h, rfl⟩
    obtain ⟨q, rfl, hq1, hq2⟩ : ∃ q : ℝ × Y.carrier, collarTime q = p ∧ q.1 ≤ 0 ∧ |q.1| < 1 := by
      have h0 : -Real.log (p.1.1 0) ≤ 0 := neg_nonpos.2 (Real.log_nonneg (by linarith))
      refine ⟨(-Real.log (p.1.1 0), p.2), Prod.ext ?_ rfl, h0, ?_⟩
      · show halfLineMk (Real.exp (- -Real.log (p.1.1 0))) = p.1
        rw [neg_neg, Real.exp_log (by linarith)]
        exact halfLineMk_coord p.1
      · rw [abs_of_nonpos h0, neg_neg, Real.log_lt_iff_lt_exp (by linarith)]
        exact lt_of_lt_of_le hp2
          ((by norm_num : (2 : ℝ) = 1 + 1).le.trans (Real.add_one_le_exp 1))
    have hjq : ∀ q' : ℝ × Y.carrier, j (A.endMap q') = W.collar (collarTime q') := fun q' =>
      hA.apply_endMap q'.1 q'.2
    have hfun : f ∘ W.collar ∘ collarTime = ι ∘ A.endMap := funext fun q' => by
      simp only [comp_apply, ← hjq, hfj]
    obtain ⟨h1, h2⟩ := hAB q hq2
    set K := (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] BoundingModel from
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners collarTime q)
    set Dc := (show BoundingModel →L[ℝ] BoundingModel from
      mfderiv boundingCorners boundingCorners W.collar (collarTime q))
    set Df := (show BoundingModel →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv boundingCorners (𝓡 4) f (W.collar (collarTime q)))
    have hxj : W.collar (collarTime q) ∈ range j := ⟨_, hjq q⟩
    have hchain : (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (ι ∘ A.endMap) q) = Df.comp (Dc.comp K) := by
      rw [← hfun]
      have hc : MDifferentiableAt boundingCorners boundingCorners W.collar (collarTime q) :=
        (W.isLocalDiffeomorph_collar.contMDiff _).mdifferentiableAt (by simp)
      have hk := (hasMFDerivAt_collarTime q).mdifferentiableAt
      exact (mfderiv_comp q ((hf _ hxj).mdifferentiableAt (by simp)) (hc.comp q hk)).trans
        (congrArg _ (mfderiv_comp q hc hk))
    have hval : f (W.collar (collarTime q)) = (ι ∘ A.endMap) q := congrFun hfun q
    obtain ⟨hΦ1, hΦ2⟩ := hΦh (collarTime q)
    have hΘn := collarCoframe_comp_collarTime τ hq1
    have hDf : Df.IsInvertible := isInvertible_mfderiv (hf _ hxj)
    have hKinv : ∀ w, K ((neckCoframe τ q).inverse w) =
        (collarCoframe τ collarWeight (collarTime q)).inverse w := fun w => by
      obtain ⟨e, he⟩ := isInvertible_collarCoframe τ (p := collarTime q) (collarWeight_ne_zero _)
      rw [← he, ContinuousLinearMap.inverse_equiv]
      refine (e.symm_apply_eq.2 ?_).symm
      have h := DFunLike.congr_fun hΘn ((neckCoframe τ q).inverse w)
      rw [← he, (isInvertible_neckCoframe τ q).self_apply_inverse] at h
      exact h.symm
    refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun w => ?_⟩
    · obtain ⟨u, rfl⟩ : ∃ u, Dc (K u) = v := by
        obtain ⟨e, he⟩ := (isInvertible_mfderiv (W.isLocalDiffeomorph_collar (collarTime q)) :
          Dc.IsInvertible)
        obtain ⟨e', he'⟩ : ∃ e' : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] BoundingModel,
            ∀ u, e' u = K u := by
          have hi : Injective K := fun a b hab => by
            have := congrArg (collarCoframe τ collarWeight (collarTime q)) hab
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hΘn] at this
            exact (isInvertible_neckCoframe τ q).bijective.1 this
          exact ⟨LinearMap.linearEquivOfInjective K.toLinearMap hi (by simp), fun u => rfl⟩
        exact ⟨e'.symm (e.symm v), by
          rw [← he', e'.apply_symm_apply, ← DFunLike.congr_fun he (e.symm v)]
          exact e.apply_symm_apply v⟩
      show A₀ (Φ (W.collar (collarTime q)) (Dc (K u))) =
        D.incl (f (W.collar (collarTime q))) (Df (Dc (K u)))
      rw [show Φ (W.collar (collarTime q)) (Dc (K u)) =
        collarCoframe τ collarWeight (collarTime q) (K u) from DFunLike.congr_fun hΦ1 (K u),
        show collarCoframe τ collarWeight (collarTime q) (K u) = neckCoframe τ q u from
          DFunLike.congr_fun hΘn u, hval]
      exact (DFunLike.congr_fun h1 u).symm.trans
        (congrArg (D.incl _) (DFunLike.congr_fun hchain u))
    · show (Φ (W.collar (collarTime q))).inverse (B₀ w) =
        Df.inverse (D.proj (f (W.collar (collarTime q))) w)
      rw [hval, h2, hΦ2]
      show Dc ((collarCoframe τ collarWeight (collarTime q)).inverse (B₀ w)) =
        Df.inverse ((show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (ι ∘ A.endMap) q)
            ((neckCoframe τ q).inverse (B₀ w)))
      rw [hchain]
      show _ = Df.inverse (Df (Dc (K ((neckCoframe τ q).inverse (B₀ w)))))
      rw [hDf.inverse_apply_self, hKinv]
  -- smoothness of the formulas
  have hsm₁ : ∀ x ∈ Z, IsSmoothCoframeAt boundingCorners i₁ x ∧
      IsSmoothFrameAt boundingCorners p₁ x := by
    rintro _ ⟨p, -, rfl⟩
    obtain ⟨h1, h2, -⟩ := hΦ _ (mem_range_self p)
    exact ⟨h1.clm_comp A₀, h2.comp_clm B₀⟩
  have hsm₂ : ∀ x ∈ O, IsSmoothCoframeAt boundingCorners i₂ x ∧
      IsSmoothFrameAt boundingCorners p₂ x := fun x hx => by
    have hfx := hf x (hOj hx)
    refine ⟨IsSmoothCoframeAt.comp_mfderiv (D.smooth_incl (f x)) hfx.contMDiffAt,
      IsSmoothFrameAt.mfderiv_inverse_comp (D.smooth_proj (f x)) hfx.contMDiffAt ?_⟩
    exact eventually_of_mem (hjopen.mem_nhds (hOj hx)) fun y hy => isInvertible_mfderiv (hf y hy)
  have hcov : ∀ x, x ∉ Z → x ∈ O := fun x hx ⟨p, hp, hpx⟩ =>
    hx ⟨p, lt_of_le_of_lt (show p.1.1 0 ≤ 3 / 2 from hp) (show (3 / 2 : ℝ) < 2 by norm_num), hpx⟩
  have hev : ∀ x ∈ O, ∀ᶠ y in 𝓝 x, (if y ∈ Z then i₁ y else i₂ y) = i₂ y ∧
      (if y ∈ Z then p₁ y else p₂ y) = p₂ y := fun x hx => by
    filter_upwards [hO.mem_nhds hx] with y hy
    by_cases hyZ : y ∈ Z
    · rw [if_pos hyZ, if_pos hyZ]
      exact hover y hyZ hy
    · simp [hyZ]
  let D' : TangentData boundingCorners W.carrier F :=
    { incl := fun x => if x ∈ Z then i₁ x else i₂ x
      proj := fun x => if x ∈ Z then p₁ x else p₂ x
      proj_incl := fun x v => by
        by_cases hx : x ∈ Z
        · simp only [if_pos hx]
          obtain ⟨p, hp, rfl⟩ := hx
          show (Φ (W.collar p)).inverse (B₀ (A₀ (Φ (W.collar p) v))) = v
          have hBA : ∀ u, B₀ (A₀ u) = u := fun u => by
            obtain ⟨h1, h2⟩ := hAB (0, Classical.arbitrary _) (by simp)
            have h3 := DFunLike.congr_fun h1
              ((neckCoframe τ (0, Classical.arbitrary _)).inverse u)
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
              (isInvertible_neckCoframe τ _).self_apply_inverse] at h3
            have h4 := DFunLike.congr_fun h2 (A₀ u)
            rw [← h3, D.proj_incl, h3] at h4
            have h5 : Injective (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)
                from mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (ι ∘ A.endMap)
                  ((0 : ℝ), Classical.arbitrary _)) :=
              (isInvertible_mfderiv ((A.isLocalDiffeomorph_endMap _).comp _ _ (hι _))).bijective.1
            have h6 := congrArg (neckCoframe τ (0, Classical.arbitrary _)) (h5 h4)
            rw [(isInvertible_neckCoframe τ _).self_apply_inverse] at h6
            exact (h6.trans ((isInvertible_neckCoframe τ _).self_apply_inverse (B₀ (A₀ u)))).symm
          rw [hBA]
          exact (hΦ _ (mem_range_self p)).2.2.inverse_apply_self v
        · simp only [if_neg hx]
          show (show BoundingModel →L[ℝ] EuclideanSpace ℝ (Fin 4) from
            mfderiv boundingCorners (𝓡 4) f x).inverse (D.proj (f x) (D.incl (f x) _)) = v
          rw [D.proj_incl]
          exact (isInvertible_mfderiv (hf x (hOj (hcov x hx)))).inverse_apply_self v
      smooth_incl := fun x => by
        by_cases hx : x ∈ Z
        · refine (hsm₁ x hx).1.congr_of_eventuallyEq ?_
          filter_upwards [hZ.mem_nhds hx] with y hy
          rw [if_pos hy]
        · refine (hsm₂ x (hcov x hx)).1.congr_of_eventuallyEq ?_
          filter_upwards [hev x (hcov x hx)] with y hy
          rw [hy.1]
      smooth_proj := fun x => by
        by_cases hx : x ∈ Z
        · refine (hsm₁ x hx).2.congr_of_eventuallyEq ?_
          filter_upwards [hZ.mem_nhds hx] with y hy
          rw [if_pos hy]
        · refine (hsm₂ x (hcov x hx)).2.congr_of_eventuallyEq ?_
          filter_upwards [hev x (hcov x hx)] with y hy
          rw [hy.2] }
  refine ⟨f, D', hfj, hf, ⟨A₀, B₀, fun p hp => ?_⟩, fun x hx => (hev x hx).self_of_nhds⟩
  have hpZ : W.collar p ∈ Z := ⟨p, hp, rfl⟩
  obtain ⟨hΦ1, hΦ2⟩ := hΦh p
  refine ⟨?_, ?_⟩
  · show (if W.collar p ∈ Z then i₁ (W.collar p) else i₂ (W.collar p)).comp _ = _
    rw [if_pos hpZ]
    exact (ContinuousLinearMap.comp_assoc _ _ _).trans (congrArg A₀.comp hΦ1)
  · show (if W.collar p ∈ Z then p₁ (W.collar p) else p₂ (W.collar p)) = _
    rw [if_pos hpZ]
    show (Φ (W.collar p)).inverse.comp B₀ = _
    rw [hΦ2]
    rfl

variable [MeasurableSpace BoundingModel] [BorelSpace BoundingModel] [FiniteDimensional ℝ F]

omit [MeasurableSpace BoundingModel] [BorelSpace BoundingModel] [Nonempty Y.carrier] in
/-- The form of data constant in the neck coframe vanishes on the neck. -/
theorem TangentData.IsConstantIn.form_eq_zero_on_neck (hD : D.IsConstantIn
      (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (ι ∘ A.endMap) (neckCoframe τ) {q | |q.1| < 1})
    (hι : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ι) {q : ℝ × Y.carrier} (hq : |q.1| < 1) :
    D.form (ι (A.endMap q)) = 0 := by
  obtain ⟨P₀, hP₀⟩ := hD.exists_projector_eq fun p _ => isInvertible_neckCoframe τ p
  refine D.form_eq_zero_of_eventually_eq ?_
  have hopen : IsOpen ((ι ∘ A.endMap) '' {q | |q.1| < 1}) :=
    (hι.isOpenMap.comp A.isLocalDiffeomorph_endMap.isOpenMap) _
      (isOpen_lt continuous_fst.abs continuous_const)
  filter_upwards [hopen.mem_nhds ⟨q, hq, rfl⟩] with y hy
  obtain ⟨q', hq', rfl⟩ := hy
  exact (hP₀ q' hq').trans (hP₀ q hq).symm

omit [MeasurableSpace BoundingModel] [BorelSpace BoundingModel] [Nonempty Y.carrier] in
open scoped Classical in
/-- The form cut off beyond the time `-1/4` of the neck is smooth. -/
theorem TangentData.isSmoothForm_piecewise (hι : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ι)
    (hD : D.IsConstantIn (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (ι ∘ A.endMap) (neckCoframe τ)
      {q | |q.1| < 1}) :
    IsSmoothForm (𝓡 4) ((ι '' (A.endMap '' {q | -(1 / 4) < q.1})ᶜ).piecewise D.form 0) := by
  set K₀ : Set A.carrier := (A.endMap '' {q | -(1 / 4) < q.1})ᶜ
  set a := (ι '' K₀).piecewise D.form 0
  have hK : IsClosed (ι '' K₀) := ((A.isCompact_compl _).image hι.contMDiff.continuous).isClosed
  have hneck := fun (q : ℝ × Y.carrier) (hq : |q.1| < 1) => hD.form_eq_zero_on_neck hι hq
  refine isSmoothForm_of_pullback_on_open (I := 𝓡 4) (I₂ := 𝓡 4) (f := id) (a := D.form)
    (U := ι '' (A.endMap '' {q | 0 ≤ q.1})ᶜ) (hι.isOpenMap _ (A.isClosed_image_ge 0).isOpen_compl)
    hK (image_mono (compl_subset_compl.2 (image_mono fun q (hq : 0 ≤ q.1) =>
      show -(1 / 4) < q.1 by linarith))) contMDiffOn_id D.isSmoothForm_form (fun y hy => ?_)
    fun y hy => piecewise_eq_of_notMem _ _ _ hy
  have hid : pullback (𝓡 4) (𝓡 4) id D.form y = D.form y := by
    ext v
    simp [pullback, mfderiv_id]
  rw [hid]
  by_cases hyK : y ∈ ι '' K₀
  · exact piecewise_eq_of_mem _ _ _ hyK
  · rw [show a y = 0 from piecewise_eq_of_notMem _ _ _ hyK]
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨q, hq, rfl⟩ : z ∈ A.endMap '' {q | -(1 / 4) < q.1} :=
      not_not.1 fun h => hyK ⟨z, h, rfl⟩
    have h0 : q.1 < 0 := not_le.1 fun h => hz ⟨q, h, rfl⟩
    exact (hneck q (abs_lt.2 ⟨by linarith [show -(1 / 4) < q.1 from hq], by linarith⟩)).symm

open scoped Classical in
/-- **The integral on one side of a neck.**  For `oA` which both embeddings preserve, the part of
the form of `V` in the filling off the times above `-1/4` of the end integrates to the Pontryagin
integral over `W` of a smooth connection which makes the framing parallel near the boundary. -/
theorem TangentData.exists_connection_integral_eq
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    (hA : IsInterior W univ id A j) (hι : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ι)
    (hιi : Injective ι) (hD : D.IsConstantIn (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (ι ∘ A.endMap)
      (neckCoframe τ) {q | |q.1| < 1}) :
    ∃ cov : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.carrier => TangentSpace boundingCorners x),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      IsParallelNearBoundary W τ cov ∧
      ∀ (oA : Orientation (𝓡 4) A.carrier) (oW : Orientation boundingCorners W.carrier)
        (oV : Orientation (𝓡 4) V.carrier), oA.Preserves oW j → oA.Preserves oV ι →
        integral boundingCorners oW (pontryaginForm cov) =
          integral (𝓡 4) oV ((ι '' (A.endMap '' {q | -(1 / 4) < q.1})ᶜ).piecewise D.form 0) := by
  classical
  obtain ⟨f, D', hfj, hf, hconst, hpull⟩ := TangentData.exists_capped_data hτ hA hι hD
  refine ⟨D'.connection, D'.contMDiffCovariantDerivative_connection,
    TangentData.IsConstantIn.isParallelNearBoundary W (ε := 1 / 4) (by norm_num)
      (hconst.mono fun p (hp : p.1.1 0 < 1 / 4) => lt_trans hp (by norm_num))
      fun t ht => collarWeight_of_lt ht, fun oA oW oV hoW hoV => ?_⟩
  rw [funext D'.pontryaginForm_connection]
  set K₀ : Set A.carrier := (A.endMap '' {q | -(1 / 4) < q.1})ᶜ
  set a := (ι '' K₀).piecewise D.form 0
  have hK₀ : IsCompact K₀ := A.isCompact_compl _
  have hK : IsClosed (ι '' K₀) := (hK₀.image hι.contMDiff.continuous).isClosed
  -- the form of `V` vanishes on the neck, that of `W` near the boundary
  have hneck := fun (q : ℝ × Y.carrier) (hq : |q.1| < 1) => hD.form_eq_zero_on_neck hι hq
  have hzero : ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 < 2 →
      D'.form (W.collar p) = 0 := fun p hp => by
    obtain ⟨P₀, hP₀⟩ := hconst.exists_projector_eq fun p _ =>
      isInvertible_collarCoframe τ (collarWeight_ne_zero _)
    refine D'.form_eq_zero_of_eventually_eq ?_
    filter_upwards [(isOpen_collarNhd W 2).mem_nhds ⟨p, hp, rfl⟩] with y hy
    obtain ⟨p', hp', rfl⟩ := hy
    exact (hP₀ p' hp').trans (hP₀ p hp).symm
  have hjr : ∀ p : EuclideanHalfSpace 1 × Y.carrier, W.collar p ∈ range j → 0 < p.1.1 0 :=
    fun p hp => lt_of_le_of_ne p.1.2 fun h => (hA.range_eq.le hp).2
      (by rw [W.boundary_eq]; exact ⟨p, h.symm, rfl⟩)
  have htime : ∀ p : EuclideanHalfSpace 1 × Y.carrier, 0 < p.1.1 0 →
      j (A.endMap (-Real.log (p.1.1 0), p.2)) = W.collar p := fun p hp => by
    rw [hA.apply_endMap, neg_neg, Real.exp_log hp]
    exact congrArg W.collar (Prod.ext (halfLineMk_coord p.1) rfl)
  -- the form cut off is smooth
  have ha : IsSmoothForm (𝓡 4) a := TangentData.isSmoothForm_piecewise hι hD
  refine integral_eq_integral_of_injOn oW oV (f := f) (U := range j) (K := j '' K₀)
    hA.isLocalDiffeomorph.isOpenMap.isOpen_range (hK₀.image hA.isLocalDiffeomorph.contMDiff.continuous)
    (image_subset_range _ _) ?_ (fun x hx => (hf x hx).contMDiffAt.contMDiffWithinAt) ?_ ?_
    ha (fun x hx => ?_) (fun x hx => ?_) fun y hy => piecewise_eq_of_notMem _ _ _ (fun h => hy ?_)
  · exact fun x hx =>
      (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right (hA.range_eq.le hx).2
  · rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ h
    rw [hfj, hfj] at h
    rw [hιi h]
  · rintro _ ⟨z, rfl⟩
    refine Orientation.PreservesAt.of_comp_right (hoW z) ?_
      ((hf _ (mem_range_self z)).mdifferentiableAt (by simp))
      ((hA.isLocalDiffeomorph z).mdifferentiableAt (by simp))
    rw [show f ∘ j = ι from funext hfj]
    exact hoV z
  · by_cases hxZ : x ∈ W.collar '' {p | p.1.1 0 < 2}
    · obtain ⟨p, hp, rfl⟩ := hxZ
      rw [hzero p hp]
      have hpos := hjr p hx
      have ha0 : a (f (W.collar p)) = 0 := by
        rw [← htime p hpos, hfj]
        set t := -Real.log (p.1.1 0)
        by_cases ht : t < 1
        · have ht' : -1 < t := neg_lt_neg ((Real.log_lt_iff_lt_exp hpos).2
            (lt_of_lt_of_le hp ((by norm_num : (2 : ℝ) = 1 + 1).le.trans (Real.add_one_le_exp 1))))
          simp only [a, Set.piecewise, hneck (t, p.2) (abs_lt.2 ⟨ht', ht⟩)]
          split_ifs <;> rfl
        · refine piecewise_eq_of_notMem _ _ _ ?_
          rintro ⟨z, hz, hzq⟩
          exact hz ⟨(t, p.2), show -(1 / 4) < t by linarith, (hιi hzq).symm⟩
      ext v
      simp [pullback, ha0]
    · have hxO : x ∉ W.collar '' {p | p.1.1 0 ≤ 3 / 2} := fun ⟨p, hp, hpx⟩ =>
        hxZ ⟨p, lt_of_le_of_lt (show p.1.1 0 ≤ 3 / 2 from hp) (show (3 / 2 : ℝ) < 2 by norm_num),
          hpx⟩
      have hfx : a (f x) = D.form (f x) := by
        refine piecewise_eq_of_mem _ _ _ ?_
        obtain ⟨z, rfl⟩ := hx
        refine ⟨z, ?_, (hfj z).symm⟩
        rintro ⟨q, hq, rfl⟩
        refine hxZ ⟨_, ?_, (hA.apply_endMap q.1 q.2).symm⟩
        show (halfLineMk (Real.exp (-q.1))).1 0 < 2
        rw [show (halfLineMk (Real.exp (-q.1))).1 0 = Real.exp (-q.1) from
          halfLineCoord_mk_of_nonneg (Real.exp_pos _).le, ← Real.lt_log_iff_exp_lt (by norm_num)]
        have h4 : 1 / 4 < Real.log 2 :=
          lt_of_lt_of_le (by norm_num) (Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2))
        linarith [show -(1 / 4) < q.1 from hq]
      have hP : D'.projector =ᶠ[𝓝 x] D.projector ∘ f := by
        have hc : IsClosed (W.collar '' {p | p.1.1 0 ≤ 3 / 2}) :=
          haveI := W.compactSpace_boundary
          isClosed_image_halfLineCoord_le W.isLocalDiffeomorph_collar.contMDiff.continuous _
        filter_upwards [hc.isOpen_compl.mem_nhds hxO,
          hA.isLocalDiffeomorph.isOpenMap.isOpen_range.mem_nhds hx] with y hy hyj
        show (D'.incl y).comp (D'.proj y) = (D.incl (f y)).comp (D.proj (f y))
        rw [(hpull y hy).1, (hpull y hy).2]
        ext w
        show D.incl (f y) (_ : EuclideanSpace ℝ (Fin 4)) = _
        exact congrArg (D.incl (f y)) ((isInvertible_mfderiv (hf y hyj)).self_apply_inverse _)
      ext v
      show -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D'.projector x)
          (fun i => mfderiv boundingCorners 𝓘(ℝ, F →L[ℝ] F) D'.projector x (v i)) =
        a (f x) (fun i => mfderiv boundingCorners (𝓡 4) f x (v i))
      rw [hfx, hP.mfderiv_eq, hP.eq_of_nhds,
        mfderiv_comp x ((D.contMDiff_projector (f x)).mdifferentiableAt (by simp))
          ((hf x hx).mdifferentiableAt (by simp))]
      rfl
  · by_contra hne
    have hxZ : x ∈ W.collar '' {p | p.1.1 0 < 2} := by
      by_cases hxj : x ∈ range j
      · obtain ⟨z, rfl⟩ := hxj
        obtain ⟨q, hq, rfl⟩ : z ∈ A.endMap '' {q | -(1 / 4) < q.1} :=
          not_not.1 fun h => hx ⟨z, h, rfl⟩
        refine ⟨_, ?_, (hA.apply_endMap q.1 q.2).symm⟩
        show (halfLineMk (Real.exp (-q.1))).1 0 < 2
        rw [show (halfLineMk (Real.exp (-q.1))).1 0 = Real.exp (-q.1) from
          halfLineCoord_mk_of_nonneg (Real.exp_pos _).le, ← Real.lt_log_iff_exp_lt (by norm_num)]
        linarith [show -(1 / 4) < q.1 from hq,
          lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 - 2⁻¹)
            (Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2))]
      · have hb : x ∈ boundingCorners.boundary W.carrier := by
          by_contra hb
          exact hxj (hA.range_eq.ge ⟨mem_univ x, hb⟩)
        rw [W.boundary_eq] at hb
        obtain ⟨p, hp, rfl⟩ := hb
        exact ⟨p, by rw [mem_ofPred_eq, show p.1.1 0 = 0 from hp]; norm_num, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hxZ
    exact hne (hzero p hp)
  · rw [image_image]
    simpa only [hfj] using h

end Manifold

end
