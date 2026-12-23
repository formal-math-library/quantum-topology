/-
The sign of the flux of the image charges through the seam of a gluing.
-/
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.GluedPieces
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.FluxValue
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashPair

/-!
# The sign of the flux through a seam

In collar coordinates of a side of a seam the degree in the flux of the image charges is opposite
to the sign of the boundary, outward normal first.  So in the orientation of the seam the flux of
the propagator of each piece of a gluing is one: of the second as it stands, of the first with its
points exchanged.

## Main results

* `QuantisationTheory.BVBFV.frameSign_boundary_coordinates`: the boundary sign in coordinates.
* `QuantisationTheory.BVBFV.seamParameterSign_mul_integral_fst`,
  `QuantisationTheory.BVBFV.seamParameterSign_mul_integral_snd`: the fluxes on the two pieces.
-/

open MeasureTheory Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open AngularForm
open Manifold
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm transposeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n N : ℕ} {P Q : PolarisedManifold n} {A₀ : AngularForm.Data (𝓡∂ (n + 1)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)}
  {r : P.M → P.M} {W₀ : Set P.M}
  (hW : SeamRegularisation.IsSeamFrame A₀ es t ν W₀)
  (heW : ∀ x ∈ W₀, A₀.e x = es x + t x • ν)
  (hr : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r W₀)
  (hrW : ∀ x ∈ W₀, r x ∈ W₀ ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x)

section Orientation

/-- **The boundary sign in coordinates of a seam.**  If a local diffeomorphism preserves the
orientations and takes a boundary frame to the images `D (e i)` of the coordinate vectors, in
coordinates `D` in which the height is `c` times the first coordinate and grows inward with the
sign of `c`, then the sign of the boundary frame is opposite to that of `D` in the chart. -/
theorem frameSign_boundary_coordinates {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {z : Q.N}
    (hfo : Q.orientation.PreservesAt P.orientation f (Q.incl z)) {t : P.M → ℝ}
    (ht : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ t) {c : ℝ}
    (hpos : 0 < c * mvfderiv (𝓡∂ (n + 1)) (t ∘ f) (Q.incl z) (EuclideanSpace.single 0 1))
    (h0 : ∀ᶠ y in 𝓝 (Q.incl z), (𝓡∂ (n + 1)).IsBoundaryPoint y → t (f y) = 0)
    {D : PointVector n →L[ℝ] PointVector n} (hD : Injective D)
    (hDt : ∀ v, mvfderiv (𝓡∂ (n + 1)) t (f (Q.incl z)) (D v) = c * v 0)
    (b : Basis (Fin (finrank ℝ (SeamVector n))) ℝ (TangentSpace (𝓡 n) z))
    (hb : ∀ i, mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (Q.incl z)
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Q.incl z (b i)) =
        D (seamInclusion (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1))) :
    frameSign (Q.boundaryOrientation.toFun z) b =
      -(D.toLinearMap.det / |D.toLinearMap.det|) *
        frameSign (P.orientation.toFun (f (Q.incl z))) fun i =>
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
            EuclideanSpace ℝ (Fin (n + 1))) := by
  set I := 𝓡∂ (n + 1)
  obtain ⟨-, -, -, hdinj, hd, hor⟩ := Q.isBoundary
  have hzb : I.IsBoundaryPoint (Q.incl z) := isBoundaryPoint_incl Q z
  obtain ⟨q, hout, hsucc⟩ := exists_basis_isOutwardPointing
    (Q.smooth_incl.mdifferentiableAt (by simp)) BoundarylessManifold.isInteriorPoint hzb
    (hdinj z) hd b
  have hor' := hor z b q hout hsucc
  have hsame : frameSign (Q.boundaryOrientation.toFun z) b =
      frameSign (Q.orientation.toFun (Q.incl z)) q := by
    by_cases hbo : b.orientation = Q.boundaryOrientation.toFun z
    · rw [frameSign_basis_of_eq hbo, frameSign_basis_of_eq (hor'.1 hbo)]
    · rw [frameSign_basis_of_ne hbo, frameSign_basis_of_ne fun h => hbo (hor'.2 h)]
  rw [hsame, ← (frameSign_mfderiv_of_preservesAt hfo).2]
  -- the outward vector in the coordinates
  set T : PointVector n ≃ₗ[ℝ] PointVector n := LinearEquiv.ofInjectiveEndo D.toLinearMap hD
  set df : PointVector n →L[ℝ] PointVector n := mfderiv I I f (Q.incl z)
  set v₀ : PointVector n := q (Fin.cast hd 0)
  have hv₀0 : v₀ 0 < 0 := ((isOutwardPointing_iff_apply_zero_neg _ _).1 hout).2
  set w : PointVector n := T.symm (df v₀)
  have hDw : D w = df v₀ := T.apply_symm_apply _
  have hw0 : w 0 < 0 := by
    have h1 : mvfderiv I (t ∘ f) (Q.incl z) v₀ = c * w 0 := by
      rw [← hDt, hDw]
      exact DFunLike.congr_fun (mfderiv_comp (Q.incl z) (ht.mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp))) v₀
    rw [mvfderiv_eq_smul_of_eq_zero_on_boundary hzb
      ((ht.comp hf).mdifferentiableAt (by simp)) h0 v₀, smul_eq_mul] at h1
    have h2 : c * c * w 0 < 0 := by
      rw [mul_assoc, ← h1, mul_left_comm]
      exact mul_neg_of_neg_of_pos hv₀0 hpos
    by_contra! h3
    exact h2.not_ge (mul_nonneg (mul_self_nonneg c) h3)
  -- the frame is the image of the coordinate frame
  set β := (stdBasis (n + 1)).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))).symm
  set u : Fin (n + 1) → PointVector n :=
    Fin.cons w fun l => seamInclusion (EuclideanSpace.single l 1)
  set U := D.toLinearMap ∘ₗ (stdBasis (n + 1)).constr ℝ u
  have hβ : ∀ i, β i = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1 := fun i =>
    by simp [β, stdBasis]
  have hframe : (fun i => df (q i)) = ⇑U ∘ ⇑β := funext fun i => by
    have hU : ∀ l, U (stdBasis (n + 1) l) = D (u l) := fun l => by
      simp [U]
    have hβ' : β i = stdBasis (n + 1) (Fin.cast finrank_euclideanSpace_fin i) := by simp [β]
    rw [comp_apply, hβ', hU]
    obtain ⟨l, rfl⟩ : ∃ l, Fin.cast hd l = i := ⟨Fin.cast hd.symm i, by simp⟩
    refine Fin.cases ?_ (fun l => ?_) l
    · rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast hd 0) = (0 : Fin (n + 1)) from
        Fin.ext rfl]
      exact hDw.symm
    · rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast hd l.succ) =
        (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) l).succ from Fin.ext rfl]
      exact (congrArg df (hsucc l)).trans (hb l)
  have hUdet : U.det = D.toLinearMap.det * w 0 := by
    rw [LinearMap.det_comp]
    refine congrArg (D.toLinearMap.det * ·) ?_
    rw [show ((stdBasis (n + 1)).constr ℝ u).det = (stdBasis (n + 1)).det u from by
      rw [← mul_one ((stdBasis (n + 1)).constr ℝ u).det, ← (stdBasis (n + 1)).det_self,
        ← Basis.det_comp]
      congr 1
      funext l
      simp]
    have hu : u = fun l => (Fin.cons (w 0) 1 : Fin (n + 1) → ℝ) l •
        (Fin.cons (polarPoint 1 ((w 0)⁻¹ • horizontal w))
          fun l => seamInclusion (EuclideanSpace.single l 1) : Fin (n + 1) → PointVector n) l :=
      funext fun l => Fin.cases (by
        simp only [u, Fin.cons_zero, smul_polarPoint, mul_one, smul_smul, mul_inv_cancel₀ hw0.ne,
          one_smul]
        exact eq_height_add_horizontal w) (fun l => by simp [u]) l
    rw [hu, AlternatingMap.map_smul_univ, det_polarPoint_seamFrame, Fin.prod_univ_succ]
    simp
  have hDdet : D.toLinearMap.det ≠ 0 := T.isUnit_det'.ne_zero
  refine (congrArg (frameSign (P.orientation.toFun (f (Q.incl z)))) hframe).trans ?_
  set o : _root_.Orientation ℝ (PointVector n) (Fin (finrank ℝ (PointVector n))) :=
    P.orientation.toFun (f (Q.incl z))
  refine (frameSign_comp_basis o β U (hUdet ▸ mul_ne_zero hDdet hw0.ne)).trans ?_
  rw [hUdet, sign_mul, sign_neg hw0, show (⇑β : _ → PointVector n) = _ from funext hβ]
  rcases hDdet.lt_or_gt with h | h
  · rw [sign_neg h, abs_of_neg h, div_neg, div_self h.ne]; simp; rfl
  · rw [sign_pos h, abs_of_pos h, div_self h.ne']; simp; rfl

end Orientation

include hW heW hr hrW in
/-- **The flux in collar coordinates** is the boundary sign of the seam, up to the sign in front
of the mean. -/
theorem seamParameterSign_mul_integral_collarLeg (hAo : A₀.orientation = P.orientation)
    (hs : ∀ x, A₀.s x = 0) (hgr : ∀ a b, ‖a‖ = ‖b‖ → A₀.g a = A₀.g b) {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hfo : Q.orientation.Preserves P.orientation f) {S : Type} [TopologicalSpace S]
    [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S] {k : S → Q.N}
    (hk : ContMDiff (𝓡 n) (𝓡 n) ∞ k) {oS : Manifold.Orientation (𝓡 n) S}
    {oN : Manifold.Orientation (𝓡 n) Q.N} {ε : ℝ}
    (hε : ∀ z (b : Basis (Fin (finrank ℝ (SeamVector n))) ℝ (TangentSpace (𝓡 n) z)),
      frameSign (oN.toFun z) b = ε * frameSign (Q.boundaryOrientation.toFun z) b)
    (hko : oS.Preserves oN k) {seam : S → P.M} (hseam : ∀ s, f (Q.incl (k s)) = seam s)
    (hsW : range seam ⊆ W₀) (hfix : ∀ s, r (seam s) = seam s) {V : Set P.M}
    {B : S × ℝ → P.M} {p : P.M → S} {δ : ℝ} (hC : IsSeamCollar (k := n) seam V B p t δ)
    (hes : ∀ x ∈ V, es x = es (seam (p x))) {c : ℝ} (hc : c = 1 ∨ c = -1) {s₀ : S}
    {Φ : PointVector n → PointVector n} {W : Set (SeamVector n)} {T : Set (PointVector n)}
    {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    {η γ : Q.PairForm n} (hγ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ) {σ : ℝ}
    (hL : IsPolarLeg s₀ id W T (collarLeg η (Q.incl ∘ k) (Q.incl (k s₀)) Φ) A)
    (hΦ : ContinuousOn Φ T)
    (hmem : ∀ z ∈ T, 0 ≤ z 0 → Φ z ∈ (extChartAt (𝓡∂ (n + 1)) (Q.incl (k s₀))).target ∧
      f ((extChartAt (𝓡∂ (n + 1)) (Q.incl (k s₀))).symm (Φ z)) =
        B ((extChartAt (𝓡 n) s₀).symm (horizontal z), c * z 0) ∧
      (z 0 = 0 → (extChartAt (𝓡∂ (n + 1)) (Q.incl (k s₀))).symm (Φ z) =
        Q.incl (k ((extChartAt (𝓡 n) s₀).symm (horizontal z)))))
    {a : SeamVector n} (ha : a ∈ W) {s : S} (hsa : (extChartAt (𝓡 n) s₀).symm a = s)
    (hpos : 0 < c * mvfderiv (𝓡∂ (n + 1)) (t ∘ f) (Q.incl (k s)) (EuclideanSpace.single 0 1))
    (hnear : ∀ᶠ y in 𝓝 (Q.incl (k s)), (𝓡∂ (n + 1)).IsBoundaryPoint y → t (f y) = 0)
    (hγ₀ : n = 0 → γ (Q.incl (k s), Q.incl (k s)) = 0)
    (hη : ∀ᶠ q in 𝓝 (Q.incl (k s), Q.incl (k s)), η q =
      σ • Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f f) (meanPullback A₀ A₀.e A₀.e -
          Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map r id) (meanPullback A₀ A₀.e A₀.e)) q - γ q) :
    seamParameterSign oS s₀ id a *
      ∫ b : SeamVector n, (‖polarPoint 1 b‖ ^ n)⁻¹ *
        A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
          (fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) =
      -(ε * σ * (-1) ^ n) := by
  set I := 𝓡∂ (n + 1)
  set e₀ := extChartAt (𝓡 n) s₀
  set x := f (Q.incl (k s)) with hxdef
  set χ := extChartAt I x
  have hxs : x = seam s := hseam s
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hat : a ∈ e₀.target := hL.param_mapsTo ha
  set Γ : PointVector n → P.M := fun z => B (e₀.symm (horizontal z), c * z 0)
  have hΓa : Γ (seamInclusion a) = x := by
    simp [Γ, horizontal_seamInclusion, hsa, hC.param_zero, hxs]
  set Ψ := χ ∘ Γ
  have hq : (e₀.symm (horizontal (seamInclusion a)), c * (seamInclusion a : PointVector n) 0) ∈
      (univ : Set S) ×ˢ Ioo (-δ) δ := ⟨mem_univ _, by simp [hC.pos]⟩
  have hΓc : ContMDiffAt 𝓘(ℝ, PointVector n) I ∞ Γ (seamInclusion a) := by
    have hin : ContMDiffAt 𝓘(ℝ, PointVector n) ((𝓡 n).prod 𝓘(ℝ)) ∞
        (fun z : PointVector n => (e₀.symm (horizontal z), c * z 0)) (seamInclusion a) :=
      (((contMDiffOn_extChartAt_symm s₀).contMDiffAt ((isOpen_extChartAt_target s₀).mem_nhds
        (by rw [horizontal_seamInclusion]; exact hat))).comp _
          horizontal.contDiff.contMDiff.contMDiffAt).prodMk
        (((contDiff_const (c := c)).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff)
          |>.contMDiff.contMDiffAt)
    exact (hC.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hq)).comp_of_eq
      hin rfl
  have hΨd : DifferentiableAt ℝ Ψ (seamInclusion a) :=
    (((contMDiffAt_extChartAt' (mem_chart_source _ x)).comp_of_eq hΓc hΓa).contDiffAt
      ).differentiableAt (by simp)
  have hΨa : Ψ (seamInclusion a) = χ x := congrArg χ hΓa
  have hin : ∀ᶠ z in 𝓝 (seamInclusion a), horizontal z ∈ e₀.target ∧ |c * z 0| < δ ∧
      Γ z ∈ χ.source := by
    refine ((horizontal.continuous.tendsto _).eventually
      ((isOpen_extChartAt_target (I := 𝓡 n) s₀).mem_nhds
        (by rw [horizontal_seamInclusion]; exact hat))).and
      ((((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous).abs
        ).continuousAt.eventually_lt_const (by simp [hC.pos])).and
        (hΓc.continuousAt.preimage_mem_nhds (hΓa ▸ extChartAt_source_mem_nhds (I := I) x)))
  -- the coordinates read in the collar
  have hcol : ∀ᶠ z in 𝓝 (seamInclusion a), t (χ.symm (Ψ z)) = c * z 0 ∧
      p (χ.symm (Ψ z)) = e₀.symm (horizontal z) ∧
        es (χ.symm (Ψ z)) = es (seam (e₀.symm (horizontal z))) := by
    filter_upwards [hin] with z ⟨_, hz, hzs⟩
    obtain ⟨h1, h2, h3⟩ := hC.param_mem (e₀.symm (horizontal z), c * z 0)
      ⟨mem_univ _, abs_lt.1 hz⟩
    rw [show χ.symm (Ψ z) = Γ z from χ.left_inv hzs]
    exact ⟨h3, h2, by rw [hes _ h1, h2]⟩
  have hp0 : Tendsto (fun z : PointVector n => seamInclusion (horizontal z))
      (𝓝 (seamInclusion a)) (𝓝 (seamInclusion a)) := by
    have h : Tendsto (fun z : PointVector n => seamInclusion (horizontal z))
        (𝓝 (seamInclusion a)) (𝓝 (seamInclusion (horizontal (seamInclusion a)))) :=
      (seamInclusion.comp (horizontal (n := n))).continuous.tendsto _
    rwa [horizontal_seamInclusion] at h
  have hΨt : ∀ᶠ z in 𝓝 (seamInclusion a),
      es (χ.symm (Ψ z)) = es (χ.symm (Ψ (seamInclusion (horizontal z)))) ∧
        t (χ.symm (Ψ z)) = c * z 0 :=
    (hcol.and (hp0.eventually hcol)).mono fun z hz =>
      ⟨by rw [hz.1.2.2, hz.2.2.2, horizontal_seamInclusion], hz.1.1⟩
  set D := fderiv ℝ Ψ (seamInclusion a)
  have hint : range I ∈ 𝓝 (χ x) :=
    mem_interior_iff_mem_nhds.1 (hC.isInteriorPoint x (hxs ▸ hC.range_subset (mem_range_self s)))
  have hxV : x ∈ V := hxs ▸ hC.range_subset (mem_range_self s)
  -- a left inverse
  have hD : Injective D := by
    set Λ := fun y => polarPoint (c * t (χ.symm y)) (e₀ (p (χ.symm y)))
    have hsx : p x = s := by
      rw [hxs, ← hC.param_zero s]
      exact (hC.param_mem (s, 0) ⟨mem_univ _, by simp [hC.pos]⟩).2.1
    have hχs : ContMDiffAt 𝓘(ℝ, PointVector n) I ∞ χ.symm (χ x) :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt (by
        have h := extChartAt_target_mem_nhdsWithin (I := I) x
        rwa [nhdsWithin_eq_nhds.2 hint] at h)
    have hΛ : DifferentiableAt ℝ Λ (χ x) := by
      have h1 : ContDiffAt ℝ ∞ (fun y => t (χ.symm y)) (χ x) :=
        ((hC.contMDiff_height _).comp (χ x) hχs).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun y => e₀ (p (χ.symm y))) (χ x) := by
        refine ((ContMDiffAt.comp (χ x) ?_ hχs) : ContMDiffAt 𝓘(ℝ, PointVector n)
          𝓘(ℝ, SeamVector n) ∞ ((e₀ ∘ p) ∘ χ.symm) (χ x)).contDiffAt
        rw [show χ.symm (χ x) = x from extChartAt_to_inv x]
        refine ContMDiffAt.comp x (contMDiffAt_extChartAt' ?_)
          (hC.contMDiffOn_retraction.contMDiffAt (hC.isOpen.mem_nhds hxV))
        rw [hsx, ← hsa, ← extChartAt_source (I := 𝓡 n)]
        exact e₀.map_target hat
      exact ((((contDiffAt_const (c := c)).mul h1).smul
        (contDiffAt_const (c := CrossPropagator.normalVector))).add
        (seamInclusion.contDiff.contDiffAt.comp _ h2)).differentiableAt (by simp)
    have hinv : Λ ∘ Ψ =ᶠ[𝓝 (seamInclusion a)] id := by
      filter_upwards [hcol, hin] with z ⟨h1, h2, _⟩ ⟨hz, _⟩
      simp only [comp_apply, Λ, h1, h2, e₀.right_inv hz, ← mul_assoc, hcc, one_mul, id]
      exact (eq_height_add_horizontal z).symm
    have h := ((hΨa ▸ hΛ.hasFDerivAt : HasFDerivAt Λ _ (Ψ (seamInclusion a))).comp _
      hΨd.hasFDerivAt).unique ((hasFDerivAt_id _).congr_of_eventuallyEq hinv)
    exact fun v w hvw => (DFunLike.congr_fun h v).symm.trans
      ((congrArg _ hvw).trans (DFunLike.congr_fun h w))
  have hΨ : ∀ᶠ z in 𝓝 (seamInclusion a), 0 ≤ z 0 →
      Ψ z = χ (f ((extChartAt I (Q.incl (k s₀))).symm (Φ z))) :=
    (hL.isOpen_points.eventually_mem (hL.incl_mem a ha)).mono fun z hz h0 =>
      congrArg χ (hmem z hz h0).2.1.symm
  rw [integral_polar_collarLeg hW heW hr hrW (f := f) (j := Q.incl ∘ k) hs hgr hf
    (Q.smooth_incl.comp hk) hγ hL hΦ (fun z hz h0 => ⟨(hmem z hz h0).1, (hmem z hz h0).2.2⟩) ha
    hsa (show x ∈ W₀ by rw [hxs]; exact hsW (mem_range_self s)) (show r x = x by rw [hxs, hfix])
    hγ₀ hη hΨd hD hΨ hΨt]
  -- the frame
  set K : SeamVector n → Q.N := k ∘ seamParameterPoint s₀ id
  have hσp : MDifferentiableAt (𝓡 n) (𝓡 n) (seamParameterPoint s₀ id) a :=
    (hL.mfderiv_seamParameterPoint ha).1
  have hKd : MDifferentiableAt (𝓡 n) (𝓡 n) K a := (hk.mdifferentiableAt (by simp)).comp a hσp
  have hgd : HasMFDerivAt (𝓡 n) I (f ∘ Q.incl ∘ K) a (D.comp seamInclusion) := by
    have hga : (f ∘ Q.incl ∘ K) a = x := by
      show f (Q.incl (k (e₀.symm a))) = x
      rw [hsa]
    refine ⟨((hf.comp Q.smooth_incl).continuous.continuousAt.comp hKd.continuousAt), ?_⟩
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, comp_id, id_eq, hga]
    refine ((hΨd.hasFDerivAt.comp a seamInclusion.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun b => ?_)).hasFDerivWithinAt
    simp [Ψ, Γ, horizontal_seamInclusion, hC.param_zero, K, ← hseam, seamParameterPoint, χ, e₀]
  have hchain : ∀ v : SeamVector n, mfderiv I I f (Q.incl (k (seamParameterPoint s₀ id a)))
      (mfderiv (𝓡 n) I Q.incl (k (seamParameterPoint s₀ id a))
        (mfderiv (𝓡 n) (𝓡 n) K a v)) = D (seamInclusion v) := fun v => by
    refine Eq.trans ?_ (DFunLike.congr_fun hgd.mfderiv v)
    rw [mfderiv_comp a (hf.mdifferentiableAt (by simp))
      ((Q.smooth_incl.mdifferentiableAt (by simp)).comp a hKd),
      mfderiv_comp a (Q.smooth_incl.mdifferentiableAt (by simp)) hKd]
    rfl
  set Kl : SeamVector n →L[ℝ] SeamVector n := mfderiv (𝓡 n) (𝓡 n) K a
  have hKi : Injective Kl := fun v w hvw => by
    have hv := hchain v
    rw [show mfderiv (𝓡 n) (𝓡 n) K a v = mfderiv (𝓡 n) (𝓡 n) K a w from hvw, hchain w] at hv
    simpa [horizontal_seamInclusion] using congrArg horizontal (hD hv).symm
  set b : Basis (Fin (finrank ℝ (SeamVector n))) ℝ
      (TangentSpace (𝓡 n) (k (seamParameterPoint s₀ id a))) :=
    (((stdBasis n).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))).symm).map
      (LinearEquiv.ofInjectiveEndo Kl.toLinearMap hKi) : Basis _ ℝ (SeamVector n))
  have hb : (fun i => mfderiv (𝓡 n) (𝓡 n) (k ∘ seamParameterPoint s₀ id) a
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) = ⇑b := funext fun i => by
    show Kl _ = Kl (((stdBasis n).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))).symm) i)
    congr 1
    simp [stdBasis]
  have hpt : f (Q.incl (k (seamParameterPoint s₀ id a))) = x := by
    show f (Q.incl (k (e₀.symm a))) = x
    rw [hsa]
  have hDt : ∀ v, mvfderiv I t (f (Q.incl (k (seamParameterPoint s₀ id a)))) (D v) = c * v 0 := by
    rw [hpt]
    have h1 : HasFDerivAt (t ∘ χ.symm) (mvfderiv I t x : PointVector n →L[ℝ] ℝ) (χ x) :=
      ((hC.contMDiff_height.mdifferentiableAt (by simp) : MDifferentiableAt I _ t x
        ).hasMFDerivAt.2).hasFDerivAt hint
    have h2 : (t ∘ χ.symm) ∘ Ψ =ᶠ[𝓝 (seamInclusion a)]
        fun z => c * (EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ) z :=
      hcol.mono fun z hz => hz.1
    exact fun v => DFunLike.congr_fun (((hΨa ▸ h1 : HasFDerivAt (t ∘ χ.symm) _
      (Ψ (seamInclusion a))).comp _ hΨd.hasFDerivAt).unique
        (((EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ).hasFDerivAt.const_mul c
          ).congr_of_eventuallyEq h2)) v
  have hks : k (seamParameterPoint s₀ id a) = k s := congrArg k hsa
  have hsps : seamParameterSign oS s₀ id a =
      frameSign (oN.toFun (k (seamParameterPoint s₀ id a))) ⇑b := by
    rw [← hb, seamParameterSign, ← (frameSign_mfderiv_of_preservesAt (hko _)).2]
    refine congrArg _ (funext fun i => ?_)
    rw [mfderiv_comp a (hk.mdifferentiableAt (by simp)) hσp]
    rfl
  rw [hsps, hε, frameSign_boundary_coordinates hf (hfo _) hC.contMDiff_height
    (by rw [hks]; exact hpos) (by rw [hks]; exact hnear) hD hDt b fun i => by rw [← hb]; exact hchain _, hpt]
  have hcs : A₀.chartSign x = frameSign (P.orientation.toFun x) (fun i =>
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [AngularForm.Data.chartSign, hAo]
  erw [← hcs]
  have h2 : A₀.chartSign x * A₀.chartSign x = 1 := by
    rw [AngularForm.Data.chartSign]
    unfold frameSign
    split_ifs <;> norm_num
  have h1 : D.toLinearMap.det / |D.toLinearMap.det| * (D.toLinearMap.det / |D.toLinearMap.det|)
      = 1 := by
    have h : D.toLinearMap.det ≠ 0 :=
      (LinearEquiv.ofInjectiveEndo D.toLinearMap hD).isUnit_det'.ne_zero
    rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_ne_zero h h)]
  show ε * (-(D.toLinearMap.det / |D.toLinearMap.det|) * A₀.chartSign x) *
    (σ * (-1) ^ n * A₀.chartSign x * (D.toLinearMap.det / |D.toLinearMap.det|)) = _
  linear_combination (-(ε * σ * (-1) ^ n)) * (A₀.chartSign x * A₀.chartSign x) * h1 +
    (-(ε * σ * (-1) ^ n)) * h2

/-- In degree zero the smooth form vanishes at the seam where the propagator does. -/
theorem diagonal_eq_zero {f : Q.M → P.M} {η γ : Q.PairForm n}
    (hγ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ) {σ : ℝ} {z : Q.M}
    (hrx : r (f z) = f z) (hηz : n = 0 → ∀ y, z ≠ y → η (z, y) = 0)
    (hη : ∀ᶠ q in 𝓝 (z, z), η q =
      σ • Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f f) (meanPullback A₀ A₀.e A₀.e -
          Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map r id) (meanPullback A₀ A₀.e A₀.e)) q - γ q) :
    n = 0 → γ (z, z) = 0 := by
  intro hn
  subst hn
  set I := 𝓡∂ (0 + 1)
  set II := I.prod I
  set e := extChartAt I z
  set v : Fin 0 → PointVector 0 × PointVector 0 := fun i => i.elim0
  set F := fun w => Manifold.formInChartB II (z, z) γ (e z, w) v
  set u : ℝ → PointVector 0 := fun ρ => e z + ρ • EuclideanSpace.single 0 1
  have hu : Tendsto u (𝓝[>] 0) (𝓝[range I] (e z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun ρ (hρ : 0 < ρ) => ?_⟩
    · have h : Continuous u := by fun_prop
      simpa [u] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · rw [range_modelWithCornersEuclideanHalfSpace]
      have := extChartAt_target_subset_range z (mem_extChartAt_target (I := I) z)
      rw [range_modelWithCornersEuclideanHalfSpace] at this
      show 0 ≤ u ρ 0
      have h0 : u ρ 0 = e z 0 + ρ := by simp [u]
      rw [h0]
      exact add_nonneg this hρ.le
  have hut : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), u ρ ∈ e.target :=
    hu.eventually (extChartAt_target_mem_nhdsWithin z)
  have hu' : Tendsto u (𝓝[>] 0) (𝓝[e.target] (e z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hu.mono_right nhdsWithin_le_nhds, hut⟩
  have hF : ContinuousOn F e.target := by
    have h := (hγ (z, z)).continuousOn
    rw [extChartAt_prod] at h
    exact (ContinuousAlternatingMap.apply ℝ (PointVector 0 × PointVector 0) ℝ v).continuous
      |>.comp_continuousOn (h.comp (continuous_const.prodMk continuous_id).continuousOn
        fun w hw => ⟨mem_extChartAt_target z, hw⟩)
  have hsym : ∀ w, (extChartAt II (z, z)).symm (e z, w) = (z, e.symm w) := fun w => by
    rw [extChartAt_prod]
    exact Prod.ext (extChartAt_to_inv z) rfl
  have hy : Tendsto (fun ρ => e.symm (u ρ)) (𝓝[>] 0) (𝓝 z) := by
    have h :=
      ((continuousOn_extChartAt_symm (I := I) z) _ (mem_extChartAt_target z)).tendsto.comp hu'
    rwa [extChartAt_to_inv] at h
  have hzero : ∀ q V, q.1 = z → q.2 ≠ z → η q = σ • Manifold.pullback II II (Prod.map f f)
      (meanPullback A₀ A₀.e A₀.e - Manifold.pullback II II (Prod.map r id)
        (meanPullback A₀ A₀.e A₀.e)) q - γ q → γ q V = 0 := by
    rintro ⟨y₁, y⟩ V (rfl : y₁ = z) hyz h
    have h' := DFunLike.congr_fun h V
    rw [hηz rfl y (Ne.symm hyz)] at h'
    have hpt : ∀ (p₁ p₂ : P.M × P.M) (V₁ V₂ : Fin 0 → PointVector 0 × PointVector 0), p₁ = p₂ →
        meanPullback A₀ A₀.e A₀.e p₁ V₁ = meanPullback A₀ A₀.e A₀.e p₂ V₂ := by
      rintro p _ V₁ V₂ rfl
      exact congrArg _ (Subsingleton.elim _ _)
    have hsame : Manifold.pullback II II (Prod.map f f) (meanPullback A₀ A₀.e A₀.e -
        Manifold.pullback II II (Prod.map r id) (meanPullback A₀ A₀.e A₀.e)) (y₁, y) V = 0 :=
      sub_eq_zero.2 (hpt _ (Prod.map r id (Prod.map f f (y₁, y))) _ _ (Prod.ext hrx.symm rfl))
    have h'' : (0 : ℝ) = σ * 0 - γ (y₁, y) V :=
      h'.trans (congrArg (fun x : ℝ => σ * x - γ (y₁, y) V) hsame)
    linarith
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), F (u ρ) = 0 := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds hy).eventually hη, hut,
      eventually_mem_nhdsWithin] with ρ hρη hρt (hρ : 0 < ρ)
    refine hzero ((extChartAt II (z, z)).symm (e z, u ρ)) _ (by rw [hsym]) ?_ (hsym (u ρ) ▸ hρη)
    rw [hsym]
    intro h
    have := e.right_inv hρt
    rw [show e.symm (u ρ) = z from h] at this
    simp [u, hρ.ne'] at this
  have hlim := tendsto_nhds_unique
    (((hF _ (mem_extChartAt_target z)).tendsto.comp hu').congr' hev) tendsto_const_nhds
  have hFz : ∀ q : Q.M × Q.M, (z, z) = q → ∀ V : Fin 0 → PointVector 0 × PointVector 0,
      γ q V = γ (z, z) v := by
    rintro _ rfl V
    exact congrArg _ (Subsingleton.elim _ _)
  refine ContinuousAlternatingMap.ext fun V => ?_
  show γ (z, z) V = 0
  rw [Subsingleton.elim V v, ← hlim]
  exact (hFz _ (by rw [hsym, extChartAt_to_inv]) _).symm

section Gluing

variable {P₁ P₂ : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (hAo : A₀.orientation = P.orientation) (hs : ∀ x, A₀.s x = 0)
  (hgr : ∀ a b, ‖a‖ = ‖b‖ → A₀.g a = A₀.g b) (hsW : range G.seam ⊆ W₀)
  (ht0 : ∀ x ∈ W₀, (t x = 0 ↔ x ∈ range G.seam) ∧ (t x = 0 → r x = x))
  {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {δ : ℝ}
  (hC : IsSeamCollar (k := n) G.seam V B p t δ) (hes : ∀ x ∈ V, es x = es (G.seam (p x)))
  {s₀ : G.S} {Φ : PointVector n → PointVector n} {W : Set (SeamVector n)}
  {T : Set (PointVector n)}
  {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}

include hW heW hr hrW hAo hs hgr hsW ht0 hC hes in
/-- **The flux into the second piece is one.** -/
theorem seamParameterSign_mul_integral_snd
    (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
      (EuclideanSpace.single 0 1) < 0) (g : GaugeFixing P₂) {γ : P₂.PairForm n}
    (hγ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (hL : IsPolarLeg s₀ id W T
      (collarLeg g.propagator (seamPointSnd G) (seamPointSnd G s₀) Φ) A)
    (hΦ : ContinuousOn Φ T)
    (hmem : ∀ z ∈ T, 0 ≤ z 0 → Φ z ∈ (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).target ∧
      G.fold (Sum.inr ((extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).symm (Φ z))) =
        B ((extChartAt (𝓡 n) s₀).symm (horizontal z), -1 * z 0) ∧
      (z 0 = 0 → (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).symm (Φ z) =
        seamPointSnd G ((extChartAt (𝓡 n) s₀).symm (horizontal z))))
    {a : SeamVector n} (ha : a ∈ W) {s : G.S} (hsa : (extChartAt (𝓡 n) s₀).symm a = s)
    (hη : ∀ᶠ q in 𝓝 (seamPointSnd G s, seamPointSnd G s), g.propagator q =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr)) (meanPullback A₀ A₀.e A₀.e -
          Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map r id) (meanPullback A₀ A₀.e A₀.e)) q - γ q) :
    seamParameterSign G.seamOrientation s₀ id a * (-1) ^ n *
      ∫ b : SeamVector n, (‖polarPoint 1 b‖ ^ n)⁻¹ *
        A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
          (fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) = 1 := by
  set f : P₂.M → P.M := G.fold ∘ Sum.inr
  obtain ⟨-, -, -, -, -, ⟨hπ, -, -, -⟩, ⟨-, hjm, hpre, -⟩, -⟩ := G.isCutAlong
  obtain ⟨-, ho⟩ := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 G.preserves_fold
  have hseam : ∀ s, f (P₂.incl (G.seam₂ s)) = G.seam s := fun s => congrFun hjm s
  have hfix : ∀ s, r (G.seam s) = G.seam s := fun s =>
    (ht0 _ (hsW ⟨s, rfl⟩)).2 ((ht0 _ (hsW ⟨s, rfl⟩)).1.2 ⟨s, rfl⟩)
  have hnear : ∀ᶠ y in 𝓝 (P₂.incl (G.seam₂ s)),
      (𝓡∂ (n + 1)).IsBoundaryPoint y → t (f y) = 0 := by
    obtain ⟨-, hn⟩ := eventually_mem_range_of_copy G.isCutAlong
      (show Sum.inr (P₂.incl (G.seam₂ s)) ∈ _ from Or.inr ⟨s, rfl⟩)
    filter_upwards [(continuous_inr.tendsto _).eventually hn] with y hy hyb
    obtain ⟨s', hs'⟩ := hy (ModelWithCorners.boundaryPoint_inr y hyb)
    show t (G.fold (Sum.inr y)) = 0
    rw [← hs']
    exact (ht0 _ (hsW ⟨s', rfl⟩)).1.2 ⟨s', rfl⟩
  have hη' := hη.mono fun q hq => hq.trans (congrArg (· - γ q) (one_smul ℝ _).symm)
  have hγ₀ := diagonal_eq_zero (A₀ := A₀) (f := f) hγ (σ := 1)
    (z := seamPointSnd G s) (by show r (f _) = f _; rw [seamPointSnd, hseam, hfix])
    (fun hn y hy => by
      subst hn
      refine ContinuousAlternatingMap.ext fun v => ?_
      refine Eq.trans ?_ (g.isPropagator.2.1 (G.seam₂ s) (G.seam₂_spec.2.2.2.2 ⟨s, rfl⟩) y hy
        (fun i => i.elim0) fun i => i.elim0)
      exact congrArg _ (Subsingleton.elim _ _)) hη'
  have hflux := seamParameterSign_mul_integral_collarLeg (f := f) hW heW hr hrW hAo hs hgr
    (hπ.comp ContMDiff.inr) ho G.seam₂_spec.1 (oN := -P₂.boundaryOrientation) (ε := -1)
    (fun z b => (frameSign_neg_basis (P₂.boundaryOrientation.toFun z) b).trans (neg_one_mul _).symm)
    G.seam₂_spec.2.2.1 hseam hsW hfix hC hes (c := -1) (Or.inr rfl) hγ
    (σ := 1) hL hΦ hmem ha hsa (by simpa using hneg s) hnear hγ₀ hη'
  have hsq : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((-1 : ℝ) ^ n) * hflux + hsq

include hW in
/-- The germ of the first propagator with its points exchanged. -/
theorem transposeForm_germ {f : Q.M → P.M} (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hr : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r W₀) {η γ : Q.PairForm n} {z : Q.M}
    (hz : f z ∈ W₀) (hη : ∀ᶠ q in 𝓝 (z, z), η q =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f f) (meanPullback A₀ A₀.e A₀.e -
          Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map id r) (meanPullback A₀ A₀.e A₀.e)) q - γ q) :
    ∀ᶠ q in 𝓝 (z, z), transposeForm η q = (-1 : ℝ) ^ (n + 1) •
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f f) (meanPullback A₀ A₀.e A₀.e -
          Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map r id) (meanPullback A₀ A₀.e A₀.e)) q - transposeForm γ q := by
  set I := 𝓡∂ (n + 1)
  set II := I.prod I
  set h := meanPullback A₀ A₀.e A₀.e
  have hsq : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  have hsym : ∀ (p : P.M × P.M) (V : Fin n → PointVector n × PointVector n),
      h p.swap (fun i => ((V i).2, (V i).1)) = (-1) ^ (n + 1) * h p V := fun p V => by
    have h1 : (-1 : ℝ) ^ (n + 1) * transposeForm h p V = h p V :=
      DFunLike.congr_fun (congrFun (smul_transposeForm_meanPullback A₀ A₀.e A₀.e) p) V
    have h2 : transposeForm h p V = (-1) ^ (n + 1) * h p V := by
      conv_rhs => rw [← h1]
      rw [← mul_assoc, hsq, one_mul]
    exact (transposeForm_apply h p V).symm.trans h2
  clear_value h
  have hsw : ∀ᶠ q in 𝓝 (z, z), η q.swap =
      Manifold.pullback II II (Prod.map f f)
        (h - Manifold.pullback II II (Prod.map id r) h) q.swap -
        γ q.swap := (continuous_swap.tendsto (z, z)).eventually hη
  have hW1 : ∀ᶠ q in 𝓝 (z, z), f q.1 ∈ W₀ :=
    ((hf.continuous.tendsto z).comp (continuous_fst.tendsto (z, z))).eventually
      (hW.isOpen.mem_nhds hz)
  filter_upwards [hsw, hW1] with q hq hq1
  refine ContinuousAlternatingMap.ext fun (v : Fin n → PointVector n × PointVector n) => ?_
  set v' : Fin n → PointVector n × PointVector n := fun i => ((v i).2, (v i).1)
  have hpull : ∀ (α : P.PairForm n) (q : Q.M × Q.M) (v : Fin n → PointVector n × PointVector n),
      Manifold.pullback II II (Prod.map f f) α q v = α (f q.1, f q.2) fun i =>
        (mfderiv I I f q.1 (v i).1, mfderiv I I f q.2 (v i).2) := fun α q v => by
    refine congrArg (α (f q.1, f q.2)) (funext fun i => ?_)
    show mfderiv II II (Prod.map f f) q (v i) = _
    rw [mfderiv_prodMap (hf.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
    rfl
  have hrd : MDifferentiableAt I I r (f q.1) :=
    (hr.contMDiffAt (hW.isOpen.mem_nhds hq1)).mdifferentiableAt (by simp)
  set V : Fin n → PointVector n × PointVector n := fun i =>
    (mfderiv I I f q.1 (v i).1, mfderiv I I f q.2 (v i).2)
  set V' : Fin n → PointVector n × PointVector n := fun i => ((V i).2, (V i).1)
  have h1 : Manifold.pullback II II (Prod.map id r) h (f q.2, f q.1) V' =
      (-1) ^ (n + 1) * Manifold.pullback II II (Prod.map r id) h (f q.1, f q.2) V := by
    rw [pullback_prodMap_apply mdifferentiableAt_id hrd,
      pullback_prodMap_apply hrd mdifferentiableAt_id, mfderiv_id]
    exact hsym (r (f q.1), f q.2)
      fun i => ((show PointVector n from mfderiv I I r (f q.1) (V i).1), (V i).2)
  have h2 : h (f q.2, f q.1) V' = (-1) ^ (n + 1) * h (f q.1, f q.2) V := hsym (f q.1, f q.2) V
  refine ((transposeForm_apply η q v).trans (DFunLike.congr_fun hq v')).trans ?_
  show Manifold.pullback II II (Prod.map f f) (h - Manifold.pullback II II (Prod.map id r) h)
      q.swap v' - γ q.swap v' = (-1) ^ (n + 1) * Manifold.pullback II II (Prod.map f f)
        (h - Manifold.pullback II II (Prod.map r id) h) q v - transposeForm γ q v
  rw [hpull, hpull, transposeForm_apply γ q v]
  refine congrArg (· - γ q.swap v') ?_
  show h (f q.2, f q.1) V' - Manifold.pullback II II (Prod.map id r) h (f q.2, f q.1) V' =
    (-1) ^ (n + 1) * (h (f q.1, f q.2) V -
      Manifold.pullback II II (Prod.map r id) h (f q.1, f q.2) V)
  rw [h1, h2, mul_sub]

include hW heW hr hrW hAo hs hgr hsW ht0 hC hes in
/-- **The flux into the first piece is one.** -/
theorem seamParameterSign_mul_integral_fst
    (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
      (EuclideanSpace.single 0 1)) (g : GaugeFixing P₁) {γ : P₁.PairForm n}
    (hγ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (hL : IsPolarLeg s₀ id W T
      (collarLeg (transposeForm g.propagator) (seamPointFst G) (seamPointFst G s₀) Φ) A)
    (hΦ : ContinuousOn Φ T)
    (hmem : ∀ z ∈ T, 0 ≤ z 0 → Φ z ∈ (extChartAt (𝓡∂ (n + 1)) (seamPointFst G s₀)).target ∧
      G.fold (Sum.inl ((extChartAt (𝓡∂ (n + 1)) (seamPointFst G s₀)).symm (Φ z))) =
        B ((extChartAt (𝓡 n) s₀).symm (horizontal z), 1 * z 0) ∧
      (z 0 = 0 → (extChartAt (𝓡∂ (n + 1)) (seamPointFst G s₀)).symm (Φ z) =
        seamPointFst G ((extChartAt (𝓡 n) s₀).symm (horizontal z))))
    {a : SeamVector n} (ha : a ∈ W) {s : G.S} (hsa : (extChartAt (𝓡 n) s₀).symm a = s)
    (hη : ∀ᶠ q in 𝓝 (seamPointFst G s, seamPointFst G s), g.propagator q =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl)) (meanPullback A₀ A₀.e A₀.e -
          Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map id r) (meanPullback A₀ A₀.e A₀.e)) q - γ q) :
    seamParameterSign G.seamOrientation s₀ id a *
      ∫ b : SeamVector n, (‖polarPoint 1 b‖ ^ n)⁻¹ *
        A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
          (fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) = 1 := by
  set f : P₁.M → P.M := G.fold ∘ Sum.inl
  obtain ⟨-, -, -, -, -, ⟨hπ, -, -, -⟩, ⟨hjp, -, hpre, -⟩, -⟩ := G.isCutAlong
  obtain ⟨ho, -⟩ := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 G.preserves_fold
  have hseam : ∀ s, f (P₁.incl (G.seam₁ s)) = G.seam s := fun s => congrFun hjp s
  have hfix : ∀ s, r (G.seam s) = G.seam s := fun s =>
    (ht0 _ (hsW ⟨s, rfl⟩)).2 ((ht0 _ (hsW ⟨s, rfl⟩)).1.2 ⟨s, rfl⟩)
  have hnear : ∀ᶠ y in 𝓝 (P₁.incl (G.seam₁ s)),
      (𝓡∂ (n + 1)).IsBoundaryPoint y → t (f y) = 0 := by
    obtain ⟨-, hn⟩ := eventually_mem_range_of_copy G.isCutAlong
      (show Sum.inl (P₁.incl (G.seam₁ s)) ∈ _ from Or.inl ⟨s, rfl⟩)
    filter_upwards [(continuous_inl.tendsto _).eventually hn] with y hy hyb
    obtain ⟨s', hs'⟩ := hy (ModelWithCorners.boundaryPoint_inl y hyb)
    show t (G.fold (Sum.inl y)) = 0
    rw [← hs']
    exact (ht0 _ (hsW ⟨s', rfl⟩)).1.2 ⟨s', rfl⟩
  have hfz : f (seamPointFst G s) = G.seam s := hseam s
  have hη' := transposeForm_germ hW (f := f) (hπ.comp ContMDiff.inl) hr
    (hfz ▸ hsW ⟨s, rfl⟩) hη
  have hγ' : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (transposeForm γ) :=
    hγ.pullback fun q => FieldTheoryResults.BVBFV.contMDiff_swap q
  have hγ₀ := diagonal_eq_zero (A₀ := A₀) (f := f) (η := transposeForm g.propagator) hγ'
    (z := seamPointFst G s) (by rw [hfz, hfix])
    (fun hn y hy => by
      subst hn
      refine ContinuousAlternatingMap.ext fun v => (transposeForm_apply _ _ v).trans ?_
      refine Eq.trans ?_ (g.isPropagator.2.2.1 (G.seam₁ s) (G.seam₁_spec.2.2.2.2 ⟨s, rfl⟩) y
        (Ne.symm hy) (fun i => i.elim0) fun i => i.elim0)
      exact congrArg _ (Subsingleton.elim _ _)) hη'
  have hflux := seamParameterSign_mul_integral_collarLeg (f := f) hW heW hr hrW hAo hs hgr
    (hπ.comp ContMDiff.inl) ho G.seam₁_spec.1 (oN := P₁.boundaryOrientation) (ε := 1)
    (fun z b => (one_mul _).symm) G.seam₁_spec.2.2.1 hseam hsW hfix hC hes (c := 1) (Or.inl rfl)
    hγ' hL hΦ hmem ha hsa (by simpa using hpos s) hnear hγ₀ hη'
  have hsq : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [hflux]
  linear_combination hsq

end Gluing

end QuantisationTheory.BVBFV

end
