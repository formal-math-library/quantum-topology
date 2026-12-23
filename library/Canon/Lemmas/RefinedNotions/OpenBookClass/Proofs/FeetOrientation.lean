/-
The feet of the tunnels of a book stand on its binding in the order of the orientation.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition.Core
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.Hairpins
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.LoopOrientation
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.FrameTunnels

/-!
# The orientation of the feet

A tunnel of a book has two feet on the boundary torus of the tube.  In the coordinates of the tunnel
a band about its belt has a sign, and this sign says in which direction the points of the two feet
follow each other along the binding.

## Main results

* `FurtherProofs.ContactClass.exists_isPositiveTriple_iff_det`: the sign of coordinates.
* `FurtherProofs.ContactClass.BookFrame.strictAnti_position`: the direction of the feet.
-/

open Set Filter Function Topology Module Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery HeegaardFloer FarFloer.LensSpace
open FloerAnalysis.Isotopy (IsBand bandDeriv)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- Determinants of triples in the product of the line and the plane. -/
theorem det_realComplexBasis (u v w : ℝ × ℂ) : realComplexBasis.det ![u, v, w] =
    u.1 * signedArea v.2 w.2 - v.1 * signedArea u.2 w.2 + w.1 * signedArea u.2 v.2 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, realComplexBasis_repr_zero, realComplexBasis_repr_one,
    realComplexBasis_repr_two, signedArea]
  simp
  ring

/-- Coordinates of an oriented three-manifold carry the sign of determinants to that of triples, up
to one sign. -/
theorem exists_isPositiveTriple_iff_det {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) {f : ℝ × ℂ → M}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f) :
    ∃ σ : ℝ, ∀ (p u v w : ℝ × ℂ), IsPositiveTriple o (f p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p u)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p v) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p w) ↔
        0 < σ * realComplexBasis.det ![u, v, w] := by
  have key : ∀ {σ : ℝ} {p : ℝ × ℂ} {A : (ℝ × ℂ) ≃ₗ[ℝ] TangentSpace (𝓡 3) (f p)}
      {b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (f p))} (u v w : ℝ × ℂ),
      (∀ v, A v = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p v) →
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (f p) →
      0 < σ * b.det (fun i => A (realComplexBasis i)) →
      (IsPositiveTriple o (f p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p u)
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p v) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p w) ↔
        0 < σ * realComplexBasis.det ![u, v, w]) := by
    intro σ p A b u v w hA hb hσ
    have h1 : b.det ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p u, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p v,
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p w] =
        b.det (fun i => A (realComplexBasis i)) * realComplexBasis.det ![u, v, w] := by
      refine Eq.trans (congrArg b.det (funext fun i => ?_)) (DFunLike.congr_fun
        (AlternatingMap.eq_smul_basis_det realComplexBasis (b.det.compLinearMap A.toLinearMap))
          ![u, v, w])
      fin_cases i
      exacts [(hA u).symm, (hA v).symm, (hA w).symm]
    rw [isPositiveTriple_iff hb, h1]
    rcases mul_pos_iff.1 hσ with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [mul_pos_iff_of_pos_left h3, mul_pos_iff_of_pos_left h2]
    · rw [← neg_mul_neg, ← neg_mul_neg σ, mul_pos_iff_of_pos_left (neg_pos.2 h3),
        mul_pos_iff_of_pos_left (neg_pos.2 h2)]
  have hstd : ∀ {p : ℝ × ℂ} (A : (ℝ × ℂ) ≃ₗ[ℝ] TangentSpace (𝓡 3) (f p))
      (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (f p))),
      Orientation.reindex ℝ _ (finCongr A.finrank_eq) (Orientation.map _ A
        stdOrientationRealComplex) = (b.reindex
          (finCongr finrank_euclideanSpace_fin.symm)).orientation ↔
        0 < b.det fun i => A (realComplexBasis i) := fun A b => by
    rw [stdOrientationRealComplex_eq]
    exact Manifold.reindex_map_orientation_eq_iff finrank_real_prod_complex
      finrank_euclideanSpace_fin A.finrank_eq realComplexBasis b A
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (Manifold.Orientation.ofModel
    𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) o (n := ∞) (by simp) isPreconnected_univ
      (fun x _ => hf x) with h | h
  · refine ⟨1, fun p u v w => ?_⟩
    obtain ⟨A, hA, hAo⟩ := h p (mem_univ _)
    obtain ⟨b, hb⟩ := exists_positiveBasis o (f p)
    refine key u v w hA hb ?_
    rw [one_mul]
    exact (hstd A b).1 (hAo.trans hb.symm)
  · refine ⟨-1, fun p u v w => ?_⟩
    obtain ⟨A, hA, hAo⟩ := h p (mem_univ _)
    obtain ⟨b, hb⟩ := exists_positiveBasis o (f p)
    refine key u v w hA hb ?_
    rw [neg_one_mul, neg_pos]
    refine lt_of_le_of_ne (not_lt.1 fun h1 => ?_) (b.isUnit_det (realComplexBasis.map A)).ne_zero
    exact Module.Ray.ne_neg_self _ (hb.symm.trans (((hstd A b).2 h1).symm.trans hAo))

/-- Equal points have the same positive triples. -/
theorem IsPositiveTriple.congr {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {x y : M} (h : x = y) {u v w : EuclideanSpace ℝ (Fin 3)}
    (hx : IsPositiveTriple o x u v w) : IsPositiveTriple o y u v w := by
  subst h
  exact hx

/-- A continuous lift of a differentiable map through coordinates is differentiable, and the
derivatives correspond. -/
theorem differentiableAt_lift {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℂ → M} {g : E → M} {Q : E → ℝ × ℂ} {p : E}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f (Q p))
    (hg : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) g p) (hQ : ContinuousAt Q p) (h : g =ᶠ[𝓝 p] f ∘ Q) :
    DifferentiableAt ℝ Q p ∧ ∀ v : E, (mfderiv 𝓘(ℝ, E) (𝓡 3) g p v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (Q p) (fderiv ℝ Q p v) := by
  have h1 : Q =ᶠ[𝓝 p] hf.localInverse ∘ g := by
    filter_upwards [h, hQ.eventually hf.localInverse_eventuallyEq_left] with x hx hx'
    rw [comp_apply, hx]
    exact hx'.symm
  have h2 : DifferentiableAt ℝ Q p := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ h1
    have h3 := hf.localInverse_mdifferentiableAt (by simp)
    rw [show f (Q p) = g p from h.self_of_nhds.symm] at h3
    exact h3.comp p hg
  refine ⟨h2, fun v => ?_⟩
  rw [h.mfderiv_eq]
  refine (mfderiv_comp_apply p (hf.mdifferentiableAt (by simp)) h2.mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S}

namespace BookFrame

/-- The orientation of the surface of a book in coordinates in which a function is not positive
exactly on the tube with tunnels. -/
theorem isPositiveTriple_of_chart {f : ℝ × ℂ → X.carrier} {q : ℝ × ℂ}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f q) {δ : ℝ × ℂ → ℝ}
    (hδ : ∀ᶠ z in 𝓝 q, (f z ∈ tunnelBody (backTube B.tube) B.tunnel ↔ δ z ≤ 0)) {p : B.Surface}
    (hp : B.inclusion p = f q) {a b : ℂ} (hab : 0 < (conj a * b).im) {w : ℝ × ℂ}
    (hw : 0 < fderiv ℝ δ q w) :
    IsPositiveTriple X.orientation (f q)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) B.inclusion p a : EuclideanSpace ℝ (Fin 3))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) B.inclusion p b : EuclideanSpace ℝ (Fin 3))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f q w) := by
  have hδd : DifferentiableAt ℝ δ q := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hw
    exact lt_irrefl (0 : ℝ) hw
  let D : B.Surface × ℝ → X.carrier := fun z => B.collar (B.toLevel z.1, z.2)
  have hΦ : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (fun z : B.Surface × ℝ => (B.toLevel z.1, z.2)) (p, 0) :=
    (B.toLevel.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph _
  have hD : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ D (p, 0) :=
    hΦ.comp _ _ (B.isCollar.isLocalDiffeomorph (B.toLevel p, 0))
  have hDo : (B.complexOrientation.prod Diag.lineOrientation).PreservesAt (-X.orientation) D
      (p, 0) :=
    Manifold.Orientation.PreservesAt.comp (B.isCollar.preserves (B.toLevel p, 0))
      ((B.preserves p).prodMap (Manifold.Orientation.preservesAt_id Diag.lineOrientation (0 : ℝ))
        (B.toLevel.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id)
      (B.isCollar.isLocalDiffeomorph.mdifferentiable (by simp) _) (hΦ.mdifferentiableAt (by simp))
  have hDc : Tendsto D (𝓝 (p, 0)) (𝓝 (f q)) := by
    rw [← hp]
    exact (hD.mdifferentiableAt (by simp)).continuousAt
  have hinv : hf.localInverse (f q) = q := hf.localInverse_left_inv hf.localInverse_mem_target
  have hg : Tendsto hf.localInverse (𝓝 (f q)) (𝓝 q) := by
    have := hf.localInverse_contMDiffAt.continuousAt
    rwa [ContinuousAt, hinv] at this
  refine (isPositiveTriple_of_collar (f := fun x => -δ (hf.localInverse x)) B.complexOrientation_eq
    hD hDo ?_ hab (v := (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f q w))
      ?_).congr hp
  · filter_upwards [hDc.eventually hf.localInverse_eventuallyEq_right, (hg.comp hDc).eventually hδ]
      with z h1 h2
    have h3 : f (hf.localInverse (D z)) = D z := h1
    rw [comp_apply, h3, B.isCollar.mem_body_iff] at h2
    rw [neg_lt_zero, ← not_le, ← h2, not_le]
  · have hδ' : DifferentiableAt ℝ (fun z => -δ z) (hf.localInverse (f q)) := by
      rw [hinv]
      exact hδd.neg
    have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => -δ (hf.localInverse x)) (f q) :=
      hδ'.mdifferentiableAt.comp (f q) (hf.localInverse_mdifferentiableAt (by simp))
    have h1 := mfderiv_comp_apply q hgd (hf.mdifferentiableAt (by simp)) w
    have h2 : (fun x => -δ (hf.localInverse x)) ∘ f =ᶠ[𝓝 q] fun z => -δ z := by
      filter_upwards [hf.localInverse_eventuallyEq_left] with z hz
      exact congrArg (fun z => -δ z) hz
    rw [h2.mfderiv_eq, mfderiv_eq_fderiv, fderiv_fun_neg] at h1
    have h3 : ∀ x, x = f q → (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
        (fun x => -δ (hf.localInverse x)) x
          (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f q w)) < 0 := by
      rintro _ rfl
      exact lt_of_eq_of_lt h1.symm (neg_lt_zero.2 hw)
    exact h3 _ hp

/-- The coordinates of a tunnel as a map of the product of the line and the plane. -/
theorem isLocalDiffeomorph_tunnel (B : BookFrame S) (j : Fin B.number) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => B.tunnel j (SpinClass.axes p) := fun p =>
  (SpinClass.axes.toDiffeomorph.isLocalDiffeomorph p).comp _ _
    ((B.isPageTunnels.isTunnelCharts.1 j).1 _)

/-- The sign of the coordinates of a tunnel is that of a band about its belt. -/
theorem mul_pos_of_isBand {j : Fin B.number} {N : ℝ × ℝ → B.Surface} (hN : IsBand N)
    (hNι : ∀ p : ℝ × ℝ, |p.2| < 1 →
      B.inclusion (N p) = B.tunnel j (Surgery.sidePoint (p.2 / 2) (Circle.exp p.1))) {κ σ : ℝ}
    (hκ : 0 < κ * signedArea (bandDeriv N (0, 0) ((1 : ℝ), (0 : ℝ)))
      (bandDeriv N (0, 0) ((0 : ℝ), (1 : ℝ))))
    (hσ : ∀ (p u v w : ℝ × ℂ), IsPositiveTriple X.orientation (B.tunnel j (SpinClass.axes p))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => B.tunnel j (SpinClass.axes p)) p u)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => B.tunnel j (SpinClass.axes p)) p v)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => B.tunnel j (SpinClass.axes p)) p w) ↔
        0 < σ * realComplexBasis.det ![u, v, w]) : 0 < κ * σ := by
  let Q : ℝ × ℝ → ℝ × ℂ := fun p =>
    SpinClass.axes.symm (Surgery.sidePoint (p.2 / 2) (Circle.exp p.1))
  let f : ℝ × ℂ → X.carrier := fun p => B.tunnel j (SpinClass.axes p)
  have hf := B.isLocalDiffeomorph_tunnel j
  have hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ B.inclusion :=
    (contMDiff_level B.isCollar.isLocalDiffeomorph).comp B.toLevel.contMDiff
  have hQc : Continuous Q := SpinClass.axes.symm.continuous.comp (Surgery.continuous_sidePoint.comp
    (f := fun p : ℝ × ℝ => (p.2 / 2, Circle.exp p.1)) (by fun_prop))
  have hfQ : ∀ p : ℝ × ℝ, |p.2| < 1 → B.inclusion (N p) = f (Q p) := fun p hp => by
    rw [hNι p hp]
    exact congrArg (B.tunnel j) (SpinClass.axes.apply_symm_apply _).symm
  have hNd := hN.contMDiff.mdifferentiableAt (x := (0, 0)) (by simp)
  obtain ⟨hQd, hQv⟩ := differentiableAt_lift (g := B.inclusion ∘ N) (Q := Q) (p := (0, 0)) (hf _)
    ((hι.mdifferentiableAt (by simp)).comp _ hNd) hQc.continuousAt (by
      filter_upwards [(isOpen_lt (continuous_snd.abs) continuous_const).mem_nhds
        (by simp : |((0, 0) : ℝ × ℝ).2| < 1)] with p hp
      exact hfQ p hp)
  have hr : 0 < √(sideSq 0) := Real.sqrt_pos.2 (sideSq_pos (by simp))
  have him : ∀ v : ℝ × ℝ, (fderiv ℝ Q (0, 0) v).2.im = v.2 / 2 := fun v => by
    have h1 := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp (0, 0)
      hQd.hasFDerivAt
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 / 2) ((2⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (0, 0) := by
      simpa [div_eq_inv_mul] using
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0, 0) : ℝ × ℝ))).const_mul (2⁻¹ : ℝ)
    exact (DFunLike.congr_fun (h1.unique h2) v).trans (by simp [div_eq_inv_mul])
  have hre : (fderiv ℝ Q (0, 0) (1, 0)).2.re = √(sideSq 0) := by
    have h1 := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (HasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ => (θ, (0 : ℝ))) (0 : ℝ) hQd.hasFDerivAt
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
    refine h1.unique ?_
    have h2 := (Real.hasDerivAt_sin 0).const_mul √(sideSq 0)
    rw [Real.cos_zero, mul_one] at h2
    refine h2.congr_of_eventuallyEq (.of_forall fun θ => ?_)
    simp [Q, SpinClass.axes, Surgery.sidePoint]
  have hw : 0 < fderiv ℝ (fun z => modelDefect (SpinClass.axes z)) (Q (0, 0)) (1, 0) := by
    have h1 : ContDiff ℝ ∞ fun z => modelDefect (SpinClass.axes z) := by
      have h2 := Complex.imCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := ∞))
      have h3 := Complex.reCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := ∞))
      exact (contDiff_const.sub (h2.pow 2)).sub (contDiff_const.mul (contDiff_const.sub
        (Real.smoothTransition.contDiff.comp ((contDiff_fst.pow 2).add (h3.pow 2)))))
    have h2 : Q (0, 0) = (√(sideSq 0), 0) := by
      simp [Q, SpinClass.axes, Surgery.sidePoint]
      rfl
    rw [h2]
    have h3 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℂ))) √(sideSq 0)
      ((h1.differentiable (by simp)) _).hasFDerivAt
        ((hasDerivAt_id (√(sideSq 0))).prodMk (hasDerivAt_const (√(sideSq 0)) (0 : ℂ)))
    have h4 : sideSq 0 = 1 / 2 := Real.smoothTransition_eq_half_iff.1
      ((smoothTransition_sideSq (by simp)).trans (by simp))
    have h5 : HasDerivAt (fun t : ℝ => 1 - 2 * (1 - Real.smoothTransition (t ^ 2)))
        (2 * (2 * (2 * √(sideSq 0)))) √(sideSq 0) := by
      have h6 : HasDerivAt Real.smoothTransition 2 (√(sideSq 0) ^ 2) := by
        rw [Real.sq_sqrt (sideSq_mem 0).1, h4]
        exact Real.smoothTransition_hasDerivAt_half
      have h7 := HasDerivAt.comp (h := fun t : ℝ => t ^ 2) √(sideSq 0) h6 (hasDerivAt_pow 2 _)
      refine (((h7.const_sub 1).const_mul 2).const_sub 1).congr_deriv ?_
      simp
    have h6 := h3.unique (h5.congr_of_eventuallyEq (.of_forall fun t => by
      simp [modelDefect, SpinClass.axes]))
    rw [h6]
    positivity
  have h1 := isPositiveTriple_of_chart (B := B) (hf (Q (0, 0)))
    (δ := fun z => modelDefect (SpinClass.axes z)) (.of_forall fun z => by
      rw [← mem_tunnelModel_iff, ← preimage_tunnelBody B.isTunnelCharts j]
      rfl) (hfQ (0, 0) (by simp)) (a := bandDeriv N (0, 0) ((1 : ℝ), (0 : ℝ)))
      (b := bandDeriv N (0, 0) ((0 : ℝ), κ)) (by
        have h2 := Isotopy.signedArea_map (bandDeriv N (0, 0)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), κ)
        rw [one_mul, zero_mul, sub_zero] at h2
        refine lt_of_lt_of_eq (hκ.trans_eq h2.symm) ?_
        simp [signedArea]
        ring) hw
  have h2 : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) B.inclusion (N (0, 0)) (bandDeriv N (0, 0) v) :
      EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (Q (0, 0)) (fderiv ℝ Q (0, 0) v) := fun v =>
    (mfderiv_comp_apply (0, 0) (hι.mdifferentiableAt (by simp)) hNd v).symm.trans (hQv v)
  rw [h2, h2] at h1
  have h3 := (hσ _ _ _ _).1 h1
  refine (mul_pos_iff_of_pos_right (half_pos hr)).1 (lt_of_lt_of_eq h3 ?_)
  rw [det_realComplexBasis]
  simp only [signedArea, him, hre, Complex.zero_re, Complex.zero_im]
  ring

/-- The positions of the points of a foot change with a sign. -/
theorem exists_hasDerivAt_position {j : Fin B.number} {k : Bool} {a : ℝ → ℝ} (ha : Continuous a)
    (hak : ∀ x, B.strip j (x, endHeight k) = rimPoint B.tube (a x, 0)) {σ : ℝ} (hσ0 : σ ≠ 0)
    (hσ : ∀ (p u v w : ℝ × ℂ), IsPositiveTriple X.orientation (B.tunnel j (SpinClass.axes p))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => B.tunnel j (SpinClass.axes p)) p u)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => B.tunnel j (SpinClass.axes p)) p v)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => B.tunnel j (SpinClass.axes p)) p w) ↔
        0 < σ * realComplexBasis.det ![u, v, w]) (x : ℝ) :
    ∃ a' : ℝ, HasDerivAt a a' x ∧ σ * (endHeight k * a') < 0 := by
  have h := B.isPageTunnels
  let f : ℝ × ℂ → X.carrier := fun p => B.tunnel j (SpinClass.axes p)
  have hf := B.isLocalDiffeomorph_tunnel j
  have hT := B.tube.isLocalDiffeomorphAt_self 0 (a x, -1)
  -- the coordinates on the foot
  have hfe : ∀ t y, f (t, ⟨y, endHeight k⟩) =
      B.tube 0 (a y, Circle.exp (Real.arctan t) * -1) := fun t y => by
    have h1 : f (t, ⟨y, endHeight k⟩) = B.turn (Real.arctan t) (B.strip j (y, endHeight k)) := rfl
    rw [h1, hak, rimPoint, Circle.exp_zero, Circle.coe_one, h.turn_tube _ _ _ (by simp)]
  let p : ℝ × ℂ := (0, ⟨x, endHeight k⟩)
  have hfp : f p = B.tube 0 (a x, -1) := by
    rw [hfe, Real.arctan_zero, Circle.exp_zero, Circle.coe_one, one_mul]
  let Ψ : ℝ × ℂ → ℝ × ℂ := hT.localInverse ∘ f
  have hfc : Tendsto f (𝓝 p) (𝓝 (B.tube 0 (a x, -1))) := by
    rw [← hfp]
    exact (hf p).contMDiffAt.continuousAt
  have hΨp : Ψ p = (a x, -1) := (congrArg hT.localInverse hfp).trans
    (hT.localInverse_left_inv hT.localInverse_mem_target)
  have hΨc : ContinuousAt Ψ p := by
    have h1 := hT.localInverse_contMDiffAt.continuousAt
    rw [← hfp] at h1
    exact h1.comp (hf p).contMDiffAt.continuousAt
  have hΨ : f =ᶠ[𝓝 p] B.tube 0 ∘ Ψ := by
    filter_upwards [hfc.eventually hT.localInverse_eventuallyEq_right] with z hz
    exact hz.symm
  obtain ⟨hΨd, hΨv⟩ := differentiableAt_lift (f := B.tube 0) (g := f) (Q := Ψ) (p := p)
    (hΨp ▸ hT) ((hf p).mdifferentiableAt (by simp)) hΨc hΨ
  have hinv : ∀ᶠ z in 𝓝 (a x, (-1 : ℂ)), hT.localInverse (B.tube 0 z) = z :=
    hT.localInverse_eventuallyEq_left
  -- across the strip
  have h0 : fderiv ℝ Ψ p (1, 0) = (0, -Complex.I) := by
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (⟨x, endHeight k⟩ : ℂ))) (0 : ℝ)
      hΨd.hasFDerivAt ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) _))
    have h2 : HasDerivAt (fun t : ℝ => (a x, (Circle.exp (Real.arctan t) : ℂ) * -1))
        ((0 : ℝ), -Complex.I) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (a x)).prodMk ?_
      have h3 := (((Real.hasDerivAt_arctan 0).ofReal_comp.mul_const Complex.I).cexp).mul_const
        (-1 : ℂ)
      simp only [← Circle.coe_exp] at h3
      simpa using h3
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [h2.continuousAt.eventually (by simpa using hinv)] with t ht
    exact (congrArg hT.localInverse (hfe t x)).trans ht
  -- along the strip
  have h1 : HasDerivAt (fun y => (a y, (-1 : ℂ))) (fderiv ℝ Ψ p (0, 1)) x := by
    have h1 : HasDerivAt (fun y : ℝ => ((0 : ℝ), (⟨y, endHeight k⟩ : ℂ))) ((0 : ℝ), (1 : ℂ)) x := by
      refine (hasDerivAt_const x (0 : ℝ)).prodMk ?_
      simp only [Complex.mk_eq_add_mul_I]
      exact Complex.ofRealCLM.hasDerivAt.add_const _
    refine (HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => ((0 : ℝ), (⟨y, endHeight k⟩ : ℂ))) x
      hΨd.hasFDerivAt h1).congr_of_eventuallyEq ?_
    filter_upwards [(ha.prodMk continuous_const).continuousAt.eventually hinv] with y hy
    refine Eq.trans hy.symm (congrArg hT.localInverse ?_)
    rw [hfe, Real.arctan_zero, Circle.exp_zero, Circle.coe_one, one_mul]
  -- out of the strip
  have he : |endHeight k| = 1 := by cases k <;> simp [endHeight]
  have h2 : 0 ≤ endHeight k * (fderiv ℝ Ψ p (0, Complex.I)).2.re := by
    have h3 := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp p
      hΨd.hasFDerivAt
    have h4 : IsLocalMinOn (fun z => (Ψ z).2.re) {z | 1 ≤ |z.2.im|} p := by
      filter_upwards [nhdsWithin_le_nhds hΨ, self_mem_nhdsWithin] with z hz hz'
      have h5 : f z ∈ B.tube.closedTube := (h.isTunnelCharts.2.2 j).ge hz'
      rw [hz, comp_apply, B.tube.apply_mem_closedTube_iff] at h5
      rw [hΨp]
      exact neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans h5)
    have h5 : ((0 : ℝ), (endHeight k : ℂ) * Complex.I) ∈
        posTangentConeAt {z : ℝ × ℂ | 1 ≤ |z.2.im|} p := by
      refine mem_posTangentConeAt_of_segment_subset ?_
      rw [segment_eq_image']
      rintro _ ⟨θ, ⟨hθ, -⟩, rfl⟩
      have h6 : (p + θ • (p + ((0 : ℝ), (endHeight k : ℂ) * Complex.I) - p)).2.im =
          (1 + θ) * endHeight k := by
        simp [p]
        ring
      rw [mem_ofPred_eq, h6, abs_mul, he, mul_one]
      exact le_abs.2 (Or.inl (le_add_of_nonneg_right hθ))
    refine (h4.hasFDerivWithinAt_nonneg h3.hasFDerivWithinAt h5).trans_eq ?_
    have h6 : ((0 : ℝ), (endHeight k : ℂ) * Complex.I) = endHeight k • ((0 : ℝ), Complex.I) := by
      simp
    rw [h6, map_smul]
    rfl
  have h3 : (fderiv ℝ Ψ p (0, 1)).2 = 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x h1).unique
      (hasDerivAt_const x (-1))
  refine ⟨(fderiv ℝ Ψ p (0, 1)).1,
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x h1, ?_⟩
  -- the sign of the tube
  obtain ⟨τ, hτ⟩ := exists_isPositiveTriple_iff_det X.orientation
    (fun q => B.tube.isLocalDiffeomorphAt_self 0 q)
  have hstd : realComplexBasis.det ![(1, 0), (0, 1), (0, Complex.I)] = 1 := by
    simp [det_realComplexBasis, signedArea]
  have hτ0 := (hτ (0, 0) _ _ _).1 (isPositiveTriple_of_preservesAt
    (B.preservesOrientation_tube 0 _) (hstd.symm ▸ one_pos))
  rw [hstd, mul_one] at hτ0
  have h4 := (hσ p (σ, 0) (0, 1) (0, Complex.I)).2 (by
    simpa [det_realComplexBasis, signedArea] using hσ0)
  have h5 := (hτ (Ψ p) (fderiv ℝ Ψ p (σ, 0)) (fderiv ℝ Ψ p (0, 1)) (fderiv ℝ Ψ p (0, Complex.I))).1
    (by
      rw [← hΨv, ← hΨv, ← hΨv]
      exact h4.congr hΨ.self_of_nhds)
  have h6 : fderiv ℝ Ψ p (σ, 0) = (0, -(σ * Complex.I)) := by
    rw [show ((σ, 0) : ℝ × ℂ) = σ • (1, 0) by simp, map_smul, h0]
    simp
  rw [mul_pos_iff_of_pos_left hτ0, h6, det_realComplexBasis, h3] at h5
  have h7 : endHeight k * endHeight k = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  refine neg_of_mul_neg_left (lt_of_eq_of_lt ?_ (neg_lt_zero.2 h5)) h2
  simp [signedArea]
  linear_combination (fderiv ℝ Ψ p (0, 1)).1 * (fderiv ℝ Ψ p (0, Complex.I)).2.re * σ * h7

/-- **The feet of a tunnel stand on the binding in the order of the orientation.** -/
theorem strictAnti_position {j : Fin B.number} {N : ℝ × ℝ → B.Surface} (hN : IsBand N)
    (hNι : ∀ p : ℝ × ℝ, |p.2| < 1 →
      B.inclusion (N p) = B.tunnel j (Surgery.sidePoint (p.2 / 2) (Circle.exp p.1))) {κ : ℝ}
    (hκ : 0 < κ * signedArea (bandDeriv N (0, 0) ((1 : ℝ), (0 : ℝ)))
      (bandDeriv N (0, 0) ((0 : ℝ), (1 : ℝ)))) (k : Bool) {a : ℝ → ℝ} (ha : Continuous a)
    (hak : ∀ x, B.strip j (x, endHeight k) = rimPoint B.tube (a x, 0)) :
    StrictAnti fun x => κ * endHeight k * a x := by
  obtain ⟨σ, hσ⟩ := exists_isPositiveTriple_iff_det X.orientation (B.isLocalDiffeomorph_tunnel j)
  have h1 := mul_pos_of_isBand hN hNι hκ hσ
  refine strictAnti_of_deriv_neg fun x => ?_
  obtain ⟨a', h2, h3⟩ := exists_hasDerivAt_position ha hak (right_ne_zero_of_mul h1.ne') hσ x
  rw [(h2.const_mul (κ * endHeight k)).deriv]
  have h4 := mul_neg_of_pos_of_neg h1 h3
  by_contra! h5
  nlinarith [mul_nonneg (sq_nonneg σ) h5]

end BookFrame

end FurtherProofs.ContactClass
