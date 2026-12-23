/-
The angular form under local diffeomorphisms preserving orientation.
-/
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.GaugeFixing
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.ThomInvariance

/-!
# Naturality of the angular form

Data pulled back by an orientation preserving local diffeomorphism have the pulled back angular
form, so the means of its pull-backs are pulled back as well.

## Main results

* `QuantisationTheory.BVBFV.chartSign_mul_sign_det`: the signs of charts.
* `QuantisationTheory.BVBFV.angular_eq_compContinuousLinearMap`: the angular form.
* `QuantisationTheory.BVBFV.pullback_meanPullback`: the means.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff Topology
open BVBFV AngularForm
open FieldTheoryResults.BVBFV (angularPullback transposeForm mapDifference contMDiff_mapDifference)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

section General

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold J ∞ M'] {N : ℕ}
  (A : AngularForm.Data I M N) (B : AngularForm.Data J M' N)

/-- The sign of a nonzero real number as a quotient. -/
theorem abs_div_eq_sign {x : ℝ} (hx : x ≠ 0) : |x| / x = SignType.sign x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [abs_of_neg h, neg_div, div_self hx, sign_neg h]
    simp
  · rw [abs_of_pos h, div_self hx, sign_pos h]
    simp

/-- The signs of the charts at corresponding points differ by the sign of the determinant of an
orientation preserving differential. -/
theorem chartSign_mul_sign_det {f : M' → M} {y : M'}
    (hf : B.orientation.PreservesAt A.orientation f y)
    (S : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hS : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), S v = mfderiv J I f y v) :
    B.chartSign y = A.chartSign (f y) * ((SignType.sign
      (LinearMap.det (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) : SignType) : ℝ) := by
  obtain ⟨A', hA', hor⟩ := hf
  have hA'S : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      (show EuclideanSpace ℝ (Fin (n + 1)) from A' v) = S v := fun v => (hA' v).trans (hS v).symm
  set std : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) :=
    (stdBasis (n + 1)).reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : std = ⇑b := by
    funext i
    simp [std, b, stdBasis]
  have h1 : Manifold.frameSign (B.orientation.toFun y) std =
      Manifold.frameSign (A.orientation.toFun (f y))
        (fun i => (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))).toLinearMap (std i)) := by
    rw [← hor]
    refine Eq.trans (Manifold.frameSign_map A' (B.orientation.toFun y) std).symm ?_
    refine congrArg₂ Manifold.frameSign ?_ (funext fun i => hA'S (std i))
    refine Eq.trans ?_ (congrArg (fun e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ≃
        Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) =>
      _root_.Orientation.reindex ℝ (TangentSpace I (f y)) e
        (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) A'
          (B.orientation.toFun y)))
      (show Equiv.refl _ = finCongr rfl from Equiv.ext fun i => Fin.ext rfl))
    simp only [_root_.Orientation.reindex_refl]
    rfl
  rw [AngularForm.Data.chartSign, AngularForm.Data.chartSign, h1]
  show Manifold.frameSign (A.orient (f y))
      (fun i => (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).toLinearMap (std i)) =
    Manifold.frameSign (A.orient (f y)) std * _
  rw [hb, mul_comm]
  exact Manifold.frameSign_comp_basis (A.orient (f y)) b _
    (LinearEquiv.isUnit_det' S.toLinearEquiv).ne_zero

/-- The angular forms correspond when the data at two points differ by a change of coordinates and
of the frame. -/
theorem angular_eq_compContinuousLinearMap {y : M'} {x : M} (hg : B.g = A.g)
    (S T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hjet : (A.jet x).precomp S =
      ((B.jet y).1 ∘L (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _), (B.jet y).2))
    (hsign : B.chartSign y = A.chartSign x *
      ((SignType.sign (LinearMap.det (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) : SignType) : ℝ) *
      ((SignType.sign (LinearMap.det (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) : SignType) : ℝ))
    (u : EuclideanSpace ℝ (Fin N)) :
    (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ from
      B.angular (y, u)) =
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ from
        A.angular (x, u)).compContinuousLinearMap
          ((S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _).prodMap
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) := by
  set dS : ℝ := ((SignType.sign (LinearMap.det
    (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) : SignType) : ℝ) with hdS
  set dT : ℝ := ((SignType.sign (LinearMap.det
    (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) : SignType) : ℝ) with hdT
  have hS0 := (LinearEquiv.isUnit_det' S.toLinearEquiv).ne_zero
  have hT0 := (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have hT2 : dT * dT = 1 := by
    rcases lt_or_gt_of_ne hT0 with h | h
    · rw [hdT, show SignType.sign (LinearMap.det
        (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) =
            -1 from sign_neg h]
      simp
    · rw [hdT, show SignType.sign (LinearMap.det
        (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) =
            1 from sign_pos h]
      simp
  have hthom : ∀ v, thomValue A.g (B.jet y) v = (dT * dS) •
      (thomValue A.g (A.jet x) v).compContinuousLinearMap
        ((S.prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N)))) :
          EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N) →L[ℝ] _) := fun v => by
    have h1 := thomValue_precomp A.contDiff_g A.support_g (δ := A.jet x)
      (A.derivAt_mem_immersive x) S v
    rw [hjet, thomValue_comp_range A.contDiff_g A.support_g (δ := B.jet y)
      (B.derivAt_mem_immersive y) T v, abs_div_eq_sign (by exact hT0),
      abs_div_eq_sign (by exact hS0)] at h1
    calc thomValue A.g (B.jet y) v = (dT * dT) • thomValue A.g (B.jet y) v := by
          rw [hT2, one_smul]
      _ = dT • dT • thomValue A.g (B.jet y) v := mul_smul _ _ _
      _ = _ := by rw [hdT, h1, mul_smul]; rfl
  show B.chartSign y • radialValue (thomValue B.g (B.jet y)) 1 u =
    (A.chartSign x • radialValue (thomValue A.g (A.jet x)) 1 u).compContinuousLinearMap _
  rw [hg, show thomValue A.g (B.jet y) = _ from funext hthom]
  refine (congrArg (B.chartSign y • ·) (radialValue_comp_equiv (thomValue A.g (A.jet x)) 1
    (dT * dS) S (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N))) u)).trans ?_
  rw [smul_smul, hsign, show A.chartSign x * dS * dT * (dT * dS) =
    A.chartSign x * (dS * dS) * (dT * dT) by ring, hT2]
  have hS2 : dS * dS = 1 := by
    rcases lt_or_gt_of_ne hS0 with h | h
    · rw [hdS, show SignType.sign (LinearMap.det
        (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) =
            -1 from sign_neg h]
      simp
    · rw [hdS, show SignType.sign (LinearMap.det
        (S : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearMap) =
            1 from sign_pos h]
      simp
  rw [hS2, mul_one, mul_one]
  ext v
  rfl

/-- Pulled back data have the jets in the coordinates of the source. -/
theorem jet_eq_precomp_of_comp {f : M' → M} {y : M'} (hf : MDifferentiableAt J I f y)
    (S : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hS : ∀ v, S v = mfderiv J I f y v) (he : B.e =ᶠ[𝓝 y] A.e ∘ f) (hs : B.s =ᶠ[𝓝 y] A.s ∘ f)
    (hproj : B.proj =ᶠ[𝓝 y] A.proj ∘ f) : B.jet y = (A.jet (f y)).precomp S := by
  have key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : M → V} {h' : M' → V},
      MDifferentiableAt I 𝓘(ℝ, V) h (f y) → h' =ᶠ[𝓝 y] h ∘ f → ∀ v, mfderiv J 𝓘(ℝ, V) h' y v =
        mfderiv I 𝓘(ℝ, V) h (f y) (S v) := by
    intro V _ _ h h' hh hev v
    rw [hev.mfderiv_eq]
    exact (DFunLike.congr_fun (mfderiv_comp y hh hf) v).trans (congrArg _ (hS v).symm)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext hs.self_of_nhds ?_))
  · exact ContinuousLinearMap.ext fun v => key (A.contMDiff_e.mdifferentiableAt (by simp)) he v
  · exact ContinuousLinearMap.ext fun v => key (A.contMDiff_proj.mdifferentiableAt (by simp))
        hproj v
  · exact ContinuousLinearMap.ext fun v => key (A.contMDiff_s.mdifferentiableAt (by simp)) hs v

end General

variable {Q P : PolarisedManifold n} {N : ℕ} (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N)
  (B : AngularForm.Data (𝓡∂ (n + 1)) Q.M N) {f : Q.M → P.M}
  (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
  (hfd : ∀ x, Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x))
  (hfo : B.orientation.Preserves A.orientation f)
  (hBe : B.e = A.e ∘ f) (hBs : B.s = A.s ∘ f) (hBg : B.g = A.g)

include hf hfd hfo hBe hBs hBg in
/-- **Naturality of the angular form.** -/
theorem pullback_angular :
    Manifold.pullback ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
      ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (Prod.map f id) A.angular = B.angular := by
  funext q
  obtain ⟨y, u⟩ := q
  set S₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f y with hS₀
  set S := ContinuousLinearEquiv.ofBijective S₀ (LinearMap.ker_eq_bot.2 (hfd y).1)
    (LinearMap.range_eq_top.2 (hfd y).2)
  have hproj : B.proj = A.proj ∘ f := by
    funext z
    set Sz₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f z
    set Sz := ContinuousLinearEquiv.ofBijective Sz₀ (LinearMap.ker_eq_bot.2 (hfd z).1)
      (LinearMap.range_eq_top.2 (hfd z).2)
    show rangeProj (derivAt (𝓡∂ (n + 1)) B.e z) = rangeProj (derivAt (𝓡∂ (n + 1)) A.e (f z))
    rw [show derivAt (𝓡∂ (n + 1)) B.e z =
      derivAt (𝓡∂ (n + 1)) A.e (f z) ∘L (Sz : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) by
        simp only [derivAt]
        rw [hBe]
        exact mfderiv_comp z (A.contMDiff_e.mdifferentiableAt (by simp))
          (hf.mdifferentiableAt (by simp)), rangeProj_comp (A.derivAt_mem_immersive (f z))]
  have hjet := jet_eq_precomp_of_comp A B (y := y) (hf.mdifferentiableAt (by simp)) S
    (fun _ => rfl) (Eventually.of_forall (congrFun hBe)) (Eventually.of_forall (congrFun hBs))
    (Eventually.of_forall (congrFun hproj))
  have h := angular_eq_compContinuousLinearMap A B (y := y) (x := f y) hBg S
    (ContinuousLinearEquiv.refl ℝ _) (by rw [← hjet]; rfl)
    (by
      rw [chartSign_mul_sign_det A B (hfo y) S fun _ => rfl]
      simp) u
  refine Eq.trans ?_ h.symm
  ext v
  rw [Manifold.pullback_apply, mfderiv_prodMap (hf.mdifferentiableAt (by simp))
      mdifferentiableAt_id,
    mfderiv_id]
  rfl

include hf hfd hfo hBe hBs hBg in
/-- The pull-backs of the angular form are pulled back. -/
theorem pullback_angularPullback {a b : P.M → EuclideanSpace ℝ (Fin N)}
    (ha : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ a)
    (hb : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ b) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map f f) (angularPullback A a b) = angularPullback B (a ∘ f) (b ∘ f) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set IN := (𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  have hff : ContMDiff II II ∞ (Prod.map f f) := hf.prodMap hf
  have hfi : ContMDiff IN IN ∞ (Prod.map f (id : EuclideanSpace ℝ (Fin N) → _)) :=
    hf.prodMap contMDiff_id
  funext q
  calc Manifold.pullback II II (Prod.map f f) (angularPullback A a b) q
      = Manifold.pullback II IN (mapDifference a b ∘ Prod.map f f) A.angular q :=
        (Manifold.BoundaryKernel.pullback_comp_apply ((contMDiff_mapDifference ha
            hb).mdifferentiableAt (by simp))
          (hff.mdifferentiableAt (by simp)) A.angular).symm
    _ = Manifold.pullback II IN (Prod.map f id ∘ mapDifference (a ∘ f) (b ∘ f)) A.angular q := rfl
    _ = Manifold.pullback II IN (mapDifference (a ∘ f) (b ∘ f))
          (Manifold.pullback IN IN (Prod.map f id) A.angular) q :=
        Manifold.BoundaryKernel.pullback_comp_apply (hfi.mdifferentiableAt (by simp))
          ((contMDiff_mapDifference (ha.comp hf) (hb.comp hf)).mdifferentiableAt (by simp))
          A.angular
    _ = angularPullback B (a ∘ f) (b ∘ f) q := by
      rw [pullback_angular A B hf hfd hfo hBe hBs hBg]
      rfl

include hf hfd hfo hBe hBs hBg in
/-- **Naturality of the mean.** -/
theorem pullback_meanPullback {a b : P.M → EuclideanSpace ℝ (Fin N)}
    (ha : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ a)
    (hb : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ b) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map f f) (meanPullback A a b) = meanPullback B (a ∘ f) (b ∘ f) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hff : ContMDiff II II ∞ (Prod.map f f) := hf.prodMap hf
  have hT : Manifold.pullback II II (Prod.map f f) (transposeForm (angularPullback A b a)) =
      transposeForm (angularPullback B (b ∘ f) (a ∘ f)) := by
    funext q
    refine ((Manifold.BoundaryKernel.pullback_comp_apply
      ((FieldTheoryResults.BVBFV.contMDiff_swap (Prod.map f f q)).mdifferentiableAt (by simp))
      (hff.mdifferentiableAt (by simp)) (angularPullback A b a)).symm.trans ?_).trans
        (congrArg (fun F : Q.PairForm n => transposeForm F q)
          (pullback_angularPullback A B hf hfd hfo hBe hBs hBg hb ha))
    exact Manifold.BoundaryKernel.pullback_comp_apply (hff.mdifferentiableAt (by simp))
      ((FieldTheoryResults.BVBFV.contMDiff_swap q).mdifferentiableAt (by simp)) (angularPullback A b a)
  simp only [meanPullback, Manifold.pullback_smul, Manifold.pullback_add, hT]
  rw [pullback_angularPullback A B hf hfd hfo hBe hBs hBg ha hb]

end QuantisationTheory.BVBFV
