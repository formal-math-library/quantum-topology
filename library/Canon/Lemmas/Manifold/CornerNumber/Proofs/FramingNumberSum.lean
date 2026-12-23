/-
The Pontryagin numbers of framings of opposite manifolds and of disjoint unions.
-/
import Canon.Lemmas.Bordism.P1.DefectNatural
import Canon.Lemmas.Bordism.P1.DefectUnique
import Canon.Lemmas.Bordism.P1.ExchangeFilling
import Canon.Lemmas.Bordism.P1.TwistDefect
import Canon.Lemmas.Manifold.Integral.Shell
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Pontryagin.CollarField
import Canon.Lemmas.Manifold.Pontryagin.Proofs.SignatureTheorem
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# Pontryagin numbers of opposite manifolds and of disjoint unions

Minus a framing of a closed oriented three-manifold is a framing for the opposite orientation, with
the opposite Pontryagin number.  The Pontryagin number is additive under disjoint unions.

## Main results

* `Manifold.IsFramingNumber.neg`: the opposite manifold.
* `Manifold.IsFramingNumber.eq_add_of_sum`: disjoint unions.
* `Manifold.IsFramingNumber.eq_sub_of_sum`: the number of a framing of `-S` and `M` is the
  difference of those of `M` and `S`.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}

/-- Minus a framing is a framing for the opposite orientation. -/
theorem IsFraming.neg (h : IsFraming o τ) :
    IsFraming (-o) fun x => (LinearEquiv.neg ℝ).trans (τ x) := by
  refine ⟨h.1.comp (continuous_fst.prodMk continuous_snd.neg), fun x => ?_⟩
  have hdet : LinearMap.det ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
    have : ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  have hneg := (_root_.Orientation.map_eq_neg_iff_det_neg ((Orientation.euclidean 3).toFun 0)
    (LinearEquiv.neg ℝ) (Fintype.card_fin _)).2 hdet
  exact (Orientation.map_trans_apply (LinearEquiv.neg ℝ) (τ x) _).trans
    ((congrArg (_root_.Orientation.map _ (τ x)) hneg).trans
      ((_root_.Orientation.map_neg _ _).trans (congrArg Neg.neg (h.2 x))))

/-- A connection which makes the trivialisation by `τ` parallel near the boundary does so for that
by `-τ`, on the bounding manifold with the opposite orientation. -/
theorem IsParallelNearBoundary.reverse {W : BordismB.Bounding (𝓡 3) M o}
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    {cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : W.carrier => TangentSpace boundingCorners x)}
    (h : IsParallelNearBoundary W τ cov) :
    IsParallelNearBoundary W.reverse (fun x => (LinearEquiv.neg ℝ).trans (τ x)) cov := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun i s hs p hp => ?_⟩
  induction i using Fin.cases with
  | zero => exact h 0 s hs p hp
  | succ j =>
    set σ := collarVectorField τ W j.succ
    have hσ : MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
        (fun x => Bundle.TotalSpace.mk' BoundingModel x (σ x)) (W.collar p) :=
      (contMDiffAt_collarVectorField τ W hτ j.succ p).mdifferentiableAt (by simp)
    have hσ' : MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
        (fun x => Bundle.TotalSpace.mk' BoundingModel x (((-1 : ℝ) • σ) x)) (W.collar p) :=
      mdifferentiableAt_const.smul_section hσ
    have hev : ∀ᶠ x in 𝓝 (W.collar p), s x = ((-1 : ℝ) • σ) x := by
      filter_upwards [(isOpen_collarNhd W ε).mem_nhds ⟨p, hp, rfl⟩] with x hx
      obtain ⟨q, hq, rfl⟩ := hx
      let D : BoundingModel →L[ℝ] BoundingModel :=
        mfderiv boundingCorners boundingCorners W.collar q
      have hc : collarFrame (fun x => (LinearEquiv.neg ℝ).trans (τ x)) q j.succ =
          (-1 : ℝ) • collarFrame τ q j.succ := by
        rw [neg_one_smul]
        exact Prod.ext neg_zero.symm (map_neg (τ q.2) _)
      exact (hs q hq).trans ((congrArg D hc).trans ((map_smul D (-1 : ℝ) _).trans
        (congrArg (fun v : BoundingModel => (-1 : ℝ) • v)
          (collarVectorField_collar τ W j.succ q).symm)))
    have hs' : MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
        (fun x => Bundle.TotalSpace.mk' BoundingModel x (s x)) (W.collar p) :=
      hσ'.congr_of_eventuallyEq (hev.mono fun x hx =>
        congrArg (Bundle.TotalSpace.mk' BoundingModel x) hx)
    refine (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs' hσ' univ_mem hev).trans ?_
    refine (cov.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hσ).trans ?_
    rw [h j.succ σ (fun q _ => collarVectorField_collar τ W j.succ q) p hp]
    exact smul_zero _

/-- **The opposite manifold**, framed by minus the framing, has the opposite Pontryagin number. -/
theorem IsFramingNumber.neg [T2Space M] {p : ℝ} (h : IsFramingNumber o τ p) :
    IsFramingNumber (-o) (fun x => (LinearEquiv.neg ℝ).trans (τ x)) (-p) := by
  obtain ⟨hf, hτ, W, s, cov, hs, hcov, hpar, rfl⟩ := h
  let : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  refine ⟨hf.neg, ?_, W.reverse, -s, cov, hs.neg_orientation, hcov, hpar.reverse hτ, ?_⟩
  · have hb (x : M) : (fun i => (LinearEquiv.neg ℝ).trans (τ x) (EuclideanSpace.single i 1)) =
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map ((LinearEquiv.neg ℝ).trans (τ x)) :=
      funext fun i => by simp
    refine ⟨fun {x} _ => (hb x).symm ▸ Basis.linearIndependent _,
      fun {x} _ => (hb x).symm ▸ (Basis.span_eq _).ge, fun i => ?_⟩
    exact (hτ.contMDiffOn i).neg_section.congr fun x _ =>
      congrArg (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x) (map_neg (τ x) _)
  · rw [show W.reverse.orientation = -W.orientation from rfl]
    refine Eq.trans ?_ (congrArg (· - 3 * ((-s : ℤ) : ℝ))
      (integral_orientation_neg W.orientation (pontryaginForm cov)).symm)
    push_cast
    ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [IsManifold (𝓡 3) ∞ S] {oS : Orientation (𝓡 3) S}
  {s : (x : S) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  [T2Space M] [T2Space S] [CompactSpace M] [CompactSpace S] {p q N : ℝ}

/-- **The Pontryagin number is additive** under disjoint unions. -/
theorem IsFramingNumber.eq_add_of_sum (h : IsFramingNumber oS s q) (h' : IsFramingNumber o τ p)
    (hN : IsFramingNumber (oS.sum o) (sumFraming s τ) N) : N = q + p := by
  have heq : (P1Lift.ofFraming h.1).sum (P1Lift.ofFraming h'.1) = P1Lift.ofFraming hN.1 :=
    P1Lift.ext_toFun (funext fun x => by rcases x with x | x <;> rfl)
  exact (BordismB.isHirzebruchDefect_ofFraming hN).eq_of_signatureFormula
    (fun _ V D => integral_form_eq_three_mul_signature V D)
    (heq ▸ (BordismB.isHirzebruchDefect_ofFraming h).sum (BordismB.isHirzebruchDefect_ofFraming h'))

/-- The Pontryagin number of a framing of the disjoint union of `M` and the opposite of `S`, which
is minus a framing on `S`, is the difference of the Pontryagin numbers on `M` and on `S`. -/
theorem IsFramingNumber.eq_sub_of_sum (h : IsFramingNumber oS s q) (h' : IsFramingNumber o τ p)
    (hN : IsFramingNumber ((-oS).sum o)
      (sumFraming (fun x => (LinearEquiv.neg ℝ).trans (s x)) τ) N) : N = p - q := by
  rw [h.neg.eq_add_of_sum h' hN]
  ring

end Manifold

end
