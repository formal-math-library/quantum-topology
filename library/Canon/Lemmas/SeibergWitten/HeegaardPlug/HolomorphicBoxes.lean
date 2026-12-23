/-
Holomorphic coordinates on the product of the line and a three-manifold with a plug.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Thick
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSurface
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFrame

/-!
# Holomorphic coordinates

An exact field of length one gives an almost complex structure on the product of the three-manifold
with the line. Where this structure is a product, and near closed orbits whose flow is a rotation,
it is multiplication by `i` in suitable coordinates.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.isBox_discMap`: products.
* `SeibergWitten.HeegaardPlug.ExactField.isBox_tube`: closed orbits.
-/

open Complex EmbeddedContact Manifold SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The differential of a map of `ℂ × ℂ` to the product of the line and a three-manifold. -/
theorem boxDeriv_eq {Φ : ℂ × ℂ → ℝ × M} {p : ℂ × ℂ} {L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    (h : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p L) : boxDeriv Φ p = L := by
  have h1 := h.mdifferentiableAt
  rw [boxDeriv, ← mfderiv_eq_fderiv]
  exact (mfderiv_prodMk h1.fst h1.snd).symm.trans h.mfderiv

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- An exact field is determined by its frame and its primitive near the point. -/
theorem ExactField.field_eq_of_eventually {E G : ExactField o} {x : M}
    (h : ∀ᶠ y in 𝓝 x, E.form y = G.form y) (he : ∀ k, E.frame k x = G.frame k x) :
    E.field x = G.field x := by
  have h1 (a b : Fin 3 → ℝ) : E.field x ⬝ᵥ (a ⨯₃ b) = G.field x ⬝ᵥ (a ⨯₃ b) := by
    rw [← E.extDeriv_apply, ← G.extDeriv_apply, extDeriv_congr_of_eventuallyEq h]
    simp only [he]
  have h2 := h1 ![0, 1, 0] ![0, 0, 1]
  have h3 := h1 ![0, 0, 1] ![1, 0, 0]
  have h4 := h1 ![1, 0, 0] ![0, 1, 0]
  simp [cross_apply] at h2 h3 h4
  funext k
  fin_cases k
  exacts [h2, h3, h4]

/-- An exact field is determined by its primitive and its frame. -/
theorem ExactField.field_eq {E G : ExactField o} (h : E.form = G.form) {x : M}
    (he : ∀ k, E.frame k x = G.frame k x) : E.field x = G.field x :=
  field_eq_of_eventually (.of_forall fun y => congrFun h y) he

/-- Where the structure is a product, the complex time and a coordinate of the surface are
holomorphic coordinates. -/
theorem ExactField.isBox_discMap [IsManifold 𝓘(ℂ) ω S] (E : ExactField o) {h : S → ℝ}
    {f : OpenPartialHomeomorph (S × ℝ) M} (hf : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f)
    {U : Set (S × ℝ)} (hUf : U ⊆ f.source) (hU : ∀ q ∈ U, E.IsProductAt h f q)
    (h1 : ∀ q ∈ U, E.field (f q) ⬝ᵥ E.field (f q) = 1) {κ : OpenPartialHomeomorph S ℂ}
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    IsBox (leftMul E.isFrame E.field) {x : ℂ × ℂ | x.2 ∈ κ.target ∧ (κ.symm x.2, 2 - x.1.re) ∈ U}
      (fun x => discMap h f (x.1, κ.symm x.2)) fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  have hfd (q : S × ℝ) (hq : q ∈ U) : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f q :=
    hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds (hUf hq))
  have hfi : f.MDifferentiable (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) :=
    ⟨hf.contMDiffOn.mdifferentiableOn (by simp), hf.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have hκd : κ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hκ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hκ).mdifferentiableOn (by simp)⟩
  let D (x : ℂ × ℂ) : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) κ.symm x.2
  let L (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    (((D x).restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hκs (x : ℂ × ℂ) (hx : x.2 ∈ κ.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ.symm x.2 := by
    have h2 := (contMDiffOn_symm_of_mem_maximalAtlas hκ).contMDiffAt (κ.open_target.mem_nhds hx)
    exact ⟨h2.1, (h2.2.restrict_scalars ℝ).of_le le_top⟩
  have hL (x : ℂ × ℂ) (hx : x.2 ∈ κ.target) : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun x : ℂ × ℂ => (x.1, κ.symm x.2)) x (L x) := by
    have h2 := (hκd.symm.mdifferentiableAt hx).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ.symm x.2 ((D x).restrictScalars ℝ) :=
      ⟨h2.1, h2.2.restrictScalars ℝ⟩
    exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasMFDerivAt.prodMk
      (h3.comp x (ContinuousLinearMap.snd ℝ ℂ ℂ).hasMFDerivAt)
  let B (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (discMap h f) (x.1, κ.symm x.2)
  have hd (x : ℂ × ℂ) (hx : x.2 ∈ κ.target ∧ (κ.symm x.2, 2 - x.1.re) ∈ U) :
      boxDeriv (fun x => discMap h f (x.1, κ.symm x.2)) x = (B x).comp (L x) :=
    boxDeriv_eq ((hasMFDerivAt_discMap ((hU _ hx.2).contMDiffAt.mdifferentiableAt (by simp))
      ((hfd _ hx.2).mdifferentiableAt (by simp))).mdifferentiableAt.hasMFDerivAt.comp x (hL x hx.1))
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_, contDiffOn_const,
    fun x hx u => ?_⟩
  · have h2 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : ℂ × ℂ => κ.symm x.2) x :=
      (hκs x hx.1).comp x contDiff_snd.contMDiff.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (fun x : ℂ × ℂ => x.1.im) x :=
      (imCLM.contDiff.comp contDiff_fst).contMDiff.contMDiffAt
    have h4 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (fun x : ℂ × ℂ => 2 - x.1.re) x :=
      (contDiff_const.sub (reCLM.contDiff.comp contDiff_fst)).contMDiff.contMDiffAt
    exact ((h3.sub ((hU _ hx.2).contMDiffAt.comp x h2)).prodMk
      ((hfd _ hx.2).comp x (h2.prodMk h4))).contMDiffWithinAt
  · have h2 := f.injOn (hUf hx.2) (hUf hy.2) (congrArg Prod.snd hxy)
    have h3 : κ.symm x.2 = κ.symm y.2 := congrArg Prod.fst h2
    have h4 : x.1.im - h (κ.symm x.2) = y.1.im - h (κ.symm y.2) := congrArg Prod.fst hxy
    rw [h3, sub_left_inj] at h4
    exact Prod.ext (Complex.ext (sub_right_injective (congrArg Prod.snd h2)) h4)
      (κ.symm.injOn hx.1 hy.1 h3)
  · rw [hd x hx]
    refine (injective_mfderiv_discMap ((hU _ hx.2).contMDiffAt.mdifferentiableAt (by simp))
      ((hfd _ hx.2).mdifferentiableAt (by simp)) (hfi.mfderiv_injective (hUf hx.2))).comp ?_
    intro (a : ℂ × ℂ) (b : ℂ × ℂ) (hab : (a.1, D x a.2) = (b.1, D x b.2))
    exact Prod.ext (Prod.mk.inj hab).1
      (hκd.symm.mfderiv_injective hx.1 (Prod.mk.inj hab).2)
  · rw [hd x hx]
    refine Eq.trans ?_ ((hU _ hx.2).leftMul_mfderiv ((hfd _ hx.2).mdifferentiableAt (by simp))
      (h1 _ hx.2) _).symm
    exact congrArg (B x) (Prod.ext rfl ((D x).map_smul I u.2))

/-- **Holomorphic coordinates near a closed orbit** whose flow is a rotation. -/
theorem ExactField.isBox_tube (E : ExactField o) (R : LinearTube E.frame) {ν : ℝ}
    (hν : ∀ t, R.rotation t = ν) (hs : ∀ t, R.shear t = 0)
    (hv : ∀ p : ℝ × ℂ, ‖p.2‖ < R.radius → E.field (R p) = ![1, 0, 0]) (c : ℝ) :
    IsBox (leftMul E.isFrame E.field)
      {x : ℂ × ℂ | ‖x.2‖ < R.radius ∧ |x.1.re - c| < R.period / 2}
      (fun x => (x.1.im, R (-x.1.re, exp (-(x.1.re * ν) * I) * x.2)))
      fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  let A : ℂ × ℂ →L[ℝ] ℂ := (-(ν * I)) • ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  have hA (u : ℂ × ℂ) : A u = -(u.1.re * ν) * I := by
    change -(ν * I) * (u.1.re : ℂ) = _
    ring
  let G (x : ℂ × ℂ) : ℂ := exp (-(x.1.re * ν) * I)
  have hG1 (x : ℂ × ℂ) : ‖G x‖ = 1 := by
    have h1 := norm_exp_ofReal_mul_I (-(x.1.re * ν))
    push_cast at h1
    exact h1
  let φ (x : ℂ × ℂ) : ℝ × ℂ := (-x.1.re, G x * x.2)
  have hφ (x : ℂ × ℂ) (hx : ‖x.2‖ < R.radius) : ‖(φ x).2‖ < R.radius := by
    rwa [norm_mul, hG1, one_mul]
  have hGA : G = fun x => exp (A x) := funext fun x => congrArg exp (hA x).symm
  have hφs : ContDiff ℝ ∞ φ := by
    refine (reCLM.contDiff.comp contDiff_fst).neg.prodMk (ContDiff.mul ?_ contDiff_snd)
    rw [hGA]
    exact A.contDiff.cexp
  let φ' (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ × ℂ := (-(reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))).prod
    (G x • ContinuousLinearMap.snd ℝ ℂ ℂ + x.2 • (G x • A))
  have hφ' (x : ℂ × ℂ) : HasFDerivAt φ (φ' x) x := by
    refine (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.neg.prodMk
      (HasFDerivAt.mul ?_ (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt)
    rw [hGA]
    exact A.hasFDerivAt.cexp
  have hd (x : ℂ × ℂ) (hx : ‖x.2‖ < R.radius) (u : ℂ × ℂ) :
      boxDeriv (fun x => (x.1.im, R (φ x))) x u = (u.1.im,
        E.vector ![-u.1.re, (G x * u.2).re, (G x * u.2).im] (R (φ x))) := by
    let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R (φ x)
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => (x.1.im, R (φ x))) x
        ((imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod (D.comp (φ' x))) :=
      (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasMFDerivAt.prodMk
        (((LinearTube.contMDiffAt (hφ x hx)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
          (hφ' x).hasMFDerivAt)
    rw [boxDeriv_eq h1]
    refine Prod.ext rfl ?_
    have h2 : φ' x u = (-u.1.re) • R.field 0 (φ x) + ((G x * u.2).re • R.field 1 (φ x) +
        (G x * u.2).im • R.field 2 (φ x)) := by
      refine Prod.ext ?_ ?_
      · simp [φ', LinearTube.field]
      · change G x * u.2 + x.2 * (G x * A u) = (-u.1.re : ℝ) •
          flow (R.rotation (φ x).1) (R.shear (φ x).1) (φ x).2 + ((G x * u.2).re • (1 : ℂ) +
            (G x * u.2).im • I)
        rw [hA, hν, hs, flow, real_smul, real_smul, real_smul, mul_one, re_add_im]
        push_cast
        ring
    have h3 (k : Fin 3) : D (R.field k (φ x)) = E.frame k (R (φ x)) :=
      LinearTube.mfderiv_field (hφ x hx) k
    change D (φ' x u) = E.vector _ _
    rw [h2, map_add, map_add, map_smul, map_smul, map_smul, h3, h3, h3, ExactField.vector,
      Fin.sum_univ_three, add_assoc]
    rfl
  refine ⟨?_, fun x hx y hy hxy => ?_, fun x hx u u' hu => ?_, contDiffOn_const, fun x hx u => ?_⟩
  · exact fun x hx => ((imCLM.contDiff.comp contDiff_fst).contMDiff.contMDiffAt.prodMk
      ((LinearTube.contMDiffAt (hφ x hx.1)).comp x hφs.contMDiff.contMDiffAt)).contMDiffWithinAt
  · obtain ⟨h1, k, h2⟩ := (R.eq_iff _ _ (hφ x hx.1) (hφ y hy.1)).1 (congrArg Prod.snd hxy)
    have h3 : -y.1.re = -x.1.re + k * R.period := h2
    have h4 : k = 0 := by
      have h5 := abs_lt.1 hx.2
      have h6 := abs_lt.1 hy.2
      have h7 : |(k : ℝ)| < 1 := by
        rw [← mul_lt_mul_iff_left₀ R.period_pos, one_mul, ← abs_of_pos R.period_pos, ← abs_mul,
          abs_of_pos R.period_pos, abs_lt]
        constructor <;> linarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
    rw [h4, Int.cast_zero, zero_mul, add_zero, neg_inj] at h3
    have h5 : G x * x.2 = G y * y.2 := h1
    rw [show G y = G x by simp only [G, h3]] at h5
    exact Prod.ext (Complex.ext h3.symm (congrArg Prod.fst hxy))
      (mul_left_cancel₀ (exp_ne_zero _) h5)
  · rw [hd x hx.1, hd x hx.1] at hu
    have h1 := congrArg (E.coord (R (φ x))) (congrArg Prod.snd hu)
    rw [E.coord_vector, E.coord_vector] at h1
    have h2 : G x * u.2 = G x * u'.2 := Complex.ext (congrFun h1 1) (congrFun h1 2)
    exact Prod.ext (Complex.ext (neg_injective (congrFun h1 0)) (congrArg Prod.fst hu))
      (mul_left_cancel₀ (exp_ne_zero _) h2)
  · refine (hd x hx.1 (I • u)).trans (Eq.trans ?_ ((E.leftMul_eq (R (φ x)) _).symm.trans
      (congrArg (leftMul E.isFrame E.field (R (φ x))) (hd x hx.1 u).symm)))
    refine Prod.ext ?_ (congrArg (E.vector · (R (φ x))) ?_)
    · change _ = -(E.field (R (φ x)) ⬝ᵥ E.coord (R (φ x)) (E.vector _ _))
      rw [E.coord_vector, hv _ (hφ x hx.1)]
      simp
    · change _ = u.1.im • E.field (R (φ x)) +
        E.field (R (φ x)) ⨯₃ E.coord (R (φ x)) (E.vector _ _)
      rw [E.coord_vector, hv _ (hφ x hx.1)]
      funext k
      fin_cases k <;> simp [cross_apply, mul_left_comm _ I]

end SeibergWitten.HeegaardPlug
