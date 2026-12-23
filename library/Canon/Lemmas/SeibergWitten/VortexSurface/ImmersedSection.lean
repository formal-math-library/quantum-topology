/-
Sections of the spinor line bundle with simple zeros along an immersed complex surface.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameMove
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionQuotient
import Canon.Lemmas.SeibergWitten.VortexSurface.Vacuum

/-!
# Local sections along complex surfaces

A surface in `ℝ × Y` whose tangent planes are complex lines is locally the set of zeros of a complex
function with complex linear derivative there.

## Main results

* `SeibergWitten.VortexSurface.exists_surfaceFunction`: the function.
* `SeibergWitten.VortexSurface.exists_isMovingSectionAt_of_immersion`: a section of the spinor line
  bundle with these zeros.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open LargeField VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
  {w : ℂ → ℝ × Y} [T2Space Y] [CompactSpace Y]

include he in
/-- **Coordinates along a surface.** -/
theorem exists_surfaceCoordinates
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hw : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w z) (h₀ : ℍ[ℝ]) :
    ∃ θ : ℂ × ℂ → ℝ × Y, (∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ θ p) ∧ (∀ z, θ (z, 0) = w z) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ c ζ : ℂ,
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) θ (z, 0) (c, ζ) =
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w z c +
            tangentVector e (w z) (ζ.re • h₀ + ζ.im • (imQ (v (w z).1 (w z).2) * h₀)) := by
  obtain ⟨X, hX, hX0, hXd⟩ := exists_frameMove he
  set H : ℂ × ℂ → ℍ[ℝ] := fun p => p.2.re • h₀ + p.2.im • (imQ (v (w p.1).1 (w p.1).2) * h₀)
  set θ : ℂ × ℂ → ℝ × Y := fun p => X (w p.1, H p)
  have h1 (z : ℂ) : θ (z, 0) = w z := by simp [θ, H, hX0]
  have h2 (p : ℂ × ℂ) (hp : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w p.1) :
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod 𝓘(ℝ, ℍ[ℝ])) ∞
        (fun p => (w p.1, H p)) p := by
    have h3 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun p => w p.1) p :=
      hp.comp p contMDiffAt_fst
    have h4 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p => imQ (v (w p.1).1 (w p.1).2) * h₀) p :=
      ((imQCLM.contDiff.mul contDiff_const).contMDiff.comp hv).contMDiffAt.comp p h3
    exact h3.prodMk (((reCLM.contMDiff.comp contMDiff_snd).contMDiffAt.smul contMDiffAt_const).add
      ((imCLM.contMDiff.comp contMDiff_snd).contMDiffAt.smul h4))
  have h0 : ((w 0, H 0) : (ℝ × Y) × ℍ[ℝ]) = (w 0, 0) := by simp [H]
  have h3 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ θ p := by
    filter_upwards [(continuous_fst.tendsto (0 : ℂ × ℂ)).eventually hw,
      (h2 0 hw.self_of_nhds).continuousAt.eventually (h0 ▸ hX (w 0))] with p hp hp'
      using hp'.comp p (h2 p hp)
  refine ⟨θ, h3, h1, ?_⟩
  have h4 : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ θ
      (z, 0) := (continuous_id.prodMk continuous_const).continuousAt.eventually h3
  have h5 : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod 𝓘(ℝ, ℍ[ℝ]))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ X (w z, 0) :=
    (hw.self_of_nhds.continuousAt.prodMk continuousAt_const).eventually (hX (w 0))
  filter_upwards [h4, h5] with z h4 h5 c ζ
  refine (mfderiv_prod_eq_add_apply (h4.mdifferentiableAt (by simp)) (v := (c, ζ))).trans
    (congrArg₂ (fun a b : ℝ × EuclideanSpace ℝ (Fin 3) => a + b) (congrArg (fun f : ℂ → ℝ × Y =>
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z c : ℝ × EuclideanSpace ℝ (Fin 3))) (funext h1)) ?_)
  set M : ℂ →L[ℝ] ℍ[ℝ] := reCLM.smulRight h₀ + imCLM.smulRight (imQ (v (w z).1 (w z).2) * h₀)
  have h6 (h) (hh : h = 0) : HasMFDerivAt 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun h => X (w z, h)) h
      (mfderiv 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun h => X (w z, h)) 0) := by
    subst hh
    exact ((h5.comp (0 : ℍ[ℝ]) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  exact (DFunLike.congr_fun ((h6 (M 0) (map_zero M)).comp (0 : ℂ)
    M.hasFDerivAt.hasMFDerivAt).mfderiv ζ).trans (hXd _ _)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- Tangent vectors are linear in their components. -/
theorem tangentVector_smul_add_smul (p : ℝ × Y) (a b : ℝ) (h h' : ℍ[ℝ]) :
    (tangentVector e p (a • h + b • h') : ℝ × EuclideanSpace ℝ (Fin 3)) =
      a • (tangentVector e p h : ℝ × EuclideanSpace ℝ (Fin 3)) + b • tangentVector e p h' := by
  refine Prod.ext (show (a • h + b • h').re = a * h.re + b * h'.re by simp) ?_
  have h1 (x y z : EuclideanSpace ℝ (Fin 3)) : (a • h + b • h').imI • x + (a • h + b • h').imJ • y +
      (a • h + b • h').imK • z = a • (h.imI • x + h.imJ • y + h.imK • z) +
        b • (h'.imI • x + h'.imJ • y + h'.imK • z) := by
    simp only [Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
    module
  exact h1 (e 0 p.2) (e 1 p.2) (e 2 p.2)

variable {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hw : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w z)
  (hi : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w 0))
  (hJ : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ a : ℂ, ∃ b : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w z b =
    leftMul he (v (w z).1) (w z).2 (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w z a))
include hv hv1 hw hi hJ

/-- **The function of a surface.** A surface with complex tangent planes is the set of zeros of a
function with complex linear derivative. -/
theorem exists_surfaceFunction : ∃ F : ℝ → Y → ℂ,
    (∀ᶠ q in 𝓝 (w 0), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × Y => F q.1 q.2) q) ∧
    (∀ r > 0, ∀ᶠ q in 𝓝 (w 0), F q.1 q.2 = 0 → ∃ z, ‖z‖ < r ∧ w z = q) ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), F (w z).1 (w z).2 = 0 ∧ (∃ h, pathDeriv e F (w z).1 (w z).2 h ≠ 0) ∧
      ∀ h, pathDeriv e F (w z).1 (w z).2 (imQ (v (w z).1 (w z).2) * h) =
        I * pathDeriv e F (w z).1 (w z).2 h := by
  set J : ℝ × Y → ℍ[ℝ] := fun q => imQ (v q.1 q.2)
  have hv2 (q : ℝ × Y) : J q * J q = -1 := imQ_mul_imQ_of_unit (by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hv1 q.1 q.2)
  set W : ℂ → ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) := fun z =>
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w z
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ ∉ (W 0).range := by
    by_contra! h
    have h1 := (W 0).toLinearMap.finrank_range_le
    rw [show (W 0).toLinearMap.range = ⊤ from eq_top_iff.2 fun ξ _ => h ξ, finrank_top] at h1
    simp at h1
  obtain ⟨h₀, rfl⟩ := surjective_tangentVector (he := he) (p := w 0) ξ
  obtain ⟨θ, hθ, hθ0, hθd⟩ := exists_surfaceCoordinates (he := he) hv hw h₀
  set D : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) θ 0
  set t : ℝ × Y → ℍ[ℝ] → ℝ × EuclideanSpace ℝ (Fin 3) := fun q h => tangentVector e q h
  have ht (q : ℝ × Y) (h : ℍ[ℝ]) : leftMul he (v q.1) q.2 (t q h) = t q (J q * h) :=
    leftMul_tangentVector h
  have htl (q : ℝ × Y) (a b : ℝ) (h h' : ℍ[ℝ]) : t q (a • h + b • h') = a • t q h + b • t q h' :=
    tangentVector_smul_add_smul q a b h h'
  have hD (c ζ : ℂ) : D (c, ζ) = W 0 c + t (w 0) (ζ.re • h₀ + ζ.im • (J (w 0) * h₀)) :=
    hθd.self_of_nhds c ζ
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun ⟨c, ζ⟩ h => ?_
    rw [hD, add_eq_zero_iff_neg_eq, ← map_neg] at h
    obtain ⟨b, hb⟩ := hJ.self_of_nhds (-c)
    have hb' : W 0 b = t (w 0) (ζ.re • (J (w 0) * h₀) + (-ζ.im) • h₀) := by
      refine hb.trans ((congrArg (leftMul he (v (w 0).1) (w 0).2) h).trans
        ((ht _ _).trans (congrArg _ ?_)))
      rw [mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, hv2, neg_one_mul, smul_neg, neg_smul]
    have h3 : W 0 (ζ.re • -c - ζ.im • b) = normSq ζ • t (w 0) h₀ := by
      rw [map_sub, map_smul, map_smul, h, hb', htl, htl, normSq_apply]
      module
    have h4 : ζ = 0 := by
      by_contra h4
      refine hξ ⟨(normSq ζ)⁻¹ • (ζ.re • -c - ζ.im • b), ?_⟩
      exact ((W 0).map_smul _ _).trans ((congrArg _ h3).trans
        (inv_smul_smul₀ (normSq_pos.2 h4).ne' _))
    rw [h4, zero_re, zero_im, htl, zero_smul, zero_smul, add_zero] at h
    exact Prod.ext (neg_eq_zero.1 (hi (h.trans (W 0).map_zero.symm))) h4
  have hbij : Function.Bijective D :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp)).1 hinj⟩
  obtain ⟨Φ, h1, h2⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint) hθ hbij
  have hΨ {q : ℝ × Y} (hq : q ∈ Φ.target) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ Φ.invFun q ∧ θ (Φ.invFun q) = q :=
    ⟨Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hq),
      (h2 (Φ.map_target hq)).trans (Φ.right_inv hq)⟩
  have hΨ' {p : ℂ × ℂ} (hp : p ∈ Φ.source) : θ p ∈ Φ.target ∧ Φ.invFun (θ p) = p := by
    rw [h2 hp]
    exact ⟨Φ.map_source hp, Φ.left_inv hp⟩
  have h3 : Φ.target ∈ 𝓝 (w 0) := Φ.open_target.mem_nhds (hθ0 0 ▸ (hΨ' h1).1)
  refine ⟨fun t y => (Φ.invFun (t, y)).2, ?_, fun r hr => ?_, ?_⟩
  · filter_upwards [h3] with q hq using contMDiffAt_snd.comp q (hΨ hq).1
  · have h4 : Φ.invFun (w 0) = 0 := (congrArg _ (hθ0 0).symm).trans (hΨ' h1).2
    have h5 : ContinuousAt (fun q => ‖(Φ.invFun q).1‖) (w 0) :=
      (hΨ (mem_of_mem_nhds h3)).1.continuousAt.fst.norm
    filter_upwards [h3, h5.eventually_lt continuousAt_const (by simpa [h4] using hr)]
      with q hq hq' h6
    refine ⟨_, hq', ?_⟩
    rw [← hθ0]
    exact (congrArg θ (show ((Φ.invFun q).1, (0 : ℂ)) = Φ.invFun q from
      Prod.ext rfl h6.symm)).trans (hΨ hq).2
  · have h4 : ∀ᶠ z in 𝓝 (0 : ℂ), (z, (0 : ℂ)) ∈ Φ.source :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (Φ.open_source.mem_nhds h1)
    have h4' : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ θ
        (z, 0) := (continuous_id.prodMk continuous_const).continuousAt.eventually hθ
    filter_upwards [h4, h4', hθd, hJ] with z h4 h4' h5 h6
    have h7 : w z ∈ Φ.target ∧ Φ.invFun (w z) = (z, 0) := hθ0 z ▸ hΨ' h4
    set θ' : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) θ (z, 0)
    set Ψ' : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ :=
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Φ.invFun (w z)
    have h8 (c ζ : ℂ) : θ' (c, ζ) = W z c + t (w z) (ζ.re • h₀ + ζ.im • (J (w z) * h₀)) :=
      h5 c ζ
    have h9 (q) (hq : q = w z) :
        HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Φ.invFun q Ψ' := by
      subst hq
      exact ((hΨ h7.1).1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h10 (p) (hp : p = (z, 0)) :
        HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) θ p θ' := by
      subst hp
      exact (h4'.mdifferentiableAt (by simp)).hasMFDerivAt
    have h11 (x : ℝ × EuclideanSpace ℝ (Fin 3)) : θ' (Ψ' x) = x := by
      refine DFunLike.congr_fun (hasMFDerivAt_unique (((h10 _ h7.2).comp (w z)
        (h9 _ rfl)).congr_of_eventuallyEq ?_) (hasMFDerivAt_id (w z))) x
      filter_upwards [Φ.open_target.mem_nhds h7.1] with q hq using (hΨ hq).2.symm
    have h12 (x : ℂ × ℂ) : Ψ' (θ' x) = x := by
      refine DFunLike.congr_fun (hasMFDerivAt_unique (((h9 _ (hθ0 z)).comp (z, (0 : ℂ))
        (h10 _ rfl)).congr_of_eventuallyEq ?_) (hasMFDerivAt_id (z, (0 : ℂ)))) x
      filter_upwards [Φ.open_source.mem_nhds h4] with p hp using (hΨ' hp).2.symm
    have h13 (h : ℍ[ℝ]) : pathDeriv e (fun t y => (Φ.invFun (t, y)).2) (w z).1 (w z).2 h =
        (Ψ' (t (w z) h)).2 :=
      pathDeriv_eq_mfderiv (p := w z) (f := fun t y => (Φ.invFun (t, y)).2)
        (L := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp Ψ')
        ((hasMFDerivAt_snd _).comp (w z) (h9 _ rfl)) h
    refine ⟨congrArg Prod.snd h7.2, ⟨h₀, ?_⟩, fun h => ?_⟩
    · have h14 : θ' (0, 1) = t (w z) h₀ := by
        rw [h8, map_zero, one_re, one_im, one_smul, zero_smul, add_zero, zero_add]
      rw [h13, ← h14, h12]
      exact one_ne_zero
    · obtain ⟨⟨c, ζ⟩, h14⟩ : ∃ p, θ' p = t (w z) h := ⟨_, h11 _⟩
      obtain ⟨b, hb⟩ := h6 c
      have h15 : θ' (b, I * ζ) = t (w z) (J (w z) * h) := by
        have hb' : W z b = leftMul he (v (w z).1) (w z).2 (W z c) := hb
        rw [h8, hb', ← ht, ← h14, h8, map_add, ht]
        congr 2
        rw [mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc (J _) (J _), hv2, I_mul_re,
          I_mul_im, neg_one_mul, smul_neg, neg_smul, add_comm]
      rw [h13, h13, ← h15, ← h14, h12, h12]

omit [T2Space Y] [CompactSpace Y] hv hv1 hw hi hJ in
/-- The derivative of a section at a zero of its coefficient. -/
theorem pathDeriv_spinorSMul (hn : Continuous (direction he u)) {F : ℝ → Y → ℂ} {s : ℝ → Y → ℍ[ℝ]}
    (hs : Continuous fun q : ℝ × Y => s q.1 q.2) {p : ℝ × Y}
    (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun q : ℝ × Y => F q.1 q.2) p)
    (h0 : F p.1 p.2 = 0) (a : ℍ[ℝ]) :
    pathDeriv e (fun t y => spinorSMul (direction he u y) (F t y) (s t y)) p.1 p.2 a =
      spinorSMul (direction he u p.2) (pathDeriv e F p.1 p.2 a) (s p.1 p.2) := by
  set Λ : ℝ × Y → ℂ →L[ℝ] ℍ[ℝ] := fun q =>
    reCLM.smulRight (s q.1 q.2) - imCLM.smulRight (s q.1 q.2 * imQ (direction he u q.2))
  have hΛ : Continuous Λ :=
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℍ[ℝ] reCLM).continuous.comp hs).sub
      ((ContinuousLinearMap.smulRightL ℝ ℂ ℍ[ℝ] imCLM).continuous.comp
        (hs.mul (imQCLM.continuous.comp (hn.comp continuous_snd))))
  have h1 (q : ℝ × Y) (z : ℂ) : Λ q z = spinorSMul (direction he u q.2) z (s q.1 q.2) := by
    rw [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm]
    rfl
  obtain ⟨L, hL⟩ : ∃ L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ, HasMFDerivAt
    (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun q : ℝ × Y => F q.1 q.2) p L := ⟨_, hF.hasMFDerivAt⟩
  rw [pathDeriv_eq_mfderiv (f := fun t y => spinorSMul (direction he u y) (F t y) (s t y))
    ((hasMFDerivAt_clm_apply_of_eq_zero hL h0 hΛ.continuousAt).congr_of_eventuallyEq
      (.of_forall fun q => (h1 q _).symm)), pathDeriv_eq_mfderiv hL, ← h1]
  rfl

include hn hn1 in
/-- **Local sections along complex surfaces**, for a field that moves. -/
theorem exists_isMovingSectionAt_of_immersion {ι : Type*} [Finite ι] {T : ι → LinearTube e}
    {k : ι → ℕ} {C : Set (ℝ × Y)}
    (hC : ∀ r > 0, ∀ᶠ q in 𝓝 (w 0), q ∈ C ↔ ∃ z, ‖z‖ < r ∧ w z = q)
    (hk : ∀ i t, k i ≠ 0 → (w 0).2 ≠ T i (t, 0)) : ∃ τ, IsMovingSectionAt he u T k C v τ (w 0) := by
  obtain ⟨F, h1, h2, h3⟩ := exists_surfaceFunction (he := he) hv hv1 hw hi hJ
  obtain ⟨b, hb⟩ := exists_alphaPart_ne_zero (v (w 0).1 (w 0).2) (direction he u (w 0).2)
  set s : ℝ → Y → ℍ[ℝ] := fun t y => alphaPart (v t y) (direction he u y) b
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => s q.1 q.2 :=
    contMDiff_alphaPart hn hv b
  have hsv (t : ℝ) (y : Y) : imQ (v t y) * s t y = s t y * imQ (direction he u y) :=
    imQ_mul_alphaPart (hv1 t y) (hn1 y)
  have hs0 {z : ℂ} {q : ℝ × Y} (hq : s q.1 q.2 ≠ 0) :
      spinorSMul (direction he u q.2) z (s q.1 q.2) = 0 ↔ z = 0 := by
    rw [← norm_eq_zero, Cylinder.norm_spinorSMul_eq (sum_sq_direction hn1 q.2), mul_eq_zero,
      norm_eq_zero, norm_eq_zero, or_iff_left hq]
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  simp only [mem_ball_zero_iff] at h4
  have h5 : ∀ᶠ q in 𝓝 (w 0), (F q.1 q.2 = 0 ↔ q ∈ C) ∧ (q ∈ C → ∃ z, ‖z‖ < r ∧ w z = q) := by
    filter_upwards [h2 r hr, hC r hr] with q h6 h7
    refine ⟨⟨fun h => h7.2 (h6 h), fun h => ?_⟩, h7.1⟩
    obtain ⟨z, hz, rfl⟩ := h7.1 h
    exact (h4 z hz).1
  refine ⟨fun t y => spinorSMul (direction he u y) (F t y) (s t y), ?_,
    .of_forall fun q => imQ_mul_spinorSMul (hsv _ _) _, ?_, ?_, fun _ => ?_,
    fun i t hk' ht => absurd ht (hk i t hk')⟩
  · filter_upwards [h1] with q hq
    exact contDiff_spinorSMul.contDiffAt.comp_contMDiffAt
      (f := fun q : ℝ × Y => (direction he u q.2, F q.1 q.2, s q.1 q.2))
      ((hn.comp contMDiff_snd).contMDiffAt.prodMk_space (hq.prodMk_space (hs q)))
  · filter_upwards [h5, hs.continuous.continuousAt.eventually_ne hb, eventually_notMem_core hk]
      with q h5 h6 h7
    rw [hs0 h6, h5.1, or_iff_left]
    exact fun ⟨i, t, hk', ht⟩ => h7 i t hk' ht
  · filter_upwards [h1, h5] with q h1 h5 hq a
    obtain ⟨z, hz, rfl⟩ := h5.2 hq
    have h7 := pathDeriv_spinorSMul hn.continuous hs.continuous (h1.mdifferentiableAt (by simp))
      (h5.1.2 hq)
    rw [defect, h7, h7, (h4 z hz).2.2 a, mul_comm, ← spinorSMul_spinorSMul (sum_sq_direction hn1 _),
      imQ_mul_spinorSMul (hsv _ _)]
    simp [spinorSMul]
  · obtain ⟨a, ha⟩ := (h4 0 (by simpa using hr)).2.1
    refine ⟨a, ?_⟩
    rw [pathDeriv_spinorSMul hn.continuous hs.continuous
      (h1.self_of_nhds.mdifferentiableAt (by simp)) (h4 0 (by simpa using hr)).1, Ne, hs0 hb]
    exact ha

end SeibergWitten.VortexSurface
