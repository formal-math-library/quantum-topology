/-
Currents near the edges of the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceForm
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentExtension
import Canon.Lemmas.SeibergWitten.MovingPath.WedgeIntegral

/-!
# Currents near the edges of the pages

Near the edges of the pages a positive current is a sum of surfaces, which are given by points of
the collars. We compute its value on the product of the derivative of a function of the time and a
one-form.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsPageCurrent.continuousOn_apply`: two-forms are
  continuous on the surfaces.
* `SeibergWitten.HeegaardPlug.AlignedField.IsPageCurrent.apply_gradientWedge`: the value.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily isSmoothFunctionFamily_const)
open SeibergWitten.LargeField (isSmoothFunctionFamily_bilin)
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

section Wedge

/-- The value of the product of a function and a two-form. -/
theorem _root_.SeibergWitten.MovingPath.PathForm.apply_smul
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (χ : ℝ → M → ℝ) (θ : PathForm M)
    (p : ℝ × M) (u v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (χ • θ).apply he p u v = χ p.1 p.2 * θ.apply he p u v := by
  have h1 : (χ • θ).1 p.1 p.2 = χ p.1 p.2 • θ.1 p.1 p.2 ∧
    (χ • θ).2 p.1 p.2 = χ p.1 p.2 • θ.2 p.1 p.2 := ⟨rfl, rfl⟩
  simp only [PathForm.apply, h1.1, h1.2, smul_dotProduct, smul_eq_mul]
  ring

variable {o : Manifold.Orientation (𝓡 3) M} (N : ExactField o)

/-- The value of the product of the derivative of a function and a one-form. -/
private theorem apply_gradientWedge {k : M → ℝ} {p : ℝ × M} {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hD : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) k p.2 D) (φ : ℝ → M → ℝ)
    (α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (u v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (PathForm.gradientWedge N.frame k φ α).apply N.isFrame p u v =
      D u.2 * (φ p.1 p.2 * v.1 + α p.1 p.2 fun _ => v.2) -
        D v.2 * (φ p.1 p.2 * u.1 + α p.1 p.2 fun _ => u.2) := by
  let E : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => N.frame i p.2
  let A : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := α p.1 p.2
  let c (v : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ := N.coord p.2 v
  have h1 (v : EuclideanSpace ℝ (Fin 3)) : ∑ i, c v i • E i = v := N.vector_coord p.2 v
  have h2 (v : EuclideanSpace ℝ (Fin 3)) : D v = (fun i => D (E i)) ⬝ᵥ c v := by
    conv_lhs => rw [← h1 v]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm]
  have h3 (v : EuclideanSpace ℝ (Fin 3)) : (A fun _ => v) = (fun i => A fun _ => E i) ⬝ᵥ c v := by
    conv_lhs => rw [← h1 v]
    exact oneForm_sum_smul A E (c v)
  have h4 (i : Fin 3) : frameDeriv N.frame i k p.2 = D (E i) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (E i)) hD.mfderiv
  change u.1 * ((fun i => -(φ p.1 p.2 * frameDeriv N.frame i k p.2)) ⬝ᵥ c v.2) -
    v.1 * ((fun i => -(φ p.1 p.2 * frameDeriv N.frame i k p.2)) ⬝ᵥ c u.2) +
      ((fun i => frameDeriv N.frame i k p.2) ⨯₃ fun i => A fun _ => E i) ⬝ᵥ (c u.2 ⨯₃ c v.2) =
        D u.2 * (φ p.1 p.2 * v.1 + A fun _ => v.2) - D v.2 * (φ p.1 p.2 * u.1 + A fun _ => u.2)
  simp only [cross_dot_cross, h4, h2 u.2, h2 v.2, h3 u.2, h3 v.2]
  simp only [dotProduct, Fin.sum_univ_three]
  ring

end Wedge

namespace AlignedField

variable [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- Two-forms on the surface of the points `y (s, t)` of the lines are continuous. -/
private theorem continuousOn_apply_pageLine (j : Fin g ⊕ Fin g) {y : ℝ × ℝ → ℂ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hy : ContDiffOn ℝ ∞ y D)
    (hl : ∀ x ∈ D, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.pageLine j) (y x, x.2)) {θ : PathForm M}
    (hθ : θ.IsTest) (u v : ℝ × ℝ) :
    ContinuousOn (fun x => θ.apply N.isFrame (x.1, N.pageLine j (y x, x.2))
      (u.1, N.pageVector j (y x, x.2) (fderiv ℝ y x u, u.2))
        (v.1, N.pageVector j (y x, x.2) (fderiv ℝ y x v, v.2))) D := by
  let e : ℂ × ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM ∘L .fst ℝ ℂ ℂ
  let f : ℝ × ℝ → ℂ × ℂ := fun x => (x.1 + x.2 * I, 0)
  have hef (x : ℝ × ℝ) : e (f x) = x := by ext <;> simp [e, f]
  let Φ : ℂ × ℂ → ℝ × M := fun q => ((e q).1, N.pageLine j (y (e q), (e q).2))
  have hV : IsOpen (e ⁻¹' D) := hD.preimage e.continuous
  have h1 (q : ℂ × ℂ) (hq : e q ∈ D) (u : ℂ × ℂ) : boxDeriv Φ q u =
      ((e u).1, N.pageVector j (y (e q), (e q).2) (fderiv ℝ y (e q) (e u), (e u).2)) := by
    have h2 : HasFDerivAt (fun q => (e q).1) (.fst ℝ ℝ ℝ ∘L e) q := (.fst ℝ ℝ ℝ ∘L e).hasFDerivAt
    have h3 : HasFDerivAt (fun q => (e q).2) (.snd ℝ ℝ ℝ ∘L e) q := (.snd ℝ ℝ ℝ ∘L e).hasFDerivAt
    have h4 : HasFDerivAt (fun q => y (e q)) (fderiv ℝ y (e q) ∘L e) q :=
      ((hy.contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp q
        e.hasFDerivAt
    have h5 := (((hl _ hq).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      (h4.prodMk h3).hasMFDerivAt).mfderiv
    refine Prod.ext ?_ ?_
    · exact congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L u) h2.fderiv
    · exact congrArg (fun L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L u) h5
  have h2 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ (e ⁻¹' D) := fun q hq => by
    have h3 : ContDiffAt ℝ ∞ (fun q => (y (e q), (e q).2)) q := by
      have h4 : ContDiffAt ℝ ∞ (fun q => y (e q)) q :=
        (hy.contDiffAt (hD.mem_nhds hq)).comp q e.contDiff.contDiffAt
      exact h4.prodMk (contDiff_snd.comp e.contDiff).contDiffAt
    exact (((contDiff_fst.comp e.contDiff).contDiffAt.contMDiffAt).prodMk
      ((hl _ hq).comp q h3.contMDiffAt)).contMDiffWithinAt
  have h3 := (PathForm.continuousOn_apply N.isFrame hV h2 hθ (f u) (f v)).comp
    (f := f) (s := D) (by fun_prop) fun x hx => by rwa [mem_preimage, hef]
  refine h3.congr fun x hx => ?_
  have h4 : e (f x) ∈ D := by rwa [hef]
  simp only [Function.comp_apply, h1 _ h4, hef, Φ]

variable {V O : Set M} {δ₀ ℓ : ℝ} {Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {Λ : PathForm M →ₗ[ℝ] ℝ}

/-- Two-forms on the surfaces of a current are continuous. -/
theorem IsPageCurrent.continuousOn_apply (hY : N.IsPageCurrent δ₀ ℓ O Y Λ) (j : Fin g ⊕ Fin g)
    {θ : PathForm M} (hθ : θ.IsTest) (u v : ℝ × ℝ) :
    ContinuousOn (fun x => θ.apply N.isFrame (x.1, N.pageLine j (Y j x, x.2))
      (u.1, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x u, u.2))
        (v.1, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x v, v.2))) (univ ×ˢ Ioo (-ℓ) 0) :=
  continuousOn_apply_pageLine j (isOpen_univ.prod isOpen_Ioo) (hY.contDiffOn j)
    (fun x hx => hY.contMDiffAt j _ x.2 (hY.abs_im_lt j x.1 x.2 hx.2) hx.2) hθ u v

/-- **The current near the edges of the pages**, on the product of the derivative of a function of
the time and a one-form. -/
theorem IsPageCurrent.apply_gradientWedge (hY : N.IsPageCurrent δ₀ ℓ O Y Λ) {ψ : ℝ → ℝ} {k : M → ℝ}
    (hk : N.IsPageCutoff V O δ₀ ℓ ψ k) (hψ : Differentiable ℝ ψ) {φ : ℝ → M → ℝ}
    (hφ : IsSmoothFunctionFamily φ)
    {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothFunctionFamily fun s => formField N.frame (α s)) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ0 : HasCompactSupport β) :
    Λ ((fun (s : ℝ) (_ : M) => β s) • PathForm.gradientWedge N.frame k φ α) =
      ∑ j, ∫ x in univ ×ˢ Ioo (-ℓ) 0, zeroSign j * (β x.1 * (deriv ψ x.2 *
        (φ x.1 (N.pageLine j (Y j x, x.2)) + α x.1 (N.pageLine j (Y j x, x.2)) fun _ =>
          N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (1, 0), 0)))) := by
  have hk' (i : Fin 3) : IsSmoothFunctionFamily fun (_ : ℝ) (x : M) => frameDeriv N.frame i k x :=
    (isSmoothFunctionFamily_const hk.contMDiff).frameDeriv N.isFrame i
  have hβ' : IsSmoothFunctionFamily fun (s : ℝ) (_ : M) => β s := hβ.contMDiff.comp contMDiff_fst
  obtain ⟨R, -, hR⟩ := hβ0.exists_pos_le_norm
  have hθ : ((fun (s : ℝ) (_ : M) => β s) • PathForm.gradientWedge N.frame k φ α).IsTest := by
    refine ⟨hβ'.smul (contMDiff_pi_space.2 fun i => (hφ.smul (hk' i)).neg),
      hβ'.smul (isSmoothFunctionFamily_bilin (crossProduct (R := ℝ)).toContinuousBilinearMap
        (contMDiff_pi_space.2 hk') hα),
      R, fun t ht => ?_⟩
    have h1 : (fun _ : M => β t) = 0 := funext fun _ => hR t ht
    constructor
    · change (fun _ : M => β t) • (PathForm.gradientWedge N.frame k φ α).1 t = 0
      rw [h1, zero_smul]
    · change (fun _ : M => β t) • (PathForm.gradientWedge N.frame k φ α).2 t = 0
      rw [h1, zero_smul]
  rw [hY.apply_eq _ hθ fun p hp => ⟨mem_univ _, by_contra fun h => ?_⟩]
  · refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun
      (MeasurableSet.univ.prod measurableSet_Ioo) fun x hx => congrArg (zeroSign j * ·) ?_
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) k (N.pageLine j (Y j x, x.2)) _ :=
      (hk.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    have hz := hY.abs_im_lt j x.1 x.2 hx.2
    have h2 := h1.comp (Y j x, x.2)
      ((hY.contMDiffAt j _ x.2 hz hx.2).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasFDerivAt (fun p : ℂ × ℝ => ψ p.2) (deriv ψ x.2 • .snd ℝ ℂ ℝ) (Y j x, x.2) :=
      (hψ x.2).hasDerivAt.comp_hasFDerivAt (Y j x, x.2) hasFDerivAt_snd
    have h4 : IsOpen {p : ℂ × ℝ | |p.1.im| < δ₀ ∧ p.2 ∈ Ioo (-ℓ) 0} :=
      (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop) continuous_const).inter
        (isOpen_Ioo.preimage continuous_snd)
    have h5 := hasMFDerivAt_unique h2 (h3.hasMFDerivAt.congr_of_eventuallyEq
      (mem_of_superset (h4.mem_nhds ⟨hz, hx.2⟩) fun p hp => hk.pageLine_eq j p.1 p.2 hp.1 hp.2))
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (N.pageLine j (Y j x, x.2))
    have h6 (v : ℂ × ℝ) : D (N.pageVector j (Y j x, x.2) v) = deriv ψ x.2 * v.2 :=
      congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L v) h5
    have h7 := HeegaardPlug.apply_gradientWedge N.toExactField (D := D)
      (p := (x.1, N.pageLine j (Y j x, x.2))) h1 φ α
        (0, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (0, 1), 1))
          (1, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (1, 0), 0))
    rw [PathForm.apply_smul, h7, h6, h6]
    ring
  · refine notMem_tsupport_iff_eventuallyEq.2 ?_ hp
    filter_upwards [continuousAt_snd.eventually
      (eventually_eventually_nhds.2 (hk.eventually_eq _ h))] with q hq
    have h1 (i : Fin 3) : frameDeriv N.frame i k q.2 = 0 := by
      have h2 : k =ᶠ[𝓝 q.2] fun _ => k p.2 := hq
      rw [frameDeriv, h2.mfderiv_eq]
      exact frameDeriv_fun_const N.frame i (k p.2) q.2
    have h2 : (fun i => frameDeriv N.frame i k q.2) = 0 := funext h1
    refine Prod.ext (funext fun i => ?_) ?_
    · change β q.1 * -(φ q.1 q.2 * frameDeriv N.frame i k q.2) = 0
      rw [h1, mul_zero, neg_zero, mul_zero]
    · change β q.1 • ((fun i => frameDeriv N.frame i k q.2) ⨯₃ formField N.frame (α q.1) q.2) = 0
      rw [h2, map_zero, LinearMap.zero_apply, smul_zero]

end AlignedField

end SeibergWitten.HeegaardPlug
