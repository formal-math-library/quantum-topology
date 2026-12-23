/-
The reference solution on a region flat up to rotation.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ConstantSolution

/-!
# The constant solution

A solution over coordinates of a region flat up to rotation whose spinor is the constant
`2 √r` is, read in the turned frame, the constant solution: its one-form vanishes, and the
perturbation has the values of the constant solution.

## Main results

* `SeibergWitten.Cylinder.IsRotatedFlatRegion.flatReading_reference`: the solution and the
  perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

/-- **A solution with constant spinor `2 √r` is the constant solution** in the turned frame, and
the perturbation is `r` along the first field. -/
theorem IsRotatedFlatRegion.flatReading_reference (h : IsRotatedFlatRegion he u U)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {Φ : (Fin 3 → ℝ) → M} {O : Set (Fin 3 → ℝ)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ O) (hΦU : MapsTo Φ O U)
    (hΦd : ∀ y ∈ O, ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {w : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hw : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w U)
    (hsol : ∀ x ∈ U, seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) = 0)
    {r : ℝ} (hr : 0 < r) (hψ : ∀ x ∈ U, (w x).1 = ((2 * √r : ℝ) : ℍ[ℝ]))
    {y : Fin 3 → ℝ} (hy : y ∈ O) :
    flatReading he u w (Φ y) = (((2 * √r : ℝ) : ℍ[ℝ]), 0) ∧
      ∀ k, η (Φ y) ![flatField he u (k + 1) (Φ y), flatField he u (k + 2) (Φ y)] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k := by
  set η₀ : (z : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) z [⋀^Fin 2]→L[ℝ] ℝ := fun z =>
    (η (Φ z)).compContinuousLinearMap (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ z)
  have hη₀ : ∀ z ∈ O, ∀ k, η₀ z ![stdFrame (k + 1) z, stdFrame (k + 2) z] =
      η (Φ z) ![flatField he u (k + 1) (Φ z), flatField he u (k + 2) (Φ z)] := fun z hz k => by
    simp only [η₀, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    have hs : ∀ j, stdFrame j z = Pi.single j 1 := fun j => by
      simp [stdFrame, diagFrame]
      rfl
    fin_cases i <;> simp [hs, hΦd z hz]
  obtain ⟨-, heq⟩ := h.pullback hu hu0 hO hΦ hΦU hΦd hη₀ hw hsol
  set f := fun z => flatReading he u w (Φ z)
  have hf1 : ∀ z ∈ O, (f z).1 = ((2 * √r : ℝ) : ℍ[ℝ]) := fun z hz => by
    show rotQ _ (w (Φ z)).1 = _
    rw [hψ _ (hΦU hz), rotQ_coe]
  have hfd : ∀ z ∈ O, DifferentiableAt ℝ f z := fun z hz =>
    (contMDiffAt_iff_contDiffAt.1 (((h.contMDiffOn_flatReading hu hu0 hw).comp hΦ
      hΦU).contMDiffAt (hO.mem_nhds hz))).differentiableAt (by simp)
  have hd1 : ∀ z ∈ O, ∀ i, (fderiv ℝ f z (Pi.single i 1)).1 = 0 := fun z hz i => by
    have h1 := (fderiv.fst (hfd z hz)).symm
    rw [Filter.EventuallyEq.fderiv_eq (show (fun x => (f x).1) =ᶠ[𝓝 z] fun _ =>
      ((2 * √r : ℝ) : ℍ[ℝ]) from eventually_of_mem (hO.mem_nhds hz) hf1), fderiv_fun_const] at h1
    exact congrArg (fun D : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] => D (Pi.single i 1)) h1
  set η₁ : (z : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) z [⋀^Fin 2]→L[ℝ] ℝ := fun _ => 0
  have hflat : ∀ z, seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₁ z
      (f z, fun i => ((fderiv ℝ f z (Pi.single i 1)).1, (fderiv ℝ f z (Pi.single i 1)).2)) = _ :=
    fun z => Cylinder.seibergWittenAt_flat (r := 0) z (fun k => by simp [η₁]) (f z).1 (f z).2
      (fun i => (fderiv ℝ f z (Pi.single i 1)).1) fun i => (fderiv ℝ f z (Pi.single i 1)).2
  have hr2 : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have ha : ∀ z ∈ O, (f z).2 = 0 := fun z hz => by
    have h1 : (seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₁ z
      (f z, fun i => fderiv ℝ f z (Pi.single i 1))).1 = 0 := congrArg Prod.fst (heq z hz)
    rw [show (fun i => fderiv ℝ f z (Pi.single i 1)) = fun i =>
      ((fderiv ℝ f z (Pi.single i 1)).1, (fderiv ℝ f z (Pi.single i 1)).2) from rfl,
      hflat z] at h1
    simp only [covDeriv, hd1 z hz, hf1 z hz] at h1
    have e0 := congrArg (fun q : ℍ[ℝ] => q.re) h1
    have e2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h1
    have e3 := congrArg (fun q : ℍ[ℝ] => q.imK) h1
    simp [hr2] at e0 e2 e3
    funext i
    fin_cases i <;> simp <;> linarith
  refine ⟨Prod.ext (hf1 y hy) (ha y hy), fun k => ?_⟩
  have hb : ∀ i, (fderiv ℝ f y (Pi.single i 1)).2 = 0 := fun i => by
    have h1 := (fderiv.snd (hfd y hy)).symm
    rw [Filter.EventuallyEq.fderiv_eq (show (fun x => (f x).2) =ᶠ[𝓝 y] fun _ =>
      (0 : Fin 3 → ℝ) from eventually_of_mem (hO.mem_nhds hy) ha), fderiv_fun_const] at h1
    exact congrArg (fun D : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ => D (Pi.single i 1)) h1
  have hk : (seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₁ y
      (f y, fun i => fderiv ℝ f y (Pi.single i 1))).2 k -
        η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] = 0 := by
    refine Eq.trans ?_ (congrFun (congrArg Prod.snd (heq y hy)) k)
    simp only [seibergWittenAt, f]
    rw [show η₁ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] = 0 from rfl]
    ring
  rw [hη₀ y hy k, show (fun i => fderiv ℝ f y (Pi.single i 1)) = fun i =>
      ((fderiv ℝ f y (Pi.single i 1)).1, (fderiv ℝ f y (Pi.single i 1)).2) from rfl,
    hflat y, sub_eq_zero] at hk
  simp only [hf1 y hy, hb] at hk
  have hs : √r * √r = r := Real.mul_self_sqrt hr.le
  rw [← hk]
  fin_cases k <;> simp
  linarith

end SeibergWitten.Cylinder
