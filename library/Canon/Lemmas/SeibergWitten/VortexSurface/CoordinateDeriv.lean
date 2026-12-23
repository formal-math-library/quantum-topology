/-
Covariant derivatives of a field in coordinates.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldDeriv

/-!
# Covariant derivatives in coordinates

The frame of a three-manifold defines a metric. We bound the covariant derivatives of a field in
terms of the metric in any coordinates, and of the field there.

## Main result

* `SeibergWitten.VortexSurface.norm_fieldDeriv_le`
-/

open Manifold Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : E → Y} {p : E}

/-- The differential is invertible near a point at which it is. -/
private theorem eventually_isInvertible [CompleteSpace E] (hn : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ n p)
    (hn' : (mfderiv 𝓘(ℝ, E) (𝓡 3) n p).IsInvertible) :
    ∀ᶠ q in 𝓝 p, (mfderiv 𝓘(ℝ, E) (𝓡 3) n q).IsInvertible := by
  have : IsManifold (𝓡 3) 1 Y := .of_le (n := ∞) (by simp)
  let φ := extChartAt (𝓡 3) (n p)
  have h1 : ContDiffAt ℝ ∞ (φ ∘ n) p :=
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_extChartAt.comp p hn)
  have h2 : ∀ᶠ q in 𝓝 p, MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) n q ∧ n q ∈ φ.source :=
    (((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hn.of_le (by simp))).mono fun q hq =>
      hq.mdifferentiableAt one_ne_zero).and
      (hn.continuousAt.eventually_mem (extChartAt_source_mem_nhds (n p)))
  have h3 {q : E} (hq : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) n q ∧ n q ∈ φ.source) :
      fderiv ℝ (φ ∘ n) q = (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ (n q)).comp
        (mfderiv 𝓘(ℝ, E) (𝓡 3) n q) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp q (mdifferentiableAt_extChartAt (by simpa [φ] using hq.2)) hq.1
  obtain ⟨A, hA⟩ := (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := 𝓡 3) (n p))).comp
    hn'
  have h4 : ContinuousAt (fderiv ℝ (φ ∘ n)) p :=
    (h1.fderiv_right (m := 0) (by simp)).continuousAt
  have h5 : fderiv ℝ (φ ∘ n) p ∈ Set.range
      fun L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) => (L : E →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ⟨A, hA.trans (h3 h2.self_of_nhds).symm⟩
  filter_upwards [h2, h4.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds h5)] with q hq hq'
  obtain ⟨L, hL⟩ := hq'
  obtain ⟨A', hA'⟩ := isInvertible_mfderiv_extChartAt hq.2
  refine ⟨L.trans A'.symm, ContinuousLinearMap.ext fun x => A'.injective ?_⟩
  have h6 : L x = A' (mfderiv 𝓘(ℝ, E) (𝓡 3) n q x) :=
    (congrArg (fun B : E →L[ℝ] EuclideanSpace ℝ (Fin 3) => B x) (hL.trans (h3 hq))).trans
      (congrArg (fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        B (mfderiv 𝓘(ℝ, E) (𝓡 3) n q x)) hA'.symm)
  exact (A'.apply_symm_apply _).trans h6

/-- The frame in coordinates, and its structure functions. -/
private theorem exists_coordinateFrame [CompleteSpace E] (hn : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ n p)
    (hn' : (mfderiv 𝓘(ℝ, E) (𝓡 3) n p).IsInvertible) : ∃ F : Fin 3 → E → E,
      (∀ i, DifferentiableAt ℝ (F i) p) ∧
      (∀ᶠ q in 𝓝 p, (mfderiv 𝓘(ℝ, E) (𝓡 3) n q).IsInvertible ∧
        ∀ i, mfderiv 𝓘(ℝ, E) (𝓡 3) n q (F i q) = e i (n q)) ∧
      ∀ i j k, structureFunction he i j k (n p) = he.coeff k (n p)
        (mfderiv 𝓘(ℝ, E) (𝓡 3) n p (VectorField.lieBracket (E := E) ℝ (F i) (F j) p)) := by
  have : IsManifold (𝓡 3) (minSmoothness ℝ 2) Y := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact .of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hs (i : Fin 3) : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, e i y⟩ : TangentBundle (𝓡 3) Y)) (n p) :=
    he.contMDiffAt isOpen_univ (Set.mem_univ _) i
  let F (i : Fin 3) : E → E := VectorField.mpullback 𝓘(ℝ, E) (𝓡 3) n (e i)
  refine ⟨F, fun i => ?_, ?_, fun i j k => ?_⟩
  · exact (contMDiffAt_vectorSpace_iff_contDiffAt.1 ((hs i).mpullback_vectorField_preimage hn hn'
      (by simp))).differentiableAt (by simp)
  · filter_upwards [eventually_isInvertible hn hn'] with q hq
    exact ⟨hq, fun i => hq.self_apply_inverse _⟩
  · have h := VectorField.mpullback_mlieBracket ((hs i).mdifferentiableAt (by simp))
      ((hs j).mdifferentiableAt (by simp)) hn
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    have h' : VectorField.mlieBracket 𝓘(ℝ, E) (F i) (F j) p =
        VectorField.lieBracket (E := E) ℝ (F i) (F j) p :=
      (congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ)
        (V := F i) (W := F j) (s := Set.univ)) p).trans
          (congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ) (E := E)) p)
    rw [VectorField.mpullback_apply] at h
    rw [← h', ← h, structureFunction, hn'.self_apply_inverse]

/-- The components along the frame as functions in coordinates, and the structure functions. -/
private theorem exists_components (hn : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ n p)
    (hn' : (mfderiv 𝓘(ℝ, E) (𝓡 3) n p).IsInvertible) :
    ∃ (F : Fin 3 → E → E) (c : E → E →L[ℝ] (Fin 3 → ℝ)), DifferentiableAt ℝ c p ∧
      Function.Injective (c p) ∧
      (∀ i, mfderiv 𝓘(ℝ, E) (𝓡 3) n p (F i p) = e i (n p)) ∧
      (∀ᶠ q in 𝓝 p, (∀ i, c q (F i q) = Pi.single i 1) ∧
        ∀ X k, he.coeff k (n q) (mfderiv 𝓘(ℝ, E) (𝓡 3) n q X) = c q X k) ∧
      ∀ i j k, structureFunction he i j k (n p) =
        fderiv ℝ c p (F j p) (F i p) k - fderiv ℝ c p (F i p) (F j p) k := by
  have : FiniteDimensional ℝ E := by
    obtain ⟨L, -⟩ := hn'
    have L' : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := L
    exact L'.symm.toLinearEquiv.finiteDimensional
  have := FiniteDimensional.complete ℝ E
  obtain ⟨F, hF, hFn, hFs⟩ := exists_coordinateFrame (he := he) hn hn'
  let Φ (q : E) : (Fin 3 → ℝ) →L[ℝ] E := ∑ i, (ContinuousLinearMap.proj i).smulRight (F i q)
  have hΦ {q : E} (hq : (mfderiv 𝓘(ℝ, E) (𝓡 3) n q).IsInvertible ∧
      ∀ i, mfderiv 𝓘(ℝ, E) (𝓡 3) n q (F i q) = e i (n q)) (a : Fin 3 → ℝ) (k : Fin 3) :
      he.coeff k (n q) (mfderiv 𝓘(ℝ, E) (𝓡 3) n q (Φ q a)) = a k := by
    let L : E →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, E) (𝓡 3) n q
    have h1 : L (Φ q a) = ∑ i, a i • L (F i q) := by simp [Φ]
    refine (congrArg (he.coeff k (n q)) (h1.trans (Finset.sum_congr rfl fun i _ =>
      congrArg (a i • ·) (hq.2 i)))).trans ?_
    exact he.coeff_sum_smul (Set.mem_univ _) a k
  have hΦi {q : E} (hq : (mfderiv 𝓘(ℝ, E) (𝓡 3) n q).IsInvertible ∧
      ∀ i, mfderiv 𝓘(ℝ, E) (𝓡 3) n q (F i q) = e i (n q)) : (Φ q).IsInvertible := by
    have h1 : Function.Injective (Φ q).toLinearMap := fun a b hab => funext fun k => by
      rw [← hΦ hq a k, ← hΦ hq b k]
      exact congrArg (fun x => he.coeff k (n q) (mfderiv 𝓘(ℝ, E) (𝓡 3) n q x)) hab
    have h2 : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ E := by
      obtain ⟨L, -⟩ := hn'
      have L' : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := L
      simp [L'.toLinearEquiv.finrank_eq]
    exact ⟨(LinearEquiv.ofBijective _ ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      h2).1 h1⟩).toContinuousLinearEquiv, rfl⟩
  have hΦd : DifferentiableAt ℝ Φ p := by
    fun_prop
  have hc : DifferentiableAt ℝ (fun q => (Φ q).inverse) p :=
    (((hΦi hFn.self_of_nhds).contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp p hΦd
  have h1 : ∀ᶠ q in 𝓝 p, (∀ i, (Φ q).inverse (F i q) = Pi.single i 1) ∧
        ∀ X k, he.coeff k (n q) (mfderiv 𝓘(ℝ, E) (𝓡 3) n q X) = (Φ q).inverse X k := by
    filter_upwards [hFn] with q hq
    have h1 := hΦi hq
    refine ⟨fun i => ?_, fun X k => ?_⟩
    · rw [h1.inverse_apply_eq]
      simp [Φ, Pi.single_apply]
    · exact (congrArg (fun x => he.coeff k (n q) (mfderiv 𝓘(ℝ, E) (𝓡 3) n q x))
        (h1.self_apply_inverse X).symm).trans (hΦ hq _ k)
  refine ⟨F, fun q => (Φ q).inverse, hc, (hΦi hFn.self_of_nhds).inverse.injective,
    hFn.self_of_nhds.2, h1, fun i j k => ?_⟩
  have h2 (i : Fin 3) (X : E) : fderiv ℝ (fun q => (Φ q).inverse) p X (F i p) +
      (Φ p).inverse (fderiv ℝ (F i) p X) = 0 := by
    have h3 : (fun q => (Φ q).inverse (F i q)) =ᶠ[𝓝 p] fun _ => Pi.single i 1 :=
      h1.mono fun q hq => hq.1 i
    replace h3 := h3.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_clm_apply hc (hF i), fderiv_const_apply] at h3
    simpa [add_comm] using congrArg (fun L : E →L[ℝ] (Fin 3 → ℝ) => L X) h3
  rw [hFs]
  refine (h1.self_of_nhds.2 _ k).trans ?_
  rw [VectorField.lieBracket, map_sub, Pi.sub_apply]
  have h3 := congrFun (h2 j (F i p)) k
  have h4 := congrFun (h2 i (F j p)) k
  simp only [Pi.add_apply, Pi.zero_apply] at h3 h4
  linarith

/-- A symmetric form that is bounded on the diagonal. -/
private theorem abs_dotProduct_add_le {L S : E →L[ℝ] (Fin 3 → ℝ)} (hL : Function.Injective L)
    {K : ℝ} (h : ∀ W, |2 * (L W ⬝ᵥ S W)| ≤ K * (L W ⬝ᵥ L W)) (A B : E) :
    |L A ⬝ᵥ S B + L B ⬝ᵥ S A| ≤ K * √(L A ⬝ᵥ L A) * √(L B ⬝ᵥ L B) := by
  have h0 (A : E) : 0 ≤ L A ⬝ᵥ L A := dotProduct_self_star_nonneg _
  have h1 {A : E} (hA : √(L A ⬝ᵥ L A) = 0) : A = 0 := by
    rw [Real.sqrt_eq_zero (h0 A), dotProduct_self_eq_zero] at hA
    exact hL (hA.trans (map_zero L).symm)
  rcases eq_or_ne (√(L A ⬝ᵥ L A)) 0 with hA | hA
  · simp [h1 hA]
  rcases eq_or_ne (√(L B ⬝ᵥ L B)) 0 with hB | hB
  · simp [h1 hB]
  set x := √(L A ⬝ᵥ L A) with hx
  set y := √(L B ⬝ᵥ L B) with hy
  have hx2 : L A ⬝ᵥ L A = x ^ 2 := (Real.sq_sqrt (h0 A)).symm
  have hy2 : L B ⬝ᵥ L B = y ^ 2 := (Real.sq_sqrt (h0 B)).symm
  have hx0 : 0 < x := (Real.sqrt_nonneg _).lt_of_ne' hA
  have hy0 : 0 < y := (Real.sqrt_nonneg _).lt_of_ne' hB
  have h2 := abs_le.1 (h (y • A + x • B))
  have h3 := abs_le.1 (h (y • A - x • B))
  simp only [map_add, map_sub, map_smul, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx2, hy2,
    dotProduct_comm (L B) (L A)] at h2 h3
  have h4 : 0 < x * y := mul_pos hx0 hy0
  refine abs_le.2 ⟨?_, ?_⟩
  · refine le_of_mul_le_mul_left (a := 4 * (x * y)) ?_ (by positivity)
    linear_combination h2.1 + h3.2
  · refine le_of_mul_le_mul_left (a := 4 * (x * y)) ?_ (by positivity)
    linear_combination h2.2 + h3.1

/-- **The covariant derivatives** of a field are bounded by those of its components in coordinates,
and by the derivatives of the metric, in the lengths of the metric. -/
theorem norm_fieldDeriv_le (hn : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ n p)
    (hn' : (mfderiv 𝓘(ℝ, E) (𝓡 3) n p).IsInvertible) {v : Y → Fin 3 → ℝ} {V : E → E}
    (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) v (n p)) (hV : DifferentiableAt ℝ V p)
    (hvV : ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) (𝓡 3) n q (V q) = ∑ i, v (n q) i • e i (n q))
    {G : E → E → ℝ} (hG : ∀ᶠ q in 𝓝 p, ∀ X,
      (let c i := he.coeff i (n q) (mfderiv 𝓘(ℝ, E) (𝓡 3) n q X); c ⬝ᵥ c) = G q X)
    {C C' : ℝ} (hC : ∀ X W, |fderiv ℝ (fun q => G q W) p X| ≤ C * √(G p X) * G p W)
    (hC' : ∀ X, √(G p (fderiv ℝ V p X)) ≤ C' * √(G p X)) (i : Fin 3) :
    ‖imQ (fieldDeriv he v (n p) i)‖ ≤ C' + 3 / 2 * C * √(G p (V p)) := by
  obtain ⟨F, c, hc, hci, hFn, hcF, hs⟩ := exists_components (he := he) hn hn'
  have hcG : ∀ᶠ q in 𝓝 p, ∀ X, c q X ⬝ᵥ c q X = G q X := by
    filter_upwards [hG, hcF] with q hq hq' X
    exact (congrArg (fun a => a ⬝ᵥ a) (funext (hq'.2 X))).symm.trans (hq X)
  have hcV : ∀ᶠ q in 𝓝 p, c q (V q) = v (n q) := by
    filter_upwards [hvV, hcF] with q hq hq'
    refine funext fun k => (hq'.2 _ k).symm.trans ((congrArg (he.coeff k (n q)) hq).trans ?_)
    exact he.coeff_sum_smul (Set.mem_univ _) _ k
  have hG0 := hcG.self_of_nhds
  have h1 (X A B : E) : |c p A ⬝ᵥ fderiv ℝ c p X B + c p B ⬝ᵥ fderiv ℝ c p X A| ≤
      C * √(G p X) * √(G p A) * √(G p B) := by
    rw [← hG0 A, ← hG0 B]
    refine abs_dotProduct_add_le hci (fun W => ?_) A B
    rw [hG0 W]
    refine le_trans (le_of_eq ?_) (hC X W)
    have h4 : (fun q => G q W) =ᶠ[𝓝 p] fun q => c q W ⬝ᵥ c q W := hcG.mono fun q hq => (hq W).symm
    have h5 : HasFDerivAt (fun q => c q W) ((fderiv ℝ c p).flip W) p := by
      simpa using hc.hasFDerivAt.clm_apply (hasFDerivAt_const W p)
    have h6 := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
      (hasFDerivAt_pi'.1 h5 k).fun_mul (hasFDerivAt_pi'.1 h5 k)
    rw [h4.fderiv_eq]
    refine congrArg abs ((congrArg (fun A : E →L[ℝ] ℝ => A X) h6.fderiv).trans ?_).symm
    simp [dotProduct, Finset.mul_sum, two_mul]
  have h2 : frameDeriv e i v (n p) = fderiv ℝ c p (F i p) (V p) + c p (fderiv ℝ V p (F i p)) := by
    have h4 := mfderiv_comp p hv (hn.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h4
    have h5 : (fun q => c q (V q)) =ᶠ[𝓝 p] v ∘ n := hcV
    rw [← h5.fderiv_eq, fderiv_clm_apply hc hV] at h4
    unfold frameDeriv
    rw [← hFn i]
    refine (congrArg (fun A : E →L[ℝ] (Fin 3 → ℝ) => A (F i p)) h4).symm.trans ?_
    simp [add_comm]
  have h3 (b : Fin 3 → ℝ) : fieldDeriv he v (n p) i ⬝ᵥ b ≤
      (C' + 3 / 2 * C * √(G p (V p))) * √(b ⬝ᵥ b) := by
    obtain ⟨hcF0, -⟩ := hcF.self_of_nhds
    let B := ∑ k, b k • F k p
    have hB : c p B = b := by
      simp [B, hcF0, funext_iff, Pi.single_apply]
    have hVF : V p = ∑ j, v (n p) j • F j p := hci <| by
      simp [hcF0, hcV.self_of_nhds, funext_iff, Pi.single_apply]
    have hF1 : √(G p (F i p)) = 1 := by
      simp [← hG0, hcF0]
    have h4 := (le_abs_self _).trans (h1 (F i p) (V p) B)
    have h5 := (le_abs_self _).trans (h1 (V p) (F i p) B)
    have h6 := (neg_le_abs _).trans (h1 B (F i p) (V p))
    have h7 : c p (fderiv ℝ V p (F i p)) ⬝ᵥ b ≤ C' * √(b ⬝ᵥ b) := by
      have h8 := hC' (F i p)
      rw [hF1, mul_one, ← hG0] at h8
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg _))
      simpa only [dotProduct, ← sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (c p (fderiv ℝ V p (F i p))) b
    have h9 : √(G p B) = √(b ⬝ᵥ b) := by rw [← hG0, hB]
    have h10 : fieldDeriv he v (n p) i ⬝ᵥ b = c p (fderiv ℝ V p (F i p)) ⬝ᵥ b + 1 / 2 *
        ((c p (V p) ⬝ᵥ fderiv ℝ c p (F i p) B + c p B ⬝ᵥ fderiv ℝ c p (F i p) (V p)) +
          (c p (F i p) ⬝ᵥ fderiv ℝ c p (V p) B + c p B ⬝ᵥ fderiv ℝ c p (V p) (F i p)) +
          -(c p (F i p) ⬝ᵥ fderiv ℝ c p B (V p) + c p (V p) ⬝ᵥ fderiv ℝ c p B (F i p))) := by
      rw [hB, hcF0, hcV.self_of_nhds, fieldDeriv, h2]
      simp only [hVF, B, frameLeviCivitaCoeff, hs, dotProduct, Fin.sum_univ_three, Pi.add_apply]
      fin_cases i <;> simp <;> ring
    rw [h10]
    rw [hF1, h9] at h4 h5 h6
    linarith
  have h4 := h3 (fieldDeriv he v (n p) i)
  have h5 : fieldDeriv he v (n p) i ⬝ᵥ fieldDeriv he v (n p) i =
      ‖imQ (fieldDeriv he v (n p) i)‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [h5, Real.sqrt_sq (norm_nonneg _), sq] at h4
  rcases (norm_nonneg (imQ (fieldDeriv he v (n p) i))).eq_or_lt with h6 | h6
  · have h7 : G p (F i p) = 1 := by
      rw [← hG0, hcF.self_of_nhds.1]
      simp
    have h8 := (abs_nonneg _).trans (hC (F i p) (F i p))
    have h9 := (Real.sqrt_nonneg _).trans (hC' (F i p))
    rw [h7, Real.sqrt_one, mul_one] at h9
    rw [h7, Real.sqrt_one, mul_one, mul_one] at h8
    rw [← h6]
    positivity
  · exact le_of_mul_le_mul_right h4 h6

end SeibergWitten.VortexSurface
