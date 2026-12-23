/-
The square of a Dirac operator on quaternion valued functions of a framed three-manifold.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# The square of a Dirac operator in a frame

On a three-manifold with a frame `e` let `f` be a quaternion valued function, let `S i` and `P i`
be quaternion valued functions, the second imaginary, and put
`W i = e i f + (1/2) S i * f + f * P i`.  Then `|∑ i, εᵢ * W i|² - ∑ i, |W i|²` is, up to
divergences, the pairing of `f` with `ε * f * G`, where `G` is the curvature of `P`, plus a term
which is bilinear in `f` and `(f, W)` with coefficients given by the frame and by `S`.

## Main definitions and results

* `SeibergWitten.cliffordCLM k`: the bilinear form `(X, Y) ↦ ⟪X, εₖ * Y⟫`.
* `SeibergWitten.covariantJet`: the derivatives `W`.
* `SeibergWitten.rightCurvature`: the curvature `G` of `P`.
* `SeibergWitten.squareRemainder`: the bilinear remainder.
* `SeibergWitten.integral_mul_norm_sq_dirac_eq`: the identity against a function of compact
  support, on any manifold.
* `SeibergWitten.integral_norm_sq_dirac_eq`: the integrated identity.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

/-! ### Algebra -/

/-- The bilinear form `(X, Y) ↦ ⟪X, εₖ * Y⟫` on the quaternions, `εₖ` the `k`-th imaginary
unit. -/
def cliffordCLM (k : Fin 3) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ :=
  ((innerSL ℝ).flip.comp (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single k 1)))).flip

/-- The form `cliffordCLM` evaluated. -/
theorem cliffordCLM_apply (k : Fin 3) (X Y : ℍ[ℝ]) :
    cliffordCLM k X Y = ⟪X, imQ (Pi.single k 1) * Y⟫ := rfl

/-- Right multiplication by an imaginary quaternion is skew for `cliffordCLM`. -/
theorem cliffordCLM_mul_right (k : Fin 3) (X Y : ℍ[ℝ]) {P : ℍ[ℝ]} (hP : P.re = 0) :
    cliffordCLM k (X * P) Y = -cliffordCLM k X (Y * P) := by
  simp only [cliffordCLM_apply, Quaternion.inner_def]
  fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, hP] <;> ring

/-- Left multiplication moves to the other argument of the scalar product by conjugation. -/
theorem cliffordCLM_mul_left (k : Fin 3) (S X Y : ℍ[ℝ]) :
    cliffordCLM k (S * X) Y = ⟪X, star S * (imQ (Pi.single k 1) * Y)⟫ := by
  simp only [cliffordCLM_apply, Quaternion.inner_def]
  fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The square of a Clifford contraction. -/
theorem norm_sq_sum_clifford (W : Fin 3 → ℍ[ℝ]) :
    ‖∑ i, clifford (Pi.single i 1) (W i)‖ ^ 2 = (∑ i, ‖W i‖ ^ 2)
      - ∑ k : Fin 3, (cliffordCLM k (W (k + 1)) (W (k + 2))
          - cliffordCLM k (W (k + 2)) (W (k + 1))) := by
  have h : ∀ q : ℍ[ℝ], ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := fun q => by
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [h, clifford, cliffordCLM_apply, Quaternion.inner_def, Fin.sum_univ_three, zero_add,
    e11, e12, e21, e22]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The derivatives `df i + (1/2) S i * f + f * P i` of `f` for the connection `(S, P)`. -/
def covariantJet (S P : Fin 3 → ℍ[ℝ]) (f : ℍ[ℝ]) (df : Fin 3 → ℍ[ℝ]) (i : Fin 3) : ℍ[ℝ] :=
  df i + (1 / 2 : ℝ) • (S i * f) + f * P i

/-- The `k`-th component of the curvature of the connection `P` acting on the right: for
`(i, j) = (k + 1, k + 2)` it is `dP i j - dP j i - ∑ c i j m P m + P j P i - P i P j`. -/
def rightCurvature (c : Fin 3 → Fin 3 → Fin 3 → ℝ) (P : Fin 3 → ℍ[ℝ])
    (dP : Fin 3 → Fin 3 → ℍ[ℝ]) (k : Fin 3) : ℍ[ℝ] :=
  dP (k + 1) (k + 2) - dP (k + 2) (k + 1) - (∑ m, c (k + 1) (k + 2) m • P m)
    + (P (k + 2) * P (k + 1) - P (k + 1) * P (k + 2))

/-- The `k`-th component of the curvature of the connection `(1/2) S` acting on the left. -/
def leftCurvature (c : Fin 3 → Fin 3 → Fin 3 → ℝ) (S : Fin 3 → ℍ[ℝ])
    (dS : Fin 3 → Fin 3 → ℍ[ℝ]) (k : Fin 3) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • (dS (k + 1) (k + 2) - dS (k + 2) (k + 1) - ∑ m, c (k + 1) (k + 2) m • S m)
    + (1 / 4 : ℝ) • (S (k + 1) * S (k + 2) - S (k + 2) * S (k + 1))

/-- The remainder of the square of the Dirac operator at a point, as a linear map of the pair
`(f, W)`, to be paired with `f`; `c` are the structure functions, `δ` the divergences. -/
def squareRemainder (c : Fin 3 → Fin 3 → Fin 3 → ℝ) (δ : Fin 3 → ℝ) (S : Fin 3 → ℍ[ℝ])
    (dS : Fin 3 → Fin 3 → ℍ[ℝ]) (k : Fin 3) :
    (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) →L[ℝ] ℍ[ℝ] :=
  let ε := imQ (Pi.single k 1)
  let π : Fin 3 → (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) →L[ℝ] ℍ[ℝ] := fun m =>
    (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℍ[ℝ]) m).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ]))
  let L : ℍ[ℝ] → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ]
  (∑ m, c (k + 1) (k + 2) m • (L ε).comp (π m))
    + (1 / 2 : ℝ) • ((L (star (S (k + 2)) * ε + ε * S (k + 2))).comp (π (k + 1))
      - (L (star (S (k + 1)) * ε + ε * S (k + 1))).comp (π (k + 2)))
    + (L (ε * leftCurvature c S dS k)).comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ]))
    + (δ (k + 1) • (L ε).comp (π (k + 2)) - δ (k + 2) • (L ε).comp (π (k + 1)))

/-- The remainder in terms of the form `cliffordCLM`. -/
theorem inner_squareRemainder (c : Fin 3 → Fin 3 → Fin 3 → ℝ) (δ : Fin 3 → ℝ)
    (S : Fin 3 → ℍ[ℝ]) (dS : Fin 3 → Fin 3 → ℍ[ℝ]) (k : Fin 3) (f : ℍ[ℝ])
    (W : Fin 3 → ℍ[ℝ]) :
    ⟪f, squareRemainder c δ S dS k (f, W)⟫ =
      cliffordCLM k f (∑ m, c (k + 1) (k + 2) m • W m)
        + (1 / 2) * (cliffordCLM k (S (k + 2) * f) (W (k + 1))
            + cliffordCLM k f (S (k + 2) * W (k + 1))
            - cliffordCLM k (S (k + 1) * f) (W (k + 2))
            - cliffordCLM k f (S (k + 1) * W (k + 2)))
        + cliffordCLM k f (leftCurvature c S dS k * f)
        + (δ (k + 1) * cliffordCLM k f (W (k + 2)) - δ (k + 2) * cliffordCLM k f (W (k + 1))) := by
  simp only [squareRemainder, cliffordCLM_mul_left]
  simp only [cliffordCLM_apply, add_apply, sub_apply,
    smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, Finset.mul_sum, mul_smul_comm,
    inner_add_right, inner_sub_right, inner_smul_right, inner_sum, add_mul, mul_assoc]
  ring

/-- **The pointwise identity.**  The skew derivative of the form `⟪f, εₖ * W⟫` is the skew
square of `W` plus the remainder and the curvature, when `ddf` has the commutators of the frame
and `P` is imaginary. -/
theorem skew_derivative_covariantJet (c : Fin 3 → Fin 3 → Fin 3 → ℝ) (δ : Fin 3 → ℝ)
    (S P : Fin 3 → ℍ[ℝ]) (dS dP : Fin 3 → Fin 3 → ℍ[ℝ]) (f : ℍ[ℝ]) (df : Fin 3 → ℍ[ℝ])
    (ddf : Fin 3 → Fin 3 → ℍ[ℝ]) (hP : ∀ i, (P i).re = 0) (k : Fin 3)
    (hddf : ddf (k + 1) (k + 2) - ddf (k + 2) (k + 1) = ∑ m, c (k + 1) (k + 2) m • df m) :
    (cliffordCLM k (df (k + 1)) (covariantJet S P f df (k + 2))
        + cliffordCLM k f (ddf (k + 1) (k + 2)
          + (1 / 2 : ℝ) • (dS (k + 1) (k + 2) * f + S (k + 2) * df (k + 1))
          + (df (k + 1) * P (k + 2) + f * dP (k + 1) (k + 2)))
        + δ (k + 1) * cliffordCLM k f (covariantJet S P f df (k + 2)))
      - (cliffordCLM k (df (k + 2)) (covariantJet S P f df (k + 1))
        + cliffordCLM k f (ddf (k + 2) (k + 1)
          + (1 / 2 : ℝ) • (dS (k + 2) (k + 1) * f + S (k + 1) * df (k + 2))
          + (df (k + 2) * P (k + 1) + f * dP (k + 2) (k + 1)))
        + δ (k + 2) * cliffordCLM k f (covariantJet S P f df (k + 1))) =
      (cliffordCLM k (covariantJet S P f df (k + 1)) (covariantJet S P f df (k + 2))
          - cliffordCLM k (covariantJet S P f df (k + 2)) (covariantJet S P f df (k + 1)))
        + ⟪f, squareRemainder c δ S dS k (f, covariantJet S P f df)⟫
        + cliffordCLM k f (f * rightCurvature c P dP k) := by
  rw [inner_squareRemainder]
  have hW : ∀ i, df i = covariantJet S P f df i - (1 / 2 : ℝ) • (S i * f) - f * P i := fun i => by
    simp only [covariantJet]
    abel
  have hd : ddf (k + 1) (k + 2) = ddf (k + 2) (k + 1) + ∑ m, c (k + 1) (k + 2) m • df m := by
    rw [← hddf]
    abel
  rw [hd]
  generalize hV : covariantJet S P f df = V at hW ⊢
  simp only [hW]
  simp only [leftCurvature, rightCurvature, map_add, map_sub, map_smul, map_sum, smul_sub,
    smul_add, mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_sub_distrib, smul_smul, mul_assoc, sub_apply, smul_apply, cliffordCLM_mul_right k _ _ (hP _),
    smul_eq_mul]
  simp only [Fin.sum_univ_three]
  ring

/-! ### Integration -/

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

variable (S P : Fin 3 → M → ℍ[ℝ]) (f : M → ℍ[ℝ])

/-- The field of derivatives of `f` for the connection `(S, P)`. -/
def covariantField (e : Fin 3 → (x : M) → TangentSpace I x) (x : M) : Fin 3 → ℍ[ℝ] :=
  covariantJet (fun i => S i x) (fun i => P i x) (f x) (fun i => frameDeriv e i f x)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [IsManifold I ∞ M] in
/-- The derivatives of the covariant field. -/
theorem frameDeriv_covariantField (hS : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (S i))
    (hP : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (P i)) (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hdf : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e i f)) (i j : Fin 3) (x : M) :
    frameDeriv e i (fun y => covariantField S P f e y j) x =
      frameDeriv e i (frameDeriv e j f) x
        + (1 / 2 : ℝ) • (frameDeriv e i (S j) x * f x + S j x * frameDeriv e i f x)
        + (frameDeriv e i f x * P j x + f x * frameDeriv e i (P j) x) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hm : ∀ {F : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ F → MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) F x :=
    fun hF => hF.mdifferentiableAt h0
  set L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ] with hLdef
  have hSf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => S j y * f y) x :=
    ((hm (hS j)).hasMFDerivAt.mul' (hm hf).hasMFDerivAt).mdifferentiableAt
  have hL : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => L (S j y * f y)) x :=
    L.contMDiff.mdifferentiableAt h0 |>.comp x hSf
  have hfP : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => f y * P j y) x :=
    ((hm hf).hasMFDerivAt.mul' (hm (hP j)).hasMFDerivAt).mdifferentiableAt
  have h1 := frameDeriv_fun_add e i ((hm (hdf j)).add hL) hfP
  have h2 := frameDeriv_fun_add e i (hm (hdf j)) hL
  have h3 := frameDeriv_clm_apply e i L hSf
  simp only [covariantField, covariantJet] at h1 h2 h3 ⊢
  have h4 := frameDeriv_fun_mul e i (hm hf) (hm (hP j))
  have h5 := frameDeriv_fun_mul e i (hm (hS j)) (hm hf)
  have e1 : (fun y => frameDeriv e j f y + (1 / 2 : ℝ) • (S j y * f y) + f y * P j y) =
      fun y => frameDeriv e j f y + L (S j y * f y) + f y * P j y := by
    simp [hLdef]
  rw [e1]
  refine h1.trans ?_
  rw [h4]
  refine (congrArg₂ (· + ·) (h2.trans (congrArg₂ (· + ·) rfl (h3.trans (congrArg L h5)))) rfl).trans
    ?_
  simp only [hLdef, smul_apply, ContinuousLinearMap.id_apply]
  rw [smul_add, smul_add]
  abel

/-- **The square of a Dirac operator against a function of compact support.**  For smooth `f`,
`S`, imaginary `P` and a smooth function `χ` of compact support, the integral of `χ` times
`|∑ εᵢ * W i|² - ∑ |W i|² - ∑ₖ (⟪f, Rₖ (f, W)⟫ + ⟪f, εₖ * f * Gₖ⟫)` only involves the
differential of `χ`. -/
theorem integral_mul_norm_sq_dirac_eq [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (hS : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (S i))
    (hP : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (P i)) (hP0 : ∀ i x, (P i x).re = 0)
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hχc : HasCompactSupport χ) :
    ∫ x, χ x * (‖∑ i, clifford (Pi.single i 1) (covariantField S P f e x i)‖ ^ 2
      - (∑ i, ‖covariantField S P f e x i‖ ^ 2)
      - ∑ k, (⟪f x, squareRemainder (fun i j m => structureFunction he i j m x)
            (fun i => frameDivergence he i x) (fun i => S i x)
            (fun i j => frameDeriv e i (S j) x) k (f x, covariantField S P f e x)⟫
          + cliffordCLM k (f x) (f x * rightCurvature (fun i j m => structureFunction he i j m x)
            (fun i => P i x) (fun i j => frameDeriv e i (P j) x) k))) ∂frameVolume e =
      ∫ x, ∑ k : Fin 3,
        (frameDeriv e (k + 1) χ x * cliffordCLM k (f x) (covariantField S P f e x (k + 2))
          - frameDeriv e (k + 2) χ x * cliffordCLM k (f x) (covariantField S P f e x (k + 1)))
        ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiff_totalSpace_of_isLocalFrameOn he i
  have hdf : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e i f) := fun i =>
    contMDiff_frameDeriv (hei i) hf
  have hmul : ∀ {a b : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ a → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ b →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => a x * b x := fun ha hb =>
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) ha hb
  set W := covariantField S P f e
  have hW : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => W x j := fun j =>
    ((hdf j).add (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      (hmul (hS j) hf))).add (hmul hf (hP j))
  set h : Fin 3 → Fin 3 → M → ℝ := fun k j x => cliffordCLM k (f x) (W x j) with hh
  have hhs : ∀ k j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (h k j) := fun k j =>
    contMDiff_bilin (cliffordCLM k) hf (hW j)
  set g : Fin 3 → Fin 3 → M → ℝ := fun k j x => χ x * h k j x with hg
  have hgs : ∀ k j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (g k j) := fun k j => hχ.mul (hhs k j)
  have hgc : ∀ k j, HasCompactSupport (g k j) := fun k j => hχc.mul_right
  have hdiv : ∀ i k j, Integrable
      (fun x => frameDeriv e i (g k j) x + frameDivergence he i x * g k j x) (frameVolume e) ∧
      ∫ x, frameDeriv e i (g k j) x + frameDivergence he i x * g k j x ∂frameVolume e = 0 :=
    fun i k j => ⟨Continuous.integrable_of_hasCompactSupport
      (((contMDiff_frameDeriv (hei i) (hgs k j)).continuous).add
        ((continuous_frameDivergence he i).mul (hgs k j).continuous))
      (HasCompactSupport.intro (hgc k j) fun x hx => by
        simp [frameDeriv_eq_zero_of_notMem_tsupport e i hx, image_eq_zero_of_notMem_tsupport hx]),
      integral_frameDeriv_add_frameDivergence_smul he i ((hgs k j).of_le (by simp)) (hgc k j)⟩
  have hpt : ∀ x, ‖∑ i, clifford (Pi.single i 1) (W x i)‖ ^ 2 - (∑ i, ‖W x i‖ ^ 2)
      - ∑ k, (⟪f x, squareRemainder (fun i j m => structureFunction he i j m x)
            (fun i => frameDivergence he i x) (fun i => S i x)
            (fun i j => frameDeriv e i (S j) x) k (f x, W x)⟫
          + cliffordCLM k (f x) (f x * rightCurvature (fun i j m => structureFunction he i j m x)
            (fun i => P i x) (fun i j => frameDeriv e i (P j) x) k)) =
      -∑ k : Fin 3,
        ((frameDeriv e (k + 1) (h k (k + 2)) x + frameDivergence he (k + 1) x * h k (k + 2) x)
        - (frameDeriv e (k + 2) (h k (k + 1)) x
            + frameDivergence he (k + 2) x * h k (k + 1) x)) := by
    intro x
    have hd : ∀ i j k, frameDeriv e i (h k j) x =
        cliffordCLM k (frameDeriv e i f x) (W x j)
          + cliffordCLM k (f x) (frameDeriv e i (fun y => W y j) x) := fun i j k =>
      frameDeriv_fun_bilin e i (cliffordCLM k) (hf.mdifferentiableAt h0)
        ((hW j).mdifferentiableAt h0)
    rw [norm_sq_sum_clifford]
    simp only [hd]
    simp only [hh, W, frameDeriv_covariantField S P f hS hP hf hdf]
    rw [sub_sub_cancel_left, ← neg_add', ← Finset.sum_add_distrib, neg_inj]
    refine Finset.sum_congr rfl fun k _ => ?_
    have key := skew_derivative_covariantJet (fun i j m => structureFunction he i j m x)
      (fun i => frameDivergence he i x) (fun i => S i x) (fun i => P i x)
      (fun i j => frameDeriv e i (S j) x) (fun i j => frameDeriv e i (P j) x) (f x)
      (fun i => frameDeriv e i f x) (fun i j => frameDeriv e i (frameDeriv e j f) x)
      (fun i => hP0 i x) k (frameDeriv_frameDeriv_sub he (k + 1) (k + 2) hf x)
    exact ((key.trans (add_assoc _ _ _)).symm).trans (by rfl)
  have hq : ∀ i k j, Integrable (fun x => frameDeriv e i χ x * h k j x) (frameVolume e) :=
    fun i k j => Continuous.integrable_of_hasCompactSupport
      ((contMDiff_frameDeriv (hei i) hχ).continuous.mul (hhs k j).continuous)
      (HasCompactSupport.intro hχc fun x hx => by
        simp [frameDeriv_eq_zero_of_notMem_tsupport e i hx])
  have hpw : ∀ x, χ x * (‖∑ i, clifford (Pi.single i 1) (covariantField S P f e x i)‖ ^ 2
      - (∑ i, ‖covariantField S P f e x i‖ ^ 2)
      - ∑ k, (⟪f x, squareRemainder (fun i j m => structureFunction he i j m x)
            (fun i => frameDivergence he i x) (fun i => S i x)
            (fun i j => frameDeriv e i (S j) x) k (f x, covariantField S P f e x)⟫
          + cliffordCLM k (f x) (f x * rightCurvature (fun i j m => structureFunction he i j m x)
            (fun i => P i x) (fun i j => frameDeriv e i (P j) x) k))) =
      (∑ k : Fin 3, (frameDeriv e (k + 1) χ x * h k (k + 2) x
          - frameDeriv e (k + 2) χ x * h k (k + 1) x))
        - ∑ k : Fin 3,
          ((frameDeriv e (k + 1) (g k (k + 2)) x + frameDivergence he (k + 1) x * g k (k + 2) x)
          - (frameDeriv e (k + 2) (g k (k + 1)) x
              + frameDivergence he (k + 2) x * g k (k + 1) x)) := by
    intro x
    have hd : ∀ i j k, frameDeriv e i (g k j) x =
        frameDeriv e i χ x * h k j x + χ x * frameDeriv e i (h k j) x := fun i j k => by
      rw [hg]
      exact frameDeriv_fun_bilin e i (ContinuousLinearMap.mul ℝ ℝ) (hχ.mdifferentiableAt h0)
        ((hhs k j).mdifferentiableAt h0)
    rw [hpt x]
    simp only [hd, Fin.sum_univ_three]
    simp only [hg]
    ring
  have hk : ∀ k : Fin 3, Integrable (fun x =>
      (frameDeriv e (k + 1) (g k (k + 2)) x + frameDivergence he (k + 1) x * g k (k + 2) x)
        - (frameDeriv e (k + 2) (g k (k + 1)) x + frameDivergence he (k + 2) x * g k (k + 1) x))
      (frameVolume e) := fun k => (hdiv _ _ _).1.sub (hdiv _ _ _).1
  have hl : ∀ k : Fin 3, Integrable (fun x => frameDeriv e (k + 1) χ x * h k (k + 2) x
      - frameDeriv e (k + 2) χ x * h k (k + 1) x) (frameVolume e) := fun k =>
    (hq _ _ _).sub (hq _ _ _)
  rw [integral_congr_ae (ae_of_all _ hpw),
    integral_sub (integrable_finsetSum _ fun k _ => hl k) (integrable_finsetSum _ fun k _ => hk k),
    integral_finsetSum Finset.univ (f := fun (k : Fin 3) x =>
      (frameDeriv e (k + 1) (g k (k + 2)) x + frameDivergence he (k + 1) x * g k (k + 2) x)
        - (frameDeriv e (k + 2) (g k (k + 1)) x + frameDivergence he (k + 2) x * g k (k + 1) x))
      fun k _ => hk k]
  simp only [integral_sub (hdiv _ _ _).1 (hdiv _ _ _).1, (hdiv _ _ _).2, sub_self,
    Finset.sum_const_zero, sub_zero]
  rfl

/-- **The integrated square of a Dirac operator.**  On a compact three-manifold with a frame,
for smooth `f`, `S` and imaginary `P`, the function
`|∑ εᵢ * W i|² - ∑ |W i|² - ∑ₖ (⟪f, Rₖ (f, W)⟫ + ⟪f, εₖ * f * Gₖ⟫)` has integral zero. -/
theorem integral_norm_sq_dirac_eq [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (hS : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (S i))
    (hP : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (P i)) (hP0 : ∀ i x, (P i x).re = 0)
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    ∫ x, (‖∑ i, clifford (Pi.single i 1) (covariantField S P f e x i)‖ ^ 2
      - (∑ i, ‖covariantField S P f e x i‖ ^ 2)
      - ∑ k, (⟪f x, squareRemainder (fun i j m => structureFunction he i j m x)
            (fun i => frameDivergence he i x) (fun i => S i x)
            (fun i j => frameDeriv e i (S j) x) k (f x, covariantField S P f e x)⟫
          + cliffordCLM k (f x) (f x * rightCurvature (fun i j m => structureFunction he i j m x)
            (fun i => P i x) (fun i j => frameDeriv e i (P j) x) k))) ∂frameVolume e = 0 := by
  have hc : ∀ (i : Fin 3) (x : M), frameDeriv e i (fun _ => (1 : ℝ)) x = 0 := fun i x => by
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  simpa [hc] using integral_mul_norm_sq_dirac_eq S P f he hS hP hP0 hf
    (contMDiff_const (c := (1 : ℝ))) (HasCompactSupport.of_compactSpace _)

end Integral

end SeibergWitten
