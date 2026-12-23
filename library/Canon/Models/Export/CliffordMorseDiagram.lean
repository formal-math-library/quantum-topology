/-
The standard diagram of genus one of the three-sphere as the diagram of a gradient-like flow.
-/
import Canon.Export.Invariant.FlowDiagram
import Canon.Models.Export.CliffordMorseFunction
import Canon.Models.FloerAnalysis.CliffordGradientCurves

/-!
# The Clifford torus as the diagram of a gradient-like flow

In the coordinates about each zero of the field, the first two halved and the third quartered,
the field is still linear and the height `morseHeight` is a quadratic form.  So the two solid
tori of the three-sphere with a lower and an upper circle of the torus are the diagram of that
flow.

## Main results

* `Export.CliffordMorse.isDiagramOfFlow`: the example of genus one.
-/

open scoped Manifold ContDiff Topology
open Set Metric Real Filter Manifold
open FloerAnalysis (SphereVectorField.field)
open FloerAnalysis.CliffordGradient hiding height contDiff_height height_pos height_neg
  height_eq_zero height_increases isCompatibleField

noncomputable section

namespace Export.CliffordMorse

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The factors of the three coordinates. -/
def scale : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 4]

/-- No factor is zero. -/
theorem scale_ne_zero (i : Fin 3) : scale i ≠ 0 := by fin_cases i <;> simp [scale]

/-- The part of the domain of the coordinates about `(s, 0, 0, 0)` where the cosine is within
`2/3` of `s`. -/
def morseDomain (s : ℝ) : Set E4 :=
  {x | 3 / 4 < normFst x ∧ √(normFst x) < 3 * (s * x 0)}

/-- The domain is open. -/
theorem isOpen_morseDomain (s : ℝ) : IsOpen (morseDomain s) := by
  have := contDiff_normFst.continuous
  exact (isOpen_lt continuous_const this).inter
    (isOpen_lt (continuous_sqrt.comp this) (by fun_prop))

variable {s : ℝ}

/-- The domain lies in that of the coordinates. -/
theorem morseDomain_subset : morseDomain s ⊆ axisDomain s := fun x hx =>
  ⟨hx.1, by
    have := sqrt_nonneg (normFst x)
    linarith [hx.2]⟩

/-- The height about `(s, 0, 0, 0)` is a quadratic form in the coordinates. -/
theorem morseHeight_eq (hs : s = 1 ∨ s = -1) {x : E4} (hx : x ∈ morseDomain s)
    (hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) :
    morseHeight x = 5 / 2 + s / 2 - (axisCoord s x 0 ^ 2 + axisCoord s x 1 ^ 2) / 4 -
      s * axisCoord s x 2 ^ 2 / 16 := by
  obtain ⟨hP, hc⟩ := hx
  have hP0 : (0 : ℝ) < normFst x := lt_trans (by norm_num) hP
  have hR : 0 < √(normFst x) := sqrt_pos.2 hP0
  have hQ : normSnd x ≤ 11 / 20 := by
    have : normFst x + normSnd x = 1 := by rw [normFst, normSnd]; linarith
    linarith
  have hPQ : normFst x + normSnd x = 1 := by rw [normFst, normSnd]; linarith
  have hsq : √(normFst x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := sq_sqrt hP0.le
  rw [morseHeight, capTerm_eq_zero hQ, capTerm, cutoff_eq_one hP.le, sub_zero, one_mul]
  have h01 : axisCoord s x 0 ^ 2 + axisCoord s x 1 ^ 2 = normSnd x / normFst x := by
    simp only [axisCoord, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, sq_sqrt hP0.le,
      normSnd, add_div]
  rw [h01]
  rcases hs with rfl | rfl
  · have hturn : 1 / 3 ≤ x 0 / √(normFst x) := by rw [le_div_iff₀ hR]; linarith
    have hd : √(normFst x) + x 0 ≠ 0 := by linarith
    rw [turnProfile_eq_near hturn, nearPiece]
    have hu : axisCoord 1 x 2 ^ 2 = 4 * (√(normFst x) - x 0) / (√(normFst x) + x 0) := by
      simp only [axisCoord, Matrix.cons_val, one_mul]
      field_simp
      linear_combination (-4) * hsq
    rw [hu]
    field_simp
    ring
  · have hturn : x 0 / √(normFst x) ≤ -1 / 3 := by rw [div_le_iff₀ hR]; linarith
    have hd : √(normFst x) - x 0 ≠ 0 := by linarith
    rw [turnProfile_eq_far hturn, farPiece]
    have hu : axisCoord (-1) x 2 ^ 2 = 4 * (√(normFst x) + x 0) / (√(normFst x) - x 0) := by
      simp only [axisCoord, Matrix.cons_val, neg_one_mul, ← sub_eq_add_neg]
      field_simp
      linear_combination (-4) * hsq
    rw [hu]
    field_simp
    ring

/-- The inverse of the coordinates maps to the domain. -/
theorem mem_morseDomain_axisInv (hs : s * s = 1) {z : E3} (hz : z 0 ^ 2 + z 1 ^ 2 < 1 / 3)
    (hu : z 2 ^ 2 < 2) : axisInv s z ∈ morseDomain s := by
  refine ⟨(mem_axisDomain_axisInv hs hz).1, ?_⟩
  have h0 : (4 : ℝ) + z 2 ^ 2 ≠ 0 := by positivity
  have hr : 0 < (√(1 + z 0 ^ 2 + z 1 ^ 2))⁻¹ := by positivity
  have e : s * axisInv s z 0 = (√(1 + z 0 ^ 2 + z 1 ^ 2))⁻¹ * ((4 - z 2 ^ 2) / (4 + z 2 ^ 2)) := by
    simp only [axisInv, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp
    linear_combination (4 - z 2 ^ 2) * hs
  rw [normFst_axisInv hs, sqrt_inv, e]
  have : 1 / 3 < (4 - z 2 ^ 2) / (4 + z 2 ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  nlinarith

/-- The coordinates of a point of the domain lie in the box. -/
theorem axisCoord_lt (hs : s * s = 1) {x : E4} (hx : x ∈ morseDomain s)
    (hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) :
    axisCoord s x 0 ^ 2 + axisCoord s x 1 ^ 2 < 1 / 3 ∧ axisCoord s x 2 ^ 2 < 2 := by
  have hd := (morseDomain_subset hx).2
  obtain ⟨hP, hc⟩ := hx
  have hP0 : (0 : ℝ) < normFst x := lt_trans (by norm_num) hP
  have hsq : √(normFst x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := sq_sqrt hP0.le
  refine ⟨?_, ?_⟩
  · simp only [axisCoord, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, sq_sqrt hP0.le]
    rw [← add_div, div_lt_iff₀ hP0]
    rw [normFst] at hP ⊢
    linarith
  · simp only [axisCoord, Matrix.cons_val, div_pow]
    rw [div_lt_iff₀ (pow_pos hd 2)]
    have hx0 : (s * x 0) ^ 2 = x 0 ^ 2 := by linear_combination x 0 ^ 2 * hs
    nlinarith [mul_pos hd (show 0 < 3 * (s * x 0) - √(normFst x) by linarith)]

/-- A linear symmetry of the sphere and an order of the coordinates give a Morse zero. -/
theorem hasMorseZero_aux (hs : s * s = 1) {τ μ : ℝ} {p : S3} {k : ℕ} (L : E4 →L[ℝ] E4)
    (hL : ∀ x, L (L x) = x)
    (hLs : ∀ x, L x 0 ^ 2 + L x 1 ^ 2 + L x 2 ^ 2 + L x 3 ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
    (σ : Equiv.Perm (Fin 3)) (hp : L p = !₂[s, 0, 0, 0])
    (hk : ∀ i : Fin 3, (if (i : ℕ) < k then (-1 : ℝ) else 1) =
      (![-τ, -τ, -μ] : Fin 3 → ℝ) (σ i))
    (hW : ∀ q : S3, L q ∈ axisDomain s →
      s * L (V q) 0 = τ * normSnd (L q) * (s * L q 0) + μ * L q 1 ^ 2 / √(normFst (L q)) ∧
      L (V q) 1 = τ * normSnd (L q) * L q 1 - μ * (s * L q 0) * L q 1 / √(normFst (L q)) ∧
      L (V q) 2 = -τ * normFst (L q) * L q 2 ∧ L (V q) 3 = -τ * normFst (L q) * L q 3)
    (hF : ∀ q : S3, L q ∈ morseDomain s → morseHeight q =
      k - τ * (axisCoord s (L q) 0 ^ 2 + axisCoord s (L q) 1 ^ 2) / 4 -
        μ * axisCoord s (L q) 2 ^ 2 / 16) :
    IsDiagramOfFlow.HasMorseZero (fun q : S3 => morseHeight q) (SphereVectorField.field V) p k := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let π₁ : E3 → E3 := fun z => WithLp.toLp 2 fun i => scale (σ i) * z (σ i)
  let π₂ : E3 → E3 := fun z => WithLp.toLp 2 fun i => (scale i)⁻¹ * z (σ.symm i)
  have hπ₁ : ContDiff ℝ ∞ π₁ :=
    contDiff_piLp' 2 fun i => contDiff_const.mul (contDiff_piLp_apply 2)
  have hπ₂ : ContDiff ℝ ∞ π₂ :=
    contDiff_piLp' 2 fun i => contDiff_const.mul (contDiff_piLp_apply 2)
  have h12 : ∀ z, π₁ (π₂ z) = z := fun z => by
    ext i
    simp [π₁, π₂, scale_ne_zero]
  have h21 : ∀ z, π₂ (π₁ z) = z := fun z => by
    ext i
    simp [π₁, π₂, scale_ne_zero]
  have hinv : ∀ z : E3, L (axisInv s z) ∈ sphere (0 : E4) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
    simp only [norm_eq_abs, sq_abs, Fin.sum_univ_four]
    rw [hLs, sum_sq_axisInv hs]
  let e : OpenPartialHomeomorph S3 E3 :=
    { toFun := fun q => π₁ (axisCoord s (L q))
      invFun := fun z => ⟨L (axisInv s (π₂ z)), hinv _⟩
      source := {q | L q ∈ morseDomain s}
      target := {z | π₂ z 0 ^ 2 + π₂ z 1 ^ 2 < 1 / 3 ∧ π₂ z 2 ^ 2 < 2}
      map_source' := fun q hq => by
        show π₂ (π₁ _) 0 ^ 2 + π₂ (π₁ _) 1 ^ 2 < 1 / 3 ∧ π₂ (π₁ _) 2 ^ 2 < 2
        rw [h21]
        exact axisCoord_lt hs hq ((hLs q).trans (Manifold.sum_sq_of_mem_sphere_fin_four q))
      map_target' := fun z hz => by
        show L (L _) ∈ morseDomain s
        rw [hL]
        exact mem_morseDomain_axisInv hs hz.1 hz.2
      left_inv' := fun q hq => Subtype.ext (by
        show L (axisInv s (π₂ (π₁ _))) = _
        rw [h21, axisInv_axisCoord hs (morseDomain_subset hq)
          ((hLs q).trans (Manifold.sum_sq_of_mem_sphere_fin_four q)), hL])
      right_inv' := fun z _ => by
        show π₁ (axisCoord s (L (L _))) = z
        rw [hL, axisCoord_axisInv hs, h12]
      open_source := (isOpen_morseDomain s).preimage (L.continuous.comp continuous_subtype_val)
      open_target := by
        have hc : ∀ i, Continuous fun z => π₂ z i := fun i =>
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).continuous.comp hπ₂.continuous
        exact (isOpen_lt (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
          (isOpen_lt ((hc 2).pow 2) continuous_const)
      continuousOn_toFun := hπ₁.continuous.comp_continuousOn
        (((contDiffOn_axisCoord s).mono morseDomain_subset).continuousOn.comp
          (L.continuous.comp continuous_subtype_val).continuousOn fun q hq => hq)
      continuousOn_invFun := ((L.continuous.comp
        ((contDiff_axisInv s).continuous.comp hπ₂.continuous)).subtype_mk _).continuousOn }
  have hmem : L (p : E4) ∈ morseDomain s := by
    rw [hp]
    refine ⟨?_, ?_⟩ <;> simp [normFst, pow_two, hs]
    norm_num
  refine ⟨e, e.mem_maximalAtlas_of_contMDiffOn ?_ ?_, hmem, ?_, fun q hq => ⟨?_, ?_⟩⟩
  · intro q hq
    exact (((hπ₁.contDiffAt.comp _ ((contDiffOn_axisCoord s).contDiffAt
      ((isOpen_axisDomain s).mem_nhds (morseDomain_subset hq)))).comp _
        L.contDiff.contDiffAt).contMDiffAt.comp q (contMDiff_coe_sphere q)).contMDiffWithinAt
  · exact (((L.contDiff.comp ((contDiff_axisInv s).comp hπ₂)).contMDiff.codRestrict_sphere
      fun z => hinv _)).contMDiffOn
  · show π₁ (axisCoord s (L p)) = 0
    rw [hp]
    ext i
    have : ∀ j : Fin 3, axisCoord s !₂[s, 0, 0, 0] j = 0 := fun j => by
      fin_cases j <;> simp [axisCoord]
    simp [π₁, this (σ i)]
  · show morseHeight q =
      k + ∑ i : Fin 3, (if (i : ℕ) < k then -1 else 1) * π₁ (axisCoord s (L q)) i ^ 2
    rw [hF q hq, Finset.sum_congr rfl fun i _ => by rw [hk i]]
    refine Eq.trans ?_ (congrArg ((k : ℝ) + ·) (Equiv.sum_comp σ
      fun j => (![-τ, -τ, -μ] : Fin 3 → ℝ) j * (scale j * axisCoord s (L q) j) ^ 2)).symm
    simp [Fin.sum_univ_three, scale]
    ring
  · have hd : DifferentiableAt ℝ (fun x => π₁ (axisCoord s (L x))) (q : E4) :=
      ((hπ₁.contDiffAt.comp _ ((contDiffOn_axisCoord s).contDiffAt
        ((isOpen_axisDomain s).mem_nhds (morseDomain_subset hq)))).comp _
          L.contDiff.contDiffAt).differentiableAt (by simp)
    rw [show (e : S3 → E3) = (fun x => π₁ (axisCoord s (L x))) ∘ Subtype.val from rfl,
      FloerAnalysis.SphereVectorField.mfderiv_comp_field inner_V q hd]
    obtain ⟨w0, w1, w2, w3⟩ := hW q (morseDomain_subset hq)
    have hA := ((contDiffOn_axisCoord s).contDiffAt
      ((isOpen_axisDomain s).mem_nhds (morseDomain_subset hq))).differentiableAt (by simp)
    ext i
    have hi : HasFDerivAt (fun x => π₁ (axisCoord s (L x)) i)
        (scale (σ i) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (σ i)).comp
          ((fderiv ℝ (axisCoord s) (L q)).comp L)) (q : E4) := by
      exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) (σ i)).hasFDerivAt.comp _
        (hA.hasFDerivAt.comp _ L.hasFDerivAt)).const_smul (scale (σ i))
    have hh := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp _ hd.hasFDerivAt
    have h1 := congrArg (fun T : E4 →L[ℝ] ℝ => T (V q)) (hh.unique hi)
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at h1
    refine Eq.trans h1 ?_
    have hf := fderiv_axisCoord hs (morseDomain_subset hq)
      ((hLs q).trans (Manifold.sum_sq_of_mem_sphere_fin_four q)) w0 w1 w2 w3 (σ i)
    simp only [PiLp.proj_apply, smul_eq_mul, hf, hk i, π₁, Function.comp_apply]
    ring

/-- The sink and the upper saddle. -/
theorem hasMorseZero_fst (hs : s = 1 ∨ s = -1) {p : S3} (hp : (p : E4) = !₂[s, 0, 0, 0]) {k : ℕ}
    (hk : s = 1 ∧ k = 3 ∨ s = -1 ∧ k = 2) :
    IsDiagramOfFlow.HasMorseZero (fun q : S3 => morseHeight q) (SphereVectorField.field V) p k := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine hasMorseZero_aux hs2 (τ := 1) (μ := s) (ContinuousLinearMap.id ℝ E4) (fun x => rfl)
    (fun x => rfl) (Equiv.refl _) hp (fun i => ?_) (fun q hq => ?_) fun q hq => ?_
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp
  · obtain ⟨hP, hd⟩ := hq
    simp only [ContinuousLinearMap.id_apply] at hP hd ⊢
    have hQ : speed (normSnd q) = 0 :=
      speed_eq_zero (by linarith [normFst_add_normSnd q])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [V_apply_zero, speed_eq_inv_sqrt hP.le]
      ring
    · rw [V_apply_one, speed_eq_inv_sqrt hP.le, show s * (s * (q : E4) 0) = (q : E4) 0 by
        rw [← mul_assoc, hs2, one_mul]]
      ring
    · rw [V_apply_two, hQ]
      ring
    · rw [V_apply_three, hQ]
      ring
  · simp only [ContinuousLinearMap.id_apply] at hq ⊢
    rw [morseHeight_eq hs hq (Manifold.sum_sq_of_mem_sphere_fin_four q)]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- The source and the lower saddle. -/
theorem hasMorseZero_snd (hs : s = 1 ∨ s = -1) {p : S3} (hp : (p : E4) = !₂[0, 0, s, 0]) {k : ℕ}
    (hk : s = 1 ∧ k = 0 ∨ s = -1 ∧ k = 1) :
    IsDiagramOfFlow.HasMorseZero (fun q : S3 => morseHeight q) (SphereVectorField.field V) p k := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let σ : Equiv.Perm (Fin 3) := finRotate 3 * finRotate 3
  refine hasMorseZero_aux hs2 (τ := -1) (μ := -s) exchange
    (fun x => by ext i; fin_cases i <;> simp [exchange_apply])
    (fun x => by simp [exchange_apply]; ring) σ
    (by rw [exchange_apply, hp]; ext i; fin_cases i <;> simp) (fun i => ?_) (fun q hq => ?_)
    fun q hq => ?_
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;>
      simp [σ, finRotate_apply]
  · obtain ⟨hP, hd⟩ := hq
    have e1 : normFst (exchange q) = normSnd q := by simp [normFst, normSnd, exchange_apply]
    have e2 : normSnd (exchange q) = normFst q := by simp [normFst, normSnd, exchange_apply]
    rw [e1] at hP
    have hQ : speed (normFst q) = 0 :=
      speed_eq_zero (by linarith [normFst_add_normSnd q])
    rw [e1, e2]
    simp only [exchange_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [V_apply_two, speed_eq_inv_sqrt hP.le]
      ring
    · rw [V_apply_three, speed_eq_inv_sqrt hP.le, show -s * (s * (q : E4) 2) = -(q : E4) 2 by
        rw [← mul_assoc, neg_mul, hs2, neg_one_mul]]
      ring
    · rw [V_apply_zero, hQ]
      ring
    · rw [V_apply_one, hQ]
      ring
  · rw [morseHeight_swap (x := exchange q) (y := (q : E4)) (by simp [exchange_apply])
      (by simp [exchange_apply]) (by simp [exchange_apply]) (by simp [exchange_apply]),
      morseHeight_eq hs hq (by
        have := Manifold.sum_sq_of_mem_sphere_fin_four q
        simp [exchange_apply]
        linarith)]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> ring

/-- Where `P ≤ Q` the height is at most `3 / 2`, with equality only for `P = Q`. -/
theorem morseHeight_le_half {q : S3} (h : normFst q ≤ normSnd q) :
    morseHeight q ≤ 3 / 2 ∧ (morseHeight q = 3 / 2 → normFst q = normSnd q) := by
  have hmem : exchange q ∈ sphere (0 : E4) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
    have := Manifold.sum_sq_of_mem_sphere_fin_four q
    simp [exchange_apply, Fin.sum_univ_four]
    linarith
  obtain ⟨h1, h2⟩ := half_le_morseHeight (q := ⟨exchange q, hmem⟩)
    (by simpa [normFst, normSnd, exchange_apply] using h)
  have he : morseHeight (exchange q) = 3 - morseHeight q :=
    morseHeight_swap (by simp [exchange_apply]) (by simp [exchange_apply])
      (by simp [exchange_apply]) (by simp [exchange_apply])
  simp only at h1 h2
  rw [he] at h1 h2
  refine ⟨by linarith, fun e => ?_⟩
  have := h2 (by rw [e]; norm_num)
  simpa [normFst, normSnd, exchange_apply] using this.symm

/-- The two solid tori of the sphere, with a lower and an upper circle of their common torus, are
the diagram of a gradient-like flow of genus one. -/
theorem isDiagramOfFlow {α β : Fin 1 → Circle → S3} (hα : range (α 0) = lowerPoints)
    (hβ : range (β 0) = upperPoints) :
    IsDiagramOfFlow {q : S3 | normFst q ≤ normSnd q} {q : S3 | normSnd q ≤ normFst q} α β := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hle : ∀ q : S3, morseHeight q ≤ 3 / 2 ↔ normFst q ≤ normSnd q := fun q => by
    refine ⟨fun h => ?_, fun h => (morseHeight_le_half h).1⟩
    rcases le_total (normFst q) (normSnd q) with h' | h'
    · exact h'
    · exact ((half_le_morseHeight h').2 (le_antisymm h (half_le_morseHeight h').1)).le
  have hge : ∀ q : S3, 3 / 2 ≤ morseHeight q ↔ normSnd q ≤ normFst q := fun q => by
    refine ⟨fun h => ?_, fun h => (half_le_morseHeight h).1⟩
    rcases le_total (normSnd q) (normFst q) with h' | h'
    · exact h'
    · exact ((morseHeight_le_half h').2 (le_antisymm (morseHeight_le_half h').1 h)).ge
  have heq : ∀ q : S3, morseHeight q = 3 / 2 ↔ normFst q = normSnd q := fun q => by
    rw [le_antisymm_iff, hle, hge, ← le_antisymm_iff]
  refine ⟨isCompact_iff_compactSpace.1 (isCompact_sphere 0 1), inferInstance,
    fun q => morseHeight q, SphereVectorField.field V, point 0 0 1 0 (by norm_num),
    point 1 0 0 0 (by norm_num), fun _ => point 0 0 (-1) 0 (by norm_num),
    fun _ => point (-1) 0 0 0 (by norm_num), ⟨?_,
      FloerAnalysis.SphereVectorField.contMDiff_field inner_V contDiff_V,
      fun i j _ => Subsingleton.elim i j, fun i j _ => Subsingleton.elim i j,
      ?_, fun _ => ?_, fun _ => ?_, ?_, fun q hq => ?_⟩,
    (Set.ext hle).symm, (Set.ext hge).symm, fun i => ?_, fun i => ?_⟩
  · exact contDiff_morseHeight.contMDiff.comp contMDiff_coe_sphere
  · exact hasMorseZero_snd (Or.inl rfl) (coe_point ..) (Or.inl ⟨rfl, rfl⟩)
  · exact hasMorseZero_snd (Or.inr rfl) (coe_point ..) (Or.inr ⟨rfl, rfl⟩)
  · exact hasMorseZero_fst (Or.inr rfl) (coe_point ..) (Or.inr ⟨rfl, rfl⟩)
  · exact hasMorseZero_fst (Or.inl rfl) (coe_point ..) (Or.inl ⟨rfl, rfl⟩)
  · have hne : SphereVectorField.field V q ≠ 0 := fun h => hq <| by
      simpa only [range_const, mem_union, mem_insert_iff, mem_singleton_iff]
        using (field_eq_zero_iff q).1 h
    have h := morseHeight_increases (q := q) fun h => hne
      ((FloerAnalysis.SphereVectorField.field_eq_zero_iff (inner_V q)).2 h)
    rwa [← FloerAnalysis.SphereVectorField.mfderiv_comp_field inner_V q
      (contDiff_morseHeight.differentiable (by simp) _)] at h
  · obtain rfl := Subsingleton.elim i 0
    rw [hα]
    ext q
    exact ⟨fun h => ⟨(heq q).2 h.1, (mem_lowerPoints_iff h.1).1 h⟩,
      fun ⟨h, e⟩ => (mem_lowerPoints_iff ((heq q).1 h)).2 e⟩
  · obtain rfl := Subsingleton.elim i 0
    rw [hβ]
    ext q
    exact ⟨fun h => ⟨(heq q).2 h.1, (mem_upperPoints_iff h.1).1 h⟩,
      fun ⟨h, e⟩ => (mem_upperPoints_iff ((heq q).1 h)).2 e⟩

end Export.CliffordMorse
