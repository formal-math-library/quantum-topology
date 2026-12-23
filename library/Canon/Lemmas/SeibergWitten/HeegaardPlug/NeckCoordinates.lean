/-
The metric of a slide and the almost complex structure in the coordinates of a neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledChart

/-!
# The coordinates of a neck

In the neck of a handle the frame of a slide is a turned frame of the coordinates. The product of
the neck and the line has an almost complex structure, the left multiplication by a unit vector. We
write it down in coordinates, near the lines of the slide.

## Main definitions

* `SeibergWitten.HeegaardPlug.ExactField.coordDeriv`: the derivative of a map in a frame.
* `SeibergWitten.HeegaardPlug.neckMul`: the left multiplication in coordinates.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasNeckMetric.exists_coordDeriv_eq`: **the frame of a
  slide.**
* `SeibergWitten.HeegaardPlug.neckMul_line`, `SeibergWitten.HeegaardPlug.neckMul_across`: the left
  multiplication by the field of a slide.
-/

open Complex HeegaardFloer Manifold Matrix Metric Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Multiplication

variable {c m : ℝ} {D : ℂ × ℝ →L[ℝ] Fin 3 → ℝ} {v : Fin 3 → ℝ}

/-- The derivative of the map `(x, y) ↦ (c im x, n (y, m re x))` as a quaternion, if `D` is that of
`n` in the coordinates of a frame. -/
def neckQuaternion (c m : ℝ) (D : ℂ × ℝ →L[ℝ] Fin 3 → ℝ) : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  (c • imCLM.comp (.fst ℝ ℂ ℂ)).smulRight 1 +
    imQCLM.comp (D.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (m • reCLM.comp (.fst ℝ ℂ ℂ))))

theorem re_neckQuaternion (a : ℂ × ℂ) : (neckQuaternion c m D a).re = c * a.1.im := by
  simp [neckQuaternion, imQCLM_apply, imQ_re]

theorem imVec_neckQuaternion (a : ℂ × ℂ) :
    imVec (neckQuaternion c m D a) = D (a.2, m * a.1.re) := by
  refine (imVec_add _ _).trans ((congrArg₂ _ ?_ (imVec_imQ _)).trans (zero_add _))
  ext i
  fin_cases i <;> simp [imVec]

theorem isInvertible_neckQuaternion (hc : c ≠ 0) (hm : m ≠ 0) (hD : Function.Injective D) :
    (neckQuaternion c m D).IsInvertible := by
  have h1 : Function.Injective (neckQuaternion c m D) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h2 := re_neckQuaternion (c := c) (m := m) (D := D) a
    have h3 := imVec_neckQuaternion (c := c) (m := m) (D := D) a
    rw [ha] at h2 h3
    have h4 := (injective_iff_map_eq_zero D).1 hD _ (h3.symm.trans (by
      ext i
      fin_cases i <;> simp [imVec]))
    rw [Prod.mk_eq_zero] at h4
    refine Prod.ext (Complex.ext ?_ ?_) h4.1
    · exact (mul_eq_zero.1 h4.2).resolve_left hm
    · exact (mul_eq_zero.1 h2.symm).resolve_left hc
  have h2 : Function.Surjective (neckQuaternion c m D) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h1
    simp [Module.finrank_prod, Quaternion.finrank_eq_four]
  exact ⟨ContinuousLinearEquiv.ofBijective (neckQuaternion c m D) (LinearMap.ker_eq_bot.2 h1)
    (LinearMap.range_eq_top.2 h2), rfl⟩

/-- The left multiplication by `v` in the coordinates `(x, y) ↦ (c im x, n (y, m re x))`, if `D` is
the derivative of `n` in the coordinates of a frame. -/
def neckMul (c m : ℝ) (v : Fin 3 → ℝ) (D : ℂ × ℝ →L[ℝ] Fin 3 → ℝ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (neckQuaternion c m D).inverse.comp
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ v)).comp (neckQuaternion c m D))

theorem neckQuaternion_neckMul (hc : c ≠ 0) (hm : m ≠ 0) (hD : Function.Injective D) (a : ℂ × ℂ) :
    neckQuaternion c m D (neckMul c m v D a) = imQ v * neckQuaternion c m D a :=
  (isInvertible_neckQuaternion hc hm hD).self_apply_inverse _

theorem neckMul_neckMul (hc : c ≠ 0) (hm : m ≠ 0) (hD : Function.Injective D) (hv : v ⬝ᵥ v = 1)
    (a : ℂ × ℂ) : neckMul c m v D (neckMul c m v D a) = -a := by
  refine (isInvertible_neckQuaternion hc hm hD).injective ?_
  rw [neckQuaternion_neckMul hc hm hD, neckQuaternion_neckMul hc hm hD, ← mul_assoc,
    imQ_mul_self_of_unit hv, map_neg, neg_one_mul]

theorem neckMul_eq (hc : c ≠ 0) (hm : m ≠ 0) (hD : Function.Injective D) {a b : ℂ × ℂ}
    (h : c * b.1.im = -(v ⬝ᵥ D (a.2, m * a.1.re)))
    (h' : D (b.2, m * b.1.re) = (c * a.1.im) • v + v ⨯₃ D (a.2, m * a.1.re)) :
    neckMul c m v D a = b := by
  refine (isInvertible_neckQuaternion hc hm hD).injective ?_
  rw [neckQuaternion_neckMul hc hm hD]
  refine ext_re_imVec ?_ ?_
  · rw [re_mul_imVec, imVec_neckQuaternion, imVec_imQ, imQ_re, zero_mul, zero_sub, ← h]
    exact (re_neckQuaternion b).symm
  · rw [imVec_mul, re_neckQuaternion, imVec_neckQuaternion, imVec_neckQuaternion, imVec_imQ, imQ_re,
      h', zero_smul, zero_add]

section Line

variable {μ σ k b s f ρ y g : ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}

/-- The derivative of the coordinates in a turned frame. -/
theorem injective_of_forall_eq_smul_mulVec (hμ : μ ≠ 0) (hk : k ≠ 0) (hR : R * Rᵀ = 1)
    (hD : ∀ q, D q = μ • R *ᵥ ![(q.1.re + b * q.2) / k, q.1.im, q.2]) : Function.Injective D := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  rw [hD, smul_eq_zero_iff_right hμ] at hq
  have h1 := congrArg (Rᵀ *ᵥ ·) hq
  simp only [mulVec_mulVec, mul_eq_one_comm.1 hR, one_mulVec, mulVec_zero] at h1
  have h2 := congrFun h1 0
  have h3 := congrFun h1 1
  have h4 := congrFun h1 2
  simp [hk] at h2 h3 h4
  refine Prod.ext (Complex.ext ?_ h3) h4
  simpa [h4] using h2

private theorem neckMul_eq_of_rotation (hc : c ≠ 0) (hm : m ≠ 0) (hμ : μ ≠ 0) (hk : k ≠ 0)
    (hR : R * Rᵀ = 1) (hR' : R.det = 1)
    (hD : ∀ q, D q = μ • R *ᵥ ![(q.1.re + b * q.2) / k, q.1.im, q.2]) {v₀ : Fin 3 → ℝ}
    (hv : v = R *ᵥ v₀) {a a' : ℂ × ℂ}
    (h : c * a'.1.im = -(μ * (v₀ ⬝ᵥ ![(a.2.re + b * (m * a.1.re)) / k, a.2.im, m * a.1.re])))
    (h' : μ • ![(a'.2.re + b * (m * a'.1.re)) / k, a'.2.im, m * a'.1.re] = (c * a.1.im) • v₀ +
      μ • v₀ ⨯₃ ![(a.2.re + b * (m * a.1.re)) / k, a.2.im, m * a.1.re]) :
    neckMul c m v D a = a' := by
  refine neckMul_eq hc hm (injective_of_forall_eq_smul_mulVec hμ hk hR hD) ?_ ?_
  · rw [hD, hv, dotProduct_smul, dotProduct_mulVec_mulVec (mul_eq_one_comm.1 hR), h, smul_eq_mul]
  · rw [hD, hD, hv, map_smul, mulVec_cross hR hR', ← mulVec_smul, h', mulVec_add, mulVec_smul,
      mulVec_smul]

private theorem rate_ne_zero (hc : 0 < c) (hμ : 0 < μ) (hσ : σ ^ 2 = 1) (hm : m = -(σ * c / μ)) :
    m ≠ 0 := by
  rw [hm, neg_ne_zero]
  exact div_ne_zero (mul_ne_zero (fun h => by simp [h] at hσ) hc.ne') hμ.ne'

/-- Near a line with the slope `s` the structure takes its tangent vector to this one. Here `y` is
the height above the line, `f` is the density of the lines, and `ρ` is the inverse of the length of
the field. -/
theorem neckMul_line (hc : 0 < c) (hμ : 0 < μ) (hσ : σ ^ 2 = 1) (hm : m = -(σ * c / μ)) (hk : 0 < k)
    (hf : 0 < f) (hf' : f ^ 2 * ((s + b) ^ 2 + k ^ 2) = 1) (hR : R * Rᵀ = 1) (hR' : R.det = 1)
    (hD : ∀ q, D q = μ • R *ᵥ ![(q.1.re + b * q.2) / k, q.1.im, q.2])
    (hv : v = R *ᵥ ((σ * ρ) • ![f * (s + b), -(k * y * g), k * f])) :
    neckMul c m v D (1, (s * m : ℝ)) = ((⟨σ * ρ * y * g * (s + b), ρ / (k * f)⟩ : ℂ),
      ((-(m * σ * ρ * y * g * (k ^ 2 + b * (s + b))) : ℝ) : ℂ)) := by
  refine neckMul_eq_of_rotation hc.ne' (rate_ne_zero hc hμ hσ hm) hμ.ne' hk.ne' hR hR' hD hv ?_ ?_
  · simp only [dotProduct, Fin.sum_univ_three, hm, Pi.smul_apply, smul_eq_mul, cons_val_zero,
      cons_val_one, cons_val, ofReal_re, ofReal_im, one_re]
    field_simp
    linear_combination -(c * ρ * σ ^ 2) * hf' - c * ρ * hσ
  · have h (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    ext i
    obtain rfl | rfl | rfl := h i <;>
    · simp only [cross_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cons_val_zero,
        cons_val_one, cons_val, ofReal_re, ofReal_im, one_re, one_im, mul_zero, zero_mul, mul_one]
      field_simp
      ring

/-- On a line with the slope `s` the structure takes the vector `e` across it to this one. -/
theorem neckMul_across (hc : 0 < c) (hμ : 0 < μ) (hσ : σ ^ 2 = 1) (hm : m = -(σ * c / μ))
    (hk : 0 < k) (hR : R * Rᵀ = 1) (hR' : R.det = 1)
    (hD : ∀ q, D q = μ • R *ᵥ ![(q.1.re + b * q.2) / k, q.1.im, q.2])
    (hv : v = R *ᵥ (σ • ![f * (s + b), 0, k * f])) (e : ℂ) : neckMul c m v D (0, e) =
      ((⟨σ * f * (s + b) * e.im / m, -(σ * μ * f * (s + b) * e.re / (k * c))⟩ : ℂ),
        (⟨-(σ * f * e.im * (k ^ 2 + b * (s + b))), σ * f * e.re⟩ : ℂ)) := by
  have hm0 := rate_ne_zero hc hμ hσ hm
  refine neckMul_eq_of_rotation hc.ne' hm0 hμ.ne' hk.ne' hR hR' hD hv ?_ ?_
  · simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, cons_val_zero,
      cons_val_one, cons_val, zero_re, mul_zero]
    field_simp
    ring
  · have h (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    ext i
    obtain rfl | rfl | rfl := h i <;>
    · simp only [cross_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cons_val_zero,
        cons_val_one, cons_val, zero_re, zero_im, mul_zero, zero_mul]
      field_simp
      ring

end Line

end Multiplication

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The derivative of a map in the coordinates of the frame. -/
def ExactField.coordDeriv (F : ExactField o) (n : ℂ × ℝ → M) (p : ℂ × ℝ) :
    ℂ × ℝ →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap ((F.coord (n p)).toLinearMap ∘ₗ
    (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p).toLinearMap)

theorem ExactField.coordDeriv_apply (F : ExactField o) (n : ℂ × ℝ → M) (p q : ℂ × ℝ) :
    F.coordDeriv n p q = F.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p q) := rfl

theorem ExactField.contDiffOn_coordDeriv (F : ExactField o) {n : ℂ × ℝ → M} {W : Set (ℂ × ℝ)}
    (hW : IsOpen W) (hn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n W) :
    ContDiffOn ℝ ∞ (F.coordDeriv n) W := by
  refine contDiffOn_clm_apply.2 fun x => ?_
  have h1 := hn.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hW.uniqueMDiffOn
  have h2 : ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ).tangent ∞
      fun q => (⟨q, x⟩ : TangentBundle 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h3 := h1.comp h2.contMDiffOn (s := W) fun q hq => hq
  have h4 := (contMDiff_frame_coeff_totalSpace F.isFrame).comp_contMDiffOn h3
  refine contMDiffOn_iff_contDiffOn.1 (h4.congr fun q hq => funext fun k => ?_)
  simp only [Function.comp_apply, tangentMapWithin]
  rw [mfderivWithin_of_isOpen hW hq]
  exact (F.isFrame.coeff_apply_of_mem (mem_univ (n q))
    (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q x) k).symm

variable [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **The frame of a slide** in the neck of a handle is a turned frame of the coordinates. -/
theorem AlignedField.HasNeckMetric.exists_coordDeriv_eq {N : AlignedField F A H P ν ε δ μ B}
    {k : Fin g ⊕ Fin g} {E : Slide} {r : ℝ} {G : ExactField o} (h : N.HasNeckMetric k E r G)
    (hμ : 0 < μ) {p : ℂ × ℝ} (ht : p.2 ∈ Ioo 0 d) (hp : |p.1.im| < r) (hp1 : |p.1.im| ≤ 1)
    (hB : neckPoint w H.radius p ∈ ball 0 B) (hk : 0 < E.width (p.1.re, p.2)) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧ R.det = 1 ∧ ∀ q, G.coordDeriv (N.neck k) p q =
      μ • R *ᵥ ![(q.1.re + E.shear (p.1.re, p.2) * q.2) / E.width (p.1.re, p.2), q.1.im, q.2] := by
  obtain ⟨R, hR, hR', h1⟩ := N.exists_coord_neck k ⟨ht.1, ht.2.le⟩ hp1 hB
  set x := N.neck k p
  set b := E.shear (p.1.re, p.2)
  set l := E.width (p.1.re, p.2)
  let Q := frameMatrix G.isFrame N.frame x
  let A' : Matrix (Fin 3) (Fin 3) ℝ := !![l, 0, -b; 0, 1, 0; 0, 0, 1]
  let R' := Qᵀ * Rᵀ * A'
  have hdet : 0 < R'.det := by
    have hRd : R.det = 1 := (LargeField.triple_product_matrix R).symm.trans
      ((congrArg (R 0 ⬝ᵥ ·) (hR' 0)).trans (congrFun (congrFun hR 0) 0))
    have hA' : A'.det = l := by simp [A', det_fin_three]
    rw [det_mul, det_mul, det_transpose, det_transpose, hRd, hA', mul_one]
    exact mul_pos (G.isPositiveFrame.det_frameMatrix_pos N.isPositiveFrame x) hk
  have hq (q : ℂ × ℝ) : G.coordDeriv (N.neck k) p q =
      μ • R' *ᵥ ![(q.1.re + b * q.2) / l, q.1.im, q.2] := by
    have h2 : A' *ᵥ ![(q.1.re + b * q.2) / l, q.1.im, q.2] = ![q.1.re, q.1.im, q.2] := by
      ext i
      fin_cases i <;> simp [A', mulVec, dotProduct, Fin.sum_univ_three, mul_div_cancel₀, hk.ne']
    have h3 : G.coord x (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) p q) =
        Qᵀ *ᵥ N.coord x (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) p q) := by
      rw [← G.coord_vector x (Qᵀ *ᵥ _)]
      exact congrArg (G.coord x) ((N.vector_coord x _).symm.trans (sum_smul_eq G.isFrame _))
    rw [G.coordDeriv_apply, h3, ← mulVec_mulVec, h2, ← mulVec_mulVec, ← mulVec_smul]
    exact congrArg (Qᵀ *ᵥ ·) (h1 q)
  have h2 : R' * R'ᵀ = 1 := by
    have h2 := (forall_dotProduct_self_iff (A := R'ᵀ) (B := 1)
      (by rw [det_transpose]; exact hdet.ne') (by simp)).1 fun u v huv => ?_
    · simpa using h2
    rw [transpose_transpose, transpose_one, one_mulVec] at huv
    let q : ℂ × ℝ := (⟨l * u 0 - b * u 2, u 1⟩, u 2)
    have h3 : ![(q.1.re + b * q.2) / l, q.1.im, q.2] = u := by
      ext i
      fin_cases i <;> simp [q, hk.ne']
    have h4 := h p.1 p.2 ht hp q _ (G.vector_coord x _).symm
    rw [← G.coordDeriv_apply, hq, h3, huv, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← sq] at h4
    rw [mul_left_cancel₀ (pow_pos hμ 2).ne' h4, ← h3]
    simp only [dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, ← sq]
    rfl
  refine ⟨R', h2, ?_, hq⟩
  have h3 := congrArg det h2
  rw [det_mul, det_transpose, det_one] at h3
  nlinarith

end SeibergWitten.HeegaardPlug
