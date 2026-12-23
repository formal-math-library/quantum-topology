/-
The image charges of half-planes are mirror images.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamSetting
import Canon.Lemmas.StatementNotions.SeamAgreement.PlaneCoordinate

/-!
# The image charges of half-planes

A charge in a half-plane has the propagator of the half-plane only together with the opposite charge
at the mirror image.

## Main results

* `StatementNotions.IsPlaneCoordinate.eq_neg_one_and_eq_two`: the same at the seam of a surface.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology ComplexConjugate RealInnerProductSpace
open AngularForm BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

/-- The equations for the size `κ` of an image charge and its height `l`. -/
theorem eq_neg_one_and_eq_one {κ l τ u h : ℝ} (hl : 0 < l) (hh : 0 < h)
    (H : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≠ b →
      (a - b) / (a - b) ^ 2 + κ * ((a + l * b) / (a + l * b) ^ 2) =
        τ * ((a - b) * h / (((a - b) * u) ^ 2 + ((a - b) * h) ^ 2) -
          (a + b) * h / (((a - b) * u) ^ 2 + ((a + b) * h) ^ 2))) : κ = -1 ∧ l = 1 := by
  have h0 : κ = -1 := by
    have h1 := H 1 0 zero_le_one le_rfl one_ne_zero
    norm_num at h1
    linarith
  subst h0
  refine ⟨rfl, ?_⟩
  have hp : 0 < u ^ 2 + h ^ 2 := by positivity
  have h9 : 0 < u ^ 2 + 9 * h ^ 2 := by positivity
  have h4 : 0 < u ^ 2 + 4 * h ^ 2 := by positivity
  have h1 := H 0 1 le_rfl zero_le_one zero_ne_one
  have h2 := H 2 1 zero_le_two zero_le_one (by norm_num)
  have h3 := H 3 1 (by norm_num) zero_le_one (by norm_num)
  have e1 : 2 * (τ * h) * l = (1 + l) * (u ^ 2 + h ^ 2) := by
    have : -1 - 1 / l = -2 * (τ * h) / (u ^ 2 + h ^ 2) := by
      refine Eq.trans ?_ (h1.trans ?_)
      · field_simp; ring
      · field_simp; ring
    field_simp at this
    linarith
  have hτ : 0 < τ * h := by
    by_contra hn
    nlinarith [mul_pos (show 0 < 1 + l by linarith) hp,
      mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) hl.le]
  have e2 : (1 + l) * (u ^ 2 + h ^ 2) * (u ^ 2 + 9 * h ^ 2) =
      (2 + l) * (τ * h) * (6 * h ^ 2 - 2 * u ^ 2) := by
    have : (1 + l) / (2 + l) = (τ * h) * (6 * h ^ 2 - 2 * u ^ 2) /
        ((u ^ 2 + h ^ 2) * (u ^ 2 + 9 * h ^ 2)) := by
      refine Eq.trans ?_ (h2.trans ?_)
      · field_simp; ring
      · norm_num
        rw [show (3 * h) ^ 2 = 9 * h ^ 2 by ring]
        field_simp; ring
    field_simp at this
    linarith
  have e3 : (1 + l) * (u ^ 2 + h ^ 2) * (u ^ 2 + 4 * h ^ 2) =
      (3 + l) * (τ * h) * (2 * h ^ 2 - u ^ 2) := by
    have : (1 + l) / (2 * (3 + l)) = (τ * h) * (2 * h ^ 2 - u ^ 2) /
        (2 * (u ^ 2 + h ^ 2) * (u ^ 2 + 4 * h ^ 2)) := by
      refine Eq.trans ?_ (h3.trans ?_)
      · field_simp; ring
      · norm_num
        rw [show (2 * u) ^ 2 + (2 * h) ^ 2 = 4 * (u ^ 2 + h ^ 2) by ring,
          show (2 * u) ^ 2 + (4 * h) ^ 2 = 4 * (u ^ 2 + 4 * h ^ 2) by ring]
        field_simp; ring
    field_simp at this
    linarith
  rw [← e1] at e2 e3
  have f2 : l * (u ^ 2 + 9 * h ^ 2) = (2 + l) * (3 * h ^ 2 - u ^ 2) :=
    mul_left_cancel₀ hτ.ne' (by linarith)
  have f3 : 2 * l * (u ^ 2 + 4 * h ^ 2) = (3 + l) * (2 * h ^ 2 - u ^ 2) :=
    mul_left_cancel₀ hτ.ne' (by linarith)
  exact mul_right_cancel₀ (pow_pos hh 2).ne' (by linarith)

variable {N : ℕ} {P₁ P₂ P : PolarisedManifold 1} {G : BoundaryGluing P₁ P₂ P}
  {e : P.M → EuclideanSpace ℝ (Fin N)} {s : G.S} {ν : EuclideanSpace ℝ (Fin N)}
  {T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ} {r : P.M → P.M} {c κ : ℝ} {η γ : P₁.PairForm 1}

/-- The imaginary part of a quotient of a real number. -/
theorem ofReal_div_im (t : ℝ) (z : ℂ) :
    ((t : ℂ) / z).im = -(t * (z.im / (z.re ^ 2 + z.im ^ 2))) := by
  rw [Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

/-- **The image charge of a half-plane is the mirror image**: a form on a surface piece with the
singularity of a charge and `κ` times its image at `c - 1` times the height, and with the leading
form of the lower half-plane, has `κ = -1` and `c = 2`. -/
theorem IsPlaneCoordinate.eq_neg_one_and_eq_two (hT : IsPlaneCoordinate G e ν s T)
    (he : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) (hinj : Injective e)
    (hde : ∀ x, Injective (differentialAt e x)) (hν0 : ∀ s, ⟪ν, e (G.seam s)⟫ = 0)
    (hr : ∀ᶠ x in 𝓝 (G.seam s), e (r x) = e x - (c * ⟪ν, e x⟫) • ν) (hc : 1 < c)
    (hγ : Manifold.IsSmoothForm ((𝓡∂ 2).prod (𝓡∂ 2)) γ)
    (hη : ∀ᶠ q in 𝓝 (P₁.incl (G.seam₁ s), P₁.incl (G.seam₁ s)), q.1 ≠ q.2 → η q =
      (pairPullback (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl) (symmetricAngularForm e) + κ •
        pairPullback (G.fold ∘ Sum.inl) (r ∘ G.fold ∘ Sum.inl) (symmetricAngularForm e)) q + γ q)
    {T' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ} {Z : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hZ : ∀ x, Z x = T' (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.fold ∘ Sum.inl) (P₁.incl (G.seam₁ s)) x))
    (hZ0 : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ x 0 → (Z x).im ≤ 0)
    (hlim : ∀ x y v w : EuclideanSpace ℝ (Fin 2), 0 ≤ x 0 → 0 ≤ y 0 → x ≠ y →
      Tendsto (fun ρ : ℝ => ρ * Manifold.formInChartB ((𝓡∂ 2).prod (𝓡∂ 2))
          (P₁.incl (G.seam₁ s), P₁.incl (G.seam₁ s)) η
          (extChartAt (𝓡∂ 2) (P₁.incl (G.seam₁ s)) (P₁.incl (G.seam₁ s)) + ρ • x,
            extChartAt (𝓡∂ 2) (P₁.incl (G.seam₁ s)) (P₁.incl (G.seam₁ s)) + ρ • y) fun _ => (v, w))
        (𝓝[>] 0) (𝓝 ((2 * Real.pi)⁻¹ * ((Z v - Z w) / (Z x - Z y) -
          (Z v - conj (Z w)) / (Z x - conj (Z y))).im))) : κ = -1 ∧ c = 2 := by
  obtain ⟨k, hk, h₁⟩ := hT.im_fst
  obtain ⟨-, -, -, -, -, ⟨hfold, -, -, -⟩, ⟨hjp, -, -, -⟩, -⟩ := G.isCutAlong
  obtain ⟨hDi, hDs⟩ := bijective_foldTangentFst G (P₁.incl (G.seam₁ s))
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.fold ∘ Sum.inl) (P₁.incl (G.seam₁ s)) with hD
  obtain ⟨t, ht⟩ := hDs (T.symm 1)
  obtain ⟨a, ha⟩ := hDs (T.symm (-Complex.I))
  have hTt : T (D t) = 1 := (congrArg T ht).trans (T.apply_symm_apply 1)
  have hTa : T (D a) = -Complex.I := (congrArg T ha).trans (T.apply_symm_apply _)
  have ht0 : t 0 = 0 := by
    have h := (congrArg Complex.im hTt).symm.trans (h₁ t)
    rw [Complex.one_im, zero_eq_neg] at h
    exact (mul_eq_zero.1 h).resolve_left hk.ne'
  have ha0 : 0 < a 0 := by
    have h := (congrArg Complex.im hTa).symm.trans (h₁ a)
    rw [Complex.neg_im, Complex.I_im, neg_inj] at h
    exact pos_of_mul_pos_right (h ▸ one_pos) hk.le
  -- the second coordinate
  have hZ' : ∀ x, Z x = T' (D x) := hZ
  have hZt : (Z t).im = 0 := by
    have h := hZ0 (-t) (by simp [ht0])
    rw [hZ', map_neg, map_neg, ← hZ', Complex.neg_im] at h
    exact le_antisymm (hZ0 t ht0.ge) (neg_nonpos.1 h)
  have hZa : (Z a).im < 0 := by
    refine (hZ0 a ha0.le).lt_of_ne fun h0 => ?_
    have h1 : Z ((Z t).re • a - (Z a).re • t) = 0 := by
      rw [hZ', map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, ← hZ', ← hZ']
      refine Complex.ext ?_ ?_
      · simp [mul_comm]
      · simp [hZt, h0]
    have h2 : (Z t).re • a - (Z a).re • t = 0 := hDi (T'.injective (((hZ' _).symm.trans h1).trans
      ((congrArg T' (map_zero D)).trans (map_zero T')).symm))
    have h3 : (Z t).re * a 0 - (Z a).re * t 0 = 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h2
    rw [ht0, mul_zero, sub_zero, mul_eq_zero, or_iff_left ha0.ne'] at h3
    have h4 : T' (D t) = 0 := (hZ' t).symm.trans (Complex.ext h3 hZt)
    rw [map_eq_zero_iff _ T'.injective] at h4
    rw [h4, map_zero] at hTt
    exact zero_ne_one hTt
  suffices H : κ = -1 ∧ c - 1 = 1 from ⟨H.1, by linarith [H.2]⟩
  refine eq_neg_one_and_eq_one (τ := (Z t).re) (u := (Z a).re) (h := -(Z a).im) (sub_pos.2 hc)
    (neg_pos.2 hZa) fun α β hα hβ hαβ => ?_
  have hne : α • a ≠ β • a := fun h0 => hαβ (mul_right_cancel₀ ha0.ne'
    (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0))
  have hTa' : ∀ α : ℝ, T (D (α • a)) = ⟨0, -α⟩ := fun α => by
    rw [map_smul, map_smul, hTa]
    exact Complex.ext (by simp) (by simp)
  have hZa' : ∀ α : ℝ, Z (α • a) = ⟨α * (Z a).re, α * (Z a).im⟩ := fun α => by
    rw [hZ', map_smul, map_smul, ← hZ']
    exact Complex.ext (by simp) (by simp)
  have hpos : 0 < α + (c - 1) * β := by
    rcases hα.eq_or_lt with rfl | h0
    · exact add_pos_of_nonneg_of_pos le_rfl (mul_pos (sub_pos.2 hc) (hβ.lt_of_ne hαβ))
    · exact add_pos_of_pos_of_nonneg h0 (mul_nonneg (sub_pos.2 hc).le hβ)
  have hlim₁ := hT.tendsto_image_snd he hinj hde hν0 hr (b := P₁.incl (G.seam₁ s))
    (hfold.comp ContMDiff.inl) (congrFun hjp s) hD.symm hγ hη (x := α • a) (y := β • a)
    (mul_nonneg hα ha0.le) (mul_nonneg hβ ha0.le) (hDi.ne hne) (fun h0 => by
      rw [hTa', hTa'] at h0
      have h1 : -α = (1 - c) * -β := congrArg Complex.im h0
      linarith) t 0
  have hlim₂ := hlim (α • a) (β • a) t 0 (mul_nonneg hα ha0.le) (mul_nonneg hβ ha0.le) hne
  have h := mul_left_cancel₀ (by positivity) (tendsto_nhds_unique hlim₁ hlim₂)
  have hZ00 : Z 0 = 0 := by rw [hZ', map_zero, map_zero]
  have hZt' : Z t = ((Z t).re : ℂ) := Complex.ext rfl hZt
  have hS : (⟨(0 : ℂ).re, (1 - c) * (0 : ℂ).im⟩ : ℂ) = 0 := Complex.ext rfl (by simp)
  rw [hTt, hTa', hTa', map_zero, map_zero, hZa', hZa', hZ00, map_zero, sub_zero, sub_zero, hS,
    sub_zero, hZt', ← Complex.ofReal_one, Complex.sub_im, ofReal_div_im, ofReal_div_im,
    ofReal_div_im, ofReal_div_im] at h
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] at h
  linear_combination h

end StatementNotions
