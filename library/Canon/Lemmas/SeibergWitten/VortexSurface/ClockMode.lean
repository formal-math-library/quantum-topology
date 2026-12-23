/-
The field of a clock at the vortices along a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockNormal
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldStrength
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexAdjoint

/-!
# The field of a clock at the vortices

A clock is a one-form on the product, and so a right-hand side of the linearised Seiberg-Witten
equations. Where the vortices are thin, it is equivalent to the variation of the vortices for a
normal field of the curve: the difference is a value of the adjoint equation, up to fields that are
nearly orthogonal to all such variations.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_clockField_sub`: the field of a clock at the
  vortices.
-/

open Asymptotics Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Nearly isometric maps nearly preserve inner products. -/
private theorem abs_inner_map_sub_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (N : E →ₗ[ℝ] F) {M : ℝ} {a w : E}
    (h : ∀ r s : ℝ, |‖N (r • a + s • w)‖ ^ 2 - ‖r • a + s • w‖ ^ 2| ≤ M * ‖r • a + s • w‖ ^ 2) :
    |⟪N a, N w⟫ - ⟪a, w⟫| ≤ M * (‖a‖ * ‖w‖) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have h0 := mul_pos (norm_pos_iff.2 ha) (norm_pos_iff.2 hw)
  have h1 := abs_le.1 (h ‖w‖ ‖a‖)
  have h2 := abs_le.1 (h ‖w‖ (-‖a‖))
  simp only [map_add, map_smul, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_neg, norm_norm, mul_pow] at h1 h2
  refine le_of_mul_le_mul_left ?_ h0
  rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The variation of a vortex is linear in the translation. -/
private theorem smul_modeValue (κ : ℝ) (g : ℂ → ℝ) (ρ r c : ℝ) (q w : ℍ[ℝ]) :
    c • modeValue κ g ρ r q w = modeValue κ g ρ r (c • q) (c • w) := by
  rw [modeValue, modeValue, smul_comm, smul_comm _ c q, smul_comm _ c w]
  rfl

section Products

variable {ι : Type*} {l : Filter ι} {κ C δ : ℝ} {g : ℂ → ℝ} {ρ s ζ : ι → ℝ} {V : ι → SpinorPair}
  {c z : ι → ℍ[ℝ]} (hC : HasRadialBounds g C δ) (hρ : ∀ i, 1 ≤ ρ i) (hs : ∀ i, 0 ≤ s i)
  (h1 : (fun i => (V i).fst - massFactor g (ρ i * s i) • c i) =O[l] fun i => (ρ i)⁻¹)
  (h2 : (fun i => (V i).snd + (2 * moveFactor g (ρ i * s i) * ζ i) • z i) =O[l] fun i => (ρ i)⁻¹)
  (hz : z =O[l] fun _ => (1 : ℝ))

/-- The decay of a vortex. -/
private theorem isBigO_vortexDecay_exp (hs : ∀ i, 0 ≤ ρ i * s i) :
    (fun i => vortexDecay δ (ρ i * s i)) =O[l] fun i => Real.exp (-(δ * (ρ i * s i))) :=
  isBigO_of_le _ fun i => by
    have h3 := hs i
    have h4 := (Real.exp_pos (-(δ * (ρ i * s i)))).le
    rw [vortexDecay, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h4]
    exact div_le_self h4 (by linarith)

include hC hρ hs h1 h2 hz

/-- A field at the vortices is as large as its main terms. -/
private theorem isBigO_exp_add_inv (hc : c =O[l] fun _ => (1 : ℝ)) (hζ : ζ =O[l] fun _ => (1 : ℝ)) :
    V =O[l] fun i => Real.exp (-(δ * (ρ i * s i))) + (ρ i)⁻¹ := by
  have hr (i : ι) : 0 ≤ ρ i * s i := mul_nonneg (zero_le_one.trans (hρ i)) (hs i)
  have h3 (i : ι) : 0 ≤ (ρ i)⁻¹ := inv_nonneg.2 (zero_le_one.trans (hρ i))
  have h4 (i : ι) : 0 ≤ Real.exp (-(δ * (ρ i * s i))) := (Real.exp_pos _).le
  have k1 : (fun i => Real.exp (-(δ * (ρ i * s i)))) =O[l]
      fun i => Real.exp (-(δ * (ρ i * s i))) + (ρ i)⁻¹ := isBigO_of_le _ fun i => by
    rw [Real.norm_of_nonneg (h4 i), Real.norm_of_nonneg (add_nonneg (h4 i) (h3 i))]
    exact le_add_of_nonneg_right (h3 i)
  have k2 : (fun i => (ρ i)⁻¹) =O[l] fun i => Real.exp (-(δ * (ρ i * s i))) + (ρ i)⁻¹ :=
    isBigO_of_le _ fun i => by
      rw [Real.norm_of_nonneg (h3 i), Real.norm_of_nonneg (add_nonneg (h4 i) (h3 i))]
      exact le_add_of_nonneg_left (h4 i)
  have k3 := (isBigO_massFactor hC hr).1.trans (isBigO_vortexDecay_exp (l := l) hr)
  have k4 := (isBigO_moveFactor hC hr).1.trans (isBigO_vortexDecay_exp (l := l) hr)
  have h5 := ((h1.trans k2).add (((k3.smul hc).congr_right fun i => mul_one _).trans k1)).congr_left
    fun i => sub_add_cancel _ _
  have h6 := ((h2.trans k2).sub (((((k4.const_mul_left 2).mul hζ).smul hz).congr_right
    fun i => by simp).trans k1)).congr_left fun i => add_sub_cancel_right _ _
  refine (isBigO_of_le _ fun i => ?_).trans (h5.norm_left.add h6.norm_left)
  rw [Real.norm_of_nonneg (by positivity), WithLp.prod_norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg (V i).fst, norm_nonneg (V i).snd]

/-- The product of a field at the vortices, with a mode added, and the variation for a normal field.
-/
private theorem isBigO_inner_modeValue (hκ : 0 < κ) {X x w : ι → ℍ[ℝ]}
    (hs1 : s =O[l] fun _ => (1 : ℝ))
    (hX : (fun i => ⟪c i - X i, x i⟫) =O[l] fun i => s i * ‖w i‖)
    (hζ : (fun i => √(2 / κ) - 2 * ζ i) =O[l] fun i => s i ^ 2) (hx : x =O[l] fun i => ‖w i‖) :
    (fun i => ⟪ρ i • V i + √(2 / κ) • modeValue κ g (ρ i) (s i) (X i) (z i),
      modeValue κ g (ρ i) (s i) (x i) (w i)⟫) =O[l]
        fun i => ρ i * Real.exp (-(δ * (ρ i * s i))) * ‖w i‖ := by
  have hr (i : ι) : 0 ≤ ρ i * s i := mul_nonneg (zero_le_one.trans (hρ i)) (hs i)
  have hρ0 (i : ι) : ρ i ≠ 0 := (zero_lt_one.trans_le (hρ i)).ne'
  have oD := isBigO_vortexDecay_exp (l := l) (δ := δ) hr
  have o1 : (fun i => Real.exp (-(δ * (ρ i * s i)))) =O[l] fun _ => (1 : ℝ) :=
    isBigO_of_le _ fun i => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]
      exact hC.exp_neg_le_one (hr i)
  have om := (isBigO_massFactor (l := l) hC hr).imp (·.trans oD) (·.trans (oD.trans o1))
  have oF := (isBigO_moveFactor (l := l) hC hr).imp (·.trans oD) (·.trans (oD.trans o1))
  have oρ := isBigO_refl ρ l
  have ow := isBigO_refl (fun i => ‖w i‖) l
  have hw : w =O[l] fun i => ‖w i‖ := isBigO_of_le _ fun i => (norm_norm _).ge
  have t1 : (fun i => (ρ i * massFactor g (ρ i * s i)) ^ 2 * ⟪c i - X i, x i⟫) =O[l]
      fun i => ρ i * Real.exp (-(δ * (ρ i * s i))) * ‖w i‖ :=
    ((isBigO_refl (fun i => (ρ i * massFactor g (ρ i * s i)) ^ 2) l).mul hX).trans
      ((((oρ.mul om.1).mul om.2).mul ow).congr (fun i => by ring) fun i => by ring)
  have t2 : (fun i => (ρ i * massFactor g (ρ i * s i)) * (ρ i *
      ⟪(V i).fst - massFactor g (ρ i * s i) • c i, x i⟫)) =O[l]
        fun i => ρ i * Real.exp (-(δ * (ρ i * s i))) * ‖w i‖ :=
    ((oρ.mul om.1).mul (oρ.mul (isBigO_inner h1 hx))).congr_right fun i => by field_simp [hρ0 i]
  have t3 : (fun i => (ρ i * moveFactor g (ρ i * s i)) * (ρ i *
      ⟪(V i).snd + (2 * moveFactor g (ρ i * s i) * ζ i) • z i, w i⟫)) =O[l]
        fun i => ρ i * Real.exp (-(δ * (ρ i * s i))) * ‖w i‖ :=
    ((oρ.mul oF.1).mul (oρ.mul (isBigO_inner h2 hw))).congr_right fun i => by field_simp [hρ0 i]
  have t4 : (fun i => (ρ i * moveFactor g (ρ i * s i)) ^ 2 * ((√(2 / κ) - 2 * ζ i) *
      ⟪z i, w i⟫)) =O[l] fun i => ρ i * Real.exp (-(δ * (ρ i * s i))) * ‖w i‖ :=
    ((isBigO_refl (fun i => (ρ i * moveFactor g (ρ i * s i)) ^ 2) l).mul
      (hζ.mul (isBigO_inner hz hw))).trans ((((oρ.mul oF.1).mul oF.2).mul (hs1.mul ow)).congr
        (fun i => by ring) fun i => by ring)
  refine ((((t1.add t2).const_mul_left (-√(κ / 2))).add t3).add t4).congr_left fun i => ?_
  have h3 : √(2 / κ) * √(κ / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show 2 / κ * (κ / 2) = 1 by field_simp, Real.sqrt_one]
  have h4 (q w : ℍ[ℝ]) : modeValue κ g (ρ i) (s i) q w = WithLp.toLp 2
      ((-(ρ i * (√(κ / 2) * massFactor g (ρ i * s i)))) • q,
        (ρ i * moveFactor g (ρ i * s i)) • w) := by
    rw [modeValue, ← WithLp.toLp_smul, Prod.smul_mk, smul_smul, smul_smul, mul_neg]
    rfl
  have h5 (V : SpinorPair) (p q : ℍ[ℝ]) :
      ⟪V, (WithLp.toLp 2 (p, q) : SpinorPair)⟫ = ⟪V.fst, p⟫ + ⟪V.snd, q⟫ :=
    WithLp.prod_inner_apply _ _
  rw [h4, h4, h5]
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst,
    WithLp.toLp_snd, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right]
  linear_combination
    (-(√(κ / 2) * (ρ i * massFactor g (ρ i * s i)) ^ 2 * ⟪X i, x i⟫)) * h3

end Products

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]}

section Form

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : HasBoundedDerivs e v)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) {ι : Type*}
  {l : Filter ι} {t : ι → ℝ} {y : ι → Y}

include hn hn1 hv hv1 hσ

/-- The derivatives of the section in the line bundle are bounded. -/
private theorem isBigO_alphaPart {x : ι → ℍ[ℝ]} (hx : x =O[l] fun _ => (1 : ℝ)) : (fun i =>
    alphaPart (v (t i) (y i)) (direction he u (y i)) (pathDeriv e σ (t i) (y i) (x i)) *
      imQ (direction he u (y i))) =O[l] fun _ => (1 : ℝ) := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  have on : (fun i => imQ (direction he u (y i))) =O[l] fun _ => (1 : ℝ) :=
    isBigO_of_le l fun i => by rw [norm_imQ (hn1 _), norm_one]
  have ov : (fun i => imQ (v (t i) (y i))) =O[l] fun _ => (1 : ℝ) :=
    isBigO_of_le l fun i => by rw [norm_imQ (hv1 _ _), norm_one]
  have oD : (fun i => pathDeriv e σ (t i) (y i) (x i)) =O[l] fun _ => (1 : ℝ) :=
    (isBigO_of_le' l fun i => hK.norm_deriv_le _ _ _).trans hx
  exact (((oD.sub (((ov.mul oD).mul on).congr_right fun i => by ring)).const_smul_left
    (1 / 2 : ℝ)).mul on).congr_right fun i => one_mul _

/-- A one-form differs at the curve from the form of a normal field by forms that are orthogonal to
those of all normal fields. -/
private theorem isBigO_inner_form {a : ℝ → Y → ℍ[ℝ]} (ha : HasBoundedDerivs e a)
    (ha0 : ∀ t y, (a t y).re = 0) (hΩ : ∀ i, (t i, y i) ∈ Ω) {w : ι → ℍ[ℝ]}
    (hw : ∀ i, imQ (v (t i) (y i)) * w i = w i * imQ (direction he u (y i))) : (fun i =>
    ⟪a (t i) (y i) - star (normalVector e σ (t i) (y i) (alphaPart (v (t i) (y i))
      (direction he u (y i)) (pathDeriv e σ (t i) (y i) (a (t i) (y i))) *
        imQ (direction he u (y i)))) * imQ (v (t i) (y i)),
      star (normalVector e σ (t i) (y i) (w i)) * imQ (v (t i) (y i))⟫) =O[l]
        fun i => ‖σ (t i) (y i)‖ * ‖w i‖ := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  obtain ⟨M, hM, hN⟩ := hσ.exists_norm_normalVector_add_le hn1 hv1 hK
  obtain ⟨M', hM'⟩ := hσ.exists_normalVector_le
  obtain ⟨z, hz⟩ : ∃ z : ι → ℍ[ℝ], ∀ i, z i = alphaPart (v (t i) (y i)) (direction he u (y i))
    (pathDeriv e σ (t i) (y i) (a (t i) (y i))) * imQ (direction he u (y i)) := ⟨_, fun _ => rfl⟩
  have hzv (i : ι) : imQ (v (t i) (y i)) * z i = z i * imQ (direction he u (y i)) := by
    rw [hz, ← mul_assoc, imQ_mul_alphaPart (hv1 _ _) (hn1 _)]
  have oa := ha.isBigO l t y
  have oz : z =O[l] fun _ => (1 : ℝ) :=
    (isBigO_alphaPart hn hn1 hv hv1 hσ oa).congr_left fun i => (hz i).symm
  have e1 : (fun i => ⟪a (t i) (y i), normalVector e σ (t i) (y i) (w i *
      imQ (direction he u (y i))) + imQ (v (t i) (y i)) * normalVector e σ (t i) (y i) (w i)⟫) =O[l]
        fun i => ‖σ (t i) (y i)‖ * ‖w i‖ := by
    refine (isBigO_inner oa (isBigO_of_le' l (c := M) fun i => ?_)).congr_right fun i => one_mul _
    refine (hN _ _ (hΩ i) _ (hw i)).trans_eq ?_
    rw [norm_mul, norm_norm, norm_norm, mul_assoc]
  have e2 : (fun i => ⟪normalVector e σ (t i) (y i) (z i), normalVector e σ (t i) (y i) (w i)⟫ -
      ⟪z i, w i⟫) =O[l] fun i => ‖σ (t i) (y i)‖ * ‖w i‖ := by
    have h1 : (fun i => ⟪normalVector e σ (t i) (y i) (z i), normalVector e σ (t i) (y i) (w i)⟫ -
        ⟪z i, w i⟫) =O[l] fun i => ‖σ (t i) (y i)‖ ^ 2 * (‖z i‖ * ‖w i‖) :=
      isBigO_of_le' l (c := M') fun i => by
        have h2 := abs_inner_map_sub_le ((derivMap e σ (t i, y i)).adjoint : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])
          (M := M' * ‖σ (t i) (y i)‖ ^ 2) (a := z i) (w := w i) fun r s => by
            have h3 := hM' _ _ (hΩ i) (r • z i + s • w i) (by
              rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, hzv, hw, smul_mul_assoc,
                smul_mul_assoc])
            rwa [normalVector_eq_adjoint (t i, y i)] at h3
        rw [normalVector_eq_adjoint (t i, y i), normalVector_eq_adjoint (t i, y i),
          Real.norm_of_nonneg (by positivity : 0 ≤ ‖σ (t i) (y i)‖ ^ 2 * (‖z i‖ * ‖w i‖)),
          ← mul_assoc]
        exact h2
    refine h1.trans ((((isBigO_refl (fun i => ‖σ (t i) (y i)‖) l).mul
      (hσ.hasBoundedDerivs.1.isBigO l t y).norm_left).mul (oz.norm_left.mul
        (isBigO_refl (fun i => ‖w i‖) l))).congr (fun i => by ring) fun i => by ring)
  refine (e1.sub e2).congr_left fun i => ?_
  have k1 (p q : ℍ[ℝ]) : ⟪star p * imQ (v (t i) (y i)), star q * imQ (v (t i) (y i))⟫ =
      ⟪p, q⟫ := by
    rw [inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self (hv1 _ _), mul_neg_one,
      inner_neg_right, neg_neg]
    simp [Quaternion.inner_def]
  have k2 (q : ℍ[ℝ]) : ⟪a (t i) (y i), star q * imQ (v (t i) (y i))⟫ =
      ⟪a (t i) (y i), imQ (v (t i) (y i)) * q⟫ := by
    simp only [Quaternion.inner_def, star_mul, star_star]
    simp [ha0, imQ_re]
    ring
  have k3 : ⟪a (t i) (y i), normalVector e σ (t i) (y i) (w i * imQ (direction he u (y i)))⟫ =
      -⟪z i, w i⟫ := by
    rw [hz, inner_mul_imQ, neg_neg, inner_alphaPart_left (hv1 _ _) (hn1 _) (by
      rw [← mul_assoc, hw]), real_inner_comm, inner_normalVector (t i, y i), derivMap_apply,
      real_inner_comm]
  rw [← hz, inner_sub_left, k1, k2, inner_add_right, k3]
  ring

end Form

variable {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {g : ℂ → ℝ}
  {μ : ℝ → Y → ℝ} {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ}

/-- **The field of a clock at the vortices** is the variation for a normal field, up to a value of
the adjoint equation and to fields that are nearly orthogonal to such variations. -/
theorem IsCurveSetting.exists_clockField_sub (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hg : IsProfile κ g) (hκ : 0 < κ) (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀)
    (hμm : ∀ t y, m₀ ≤ μ t y) (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (hbη : tsupport (fun p : ℝ × Y => clockField he b η p.1 p.2) ⊆ interior Ω) :
    ∃ C c : ℝ, 0 < c ∧ ∀ ρ, 1 ≤ ρ → ∃ U : ℝ → Y → SpinorPair, IsTestField univ U ∧
      (∀ t y, (U t y).fst = 0 ∧ ‖U t y‖ ≤ C / ρ ∧ (clockField he b η t y = 0 → U t y = 0)) ∧
      let A t y := vortexForm he u v g ρ P σ t y + strengthForm e v μ t y
      let φ t y := √(μ t y) • vortexSpinor κ g ρ σ B t y
      let W t y := clockField he b η t y - pathHessian he u (-1) A φ U t y
      ∀ t y, ‖W t y‖ ≤ C * (Real.exp (-(c * (ρ * ‖σ t y‖))) + ρ⁻¹) ∧
        ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) →
          |⟪ρ • W t y + (2 * √(2 / κ)) • mode v e κ g ρ σ (clockNormal he u v σ b η) t y,
            modeValue κ g ρ ‖σ t y‖ (star (normalVector e σ t y w) * imQ (v t y)) w⟫| ≤
              C * (ρ * Real.exp (-(c * (ρ * ‖σ t y‖)))) * ‖w‖ := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hv : HasBoundedDerivs e v := ⟨h.contMDiff, h.exists_norm_pathDerivs_le⟩
  have hv1 := h.dotProduct_self
  have hσ := h.isNormalSection
  obtain ⟨C₀, δ, hC⟩ := hg.exists_radialBounds hκ
  have hQ := hasBoundedDerivs_strengthForm (he := he) hv hμ hm hμm
  let c (t : ℝ) (y : Y) : ℍ[ℝ] := (2 * b t) • imQ fun k => frameCurl he (fun i y => η y i) k y
  have hc : HasBoundedDerivs e c := by
    obtain ⟨M, hM⟩ := hb.continuous.bounded_above_of_compact_support hbc
    exact ((hasBoundedDerivs_time (e := e) hb hM hbc.deriv).prodMk he (hasBoundedDerivs_const he
      (FrameHodge.contMDiff_frameCurl_pi he hη))).comp he
        (Φ := fun x : ℝ × (Fin 3 → ℝ) => (2 * x.1) • imQ x.2)
          ((contDiff_const.mul contDiff_fst).smul (imQCLM.contDiff.comp contDiff_snd))
  let ζ (t : ℝ) (y : Y) : ℝ := (√(2 * κ) * √(μ t y))⁻¹
  have hμ0 (t : ℝ) (y : Y) : 0 < μ t y := hm.trans_le (hμm t y)
  have hζ : HasBoundedDerivs e ζ := hμ.comp_of_pos (he := he) hm hμm
    (F := fun x => (√(2 * κ) * √x)⁻¹) ((contDiffOn_const.mul (contDiffOn_id.sqrt fun x hx =>
      (Set.mem_Ioi.1 hx).ne')).inv fun x hx => by
        have := Real.sqrt_pos.2 (Set.mem_Ioi.1 hx)
        positivity)
  let a (t : ℝ) (y : Y) : ℍ[ℝ] := ζ t y • c t y
  have ha : HasBoundedDerivs e a := (hζ.prodMk he hc).comp he (Φ := fun x : ℝ × ℍ[ℝ] => x.1 • x.2)
    (contDiff_fst.smul contDiff_snd)
  have ha0 (t : ℝ) (y : Y) : (a t y).re = 0 := by simp [a, c, imQ_re]
  let U (ρ t : ℝ) (y : Y) : SpinorPair := WithLp.toLp 2
    (0, Real.exp (g (ρ * ‖σ t y‖ : ℝ)) • (a t y * σ t y * imQ (direction he u y)))
  have hc0 {t : ℝ} {y : Y} (h0 : clockField he b η t y = 0) : c t y = 0 := congrArg WithLp.fst h0
  have hU0 (ρ : ℝ) {t : ℝ} {y : Y} (h0 : clockField he b η t y = 0) : U ρ t y = 0 := by
    simp [U, a, hc0 h0]
  have hU (ρ : ℝ) : IsTestField (interior Ω) (U ρ) := by
    have h1 : tsupport (fun p : ℝ × Y => U ρ p.1 p.2) ⊆
        tsupport fun p : ℝ × Y => clockField he b η p.1 p.2 :=
      closure_mono fun p hp h0 => hp (hU0 ρ h0)
    refine ⟨?_, ?_, h1.trans hbη⟩
    · let L : ℍ[ℝ] →L[ℝ] SpinorPair :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm ∘L .inr ℝ ℍ[ℝ] ℍ[ℝ]
      exact L.contMDiff.comp (contMDiff_exp_smul hg hn hn1 hv hv1 hσ ha ρ)
    · refine HasCompactSupport.intro' (hbc.isCompact.prod isCompact_univ)
        (isClosed_closure.prod isClosed_univ) fun p hp => hU0 ρ ?_
      have h2 : b p.1 = 0 := by
        by_contra h0
        exact hp ⟨subset_tsupport _ h0, mem_univ _⟩
      simp [clockField, h2]
  have hA (ρ : ℝ) (hρ : 0 < ρ) := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ hn hn1
    hv.contMDiff hv1 hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hα (t : ℝ) (y : Y) (r : ℝ) (x : ℍ[ℝ]) : alphaPart (v t y) (direction he u y)
      (pathDeriv e σ t y (r • x)) * imQ (direction he u y) = r • (alphaPart (v t y)
        (direction he u y) (pathDeriv e σ t y x) * imQ (direction he u y)) := by
    rw [(isLinearMap_pathDeriv σ _ _).map_smul]
    simp only [alphaPart, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm r]
  have hN (t : ℝ) (y : Y) : alphaPart (v t y) (direction he u y) (pathDeriv e σ t y (c t y)) *
      imQ (direction he u y) = (2 : ℝ) • clockNormal he u v σ b η t y := by
    rw [hα, ← imQ_mul_alphaPart (hv1 _ _) (hn1 _), mul_smul]
    rfl
  let ι := {x : (ℝ × ℍ[ℝ]) × (ℝ × Y) // 1 ≤ x.1.1 ∧ x.2 ∈ Ω ∧
    imQ (v x.2.1 x.2.2) * x.1.2 = x.1.2 * imQ (direction he u x.2.2)}
  let ρ (i : ι) : ℝ := i.1.1.1
  let w (i : ι) : ℍ[ℝ] := i.1.1.2
  let t (i : ι) : ℝ := i.1.2.1
  let y (i : ι) : Y := i.1.2.2
  let V (i : ι) : SpinorPair := clockField he b η (t i) (y i) - pathHessian he u (-1)
    (fun t y => vortexForm he u v g (ρ i) P σ t y + strengthForm e v μ t y)
      (fun t y => √(μ t y) • vortexSpinor κ g (ρ i) σ B t y) (U (ρ i)) (t i) (y i)
  let z (i : ι) : ℍ[ℝ] := (2 : ℝ) • clockNormal he u v σ b η (t i) (y i)
  have hρ (i : ι) : 1 ≤ ρ i := i.2.1
  have hΩ (i : ι) : (t i, y i) ∈ Ω := i.2.2.1
  have hs (i : ι) : 0 ≤ ‖σ (t i) (y i)‖ := norm_nonneg _
  have e1 : (fun i => (V i).fst - massFactor g (ρ i * ‖σ (t i) (y i)‖) • c (t i) (y i)) =O[⊤]
      fun i => (ρ i)⁻¹ := by
    have h1 := isBigO_pathHessian_fst (κ := κ) (l := ⊤) hg hn hn1 hv hv1 hσ ha hC (t := t) (y := y)
      hρ hμ fun i t y => vortexForm he u v g (ρ i) P σ t y + strengthForm e v μ t y
    refine h1.neg_left.congr_left fun i => ?_
    have h2 : √(2 * κ) * √(μ (t i) (y i)) ≠ 0 :=
      (mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (hμ0 _ _))).ne'
    rw [WithLp.sub_fst, mul_smul, smul_inv_smul₀ h2, sub_smul, one_smul,
      show (clockField he b η (t i) (y i)).fst = c (t i) (y i) from rfl]
    abel
  have e2 : (fun i => (V i).snd + (2 * moveFactor g (ρ i * ‖σ (t i) (y i)‖) * ζ (t i) (y i)) •
      z i) =O[⊤] fun i => (ρ i)⁻¹ := by
    have h1 := isBigO_pathHessian_snd (l := ⊤) hg hn hn1 hv hv1 hσ ha hC hρ hΩ ha0 hQ
      fun i t y => √(μ t y) • vortexSpinor κ g (ρ i) σ B t y
    refine h1.neg_left.congr_left fun i => ?_
    rw [hα, hN, smul_smul, WithLp.sub_snd,
      show (clockField he b η (t i) (y i)).snd = 0 from rfl]
    abel
  have e3 := isBigO_inner_form (l := ⊤) hn hn1 hv hv1 hσ hc (fun t y => by simp [c, imQ_re]) hΩ
    (w := w) fun i => i.2.2.2
  simp only [hN] at e3
  have oc := hc.isBigO ⊤ t y
  have oζ := hζ.isBigO ⊤ t y
  have oσ := (hσ.hasBoundedDerivs.1.isBigO ⊤ t y).norm_left
  have oz : z =O[⊤] fun _ => (1 : ℝ) := (isBigO_alphaPart hn hn1 hv hv1 hσ oc).congr_left
    fun i => hN _ _
  have e4 : (fun i => √(2 / κ) - 2 * ζ (t i) (y i)) =O[⊤] fun i => ‖σ (t i) (y i)‖ ^ 2 := by
    obtain ⟨M, hM⟩ := hμσ
    have h3 : (fun i => √(μ (t i) (y i)) - 1) =O[⊤] fun i => ‖σ (t i) (y i)‖ ^ 2 := by
      refine isBigO_of_le' _ (c := M) fun i => ?_
      have h4 := hM _ (hΩ i)
      have h5 := Real.sqrt_nonneg (μ (t i) (y i))
      have h6 : μ (t i) (y i) - 1 = (√(μ (t i) (y i)) - 1) * (√(μ (t i) (y i)) + 1) := by
        linear_combination -(Real.sq_sqrt (hμ0 (t i) (y i)).le)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine le_trans ?_ h4
      rw [h6, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √(μ (t i) (y i)) + 1)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    refine (((oζ.const_mul_left 2).mul h3).congr_right fun i => one_mul _).congr_left fun i => ?_
    have h4 : √(2 / κ) * √(2 * κ) = 2 := by
      rw [← Real.sqrt_mul (by positivity), show 2 / κ * (2 * κ) = 2 ^ 2 by field_simp,
        Real.sqrt_sq zero_le_two]
    have h5 := Real.sqrt_pos.2 (hμ0 (t i) (y i))
    have h6 : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
    simp only [ζ]
    field_simp
    linear_combination (-√(μ (t i) (y i))) * h4
  have e5 : (fun i => star (normalVector e σ (t i) (y i) (w i)) * imQ (v (t i) (y i))) =O[⊤]
      fun i => ‖w i‖ := by
    have h5 : (fun i => imQ (v (t i) (y i))) =O[⊤] fun _ => (1 : ℝ) :=
      isBigO_of_le _ fun i => by rw [norm_imQ (hv1 _ _), norm_one]
    exact ((isBigO_star (isBigO_normalVector (φ := fun _ => σ) (fun k =>
      (hσ.hasBoundedDerivs.1.pathDeriv he k).isBigO ⊤ t y) (isBigO_of_le _ fun i =>
        (norm_norm _).ge))).mul h5).congr_right fun i => by ring
  obtain ⟨C₁, hC₁, k1⟩ := (isBigO_exp_add_inv hC hρ hs e1 e2 oz oc oζ).exists_nonneg
  obtain ⟨C₂, hC₂, k2⟩ := (isBigO_inner_modeValue hC hρ hs e1 e2 oz hκ oσ e3 e4 e5).exists_nonneg
  obtain ⟨C₃, hC₃⟩ := ha.exists_norm_le []
  replace hC₃ (t : ℝ) (y : Y) : ‖a t y‖ ≤ |C₃| := (hC₃ t y).trans (le_abs_self C₃)
  rw [isBigOWith_top] at k1 k2
  have hC0 := mul_nonneg (abs_nonneg C₃) hC.nonneg
  refine ⟨C₁ + C₂ + |C₃| * C₀, δ, hC.pos, fun r hr => ⟨U r, ⟨(hU r).1, (hU r).2.1,
    subset_univ _⟩, fun s x => ⟨rfl, ?_, hU0 r⟩, ?_⟩⟩
  · have hr0 := zero_lt_one.trans_le hr
    have h1 := hC.radius_mul_exp_le (mul_nonneg hr0.le (norm_nonneg (σ s x)))
    have h2 := mul_le_mul (hC₃ s x) h1 (by positivity) (abs_nonneg C₃)
    rw [le_div_iff₀ hr0, WithLp.norm_toLp_snd, norm_smul, norm_mul, norm_mul, norm_imQ (hn1 x),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    linarith
  · intro A φ W s x
    have hr0 := zero_lt_one.trans_le hr
    have hE := (Real.exp_pos (-(δ * (r * ‖σ s x‖)))).le
    have hE' := add_nonneg hE (inv_nonneg.2 hr0.le)
    by_cases hp : (s, x) ∈ Ω
    · constructor
      · have h1 := k1 ⟨((r, 0), (s, x)), hr, hp, by rw [mul_zero, zero_mul]⟩
        rw [Real.norm_of_nonneg hE'] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hE')
      · intro q hq
        have h1 := k2 ⟨((r, q), (s, x)), hr, hp, hq⟩
        have h2 : (2 : ℝ) • mode v e κ g r σ (clockNormal he u v σ b η) s x =
            modeValue κ g r ‖σ s x‖ (star (normalVector e σ s x
              ((2 : ℝ) • clockNormal he u v σ b η s x)) * imQ (v s x))
                ((2 : ℝ) • clockNormal he u v σ b η s x) := by
          rw [show normalVector e σ s x ((2 : ℝ) • _) = _ from normalVector_smul _ _,
            Quaternion.star_smul, smul_mul_assoc, mode, smul_modeValue]
        rw [norm_mul, norm_mul, norm_norm, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hE,
          ← mul_assoc] at h1
        rw [mul_comm 2, mul_smul, h2]
        refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg hr0.le hE)) (norm_nonneg q))
    · have h0 : clockField he b η s x = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => clockField he b η p.1 p.2)
          (x := (s, x)) fun h1 => hp (interior_subset (hbη h1))
      have hμ' := hμ.comp_of_pos (he := he) hm hμm (F := Real.sqrt)
        (contDiffOn_id.sqrt fun x hx => (Set.mem_Ioi.1 hx).ne')
      have h1 := (hU r).pathHessian (he := he) (A := A) (φ := φ) h.contMDiff_field
        h.field_ne_zero ((hA r hr0).1.add hQ.contMDiff) (hμ'.contMDiff.smul (hA r hr0).2) (-1)
      have hW : W s x = 0 := by
        have h2 := image_eq_zero_of_notMem_tsupport (x := (s, x))
          fun h2 => hp (interior_subset (h1.2.2 h2))
        rw [← sub_zero (0 : SpinorPair)]
        exact congrArg₂ (· - ·) h0 h2
      have h2 : clockNormal he u v σ b η s x = 0 := by
        have h2 := hN s x
        rw [hc0 h0, (isLinearMap_pathDeriv σ _ _).map_zero] at h2
        simpa [alphaPart] using h2.symm
      rw [hW, mode, h2]
      refine ⟨?_, fun q _ => ?_⟩
      · rw [norm_zero]
        positivity
      · have h3 : normalVector e σ s x 0 = 0 := by simp [normalVector]
        rw [h3, star_zero, zero_mul, modeValue]
        simp
        positivity

end SeibergWitten.VortexSurface
