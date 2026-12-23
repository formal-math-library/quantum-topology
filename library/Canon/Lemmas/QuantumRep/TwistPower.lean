/-
Powers of the Dehn twist of the torus, detected by a linear functional on the skein module of
`ℝ³`.
-/
import Canon.Lemmas.QuantumRep.TwistFunctional
import Canon.Lemmas.Skein.LinkingFunctional
import Canon.Lemmas.Skein.TorusSlopeLinking

/-!
# Powers of the Dehn twist of the torus

The `k`-th power of the Dehn twist `(z, w) ↦ (z * w, w)` of the torus is `(z, w) ↦ (z * w ^ k, w)`;
it maps the longitude, of slope `(0, 1)`, onto the curve of slope `(k, 1)`.  Hence a linear
functional on the skein module of `ℝ³` which tells apart the images in `ℝ³` of the bands over
these two curves shows that the quantum representation does not send the `k`-th power of the
class of the Dehn twist to the identity.

The band over the curve of slope `(k, 1)`, seen in `ℝ³`, has one component and total self-linking
number `k` modulo `4`.  So a functional with the values `δ ^ c * κ ^ σ` of
`Skein.linkingValue`, where `κ = -A³` has order `4` when `A ^ 12 = 1` and `A ^ 6 ≠ 1`, detects
every power of the Dehn twist whose exponent is not divisible by `4`
(`QuantumRep.rep_torus_twist_pow_ne_one_of_linkingValue`).
-/

open Set Function
open scoped Manifold ContDiff

namespace QuantumRep

/-- The `k`-th power of the matrix of the Dehn twist. -/
theorem twistMatrix_pow (k : ℕ) : (Torus.twistMatrix ^ k).1 = !![1, (k : ℤ); 0, 1] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    simp [Torus.twistMatrix, add_comm]

/-- The `k`-th power of the Dehn twist in coordinates: `(z, w) ↦ (z * w ^ k, w)`. -/
theorem slDiffeo_twistMatrix_pow_apply
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (k : ℕ)
    (x : Circle × Circle) :
    (Torus.slDiffeo o (Torus.twistMatrix ^ k) : Circle × Circle ≃ₜ Circle × Circle) x =
      (x.1 * x.2 ^ k, x.2) := by
  rw [Torus.slDiffeo_apply, twistMatrix_pow]
  simp

/-- The `k`-th power of the Dehn twist of the torus maps the band over the curve of slope
`(0, 1)` onto the band over the curve of slope `(k, 1)`, at the same heights. -/
theorem image_twist_pow_torusCurve_prod_Icc
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (k : ℕ) (a b : ℝ) :
    Prod.map (Torus.slDiffeo o (Torus.twistMatrix ^ k) : Circle × Circle ≃ₜ Circle × Circle)
        id '' (Skein.torusCurve 0 1 ×ˢ Icc a b) = Skein.torusCurve k 1 ×ˢ Icc a b := by
  rw [prodMap_image_prod, image_id]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨z, ?_⟩
    rw [slDiffeo_twistMatrix_pow_apply]
    simp
  · rintro ⟨z, rfl⟩
    refine ⟨(z ^ (0 : ℤ), z ^ (1 : ℤ)), ⟨z, rfl⟩, ?_⟩
    rw [slDiffeo_twistMatrix_pow_apply]
    simp

/-- **Powers of the Dehn twist of the torus, detected by a functional.**  Let `Λ` be a linear
functional on the skein module of `ℝ³` which takes different values on the images, under the
embedding `Skein.TorusChart.thickTorusEmbedding` of the thickened torus, of the bands of height
`[-1, 1]` over the curves of slope `(0, 1)` and `(k, 1)`.  Then the quantum representation does
not send the class of the `k`-th power of the Dehn twist `(z, w) ↦ (z * w, w)` to the
identity. -/
theorem rep_torus_twist_pow_ne_one_of_functional {A : ℂˣ} (k : ℕ)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)
    (hΛ : ∀ N N' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (N : Set (EuclideanSpace ℝ (Fin 3))) =
        Skein.TorusChart.thickTorusEmbedding '' (Skein.torusCurve 0 1 ×ˢ Icc (-1 : ℝ) 1) →
      (N' : Set (EuclideanSpace ℝ (Fin 3))) =
        Skein.TorusChart.thickTorusEmbedding '' (Skein.torusCurve k 1 ×ˢ Icc (-1 : ℝ) 1) →
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) ≠
        Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N')) :
    rep Surface.torusOrientation ∅ A c d
      ((QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix) :
        Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) ^ k) ≠ 1 := by
  have e : ((QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix) :
      Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) ^ k) =
      QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation (Torus.twistMatrix ^ k)) := by
    rw [map_pow]
    rfl
  rw [e]
  obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_zero_left.2 isUnit_one : IsCoprime (0 : ℤ) 1) (a := -1) (b := 1) (by norm_num)
  refine rep_mk_ne_one_of_functional
    (Torus.slDiffeo Surface.torusOrientation (Torus.twistMatrix ^ k))
    Skein.TorusChart.contMDiff_thickTorusEmbedding
    Skein.TorusChart.injective_thickTorusEmbedding
    Skein.TorusChart.preserves_thickTorusEmbedding Λ K fun N N' hN hN' => ?_
  rw [hK] at hN hN'
  rw [image_twist_pow_torusCurve_prod_Icc] at hN'
  exact hΛ N N' hN hN'

/-- **Powers of the Dehn twist of the torus act non-trivially.**  Let `A ^ 12 = 1` and
`A ^ 6 ≠ 1`, and let `Λ` be a linear functional on the skein module of `ℝ³` whose value on the
class of a framed link with `c` components and total self-linking number `σ` modulo `4` is
`δ ^ c * κ ^ σ`, with `δ = -A² - A⁻²` and `κ = -A³`.  Then the quantum representation does not
send the `k`-th power of the class of the Dehn twist of the torus to the identity, for any `k`
not divisible by `4`. -/
theorem rep_torus_twist_pow_ne_one_of_linkingValue {A : ℂˣ} (hA : A ^ 12 = 1)
    (hA6 : (A : ℂ) ^ 6 ≠ 1) {k : ℕ} (hk : ¬4 ∣ k)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)
    (hΛ : ∀ N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) =
        Skein.linkingValue ℂ A 1 N) :
    rep Surface.torusOrientation ∅ A c d
      ((QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix) :
        Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) ^ k) ≠ 1 := by
  have hab : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have ha12 : (A : ℂ) ^ 12 = 1 := by
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) hA
    simpa using h
  have hκ : ((Skein.linkingUnit ℂ A 1 : ℂˣ) : ℂ) = -(A : ℂ) ^ 3 := by
    simp [Skein.linkingUnit]
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have h4 : (A : ℂ) ^ 4 = -1 := by
      linear_combination (-(A : ℂ) ^ 2) * h0 - ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * hab
    have h12 : (A : ℂ) ^ 12 = -1 := by
      have e : (A : ℂ) ^ 12 = ((A : ℂ) ^ 4) ^ 3 := by ring
      rw [e, h4]
      norm_num
    rw [ha12] at h12
    norm_num at h12
  have hκ2 : (-(A : ℂ) ^ 3) ^ 2 ≠ 1 := by
    intro h
    exact hA6 (by linear_combination h)
  have hκ4 : (-(A : ℂ) ^ 3) ^ 4 = 1 := by linear_combination ha12
  refine rep_torus_twist_pow_ne_one_of_functional k c d Λ fun N N' hN hN' => ?_
  rw [hΛ, hΛ]
  unfold Skein.linkingValue
  rw [Skein.numComponents_of_coe_eq_torusCurve (p := 0) (q := 1) isCoprime_one_right hN,
    Skein.numComponents_of_coe_eq_torusCurve (p := k) (q := 1) isCoprime_one_right hN',
    Skein.selfLinking_of_coe_eq_longitude hN, Skein.selfLinking_of_coe_eq_slope hN',
    ZMod.val_zero, ZMod.val_natCast, hκ, pow_zero]
  intro heq
  have h1 : (-(A : ℂ) ^ 3) ^ (k % 4) = 1 := (mul_left_cancel₀ (pow_ne_zero 1 hδ) heq).symm
  have hr : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h <;> rw [h] at h1
  · exact hκ2 (by rw [pow_one] at h1; rw [h1]; norm_num)
  · exact hκ2 h1
  · have h2 : -(A : ℂ) ^ 3 = 1 := by
      have e : (-(A : ℂ) ^ 3) ^ 4 = (-(A : ℂ) ^ 3) ^ 3 * -(A : ℂ) ^ 3 := by ring
      rw [e, h1, one_mul] at hκ4
      exact hκ4
    exact hκ2 (by rw [h2]; norm_num)

end QuantumRep
