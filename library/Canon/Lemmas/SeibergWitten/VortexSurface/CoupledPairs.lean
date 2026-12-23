/-
Coupled equations on pairs and complex structures.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledEnergy
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Coupled equations on pairs

Two equations are coupled, and there are complex structures on the spaces of their values. The parts
of the equations that are not complex linear are taken away step by step. If the structures commute
with the coupling, then this does not change the energy of the coupling, so the equations stay
bounded below.

## Main result

* `SeibergWitten.VortexSurface.exists_le_of_turned`
-/

open Set
open scoped RealInnerProductSpace

namespace SeibergWitten.VortexSurface

/-- The main part of the energy. -/
private theorem add_sq_le {r n y d l b K' : ℝ} (hr : 0 ≤ r) (hn : 0 ≤ n) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (h1 : d ≤ r + y + n / 8 + (r + n + y) / 50) (h2 : l ≤ r + n + (r + n + y) / 50)
    (h3 : b ≤ (r + n + y) ^ 2 / 50 + K' * (r * (r + (n + y))))
    (h : n ^ 2 + y ^ 2 ≤ r * (n + y) + (y * d / 4 + y * n / 8 + l * d / 8) + b) :
    (n + y) ^ 2 ≤ (8 + 4 * K') * (r * (r + (n + y))) := by
  have i1 : 0 ≤ r * n := by positivity
  have i2 : 0 ≤ r * y := by positivity
  have i3 : 0 ≤ n * y := by positivity
  have i4 := mul_le_mul_of_nonneg_left h1 hy
  have i5 := mul_le_mul h2 h1 hd (by positivity)
  linarith [sq_nonneg (n - y), sq_nonneg r, sq_nonneg n, sq_nonneg y]

/-- The variables are bounded by the energy. -/
private theorem sum_le {K K' γ T S X w L n y : ℝ} (hK' : 0 ≤ K') (hS : 0 ≤ S)
    (hγ1 : γ * (4 + K') ≤ 1 / 2) (hT0 : 0 ≤ T) (hT : n + y ≤ T) (h : S = w + L + X + (n + y))
    (hX : X ≤ 2 * ((K + 1) * T + γ * S)) (hw : w ≤ K' * T + γ * S) (hL : L ≤ K' * (T + w) + γ * S) :
    S ≤ 2 * (2 * K' + K' ^ 2 + 2 * K + 4) * T := by
  have i1 := mul_le_mul_of_nonneg_left hw hK'
  have i2 := mul_le_mul_of_nonneg_right hγ1 hS
  linarith

/-- The energy of coupled equations on pairs, in terms of numbers. -/
private theorem exists_le_of_numbers {K : ℝ} (hK : 0 ≤ K) : ∃ ε > 0, ∀ K' ≥ 0, ∃ γ > 0, ∃ C, 0 ≤ C ∧
    ∀ {r n y a w d l L v : ℝ}, 0 ≤ r → 0 ≤ n → 0 ≤ y → 0 ≤ a → 0 ≤ w → 0 ≤ d → 0 ≤ L →
      let S := w + L + (a + d) + (n + y)
      d ≤ r + y + n / 8 + ε * (a + d) + γ * S → l ≤ r + n + γ * S →
      v ≤ K' * r + K * (n + y) + γ * S → w ≤ K' * (r + n + y) + γ * S →
      L ≤ K' * (r + n + y + w) + γ * S →
      a ≤ K * n + ε * (a + d) →
      n ^ 2 + y ^ 2 ≤ r * (n + y) + (y * d / 4 + y * n / 8 + l * d / 8) +
        (ε * ((v + y + l) * (a + d)) + γ * S ^ 2) → n + y + w + a ≤ C * r := by
  obtain ⟨ε, hε, hε1⟩ : ∃ ε > 0, ε * (2 * (K + 3) ^ 2) = 1 / 100 :=
    ⟨1 / 100 / (2 * (K + 3) ^ 2), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have hε2 : ε * (2 * ((K + 3) * (K + 2))) ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left (by linarith) hε.le).trans_eq hε1
  have hε3 : ε * (2 * (K + 2)) ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (K + 2)]) hε.le).trans hε2
  have hε4 : ε ≤ 1 / 4 := by linarith [mul_nonneg hε.le hK]
  refine ⟨ε, hε, fun K' hK' => ?_⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 2 * K' + K' ^ 2 + 2 * K + 4 := ⟨_, rfl⟩
  have hC₁1 : 4 + K' ≤ C₁ := by linarith [sq_nonneg K']
  have hC₁0 : 0 < C₁ := by linarith
  obtain ⟨γ, hγ, hγ1⟩ : ∃ γ > 0, γ * (4 * C₁ ^ 2) = 1 / 100 :=
    ⟨1 / 100 / (4 * C₁ ^ 2), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have hγ2 : γ * C₁ ≤ 1 / 1200 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 3 ≤ C₁) (by positivity : 0 ≤ γ * C₁)
    linarith
  refine ⟨γ, hγ, 2 * C₁ * (2 + 2 * (8 + 4 * K')), by positivity,
    fun {r n y a w d l L v} hr hn hy ha hw hd hL => ?_⟩
  intro S h1 h2 h3 h4 h5 h6 h7
  obtain ⟨T, hT⟩ : ∃ T, T = r + n + y := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ by positivity
  have hS0 : 0 ≤ S := by positivity
  obtain ⟨X, hX⟩ : ∃ X, X = a + d := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ by positivity
  have k1 := mul_nonneg hK hr
  have k2 := mul_nonneg hK hn
  have k3 := mul_nonneg hK hy
  -- all variables are bounded by `T`
  have h8 : X ≤ 2 * ((K + 1) * T + γ * S) := by
    have := mul_le_mul_of_nonneg_right hε4 hX0
    rw [hT]
    rw [← hX] at h1 h6
    linarith
  have h9 : S ≤ 2 * C₁ * T := by
    rw [← hT] at h4 h5
    exact hC₁ ▸ sum_le (n := n) (y := y) hK' hS0
      ((mul_le_mul_of_nonneg_left hC₁1 hγ.le).trans (by linarith)) hT0 (by linarith) (by rw [hX])
      h8 h4 h5
  have h10 : γ * S ≤ T / 600 := by
    have := mul_le_mul_of_nonneg_left h9 hγ.le
    have := mul_le_mul_of_nonneg_right hγ2 hT0
    linarith
  have h11 : γ * S ^ 2 ≤ T ^ 2 / 100 := by
    have i1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 h9 2) hγ.le
    rwa [show γ * (2 * C₁ * T) ^ 2 = γ * (4 * C₁ ^ 2) * T ^ 2 by ring, hγ1, one_div_mul_eq_div]
      at i1
  have h12 : X ≤ 2 * (K + 2) * T := by linarith
  have h13 : ε * X ≤ T / 100 := by
    have i1 := mul_le_mul_of_nonneg_left h12 hε.le
    have i2 := mul_le_mul_of_nonneg_right hε3 hT0
    linarith
  have h14 : d ≤ r + y + n / 8 + T / 50 := by
    rw [← hX] at h1
    linarith
  have h15 : l ≤ r + n + T / 50 := by linarith
  have h16 : v + y + l ≤ K' * r + (K + 3) * T := by
    rw [hT] at h10 h15 ⊢
    linarith
  -- the energy
  have h17 : ε * ((v + y + l) * X) ≤ T ^ 2 / 100 + K' * (r * T) := by
    have i1 := mul_le_mul h16 h12 hX0 (by positivity)
    have i2 := mul_le_mul_of_nonneg_left i1 hε.le
    have i3 := mul_le_mul_of_nonneg_right hε3 (by positivity : 0 ≤ K' * (r * T))
    have i4 := mul_le_mul_of_nonneg_right hε2 (sq_nonneg T)
    have i6 : 0 ≤ K' * (r * T) := by positivity
    linarith
  have h20 : (n + y) ^ 2 ≤ (8 + 4 * K') * (r * (r + (n + y))) := by
    rw [← hX] at h7
    rw [hT] at h11 h17 h14 h15
    refine add_sq_le hr hn hy hd h14 h15 ?_ h7
    rw [← add_assoc r n y]
    linarith
  have h21 := mul_le_of_mul_sq_le le_rfl (by positivity) hr (by positivity)
    ((one_mul _).trans_le h20)
  rw [one_mul] at h21
  have h22 : T ≤ (2 + 2 * (8 + 4 * K')) * r := by linarith
  have h23 := mul_le_mul_of_nonneg_left h22 (by positivity : 0 ≤ 2 * C₁)
  have h24 : n + y + w + a ≤ S := by
    change _ ≤ w + L + (a + d) + (n + y)
    linarith
  linarith

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {J₁ : E →ₗᵢ[ℝ] E} {J₂ : F →ₗᵢ[ℝ] F}

/-- Complex structures are antisymmetric. -/
private theorem inner_turn (hJ : ∀ x, J₁ (J₁ x) = -x) (x y : E) : ⟪J₁ x, y⟫ = -⟪x, J₁ y⟫ := by
  rw [← J₁.inner_map_map x, hJ, inner_neg_right, neg_neg]

/-- The energy of coupled equations on pairs. -/
private theorem inner_sub_inner_eq (hJ₁ : ∀ x, J₁ (J₁ x) = -x) (hJ₂ : ∀ x, J₂ (J₂ x) = -x) (z : ℝ)
    (D D' u u' : E) (L L' m m' B Q : F) :
    ⟪L + m - (z / 2) • (L + m + J₂ (L' + m')) + z • B + Q, m⟫ -
      ⟪D - u - (z / 2) • (D - u + J₁ (D' - u')), u⟫ =
      (1 - z / 2) * (‖m‖ ^ 2 + ‖u‖ ^ 2 + (⟪L, m⟫ - ⟪D, u⟫)) +
      z / 2 * (‖m'‖ ^ 2 + ‖u'‖ ^ 2 + (⟪L', m'⟫ - ⟪D', u'⟫) + ⟪L' + m', J₂ m - m'⟫ -
        ⟪D' - u', J₁ u - u'⟫) + z * ⟪B, m⟫ + ⟪Q, m⟫ := by
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_turn hJ₁, inner_turn hJ₂,
    inner_sub_right, ← real_inner_self_eq_norm_sq]
  ring


/-- **Coupled equations on pairs are bounded below by their energy**, for the values `D`, `L` and
the coupling terms `u`, `m`. The terms `D'`, `L'`, `u'`, `m'` belong to the turned variables. The
part of the equations that is not complex linear is taken away with the factor `z`, except for the
term `B`. The sizes of the variables are `a` and `w`. -/
theorem exists_le_of_turned {K : ℝ} (hK : 0 ≤ K) : ∃ ε > 0, ∀ K' ≥ 0, ∃ γ > 0, ∃ C, 0 ≤ C ∧
    ∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] {J₁ : E →ₗᵢ[ℝ] E} {J₂ : F →ₗᵢ[ℝ] F}, (∀ x, J₁ (J₁ x) = -x) →
      (∀ x, J₂ (J₂ x) = -x) → ∀ {z : ℝ}, z ∈ Icc 0 1 → ∀ {D D' u u' : E} {L L' m m' B Q : F}
      {a w l v : ℝ}, 0 ≤ a → 0 ≤ w → 0 ≤ l → 0 ≤ v →
      let X := D - u - (z / 2) • (D - u + J₁ (D' - u'))
      let Y := L + m - (z / 2) • (L + m + J₂ (L' + m')) + z • B + Q
      let S := w + ‖L‖ + (a + ‖D‖) + (‖m‖ + ‖u‖)
      ‖D' - J₁ D‖ ≤ ‖m‖ / 16 + ε * (a + ‖D‖) + γ * S → ‖J₁ u - u'‖ ≤ γ * S →
      ‖J₂ m - m'‖ ≤ γ * S → ‖L' - J₂ L‖ ≤ K' * w → ‖B‖ ≤ K' * w → ‖Q‖ ≤ K' * w →
      l ≤ ‖Y‖ + ‖m‖ + γ * S → v ≤ K' * ‖Y‖ + K * (‖m‖ + ‖u‖) + γ * S →
      w ≤ K' * (‖Y‖ + ‖m‖ + ‖u‖) + γ * S → a ≤ K * ‖m‖ + ε * (a + ‖D‖) →
      |⟪L, m⟫ - ⟪D, u⟫| ≤ ‖u‖ * ‖D‖ / 4 + ‖u‖ * ‖m‖ / 8 + l * ‖D‖ / 8 +
        ε * ((v + ‖u‖ + l) * (a + ‖D‖)) + γ * S ^ 2 →
      |⟪L', m'⟫ - ⟪D', u'⟫| ≤ ‖u'‖ * ‖D'‖ / 4 + ‖u'‖ * ‖m'‖ / 8 + l * ‖D'‖ / 8 +
        ε * ((v + ‖u'‖ + l) * (a + ‖D'‖)) + γ * S ^ 2 →
      |⟪B, m⟫| ≤ γ * S ^ 2 → -(γ * S ^ 2) ≤ ⟪Q, m⟫ →
        ‖m‖ + ‖u‖ + w + a ≤ C * (‖X‖ + ‖Y‖) := by
  obtain ⟨ε₀, hε₀, h0⟩ := exists_le_of_numbers hK
  refine ⟨ε₀ / 2, by positivity, fun K' hK' => ?_⟩
  obtain ⟨γ₀, hγ₀, C, hC, h0⟩ := h0 (1 + 3 * K') (by positivity)
  obtain ⟨γ, hγ, hγ1, hγ2⟩ : ∃ γ > 0, γ ≤ 1 ∧ γ * (K' + 12 + ε₀) ≤ γ₀ :=
    ⟨min 1 (γ₀ / (K' + 12 + ε₀)), by positivity, min_le_left _ _,
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨γ, hγ, C, hC, fun {E F _ _ _ _ J₁ J₂} hJ₁ hJ₂ {z} hz {D D' u u' L L' m m' B Q a w l v} ha
    hw hl hv => ?_⟩
  intro X Y S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  obtain ⟨r, hr⟩ : ∃ r, r = ‖X‖ + ‖Y‖ := ⟨_, rfl⟩
  have hrX : ‖X‖ ≤ r := hr ▸ le_add_of_nonneg_right (norm_nonneg _)
  have hrY : ‖Y‖ ≤ r := hr ▸ le_add_of_nonneg_left (norm_nonneg _)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hrX
  obtain ⟨d, hd⟩ : ∃ d, d = ‖D‖ + ‖D' - J₁ D‖ := ⟨_, rfl⟩
  have hdD : ‖D‖ ≤ d := hd ▸ le_add_of_nonneg_right (norm_nonneg _)
  have hdD' : ‖D'‖ ≤ d := by
    have := norm_add_le (D' - J₁ D) (J₁ D)
    rw [sub_add_cancel, J₁.norm_map] at this
    linarith
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hdD
  have hn := norm_nonneg m
  have hy := norm_nonneg u
  have hL := norm_nonneg L
  have hz1 : |z / 2| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by linarith [hz.1])]
    linarith [hz.2]
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = w + ‖L‖ + (a + d) + (‖m‖ + ‖u‖) := ⟨_, rfl⟩
  have hS : S ≤ S₀ := by
    change w + ‖L‖ + (a + ‖D‖) + (‖m‖ + ‖u‖) ≤ _
    linarith
  have hS0 : 0 ≤ S := by positivity
  obtain ⟨e, he⟩ : ∃ e, e = γ * S := ⟨_, rfl⟩
  have he0 : 0 ≤ e := he ▸ by positivity
  have heS : e ≤ γ * S₀ := he ▸ mul_le_mul_of_nonneg_left hS hγ.le
  have he1 : e ≤ S₀ := heS.trans (mul_le_of_le_one_left (hS0.trans hS) hγ1)
  rw [← he] at h1 h2 h3 h7 h8 h9
  -- the sizes of the values
  have k1 : ‖D‖ ≤ r + ‖u‖ + (‖D' - J₁ D‖ + e) / 2 := by
    have i1 : D = X + u + (z / 2) • (J₁ (D' - J₁ D) + J₁ (J₁ u - u')) := by
      have i2 : J₁ (D' - J₁ D) + J₁ (J₁ u - u') = D - u + J₁ (D' - u') := by
        simp only [map_sub, hJ₁]
        abel
      rw [i2]
      change D = D - u - _ + u + _
      abel
    have i3 : ‖(z / 2) • (J₁ (D' - J₁ D) + J₁ (J₁ u - u'))‖ ≤ 1 / 2 * (‖D' - J₁ D‖ + e) := by
      rw [norm_smul]
      refine mul_le_mul hz1 ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
      rw [J₁.norm_map, J₁.norm_map]
      linarith
    rw [i1]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) i3).trans ?_)
    rw [← i1]
    linarith
  have k2 : ‖L‖ ≤ r + ‖m‖ + (K' * w + e) / 2 + 2 * (K' * w) := by
    have i1 : L = Y - m + (z / 2) • (J₂ (L' - J₂ L) - J₂ (J₂ m - m')) - z • B - Q := by
      have i2 : J₂ (L' - J₂ L) - J₂ (J₂ m - m') = L + m + J₂ (L' + m') := by
        simp only [map_sub, map_add, hJ₂]
        abel
      rw [i2]
      change L = L + m - _ + _ + _ - m + _ - _ - _
      abel
    have i3 : ‖(z / 2) • (J₂ (L' - J₂ L) - J₂ (J₂ m - m'))‖ ≤ 1 / 2 * (K' * w + e) := by
      rw [norm_smul]
      refine mul_le_mul hz1 ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
      rw [J₂.norm_map, J₂.norm_map]
      linarith
    have i4 : ‖z • B‖ ≤ K' * w := by
      rw [norm_smul, Real.norm_of_nonneg hz.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans h5
    rw [i1]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) i3)) i4)) h6).trans ?_)
    linarith
  -- the energy
  obtain ⟨P, hP⟩ : ∃ P, P = γ * S₀ * S₀ := ⟨_, rfl⟩
  have hS₀0 : 0 ≤ S₀ := hS0.trans hS
  have heP : e * S₀ ≤ P := hP ▸ mul_le_mul_of_nonneg_right heS hS₀0
  have hP0 : 0 ≤ P := hP ▸ by positivity
  have hSP : γ * S ^ 2 ≤ P := by
    rw [hP, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hS 2) hγ.le
  have he {x : ℝ} (hx : x ≤ S₀) : e * x ≤ P := (mul_le_mul_of_nonneg_left hx he0).trans heP
  have hw1 := mul_nonneg hK' hw
  have hn1 : ‖m‖ ≤ S₀ := by linarith
  have hy1 : ‖u‖ ≤ S₀ := by linarith
  have hd1 : a + d ≤ S₀ := by linarith
  have hm' : |‖m‖ - ‖m'‖| ≤ e := by
    rw [← J₂.norm_map m]
    exact (abs_norm_sub_norm_le _ _).trans h3
  have hu' : |‖u‖ - ‖u'‖| ≤ e := by
    rw [← J₁.norm_map u]
    exact (abs_norm_sub_norm_le _ _).trans h2
  rw [abs_le] at hm' hu'
  have hsq {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (hxS : x ≤ S₀) (h : x - x' ≤ e) :
      x ^ 2 - 2 * P ≤ x' ^ 2 := by
    have i1 := he hxS
    rcases le_total x e with i2 | i2
    · have := mul_le_mul_of_nonneg_right i2 hx
      linarith [sq_nonneg x']
    · have := pow_le_pow_left₀ (sub_nonneg.2 i2) (by linarith : x - e ≤ x') 2
      linarith [sq_nonneg e]
  have k3 := hsq hn (norm_nonneg m') hn1 (by linarith)
  have k4 := hsq hy (norm_nonneg u') hy1 (by linarith)
  have k5 : |⟪L' + m', J₂ m - m'⟫| ≤ (3 + K') * P := by
    have i1 : ‖L' + m'‖ ≤ (3 + K') * S₀ := by
      have i2 := norm_add_le (L' - J₂ L) (J₂ L)
      rw [sub_add_cancel, J₂.norm_map] at i2
      have i3 := mul_le_mul_of_nonneg_left (by linarith : w ≤ S₀) hK'
      linarith [norm_add_le L' m']
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul i1 h3 (norm_nonneg _)
      (by positivity)).trans ?_)
    have := mul_le_mul_of_nonneg_left heP (by positivity : 0 ≤ 3 + K')
    linarith
  have k6 : |⟪D' - u', J₁ u - u'⟫| ≤ 3 * P := by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul ((norm_sub_le _ _).trans
      (by linarith : _ ≤ 3 * S₀)) h2 (norm_nonneg _) (by positivity)).trans ?_)
    linarith
  obtain ⟨N, hN⟩ : ∃ N, N = ‖m‖ ^ 2 + ‖u‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, Q₀ = ‖u‖ * d / 4 + ‖u‖ * ‖m‖ / 8 + l * d / 8 +
    ε₀ / 2 * ((v + ‖u‖ + l) * (a + d)) := ⟨_, rfl⟩
  have k7 : |⟪L, m⟫ - ⟪D, u⟫| ≤ Q₀ + P := by
    refine h11.trans (add_le_add ?_ hSP)
    rw [hQ₀]
    gcongr
  have k8 : |⟪L', m'⟫ - ⟪D', u'⟫| ≤ Q₀ + (2 + ε₀) * P := by
    have i0 : ‖u'‖ ≤ ‖u‖ + e := by linarith
    have i1 : ‖u'‖ * ‖D'‖ ≤ (‖u‖ + e) * d := mul_le_mul i0 hdD' (norm_nonneg _) (by positivity)
    have i2 : ‖u'‖ * ‖m'‖ ≤ (‖u‖ + e) * (‖m‖ + e) :=
      mul_le_mul i0 (by linarith) (norm_nonneg _) (by positivity)
    have i3 : l * ‖D'‖ ≤ l * d := mul_le_mul_of_nonneg_left hdD' hl
    have i4 : (v + ‖u'‖ + l) * (a + ‖D'‖) ≤ (v + ‖u‖ + l) * (a + d) + P := by
      have := he hd1
      refine (mul_le_mul (by linarith : _ ≤ v + ‖u‖ + l + e) (by linarith : _ ≤ a + d)
        (by positivity) (by positivity)).trans ?_
      linarith
    have i5 := mul_le_mul_of_nonneg_left i4 (by positivity : 0 ≤ ε₀ / 2)
    have i6 := he (by linarith : d ≤ S₀)
    have i7 := he hy1
    have i8 := he hn1
    have i9 := he he1
    have i10 := mul_nonneg hε₀.le hP0
    rw [hQ₀]
    linarith
  have k9 : N ≤ r * (‖m‖ + ‖u‖) + Q₀ + (K' + 12 + ε₀) * P := by
    have i1 := inner_sub_inner_eq hJ₁ hJ₂ z D D' u u' L L' m m' B Q
    have i2 : ⟪Y, m⟫ - ⟪X, u⟫ ≤ r * (‖m‖ + ‖u‖) := by
      have j1 := (abs_le.1 (abs_real_inner_le_norm Y m)).2
      have j2 := (abs_le.1 (abs_real_inner_le_norm X u)).1
      have j3 := mul_le_mul_of_nonneg_right hrY hn
      have j4 := mul_le_mul_of_nonneg_right hrX hy
      linarith
    have hc := mul_nonneg (by positivity : 0 ≤ K' + ε₀) hP0
    have i3 : N - Q₀ - P ≤ ‖m‖ ^ 2 + ‖u‖ ^ 2 + (⟪L, m⟫ - ⟪D, u⟫) := by
      linarith [(abs_le.1 k7).1]
    have i4 : N - Q₀ - (K' + 12 + ε₀) * P ≤ ‖m'‖ ^ 2 + ‖u'‖ ^ 2 + (⟪L', m'⟫ - ⟪D', u'⟫) +
        ⟪L' + m', J₂ m - m'⟫ - ⟪D' - u', J₁ u - u'⟫ := by
      linarith [(abs_le.1 k8).1, (abs_le.1 k5).1, (abs_le.1 k6).2]
    have i5 := mul_le_mul_of_nonneg_left i3 (by linarith [hz.2] : 0 ≤ 1 - z / 2)
    have i6 := mul_le_mul_of_nonneg_left i4 (by linarith [hz.1] : 0 ≤ z / 2)
    have i7 : -P ≤ z * ⟪B, m⟫ := by
      have j1 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (h13.trans hSP)) hz.1
      have j2 := mul_le_of_le_one_left hP0 hz.2
      linarith
    have i8 : z * ((K' + 12 + ε₀) * P) ≤ (K' + 12 + ε₀) * P :=
      mul_le_of_le_one_left (by positivity) hz.2
    have i9 := mul_nonneg hz.1 hP0
    change ⟪Y, m⟫ - ⟪X, u⟫ = _ at i1
    linarith
  have hγP : (K' + 12 + ε₀) * P ≤ γ₀ * S₀ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hγ2 (sq_nonneg S₀)
    rw [hP]
    linarith
  have hγe : 12 * e ≤ γ₀ * S₀ := by
    have i1 := mul_le_mul_of_nonneg_right hγ2 hS₀0
    have i2 := mul_nonneg (by positivity : 0 ≤ γ * (K' + ε₀)) hS₀0
    linarith
  have had : 0 ≤ ε₀ * (a + d) := by positivity
  have haD : ε₀ / 2 * (a + ‖D‖) ≤ ε₀ * (a + d) / 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : a + ‖D‖ ≤ a + d) hε₀.le
    linarith
  have j1 := mul_nonneg hK' hr0
  have j2 := mul_nonneg hK' hn
  have j3 := mul_nonneg hK' hy
  have j4 := mul_le_mul_of_nonneg_left hrY hK'
  have k10 := h0 (l := l) (v := v) hr0 hn hy ha hw hd0 hL
  rw [← hS₀] at k10
  rw [← hr]
  refine (k10 ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans_eq' (by ring)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [← hN]
    have j5 : 0 ≤ ε₀ * ((v + ‖u‖ + l) * (a + d)) := by positivity
    linarith

end SeibergWitten.VortexSurface
