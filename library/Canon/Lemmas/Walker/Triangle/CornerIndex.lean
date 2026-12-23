/-
The index near a corner of the sweep, for a first side in general position.
-/
import Canon.Lemmas.Walker.Exchange.StratifiedFamily
import Canon.Lemmas.Walker.Perturbation.CentralMoved
import Canon.Lemmas.Walker.Triangle.Corner
import Canon.Lemmas.Walker.Turning.Unmoved

/-!
# The index near a corner of the sweep

In the sweep a common character of the two sides runs along a line.  It may end at a corner, where
its values at the generators of one handle are `1` and `-1`.  Let the first side be in general
position there.  Shortly before the corner the index of the first side and the line of the second
side is then the average of the indices at the corner for the two handlebodies on which one of the
generators is trivial.

## Main result

* `ComparisonTheorems.Walker.eventually_two_mul_lineIndex_corner`
-/

open Complex Set Function Filter SU2Rep
open Matrix (unitaryGroup specialUnitaryGroup)
open scoped Real Topology ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {F Γ G : Type*} [Group F] [Group Γ] [Group G] {a b : Fin g → F}

/-- The turns of the signs `-e` and `e`. -/
theorem eq_zero_and_abs_eq_half {e x y : ℝ} (he : |e| = 1) (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2)
    (h₁ : (Circle.exp (2 * π * x) : ℂ) = -e) (h₂ : (Circle.exp (2 * π * y) : ℂ) = e) :
    x = 0 ∧ |y| = 1 / 2 ∨ |x| = 1 / 2 ∧ y = 0 := by
  have hcos : ∀ {t r : ℝ}, (Circle.exp (2 * π * t) : ℂ) = r → Real.cos (2 * π * t) = r := by
    intro t r h
    have h1 := congrArg re h
    rwa [Circle.coe_exp, exp_ofReal_mul_I_re, ofReal_re] at h1
  have h0 : ∀ {t : ℝ}, |t| ≤ 1 / 2 → Real.cos (2 * π * t) = 1 → t = 0 := fun {t} ht h => by
    have h1 := abs_le.1 ht
    have h2 := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).1 h
    exact (mul_eq_zero.1 h2).resolve_left Real.two_pi_pos.ne'
  have h3 : ∀ {t : ℝ}, |t| ≤ 1 / 2 → Real.cos (2 * π * t) = -1 → |t| = 1 / 2 := fun {t} ht h => by
    have h1 : |t| - 1 / 2 = 0 := h0 (abs_le.2 ⟨by linarith [abs_nonneg t], by linarith⟩) (by
      rw [mul_sub, show 2 * π * (1 / 2) = π by ring, Real.cos_sub_pi, ← abs_of_pos Real.two_pi_pos,
        ← abs_mul, Real.cos_abs, h, neg_neg])
    linarith
  have h₁ := hcos (r := -e) (by rw [h₁]; push_cast; rfl)
  have h₂ := hcos h₂
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
  · exact .inr ⟨h3 hx h₁, h0 hy h₂⟩
  · exact .inl ⟨h0 hx (by rw [h₁, neg_neg]), h3 hy h₂⟩

variable {B : FreeGroupBasis (Fin g ⊕ Fin g) F} (ha : a = fun i => B (.inl i))
  (hb : b = fun i => B (.inr i)) {p : F →* Γ} (hp : Surjective p)
  (hR : p (SU2Rep.commutatorProd a b g) = 1) {j : Γ →* G} (hj : Surjective j)
  (x : FreeGroupBasis (Fin g) G)
  (hdet : ∀ y : Additive G →+ ℝ, (∀ i, y (.ofMul (j (p (b i)))) = 0) → y = 0) {m : ℕ}
  {T : Fin m → HandleCurve Γ g} {s : Fin m → ℝ} {k : Fin g} {e : ℝ} (he : |e| = 1)
  (hgood : ∀ χ : Γ →* Circle,
    abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
    (∃ γ, (χ γ : ℂ) ^ 2 ≠ 1) → (χ (p (a k)) : ℂ) = -e → (χ (p (b k)) : ℂ) = e →
    (∀ i, i ≠ k → (χ (p (b i)) : ℂ) = 1) →
    ∀ z ∈ normalVectors
      (twistProd T s '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) χ,
      (∀ i, i ≠ k → z (p (b i)) = 0) → 0 ≤ (z (p (a k)) * conj (z (p (b k)))).re →
        ∃ c, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1))
include ha hb hp hR hj x hdet he hgood

/-- The index near a corner, if the line of characters moves both generators forwards. -/
theorem eventually_two_mul_lineIndex_of_pos {y₀ y₁ : Additive G →+ ℝ} {w ℓ : Additive F →+ ℝ}
    (hw : character w = (character y₀).comp (j.comp p))
    (hℓ : ∀ γ, ℓ (.ofMul γ) = y₁ (.ofMul (j (p γ)))) (hwb : ∀ i ≠ k, w (.ofMul (b i)) = 0)
    (hℓb : ∀ i ≠ k, ℓ (.ofMul (b i)) = 0) (hP : 0 < ℓ (.ofMul (a k))) (hQ : 0 < ℓ (.ofMul (b k)))
    (h₁ : |w (.ofMul (a k))| ≤ 1 / 2) (h₂ : |w (.ofMul (b k))| ≤ 1 / 2)
    (h₃ : (character w (a k) : ℂ) = -e) (h₄ : (character w (b k) : ℂ) = e)
    {A : ℝ → ℝ} (hA : IsArgument a b (fun q : ℝ => w + q • ℓ)
      (fun q => normalVectors (movedRestrictions p j (twistProd T s)) (character (w + q • ℓ))) A) :
    ∀ᶠ q : ℝ in 𝓝 0, q ≠ 0 → ∀ X Y, IsSidePoint ((w + q • ℓ) (.ofMul (a k)))
      ((w + q • ℓ) (.ofMul (b k))) X Y →
      2 * lineIndex a b k (w + q • ℓ)
          (normalVectors (movedRestrictions p j (twistProd T s)) (character (w + q • ℓ)))
          (A q) X Y =
        lineIndex a b k w (normalVectors (movedRestrictions p j (twistProd T s)) (character w))
            (A 0) 1 0 +
          lineIndex a b k w (normalVectors (movedRestrictions p j (twistProd T s)) (character w))
            (A 0) 0 (-1) := by
  let η (q : ℝ) : Γ →* Circle := (character (y₀ + q • y₁)).comp j
  have hχ (q : ℝ) : character (w + q • ℓ) = (η q).comp p := by
    refine (character_add _ _).trans (hw ▸ MonoidHom.ext fun γ => ?_)
    refine Eq.trans ?_ (DFunLike.congr_fun (character_add y₀ (q • y₁)) (j (p γ))).symm
    exact congrArg (fun r : ℝ => character y₀ (j (p γ)) * Circle.exp (2 * π * (q * r))) (hℓ γ)
  have hN (q : ℝ) : normalVectors (movedRestrictions p j (twistProd T s)) (character (w + q • ℓ)) =
      (fun z => z ∘ p) '' normalVectors
        (twistProd T s '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) (η q) := by
    rw [hχ, ← normalVectors_image_comp hp, ← range_comp, ← range_comp]
    rfl
  have hw0 : character w = (η 0).comp p := by
    rw [← hχ, zero_smul, add_zero]
  have hη (q : ℝ) : abelianRep (η q) ∈
      range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j :=
    ⟨abelianRep (character (y₀ + q • y₁)), rfl⟩
  have hΦ := isStratifiedIsotopy_twistProd T s
  have hT1 : twistProd T s = twistProd T fun i => 1 * s i := by simp only [one_mul]
  obtain ⟨V, hV⟩ := (isStratifiedFamily_twistProd T).exists_hasMatrix_of_character_eq ha hb hp hR hj
    x (S := ℝ) (τ := fun _ => s) continuous_const (w := fun q => y₀ + q • y₁) (fun i => by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul]
      fun_prop) (v := fun q => w + q • ℓ) (fun i => by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul]
      fun_prop) hχ
  have h := eventually_two_mul_lineIndex_eq (eq_zero_and_abs_eq_half he h₁ h₂ h₃ h₄) hwb ha hb hℓb
    hP hQ hV hA (fun _ _ hz => isCrossed_of_mem_normalVectors hz) (fun q r => ?_) (fun hcent => ?_)
    fun hne X Y hX hY hXY z hz hz' => ?_
  · simpa only [zero_smul, add_zero] using h
  · -- the velocities of conjugation
    rw [hN, hχ, hT1]
    exact ⟨_, (isRegularAt_image_range x hj hΦ 1 (hη q)).coboundary_mem r, rfl⟩
  · -- central characters
    have hc (γ : Γ) : (η 0 γ : ℂ) ^ 2 = 1 := by
      obtain ⟨γ, rfl⟩ := hp γ
      rw [← hcent γ, hw0]
      rfl
    rw [hN, hT1, normalVectors_image_of_sq_eq_one hΦ 1 hc]
    refine ⟨⟨fun γ => (y₁ (.ofMul (j γ)) : ℂ), ?_, funext fun γ => congrArg ofReal (hℓ γ).symm⟩, ?_⟩
    · rw [← image_univ, normalVectors_image_comp hj]
      refine ⟨fun γ => (y₁ (.ofMul γ) : ℂ), IsCrossed.mem_normalVectors x fun γ δ => ?_, rfl⟩
      obtain ⟨γ, rfl⟩ := hj γ
      have h5 : (character (y₀ + (0 : ℝ) • y₁) (j γ) : ℂ) ^ 2 = 1 := hc γ
      rw [h5, one_mul, ofMul_mul, map_add, ofReal_add]
    · rintro _ ⟨z, hz, rfl⟩ hz'
      obtain ⟨f, hf⟩ := exists_addMonoidHom_of_mem_normalVectors hj hc (hη 0) hz
      have hzb (i : Fin g) : z (p (b i)) = 0 := by
        obtain ⟨c, hc'⟩ := hz'.2 i
        simpa [handleValue, squareCharacter_apply, hcent, angleVector] using congrArg Prod.snd hc'
      have h5 := hdet (reAddGroupHom.comp f) fun i => by simp [hf, hzb]
      have h6 := hdet (imAddGroupHom.comp f) fun i => by simp [hf, hzb]
      exact funext fun γ => Complex.ext
        ((congrArg re (hf (p γ)).symm).trans (congrFun (congrArg DFunLike.coe h5) _))
        ((congrArg im (hf (p γ)).symm).trans (congrFun (congrArg DFunLike.coe h6) _))
  · -- other characters
    rw [hN] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    have hχa (γ : F) : (η 0 (p γ) : ℂ) = character w γ := by rw [hw0]; rfl
    have hwi (i : Fin g) (hi : i ≠ k) : (character w (b i) : ℂ) = 1 := by
      simp [character, hwb i hi]
    have he2 : (e : ℂ) ^ 2 = 1 := by
      rw [← ofReal_pow, ← sq_abs, he, one_pow, ofReal_one]
    have hzi (i : Fin g) (hi : i ≠ k) : z (p (b i)) = 0 := by
      obtain ⟨c, hc⟩ := hz'.2 i
      simpa [handleValue, squareCharacter_apply, hwi i hi, angleVector, hi] using
        congrArg Prod.snd hc
    have hzk : 0 ≤ (z (p (a k)) * conj (z (p (b k)))).re := by
      obtain ⟨c, hc⟩ := hz'.2 k
      have hE (γ : F) : exp (2 * π * w (.ofMul γ) * I) = character w γ := by
        refine Eq.trans ?_ (Circle.coe_exp _).symm
        push_cast
        rfl
      have h5 : z (p (a k)) = c * (X * -e) := by
        simpa [handleValue, squareCharacter_apply, h₃, he2, angleVector, hE] using
          congrArg Prod.fst hc
      have h6 : z (p (b k)) = c * (Y * e) := by
        simpa [handleValue, squareCharacter_apply, h₄, he2, angleVector, hE] using
          congrArg Prod.snd hc
      have h7 : z (p (a k)) * conj (z (p (b k))) = (-(X * Y) * normSq c : ℝ) := by
        rw [h5, h6, map_mul, map_mul, conj_ofReal, conj_ofReal]
        push_cast
        linear_combination (-X * Y * (c * conj c)) * he2 - X * Y * mul_conj c
      rw [h7, ofReal_re]
      exact mul_nonneg (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hX hY)) (normSq_nonneg c)
    obtain ⟨γ, hγ⟩ := hne
    obtain ⟨c, hc⟩ := hgood (η 0) (hη 0) ⟨p γ, by rwa [hχa]⟩ (by rw [hχa, h₃]) (by rw [hχa, h₄])
      (fun i hi => by rw [hχa, hwi i hi]) z hz hzi hzk
    exact ⟨c, funext fun γ => (hc (p γ)).trans (by rw [hχa, Pi.smul_apply, smul_eq_mul])⟩

/-- **The index near a corner of the sweep**, for a first side in general position, is the average
of the indices at the corner for the two other slopes. -/
theorem eventually_two_mul_lineIndex_corner {y₀ y₁ : Additive G →+ ℝ} {v ℓ : Additive F →+ ℝ}
    (hv : character (y₀.comp (j.comp p).toAdditive) = character v)
    (hℓ : y₁.comp (j.comp p).toAdditive = ℓ) (hvb : ∀ i ≠ k, v (.ofMul (b i)) = 0)
    (hℓb : ∀ i ≠ k, ℓ (.ofMul (b i)) = 0) (hPQ : 0 < ℓ (.ofMul (a k)) * ℓ (.ofMul (b k))) {θ : ℝ}
    (h₁ : |(v + θ • ℓ) (.ofMul (a k))| ≤ 1 / 2) (h₂ : |(v + θ • ℓ) (.ofMul (b k))| ≤ 1 / 2)
    (h₃ : (character (v + θ • ℓ) (a k) : ℂ) = -e) (h₄ : (character (v + θ • ℓ) (b k) : ℂ) = e)
    {A : ℝ → ℝ} (hA : IsArgument a b (fun q : ℝ => v + q • ℓ)
      (fun q => normalVectors (movedRestrictions p j (twistProd T s)) (character (v + q • ℓ))) A) :
    ∀ᶠ θ' : ℝ in 𝓝 θ, θ' ≠ θ → ∀ X Y, IsSidePoint ((v + θ' • ℓ) (.ofMul (a k)))
      ((v + θ' • ℓ) (.ofMul (b k))) X Y →
      2 * lineIndex a b k (v + θ' • ℓ)
          (normalVectors (movedRestrictions p j (twistProd T s)) (character (v + θ' • ℓ)))
          (A θ') X Y =
        lineIndex a b k (v + θ • ℓ)
            (normalVectors (movedRestrictions p j (twistProd T s)) (character (v + θ • ℓ)))
            (A θ) 1 0 +
          lineIndex a b k (v + θ • ℓ)
            (normalVectors (movedRestrictions p j (twistProd T s)) (character (v + θ • ℓ)))
            (A θ) 0 (-1) := by
  subst hℓ
  set ℓ := y₁.comp (j.comp p).toAdditive
  -- the line runs in the direction in which both generators move forwards
  obtain ⟨r, hr, hP, hQ⟩ : ∃ r : ℝ, r * r = 1 ∧ 0 < r * ℓ (.ofMul (a k)) ∧
      0 < r * ℓ (.ofMul (b k)) := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hPQ with h | h
    · exact ⟨1, by norm_num, by simpa using h.1, by simpa using h.2⟩
    · exact ⟨-1, by norm_num, by simpa using h.1, by simpa using h.2⟩
  have hline (q : ℝ) : v + θ • ℓ + q • r • ℓ = v + (θ + r * q) • ℓ := by
    rw [smul_smul, add_assoc, ← add_smul, mul_comm q]
  have h := eventually_two_mul_lineIndex_of_pos ha hb hp hR hj x hdet he hgood
    (y₀ := y₀ + θ • y₁) (y₁ := r • y₁) (w := v + θ • ℓ) (ℓ := r • ℓ) (by
      rw [character_add, ← hv, ← character_add]
      rfl) (fun _ => rfl) (fun i hi => by simp [hvb i hi, hℓb i hi])
    (fun i hi => by simp [hℓb i hi]) hP hQ h₁ h₂ h₃ h₄ (A := fun q => A (θ + r * q))
    (hA.comp (f := fun q => θ + r * q) (by fun_prop) (fun q => (hline q).symm)
      fun q => by rw [hline])
  have ht : Tendsto (fun θ' => r * (θ' - θ)) (𝓝 θ) (𝓝 0) := by
    have : Continuous fun θ' => r * (θ' - θ) := by fun_prop
    simpa using this.tendsto θ
  filter_upwards [ht.eventually h] with θ' h' hne X Y hS
  have e1 : θ + r * (r * (θ' - θ)) = θ' := by linear_combination (θ' - θ) * hr
  rw [hline, e1, mul_zero, add_zero] at h'
  exact h' (mul_ne_zero (left_ne_zero_of_mul_eq_one hr) (sub_ne_zero.2 hne)) X Y hS

end ComparisonTheorems.Walker

end
