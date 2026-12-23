/-
The truncated algebra of a product of two coprime Weierstrass polynomials.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Truncated
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Basic

/-!
# Splitting a product of coprime factors

If `f` and `g` are coprime modulo `x`, they are coprime modulo every power of `x`, so
`(a, b) ↦ a g + b f` identifies the truncated algebras of `f` and of `g` together with that of
`f g`.  It commutes with `x` and `y`, adds the top coefficients, and a subspace invariant under
`x` and `y` is the sum of its two parts.

## Main definitions

* `SkeinStructure.PlaneCurve.glue`: the map `(a, b) ↦ a g + b f` in coordinates.

## Main results

* `SkeinStructure.PlaneCurve.glue_bijective`.
* `SkeinStructure.PlaneCurve.mulX_glue`, `SkeinStructure.PlaneCurve.mulY_glue`,
  `SkeinStructure.PlaneCurve.topCoeff_glue`.
* `SkeinStructure.PlaneCurve.comap_glue_eq_pairSubspace`: invariant subspaces split.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable (f g : Polynomial (PowerSeries ℂ)) (L : ℕ)

/-- The coordinates of `a g + b f`, from those of `a` modulo `f` and of `b` modulo `g`. -/
def glue : ((Fin L × Fin f.natDegree) ⊕ (Fin L × Fin g.natDegree) → ℂ) →ₗ[ℂ]
    (Fin L × Fin (f * g).natDegree → ℂ) :=
  toCoord (f * g) L ∘ₗ
    (LinearMap.mulRight ℂ g ∘ₗ ofCoord f L ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl +
      LinearMap.mulRight ℂ f ∘ₗ ofCoord g L ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)

variable {f g} {L}

/-- Multiplication by `g` carries `(f, x ^ L)` into `(f g, x ^ L)`. -/
theorem mul_mem_truncIdeal_mul {a : Polynomial (PowerSeries ℂ)} (ha : a ∈ truncIdeal f L) :
    a * g ∈ truncIdeal (f * g) L := by
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 ha
  exact Ideal.mem_span_pair.2 ⟨u, v * g, by ring⟩

/-- The ideal `(f g, x ^ L)` lies in `(f, x ^ L)`. -/
theorem truncIdeal_mul_le : truncIdeal (f * g) L ≤ truncIdeal f L :=
  Ideal.span_le.2 fun a ha => by
    rcases ha with rfl | rfl
    · exact Ideal.mul_mem_right _ _ self_mem_truncIdeal
    · exact C_X_pow_mem_truncIdeal

/-- The glueing of the coordinates of `a` and `b` is that of `a g + b f`. -/
theorem glue_toCoord (hf : f.Monic) (hg : g.Monic) (a b : Polynomial (PowerSeries ℂ)) :
    glue f g L (Sum.elim (toCoord f L a) (toCoord g L b)) =
      toCoord (f * g) L (a * g + b * f) := by
  rw [glue, LinearMap.comp_apply, toCoord_eq_iff (hf.mul hg)]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulRight_apply]
  rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
  refine add_mem (mul_mem_truncIdeal_mul ((toCoord_eq_iff hf _ _).1 ?_))
    (mul_comm f g ▸ mul_mem_truncIdeal_mul ((toCoord_eq_iff hg _ _).1 ?_))
  · exact toCoord_ofCoord hf _
  · exact toCoord_ofCoord hg _

/-- Every pair of vectors comes from a pair of polynomials. -/
theorem exists_eq_elim_toCoord (hf : f.Monic) (hg : g.Monic)
    (s : (Fin L × Fin f.natDegree) ⊕ (Fin L × Fin g.natDegree) → ℂ) :
    ∃ a b, s = Sum.elim (toCoord f L a) (toCoord g L b) :=
  ⟨ofCoord f L (s ∘ Sum.inl), ofCoord g L (s ∘ Sum.inr), by
    rw [toCoord_ofCoord hf, toCoord_ofCoord hg, Sum.elim_comp_inl_inr]⟩

/-- Factors coprime modulo `x` are coprime modulo every power of `x`. -/
theorem exists_bezout
    (h : IsCoprime (f.map PowerSeries.constantCoeff) (g.map PowerSeries.constantCoeff)) (L : ℕ) :
    ∃ u v r, u * f + v * g = 1 + Polynomial.C (PowerSeries.X ^ L) * r := by
  obtain ⟨u₀, v₀, h₀⟩ := h
  set u := u₀.map (PowerSeries.C (R := ℂ))
  set v := v₀.map (PowerSeries.C (R := ℂ))
  obtain ⟨w, hw⟩ : Polynomial.C PowerSeries.X ∣ 1 - (u * f + v * g) := by
    refine Polynomial.C_dvd_iff_dvd_coeff _ _ |>.2 fun i => ?_
    rw [PowerSeries.X_dvd_iff, ← Polynomial.coeff_map]
    have hc : (PowerSeries.constantCoeff (R := ℂ)).comp PowerSeries.C = RingHom.id ℂ :=
      RingHom.ext fun c => PowerSeries.constantCoeff_C c
    simp [u, v, Polynomial.map_map, hc, h₀]
  set S := ∑ k ∈ Finset.range L, (Polynomial.C PowerSeries.X * w) ^ k
  refine ⟨u * S, v * S, -w ^ L, ?_⟩
  have hS : (1 - Polynomial.C PowerSeries.X * w) * S =
      1 - (Polynomial.C PowerSeries.X * w) ^ L := mul_neg_geom_sum _ _
  rw [map_pow, show u * S * f + v * S * g = (1 - Polynomial.C PowerSeries.X * w) * S by
    rw [← hw]; ring, hS, mul_pow]
  ring

/-- The glueing is a bijection. -/
theorem glue_bijective (hf : f.Monic) (hg : g.Monic)
    (h : IsCoprime (f.map PowerSeries.constantCoeff) (g.map PowerSeries.constantCoeff)) :
    Function.Bijective (glue f g L) := by
  obtain ⟨u, v, r, huv⟩ := exists_bezout h L
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    obtain ⟨a, b, rfl⟩ := exists_eq_elim_toCoord hf hg s
    rw [glue_toCoord hf hg, toCoord_eq_zero_iff (hf.mul hg)] at hs
    have ha : a ∈ truncIdeal f L := by
      have e : a = v * (a * g + b * f) + f * (u * a - v * b) -
          Polynomial.C (PowerSeries.X ^ L) * (r * a) := by
        linear_combination -a * huv
      rw [e]
      exact sub_mem (add_mem (Ideal.mul_mem_left _ _ (truncIdeal_mul_le hs))
        (Ideal.mul_mem_right _ _ self_mem_truncIdeal))
        (Ideal.mul_mem_right _ _ C_X_pow_mem_truncIdeal)
    have hb : b ∈ truncIdeal g L := by
      have e : b = u * (a * g + b * f) + g * (v * b - u * a) -
          Polynomial.C (PowerSeries.X ^ L) * (r * b) := by
        linear_combination -b * huv
      rw [e]
      refine sub_mem (add_mem (Ideal.mul_mem_left _ _ ?_)
        (Ideal.mul_mem_right _ _ self_mem_truncIdeal))
        (Ideal.mul_mem_right _ _ C_X_pow_mem_truncIdeal)
      exact truncIdeal_mul_le (f := g) (g := f) (mul_comm f g ▸ hs)
    rw [(toCoord_eq_zero_iff hf a).2 ha, (toCoord_eq_zero_iff hg b).2 hb]
    ext (p | p) <;> rfl
  · intro w
    obtain ⟨p, rfl⟩ := toCoord_surjective (hf.mul hg) w
    refine ⟨Sum.elim (toCoord f L (p * v)) (toCoord g L (p * u)), ?_⟩
    rw [glue_toCoord hf hg, toCoord_eq_iff (hf.mul hg)]
    rw [show p * v * g + p * u * f - p = Polynomial.C (PowerSeries.X ^ L) * (p * r) by
      linear_combination p * huv]
    exact Ideal.mul_mem_right _ _ C_X_pow_mem_truncIdeal

/-- The glueing commutes with `x`. -/
theorem mulX_glue (hf : f.Monic) (hg : g.Monic)
    (s : (Fin L × Fin f.natDegree) ⊕ (Fin L × Fin g.natDegree) → ℂ) :
    mulX L (f * g).natDegree (glue f g L s) =
      glue f g L (Sum.elim (mulX L f.natDegree (s ∘ Sum.inl))
        (mulX L g.natDegree (s ∘ Sum.inr))) := by
  obtain ⟨a, b, rfl⟩ := exists_eq_elim_toCoord hf hg s
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [glue_toCoord hf hg, ← toCoord_C_X_mul, ← toCoord_C_X_mul, ← toCoord_C_X_mul,
    glue_toCoord hf hg]
  congr 1
  ring

/-- The glueing commutes with `y`. -/
theorem mulY_glue (hf : f.Monic) (hg : g.Monic)
    (s : (Fin L × Fin f.natDegree) ⊕ (Fin L × Fin g.natDegree) → ℂ) :
    mulY (f * g) L (f * g).natDegree (glue f g L s) =
      glue f g L (Sum.elim (mulY f L f.natDegree (s ∘ Sum.inl))
        (mulY g L g.natDegree (s ∘ Sum.inr))) := by
  obtain ⟨a, b, rfl⟩ := exists_eq_elim_toCoord hf hg s
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [glue_toCoord hf hg, ← toCoord_X_mul (hf.mul hg), ← toCoord_X_mul hf,
    ← toCoord_X_mul hg, glue_toCoord hf hg]
  congr 1
  ring

/-- The top coefficient as a coordinate. -/
theorem topCoeff_apply {L n : ℕ} (v : Fin L × Fin n → ℂ) :
    topCoeff L n v = if h : 0 < L ∧ 0 < n then v (⟨0, h.1⟩, ⟨n - 1, by omega⟩) else 0 := by
  unfold topCoeff
  split <;> rfl

/-- The glueing adds the top coefficients. -/
theorem topCoeff_glue (hf : f.Monic) (hg : g.Monic)
    (s : (Fin L × Fin f.natDegree) ⊕ (Fin L × Fin g.natDegree) → ℂ) :
    topCoeff L (f * g).natDegree (glue f g L s) =
      topCoeff L f.natDegree (s ∘ Sum.inl) + topCoeff L g.natDegree (s ∘ Sum.inr) := by
  rcases L.eq_zero_or_pos with rfl | hL
  · simp [topCoeff_apply]
  have key : ∀ {f g : Polynomial (PowerSeries ℂ)} (_ : f.Monic) (_ : g.Monic)
      (v : Fin L × Fin f.natDegree → ℂ), 0 < (f * g).natDegree →
      (ofCoord f L v * g).degree < (f * g).degree ∧
        PowerSeries.coeff 0 ((ofCoord f L v * g).coeff ((f * g).natDegree - 1)) =
          topCoeff L f.natDegree v := by
    intro f g hf hg v _
    rcases f.natDegree.eq_zero_or_pos with hn | hn
    · have h0 : ofCoord f L v = 0 := Polynomial.ext fun i => PowerSeries.ext fun j => by
        rw [coeff_ofCoord, dif_neg fun h => absurd h.2 (by omega), Polynomial.coeff_zero, map_zero]
      rw [h0, zero_mul, Polynomial.coeff_zero, map_zero, topCoeff_apply,
        dif_neg fun h => absurd h.2 (by omega), Polynomial.degree_zero]
      exact ⟨bot_lt_iff_ne_bot.2 (by simp [hf.ne_zero, hg.ne_zero]), rfl⟩
    have hdeg : (ofCoord f L v).natDegree ≤ f.natDegree - 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => PowerSeries.ext fun j => by
        rw [coeff_ofCoord, dif_neg fun h => absurd h.2 (by omega), map_zero]
    rw [hf.natDegree_mul hg]
    constructor
    · rw [Polynomial.degree_eq_natDegree (hf.mul hg).ne_zero, hf.natDegree_mul hg]
      refine Polynomial.degree_le_natDegree.trans_lt ?_
      exact_mod_cast Nat.lt_of_le_of_lt
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right hdeg _)) (by omega)
    · rw [show f.natDegree + g.natDegree - 1 = f.natDegree - 1 + g.natDegree by omega,
        Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg le_rfl, hg.coeff_natDegree, mul_one,
        coeff_ofCoord, topCoeff_apply, dif_pos ⟨hL, show f.natDegree - 1 < f.natDegree by omega⟩,
        dif_pos ⟨hL, hn⟩]
  rcases (f * g).natDegree.eq_zero_or_pos with hn | hn
  · have := hf.natDegree_mul hg
    rw [topCoeff_apply, topCoeff_apply, topCoeff_apply, dif_neg fun h => absurd h.2 (by omega),
      dif_neg fun h => absurd h.2 (by omega), dif_neg fun h => absurd h.2 (by omega), add_zero]
  obtain ⟨hd₁, hc₁⟩ := key hf hg (s ∘ Sum.inl) hn
  obtain ⟨hd₂, hc₂⟩ := key hg hf (s ∘ Sum.inr) (mul_comm f g ▸ hn)
  rw [mul_comm g f] at hd₂ hc₂
  rw [topCoeff_apply, dif_pos ⟨hL, hn⟩, glue, LinearMap.comp_apply, toCoord_apply,
    (Polynomial.modByMonic_eq_self_iff (hf.mul hg)).2, ← hc₁, ← hc₂, ← map_add,
    ← Polynomial.coeff_add]
  · rfl
  · exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hd₁ hd₂)

/-- An invariant subspace splits into its two parts. -/
theorem comap_glue_eq_pairSubspace (hf : f.Monic) (hg : g.Monic)
    (h : IsCoprime (f.map PowerSeries.constantCoeff) (g.map PowerSeries.constantCoeff))
    {W : Submodule ℂ (Fin L × Fin (f * g).natDegree → ℂ)}
    (hX : W ≤ W.comap (mulX L (f * g).natDegree))
    (hY : W ≤ W.comap (mulY (f * g) L (f * g).natDegree)) :
    W.comap (glue f g L) = pairSubspace
      (((W.comap (glue f g L)).map (LinearMap.funLeft ℂ ℂ Sum.inl)))
      (((W.comap (glue f g L)).map (LinearMap.funLeft ℂ ℂ Sum.inr))) := by
  refine le_antisymm (fun s hs => ⟨⟨s, hs, rfl⟩, s, hs, rfl⟩) ?_
  rintro s ⟨⟨s₁, hs₁, e₁⟩, s₂, hs₂, e₂⟩
  obtain ⟨u, v, r, huv⟩ := exists_bezout h L
  obtain ⟨a₁, b₁, rfl⟩ := exists_eq_elim_toCoord hf hg s₁
  obtain ⟨a₂, b₂, rfl⟩ := exists_eq_elim_toCoord hf hg s₂
  have e : s = Sum.elim (toCoord f L a₁) (toCoord g L b₂) := by
    ext (p | p)
    · exact (congrFun e₁ p).symm
    · exact (congrFun e₂ p).symm
  rw [Submodule.mem_comap, e, glue_toCoord hf hg]
  simp only [SetLike.mem_coe, Submodule.mem_comap, glue_toCoord hf hg] at hs₁ hs₂
  have hmem := add_mem (toCoord_mul_mem (hf.mul hg) hX hY hs₁ (v * g))
    (toCoord_mul_mem (hf.mul hg) hX hY hs₂ (u * f))
  rw [← map_add] at hmem
  convert hmem using 1
  rw [toCoord_eq_iff (hf.mul hg)]
  rw [show a₁ * g + b₂ * f - (v * g * (a₁ * g + b₁ * f) + u * f * (a₂ * g + b₂ * f)) =
      f * g * (u * a₁ - v * b₁ - u * a₂ + v * b₂) +
        Polynomial.C (PowerSeries.X ^ L) * -(r * (a₁ * g + b₂ * f)) by
    linear_combination -(a₁ * g + b₂ * f) * huv]
  exact add_mem (Ideal.mul_mem_right _ _ self_mem_truncIdeal)
    (Ideal.mul_mem_right _ _ C_X_pow_mem_truncIdeal)

end SkeinStructure.PlaneCurve

end
