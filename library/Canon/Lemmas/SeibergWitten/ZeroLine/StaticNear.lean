/-
Exact static solutions of the Seiberg-Witten equations near an approximate solution.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticField
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticSolution

/-!
# Exact solutions near an approximate solution

Along a line of zeros of the perturbation the solutions on the planes across the line solve the
static equations approximately. Near every pair that is near them and nearly solves the equations
there is an exact solution. How near it is at a point is decided by the error in the neighbourhood
of the point.

## Main result

* `SeibergWitten.ZeroLine.exists_static_near`: the exact solution.
-/

open Complex SeibergWitten.PlaneVortex SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ}

/-- The quadratic terms are half of the terms of order zero of the linearised equations. -/
theorem bracket_self (v : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    bracket κ v v = (1 / 2 : ℝ) • staticTerm κ v v := by
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
    simp [-Real.sqrt_mul, bracket, bracketFirst, bracketSecond, staticTerm] <;> ring

/-- The terms of order zero commute with the half turn. -/
theorem staticTerm_halfTurn (a v : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    staticTerm κ (halfTurn a) (halfTurn v) = halfTurn (staticTerm κ a v) := by
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
    simp [-Real.sqrt_mul, halfTurn, staticTerm] <;> ring

variable {m : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ}

/-- The solutions on the planes are smooth on the product. -/
theorem contDiff_planePair (hκ : 0 < κ) (hm : m ≠ 0) (hc : ContDiff ℝ ∞ c)
    (hg : ∀ t, IsPotential κ (c t) m (g t)) : ContDiff ℝ ∞ (planePair κ m g) := by
  have h1 := contDiff_potential hκ hm hc hg
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => realConnection (g p.1) p.2 :=
    (contDiff_const.mul (contDiff_wirtinger_family (η := fun t z => (g t z : ℂ))
      (ofRealCLM.contDiff.comp h1)).2).neg
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => profileSection (g p.1) p.2 :=
    contDiff_snd.mul (ofRealCLM.contDiff.comp h1.exp)
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ => betaSection m (g p.1) p.2 :=
    contDiff_const.mul (ofRealCLM.contDiff.comp h1.neg.exp)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.contDiff.comp
    ((contDiff_pair_family (h2.div_const _) h3).prodMk (contDiff_pair_family contDiff_const h4))

/-- The solutions on the planes do not change under the half turn. -/
theorem isEquivariant_planePair (hκ : 0 < κ) (hm : m ≠ 0)
    (hg : ∀ t, IsPotential κ (c t) m (g t)) : IsEquivariant (planePair κ m g) := by
  intro t z
  have h1 (z : ℂ) : g t (-z) = g t z := (hg t).eq_of_norm_eq hκ hm (norm_neg z)
  have h2 : realConnection (g t) (-z) = -realConnection (g t) z := by
    have h3 := (wirtinger_comp_neg (fun w => (g t w : ℂ)) z).2
    simp only [h1] at h3
    rw [realConnection, realConnection, h3]
    ring
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
    simp [planePair, profileSection, betaSection, h1, h2, neg_div]

variable {w : ℝ × ℂ → ℂ}
  {U : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}

/-- The static equations of a smooth pair. -/
theorem contDiff_staticValue (hc : ContDiff ℝ ∞ c) (hw : ContDiff ℝ ∞ w) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (staticValue κ c w U) := by
  have h1 : ContDiff ℝ ∞ fun p => ∑ i, staticSymbol i (fderiv ℝ U p (staticBasis i)) +
      bracket κ (U p) (U p) := by
    simp only [bracket_self]
    have h2 : ContDiff ℝ ∞ (fderiv ℝ U) := hU.fderiv_right (by simp)
    exact (ContDiff.sum fun i _ => (staticSymbol i).contDiff.comp (h2.clm_apply contDiff_const)).add
      ((((staticTerm κ).contDiff.comp hU).clm_apply hU).const_smul _)
  have h2 (L : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ] ℂ) :=
    L.contDiff.comp h1
  have hf (i : Fin 2) :=
    h2 (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.fstL 2 ℝ _ _))
  have hs (i : Fin 2) :=
    h2 (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.sndL 2 ℝ _ _))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.contDiff.comp
    ((contDiff_pair_family ((hf 0).sub (contDiff_const.mul hw)) (hf 1)).prodMk
      (contDiff_pair_family (contDiff_const.mul (ofRealCLM.contDiff.comp
        ((imCLM.contDiff.comp (hs 0)).sub (contDiff_const.mul (hc.comp contDiff_fst))))) (hs 1)))

/-- The static equations of a pair that does not change under the half turn. -/
theorem IsEquivariant.staticValue (hw : ∀ t z, w (t, -z) = -w (t, z)) (hU : ContDiff ℝ ∞ U)
    (h : IsEquivariant U) : IsEquivariant (staticValue κ c w U) := by
  have h0 : Differentiable ℝ U := hU.differentiable (by simp)
  -- the derivatives
  have h1 (t : ℝ) (z : ℂ) : ∑ i, staticSymbol i (fderiv ℝ U (t, -z) (staticBasis i)) =
      halfTurn (∑ i, staticSymbol i (fderiv ℝ U (t, z) (staticBasis i))) := by
    have h2 := h.staticHessian (κ := κ) (m := 0) (g := 0) (fun _ _ => rfl) h0 t z
    rw [staticHessian_eq 0 (h0 _), staticHessian_eq 0 (h0 _)] at h2
    have h3 := staticMass_halfTurn (κ := κ) (m := 0) (g := 0) (U (t, z)) (fun _ => rfl) z
    have h4 : U (t, -z) = halfTurn (U (t, z)) := h t z
    rw [h4] at h2
    have h5 : _ = halfTurn (_ + _) := h2
    rw [map_add] at h5
    exact add_right_cancel (h5.trans (congrArg _ h3.symm))
  intro t z
  have h2 : bracket κ (U (t, -z)) (U (t, -z)) = halfTurn (bracket κ (U (t, z)) (U (t, z))) := by
    rw [show U (t, -z) = halfTurn (U (t, z)) from h t z, bracket_self, bracket_self,
      staticTerm_halfTurn, map_smul]
  unfold ZeroLine.staticValue
  rw [h1, h2, ← map_add, hw]
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;> simp [halfTurn]
  · ring

/-- **Exact static solutions** near a pair that is near the solutions on the planes and nearly
solves the equations. They are as near as the equations are solved in the neighbourhood. -/
theorem exists_static_near (hκ : 0 < κ) (K : ℕ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {m : ℂ} {c : ℝ → ℝ}
    {g : ℝ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ t, IsPotential κ (c t) m (g t)) →
    (∀ t, |deriv c t| ≤ ε * ‖m‖) → ∀ {w : ℝ × ℂ → ℂ}, ContDiff ℝ ∞ w →
    (∀ t z, w (t, -z) = -w (t, z)) →
    ∀ {U : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))} {δ : ℝ},
      ContDiff ℝ ∞ U → IsEquivariant U → δ ≤ ε →
      (∀ p, ‖U p - planePair κ m g p‖ ≤ δ * √(fieldSize (c p.1) m p.2)) →
      (∀ p, ‖staticValue κ c w U p‖ ≤ δ * fieldSize (c p.1) m p.2) →
      ∃ V, ContDiff ℝ ∞ V ∧ IsEquivariant V ∧ (∀ p, staticValue κ c w (fun q => U q + V q) p = 0) ∧
        (∀ p, ‖V p‖ ≤ C * δ * √(fieldSize (c p.1) m p.2)) ∧
        ∀ p η, (∀ q, ‖staticValue κ c w U q‖ ≤
          η * (1 + √(fieldSize (c p.1) m p.2) * ‖p - q‖) ^ K * fieldSize (c q.1) m q.2) →
            ‖V p‖ ≤ C * η * √(fieldSize (c p.1) m p.2) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, hA⟩ := exists_norm_le hκ K
  obtain ⟨ε₂, C₂, hε₂, hC₂, hB⟩ := exists_solution hκ
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℝ, 0 < S ∧
      ∀ a v : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
        ‖staticTerm κ a v‖ ≤ S * ‖a‖ * ‖v‖ :=
    ⟨‖staticTerm κ‖ + 1, by positivity, fun a v => ((staticTerm κ).le_opNorm₂ a v).trans (by
      gcongr
      linarith)⟩
  refine ⟨min (min ε₁ ε₂) (min (ε₂ / S) (ε₁ / (S * (1 + C₂)))), C₁ + C₂, by positivity,
    by positivity, fun {m c g} hm hc hg hc' {w} hw hw' {U δ} hU hUe hδ h1 h2 => ?_⟩
  obtain ⟨⟨hδ1, hδ2⟩, hδ3, hδ4⟩ := by simpa only [le_min_iff] using hδ
  have hf (q : ℝ × ℂ) := fieldSize_pos hm (c q.1) q.2
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h1 0))
    (Real.sqrt_pos.2 (hf 0))
  have hP := contDiff_planePair hκ hm hc hg
  let T (q : ℝ × ℂ) := staticTerm κ (U q - planePair κ m g q)
  have hT (q : ℝ × ℂ) (v : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
      ‖T q v‖ ≤ S * δ * √(fieldSize (c q.1) m q.2) * ‖v‖ := by
    refine (hS _ v).trans ?_
    rw [mul_assoc S δ]
    gcongr
    exact h1 q
  have hm' (ε' : ℝ) (h : min (min ε₁ ε₂) (min (ε₂ / S) (ε₁ / (S * (1 + C₂)))) ≤ ε') (t : ℝ) :
      |deriv c t| ≤ ε' * ‖m‖ := (hc' t).trans (by gcongr)
  obtain ⟨V, hV, hVe, hV1, hV2⟩ := hB hm hc hg
    (hm' _ ((min_le_left _ _).trans (min_le_right _ _))) T
    ((staticTerm κ).contDiff.comp (hU.sub hP)) (fun t z v => by
      have h3 : U (t, -z) - planePair κ m g (t, -z) =
          halfTurn (U (t, z) - planePair κ m g (t, z)) := by
        rw [map_sub, show U (t, -z) = halfTurn (U (t, z)) from hUe t z,
          show planePair κ m g (t, -z) = halfTurn (planePair κ m g (t, z)) from
            isEquivariant_planePair hκ hm hg t z]
      simp only [T, h3, staticTerm_halfTurn])
    (fun q v => (hT q v).trans (by
      gcongr
      rwa [le_div_iff₀' hS0] at hδ3))
    (contDiff_staticValue hc hw hU) (hUe.staticValue hw' hU) hδ2 h2
  have h3 (p : ℝ × ℂ) : ∑ i, staticSymbol i (fderiv ℝ V p (staticBasis i)) +
      staticTerm κ (U p) (V p) = staticHessian κ m g V p + T p (V p) := by
    rw [staticHessian_eq g (hV.differentiable (by simp) p), ← staticTerm_planePair hκ]
    simp only [T, map_sub, sub_apply]
    abel
  refine ⟨V, hV, hVe, fun p => staticValue_add_eq_zero (hU.differentiable (by simp) p)
    (hV.differentiable (by simp) p) (h3 p).symm (hV1 p), fun p => (hV2 p).trans ?_,
    fun p η hη => ?_⟩
  · gcongr
    linarith
  have hη0 : 0 ≤ η := by
    have h4 := (norm_nonneg _).trans (hη p)
    rw [mul_assoc] at h4
    exact nonneg_of_mul_nonneg_left h4 (by have := hf p; positivity)
  refine (hA hm hc hg (hm' _ ((min_le_left _ _).trans (min_le_left _ _))) V hV hVe ⟨_, hV2⟩
    (fun q => T q + (1 / 2 : ℝ) • staticTerm κ (V q)) (fun q v => ?_) p η fun q => ?_).trans ?_
  · have h4 : S * (1 + C₂) * δ ≤ ε₁ := by rwa [le_div_iff₀' (by positivity)] at hδ4
    have h5 := hS (V q) v
    have h6 : S * ‖V q‖ * ‖v‖ ≤ S * (C₂ * δ * √(fieldSize (c q.1) m q.2)) * ‖v‖ := by
      gcongr
      exact hV2 q
    have h7 : S * (1 + C₂) * δ * √(fieldSize (c q.1) m q.2) * ‖v‖ ≤
        ε₁ * √(fieldSize (c q.1) m q.2) * ‖v‖ := by gcongr
    have h8 : 0 ≤ S * (C₂ * δ * √(fieldSize (c q.1) m q.2)) * ‖v‖ := by positivity
    refine (norm_add_le (T q v) ((1 / 2 : ℝ) • staticTerm κ (V q) v)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg one_half_pos.le]
    linarith [hT q v]
  · refine (le_of_eq ?_).trans (hη q)
    have h4 := hV1 q
    rw [bracket_self, add_right_comm] at h4
    rw [← norm_neg (staticValue κ c w U q), ← eq_neg_of_add_eq_zero_left h4, add_apply, smul_apply,
      add_assoc]
  · gcongr
    linarith

end SeibergWitten.ZeroLine
