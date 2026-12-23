/-
The corrected number of irreducible meetings along a sweep.
-/
import Canon.Lemmas.Walker.Exchange.Number
import Canon.Lemmas.Walker.Sweep.AngleMatrix
import Canon.Lemmas.Walker.Sweep.BentCharacters
import Canon.Lemmas.Walker.Sweep.EndPath
import Canon.Lemmas.Walker.Triangle.Corner

/-!
# The number of irreducible meetings along a sweep

The representations of one handlebody are moved by twists, and the other handlebody is bent on one
handle.  The number of irreducible classes that they have in common changes as half of the sum of
the indices of the two sides at the common characters.

## Main results

* `ComparisonTheorems.Walker.Sweep.det_pairMatrix_exponentSum`: the signs of the two ends of the sweep.
* `ComparisonTheorems.Walker.Sweep.meetCleanly_bentSide_of_sq_eq_one`: clean meetings at central
  representations.
* `ComparisonTheorems.Walker.compactIntersectionNumber_sub_sum_lineIndex_eq`: the number of irreducible
  meetings, minus half of the sum of the indices, is constant along the sweep.
-/

open Matrix SU2Rep Function Set WittenVolume Casson.IsCassonOrientation
open scoped Manifold ContDiff Real

noncomputable section

namespace ComparisonTheorems.Walker

namespace Sweep

variable {g : ℕ} {F Γ G G₂ : Type*} [Group F] [Group Γ] [Group G] [Group G₂] {a b : Fin g → Γ}
  {i : Fin g} {δ e : ℝ}

/-- The determinant of the exponent sums in two free groups is that of the map of the first homology
groups, up to the sign `(-1) ^ g`. -/
theorem det_pairMatrix_exponentSum (c : Fin (2 * g) → F) (x : FreeGroupBasis (Fin g) G)
    (x₂ : FreeGroupBasis (Fin g) G₂) (r : F →* G) (r₂ : F →* G₂) :
    (-1) ^ g * (pairMatrix
        (of fun n k => (exponentSum x (r (standardTuple (evenTerms c) (oddTerms c) n)) k : ℝ))
        (of fun n k =>
          (exponentSum x₂ (r₂ (standardTuple (evenTerms c) (oddTerms c) n)) k : ℝ))).det =
      (homologyMatrix c x x₂ r r₂).det := by
  let e : Fin g × Fin 2 ≃ Fin (2 * g) := finProdFinEquiv.trans (finCongr (mul_comm g 2))
  have he : ∀ s, (e (sides g s) : ℕ) = finSumFinEquiv s := fun s => val_sides s
  have hy : ∀ n, standardTuple (evenTerms c) (oddTerms c) n = c (e n) := by
    rintro ⟨i, t⟩
    have h1 : (e (i, t) : ℕ) = t + 2 * i := rfl
    fin_cases t
    · exact congrArg c (Fin.ext (by rw [h1]; simp))
    · exact congrArg c (Fin.ext (by rw [h1]; simp [add_comm]))
  let M := (homologyMatrix c x x₂ r r₂).map (Int.castRingHom ℝ)
  let s : Fin g × Fin 2 → ℝ := Sum.elim (fun _ => 1) (fun _ => -1) ∘ (sides g).symm
  have h : pairMatrix
      (of fun n k => (exponentSum x (r (standardTuple (evenTerms c) (oddTerms c) n)) k : ℝ))
      (of fun n k => (exponentSum x₂ (r₂ (standardTuple (evenTerms c) (oddTerms c) n)) k : ℝ)) =
        (M.submatrix e e)ᵀ * diagonal s := by
    ext n l
    obtain ⟨l, rfl⟩ := (sides g).surjective l
    rcases l with k | k
    · have h1 : (e (sides g (Sum.inl k)) : ℕ) = k := by simp [he]
      simp [pairMatrix, M, s, hy, homologyMatrix, h1]
    · have h1 : (e (sides g (Sum.inr k)) : ℕ) = g + k := by simp [he, add_comm]
      simp [pairMatrix, M, s, hy, homologyMatrix, h1]
  have h1 : ∏ q, s q = (-1) ^ g := by
    rw [← Equiv.prod_comp (sides g), Fintype.prod_sum_type]
    simp [s]
  have h2 : M.det = (homologyMatrix c x x₂ r r₂).det := ((Int.castRingHom ℝ).map_det _).symm
  rw [h, det_mul, det_transpose, det_submatrix_equiv_self, det_diagonal, h1, h2, mul_left_comm,
    ← mul_pow]
  simp

/-- At a central representation bending does not change the angle. -/
theorem bendAngle_eq_self_of_sin_eq_zero (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) {t θ : ℝ}
    (hθ : |θ| ≤ π) (h₁ : Real.sin (bendAngle δ e t θ) = 0)
    (h₂ : Real.sin (bendAngle δ (-e) t θ) = 0) :
    Real.sin θ = 0 ∧ ∀ e, bendAngle δ e t θ = θ := by
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  have h3 : Real.sin θ = 0 := by
    rw [sin_bendAngle hδ hδ' he] at h₁
    rw [sin_bendAngle hδ hδ' he'] at h₂
    rcases lt_or_ge (-1 / 2) (e * halfTrace (Gauge.torusSU2 (Circle.exp θ))) with h | h
    · exact (mul_eq_zero.1 h₁).resolve_left (bendCoefficient_pos hδ hδ' he t h).ne'
    · exact (mul_eq_zero.1 h₂).resolve_left (bendCoefficient_pos hδ hδ' he' t (by linarith)).ne'
  refine ⟨h3, fun e => ?_⟩
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h3
  have h4 : |(n : ℝ)| ≤ 1 := by
    rw [← hn, abs_mul, abs_of_pos Real.pi_pos] at hθ
    exact le_of_mul_le_mul_right (by rwa [one_mul]) Real.pi_pos
  obtain ⟨h5, h6⟩ := abs_le.1 h4
  have h7 : -1 ≤ n := by exact_mod_cast h5
  have h8 : n ≤ 1 := by exact_mod_cast h6
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  all_goals simp [← hn, bendAngle_neg, bendAngle_zero, bendAngle_pi]

/-- The coefficient is continuous along a continuous family of diagonal matrices. -/
theorem continuous_bendCoefficient_torusSU2 (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) {θ : ℝ → ℝ}
    (hθ : Continuous θ) :
    Continuous fun t => bendCoefficient δ e t (Gauge.torusSU2 (Circle.exp (θ t))) := by
  have h1 : Continuous fun t => (t, Gauge.torusSU2 (Circle.exp (θ t))) := by
    refine continuous_id.prodMk (continuous_induced_rng.2 (Continuous.matrix_diagonal
      (continuous_pi fun i => ?_)))
    have h2 := Circle.exp.continuous.comp hθ
    fin_cases i
    · exact continuous_subtype_val.comp h2
    · exact continuous_subtype_val.comp h2.inv
  have h2 := (continuous_bendCoefficient hδ hδ' he).comp h1
  exact h2

/-- **The normal vectors of the bent side at a central representation.** -/
theorem exists_normalVectors_bentSide_of_sq_eq_one (hab : IsStandardGenerators a b) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (he : |e| = 1) (t : ℝ) (x : FreeGroupBasis (Fin g) G) {χ : Γ →* Circle}
    (hχ : ∀ γ, (χ γ : ℂ) ^ 2 = 1)
    (h : abelianRep χ ∈ range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ =>
      sideRep hab i (bendBy δ e t) (fun A => (bendBy δ (-e) t A)⁻¹) (σ ∘ x)) :
    ∃ X Y : ℝ, 0 ≤ X ∧ Y ≤ 0 ∧ (0 < X ∨ Y < 0) ∧
      ∀ z ∈ normalVectors (range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ =>
        sideRep hab i (bendBy δ e t) (fun A => (bendBy δ (-e) t A)⁻¹) (σ ∘ x)) χ,
        ∃ w : Fin g → ℂ, ∀ r, z (standardTuple a b r) = ∑ k, sideMatrix i X Y r k * w k := by
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  obtain ⟨hb, θ, hθ, h₁, h₂⟩ := (abelianRep_mem_range_bentSide_iff hab hδ hδ' he x).1 h
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hπ] at h₁
  rw [mul_neg, mul_div_cancel₀ _ hπ] at h₂
  have hη := bentSide_abelianRep hab hδ hδ' he x hb h₁ h₂
  set η : G →* Circle := x.lift (update (χ ∘ a) i (Circle.exp (2 * π * θ)))
  have hηi : η (x i) = Circle.exp (2 * π * θ) := by simp [η]
  have hsin : ∀ {u : ℝ} {γ}, χ γ = Circle.exp u → Real.sin u = 0 := fun {u γ} h => by
    have h3 := hχ γ
    rw [sq, mul_self_eq_one_iff, h, Circle.coe_exp] at h3
    rw [← Complex.exp_ofReal_mul_I_im]
    rcases h3 with h3 | h3 <;> simp [h3]
  obtain ⟨h3, h4⟩ := bendAngle_eq_self_of_sin_eq_zero hδ hδ' he (t := t) (θ := 2 * π * θ) (by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have := abs_le.2 hθ
    nlinarith [Real.pi_pos]) (hsin h₁) (by simpa using hsin h₂)
  rw [h4, ← hηi] at h₁
  rw [h4, Circle.exp_neg, ← hηi] at h₂
  obtain ⟨N, -, -, hN⟩ := exists_normalMap_sideRep hab i x
    (fun s => isCommutingPair_bendBy hδ hδ' he s) (fun s => hasCoefficient_bendBy hδ hδ' he s)
    (fun s => (hasCoefficient_bendBy hδ hδ' he' s).inv) (exists_contDiff_bentSide hab hδ hδ' he)
    (fun s => exists_contDiff_leftInverse_sideRep hab i hδ hδ' he s x)
  obtain ⟨hN1, hN2⟩ := hN t η χ hη
  refine ⟨bendCoefficient δ e t (abelianRep η (x i)),
    -bendCoefficient δ (-e) t (abelianRep η (x i)), bendCoefficient_nonneg hδ hδ' he t _,
    neg_nonpos.2 (bendCoefficient_nonneg hδ hδ' he' t _), ?_, fun z hz => ?_⟩
  · rcases lt_or_ge (-1 / 2) (e * halfTrace (abelianRep η (x i))) with h | h
    · exact .inl (bendCoefficient_pos hδ hδ' he t h)
    · exact .inr (neg_lt_zero.2 (bendCoefficient_pos hδ hδ' he' t (by linarith)))
  · rw [hN1] at hz
    obtain ⟨w, rfl⟩ := hz
    obtain ⟨-, h5, h6, h7⟩ := hN2 w
    refine ⟨w, fun ⟨k, l⟩ => ?_⟩
    have h8 := Circle.coe_ne_zero (η (x i))
    have h9 : (η (x i) : ℂ) ^ 2 = 1 := by rw [← h₁, hχ]
    have hsum : ∑ k', (sideMatrix i (bendCoefficient δ e t (abelianRep η (x i)))
        (-bendCoefficient δ (-e) t (abelianRep η (x i))) (k, l) k' : ℂ) * w k' = _ :=
      Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun k' _ hk' => by
        simp [sideMatrix, hk'.symm]
    rw [hsum]
    rcases eq_or_ne k i with rfl | hk
    · fin_cases l
      · simp [standardTuple, sideMatrix, h6, h₁]
        field_simp
      · simp [standardTuple, sideMatrix, h7, h₂]
        field_simp
        linear_combination -(w k * bendCoefficient δ (-e) t (abelianRep η (x k))) * h9
    · fin_cases l
      · simp [standardTuple, sideMatrix, hk, (h5 k hk).1]
      · simp [standardTuple, sideMatrix, hk, (h5 k hk).2]

/-- **Clean meetings at central representations.**  If the two ends of the sweep have the same
orientation, the bent side and the representations of a handlebody meet cleanly at every central
representation that they have in common. -/
theorem meetCleanly_bentSide_of_sq_eq_one (hab : IsStandardGenerators a b) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (he : |e| = 1) (t : ℝ) {j : Γ →* G} (hj : Surjective j)
    (x : FreeGroupBasis (Fin g) G) (x₂ : FreeGroupBasis (Fin g) G₂)
    {D : Matrix (Fin g × Fin 2) (Fin g) ℝ}
    (hD : ∀ n k, D n k = exponentSum x (j (standardTuple a b n)) k)
    (h₁ : 0 < (-1) ^ g * (pairMatrix D (sideMatrix i 1 0)).det)
    (h₂ : 0 < (-1) ^ g * (pairMatrix D (sideMatrix i 0 (-1))).det) {χ : Γ →* Circle}
    (hχ : ∀ γ, (χ γ : ℂ) ^ 2 = 1)
    (hχ₁ : abelianRep χ ∈ range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j)
    (hχ₂ : abelianRep χ ∈ range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ =>
      sideRep hab i (bendBy δ e t) (fun A => (bendBy δ (-e) t A)⁻¹) (σ ∘ x₂)) :
    MeetCleanly (range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j)
      (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ =>
        sideRep hab i (bendBy δ e t) (fun A => (bendBy δ (-e) t A)⁻¹) (σ ∘ x₂)) χ := by
  obtain ⟨X, Y, hX, hY, hXY, hz⟩ :=
    exists_normalVectors_bentSide_of_sq_eq_one hab hδ hδ' he t x₂ hχ hχ₂
  have hdet : (pairMatrix D (sideMatrix i X Y)).det ≠ 0 := fun h0 => by
    have h3 := det_pairMatrix_sideMatrix D i X Y
    rw [h0] at h3
    have h4 : X * ((-1) ^ g * (pairMatrix D (sideMatrix i 1 0)).det) +
        -Y * ((-1) ^ g * (pairMatrix D (sideMatrix i 0 (-1))).det) = 0 := by
      linear_combination -(-1) ^ g * h3
    rcases hXY with h | h
    · exact (add_pos_of_pos_of_nonneg (mul_pos h h₁) (mul_nonneg (neg_nonneg.2 hY) h₂.le)).ne' h4
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg hX h₁.le) (mul_pos (neg_pos.2 h) h₂)).ne' h4
  have h0 : (fun γ => (0 : ℂ) * ((χ γ : ℂ) ^ 2 - 1)) = 0 := funext fun γ => zero_mul _
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz₁, hz₂⟩
    refine ⟨0, h0.trans ?_⟩
    obtain ⟨f, hf⟩ := exists_addMonoidHom_of_mem_normalVectors hj hχ hχ₁ hz₁
    obtain ⟨w, hw⟩ := hz z hz₂
    -- the real and the imaginary part vanish
    have key : ∀ φ : ℂ →ₗ[ℝ] ℝ, ∀ k, φ (f (.ofMul (x k))) = 0 := fun φ k => by
      have h3 : pairMatrix D (sideMatrix i X Y) *ᵥ
          (Sum.elim (fun k => φ (f (.ofMul (x k)))) (fun k => φ (w k)) ∘ (sides g).symm) = 0 := by
        funext n
        have h4 : φ (f (.ofMul (j (standardTuple a b n)))) = ∑ k,
            exponentSum x (j (standardTuple a b n)) k * φ (f (.ofMul (x k))) :=
          apply_eq_sum_exponentSum x (φ.toAddMonoidHom.comp f) _
        have h5 : φ (z (standardTuple a b n)) = ∑ k, sideMatrix i X Y n k * φ (w k) := by
          rw [hw, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Complex.real_smul, map_smul, smul_eq_mul]
        rw [mulVec, dotProduct, ← Equiv.sum_comp (sides g), Fintype.sum_sum_type]
        rw [hf, h5] at h4
        simp [pairMatrix, hD, h4]
      have h4 := congrFun (eq_zero_of_mulVec_eq_zero hdet h3) (sides g (.inl k))
      simpa using h4
    have hφ : ∀ φ : ℂ →ₗ[ℝ] ℝ, ∀ γ, φ (z γ) = 0 := fun φ γ => by
      rw [← hf]
      refine (apply_eq_sum_exponentSum x (φ.toAddMonoidHom.comp f) _).trans
        (Finset.sum_eq_zero fun k _ => ?_)
      exact mul_eq_zero_of_right _ (key φ k)
    exact funext fun γ => Complex.ext (hφ Complex.reLm γ).symm (hφ Complex.imLm γ).symm
  · rintro _ ⟨c, rfl⟩
    exact ⟨(isRegularAt_range x hj hχ₁).coboundary_mem c, coboundary_mem_normalVectors (by
      rintro k _ ⟨σ, rfl⟩
      exact ⟨SU2Rep.conj k σ, bentSide_conj hab hδ hδ' he t k σ⟩) hχ₂ c⟩

end Sweep

open Sweep

variable {g m : ℕ} {F Γ G G₂ : Type*} [Group F] [Group Γ] [Group G] [Group G₂] {a b : Fin g → F}
  [HasTraceCharts G (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]

/-- **The number of irreducible meetings along a sweep.**  One handlebody is moved by twists along
positive curves, and the other one is bent on the handle `k`.  The common characters move along
lines of the same direction `ℓ`.  Then the number of irreducible classes that the two sides have in
common, minus half of the sum of the indices at the common characters, is the same at any two times
at which the two sides meet cleanly. -/
theorem compactIntersectionNumber_sub_sum_lineIndex_eq {B : FreeGroupBasis (Fin g ⊕ Fin g) F}
    (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i)) {p : F →* Γ} (hp : Surjective p)
    (hab : IsStandardGenerators (p ∘ a) (p ∘ b))
    -- the first side
    {j : Γ →* G} (hj : Surjective j) (x : FreeGroupBasis (Fin g) G) {T : Fin m → HandleCurve Γ g}
    (hT : ∀ i, (T i).IsPositive (p ∘ a) (p ∘ b)) (hTd : IsDetecting T)
    -- the bent sides
    (x₂ : FreeGroupBasis (Fin g) G₂) {k : Fin g} {δ e : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : |e| = 1) {D : Matrix (Fin g × Fin 2) (Fin g) ℝ}
    (hD : ∀ n l, D n l = exponentSum x (j (standardTuple (p ∘ a) (p ∘ b) n)) l)
    (hD₁ : 0 < (-1) ^ g * (pairMatrix D (sideMatrix k 1 0)).det)
    (hD₂ : 0 < (-1) ^ g * (pairMatrix D (sideMatrix k 0 (-1))).det)
    -- the orientations
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation (p ∘ a) (p ∘ b) oS)
    -- the common characters
    {κ : Type*} [Fintype κ] {v : κ → Additive F →+ ℝ} {y : Additive G →+ ℝ} {ℓ : Additive F →+ ℝ}
    (hℓ : y.comp (j.comp p).toAdditive = ℓ) {θ τ : κ → C(ℝ, ℝ)}
    (hvb : ∀ n, ∀ i ≠ k, v n (.ofMul (b i)) = 0) (hℓb : ∀ i ≠ k, ℓ (.ofMul (b i)) = 0)
    (hθ : ∀ n t, θ n t ∈ Icc (-(1 / 2)) (1 / 2))
    (hva : ∀ n t, bendAngle δ e t (2 * π * θ n t) / (2 * π) = (v n + τ n t • ℓ) (.ofMul (a k)))
    (hvk : ∀ n t, -(bendAngle δ (-e) t (2 * π * θ n t) / (2 * π)) =
      (v n + τ n t • ℓ) (.ofMul (b k)))
    (hχ : ∀ t, BijOn (fun n => character (v n + τ n t • ℓ)) univ
      {χ | abelianRep χ ∈ movedRestrictions p j id ∧ abelianRep χ ∈ (fun ρ => ρ.comp p) ''
        range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ =>
          sideRep hab k (bendBy δ e t) (fun A => (bendBy δ (-e) t A)⁻¹) (σ ∘ x₂)})
    (hcentral : ∀ n, (∀ t γ, (character (v n + τ n t • ℓ) γ : ℂ) ^ 2 = 1) ∨
      ∀ t, ∃ γ, (character (v n + τ n t • ℓ) γ : ℂ) ^ 2 ≠ 1)
    {A : κ → ℝ × (Fin m → ℝ) → ℝ} (hA : ∀ n, IsArgument a b
      (fun q : ℝ × (Fin m → ℝ) => v n + q.1 • ℓ) (fun q =>
        normalVectors (movedRestrictions p j (twistProd T q.2)) (character (v n + q.1 • ℓ))) (A n))
    -- the positions at both ends
    {t₀ t₁ : ℝ} {s₀ s₁ : Fin m → ℝ}
    (h₀ : ∀ χ : Γ →* Circle,
      abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
      abelianRep χ ∈ range (fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ =>
        sideRep hab k (bendBy δ e t₀) (fun A => (bendBy δ (-e) t₀ A)⁻¹) (σ ∘ x₂)) →
      MeetCleanly (twistProd T s₀ '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j)
        (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ =>
          sideRep hab k (bendBy δ e t₀) (fun A => (bendBy δ (-e) t₀ A)⁻¹) (σ ∘ x₂)) χ)
    (h₁ : ∀ χ : Γ →* Circle,
      abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
      abelianRep χ ∈ range (fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ =>
        sideRep hab k (bendBy δ e t₁) (fun A => (bendBy δ (-e) t₁ A)⁻¹) (σ ∘ x₂)) →
      MeetCleanly (twistProd T s₁ '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j)
        (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ =>
          sideRep hab k (bendBy δ e t₁) (fun A => (bendBy δ (-e) t₁ A)⁻¹) (σ ∘ x₂)) χ)
    -- the maps of irreducible classes
    {R₀ R₁ : irreducibleLocus G → irreducibleLocus Γ}
    {S₀ S₁ : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hR₀ : IsMovedRestriction j (twistProd T s₀) R₀)
    (hR₁ : IsMovedRestriction j (twistProd T s₁) R₁)
    (hS₀ : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂), (S₀ ⟨RepSpace.mk τ, hτ⟩).1 =
      RepSpace.mk (sideRep hab k (bendBy δ e t₀) (fun A => (bendBy δ (-e) t₀ A)⁻¹) (τ ∘ x₂)))
    (hS₁ : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂), (S₁ ⟨RepSpace.mk τ, hτ⟩).1 =
      RepSpace.mk (sideRep hab k (bendBy δ e t₁) (fun A => (bendBy δ (-e) t₁ A)⁻¹) (τ ∘ x₂))) :
    (compactIntersectionNumber o₁ o₂ oS R₀ S₀ : ℝ) - (∑ n, lineIndex a b k (v n + τ n t₀ • ℓ)
        (normalVectors (movedRestrictions p j (twistProd T s₀)) (character (v n + τ n t₀ • ℓ)))
        (A n (τ n t₀, s₀)) (bendCoefficient δ e t₀ (Gauge.torusSU2 (Circle.exp (2 * π * θ n t₀))))
        (-bendCoefficient δ (-e) t₀ (Gauge.torusSU2 (Circle.exp (2 * π * θ n t₀))))) / 2 =
      compactIntersectionNumber o₁ o₂ oS R₁ S₁ - (∑ n, lineIndex a b k (v n + τ n t₁ • ℓ)
        (normalVectors (movedRestrictions p j (twistProd T s₁)) (character (v n + τ n t₁ • ℓ)))
        (A n (τ n t₁, s₁)) (bendCoefficient δ e t₁ (Gauge.torusSU2 (Circle.exp (2 * π * θ n t₁))))
        (-bendCoefficient δ (-e) t₁ (Gauge.torusSU2 (Circle.exp (2 * π * θ n t₁))))) / 2 := by
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  have hR : p (commutatorProd a b g) = 1 := by
    rw [← hab.commutatorProd_eq_one, map_commutatorProd]
    rfl
  let h : ℝ → (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ :=
    fun t σ => sideRep hab k (bendBy δ e t) (fun A => (bendBy δ (-e) t A)⁻¹) (σ ∘ x₂)
  let w (n : κ) (t : ℝ) : Additive F →+ ℝ := v n + τ n t • ℓ
  -- the common characters
  have hmem : ∀ n t, character (w n t) ∈ {χ | abelianRep χ ∈ movedRestrictions p j id ∧
      abelianRep χ ∈ (fun ρ => ρ.comp p) '' range (h t)} := fun n t => (hχ t).mapsTo (mem_univ n)
  choose α hα using fun n t => exists_comp_eq_of_abelianRep_mem hp hj (hmem n t).1
  let χ (n : κ) (t : ℝ) : Γ →* Circle := (α n t).comp j
  have hχw : ∀ n t, (χ n t).comp p = character (w n t) := fun n t => (hα n t).symm
  have hχ₁ : ∀ n t, abelianRep (χ n t) ∈
      range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j := fun n t =>
    ⟨abelianRep (α n t), rfl⟩
  have hχ₂ : ∀ n t, abelianRep (χ n t) ∈ range (h t) := fun n t => by
    obtain ⟨ρ, hρ, h1⟩ := (hmem n t).2
    rw [← hχw] at h1
    have h2 : ρ = abelianRep (χ n t) := (MonoidHom.cancel_right hp).1 h1
    rwa [h2] at hρ
  have hexp : ∀ n t γ, χ n t (p γ) = Circle.exp (2 * π * w n t (.ofMul γ)) := fun n t γ =>
    DFunLike.congr_fun (hχw n t) γ
  have hwb : ∀ n t, ∀ i ≠ k, w n t (.ofMul (b i)) = 0 := fun n t i hi => by
    simp [w, hvb n i hi, hℓb i hi]
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have hβ : ∀ n t, h t (abelianRep (x₂.lift (update (χ n t ∘ p ∘ a) k
      (Circle.exp (2 * π * θ n t))))) = abelianRep (χ n t) := fun n t =>
    bentSide_abelianRep hab hδ hδ' he x₂
      (fun i hi => (hexp n t (b i)).trans (by rw [hwb n t i hi, mul_zero, Circle.exp_zero]))
      ((hexp n t (a k)).trans (by rw [← hva, mul_div_cancel₀ _ hπ]))
      ((hexp n t (b k)).trans (by rw [← hvk, mul_neg, mul_div_cancel₀ _ hπ]))
  -- the matrices of the first side
  choose u hu using fun n => exists_logarithm (Φ := fun _ => 1) (s := 0) .one hp hj x (hmem n 0).1
  have hV : ∀ n, ∃ V : C(ℝ × (Fin m → ℝ), unitaryGroup (Fin g) ℂ), ∀ q, HasMatrix a b
      (v n + q.1 • ℓ) (V q).1
        (normalVectors (movedRestrictions p j (twistProd T q.2)) (character (v n + q.1 • ℓ))) :=
    fun n => (isStratifiedFamily_twistProd T).exists_hasMatrix_of_character_eq ha hb hp hR hj x
      (S := ℝ × (Fin m → ℝ)) continuous_snd (w := fun q => u n + (q.1 - τ n 0) • y)
      (fun i => by simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply]; fun_prop)
      (fun i => by simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply]; fun_prop)
      fun q => by
        have h1 : v n + q.1 • ℓ = w n 0 + (q.1 - τ n 0) • ℓ := by
          simp only [w]
          module
        rw [h1, character_add (w n 0), character_add (u n), hu, ← hℓ]
        rfl
  choose V hV using hV
  -- the matrices of the bent sides
  let X (e : ℝ) (n : κ) (t : ℝ) : ℝ :=
    bendCoefficient δ e t (Gauge.torusSU2 (Circle.exp (2 * π * θ n t)))
  have hX : ∀ {e}, |e| = 1 → ∀ n, Continuous (X e n) := fun he n =>
    continuous_bendCoefficient_torusSU2 hδ hδ' he (by fun_prop)
  have hside : ∀ n t, IsSidePoint (w n t (.ofMul (a k))) (w n t (.ofMul (b k))) (X e n t)
      (-X (-e) n t) := fun n t => by
    rw [← hva, ← hvk]
    exact isSidePoint_bend hδ hδ' he t (hθ n t)
  have hwc : ∀ n γ, Continuous fun t => w n t γ := fun n γ => by
    simp only [w, AddMonoidHom.add_apply, AddMonoidHom.smul_apply]
    fun_prop
  choose W hW using fun n => exists_hasMatrix_angleSide ha hb (hX he n) (hX he' n).neg
    (fun i => hwc n _) (fun i hi t => hwb n t i hi) (hwc n _) (hside n)
  have hWn : ∀ n t, HasMatrix a b (w n t) (W n t).1
      (normalVectors ((fun ρ => ρ.comp p) '' range (h t)) (character (w n t))) := fun n t => by
    have h1 := normalVectors_bentSide hab hδ hδ' he x₂ B hp
      (fun l => congrArg p (congrFun ha l).symm) (fun l => congrArg p (congrFun hb l).symm)
      (hβ n t) (hχw n t)
    have h2 : abelianRep (x₂.lift (update (χ n t ∘ p ∘ a) k (Circle.exp (2 * π * θ n t)))) (x₂ k) =
        Gauge.torusSU2 (Circle.exp (2 * π * θ n t)) := by
      simp [abelianRep]
    rw [h2, ← ha, ← hb] at h1
    rw [h1]
    exact (hW n t).1
  have hmove : ∀ s : Fin m → ℝ, movedRestrictions p j (twistProd T s) = (fun ρ => ρ.comp p) ''
      (twistProd T s '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) := fun s => by
    rw [← range_comp, ← range_comp]
    rfl
  -- the exchange
  have key := compactIntersectionNumber_sub_sum_argument_eq ha hb hp hab hT hTd x x₂ ho₁ ho₂ hoS
    (f := fun _ σ => σ.comp j) (h := h)
    (fun γ => ⟨1, fun _ => j γ, fun z => z.2 0, (contDiff_apply ℝ _ _).comp contDiff_snd,
      fun _ _ => rfl⟩) (exists_contDiff_bentSide hab hδ hδ' he) (fun _ _ _ => rfl)
    (bentSide_conj hab hδ hδ' he)
    (fun _ i => by
      obtain ⟨γ, hγ⟩ := hj (x i)
      exact ⟨1, fun _ => γ, fun z => z 0, contDiff_apply ℝ _ _,
        fun σ => congrArg (fun g p q => (σ g).1 p q) hγ⟩)
    (fun t => exists_contDiff_leftInverse_sideRep hab k hδ hδ' he t x₂) ordConnected_univ
    (χ := fun n t => χ n t) (α := fun n t => α n t) (fun _ _ => rfl) (fun n t => hβ n t)
    (fun t n n' hn => (hχ t).injOn (mem_univ n) (mem_univ n') (by
      have h1 := congrArg (fun η : Γ →* Circle => η.comp p) hn
      simpa only [hχw] using h1))
    (fun t η h1 h2 => by
      obtain ⟨n, -, hn⟩ := (hχ t).surjOn (a := η.comp p) ⟨by
        obtain ⟨σ, hσ⟩ := h1
        exact ⟨σ, congrArg (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ρ.comp p) hσ⟩,
          ⟨_, h2, rfl⟩⟩
      exact ⟨n, (MonoidHom.cancel_right hp).1 ((hχw n t).trans hn)⟩)
    (fun n t => exists_angleMatrix_bentSide hab hδ hδ' he t x₂ _ (by
      have h1 : D = of fun n l => (exponentSum x (j (standardTuple (p ∘ a) (p ∘ b) n)) l : ℝ) := by
        ext n l
        exact hD n l
      rw [h1]
      exact hasAngleMatrix_of_comp _ (fun _ _ => rfl) x (by simp [abelianRep, Gauge.coe_torusSU2]))
      hD₁ hD₂)
    (fun n => (hcentral n).imp (fun h1 t => hp.forall.2 fun γ => by
        have h2 := h1 t γ
        rwa [← hχw] at h2) fun h1 t => by
        obtain ⟨γ, hγ⟩ := h1 t
        exact ⟨p γ, by rwa [← hχw] at hγ⟩)
    (fun n t h1 => meetCleanly_bentSide_of_sq_eq_one hab hδ hδ' he t hj x x₂ hD hD₁ hD₂ h1
      (hχ₁ n t) (hχ₂ n t))
    (v := fun n t => w n t) (fun n t => hχw n t) (fun n γ => (hwc n γ).comp continuous_subtype_val)
    (V := fun n => ⟨fun q => V n (τ n q.1, q.2), by fun_prop⟩)
    (W := fun n => ⟨fun t => W n t, by fun_prop⟩)
    (fun n q => by
      rw [← hmove]
      exact hV n (τ n q.1, q.2))
    (fun n t => hWn n t)
    (A := fun n => ⟨fun q => A n (τ n q.1, q.2), by
      have := (hA n).1
      fun_prop⟩)
    (D := fun n => ⟨fun t => ∑ i, lineArgument a b k (w n t) (X e n t) (-X (-e) n t) i,
      (continuous_finsetSum _ fun i _ => continuous_lineArgument (hX he n) (hX he' n).neg
        (fun i => hwc n _) (hwc n _) (hside n) i).comp continuous_subtype_val⟩)
    (fun n q => Circle.ext (((hA n).det_eq (hV n (τ n q.1, q.2))).trans (by
      rw [Circle.coe_exp]
      push_cast
      rfl)))
    (fun n t => (hW n t).2) (q := (⟨t₀, mem_univ _⟩, s₀)) (q' := (⟨t₁, mem_univ _⟩, s₁))
    (fun n => h₀ _ (hχ₁ n t₀) (hχ₂ n t₀)) (fun n => h₁ _ (hχ₁ n t₁) (hχ₂ n t₁)) hR₀ hR₁ hS₀ hS₁
  have hm : ∀ n t (s : Fin m → ℝ), phase (1 - ((W n t)⁻¹ * V n (τ n t, s)).1) / π =
      meetingAngle a b (w n t) (normalVectors (movedRestrictions p j (twistProd T s))
        (character (w n t))) (angleSide a b (w n t) (update 1 k (X e n t))
          (update 0 k (-X (-e) n t))) := fun n t s =>
    ((hV n (τ n t, s)).meetingAngle_eq (hW n t).1).symm
  simp only [ContinuousMap.coe_mk, hm] at key
  exact key

end ComparisonTheorems.Walker
