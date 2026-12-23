/-
The linearised equation for the meetings near an abelian one.
-/
import Canon.Lemmas.Walker.WallCrossing.LetterVelocity
import Canon.Lemmas.Walker.WallCrossing.LocalSign
import Canon.Lemmas.Walker.WallCrossing.WallZero

/-!
# The linearised equation near an abelian meeting

Two maps `f₁`, `f₂` of representations that commute with conjugation meet at diagonal
representations.  The derivative of the equation for the meetings of the twists of `f₁` with `f₂`
splits into a real matrix on the diagonal parts and a complex linear pencil on the upper right
entries.  The meeting is clean at a time at which this pencil has no solutions but those of
conjugation.

## Main definitions

* `ComparisonTheorems.Walker.relationForm`: the relation of the surface group.
* `ComparisonTheorems.Walker.conjDirection`: the directions of conjugation.

## Main results

* `ComparisonTheorems.Walker.isCleanPair_iff`: clean meetings in terms of the upper right entries.
* `ComparisonTheorems.Walker.wallCoords_fderiv_wallEquation`: the derivative of the equation.
* `ComparisonTheorems.Walker.exists_isWallDerivative`: the linearised equation.
-/

open Matrix SU2Rep WittenVolume Casson.HeegaardSign
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] {a b : Fin g → Γ}

/-! ### The relation of the surface -/

/-- The relation of the surface group for the values of a crossed homomorphism on the letters. -/
def relationForm (a b : Fin g → Γ) (χ : Γ →* Circle) : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  ∑ k, ((1 - (χ (b k) : ℂ) ^ 2) • LinearMap.proj (k, 0) -
    (1 - (χ (a k) : ℂ) ^ 2) • LinearMap.proj (k, 1))

/-- Crossed homomorphisms satisfy the relation. -/
theorem relationForm_of_isCrossed (hab : IsStandardGenerators a b) {χ : Γ →* Circle} {u : Γ → ℂ}
    (hu : IsCrossed χ u) : relationForm a b χ (u ∘ standardTuple a b) = 0 := by
  have h1 : ∀ k : Fin g, u (handle (standardTuple a b) k) =
      (1 - (χ (b k) : ℂ) ^ 2) * u (a k) - (1 - (χ (a k) : ℂ) ^ 2) * u (b k) := fun k =>
    hu.apply_commutator (a k) (b k)
  have h2 : ∀ n (hn : n ≤ g), χ (relator (standardTuple a b) n) = 1 ∧
      u (relator (standardTuple a b) n) =
        ∑ k : Fin n, u (handle (standardTuple a b) (Fin.castLE hn k)) := by
    intro n
    induction n with
    | zero => exact fun _ => by simp [relator_zero, hu.apply_one]
    | succ n ih =>
      intro hn
      obtain ⟨h3, h4⟩ := ih (by omega)
      have h5 := relator_succ (standardTuple a b) ⟨n, hn⟩
      simp only at h5
      rw [h5, map_mul, h3, hu, h3, h4, Fin.sum_univ_castSucc]
      refine ⟨by simp [handle], ?_⟩
      rw [Circle.coe_one, one_pow, one_mul]
      rfl
  have h3 := (h2 g le_rfl).2
  have h4 : relator (standardTuple a b) g = 1 := by
    simpa using hab.relator_comp_eq_one (MonoidHom.id Γ)
  rw [h4, hu.apply_one] at h3
  simp only [Fin.castLE_rfl, id, h1] at h3
  rw [relationForm, LinearMap.sum_apply]
  exact h3.symm

/-- The relation sees the letters of a handle. -/
theorem relationForm_handleVector (a b : Fin g → Γ) (χ : Γ →* Circle) (i : Fin g) (q : Fin 2) :
    relationForm a b χ (handleVector i q 0 1) =
      -(-1) ^ (q : ℕ) * (1 - (χ (standardTuple a b (i, q)) : ℂ) ^ 2) := by
  rw [relationForm, LinearMap.sum_apply, Finset.sum_eq_single i]
  · fin_cases q <;> simp [standardTuple, handleVector]
  · intro k _ hk
    simp [hk, handleVector]
  · simp

/-! ### The velocities -/

/-- The velocity of the moves of the letters. -/
theorem su2Mat_moveParam (i : Fin g) (q : Fin 2) (v : ℂ) (μ : Fin 3 → ℝ) (p : Fin g × Fin 2) :
    (su2Mat (moveParam i q v μ (p, 0)) (moveParam i q v μ (p, 1)) (moveParam i q v μ (p, 2))
        0 0).im = 0 ∧
      su2Mat (moveParam i q v μ (p, 0)) (moveParam i q v μ (p, 1)) (moveParam i q v μ (p, 2)) 0 1 =
        handleVector i q (v * μ 0) (μ 1 + μ 2 * Complex.I) p := by
  have hq : (i, 1 - q) ≠ (i, q) := fun h => by
    have := congrArg Prod.snd h
    fin_cases q <;> simp at this
  rw [handleVector]
  by_cases hp : p = (i, q)
  · subst hp
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hq.symm, add_zero]
    refine ⟨by simp [su2Mat, moveParam], ?_⟩
    simp only [su2Mat, moveParam, LinearMap.coe_mk, AddHom.coe_mk, if_true, of_apply, cons_val_zero,
      cons_val_one, cons_val]
    conv_rhs => rw [← Complex.re_add_im v]
    push_cast
    ring
  · rw [Pi.add_apply, Pi.single_eq_of_ne hp, zero_add]
    by_cases hp' : p = (i, 1 - q)
    · subst hp'
      rw [Pi.single_eq_same]
      exact ⟨by simp [su2Mat, moveParam, hq], by simp [su2Mat, moveParam, hq]⟩
    · rw [Pi.single_eq_of_ne hp']
      exact ⟨by simp [su2Mat, moveParam, hp, hp'], by simp [su2Mat, moveParam, hp, hp']⟩

/-- The vector of a handle, multiplied by numbers at the letters. -/
theorem mul_handleVector (c : Fin g × Fin 2 → ℂ) (i : Fin g) (q : Fin 2) (u v : ℂ)
    (p : Fin g × Fin 2) :
    c p * handleVector i q u v p = handleVector i q (c (i, q) * u) (c (i, 1 - q) * v) p := by
  simp only [handleVector, Pi.add_apply, Pi.single_apply, mul_add, mul_ite, mul_zero]
  congr 1 <;> split_ifs with h <;> simp [h]

/-- A twist does not move diagonal representations. -/
theorem HasAngleMatrix.handleTwist {G : Type*} [Group G] (hab : IsStandardGenerators a b)
    (i : Fin g) (t : ℝ) {κ : Type*} {y : κ → Γ}
    {f : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {x : FreeGroupBasis (Fin g) G} {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ}
    {D : Matrix κ (Fin g) ℝ} (h : HasAngleMatrix y f x σ₀ D)
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ)) (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0) :
    HasAngleMatrix y (fun σ => Walker.handleTwist hab i t (f σ)) x σ₀ D := by
  intro θ
  refine ⟨_, _, _, by rw [zero_smul, nearRep_zero], hasVelocity_nearRep x σ₀ (ofParts θ 0), ?_,
    familyVelocity_nearRep_apply x σ₀ (ofParts θ 0), fun p =>
      h.familyVelocity_apply hf hc hσ₀ (ofParts θ 0) p⟩
  simp only [handleTwist_of_not_isIrreducible hab i t
    (not_isIrreducible_of_diag (map_nearRep_apply_of_diag hc x hσ₀ θ _))]
  exact hasVelocity_map_nearRep hf x σ₀ _

/-! ### Clean pairs -/

/-- The upper right entries of the letters for a direction of conjugation of two diagonal
representations. -/
def conjDirection (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) (τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ)
    (p : Fin g × Fin 2) : ℂ :=
  1 - Sum.elim (fun j => (σ₀ (x₁ j)).1 0 0) (fun j => (τ₀ (x₂ j)).1 0 0) ((sides g).symm p) ^ 2

/-- **Clean meetings at diagonal representations.**  If the derivatives of two maps in the diagonal
directions are transverse, then they meet cleanly if and only if the upper right entries of their
velocities agree in the directions of conjugation alone. -/
theorem isCleanPair_iff {y : Fin g × Fin 2 → Γ} (hy : Function.Surjective (FreeGroup.lift y))
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    {f₁ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {f₂ : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf₁ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f₁ σ γ).1 p q)
    (hf₂ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (f₂ τ γ).1 p q)
    (hc₁ : ∀ k σ, f₁ (SU2Rep.conj k σ) = SU2Rep.conj k (f₁ σ))
    (hc₂ : ∀ k τ, f₂ (SU2Rep.conj k τ) = SU2Rep.conj k (f₂ τ))
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0) (hτ₀ : ∀ γ, (τ₀ γ).1 0 1 = 0) (h₀ : f₁ σ₀ = f₂ τ₀)
    {D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ}
    (hD₁ : HasAngleMatrix y f₁ x₁ σ₀ (Matrix.of fun p j => D p (sides g (Sum.inl j))))
    (hD₂ : HasAngleMatrix y f₂ x₂ τ₀ (Matrix.of fun p j => -D p (sides g (Sum.inr j))))
    (hdet : D.det ≠ 0) {C₁ C₂ : (Fin g → ℂ) → Γ → ℂ}
    (hC₁ : ∀ v γ, familyVelocity (fun ξ => f₁ (nearRep x₁ σ₀ ξ)) 0 v γ 0 1 = C₁ (offPart _ v) γ)
    (hC₂ : ∀ v γ, familyVelocity (fun ξ => f₂ (nearRep x₂ τ₀ ξ)) 0 v γ 0 1 = C₂ (offPart _ v) γ) :
    IsCleanPair f₁ f₂ σ₀ τ₀ ↔ ∀ z : Fin g × Fin 2 → ℂ,
      (∀ p, C₁ (fun j => z (sides g (Sum.inl j))) (y p) =
        C₂ (fun j => z (sides g (Sum.inr j))) (y p)) →
      ∃ c : ℂ, z = c • conjDirection x₁ x₂ σ₀ τ₀ := by
  constructor
  · intro h z hz
    have hv := hasVelocity_map_nearRep hf₁ x₁ σ₀ (ofParts 0 fun j => z (sides g (Sum.inl j)))
    have hw := hasVelocity_map_nearRep hf₂ x₂ τ₀ (ofParts 0 fun j => z (sides g (Sum.inr j)))
    have h1 : familyVelocity (fun ξ => f₁ (nearRep x₁ σ₀ ξ)) 0
          (ofParts 0 fun j => z (sides g (Sum.inl j))) =
        familyVelocity (fun ξ => f₂ (nearRep x₂ τ₀ ξ)) 0
          (ofParts 0 fun j => z (sides g (Sum.inr j))) := by
      refine ext_cocycles hy (ρ := f₁ σ₀) (by simpa using hv.mem_cocycles)
        (by simpa [h₀] using hw.mem_cocycles) fun p => ext_su2 (hv.mem_su2 _) (hw.mem_su2 _) ?_ ?_
      · rw [hD₁.familyVelocity_apply hf₁ hc₁ hσ₀, hD₂.familyVelocity_apply hf₂ hc₂ hτ₀,
          diagPart_ofParts, diagPart_ofParts, mulVec_zero, mulVec_zero]
      · rw [hC₁, hC₂, offPart_ofParts, offPart_ofParts, hz]
    obtain ⟨C, hC, hC1, hC2⟩ := h
      (fun s => nearRep x₁ σ₀ (s • ofParts 0 fun j => z (sides g (Sum.inl j))))
      (fun s => nearRep x₂ τ₀ (s • ofParts 0 fun j => z (sides g (Sum.inr j)))) _ _ _ (by simp)
      (by simp) (hasVelocity_nearRep x₁ σ₀ _) (hasVelocity_nearRep x₂ τ₀ _) hv (h1 ▸ hw)
    refine ⟨-C 0 1, funext ((sides g).forall_congr_right.1 ?_)⟩
    rintro (j | j)
    · have h2 := offPart_of_eq_coboundaryMap x₁ hσ₀ hC1 j
      rw [offPart_ofParts, ← neg_mul_neg, neg_sub] at h2
      simpa [conjDirection] using h2
    · have h2 := offPart_of_eq_coboundaryMap x₂ hτ₀ hC2 j
      rw [offPart_ofParts, ← neg_mul_neg, neg_sub] at h2
      simpa [conjDirection] using h2
  · intro hK σ τ Y₁ Y₂ X hσ hτ hY₁ hY₂ hX₁ hX₂
    have h5 := hY₁.eq_familyVelocity hf₁ x₁ hX₁
    have h6 := hY₂.eq_familyVelocity hf₂ x₂ hX₂
    rw [hσ] at h5
    rw [hτ] at h6
    obtain ⟨c, hc⟩ := hK (fun p => Sum.elim (offPart _ (sideCoords x₁ Y₁))
      (offPart _ (sideCoords x₂ Y₂)) ((sides g).symm p)) fun p => by
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        rw [← hC₁, ← hC₂, ← h5, ← h6]
    have hd : (fun p => Sum.elim (diagPart _ (sideCoords x₁ Y₁)) (diagPart _ (sideCoords x₂ Y₂))
        ((sides g).symm p)) = 0 := by
      refine eq_zero_of_mulVec_eq_zero hdet (funext fun p => ?_)
      have h7 := hD₁.familyVelocity_apply hf₁ hc₁ hσ₀ (sideCoords x₁ Y₁) p
      have h8 := hD₂.familyVelocity_apply hf₂ hc₂ hτ₀ (sideCoords x₂ Y₂) p
      rw [← h5] at h7
      rw [← h6, h7] at h8
      simp only [mulVec, dotProduct, of_apply, neg_mul, Finset.sum_neg_distrib] at h8
      simp [mulVec, dotProduct, ← (sides g).sum_comp, Fintype.sum_sum_type, h8]
    refine ⟨su2Mat 0 (-c).re (-c).im, su2Mat_mem _ _ _, ?_, ?_⟩
    · rw [← hσ]
      refine hY₁.eq_coboundaryMap_of_offPart x₁ (by rwa [hσ]) (fun j => ?_) fun j => ?_
      · simpa using congrFun hd (sides g (Sum.inl j))
      · rw [hσ, ← neg_mul_neg, neg_neg, neg_sub]
        simpa [conjDirection] using congrFun hc (sides g (Sum.inl j))
    · rw [← hτ]
      refine hY₂.eq_coboundaryMap_of_offPart x₂ (by rwa [hτ]) (fun j => ?_) fun j => ?_
      · simpa using congrFun hd (sides g (Sum.inr j))
      · rw [hτ, ← neg_mul_neg, neg_neg, neg_sub]
        simpa [conjDirection] using congrFun hc (sides g (Sum.inr j))

/-! ### The linearised equation -/

/-- The direction of the handle on the letters. -/
theorem IsHandleDirection.comp_standardTuple {i : Fin g} {χ : Γ →* Circle} {d : Γ → ℂ}
    (hd : IsHandleDirection a b i χ d) (q : Fin 2) : d ∘ standardTuple a b =
      handleVector i q (1 - (χ (standardTuple a b (i, q)) : ℂ) ^ 2)
        (1 - (χ (standardTuple a b (i, 1 - q)) : ℂ) ^ 2) := by
  funext ⟨k, r⟩
  rw [Function.comp_apply, hd.2, handleVector, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases hk : k = i
  · subst hk
    fin_cases q <;> fin_cases r <;> simp
  · simp [hk]

/-- The derivative of the equation at a common diagonal value of two families. -/
theorem wallCoords_fderiv_wallEquation (hab : IsStandardGenerators a b) (i : Fin g) (q : Fin 2)
    {P Q : (Fin g × Fin 3 → ℝ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hP : ∀ γ j k, ContDiff ℝ ∞ fun ξ => (P ξ γ).1 j k)
    (hQ : ∀ γ j k, ContDiff ℝ ∞ fun ξ => (Q ξ γ).1 j k) {χ : Γ →* Circle}
    (hP₀ : P 0 = abelianRep χ) (hQ₀ : Q 0 = abelianRep χ) (v : ℂ) (t : ℝ)
    (x : Slot g ⊕ Fin 3 → ℝ) :
    wallCoords g (fderiv ℝ (wallEquation hab i q v P Q t) 0 x) =
      (fun p => (familyVelocity (fun ξ => handleTwist hab i t (P ξ)) 0 (firstSide g x)
          (standardTuple a b p) 0 0).im -
        (familyVelocity Q 0 (secondSide g x) (standardTuple a b p) 0 0).im,
      ((fun p => familyVelocity (fun ξ => handleTwist hab i t (P ξ)) 0 (firstSide g x)
          (standardTuple a b p) 0 1 -
        familyVelocity Q 0 (secondSide g x) (standardTuple a b p) 0 1 +
        χ (standardTuple a b p) ^ 2 *
          handleVector i q (v * x (Sum.inr 0)) (x (Sum.inr 1) + x (Sum.inr 2) * Complex.I) p,
        (χ (standardTuple a b (i, q)) : ℂ)⁻¹ *
          familyVelocity P 0 (firstSide g x) (standardTuple a b (i, q)) 0 1),
        (familyVelocity P 0 (firstSide g x) (handle (standardTuple a b) i) 0 1).im)) := by
  have hρ : ∀ γ, (abelianRep χ γ).1 0 1 = 0 := fun γ => by simp [abelianRep, Gauge.coe_torusSU2]
  have hP' : ∀ γ j k, ContDiff ℝ ∞ fun ξ => (handleTwist hab i t (P ξ) γ).1 j k := fun γ j k => by
    obtain ⟨n, δ, F, hF, h⟩ := isSmoothFamily_handleTwist hab i γ
    have h1 : ContDiff ℝ ∞ fun ξ => F (t, fun l r s => (P ξ (δ l)).1 r s) :=
      hF.comp (contDiff_const.prodMk (contDiff_pi.2 fun l => contDiff_pi.2 fun r =>
        contDiff_pi.2 fun s => hP (δ l) r s))
    simp only [h] at h1
    exact contDiff_pi.1 (contDiff_pi.1 h1 j) k
  have hT : handleTwist hab i t (abelianRep χ) = abelianRep χ :=
    handleTwist_of_not_isIrreducible hab i t (not_isIrreducible_abelianRep χ)
  have h3 := fderiv_gaugedEquation (a := a) (b := b) (i := i) (q := q) (v := v)
    (P' := fun ξ => handleTwist hab i t (P ξ)) hP' hP hQ (x := 0) (by simp [hP₀, hQ₀, hT])
    (map_zero _) x
  simp only [map_zero, hP₀, hQ₀] at h3
  have h4 := moveVelocities_mulVec (a := a) (b := b) (i := i) (q := q) (v := v)
    (abelianRep χ) (movePart g x)
  refine (congrArg (wallCoords g) h3).trans (Prod.ext (funext fun p => ?_)
    (Prod.ext (Prod.ext (funext fun p => ?_) ?_) ?_))
  · change _ + (_ *ᵥ _) (p, 0) - _ = _
    rw [h4, su2CoordLin_zero, (conj_apply_of_diag (hρ _) _).2, (su2Mat_moveParam _ _ _ _ _).1,
      add_zero]
    rfl
  · change ((_ + (_ *ᵥ _) (p, 1) - _ : ℝ) + (_ + (_ *ᵥ _) (p, 2) - _ : ℝ) * Complex.I : ℂ) = _
    have h9 : ∀ A M B : ℂ, ((A.re + M.re - B.re : ℝ) + (A.im + M.im - B.im : ℝ) * Complex.I : ℂ) =
        A - B + M := fun A M B => Complex.ext (by simp; ring) (by simp; ring)
    rw [h4, h4]
    refine (h9 _ _ _).trans (congrArg _ ?_)
    rw [(conj_apply_of_diag (hρ _) _).1, (su2Mat_moveParam _ _ _ _ _).2]
    simp [abelianRep, Gauge.coe_torusSU2, movePart, LinearMap.funLeft_apply]
  · refine (Complex.re_add_im _).trans ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two, hρ, mul_zero, zero_add, mul_comm]
    simp [abelianRep, Gauge.coe_torusSU2]
  · change ((familyVelocity P 0 (firstSide g x) (handle _ i) *
      (abelianRep χ (handle (standardTuple a b) i)).1) 0 1).im = _
    rw [abelianRep_handle, OneMemClass.coe_one, mul_one]

/-- **The linearised equation.**  Near an abelian meeting of `f₁` and `f₂` the derivative of the
equation for the meetings of the twists of `f₁` with `f₂` is given by the matrix `D` of the diagonal
parts and by a pencil of complex linear maps of the upper right entries.  The meeting is clean at a
time at which the pencil has no solutions but those of conjugation. -/
theorem exists_isWallDerivative (hab : IsStandardGenerators a b) (i : Fin g) (q : Fin 2)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    {f₁ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {f₂ : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf₁ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f₁ σ γ).1 p q)
    (hf₂ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (f₂ τ γ).1 p q)
    (hc₁ : ∀ k σ, f₁ (SU2Rep.conj k σ) = SU2Rep.conj k (f₁ σ))
    (hc₂ : ∀ k τ, f₂ (SU2Rep.conj k τ) = SU2Rep.conj k (f₂ τ))
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0) (hτ₀ : ∀ γ, (τ₀ γ).1 0 1 = 0) {χ : Γ →* Circle}
    (h₁ : f₁ σ₀ = abelianRep χ) (h₂ : f₂ τ₀ = abelianRep χ) {α β : ℂ}
    (hα : χ (standardTuple a b (i, q)) = α) (hβ : χ (standardTuple a b (i, 1 - q)) = β)
    (hα1 : α ^ 2 ≠ 1) {D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ}
    (hD₁ : HasAngleMatrix (standardTuple a b) f₁ x₁ σ₀
      (Matrix.of fun p j => D p (sides g (Sum.inl j))))
    (hD₂ : HasAngleMatrix (standardTuple a b) f₂ x₂ τ₀
      (Matrix.of fun p j => -D p (sides g (Sum.inr j)))) (hdet : D.det ≠ 0)
    (hclean : ∃ t, IsCleanPair (fun σ => handleTwist hab i t (f₁ σ)) f₂ σ₀ τ₀) :
    ∃ (L : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] Fin g × Fin 2 → ℂ) (e γ l : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] ℂ)
      (n : Fin g × Fin 2 → ℂ),
      IsTwistPencil L e γ l (handleVector i q (1 - α ^ 2) (1 - β ^ 2)) (handleVector i q 0 1) n ∧
      (∀ j, n (sides g (Sum.inl j)) = 1 - (σ₀ (x₁ j)).1 0 0 ^ 2) ∧
      (∀ x, fderiv ℝ (fun x => (f₁ (nearRep x₁ σ₀ (firstSide g x))
        (handle (standardTuple a b) i)).1 0 1) 0 x = e (offCoords x)) ∧
      (∀ t : ℝ, IsCleanPair (fun σ => handleTwist hab i t (f₁ σ)) f₂ σ₀ τ₀ ↔
        ∀ z, L z + (t * e z) • handleVector i q (1 - α ^ 2) (1 - β ^ 2) = 0 →
          ∃ c : ℂ, z = c • n) ∧
      IsWallDerivative i q α β L e γ D (wallEquation hab i q (star α)
        (fun ξ => f₁ (nearRep x₁ σ₀ ξ)) fun ξ => f₂ (nearRep x₂ τ₀ ξ)) := by
  obtain ⟨R₁, C₁, hC₁⟩ := exists_parts_familyVelocity hf₁ hc₁ x₁ hσ₀
  obtain ⟨R₂, C₂, hC₂⟩ := exists_parts_familyVelocity hf₂ hc₂ x₂ hτ₀
  obtain ⟨d, hd⟩ := exists_isHandleDirection hab i χ
  have hdir := hd.comp_standardTuple q
  rw [hα, hβ] at hdir
  have hρ : ∀ γ, (abelianRep χ γ).1 0 1 = 0 := fun γ => by simp [abelianRep, Gauge.coe_torusSU2]
  have hρ' : ∀ γ, (abelianRep χ γ).1 0 0 = χ γ := fun γ => by simp [abelianRep, Gauge.coe_torusSU2]
  have hft := fun t => exists_contDiff_of_time x₁ (isSmoothFamily_handleTwist hab i) hf₁
    (S := fun _ => t) contDiff_const
  have hV : ∀ (t : ℝ) v γ,
      familyVelocity (fun ξ => handleTwist hab i t (f₁ (nearRep x₁ σ₀ ξ))) 0 v γ 0 1 =
        C₁ (offPart _ v) γ + t * C₁ (offPart _ v) (handle (standardTuple a b) i) * d γ :=
    fun t v γ => by
      obtain ⟨Y, hY, hYX⟩ := exists_hasVelocity_handleTwist hab i t
        (hasVelocity_map_nearRep hf₁ x₁ σ₀ v) (by simp [h₁]) hd
      rw [← hY.unique (hasVelocity_map_nearRep (hft t) x₁ σ₀ v), hYX, (hC₁ _ _).2, (hC₁ _ _).2]
  -- the velocities of the images, as linear maps of the upper right entries of the letters
  let V₁ : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] Γ → ℂ :=
    C₁ ∘ₗ LinearMap.funLeft ℂ ℂ fun j => sides g (Sum.inl j)
  let V₂ : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] Γ → ℂ :=
    C₂ ∘ₗ LinearMap.funLeft ℂ ℂ fun j => sides g (Sum.inr j)
  let L : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] Fin g × Fin 2 → ℂ :=
    LinearMap.funLeft ℂ ℂ (standardTuple a b) ∘ₗ (V₁ - V₂)
  let e : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (handle (standardTuple a b) i) ∘ₗ V₁
  let γ : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] ℂ := α⁻¹ • LinearMap.proj (standardTuple a b (i, q)) ∘ₗ V₁
  let n := conjDirection x₁ x₂ σ₀ τ₀
  have hn : (∀ j, n (sides g (Sum.inl j)) = 1 - (σ₀ (x₁ j)).1 0 0 ^ 2) ∧
      ∀ j, n (sides g (Sum.inr j)) = 1 - (τ₀ (x₂ j)).1 0 0 ^ 2 :=
    ⟨fun j => by simp [n, conjDirection], fun j => by simp [n, conjDirection]⟩
  have hn₁ : ∀ γ, V₁ n γ = 1 - χ γ ^ 2 := fun γ => by
    rw [← hρ', ← h₁, ← map_direction_conj hf₁ hc₁ x₁ hσ₀ (by rwa [h₁]) fun v γ => (hC₁ v γ).2]
    exact congrArg (C₁ · γ) (funext hn.1)
  have hn₂ : ∀ γ, V₂ n γ = 1 - χ γ ^ 2 := fun γ => by
    rw [← hρ', ← h₂, ← map_direction_conj hf₂ hc₂ x₂ hτ₀ (by rwa [h₂]) fun v γ => (hC₂ v γ).2]
    exact congrArg (C₂ · γ) (funext hn.2)
  have hcr₁ : ∀ z, IsCrossed χ (C₁ z) := fun z => by
    have h := (hasVelocity_map_nearRep hf₁ x₁ σ₀ (ofParts 0 z)).isCrossed (χ := χ) (by simp [h₁])
    simpa only [(hC₁ _ _).2, offPart_ofParts] using h
  have hcr₂ : ∀ z, IsCrossed χ (C₂ z) := fun z => by
    have h := (hasVelocity_map_nearRep hf₂ x₂ τ₀ (ofParts 0 z)).isCrossed (χ := χ) (by simp [h₂])
    simpa only [(hC₂ _ _).2, offPart_ofParts] using h
  have hclean' : ∀ t : ℝ, IsCleanPair (fun σ => handleTwist hab i t (f₁ σ)) f₂ σ₀ τ₀ ↔
      ∀ z, L z + (t * e z) • handleVector i q (1 - α ^ 2) (1 - β ^ 2) = 0 →
        ∃ c : ℂ, z = c • n := fun t => by
    refine (isCleanPair_iff (surjective_lift_standardTuple hab) x₁ x₂ (hft t) hf₂
      (fun k σ => by rw [hc₁, handleTwist_conj]) hc₂ hσ₀ hτ₀
      (by rw [h₁, h₂, handleTwist_of_not_isIrreducible hab i t (not_isIrreducible_abelianRep χ)])
      (hD₁.handleTwist hab i t hf₁ hc₁ hσ₀) hD₂ hdet
      (C₁ := fun z γ => C₁ z γ + t * C₁ z (handle (standardTuple a b) i) * d γ) (hV t)
      fun v γ => (hC₂ v γ).2).trans
      (forall_congr' fun z => imp_congr ?_ Iff.rfl)
    rw [funext_iff, ← hdir]
    refine forall_congr' fun p => ?_
    change V₁ z (standardTuple a b p) + t * V₁ z (handle (standardTuple a b) i) *
        d (standardTuple a b p) = V₂ z (standardTuple a b p) ↔
      V₁ z (standardTuple a b p) - V₂ z (standardTuple a b p) +
        t * V₁ z (handle (standardTuple a b) i) * d (standardTuple a b p) = 0
    rw [← sub_eq_zero, add_sub_right_comm]
  refine ⟨L, e, γ, relationForm a b χ, n, ⟨fun z => ?_, ?_, ?_, sub_eq_zero.2 (funext fun p =>
    (hn₁ _).trans (hn₂ _).symm), ?_, ?_, ?_⟩, hn.1, fun x => ?_, hclean', fun t x => ?_⟩
  · refine (map_sub (relationForm a b χ) (V₁ z ∘ standardTuple a b)
      (V₂ z ∘ standardTuple a b)).trans ?_
    exact (congrArg₂ (· - ·) (relationForm_of_isCrossed hab (hcr₁ _))
      (relationForm_of_isCrossed hab (hcr₂ _))).trans (sub_zero 0)
  · rw [← hdir, relationForm_of_isCrossed hab hd.1]
  · rw [relationForm_handleVector, hα]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
      (sub_ne_zero.2 hα1.symm)
  · refine (hn₁ _).trans ?_
    simp [handle]
  · refine mul_ne_zero (inv_ne_zero (hα ▸ Circle.coe_ne_zero _)) ?_
    rw [LinearMap.comp_apply, LinearMap.proj_apply, hn₁, hα]
    exact sub_ne_zero.2 hα1.symm
  · obtain ⟨t, ht⟩ := hclean
    exact ⟨t, (hclean' t).1 ht⟩
  · have h3 : HasFDerivAt (fun ξ => (f₁ (nearRep x₁ σ₀ ξ) (handle (standardTuple a b) i)).1 0 1)
        (fderiv ℝ (fun ξ => (f₁ (nearRep x₁ σ₀ ξ) (handle (standardTuple a b) i)).1 0 1) 0)
        ((firstSide g).toContinuousLinearMap 0) := by
      rw [map_zero]
      exact ((contDiff_map_lift_genFamily hf₁ x₁ _ _ 0 1).contDiffAt.differentiableAt
        (by simp)).hasFDerivAt
    have h4 := h3.comp (0 : Slot g ⊕ Fin 3 → ℝ) (firstSide g).toContinuousLinearMap.hasFDerivAt
    refine (congrArg (· x) h4.fderiv).trans ?_
    refine Eq.trans ?_ (hC₁ (firstSide g x) (handle (standardTuple a b) i)).2
    have h5 : f₁ (nearRep x₁ σ₀ 0) (handle (standardTuple a b) i) = 1 := by
      rw [nearRep_zero, h₁, abelianRep_handle]
    rw [familyVelocity, h5]
    simp
  · refine (wallCoords_fderiv_wallEquation hab i q (χ := χ) (P := fun ξ => f₁ (nearRep x₁ σ₀ ξ))
      (Q := fun ξ => f₂ (nearRep x₂ τ₀ ξ)) (contDiff_map_lift_genFamily hf₁ x₁ _)
      (contDiff_map_lift_genFamily hf₂ x₂ _) (by simp [h₁]) (by simp [h₂]) (star α) t x).trans
      (Prod.ext (funext fun p => ?_) (Prod.ext (Prod.ext (funext fun p => ?_) ?_) ?_))
    · refine (congrArg₂ (· - ·) ((hD₁.handleTwist hab i t hf₁ hc₁ hσ₀).familyVelocity_apply (hft t)
        (fun k σ => by rw [hc₁, handleTwist_conj]) hσ₀ _ p)
        (hD₂.familyVelocity_apply hf₂ hc₂ hτ₀ _ p)).trans ?_
      simp only [mulVec, dotProduct, ← (sides g).sum_comp, Fintype.sum_sum_type, of_apply, neg_mul,
        Finset.sum_neg_distrib, sub_neg_eq_add]
      rfl
    · refine congrArg₂ (· + ·) ?_ ?_
      · rw [hV, (hC₂ _ _).2, ← hdir]
        exact add_sub_right_comm _ _ _
      · rw [mul_assoc (α ^ 2), ← hα, ← hβ]
        exact mul_handleVector (fun p => (χ (standardTuple a b p) : ℂ) ^ 2) i q _ _ p
    · rw [hα]
      exact congrArg (α⁻¹ * ·) (hC₁ _ _).2
    · exact congrArg Complex.im (hC₁ _ _).2

end ComparisonTheorems.Walker

end
