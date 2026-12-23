/-
The sign of a meeting of two maps of representations from the determinant of an equation.
-/
import Canon.Lemmas.Walker.Meeting.Sign
import Canon.Lemmas.Walker.WallCrossing.GaugedEquation
import Canon.Lemmas.Walker.WallCrossing.RelatorNormals

/-!
# The sign of a meeting from the equation

Two maps from the representations of free groups to those of a surface group, smooth and compatible
with conjugation, have an irreducible common value.  The sign of the intersection is, up to a factor
that is the same for all meetings near an abelian one, the sign of the determinant of the derivative
of `ComparisonTheorems.Walker.gaugedEquation`.

## Main result

* `ComparisonTheorems.Walker.intersectionSign_eq_of_gaugedEquation`
-/

open Matrix SU2Rep WittenVolume Casson.HeegaardSign Casson.IsCassonOrientation Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ : Type*} [Group Γ] {a b : Fin g → Γ}

/-- The velocities of the moves of the letters, one by one. -/
theorem moveVelocities_apply (i : Fin g) (q : Fin 2) (v : ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (s : Slot g) :
    (moveVelocities a b i q v ρ s 0 = if s.1 = (i, q) then su2CoordLin s.2
      ((letterTuple a b ρ (i, q)).1 * su2Mat 0 v.re v.im * (letterTuple a b ρ (i, q))⁻¹.1) else 0) ∧
    (moveVelocities a b i q v ρ s 1 = if s.1 = (i, 1 - q) then su2CoordLin s.2
      ((letterTuple a b ρ (i, 1 - q)).1 * su2Mat 0 1 0 * (letterTuple a b ρ (i, 1 - q))⁻¹.1)
        else 0) ∧
    (moveVelocities a b i q v ρ s 2 = if s.1 = (i, 1 - q) then su2CoordLin s.2
      ((letterTuple a b ρ (i, 1 - q)).1 * su2Mat 0 0 1 * (letterTuple a b ρ (i, 1 - q))⁻¹.1)
        else 0) := by
  have h0 : su2Mat 0 0 0 = 0 := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [su2Mat]
  have hq : (i, 1 - q) ≠ (i, q) := by fin_cases q <;> simp
  have ht : ∀ p, letterTuple a b ρ p = ρ (standardTuple a b p) := fun _ => rfl
  obtain ⟨p, l⟩ := s
  by_cases h1 : p = (i, q)
  · subst h1
    simp [moveVelocities, moveParam, hq.symm, h0, ht]
  · by_cases h2 : p = (i, 1 - q)
    · subst h2
      simp [moveVelocities, moveParam, hq, h0, ht]
    · simp [moveVelocities, moveParam, h1, h2, h0]

/-- The coordinates of the velocities of a family of representations, as a matrix. -/
theorem slotCoords_familyVelocity (σ : (Fin g × Fin 3 → ℝ) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (ξ η : Fin g × Fin 3 → ℝ) (s : Slot g) : slotCoords a b (familyVelocity σ ξ η) s =
      ((Matrix.of fun s p => slotCoords a b (familyVelocity σ ξ (Pi.single p 1)) s) *ᵥ η) s := by
  rw [familyVelocity_eq_sum, map_sum]
  simp [mulVec, dotProduct, mul_comm]

/-- The derivatives of the gauge conditions on a family of representations, as a matrix. -/
theorem gaugeLin_familyVelocity (i : Fin g) (q : Fin 2) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (σ : (Fin g × Fin 3 → ℝ) → Γ →* specialUnitaryGroup (Fin 2) ℂ) (ξ η : Fin g × Fin 3 → ℝ)
    (l : Fin 3) : gaugeLin a b i q ρ (familyVelocity σ ξ η) l = ((Matrix.of fun l p =>
      gaugeLin a b i q ρ (familyVelocity σ ξ (Pi.single p 1)) l) *ᵥ η) l := by
  rw [familyVelocity_eq_sum, gaugeLin_sum]
  simp [mulVec, dotProduct, mul_comm]

/-- The sign of a number after multiplication by two signs. -/
theorem sign_eq_mul_sign (g : ℕ) {r : ℝ} (hr : r ≠ 0) (m : ℝ) : (SignType.sign m : ℤ) =
    -(-1) ^ g * SignType.sign r * SignType.sign ((-1) ^ g * -(SignType.sign r : ℝ) * m) := by
  rcases lt_or_gt_of_ne hr with h | h <;> rcases Nat.even_or_odd g with hg | hg <;>
    simp [h, hg.neg_one_pow, sign_neg, sign_pos, Left.sign_neg]

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- **The sign of a meeting from the determinant of the equation.** -/
theorem intersectionSign_eq_of_gaugedEquation [HasTraceCharts G₁ (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)] (i : Fin g) (q : Fin 2) (v : ℂ)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    {φ₁ ψ₁ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {φ₂ : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ₁ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ₁ σ γ).1 p q)
    (hψ₁ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (ψ₁ σ γ).1 p q)
    (hφ₂ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (φ₂ τ γ).1 p q)
    (hc₁ : ∀ k σ, φ₁ (conj k σ) = conj k (φ₁ σ)) (hc₁' : ∀ k σ, ψ₁ (conj k σ) = conj k (ψ₁ σ))
    (hc₂ : ∀ k τ, φ₂ (conj k τ) = conj k (φ₂ τ))
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation a b oS)
    {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hr₁ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁), (r₁ ⟨_, hσ⟩).1 = RepSpace.mk (φ₁ σ))
    (hr₂ : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂), (r₂ ⟨_, hτ⟩).1 = RepSpace.mk (φ₂ τ))
    (σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) (τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ)
    {x : Slot g ⊕ Fin 3 → ℝ}
    (hpos₁ : 0 < (Matrix.of fun s p => sideCoords x₁
      (familyVelocity (nearRep x₁ σ₀) (firstSide g x) (Pi.single p 1)) s).det ∧
      ∃ K : Matrix (Fin g × Fin 3) (Fin 3) ℝ, ∀ l,
        ∑ p, K p l • familyVelocity (nearRep x₁ σ₀) (firstSide g x) (Pi.single p 1) =
          orbitCocycle (nearRep x₁ σ₀ (firstSide g x)) l)
    (hpos₂ : 0 < (Matrix.of fun s p => sideCoords x₂
      (familyVelocity (nearRep x₂ τ₀) (secondSide g x) (Pi.single p 1)) s).det ∧
      ∃ K : Matrix (Fin g × Fin 3) (Fin 3) ℝ, ∀ l,
        ∑ p, K p l • familyVelocity (nearRep x₂ τ₀) (secondSide g x) (Pi.single p 1) =
          orbitCocycle (nearRep x₂ τ₀ (secondSide g x)) l)
    (hσ : RepSpace.mk (nearRep x₁ σ₀ (firstSide g x)) ∈ irreducibleLocus G₁)
    (hτ : RepSpace.mk (nearRep x₂ τ₀ (secondSide g x)) ∈ irreducibleLocus G₂)
    (hm : movePart g x = 0)
    (h : φ₁ (nearRep x₁ σ₀ (firstSide g x)) = φ₂ (nearRep x₂ τ₀ (secondSide g x)))
    (hA : (ψ₁ (nearRep x₁ σ₀ (firstSide g x)) (standardTuple a b (i, q))).1 0 1 = 0)
    (hA' : ((ψ₁ (nearRep x₁ σ₀ (firstSide g x)) (standardTuple a b (i, q))).1 0 0).im ≠ 0)
    (hC : 0 < ((ψ₁ (nearRep x₁ σ₀ (firstSide g x)) (handle (standardTuple a b) i)).1 0 1).re)
    (hV : let ρ := φ₂ (nearRep x₂ τ₀ (secondSide g x))
      let A := ρ (standardTuple a b (i, q))
      let B := ρ (standardTuple a b (i, 1 - q))
      0 < (-1) ^ (q : ℕ) * (A.1 * su2Mat 0 v.re v.im * ((A * B * A⁻¹ * B⁻¹)⁻¹.1 - 1)).trace.re)
    (hρA : ((φ₂ (nearRep x₂ τ₀ (secondSide g x)) (standardTuple a b (i, q))).1 0 0).im ≠ 0) :
    (Manifold.intersectionSign o₁ o₂ oS r₁ r₂ ⟨_, hσ⟩ ⟨_, hτ⟩ : ℤ) = -(-1) ^ g *
      SignType.sign ((φ₂ (nearRep x₂ τ₀ (secondSide g x)) (standardTuple a b (i, q))).1 0 0).im *
        SignType.sign (fderiv ℝ (gaugedEquation a b i q v (fun ξ => φ₁ (nearRep x₁ σ₀ ξ))
          (fun ξ => ψ₁ (nearRep x₁ σ₀ ξ)) fun ξ => φ₂ (nearRep x₂ τ₀ ξ)) x).det := by
  obtain ⟨hp₁, K₁, hK₁⟩ := hpos₁
  obtain ⟨hp₂, K₂, hK₂⟩ := hpos₂
  have hG₁ := hasTangentCharts_of_freeGroupBasis x₁
  have hG₂ := hasTangentCharts_of_freeGroupBasis x₂
  have hΓ := hoS.1.hasTangentCharts
  set ρ := φ₂ (nearRep x₂ τ₀ (secondSide g x)) with hρ
  have hρi : RepSpace.mk ρ ∈ irreducibleLocus Γ := by
    rw [hρ, ← hr₂ _ hτ]
    exact (r₂ _).2
  have F₂ := isFramePair_familyVelocity hG₂ hΓ hφ₂ hc₂ hr₂ x₂ (fun j => τ₀ (x₂ j)) hp₂ hK₂ hτ hρi
  have F₁ : ∀ ρ' (hρ' : RepSpace.mk ρ' ∈ irreducibleLocus Γ),
      φ₁ (nearRep x₁ σ₀ (firstSide g x)) = ρ' →
        IsFramePair (k := 3 * g - 3) (n := 6 * g - 6) x₁ r₁ hσ hρ'
          (fun p => familyVelocity (nearRep x₁ σ₀) (firstSide g x) (Pi.single p 1))
          (fun p => familyVelocity (fun ξ => φ₁ (nearRep x₁ σ₀ ξ)) (firstSide g x) (Pi.single p 1))
          K₁ := by
    rintro _ hρ' rfl
    exact isFramePair_familyVelocity hG₁ hΓ hφ₁ hc₁ hr₁ x₁ (fun j => σ₀ (x₁ j)) hp₁ hK₁ hσ hρ'
  have F₁ := F₁ ρ hρi h
  set P₁ : Matrix (Fin 3) (Fin g × Fin 3) ℝ := Matrix.of fun l p =>
    gaugeLin a b i q (ψ₁ (nearRep x₁ σ₀ (firstSide g x)))
      (familyVelocity (fun ξ => ψ₁ (nearRep x₁ σ₀ ξ)) (firstSide g x) (Pi.single p 1)) l with hP₁
  have hP : (P₁ * K₁).det = 8 *
      ((ψ₁ (nearRep x₁ σ₀ (firstSide g x)) (handle (standardTuple a b) i)).1 0 1).re *
        ((ψ₁ (nearRep x₁ σ₀ (firstSide g x)) (standardTuple a b (i, q))).1 0 0).im ^ 2 := by
    rw [← det_gaugeLin_orbitCocycle hA]
    congr 1
    ext l l'
    have h1 := sum_smul_familyVelocity_map hψ₁ hc₁' x₁ (fun j => σ₀ (x₁ j)) (hK₁ l')
    have h2 := congrFun (gaugeLin_sum (a := a) (b := b) Finset.univ i q
      (ψ₁ (nearRep x₁ σ₀ (firstSide g x))) (fun p => K₁ p l') fun p =>
        familyVelocity (fun ξ => ψ₁ (nearRep x₁ σ₀ ξ)) (firstSide g x) (Pi.single p 1)) l
    rw [of_apply, Matrix.mul_apply]
    refine Eq.trans ?_ (h2.symm.trans (congrArg (fun X => gaugeLin a b i q _ X l) h1))
    simp [hP₁, mul_comm]
  -- the normals
  set I : ℝ := ((ρ (standardTuple a b (i, q))).1 0 0).im with hI
  obtain ⟨W, hW, hN⟩ : ∃ W : ℝ, 0 < (-1) ^ (q : ℕ) * W ∧
      (relatorMatrix (letterTuple a b ρ) * moveVelocities a b i q v ρ).det =
        -(-1) ^ (q : ℕ) * (2 * I * W) :=
    ⟨_, hV, det_relatorMatrix_mul (letterTuple a b ρ) i q v.re v.im
      (fun s => (moveVelocities_apply i q v ρ s).1) (fun s => (moveVelocities_apply i q v ρ s).2.1)
      fun s => (moveVelocities_apply i q v ρ s).2.2⟩
  set c : ℝ := -(SignType.sign I : ℝ) with hc
  have hcc : c * c = 1 := by
    rcases lt_or_gt_of_ne hρA with h1 | h1 <;> simp [hc, h1, sign_neg, sign_pos]
  have hcI : c * I < 0 := by
    rcases lt_or_gt_of_ne hρA with h1 | h1 <;> simp [hc, h1, sign_neg, sign_pos]
  have hsign := intersectionSign_eq_sign_det ho₁ ho₂ hoS F₁ F₂ (c • moveVelocities a b i q v ρ) P₁ 0
    (by
      rw [Matrix.mul_smul, det_smul, Fintype.card_fin, Matrix.zero_mul, add_zero, hP, hN]
      refine mul_pos ?_ (mul_pos (mul_pos (by norm_num) hC) (sq_pos_of_ne_zero hA'))
      rw [pow_three, hcc, mul_one]
      exact (mul_pos two_pos (mul_pos (neg_pos.2 hcI) hW)).trans_eq (by ring))
  have hT := det_eq_det_meetingMatrix hcc (T := (fderiv ℝ (gaugedEquation a b i q v
    (fun ξ => φ₁ (nearRep x₁ σ₀ ξ)) (fun ξ => ψ₁ (nearRep x₁ σ₀ ξ))
      fun ξ => φ₂ (nearRep x₂ τ₀ ξ)) x : (Slot g ⊕ Fin 3 → ℝ) →ₗ[ℝ] Slot g ⊕ Fin 3 → ℝ))
    (D₁ := Matrix.of fun s p => slotCoords a b (familyVelocity (fun ξ => φ₁ (nearRep x₁ σ₀ ξ))
      (firstSide g x) (Pi.single p 1)) s)
    (D₂ := Matrix.of fun s p => slotCoords a b (familyVelocity (fun ξ => φ₂ (nearRep x₂ τ₀ ξ))
      (secondSide g x) (Pi.single p 1)) s) (N := moveVelocities a b i q v ρ) (P := P₁)
    (fun y s => ?_) (fun y l => ?_)
  rotate_left
  · refine (congrFun (fderiv_gaugedEquation (a := a) (b := b) (i := i) (q := q) (v := v)
      (contDiff_map_lift_genFamily hφ₁ x₁ fun j => σ₀ (x₁ j))
      (contDiff_map_lift_genFamily hψ₁ x₁ fun j => σ₀ (x₁ j))
      (contDiff_map_lift_genFamily hφ₂ x₂ fun j => τ₀ (x₂ j)) h hm y) (Sum.inl s)).trans ?_
    rw [Sum.elim_inl]
    exact congrArg₂ (· - ·) (congrArg (· + _) (slotCoords_familyVelocity _ _ _ s))
      (slotCoords_familyVelocity _ _ _ s)
  · refine (congrFun (fderiv_gaugedEquation (a := a) (b := b) (i := i) (q := q) (v := v)
      (contDiff_map_lift_genFamily hφ₁ x₁ fun j => σ₀ (x₁ j))
      (contDiff_map_lift_genFamily hψ₁ x₁ fun j => σ₀ (x₁ j))
      (contDiff_map_lift_genFamily hφ₂ x₂ fun j => τ₀ (x₂ j)) h hm y) (Sum.inr l)).trans ?_
    exact gaugeLin_familyVelocity i q _ _ _ _ l
  exact hsign.trans ((sign_eq_mul_sign g hρA _).trans
    (congrArg (fun r : ℝ => -(-1 : ℤ) ^ g * SignType.sign I * SignType.sign r) hT.symm))

end ComparisonTheorems.Walker

end
