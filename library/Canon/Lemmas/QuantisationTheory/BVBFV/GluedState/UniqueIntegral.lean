/-
Uniqueness of the fibre integral when the degrees determine the Lagrangian subspace.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Frame
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LagrangianUnique

/-!
# A unique fibre integral

When the residual fields of one piece are functions, those of the other one-forms, and those of the
glued manifold the functions that the one-forms leave over, the lines of a fibre integral can only
have the degrees `1` and `-1`.  So they span one subspace, and the fibre integral does not depend
on the choices made.

## Main results

* `QuantisationTheory.BVBFV.GluedState.degree_line_eq`: the degrees of the lines.
* `QuantisationTheory.BVBFV.GluedState.isResidualPushforward_unique`: the fibre integral is unique.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {ι ρ₁ ρ₂ ρ' : Type} [Fintype ι] [Fintype ρ₁] [Fintype ρ₂] [Fintype ρ']
  {d₁ : ρ₁ → ℕ} {d₂ : ρ₂ → ℕ} {deg' : ρ' → ℕ} {m : ℕ} {de : Fin m → ℤ}
  {q : Matrix (Fin m) (Fin m) ℝ}

/-- **The lines are those of the coordinates of degree `1` and `-1`.** -/
theorem degree_line_eq (h₁ : ∀ r, d₁ r = 0) (h₂ : ∀ r, d₂ r = 1) (h₀ : ∀ r, deg' r = 0)
    (hcard : Fintype.card ρ₁ = Fintype.card ρ₂ + Fintype.card ρ')
    {σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × (ρ₁ ⊕ ρ₂)}
    (hσ : ∀ x, coordinateDegree (Sum.elim d₁ d₂) (σ x) = frameDegree deg' de x)
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (hdet : q.det ≠ 0) (r : Fin m) :
    de r = 1 ∨ de r = -1 := by
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin m), ∀ r, de (π r) = -de r := by
    rw [Matrix.det_apply] at hdet
    obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
    refine ⟨π, fun r => by_contra fun hne => hπ ?_⟩
    rw [show ∏ i, q (π i) i = 0 from
      Finset.prod_eq_zero (Finset.mem_univ r) (hq _ _ fun h => hne (by omega)), smul_zero]
  have hval : ∀ y : Bool × ι × (ρ₁ ⊕ ρ₂), coordinateDegree (Sum.elim d₁ d₂) y ∈
      ({1, -2, 0, -1} : Set ℤ) := by
    rintro ⟨k, i, r | r⟩ <;> cases k <;> simp [coordinateDegree, h₁, h₂]
  have hde : ∀ r, de r ∈ ({1, -2, 0, -1} : Set ℤ) := fun r => by
    have h := hval (σ (Sum.inr (Sum.inl r)))
    rwa [hσ] at h
  have htwo : ∀ r, de r ≠ -2 := fun r h => by
    have := hde (π r)
    rw [hπ, h] at this
    simp at this
  let φ : ℤ → ℤ := fun d => (if d = 1 then 1 else 0) - if d = -1 then 1 else 0
  have hsum : ∑ r, φ (de r) + ∑ r, φ (-1 - de r) = 0 := by
    have hφ : ∀ (k : Bool) (i : ι) r, φ (coordinateDegree (Sum.elim d₁ d₂) (k, i, r)) =
        r.elim (fun _ => k.toInt) fun _ => k.toInt - 1 := by
      rintro k i (r | r) <;> cases k <;> simp [coordinateDegree, h₁, h₂, φ]
    have hφ' : ∀ (k : Bool) (i : ι) r, φ (coordinateDegree deg' (k, i, r)) = k.toInt := by
      rintro k i r
      cases k <;> simp [coordinateDegree, h₀, φ]
    have hS : ∑ y : Bool × ι × (ρ₁ ⊕ ρ₂), φ (coordinateDegree (Sum.elim d₁ d₂) y) =
        Fintype.card ι * (Fintype.card ρ₁ - Fintype.card ρ₂ : ℤ) := by
      simp [Fintype.sum_prod_type, hφ]
      ring
    have hS' : ∑ x : Bool × ι × ρ', φ (coordinateDegree deg' x) =
        (Fintype.card ι * Fintype.card ρ' : ℤ) := by
      simp [Fintype.sum_prod_type, hφ']
    have h := Equiv.sum_comp σ fun y => φ (coordinateDegree (Sum.elim d₁ d₂) y)
    simp only [hσ, Fintype.sum_sum_type, frameDegree, Sum.elim_inl, Sum.elim_inr] at h
    rw [hS, hS', hcard, Nat.cast_add, add_sub_cancel_left] at h
    exact add_eq_left.1 h
  have hodd : ∑ r, φ (de r) = 0 := by
    have h := Equiv.sum_comp π fun r => φ (de r)
    have h' : ∀ r, φ (de (π r)) = -φ (de r) := fun r => by
      rw [hπ]
      simp only [φ, neg_eq_iff_eq_neg, neg_neg, neg_sub]
    simp only [h', Finset.sum_neg_distrib] at h
    omega
  have hterm : ∀ r, φ (-1 - de r) = -if de r = 0 then 1 else 0 := fun r => by
    have h := htwo r
    simp only [φ]
    split_ifs <;> omega
  rw [hodd, zero_add] at hsum
  simp only [hterm, Finset.sum_neg_distrib, neg_eq_zero] at hsum
  have h0 : de r ≠ 0 := fun h => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => by split_ifs <;> simp).1 hsum r
      (Finset.mem_univ r)
    simp [h] at this
  have := hde r
  have := htwo r
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
  tauto

variable {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} {c : ResidualBases gf}

/-- **The fibre integral is unique** when the residual fields of the first piece are functions,
those of the second one-forms, those of the glued manifold functions, as many as the first piece has
more than the second, and there is one compatible identification in coordinates, for functionals
whose constant does not vanish at order zero. -/
theorem isResidualPushforward_unique (h₁ : ∀ r, c₁.gaugeData.deg r = 0)
    (h₂ : ∀ r, c₂.gaugeData.deg r = 1) (h₀ : ∀ r, c.gaugeData.deg r = 0)
    (hcard : Fintype.card c₁.gaugeData.Res =
      Fintype.card c₂.gaugeData.Res + Fintype.card c.gaugeData.Res)
    {M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    (hM : ∀ {b₁ b₂ b Φ}, IsResidualPairing P₁ b₁ → IsResidualPairing P₂ b₂ →
      IsResidualPairing P b → IsCompatibleIdentification G b₁ b₂ b Φ →
        identificationMatrix c₁ c₂ c ι Φ = M)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    (hF₀ : PowerSeries.coeff 0 (F []) ≠ 0)
    {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsResidualPushforward G c₁ c₂ c F Ψ) (h' : IsResidualPushforward G c₁ c₂ c F Ψ') :
    Ψ = Ψ' := by
  obtain ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e, f, q, g, hdeg, horth, hdual, hspan, hq, hdet,
    hg, hg₀, heq, hexp⟩ := h
  obtain ⟨b₁', b₂', b', Φ', hb₁', hb₂', hb', hΦ', m', de', e', f', q', g', hdeg', horth', hdual',
    hspan', hq', hdet', -, hg₀', heq', hexp'⟩ := h'
  have hind := linearIndependent_identificationMatrix (ι := ι) (c₁ := c₁) (c₂ := c₂) (c := c) G
    hb₁ hb₂ hb hΦ
  have hMdeg : ∀ x y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠
      coordinateDegree c.gaugeData.deg x → identificationMatrix c₁ c₂ c ι Φ x y = 0 := by
    intro x y h
    rw [identificationMatrix_eq hb₁ hb₂ hΦ]
    exact componentCoordinates_eq_zero hb₁ hb₂ _ _ y (by rwa [← c.coordinateVector_degree x.2.1])
  have hmap : ∀ {m : ℕ} (de : Fin m → ℤ) e, reductionMap G c₁ c₂ c ι de e M =
      fibreMap n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg de e M := by
    intro m de e
    unfold FieldTheoryResults.BVBFV.fibreMap reductionMap
    congr 1
    funext i
    rcases i with (x | a) | r <;> rfl
  rw [hM hb₁' hb₂' hb' hΦ'] at horth' hspan' heq'
  rw [hM hb₁ hb₂ hb hΦ] at horth hspan heq hind hMdeg
  rw [hmap] at heq heq'
  obtain ⟨σ, hσ⟩ := exists_matching_frame hind hMdeg hdeg horth hdual hspan
  obtain ⟨σ', hσ'⟩ := exists_matching_frame hind hMdeg hdeg' horth' hdual' hspan'
  have hde := degree_line_eq h₁ h₂ h₀ hcard hσ (fun r s => (hq r s).2) hdet
  have hde' := degree_line_eq h₁ h₂ h₀ hcard hσ' (fun r s => (hq' r s).2) hdet'
  have hL : Submodule.span ℝ (Set.range e') = Submodule.span ℝ (Set.range e) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨r, rfl⟩
    · refine (mem_lagrangian_iff horth hspan hdual _).2 ⟨fun x => (horth' r x).1, fun s => ?_⟩
      exact coordinatePairing_eq_zero_of_degrees (fun y => (hdeg' r y).1) (fun y => (hdeg s y).1)
        (by rcases hde' r with h | h <;> rcases hde s with h' | h' <;> rw [h, h'] <;> decide)
    · refine (mem_lagrangian_iff horth' hspan' hdual' _).2 ⟨fun x => (horth r x).1, fun s => ?_⟩
      exact coordinatePairing_eq_zero_of_degrees (fun y => (hdeg r y).1) (fun y => (hdeg' s y).1)
        (by rcases hde r with h | h <;> rcases hde' s with h' | h' <;> rw [h, h'] <;> decide)
  exact (Supplements.eq_of_isLagrangianFrame hF hF₀ ⟨rfl, hdeg, horth, hdual, hspan⟩
    ⟨hL, hdeg', horth', hdual', hspan'⟩ (σ := σ) (σ' := σ') (fun x => by rw [hσ])
    (fun x => by rw [hσ']) hq (fun r s => (hq' r s).2) hdet' hg hg₀ hg₀' heq heq' hexp hexp').1

end QuantisationTheory.BVBFV.GluedState
