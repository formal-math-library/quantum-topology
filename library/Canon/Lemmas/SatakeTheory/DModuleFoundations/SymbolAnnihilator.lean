import Canon.ClassicalLanglands.DModule.GoodFiltration
import Canon.DerivedGeometry.DModules

/-!
# The annihilator of a graded module

The ideal `symbolAnnihilator F` of `gr D_X(U)` is the annihilator of the graded module of `F`: a
principal symbol of degree `p` lies in it exactly when the operator maps `F_q` into `F_{p+q-1}`
for every `q`. For the module of functions it is the ideal of the symbols of positive degree.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Polynomial

section Filtered

variable {D : Type u} [Ring D] {G : ℕ → AddSubgroup D} (hG : IsCommutatorFiltration G)
  {N : Type*} [AddCommGroup N] [Module D N] {F : ℤ → AddSubgroup N}

/-- The elements of the Rees ring whose coefficients lower a filtration of a module by one more
than their degree allows. -/
def loweringIdeal
    (hF : ∀ {p : ℕ} {P : D}, P ∈ G p → ∀ {i : ℤ} {x : N}, x ∈ F i → P • x ∈ F (p + i)) :
    Ideal (reesSubring hG) where
  carrier := {f | ∀ (p : ℕ) (i : ℤ), ∀ x ∈ F i, f.1.coeff p • x ∈ F (p + i - 1)}
  add_mem' {f g} hf hg p i x hx := by
    simpa only [Subring.coe_add, coeff_add, add_smul] using add_mem (hf p i x hx) (hg p i x hx)
  zero_mem' p i x hx := by
    rw [Subring.coe_zero, coeff_zero, zero_smul]
    exact zero_mem _
  smul_mem' g f hf p i x hx := by
    rw [smul_eq_mul, Subring.coe_mul, coeff_mul, Finset.sum_smul]
    refine sum_mem fun j hj => ?_
    obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hj
    rw [mul_smul]
    have := hF (g.2 j.1) (hf j.2 i x hx)
    rwa [show ((j.1 : ℤ) + (j.2 + i - 1)) = ((j.1 + j.2 : ℕ) : ℤ) + i - 1 by
      push_cast; ring] at this

/-- The class of an element of degree `p` lies in the ideal that the lowering classes generate
exactly when the element lowers the filtration. -/
theorem gradedClass_mem_span_lowering_iff
    (hF : ∀ {p : ℕ} {P : D}, P ∈ G p → ∀ {i : ℤ} {x : N}, x ∈ F i → P • x ∈ F (p + i))
    {p : ℕ} {P : D} (hP : P ∈ G p) :
    gradedClass hG P hP ∈ Ideal.span {s | ∃ (q : ℕ) (Q : D) (hQ : Q ∈ G q),
        (∀ i : ℤ, ∀ x ∈ F i, Q • x ∈ F (q + i - 1)) ∧ s = gradedClass hG Q hQ} ↔
      ∀ i : ℤ, ∀ x ∈ F i, P • x ∈ F (p + i - 1) := by
  refine ⟨fun h => ?_, fun h => Ideal.subset_span ⟨p, P, hP, h, rfl⟩⟩
  have hle : reesIdeal hG ≤ loweringIdeal hG hF := fun f hf q i x hx => by
    have hq := hf q
    rcases q with _ | q
    · rw [show f.1.coeff 0 = 0 from hq, zero_smul]
      exact zero_mem _
    · have := hF (show f.1.coeff (q + 1) ∈ G q from hq) hx
      rwa [show ((q + 1 : ℕ) : ℤ) + i - 1 = q + i by push_cast; ring]
  have hmon : ∀ {q : ℕ} {Q : D} (hQ : Q ∈ G q), reesMonomial hG Q hQ ∈ loweringIdeal hG hF ↔
      ∀ i : ℤ, ∀ x ∈ F i, Q • x ∈ F (q + i - 1) := fun {q Q} hQ =>
    ⟨fun h i x hx => by simpa [reesMonomial] using h q i x hx, fun h r i x hx => by
      change (monomial q Q).coeff r • x ∈ _
      rw [coeff_monomial]
      split_ifs with hr
      · exact hr ▸ h i x hx
      · rw [zero_smul]
        exact zero_mem _⟩
  refine (hmon hP).1 ((Ideal.mem_quotient_iff_mem hle).1 (?_ : gradedClass hG P hP ∈ _))
  refine Ideal.span_le.2 ?_ h
  rintro _ ⟨q, Q, hQ, hQF, rfl⟩
  exact Ideal.mem_map_of_mem _ ((hmon hQ).2 hQF)

end Filtered

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

section Annihilator

variable {N : Type u} [AddCommGroup N] [Module (differentialOperatorsOn X U) N]
  {F : ℕ → AddSubgroup N}

theorem lowers_extendByZero_iff {p : ℕ} {P : differentialOperatorsOn X U} :
    (∀ i : ℤ, ∀ x ∈ extendByZero F i, P • x ∈ extendByZero F (p + i - 1)) ↔
      ∀ q : ℕ, ∀ x ∈ F q, P • x ∈ extendByZero F ((p : ℤ) + q - 1) := by
  refine ⟨fun h q x hx => h q x (by rwa [extendByZero_natCast]), fun h i x hx => ?_⟩
  rcases lt_or_ge i 0 with hi | hi
  · rw [extendByZero_of_neg F hi, AddSubgroup.mem_bot] at hx
    rw [hx, smul_zero]
    exact zero_mem _
  · lift i to ℕ using hi
    exact h i x (by rwa [extendByZero_natCast] at hx)

/-- **The ideal is the annihilator of the graded module**: the symbol of degree `p` of an operator
`P` lies in `symbolAnnihilator F` exactly when `P F_q ⊆ F_{p+q-1}` for every `q`, that is, when
the symbol kills the graded module of `F`. -/
theorem principalSymbol_mem_symbolAnnihilator_iff
    (hF : ∀ {p q : ℕ} {P : differentialOperatorsOn X U}, P ∈ orderFiltration X U p →
      ∀ {x : N}, x ∈ F q → P • x ∈ F (p + q))
    {p : ℕ} {P : differentialOperatorsOn X U} (hP : P ∈ orderFiltration X U p) :
    principalSymbol P hP ∈ symbolAnnihilator (X := X) (U := U) F ↔
      ∀ q : ℕ, ∀ x ∈ F q, P • x ∈ extendByZero F ((p : ℤ) + q - 1) := by
  rw [← lowers_extendByZero_iff]
  refine Iff.trans ?_ (gradedClass_mem_span_lowering_iff
    (orderFiltration_isCommutatorFiltration (X := X) (U := U)) (F := extendByZero F)
    (fun {p P} hP {i x} hx => ?_) hP)
  · simp only [symbolAnnihilator, lowers_extendByZero_iff]
    rfl
  · rcases lt_or_ge i 0 with hi | hi
    · rw [extendByZero_of_neg F hi, AddSubgroup.mem_bot] at hx
      rw [hx, smul_zero]
      exact zero_mem _
    · lift i to ℕ using hi
      rw [extendByZero_natCast] at hx
      rw [← Nat.cast_add, extendByZero_natCast]
      exact hF hP hx

end Annihilator

/-- **The annihilator for the functions**: with all functions in degree zero it is the ideal
generated by the symbols of positive degree, so that the graded ring modulo it is `O(U)`. -/
theorem symbolAnnihilator_functions :
    letI : Module (differentialOperatorsOn X U) Γ(X.left, U) := operatorAction X U
    symbolAnnihilator (X := X) (U := U) (N := Γ(X.left, U)) (fun _ => ⊤) =
      Ideal.span {s | ∃ (p : ℕ) (P : differentialOperatorsOn X U) (hP : P ∈ orderFiltration X U p),
        0 < p ∧ s = principalSymbol P hP} := by
  let : Module (differentialOperatorsOn X U) Γ(X.left, U) := operatorAction X U
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono ?_)
  · rintro _ ⟨p, P, hP, h, rfl⟩
    rcases p with _ | p
    · have h1 : P.1 ⟨U, le_rfl⟩ 1 = 0 := by
        have h0 := h 0 (1 : Γ(X.left, U)) trivial
        rwa [extendByZero_of_neg _ (by norm_num), AddSubgroup.mem_bot] at h0
      obtain rfl : P = 0 := Subtype.ext (funext fun V => LinearMap.ext fun s => by
        have h2 := hP V s 1
        rw [smul_eq_mul, mul_one, ← map_one (restrictSections X V.2),
          ← P.2.1 ⟨U, le_rfl⟩ V V.2, h1, map_zero, smul_zero] at h2
        exact h2)
      have h3 : principalSymbol (0 : differentialOperatorsOn X U) hP = 0 :=
        (congrArg (Ideal.Quotient.mk _) (Subtype.ext (monomial_zero_right 0))).trans (map_zero _)
      exact h3 ▸ zero_mem _
    · exact Ideal.subset_span ⟨p + 1, P, hP, p.succ_pos, rfl⟩
  · rintro _ ⟨p, P, hP, hp, rfl⟩
    refine ⟨p, P, hP, fun q x _ => ?_, rfl⟩
    rw [show (p : ℤ) + q - 1 = ((p + q - 1 : ℕ) : ℤ) by omega, extendByZero_natCast]
    trivial

end ClassicalLanglands
