import Mathlib.RingTheory.Smooth.Basic

/-!
# The universal splitting of a projective module

The pairs of a vector and a linear form with value one at it, after change of base of a finite
projective module, are the maps out of a smooth algebra.

## Main result

* `Module.exists_universalSplitting`
-/

universe u

open TensorProduct

namespace Module

variable (R P : Type u) [CommRing R] [AddCommGroup P] [Module R P] [Module.Finite R P]
  [Module.Projective R P]

open MvPolynomial in
/-- The universal splitting is given by finitely many equations. -/
private theorem exists_universalSplitting' :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (v : B ⊗[R] P) (φ : P →ₗ[R] B),
      Algebra.FinitePresentation R B ∧ φ.liftBaseChange B v = 1 ∧
        ∀ {C : Type u} [CommRing C] [Algebra R C] (w : C ⊗[R] P) (g : P →ₗ[R] C),
          g.liftBaseChange C w = 1 →
            ∃! t : B →ₐ[R] C, t.toLinearMap.rTensor P v = w ∧ t.toLinearMap ∘ₗ φ = g := by
  obtain ⟨n, p, i, -, -, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  let x (j : Fin n) : P := p fun l ↦ if j = l then 1 else 0
  let ξ (j : Fin n) : P →ₗ[R] R := LinearMap.proj j ∘ₗ i
  have hx (z : P) : ∑ j, ξ j z • x j = z :=
    (LinearMap.pi_apply_eq_sum_univ p (i z)).symm.trans (LinearMap.congr_fun hpi z)
  let ξC (C : Type u) [CommRing C] [Algebra R C] (j : Fin n) : C ⊗[R] P →ₗ[C] C :=
    (Algebra.linearMap R C ∘ₗ ξ j).liftBaseChange C
  have hxC {C : Type u} [CommRing C] [Algebra R C] (w : C ⊗[R] P) :
      ∑ j, ξC C j w ⊗ₜ[R] x j = w := by
    induction w with
    | zero => simp
    | add w w' h h' => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, h, h']
    | tmul c z =>
      conv_rhs => rw [← hx z, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← TensorProduct.smul_tmul]
      simp [ξC, Algebra.smul_def, mul_comm]
  let r : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) R :=
    Sum.elim (fun j ↦ ∑ l, ξ j (x l) • X (.inl l) - X (.inl j))
      fun j ↦ ∑ l, ξ l (x j) • X (.inr l) - X (.inr j)
  let I : Ideal (MvPolynomial (Fin n ⊕ Fin n) R) :=
    Ideal.span (Set.range r ∪ {∑ j, X (.inl j) * X (.inr j) - 1})
  let π := Ideal.Quotient.mkₐ R I
  have hπ {a b} (h : a - b ∈ I) : π a = π b := Ideal.Quotient.eq.mpr h
  let X₀ (j : Fin n) := π (X (.inl j))
  let X₁ (j : Fin n) := π (X (.inr j))
  have hX₀ (j) : ∑ l, ξ j (x l) • X₀ l = X₀ j := by
    simpa only [map_sum, map_smul] using hπ (Ideal.subset_span (.inl ⟨.inl j, rfl⟩))
  have hX₁ (j) : ∑ l, ξ l (x j) • X₁ l = X₁ j := by
    simpa only [map_sum, map_smul] using hπ (Ideal.subset_span (.inl ⟨.inr j, rfl⟩))
  have hX : ∑ j, X₀ j * X₁ j = 1 := by
    simpa only [map_sum, map_mul, map_one] using hπ (Ideal.subset_span (.inr rfl))
  let φ : P →ₗ[R] MvPolynomial (Fin n ⊕ Fin n) R ⧸ I :=
    ∑ j, LinearMap.toSpanSingleton R _ (X₁ j) ∘ₗ ξ j
  have hφ (z) : φ z = ∑ j, ξ j z • X₁ j := by simp [φ]
  refine ⟨MvPolynomial (Fin n ⊕ Fin n) R ⧸ I, inferInstance, inferInstance, ∑ j, X₀ j ⊗ₜ x j, φ,
    .quotient (Submodule.fg_span (Set.toFinite _)), ?_, fun {C} _ _ w g hg ↦ ?_⟩
  · simp [hφ, hX₁, hX]
  · have hg' : ∑ j, ξC C j w * g (x j) = 1 := by
      rw [← hg]
      conv_rhs => rw [← hxC w]
      simp
    have hgx (j) : ∑ l, ξ l (x j) • g (x l) = g (x j) := by
      conv_rhs => rw [← hx (x j)]
      simp only [map_sum, map_smul]
    have hwx (j) : ∑ l, ξ j (x l) • ξC C l w = ξC C j w := by
      conv_rhs => rw [← hxC w]
      simp [ξC, Algebra.smul_def, mul_comm]
    let t : MvPolynomial (Fin n ⊕ Fin n) R →ₐ[R] C :=
      aeval (Sum.elim (fun j ↦ ξC C j w) fun j ↦ g (x j))
    have ht : ∀ a ∈ I, t a = 0 := by
      refine fun a ha ↦ (Ideal.span_le (I := RingHom.ker t)).mpr ?_ ha
      rintro _ (⟨j | j, rfl⟩ | rfl)
      · simp [r, t, hwx]
      · simp [r, t, hgx]
      · simp [t, hg']
    have ht₀ (j) : Ideal.Quotient.liftₐ I t ht (X₀ j) = ξC C j w := aeval_X _ _
    have ht₁ (j) : Ideal.Quotient.liftₐ I t ht (X₁ j) = g (x j) := aeval_X _ _
    refine ⟨Ideal.Quotient.liftₐ I t ht, ⟨?_, LinearMap.ext fun z ↦ ?_⟩, ?_⟩
    · simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ht₀, hxC]
    · conv_rhs => rw [← hx z]
      simp only [LinearMap.comp_apply, hφ, map_sum, map_smul, AlgHom.toLinearMap_apply, ht₁]
    · rintro t' ⟨hw, hg⟩
      refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext ?_)
      rintro (j | j)
      · refine Eq.trans (b := t' (X₀ j)) rfl (Eq.trans ?_ (ht₀ j).symm)
        rw [← hw, ← hX₀]
        simp [ξC, Algebra.smul_def, mul_comm]
      · refine Eq.trans (b := t' (X₁ j)) rfl (Eq.trans ?_ (ht₁ j).symm)
        rw [← hg, ← hX₁, LinearMap.comp_apply, hφ, AlgHom.toLinearMap_apply]

variable {R P} in
omit [Module.Finite R P] [Module.Projective R P] in
/-- Values of linear forms after change of base are natural. -/
private theorem liftBaseChange_rTensor {B C : Type u} [CommRing B] [Algebra R B] [CommRing C]
    [Algebra R C] (t : B →ₐ[R] C) (φ : P →ₗ[R] B) (v : B ⊗[R] P) :
    (t.toLinearMap ∘ₗ φ).liftBaseChange C (t.toLinearMap.rTensor P v) =
      t (φ.liftBaseChange B v) := by
  induction v with
  | zero => simp
  | add v v' h h' => simp only [map_add, h, h']
  | tmul b z => simp

/-- **The universal splitting** of a finite projective module: a vector and a linear form with value
one at it. -/
theorem exists_universalSplitting :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (v : B ⊗[R] P) (φ : P →ₗ[R] B),
      Algebra.Smooth R B ∧ φ.liftBaseChange B v = 1 ∧
        ∀ {C : Type u} [CommRing C] [Algebra R C] (w : C ⊗[R] P) (g : P →ₗ[R] C),
          g.liftBaseChange C w = 1 →
            ∃! t : B →ₐ[R] C, t.toLinearMap.rTensor P v = w ∧ t.toLinearMap ∘ₗ φ = g := by
  obtain ⟨B, _, _, v, φ, hB, hv, h⟩ := exists_universalSplitting' R P
  have : Algebra.FormallySmooth R B := .of_comp_surjective fun C _ _ I hI t₀ ↦ by
    let π := Ideal.Quotient.mkₐ R I
    have hπ : Function.Surjective π.toLinearMap := Ideal.Quotient.mkₐ_surjective R I
    have ht₀ : (t₀.toLinearMap ∘ₗ φ).liftBaseChange (C ⧸ I) (t₀.toLinearMap.rTensor P v) = 1 := by
      rw [liftBaseChange_rTensor, hv, map_one]
    obtain ⟨w, hw⟩ := LinearMap.rTensor_surjective P hπ (t₀.toLinearMap.rTensor P v)
    obtain ⟨g, hg⟩ := Module.projective_lifting_property π.toLinearMap (t₀.toLinearMap ∘ₗ φ) hπ
    have h₁ : π (g.liftBaseChange C w) = 1 := by
      rw [← liftBaseChange_rTensor, hg, hw, ht₀]
    obtain ⟨u, hu⟩ := (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).mp (h₁ ▸ isUnit_one)
    have hu' : π ↑u⁻¹ = 1 := by
      rw [← map_one π, ← u.inv_mul, map_mul, hu, h₁, mul_one]
    obtain ⟨t, ⟨ht, ht'⟩, -⟩ := h w ((LinearMap.mulLeft C (↑u⁻¹ : C)).restrictScalars R ∘ₗ g) (by
      rw [← LinearMap.liftBaseChange_comp, LinearMap.comp_apply, ← hu, LinearMap.mulLeft_apply,
        u.inv_mul])
    refine ⟨t, (h _ _ ht₀).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩⟩
    · rw [← hw, ← ht, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply]
    · rw [← hg, AlgHom.comp_toLinearMap, LinearMap.comp_assoc, ht']
      exact LinearMap.ext fun z ↦ (map_mul π _ _).trans (by rw [hu', one_mul]; rfl)
  exact ⟨B, _, _, v, φ, { }, hv, h⟩

end Module
