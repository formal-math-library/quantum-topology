/-
Polynomials in the classes of both sides of a separating node.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.Multiply
import Canon.Lemmas.StableMappingClass.Recon.Detection.Strata
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Stable.Restriction
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Smooth

/-!
# The smooth curves on both sides of a separating node

Where the classes `κ` and `ψ` generate the cohomology of the smooth curves on both sides freely,
polynomials in both sets of classes are independent on the product and give all classes of even
degree.  So if the value of a polynomial is a multiple of a class linear in them, the polynomial
vanishes at the zeros of the linear form.

## Main definitions

* `StableMappingClass.Recon.pairEval M g₁ m₁ g₂ m₂`: polynomials in both sets of classes.
* `StableMappingClass.Recon.IsNodeDivisible M`: classes vanishing on the smooth curves restrict
  to multiples of `ψ' + ψ''` at a separating node.

## Main results

* `StableMappingClass.Recon.exists_eval_cross`: generation on a product.
* `StableMappingClass.Recon.eval_eq_zero_of_pairEval_eq_mul`: vanishing at the zeros of the factor.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli MvPolynomial

universe u

noncomputable section

namespace StableMappingClass.Recon

section Cross

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {σ τ : Type*} {w : σ → ℕ}
  {w' : τ → ℕ} {Φ : MvPolynomial σ ℂ →ₐ[ℂ] ComplexCohomology X}
  {Φ' : MvPolynomial τ ℂ →ₐ[ℂ] ComplexCohomology Y}
  {Ψ : MvPolynomial (σ ⊕ τ) ℂ →ₐ[ℂ] ComplexCohomology (X × Y)}

/-- **Generation on a product**: where the values generate the cohomology of both factors, those
of the polynomials in both sets of variables generate that of the product. -/
theorem exists_eval_cross (hl : ∀ P, Ψ (rename Sum.inl P) = pullFst (Y := Y) (Φ P))
    (hr : ∀ P, Ψ (rename Sum.inr P) = pullSnd (X := X) (Φ' P)) {k : ℕ}
    (hfin : ∀ p ≤ 2 * k, FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ p))
    (hodd : ∀ p ≤ 2 * k, Odd p → ∀ a : singularCohomologyB ℂ X ℂ p, a = 0)
    (hgen : ∀ i ≤ k, IsGeneratedAt w Φ i) (hgen' : ∀ i ≤ k, IsGeneratedAt w' Φ' i)
    {x : ComplexCohomology (X × Y)} (hx : IsPureDegree (2 * k) x) :
    ∃ A, IsWeightedHomogeneous (Sum.elim w w') A k ∧ Ψ A = x := by
  classical
  obtain ⟨c, rfl⟩ := hx
  have := fun p : Fin (2 * k + 1) => hfin p (Nat.lt_succ_iff.1 p.isLt)
  obtain ⟨y, hy⟩ := exists_coordinates
    (fun p : Fin (2 * k + 1) => Module.finBasis ℂ (singularCohomologyB ℂ X ℂ p)) c
  rw [hy]
  have hterm : ∀ (p : Fin (2 * k + 1)) i, ∃ A, IsWeightedHomogeneous (Sum.elim w w') A k ∧
      Ψ A = pullFst (Y := Y) (ComplexCohomology.of (p : ℕ)
          (Module.finBasis ℂ (singularCohomologyB ℂ X ℂ p) i)) *
        pullSnd (X := X) (ComplexCohomology.of (2 * k - p) (y p i)) := by
    intro p i
    rcases Nat.even_or_odd (p : ℕ) with ⟨a, ha⟩ | ho
    · have ha' : (p : ℕ) ≤ 2 * k := Nat.lt_succ_iff.1 p.isLt
      obtain ⟨P, hP, hPv⟩ := hgen a (by omega) (ComplexCohomology.of (p : ℕ)
        (Module.finBasis ℂ (singularCohomologyB ℂ X ℂ p) i))
        ((show (p : ℕ) = 2 * a by omega) ▸ ⟨_, rfl⟩)
      obtain ⟨Q, hQ, hQv⟩ := hgen' (k - a) (Nat.sub_le _ _)
        (ComplexCohomology.of (2 * k - p) (y p i))
        ((show 2 * k - (p : ℕ) = 2 * (k - a) by omega) ▸ ⟨_, rfl⟩)
      refine ⟨rename Sum.inl P * rename Sum.inr Q, ?_, by rw [map_mul, hl, hr, hPv, hQv]⟩
      rw [show k = a + (k - a) by omega]
      exact (isWeightedHomogeneous_rename (w' := Sum.elim w w') (fun _ => rfl) hP).mul
        (isWeightedHomogeneous_rename (w' := Sum.elim w w') (fun _ => rfl) hQ)
    · refine ⟨0, isWeightedHomogeneous_zero ℂ _ k, ?_⟩
      rw [hodd p (Nat.lt_succ_iff.1 p.isLt) ho (Module.finBasis ℂ _ i), map_zero, map_zero,
        map_zero,
        zero_mul]
  choose A hA hAv using hterm
  refine ⟨∑ p, ∑ i, A p i, IsWeightedHomogeneous.sum _ _ _ fun p _ =>
    IsWeightedHomogeneous.sum _ _ _ fun i _ => hA p i, ?_⟩
  simp only [map_sum, hAv]

end Cross

variable (M : ModuliIntersectionData.{1})

variable (g₁ m₁ g₂ m₂ : ℕ)

/-- The classes `κ` and `ψ` of both sides. -/
def pairTautClass : (ℕ ⊕ Fin m₁) ⊕ (ℕ ⊕ Fin m₂) →
    ComplexCohomology (((M.toModularGluingData.boundary g₁ m₁)ᶜ : Set (M.space g₁ m₁)) ×
      ((M.toModularGluingData.boundary g₂ m₂)ᶜ : Set (M.space g₂ m₂))) :=
  Sum.elim (fun s => pullFst (smoothEval M g₁ m₁ (X s)))
    fun s => pullSnd (smoothEval M g₂ m₂ (X s))

/-- The values at weighted homogeneous polynomials are homogeneous. -/
theorem isPureDegree_smoothEval_of {g m j : ℕ} {P : MvPolynomial (ℕ ⊕ Fin m) ℂ}
    (hP : IsWeightedHomogeneous (tautWeight m) P j) :
    IsPureDegree (2 * j) (smoothEval M g m P) :=
  (isPureDegree_evenAeval _ (isPureDegree_tautClass M g m) hP).pullback _

/-- Their degrees. -/
theorem isPureDegree_pairTautClass (s : (ℕ ⊕ Fin m₁) ⊕ (ℕ ⊕ Fin m₂)) :
    IsPureDegree (2 * Sum.elim (tautWeight m₁) (tautWeight m₂) s)
      (pairTautClass M g₁ m₁ g₂ m₂ s) := by
  rcases s with s | s <;>
    exact IsPureDegree.pullback _ (isPureDegree_smoothEval_of M (isWeightedHomogeneous_X ℂ _ s))

/-- Evaluation at the classes of both sides. -/
def pairEval : MvPolynomial ((ℕ ⊕ Fin m₁) ⊕ (ℕ ⊕ Fin m₂)) ℂ →ₐ[ℂ]
    ComplexCohomology (((M.toModularGluingData.boundary g₁ m₁)ᶜ : Set (M.space g₁ m₁)) ×
      ((M.toModularGluingData.boundary g₂ m₂)ᶜ : Set (M.space g₂ m₂))) :=
  evenAeval (pairTautClass M g₁ m₁ g₂ m₂) (isPureDegree_pairTautClass M g₁ m₁ g₂ m₂)

variable {g₁ m₁ g₂ m₂}

/-- The values at the polynomials of the first side. -/
theorem pairEval_inl (P : MvPolynomial (ℕ ⊕ Fin m₁) ℂ) :
    pairEval M g₁ m₁ g₂ m₂ (rename Sum.inl P) = pullFst (smoothEval M g₁ m₁ P) :=
  AlgHom.congr_fun (φ₁ := (pairEval M g₁ m₁ g₂ m₂).comp (rename Sum.inl))
    (φ₂ := pullFst.comp (smoothEval M g₁ m₁))
    (MvPolynomial.algHom_ext fun i =>
      (congrArg (pairEval M g₁ m₁ g₂ m₂) (rename_X Sum.inl i)).trans
        (evenAeval_X (pairTautClass M g₁ m₁ g₂ m₂) _ (Sum.inl i))) P

/-- The values at the polynomials of the second side. -/
theorem pairEval_inr (P : MvPolynomial (ℕ ⊕ Fin m₂) ℂ) :
    pairEval M g₁ m₁ g₂ m₂ (rename Sum.inr P) = pullSnd (smoothEval M g₂ m₂ P) :=
  AlgHom.congr_fun (φ₁ := (pairEval M g₁ m₁ g₂ m₂).comp (rename Sum.inr))
    (φ₂ := pullSnd.comp (smoothEval M g₂ m₂))
    (MvPolynomial.algHom_ext fun i =>
      (congrArg (pairEval M g₁ m₁ g₂ m₂) (rename_X Sum.inr i)).trans
        (evenAeval_X (pairTautClass M g₁ m₁ g₂ m₂) _ (Sum.inr i))) P

variable {M}

/-- Free generation makes the cohomology finite dimensional. -/
theorem IsFreeUpTo.finiteDimensional {g m j : ℕ} (h : IsFreeUpTo M g m j) {p : ℕ} (hp : p ≤ j) :
    FiniteDimensional ℂ (singularCohomologyB ℂ
      ((M.toModularGluingData.boundary g m)ᶜ : Set (M.space g m)) ℂ p) := by
  have := finite_weightedHomogeneousSubmodule (wt := sumWeight (Fin m) kappaWeight)
    (fun s => by rw [sumWeight_kappaWeight]; rcases s with i | a <;> simp [tautWeight])
    (fun q => ((Finset.range (q + 1)).finite_toSet.image Sum.inl |>.union
      (Set.finite_range Sum.inr)).subset fun s hs => by
        rcases s with i | a
        · refine Or.inl ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 ?_), rfl⟩
          rw [Set.mem_ofPred_eq, sumWeight_kappaWeight] at hs
          simp only [tautWeight, Sum.elim_inl] at hs
          omega
        · exact Or.inr ⟨a, rfl⟩) p
  exact Module.Finite.of_surjective
    ((DirectSum.component ℂ ℕ _ p).comp ((evenEval ℂ (sumWeight (Fin m) kappaWeight)
      (even_sumWeight (hwt := even_kappaWeight) (Fin m))
      (sumClasses (smoothKappa M g m) (smoothPsi M g m))).toLinearMap.comp
        (weightedHomogeneousSubmodule ℂ (sumWeight (Fin m) kappaWeight) p).subtype))
    (h p hp).2

/-- **Vanishing at the zeros of the factor**: if the value of a polynomial of weight `k + 1` is a
multiple of that of a form of weight one, the polynomial vanishes where the form does. -/
theorem eval_eq_zero_of_pairEval_eq_mul {k : ℕ} (h₁ : IsFreeUpTo M g₁ m₁ (2 * (k + 1)))
    (h₂ : IsFreeUpTo M g₂ m₂ (2 * (k + 1)))
    {Q D : MvPolynomial ((ℕ ⊕ Fin m₁) ⊕ (ℕ ⊕ Fin m₂)) ℂ}
    (hQ : IsWeightedHomogeneous (Sum.elim (tautWeight m₁) (tautWeight m₂)) Q (k + 1))
    (hD : IsWeightedHomogeneous (Sum.elim (tautWeight m₁) (tautWeight m₂)) D 1)
    {y : ComplexCohomology (((M.toModularGluingData.boundary g₁ m₁)ᶜ : Set (M.space g₁ m₁)) ×
      ((M.toModularGluingData.boundary g₂ m₂)ᶜ : Set (M.space g₂ m₂)))}
    (hy : pairEval M g₁ m₁ g₂ m₂ Q = pairEval M g₁ m₁ g₂ m₂ D * y)
    {e : (ℕ ⊕ Fin m₁) ⊕ (ℕ ⊕ Fin m₂) → ℂ} (he : eval e D = 0) : eval e Q = 0 := by
  classical
  obtain ⟨A, hA, hAy⟩ := exists_eval_cross (pairEval_inl M) (pairEval_inr M)
    (fun p hp => h₁.finiteDimensional (by omega))
    (fun p hp ho => eq_zero_of_isFreelyGeneratedAt_of_odd ho (h₁ p (by omega)))
    ((free_of_isFreelyGeneratedAt (j := k) fun n hn => h₁ n (by omega)).2)
    ((free_of_isFreelyGeneratedAt (j := k) fun n hn => h₂ n (by omega)).2)
    (isPureDegree_degreePart (2 * k) y)
  have hpQ : IsPureDegree (2 * (k + 1)) (pairEval M g₁ m₁ g₂ m₂ Q) :=
    isPureDegree_evenAeval _ (isPureDegree_pairTautClass M g₁ m₁ g₂ m₂) hQ
  have hpD : IsPureDegree 2 (pairEval M g₁ m₁ g₂ m₂ D) :=
    isPureDegree_evenAeval _ (isPureDegree_pairTautClass M g₁ m₁ g₂ m₂) hD
  have h0 : pairEval M g₁ m₁ g₂ m₂ (Q - D * A) = 0 := by
    have h := congrArg (degreePart _ (2 * (k + 1))) hy
    rw [hpQ.degreePart_eq, if_pos rfl, degreePart_mul, Finset.sum_eq_single (2, 2 * k)] at h
    · rw [map_sub, map_mul, h, hpD.degreePart_eq, if_pos rfl, hAy, sub_self]
    · rintro ⟨u, u'⟩ hu hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
      rw [hpD.degreePart_eq, if_neg, zero_mul]
      intro hu2
      exact hne (by simp only [Prod.mk.injEq]; omega)
    · intro hmem
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)) hmem
  have hzero : Q - D * A = 0 := eq_zero_of_cross
    (fun i => by rw [← pairEval_inl, rename_X]) (fun i => by rw [← pairEval_inr, rename_X])
    (free_of_isFreelyGeneratedAt (j := k + 1) fun n hn => h₁ n hn).1
    (fun i P hP => isPureDegree_smoothEval_of M hP)
    (free_of_isFreelyGeneratedAt (j := k + 1) fun n hn => h₂ n hn).1
    ((weightedHomogeneousSubmodule ℂ _ (k + 1)).sub_mem hQ (add_comm 1 k ▸ hD.mul hA)) h0
  rw [sub_eq_zero.1 hzero, map_mul, he, zero_mul]

/-- The sum of the two variables of the node. -/
def nodeForm (n₁ n₂ : ℕ) : MvPolynomial ((ℕ ⊕ Fin (n₁ + 1)) ⊕ (ℕ ⊕ Fin (n₂ + 1))) ℂ :=
  X (Sum.inl (Sum.inr (Fin.last n₁))) + X (Sum.inr (Sum.inr (Fin.last n₂)))

/-- The form has weight one. -/
theorem isWeightedHomogeneous_nodeForm (n₁ n₂ : ℕ) :
    IsWeightedHomogeneous (Sum.elim (tautWeight (n₁ + 1)) (tautWeight (n₂ + 1)))
      (nodeForm n₁ n₂) 1 :=
  (weightedHomogeneousSubmodule ℂ _ 1).add_mem
    (isWeightedHomogeneous_X ℂ _ (Sum.inl (Sum.inr (Fin.last n₁))))
    (isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inr (Fin.last n₂))))

/-- Its value is `ψ' + ψ''`. -/
theorem pairEval_nodeForm (g₁ g₂ n₁ n₂ : ℕ) :
    pairEval M g₁ (n₁ + 1) g₂ (n₂ + 1) (nodeForm n₁ n₂) =
      pullFst (ComplexCohomology.pullback (smoothInclusion M g₁ (n₁ + 1))
          (M.psiClass (Fin.last n₁))) +
        pullSnd (ComplexCohomology.pullback (smoothInclusion M g₂ (n₂ + 1))
          (M.psiClass (Fin.last n₂))) := by
  simp only [nodeForm, map_add, pairEval, evenAeval_X, pairTautClass, Sum.elim_inl, Sum.elim_inr,
    smoothEval_var]
  rfl

variable (M) in
/-- **Divisibility at a separating node**: classes vanishing on the smooth curves restrict to
multiples of `ψ' + ψ''` on pairs of smooth curves, where that is no zero divisor in degree
zero. -/
def IsNodeDivisible : Prop :=
  ∀ g g₁ g₂ n n₁ n₂ (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n), 1 ≤ n →
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    IsInjectiveMulAt
      (pullFst (Y := ((M.toModularGluingData.boundary g₂ (n₂ + 1))ᶜ : Set (M.space g₂ (n₂ + 1))))
          (ComplexCohomology.pullback (smoothInclusion M g₁ (n₁ + 1))
            (M.psiClass (Fin.last n₁))) +
        pullSnd (X := ((M.toModularGluingData.boundary g₁ (n₁ + 1))ᶜ : Set (M.space g₁ (n₁ + 1))))
          (ComplexCohomology.pullback (smoothInclusion M g₂ (n₂ + 1))
            (M.psiClass (Fin.last n₂)))) 0 →
    ∀ q z, IsPureDegree q z → ComplexCohomology.pullback (smoothInclusion M g n) z = 0 →
      ∃ y, ComplexCohomology.pullback ((M.glueSep h h').hom.comp
          ((smoothInclusion M g₁ (n₁ + 1)).prodMap (smoothInclusion M g₂ (n₂ + 1)))) z =
        (pullFst (ComplexCohomology.pullback (smoothInclusion M g₁ (n₁ + 1))
            (M.psiClass (Fin.last n₁))) +
          pullSnd (ComplexCohomology.pullback (smoothInclusion M g₂ (n₂ + 1))
            (M.psiClass (Fin.last n₂)))) * y

/-- `ψ' + ψ''` is no zero divisor in degree zero. -/
theorem isInjectiveMulAt_nodeForm {g₁ g₂ n₁ n₂ : ℕ} (h₁ : IsFreeUpTo M g₁ (n₁ + 1) 2)
    (h₂ : IsFreeUpTo M g₂ (n₂ + 1) 2) :
    IsInjectiveMulAt
      (pullFst (Y := ((M.toModularGluingData.boundary g₂ (n₂ + 1))ᶜ : Set (M.space g₂ (n₂ + 1))))
          (ComplexCohomology.pullback (smoothInclusion M g₁ (n₁ + 1))
            (M.psiClass (Fin.last n₁))) +
        pullSnd (X := ((M.toModularGluingData.boundary g₁ (n₁ + 1))ᶜ : Set (M.space g₁ (n₁ + 1))))
          (ComplexCohomology.pullback (smoothInclusion M g₂ (n₂ + 1))
            (M.psiClass (Fin.last n₂)))) 0 := by
  classical
  intro z hz h0
  obtain ⟨A, hA, rfl⟩ := exists_eval_cross (pairEval_inl M) (pairEval_inr M) (k := 0)
    (fun p hp => h₁.finiteDimensional (by omega))
    (fun p hp ho => absurd ho (by simp [show p = 0 by omega]))
    ((free_of_isFreelyGeneratedAt (j := 0) fun n hn => h₁ n (by omega)).2)
    ((free_of_isFreelyGeneratedAt (j := 0) fun n hn => h₂ n (by omega)).2) hz
  rw [← pairEval_nodeForm, ← map_mul] at h0
  have hzero := eq_zero_of_cross (fun i => by rw [← pairEval_inl, rename_X])
    (fun i => by rw [← pairEval_inr, rename_X])
    (free_of_isFreelyGeneratedAt (j := 1) fun n hn => h₁ n hn).1
    (fun i P hP => isPureDegree_smoothEval_of M hP)
    (free_of_isFreelyGeneratedAt (j := 1) fun n hn => h₂ n hn).1
    ((isWeightedHomogeneous_nodeForm n₁ n₂).mul hA) h0
  have hne : nodeForm n₁ n₂ ≠ 0 := fun h => by
    simpa [nodeForm] using congrArg (eval (Sum.elim (Sum.elim 0 1) 0)) h
  rw [(mul_eq_zero.1 hzero).resolve_left hne, map_zero]

end StableMappingClass.Recon
