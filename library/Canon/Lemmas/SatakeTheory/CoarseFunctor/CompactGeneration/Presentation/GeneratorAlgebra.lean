import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Isom
import Mathlib.RingTheory.Smooth.Basic

/-!
# The algebra of generators of an invertible module

A linear map from an invertible module `N` over `R` to an `R`-algebra `S` whose image generates the
unit ideal is the coordinate with respect to a generator of `S ⊗ N`. These maps have a universal
one. Its algebra is smooth over `R`: it is the algebra of functions on the bundle of generators
of `N`.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.exists_generatorAlgebra`: the universal algebra.
-/

noncomputable section

universe u

open MvPolynomial

namespace SatakeTheory.CoarseFunctor.Presentation

open LanglandsStatement (apply_smul_swap exists_coordinates)

variable {R N S : Type u} [CommRing R] [AddCommGroup N] [Module R N] [CommRing S] [Algebra R S]
  {g : N →ₗ[R] S}

/-- Two elements agree if their products with elements generating the unit ideal do. -/
theorem eq_of_forall_mul_eq (hg : Ideal.span (Set.range g) = ⊤) {s t : S}
    (h : ∀ x, g x * s = g x * t) : s = t := by
  have key : ∀ r ∈ Ideal.span (Set.range g), r * s = r * t := fun r hr => by
    induction hr using Submodule.span_induction with
    | mem r hr => obtain ⟨x, rfl⟩ := hr; exact h x
    | zero => simp
    | add r r' _ _ hr hr' => rw [add_mul, add_mul, hr, hr']
    | smul a r _ hr => rw [smul_eq_mul, mul_assoc, mul_assoc, hr]
  simpa using key 1 (hg ▸ Submodule.mem_top)

/-- A form on an invertible module is a multiple of every linear map to an algebra whose image
generates the unit ideal. -/
theorem exists_mul_eq_algebraMap [Module.Invertible R N] (hg : Ideal.span (Set.range g) = ⊤)
    (φ : Module.Dual R N) : ∃ s : S, ∀ x, g x * s = algebraMap R S (φ x) := by
  have key : ∀ r ∈ Ideal.span (Set.range g), ∃ s : S, ∀ x, g x * s = r * algebraMap R S (φ x) :=
    fun r hr => by
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨y, rfl⟩ := hr
      refine ⟨algebraMap R S (φ y), fun x => ?_⟩
      rw [mul_comm, ← Algebra.smul_def, ← map_smul, apply_smul_swap, map_smul, Algebra.smul_def,
        mul_comm]
    | zero => exact ⟨0, by simp⟩
    | add r r' _ _ hr hr' =>
      obtain ⟨s, hs⟩ := hr
      obtain ⟨s', hs'⟩ := hr'
      exact ⟨s + s', fun x => by rw [mul_add, add_mul, hs, hs']⟩
    | smul a r _ hr =>
      obtain ⟨s, hs⟩ := hr
      exact ⟨a * s, fun x => by rw [mul_left_comm, hs, smul_eq_mul, mul_assoc]⟩
  simpa using key 1 (hg ▸ Submodule.mem_top)

omit [Algebra R S] in
/-- Elements that generate the unit ideal modulo an ideal of square zero generate it. -/
theorem span_eq_top_of_map {J : Ideal S} (hJ : J ^ 2 = ⊥) {s : Set S}
    (h : Ideal.span (Ideal.Quotient.mk J '' s) = ⊤) : Ideal.span s = ⊤ := by
  rw [← Ideal.map_span] at h
  obtain ⟨t, ht, h1⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1
    (h ▸ Submodule.mem_top : (1 : S ⧸ J) ∈ _)
  have h2 : (t - 1) ^ 2 = 0 := Ideal.mem_bot.1 (hJ ▸ Ideal.pow_mem_pow
    (Ideal.Quotient.eq.1 (h1.trans (map_one (Ideal.Quotient.mk J)).symm)) 2)
  rw [Ideal.eq_top_iff_one, show (1 : S) = (2 - t) * t by linear_combination h2]
  exact Ideal.mul_mem_left _ _ ht

/-- The trace of the identity of an invertible module is one. -/
theorem sum_apply_eq_one [Module.Invertible R N] {n : ℕ} {y : Fin n → N}
    {ξ : Fin n → Module.Dual R N} (hy : ∀ z, ∑ i, ξ i z • y i = z) : ∑ i, ξ i (y i) = 1 :=
  FaithfulSMul.eq_of_smul_eq_smul fun x : N => by
    rw [one_smul, Finset.sum_smul]
    exact (Finset.sum_congr rfl fun i _ => apply_smul_swap (ξ i) (y i) x).trans (hy x)

variable (R N) in
/-- **The algebra of generators** of an invertible module: a smooth algebra with a linear map from
the module whose image generates the unit ideal, universal among these. -/
theorem exists_generatorAlgebra [Module.Invertible R N] :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra R P) (q : N →ₗ[R] P), Algebra.Smooth R P ∧
      Ideal.span (Set.range q) = ⊤ ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] (g : N →ₗ[R] S), Ideal.span (Set.range g) = ⊤ →
        ∃! f : P →ₐ[R] S, ∀ x, f (q x) = g x := by
  obtain ⟨n, y, ξ, hy⟩ := exists_coordinates (R := R) (N := N)
  let I : Ideal (MvPolynomial (Fin n ⊕ Fin n) R) := Ideal.span (Set.range fun p : Fin n × Fin n =>
    X (.inl p.1) * X (.inr p.2) - C (ξ p.2 (y p.1)))
  let P := MvPolynomial (Fin n ⊕ Fin n) R ⧸ I
  let a (i : Fin n) : P := Ideal.Quotient.mk I (X (.inl i))
  let b (i : Fin n) : P := Ideal.Quotient.mk I (X (.inr i))
  have hab : ∀ i j, a i * b j = algebraMap R P (ξ j (y i)) := fun i j =>
    (Ideal.Quotient.eq (I := I)).2 (Ideal.subset_span ⟨(i, j), rfl⟩)
  have h1 := sum_apply_eq_one hy
  let q : N →ₗ[R] P := ∑ i, (LinearMap.toSpanSingleton R P (a i)) ∘ₗ ξ i
  have hq : ∀ x, q x = ∑ i, algebraMap R P (ξ i x) * a i := fun x =>
    (show q x = ∑ i, ξ i x • a i by simp [q]).trans
      (Finset.sum_congr rfl fun i _ => Algebra.smul_def (ξ i x) (a i))
  have hqa : ∀ i, q (y i) = a i := fun i => by
    rw [hq, ← mul_one (a i), ← map_one (algebraMap R P), ← h1, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hab, ← hab, mul_comm, mul_left_comm]
  have hqb : ∀ x j, q x * b j = algebraMap R P (ξ j x) := fun x j => by
    rw [hq, Finset.sum_mul]
    conv_rhs => rw [← hy x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_assoc, hab, ← map_mul, map_smul, smul_eq_mul]
  have hqspan : Ideal.span (Set.range q) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← map_one (algebraMap R P), ← h1, map_sum]
    exact sum_mem fun i _ => by
      rw [← hab, ← hqa]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨y i, rfl⟩)
  have huniv : ∀ (S : Type u) [CommRing S] [Algebra R S] (g : N →ₗ[R] S),
      Ideal.span (Set.range g) = ⊤ → ∃! f : P →ₐ[R] S, ∀ x, f (q x) = g x := by
    intro S _ _ g hg
    choose h hh using fun i => exists_mul_eq_algebraMap hg (ξ i)
    let F : MvPolynomial (Fin n ⊕ Fin n) R →ₐ[R] S := aeval (Sum.elim (fun i => g (y i)) h)
    have hF : I ≤ RingHom.ker F := Ideal.span_le.2 (by
      rintro _ ⟨p, rfl⟩
      simp [F, RingHom.mem_ker, hh])
    refine ⟨Ideal.Quotient.liftₐ I F fun p hp => hF hp, fun x => ?_, fun f hf => ?_⟩
    · rw [hq, map_sum]
      conv_rhs => rw [← hy x, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, AlgHom.commutes, map_smul, Algebra.smul_def]
      exact congrArg (_ * ·) (aeval_X _ _)
    · have ha : ∀ i, f (a i) = g (y i) := fun i => hqa i ▸ hf (y i)
      refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i => ?_)
      refine Eq.trans ?_ (aeval_X _ _).symm
      obtain i | i := i
      · exact ha i
      · refine eq_of_forall_mul_eq hg fun x => ?_
        rw [Sum.elim_inr, hh, ← hf x, ← AlgHom.commutes f, ← hqb, map_mul]
        rfl
  refine ⟨P, inferInstance, inferInstance, q, ⟨?_, ?_⟩, hqspan, huniv⟩
  · refine Algebra.FormallySmooth.of_comp_surjective fun S _ _ J hJ f => ?_
    obtain ⟨g, hg⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ R J).toLinearMap
      (f.toLinearMap ∘ₗ q) Ideal.Quotient.mk_surjective
    have hg' : ∀ x, Ideal.Quotient.mk J (g x) = f (q x) := fun x => LinearMap.congr_fun hg x
    have hf : Ideal.span (Set.range (f.toLinearMap ∘ₗ q)) = ⊤ := by
      rw [LinearMap.coe_comp, Set.range_comp]
      exact (Ideal.map_span f _).symm.trans (hqspan ▸ Ideal.map_top f)
    obtain ⟨F, hF, -⟩ := huniv S g (span_eq_top_of_map hJ (by
      rwa [← Set.range_comp, show Ideal.Quotient.mk J ∘ g = f.toLinearMap ∘ₗ q from funext hg']))
    exact ⟨F, (huniv _ (f.toLinearMap ∘ₗ q) hf).unique
      (fun x => (congrArg (Ideal.Quotient.mk J) (hF x)).trans (hg' x)) fun x => rfl⟩
  · exact Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))

end SatakeTheory.CoarseFunctor.Presentation

end
