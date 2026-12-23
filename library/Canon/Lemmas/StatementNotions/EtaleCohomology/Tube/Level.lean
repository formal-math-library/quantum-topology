import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.NormalDomain
import Canon.Lemmas.StatementNotions.EtaleCohomology.Tube.Approximation
import Canon.Lemmas.StatementNotions.EtaleCohomology.Tube.Neighbourhood

/-!
# Finite levels of a strict localisation of the affine line

Let `V` be a normal domain over a perfect field `k`, with perfect fraction field, and `C` a strict
localisation of `V[X]` in which `b * X - a` is no unit, but `b` is. Finitely many elements of `C`
lie in a normal étale neighbourhood of a section of the affine line over a Noetherian normal domain.

## Main results

* `EtaleTube.exists_neighbourhood_of_away`: normal étale neighbourhoods of the section
  `X = a / b`.
* `EtaleTube.exists_level`: the finite levels.
-/

universe u

open Polynomial TensorProduct StatementNotions.EtaleCohomology

namespace StatementNotions.EtaleTube

/-- A homomorphism from an algebraic extension that is a domain is injective if it is injective on
the base. -/
theorem injective_of_isAlgebraic {R D C : Type*} [CommRing R] [CommRing D] [IsDomain D] [CommRing C]
    [Algebra R D] [Algebra.IsAlgebraic R D] {φ : D →+* C}
    (h : Function.Injective (φ.comp (algebraMap R D))) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  by_contra hd0
  refine Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker φ) hd0 hd
    (Algebra.IsAlgebraic.isAlgebraic (R := R) d) ?_
  rwa [RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot]

/-- An injective homomorphism from `R[X]` extends to the localisation of the coefficients. -/
theorem exists_ringHom_polynomial_of_away {R C : Type*} (A : Type*) [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] {b : R} [IsLocalization.Away b A] [CommRing C] [Nontrivial C]
    {g : R[X] →+* C} (hg : Function.Injective g) (hb : IsUnit (g (.C b))) :
    ∃ f : A[X] →+* C, Function.Injective f ∧ ∀ p : R[X], f (p.map (algebraMap R A)) = g p := by
  have hle : Submonoid.powers b ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors
    fun h => not_isUnit_zero (by rwa [h, C_0, map_zero] at hb)
  let f : A[X] →+* C :=
    eval₂RingHom (IsLocalization.Away.lift b (g := g.comp Polynomial.C) hb) (g X)
  have hf (p : R[X]) : f (p.map (algebraMap R A)) = g p :=
    DFunLike.congr_fun (Polynomial.ringHom_ext (f := f.comp (mapRingHom (algebraMap R A))) (g := g)
      (fun v => by simp [f]) (by simp [f])) p
  refine ⟨f, (injective_iff_map_eq_zero f).2 fun p hp => ?_, hf⟩
  rw [← IsLocalization.integerNormalization_eq_zero_iff hle p, ← map_eq_zero_iff g hg, ← hf]
  exact (eval₂_map _ _ _).trans (IsLocalization.integerNormalization_eval₂_eq_zero _ _ _ hp)

/-- Homomorphisms from étale algebras over `R[X]` to a local ring in which `b * X - a` is no unit,
but `b` is, factor through normal étale neighbourhoods of the section `X = a / b`. -/
theorem exists_neighbourhood_of_away {R E C : Type u} (A : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsNoetherianRing R] [CommRing A] [Algebra R A] {a b : R}
    [IsLocalization.Away b A] [CommRing E] [Algebra R[X] E] [Algebra.Etale R[X] E] [CommRing C]
    [IsLocalRing C] {φ : E →+* C} (hφ : Function.Injective (φ.comp (algebraMap R[X] E)))
    (hb : IsUnit (φ (algebraMap R[X] E (.C b))))
    (ha : ¬ IsUnit (φ (algebraMap R[X] E (.C b * X - .C a)))) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra A[X] D) (_ : Algebra.Etale A[X] D) (a₀ : A)
      (ψ : E →+* D) (φ' : D →+* C), (IsDomain D ∧ IsIntegrallyClosed D) ∧
        (Ideal.span {algebraMap A[X] D (X - .C a₀)}).IsPrime ∧
        IsIntegrallyClosed (D ⧸ Ideal.span {algebraMap A[X] D (X - .C a₀)}) ∧
        Function.Injective φ' ∧ φ (algebraMap R[X] E (.C b)) * φ' (algebraMap A[X] D (X - .C a₀)) =
          φ (algebraMap R[X] E (.C b * X - .C a)) ∧ (∀ e, φ' (ψ e) = φ e) ∧
        ∀ r, φ' (algebraMap A[X] D (.C (algebraMap R A r))) = φ (algebraMap R[X] E (.C r)) := by
  have hle : Submonoid.powers b ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors
    fun h => not_isUnit_zero (by rwa [h, C_0, map_zero, map_zero] at hb)
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A hle
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A (Submonoid.powers b) hle
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing (Submonoid.powers b) A inferInstance
  obtain ⟨f, hfinj, hf⟩ := exists_ringHom_polynomial_of_away A hφ hb
  replace hf (p : R[X]) : f (p.map (algebraMap R A)) = φ (algebraMap R[X] E p) := hf p
  let a₀ : A := IsLocalization.mk' A a (⟨b, Submonoid.mem_powers b⟩ : Submonoid.powers b)
  have ha₀ : φ (algebraMap R[X] E (.C b)) * f (X - .C a₀) =
      φ (algebraMap R[X] E (.C b * X - .C a)) := by
    have h : (.C (algebraMap R A b) * (X - .C a₀) : A[X]) =
        (.C b * X - .C a : R[X]).map (algebraMap R A) := by
      rw [mul_sub, ← C_mul, IsLocalization.mk'_spec'_mk]
      simp
    rw [← hf, ← hf, ← h, map_mul f, map_C]
  let _ : Algebra R[X] A[X] := (mapRingHom (algebraMap R A)).toAlgebra
  obtain ⟨φ₀, hφ₀, hφ₀'⟩ := exists_ringHom_tensorProduct (A := R[X]) (B := A[X]) (C := E) f φ
    (RingHom.ext hf)
  obtain ⟨D, _, _, ψ, φ', ⟨_, _, _⟩, h₁, h₂, hφ'⟩ := exists_normal_neighbourhood φ₀ a₀ fun h =>
    ha (ha₀ ▸ hb.mul ((hφ₀ _).symm ▸ h))
  have hφf (p : A[X]) : φ' (algebraMap A[X] D p) = f p := by
    rw [← ψ.commutes, hφ']
    exact hφ₀ p
  have := isAlgebraic_of_etale A[X] D
  refine ⟨D, inferInstance, inferInstance, inferInstance, a₀,
    (ψ : A[X] ⊗[R[X]] E →+* D).comp (Algebra.TensorProduct.includeRight : E →ₐ[R[X]] _).toRingHom,
    φ', ⟨inferInstance, inferInstance⟩, h₁, h₂, injective_of_isAlgebraic (R := A[X]) ?_, ?_,
    fun e => (hφ' _).trans (hφ₀' e), fun r => ?_⟩
  · rwa [show φ'.comp (algebraMap A[X] D) = f from RingHom.ext hφf]
  · rw [hφf, ha₀]
  · rw [hφf, ← map_C, hf]

/-- Finitely many elements of `C` lie in a subring `D` that is a normal domain, étale over `A[X]`
for a Noetherian domain `A`, such that the section `X = a₀` of `D` is integral and normal. -/
theorem exists_level (k K : Type*) {V C : Type u} [Field k] [PerfectField k] [CommRing V]
    [Algebra k V] [IsDomain V] [IsIntegrallyClosed V] [Field K] [PerfectField K] [Algebra V K]
    [IsFractionRing V K] [CommRing C] [Algebra V[X] C] (hC : IsStrictLocalization V[X] C) {a b : V}
    (hb : IsUnit (algebraMap V[X] C (.C b)))
    (ha : ¬ IsUnit (algebraMap V[X] C (.C b * X - .C a))) {S : Set C} (hS : S.Finite) {T : Set V}
    (hT : T.Finite) :
    ∃ (A D : Type u) (_ : CommRing A) (_ : CommRing D) (_ : Algebra k A) (_ : Algebra A[X] D)
      (_ : Algebra.Etale A[X] D) (a₀ : A) (φ : D →+* C),
      (IsDomain A ∧ IsNoetherianRing A ∧ IsDomain D ∧ IsIntegrallyClosed D) ∧
        (Ideal.span {algebraMap A[X] D (X - .C a₀)}).IsPrime ∧
        IsIntegrallyClosed (D ⧸ Ideal.span {algebraMap A[X] D (X - .C a₀)}) ∧
        Function.Injective φ ∧ algebraMap V[X] C (.C b) * φ (algebraMap A[X] D (X - .C a₀)) =
          algebraMap V[X] C (.C b * X - .C a) ∧
        S ⊆ φ.range ∧
        ∀ v ∈ T, ∃ v₀ : A, φ (algebraMap A[X] D (.C v₀)) = algebraMap V[X] C (.C v) := by
  have := hC.isLocalRing
  obtain ⟨E, _, _, _, φE, hSE⟩ := exists_etale_range hC.ind_etaleAlgebras hS
  have := hS.to_subtype
  choose σ hσ using fun s : S => hSE s.2
  obtain ⟨V₀, E₀, _, _, ι, hV₀, hTV, _, _, hι, hSι⟩ := exists_etale_subalgebra_fg k K (E := E)
    (Set.finite_range σ) (hT.union (Set.toFinite {a, b}))
  have : Algebra.FiniteType k V₀ := V₀.fg_iff_finiteType.1 hV₀
  have : IsNoetherianRing V₀ := Algebra.FiniteType.isNoetherianRing k V₀
  let a₁ : V₀ := ⟨a, hTV (.inr (.inl rfl))⟩
  let b₁ : V₀ := ⟨b, hTV (.inr (.inr rfl))⟩
  let φ : E₀ →+* C := (φE : E →+* C).comp ι
  have hφ (p : V₀[X]) : φ (algebraMap V₀[X] E₀ p) = algebraMap V[X] C (p.map (algebraMap V₀ V)) :=
    (congrArg φE (hι p)).trans (φE.commutes _)
  have hb' : φ (algebraMap V₀[X] E₀ (.C b₁)) = algebraMap V[X] C (.C b) := by
    rw [hφ, map_C]
    rfl
  have ha' : φ (algebraMap V₀[X] E₀ (.C b₁ * X - .C a₁)) = algebraMap V[X] C (.C b * X - .C a) := by
    rw [hφ, Polynomial.map_sub, Polynomial.map_mul, map_C, map_C, map_X]
    rfl
  obtain ⟨D, _, _, _, a₀, ψ, φ', ⟨_, _⟩, h₁, h₂, hinj, h₃, hψ, hφ'⟩ := exists_neighbourhood_of_away
    (R := V₀) (E := E₀) (Localization.Away b₁) (φ := φ) (a := a₁) (b := b₁) (by
      rw [injective_iff_map_eq_zero]
      intro p hp
      refine map_injective (algebraMap V₀ V) Subtype.val_injective
        (hC.algebraMap_injective.eq_iff.1 ?_)
      rw [← hφ, Polynomial.map_zero, map_zero]
      exact hp) (hb'.symm ▸ hb) (ha'.symm ▸ ha)
  have hb₁ : b₁ ≠ 0 := fun h => not_isUnit_zero (by rwa [← hb', h, C_0, map_zero, map_zero] at hb)
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hb₁
  refine ⟨Localization.Away b₁, D, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, a₀, φ', ⟨IsLocalization.isDomain_localization hle,
    IsLocalization.isNoetherianRing (Submonoid.powers b₁) _ inferInstance, inferInstance,
    inferInstance⟩, h₁, h₂, hinj, by rw [← hb', h₃, ha'], fun s hs => ?_, fun v hv => ?_⟩
  · obtain ⟨e, he⟩ := hSι ⟨⟨s, hs⟩, rfl⟩
    exact ⟨ψ e, (hψ e).trans ((congrArg φE he).trans (hσ _))⟩
  · refine ⟨algebraMap V₀ _ ⟨v, hTV (.inl hv)⟩, (hφ' _).trans ?_⟩
    rw [hφ, map_C]
    rfl

end StatementNotions.EtaleTube
