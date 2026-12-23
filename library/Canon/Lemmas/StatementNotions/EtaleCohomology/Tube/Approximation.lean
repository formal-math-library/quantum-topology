import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Germs
import Canon.Lemmas.StatementNotions.EtaleCohomology.NormalSubalgebra
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Unramified.Finite

/-!
# Étale algebras over the affine line over a normal domain

Let `V` be a normal domain over a perfect field `k`, with perfect fraction field. We show that
finitely many elements of an étale `V[X]`-algebra lie in an étale `V₀[X]`-algebra, where `V₀` is a
finitely generated normal subalgebra of `V`, as large as we want.

## Main results

* `EtaleTube.exists_etale_range`: finitely many elements of a filtered colimit of étale
  algebras lie in an étale algebra.
* `EtaleTube.exists_etale_subalgebra_fg`: finitely many elements of an étale `V[X]`-algebra
  come from a finite level.
-/

universe u

open Polynomial TensorProduct CategoryTheory StatementNotions.EtaleCohomology

namespace StatementNotions.EtaleTube

/-- Finitely many elements of a filtered colimit of étale algebras lie in one of them. -/
theorem exists_etale_range {R C : Type u} [CommRing R] [CommRing C] [Algebra R C]
    (hC : ObjectProperty.ind.{u} (etaleAlgebras R) (.of R C)) {S : Set C} (hS : S.Finite) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E) (φ : E →ₐ[R] C),
      S ⊆ φ.range := by
  obtain ⟨J, _, _, D, hD⟩ := hC
  have := hS.to_subtype
  obtain ⟨j, f, hf⟩ := exists_comp_eq_of_isColimit D.isColimit
    (MvPolynomial.aeval (fun s : S => (s : C)) : MvPolynomial S R →ₐ[R] C)
  refine ⟨D.diag.obj j, inferInstance, inferInstance, hD j, (D.ι.app j).hom, fun s hs => ?_⟩
  exact ⟨f (.X ⟨s, hs⟩), (DFunLike.congr_fun hf _).trans (MvPolynomial.aeval_X _ _)⟩

/-- An étale algebra over a domain is algebraic. -/
theorem isAlgebraic_of_etale (R D : Type*) [CommRing R] [IsDomain R] [CommRing D] [Algebra R D]
    [Algebra.Etale R D] : Algebra.IsAlgebraic R D where
  isAlgebraic d := by
    let F := FractionRing R
    let f : D →ₐ[R] F ⊗[R] D := Algebra.TensorProduct.includeRight
    have hf : Function.Injective f :=
      Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R F)
    have : Module.Finite F (F ⊗[R] D) := Algebra.FormallyUnramified.finite_of_free F _
    have h : IsAlgebraic F (f d) := (Algebra.IsIntegral.isIntegral (f d)).isAlgebraic
    rw [← isAlgebraic_algHom_iff f hf]
    exact (IsFractionRing.isAlgebraic_iff R F _).2 h

/-- Finitely many elements of an étale `V[X]`-algebra lie in an étale algebra over `V₀[X]`, for a
finitely generated normal subalgebra `V₀` that contains a given finite set. -/
theorem exists_etale_subalgebra_fg (k : Type*) {V E : Type u} (K : Type*) [Field k] [PerfectField k]
    [CommRing V] [Algebra k V] [IsIntegrallyClosed V] [Field K] [PerfectField K] [Algebra V K]
    [IsFractionRing V K] [CommRing E] [Algebra V[X] E] [Algebra.Etale V[X] E] {S : Set E}
    (hS : S.Finite) {T : Set V} (hT : T.Finite) :
    ∃ (V₀ : Subalgebra k V) (E₀ : Type u) (_ : CommRing E₀) (_ : Algebra V₀[X] E₀) (ι : E₀ →+* E),
      V₀.FG ∧ T ⊆ V₀ ∧ IsIntegrallyClosed V₀ ∧ Algebra.Etale V₀[X] E₀ ∧
        (∀ p : V₀[X], ι (algebraMap _ E₀ p) = algebraMap V[X] E (p.map (algebraMap V₀ V))) ∧
        S ⊆ ι.range := by
  classical
  let _ : Algebra k E := ((algebraMap V[X] E).comp (algebraMap k V[X])).toAlgebra
  have : IsScalarTower k V[X] E := .of_algebraMap_eq' rfl
  obtain ⟨A₀, B₀, _, _, ⟨t, rfl⟩, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg k V[X] E
  choose F hF using fun s : E => TensorProduct.exists_finset (e s)
  have hSfin := hS.to_subtype
  -- the coefficients that are needed
  let P : Set V[X] := t ∪ ⋃ s : S, Prod.fst '' (F s : Set (V[X] × B₀))
  have hP : P.Finite := t.finite_toSet.union (Set.finite_iUnion fun s => (F s).finite_toSet.image _)
  obtain ⟨V₀, hV₀, hTV, hV₀c⟩ := exists_subalgebra_fg_isIntegrallyClosed k K
    (hT.union (hP.biUnion fun p _ => p.coeffs.finite_toSet))
  have hinj : Function.Injective (mapAlgHom V₀.val) := map_injective _ Subtype.val_injective
  have hlift (p : V[X]) (hp : p ∈ P) : p ∈ (mapAlgHom V₀.val).range := by
    obtain ⟨q, hq⟩ := (mem_lifts _).1 ((lifts_iff_coeffs_subset_range
      (f := (V₀.val : V₀ →+* V)) p).2 fun c hc => ⟨⟨c, hTV (.inr (Set.mem_biUnion hp hc))⟩, rfl⟩)
    exact ⟨q, hq⟩
  let e₀ : V₀[X] ≃ₐ[k] (mapAlgHom V₀.val).range := AlgEquiv.ofInjective _ hinj
  let θ : Algebra.adjoin k (t : Set V[X]) →ₐ[k] V₀[X] :=
    e₀.symm.toAlgHom.comp (Subalgebra.inclusion (Algebra.adjoin_le fun p hp => hlift p (.inl hp)))
  have hθ (a : Algebra.adjoin k (t : Set V[X])) : (θ a).map (algebraMap V₀ V) = a :=
    congrArg Subtype.val (e₀.apply_symm_apply _)
  let _ : Algebra (Algebra.adjoin k (t : Set V[X])) V₀[X] := θ.toRingHom.toAlgebra
  obtain ⟨ι, hι₁, hι₂⟩ := exists_ringHom_tensorProduct (A := Algebra.adjoin k (t : Set V[X]))
    ((algebraMap V[X] E).comp (mapRingHom (algebraMap V₀ V)))
    ((e.symm : V[X] ⊗[Algebra.adjoin k (t : Set V[X])] B₀ →+* E).comp
      (Algebra.TensorProduct.includeRight : B₀ →ₐ[_] V[X] ⊗[_] B₀).toRingHom) (by
    ext a
    change algebraMap V[X] E ((θ a).map (algebraMap V₀ V)) = e.symm (1 ⊗ₜ algebraMap _ B₀ a)
    rw [hθ, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact (e.symm.commutes _).symm)
  refine ⟨V₀, V₀[X] ⊗[Algebra.adjoin k (t : Set V[X])] B₀, inferInstance, inferInstance, ι, hV₀,
    fun a ha => hTV (.inl ha), hV₀c, inferInstance, hι₁, fun s hs => ?_⟩
  have hes : s = ∑ i ∈ F s, algebraMap V[X] E i.1 * e.symm (1 ⊗ₜ i.2) := by
    refine (e.symm_apply_apply s).symm.trans ?_
    rw [hF, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Algebra.smul_def, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
  rw [hes]
  refine sum_mem fun i hi => ?_
  obtain ⟨q, hq⟩ := hlift i.1 (.inr (Set.mem_iUnion.2 ⟨⟨s, hs⟩, i, hi, rfl⟩))
  refine mul_mem ⟨algebraMap _ _ q, (hι₁ q).trans (congrArg _ hq)⟩ ⟨1 ⊗ₜ i.2, hι₂ i.2⟩

end StatementNotions.EtaleTube
