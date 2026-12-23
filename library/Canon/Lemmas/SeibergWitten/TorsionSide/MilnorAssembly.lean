/-
The Meng-Taubes theorem for `b₁ ≥ 2` from Turaev's theorem.
-/
import Canon.Lemmas.CWComplex.MilnorSymmetry
import Canon.Lemmas.EulerStructure.MilnorPush
import Canon.Lemmas.SeibergWitten.Chambers.Conjugate
import Canon.Lemmas.SeibergWitten.Conjugate.Invariant

/-!
# From the maximal abelian torsion to the Milnor torsion

Let `δ` identify the spin-c structures of `M` with `H₁(M)` so that half the Chern class of `S`
is `c₀ + [δ S]` and the torsion of `S` is `δ S` times that of a base structure `S₀`.  If the
invariant of `S` is the coefficient of `1` in its torsion, then the sums of the invariants over
the classes in `H = H₁(M) / Tors` are the coefficients of the push-forward of the torsion of
`S₀`, read after an inversion and a translation.  They are even in the class by charge
conjugation, so they are the coefficients of the symmetric Milnor torsion.

* `MonoidAlgebra.finsum_coeff_eq_coeff_mapDomainRingHom`: the sum over a fibre.
* `SeibergWitten.TorsionSide.finsum_isHalfChernClass_neg`: the sums are even.
* `SeibergWitten.TorsionSide.exists_symmetric_milnorTorsion_of_sums`: the symmetric torsion from
  the sums over the classes alone.
* `SeibergWitten.TorsionSide.exists_symmetric_milnorTorsion_sum`: the sums of an invariant.
* `SeibergWitten.TorsionSide.exists_invariant_milnorTorsion_of_torsion`: from Turaev's theorem.
-/

universe u

open scoped Manifold ContDiff algebraMap
open AlgebraicTopology Set Module

namespace MonoidAlgebra

variable {G G' : Type*} [CommGroup G] [CommGroup G']

/-- The coefficients of a push-forward are the sums over the fibres. -/
theorem finsum_coeff_eq_coeff_mapDomainRingHom (π : G →* G') (x : MonoidAlgebra ℤ G) (c : G') :
    ∑ᶠ (g : G) (_ : π g = c), x.coeff g = (mapDomainRingHom ℤ π x).coeff c := by
  classical
  rw [finsum_cond_eq_sum_of_cond_iff (t := x.coeff.support.filter fun g => π g = c)
      (fun g => x.coeff g) fun {g} hg => by simp [hg], Finset.sum_filter,
    mapDomainRingHom_apply, coeff_mapDomain, Finsupp.mapDomain, Finsupp.sum_apply]
  exact Finset.sum_congr rfl fun g _ => (Finsupp.single_apply).symm

end MonoidAlgebra

namespace SeibergWitten.TorsionSide

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [Topology.CWComplex (Set.univ : Set M)] [Topology.CWComplex.Finite (Set.univ : Set M)]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}

omit [ConnectedSpace M] [Topology.CWComplex (Set.univ : Set M)]
  [Topology.CWComplex.Finite (Set.univ : Set M)] in
/-- **The sums of a conjugation-invariant function over the classes are even.** -/
theorem finsum_isHalfChernClass_neg
    (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ) (hconj : ∀ S, SW S.conj = SW S)
    (c : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :
    ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S (-c)), SW S =
      ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡∂ 3) M
  exact finsum_eq_of_bijective SmoothEulerStructure.conj
    (Function.Involutive.bijective SmoothEulerStructure.conj_conj_of_boundaryless) fun S => by
      have hiff : IsHalfChernClass o S.conj c ↔ IsHalfChernClass o S (-c) :=
        ⟨fun h => by simpa only [SmoothEulerStructure.conj_conj_of_boundaryless] using h.conjugate,
          fun h => by simpa using h.conjugate⟩
      simp only [hconj, hiff]

/-- **The symmetric Milnor torsion from the sums over the classes.**  If the sums of a
conjugation-invariant function over the classes of `c₁(det S) / 2` are, up to one sign, the
coefficients of an integral Milnor torsion read after an inversion and a translation, then they
are the coefficients of the symmetric Milnor torsion.  Neither a torsor structure on the spin-c
structures nor their torsions are used. -/
theorem exists_symmetric_milnorTorsion_of_sums
    (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ) (hconj : ∀ S, SW S.conj = SW S) (ε : ℤˣ)
    {y : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))}
    (hy : Topology.CWComplex.IsMilnorTorsion (X := M) (y : FractionRing _))
    {g : Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))}
    (hsum : ∀ c, ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S =
      ε * y.coeff (g * (Multiplicative.ofAdd c)⁻¹)) :
    ∃ m : MonoidAlgebra ℤ (Multiplicative
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
      ({m' | Topology.CWComplex.IsMilnorTorsion (X := M) (m' : FractionRing _) ∧
        MonoidAlgebra.mapDomain (fun h => h⁻¹) m' = m'} : Set (MonoidAlgebra ℤ _)) = {m, -m} ∧
      ∃ ε : ℤˣ, ∀ c, ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
          (_ : IsHalfChernClass o S c), SW S =
        ε * m.coeff (Multiplicative.ofAdd c) := by
  obtain ⟨m, hm, hc⟩ := Topology.CWComplex.IsMilnorTorsion.exists_symmetric_of_coeff
    (X := M) hy
    (f := fun c => ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
      (_ : IsHalfChernClass o S (Multiplicative.toAdd c)), SW S)
    (fun c => finsum_isHalfChernClass_neg SW hconj (Multiplicative.toAdd c))
    (fun c => hsum (Multiplicative.toAdd c))
  exact ⟨m, hm, ε, fun c => hc (Multiplicative.ofAdd c)⟩

/-- **The sums over the classes of a conjugation-invariant function given by a torsion.**  If
half the Chern class is `c₀ + [δ S]` and `SW S` is, up to one sign, the coefficient at `-δ S` of
an element whose projection is a Milnor torsion, then `SW` has finite support and its sums over
the classes are, up to sign, the coefficients of the symmetric Milnor torsion. -/
theorem exists_symmetric_milnorTorsion_sum
    (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (c₀ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
    (hcl : ∀ S c, IsHalfChernClass o S c ↔ c = c₀ + QuotientAddGroup.mk (δ S))
    (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ) (hconj : ∀ S, SW S.conj = SW S) (ε : ℤˣ)
    (x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))
    (hx : Topology.CWComplex.IsMilnorTorsion (X := M) (Topology.CWComplex.milnorHom M x))
    (hSW : ∀ S, SW S = ε * x.coeff (Multiplicative.ofAdd (-δ S))) :
    (Function.support SW).Finite ∧
      ∃ m : MonoidAlgebra ℤ (Multiplicative
          ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
          AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
        ({m' | Topology.CWComplex.IsMilnorTorsion (X := M) (m' : FractionRing _) ∧
          MonoidAlgebra.mapDomain (fun h => h⁻¹) m' = m'} : Set (MonoidAlgebra ℤ _)) = {m, -m} ∧
        ∃ ε : ℤˣ, ∀ c, ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
            (_ : IsHalfChernClass o S c), SW S =
          ε * m.coeff (Multiplicative.ofAdd c) := by
  refine ⟨Set.Finite.subset ((x.coeff.support.finite_toSet).preimage
    (f := fun S => Multiplicative.ofAdd (-δ S))
    (fun S _ T _ h => δ.injective (neg_injective h))) fun S hS => ?_, ?_⟩
  · simpa [Finsupp.mem_support_iff, hSW] using hS
  set π := AddMonoidHom.toMultiplicative (QuotientAddGroup.mk'
    (AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) with hπ
  -- the sum over a class is a coefficient of the push-forward
  refine exists_symmetric_milnorTorsion_of_sums SW hconj ε
    (y := MonoidAlgebra.mapDomainRingHom ℤ π x) hx (g := Multiplicative.ofAdd c₀) ?_
  have hsum : ∀ c, ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S =
      ε * (MonoidAlgebra.mapDomainRingHom ℤ π x).coeff
        (Multiplicative.ofAdd c₀ * (Multiplicative.ofAdd c)⁻¹) := fun c => by
    classical
    rw [← MonoidAlgebra.finsum_coeff_eq_coeff_mapDomainRingHom]
    simp only [mul_finsum]
    refine finsum_eq_of_bijective (fun S => Multiplicative.ofAdd (-δ S))
      ((δ.trans ((Equiv.neg _).trans Multiplicative.ofAdd)).bijective) fun S => ?_
    have hiff : IsHalfChernClass o S c ↔ π (Multiplicative.ofAdd (-δ S)) =
        Multiplicative.ofAdd c₀ * (Multiplicative.ofAdd c)⁻¹ := by
      rw [hcl, hπ]
      show _ ↔ Multiplicative.ofAdd (QuotientAddGroup.mk (-δ S)) =
        Multiplicative.ofAdd (c₀ + -c)
      rw [Multiplicative.ofAdd.apply_eq_iff_eq, QuotientAddGroup.mk_neg]
      constructor
      · rintro rfl
        abel
      · intro h
        rw [neg_eq_iff_eq_neg.1 h]
        abel
    simp only [hiff]
    rw [finsum_eq_if, finsum_eq_if, mul_ite, mul_zero, hSW]
  exact hsum

/-- **The Meng-Taubes theorem for `b₁ ≥ 2` from Turaev's.**  The first hypothesis on the
invariants is Turaev's theorem for the homology orientation `w`; the others say that `δ` turns
the spin-c structures into a torsor of `H₁(M)` compatible with half the Chern class and with the
torsion. -/
theorem exists_invariant_milnorTorsion_of_torsion (w : HomologyOrientation M)
    (hR1 : ∃ ε : ℤˣ, ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
          q = algebraMap _ _ x) ∧
        ∀ n : ℤ, IsInvariant o e n ↔ n = ε * x.coeff 1)
    (S₀ : SmoothEulerStructure (𝓡∂ 3) M)
    (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (c₀ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
    (hcl : ∀ S c, IsHalfChernClass o S c ↔ c = c₀ + QuotientAddGroup.mk (δ S))
    (hδ : ∀ S q q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w q →
      SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
        q = algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (δ S))) * q₀) :
    ∃ SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ,
      (∀ S n, IsInvariant o S n ↔ n = SW S) ∧
      (Function.support SW).Finite ∧
      ∃ m : MonoidAlgebra ℤ (Multiplicative
          ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
          AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
        ({m' | Topology.CWComplex.IsMilnorTorsion (X := M) (m' : FractionRing _) ∧
          MonoidAlgebra.mapDomain (fun h => h⁻¹) m' = m'} : Set (MonoidAlgebra ℤ _)) = {m, -m} ∧
        ∃ ε : ℤˣ, ∀ c, ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
            (_ : IsHalfChernClass o S c), SW S =
          ε * m.coeff (Multiplicative.ofAdd c) := by
  obtain ⟨ε, hε⟩ := hR1
  choose x hx hinv using hε
  have hxδ : ∀ S, x S = MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (δ S)) * x S₀ := fun S => by
    have h := hδ S _ _ ((hx S _).2 rfl) ((hx S₀ _).2 rfl)
    rw [← map_mul] at h
    exact IsFractionRing.injective _ _ h
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡∂ 3) M
  refine ⟨fun S => ε * (x S).coeff 1, hinv, exists_symmetric_milnorTorsion_sum δ c₀ hcl _
    (fun S => ?_) ε (x S₀)
    (SmoothEulerStructure.IsMaximalAbelianTorsion.isMilnorTorsion_milnorHom ((hx S₀ _).2 rfl))
    fun S => ?_⟩
  · exact ((hinv S _).1 ((isInvariant_conj_iff o S _).1 ((hinv S.conj _).2 rfl)))
  · show _ * (x S).coeff 1 = _
    rw [hxδ, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, mul_one, one_mul,
      ofAdd_neg]

end SeibergWitten.TorsionSide
