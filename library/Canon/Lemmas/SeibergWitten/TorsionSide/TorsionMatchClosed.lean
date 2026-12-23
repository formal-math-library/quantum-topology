import Canon.Lemmas.Alexander.ClosedTorsion
import Canon.Lemmas.SeibergWitten.TorsionSide.TorsionMatch

/-!
# The two ends of the torsion match

The match needs the torsion of the closed manifold in the field of the torsions of the pieces,
and the value at the unknot, whose exterior is a solid torus.  When the first homology is infinite
cyclic with generator `t`, the fractions of its group ring map to any field in which `ℤ[T;T⁻¹]`
embeds, with the class of `n t` going to `T ^ n`.  A solid torus with core of class `a` whose
value times `t ^ a - 1` is `± t ^ b`, centred at `a - 2b`, has centred value
`± 1 / (T ^ a - T ^ (-a))`.

* `GroupRing.exists_ringHom_fractionRing_of_generator`: the homomorphism of fractions.
* `Topology.CWComplex.IsMilnorTorsion.exists_ringHom_map_mul_sq_eq`: the torsion in the field.
* `SeibergWitten.TorsionSide.Centring.value_mul_factor_of_solidTorus`: the solid torus.
* `SeibergWitten.TorsionSide.BraidExteriors.exists_normalized_unknot_mul_factor_eq`: the unknot.
-/

open scoped Manifold LaurentPolynomial
open AlgebraicTopology LaurentPolynomial

universe u v w

namespace GroupRing

/-- If an abelian group is infinite cyclic with generator `t` and `θ` embeds Laurent polynomials
in a field, then the fractions of the group ring of the group modulo torsion map to the field,
the class of `n t` going to `θ (T ^ n)`, compatibly with an embedding of Laurent polynomials. -/
theorem exists_ringHom_fractionRing_of_generator {H : Type*} [AddCommGroup H] (t : H)
    (ht : ∀ h : H, ∃ j : ℤ, h = j • t) (ht' : ∀ j : ℤ, j • t = 0 → j = 0)
    {K : Type*} [Field K] (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) :
    ∃ (θ₀ : ℤ[T;T⁻¹] →+*
        FractionRing (MonoidAlgebra ℤ (Multiplicative (H ⧸ AddCommGroup.torsion H))))
      (f : FractionRing (MonoidAlgebra ℤ (Multiplicative (H ⧸ AddCommGroup.torsion H))) →+* K),
      (∀ n : ℤ, θ₀ (T n) = algebraMap _ _ (MonoidAlgebra.of ℤ _
        (Multiplicative.ofAdd (QuotientAddGroup.mk (s := AddCommGroup.torsion H) (n • t))))) ∧
      f.comp θ₀ = θ := by
  let u : ℤ →+ H ⧸ AddCommGroup.torsion H :=
    (QuotientAddGroup.mk' (AddCommGroup.torsion H)).comp (zmultiplesHom H t)
  have hu : Function.Bijective u := by
    refine ⟨(injective_iff_map_eq_zero u).2 fun n hn => ?_, fun q => ?_⟩
    · obtain ⟨m, hm, hm'⟩ :=
        isOfFinAddOrder_iff_nsmul_eq_zero.1 ((QuotientAddGroup.eq_zero_iff _).1 hn)
      rw [zmultiplesHom_apply, ← natCast_zsmul, smul_smul] at hm'
      exact (mul_eq_zero.1 (ht' _ hm')).resolve_left (by omega)
    · obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨j, rfl⟩ := ht h
      exact ⟨j, rfl⟩
  let e : ℤ[T;T⁻¹] ≃+* MonoidAlgebra ℤ (Multiplicative (H ⧸ AddCommGroup.torsion H)) :=
    RingEquiv.ofBijective
      ((AddMonoidAlgebra.toMultiplicative ℤ (H ⧸ AddCommGroup.torsion H)).toRingHom.comp
        (AddMonoidAlgebra.mapDomainRingHom ℤ u))
      ⟨(AddMonoidAlgebra.toMultiplicative ℤ _).injective.comp
          (AddMonoidAlgebra.mapDomain_injective hu.1),
        (AddMonoidAlgebra.toMultiplicative ℤ _).surjective.comp
          fun y => ⟨AddMonoidAlgebra.mapDomain (AddEquiv.ofBijective u hu).symm y, by
            show AddMonoidAlgebra.mapDomain u (AddMonoidAlgebra.mapDomain _ y) = y
            rw [GroupRing.mapDomain_mapDomain,
              show u ∘ (AddEquiv.ofBijective u hu).symm = id from
                funext (AddEquiv.ofBijective u hu).apply_symm_apply]
            simp [AddMonoidAlgebra.mapDomain]⟩⟩
  have hg : Function.Injective (θ.comp e.symm.toRingHom) := hθ.comp e.symm.injective
  refine ⟨(algebraMap _ _).comp e.toRingHom, IsFractionRing.lift hg, fun n => ?_,
    RingHom.ext fun p => ?_⟩
  · show algebraMap _ _ (e (T n)) = _
    refine congrArg _ ?_
    show AddMonoidAlgebra.toMultiplicative ℤ _
      (AddMonoidAlgebra.mapDomain u (AddMonoidAlgebra.single n 1)) = _
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.toMultiplicative_single]
    rfl
  · show IsFractionRing.lift hg (algebraMap _ _ (e p)) = θ p
    rw [IsFractionRing.lift_algebraMap]
    exact congrArg θ (e.symm_apply_apply p)

end GroupRing

namespace Topology.CWComplex.IsMilnorTorsion

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) 1 X]
  [BoundarylessManifold (𝓡∂ 3) X] [Topology.CWComplex (Set.univ : Set X)]
  [Topology.CWComplex.Finite (Set.univ : Set X)]

/-- **The torsion of a homology `S¹ × S²` in the field of the match**: there is a homomorphism of
fractions sending the class of `n t` to `θ (T ^ n)`, and it carries every Milnor torsion `τ` to
a solution of `τ (t - 1)² = ± t ^ k Δ`. -/
theorem exists_ringHom_map_mul_sq_eq (hor : Manifold.IsOrientableB (𝓡∂ 3) X)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0) {K : Type*} [Field K] (θ : ℤ[T;T⁻¹] →+* K)
    (hθ : Function.Injective θ) :
    ∃ f : FractionRing (MonoidAlgebra ℤ (Multiplicative
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) →+* K,
      (∀ n : ℤ, f (algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd
        (QuotientAddGroup.mk (s := AddCommGroup.torsion _) (n • t))))) = θ (T n)) ∧
      ∀ {τ}, IsMilnorTorsion (X := X) τ → ∀ {Δ : ℤ[T;T⁻¹]},
        Alexander.IsNormalizedAlexanderPolynomial X Δ →
          ∃ (ε : ℤˣ) (k : ℤ), f τ * (θ (T 1) - 1) ^ 2 = ((ε : ℤ) : K) * θ (T k) * θ Δ := by
  obtain ⟨θ₀, f, hθ₀, rfl⟩ := GroupRing.exists_ringHom_fractionRing_of_generator t ht ht' θ hθ
  refine ⟨f, fun n => congrArg f (hθ₀ n).symm, fun hτ Δ hΔ => ?_⟩
  obtain ⟨ε, k, h⟩ := exists_eq_mul_normalizedAlexanderPolynomial hor t ht ht' θ₀ hθ₀ hτ hΔ
  refine ⟨ε, k, ?_⟩
  have := congrArg f h
  simpa only [map_mul, map_pow, map_sub, map_one, map_intCast, RingHom.comp_apply] using this

end Topology.CWComplex.IsMilnorTorsion

namespace SeibergWitten.TorsionSide

open GroupRing
open AddMonoidAlgebra (single)

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}} {J : Valuation 𝒯}

/-- **A solid torus**: if the value times `t ^ a - 1` is `ε t ^ b` and the centre is `a - 2b`,
the centred value times `T ^ a - T ^ (-a)` is `ε`. -/
theorem Centring.value_mul_factor_of_solidTorus {Z : Centring 𝒯} {M : 𝒯.Piece}
    {c : 𝒯.H M →+ ℤ} (hM : 𝒯.IsAdmissible M c) {a b : ℤ} {ε : ℤˣ}
    (hsolid : seriesAction (single a 1 - 1) (J.valueAlong M c) =
      ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre M c + 2 * b = a) :
    Z.value J M c * Centring.factor a = HahnSeries.single 0 (ε : ℤ) := by
  have h := congrArg doubledSeries hsolid
  rw [doubledSeries_seriesAction (J.isFiniteBelow_valueAlong hM), doubledSeries_coeff, map_sub,
    map_one, doubleHom_single, doubleHom_single] at h
  have h1 : HahnSeries.single a (1 : ℤ) * Centring.factor a =
      HahnSeries.single (2 * a) 1 - 1 := by
    simp only [Centring.factor, mul_sub, HahnSeries.single_mul_single, mul_one, two_mul,
      add_neg_cancel]
    rfl
  refine mul_left_cancel₀ (HahnSeries.single_ne_zero (a := a) (one_ne_zero (α := ℤ))) ?_
  rw [mul_left_comm, h1, Centring.value, mul_assoc, mul_comm (doubledSeries _), h,
    HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, add_zero, hcentre]

/-- **The unknot**: with the centre of the normalisation equal to that of the centring and the
value of the solid torus `± t ^ b / (t - 1)`, the normalised value times `T - T⁻¹` is `± 1`. -/
theorem BraidExteriors.exists_normalized_unknot_mul_factor_eq (B : BraidExteriors J)
    {Z : Centring 𝒯} (hc : B.centre ⟨1, 1⟩ = Z.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩))
    {b : ℤ} {ε : ℤˣ}
    (hsolid : seriesAction (single 1 1 - 1) (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) + 2 * b = 1) :
    ∃ ε₀ : ℤˣ, B.normalized ⟨1, 1⟩ * Centring.factor 1 = HahnSeries.single 0 (ε₀ : ℤ) := by
  refine ⟨B.sign ⟨1, 1⟩ * ε, ?_⟩
  have hval : B.normalized ⟨1, 1⟩ = HahnSeries.single 0 (B.sign ⟨1, 1⟩ : ℤ) *
      Z.value J (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) := by
    rw [BraidExteriors.normalized, Centring.value, hc, ← mul_assoc,
      HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hval, mul_assoc, Centring.value_mul_factor_of_solidTorus (B.isAdmissible _) hsolid hcentre,
    HahnSeries.single_mul_single, add_zero, Units.val_mul]

end SeibergWitten.TorsionSide
