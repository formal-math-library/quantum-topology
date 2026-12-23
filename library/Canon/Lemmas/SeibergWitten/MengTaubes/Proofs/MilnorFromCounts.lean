/-
The inputs of the Meng-Taubes theorem from the monopole valuation of a closed piece.
-/
import Canon.Lemmas.SeibergWitten.MengTaubes.GluedCount
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation
import Canon.Lemmas.SeibergWitten.TorsionSide.TorsionMatchCone
import Canon.Lemmas.SeibergWitten.TorsionSide.TorsionMatchOne

/-!
# The inputs of the Meng-Taubes theorem from the monopole valuation

Let a closed piece have first homology modulo torsion that of `M`, and let the monopoles of its
data, in classes moved by `m₀`, count up to a sign the sums of a function `SW` over the classes of
half Chern classes.  Then the series of the sums along a class is, in `T = t^{1/2}`, a signed power
of `T` times that of the valuation.  So the equations of a surgery between the valuation and a
Milnor torsion give the two inputs of the theorem of Meng and Taubes: finitely many invariants
compared with an integral torsion on an open cone when `b₁ ≥ 2`, and counts in the chamber with
the expansion of a torsion when `b₁ = 1`.

## Main results

* `SeibergWitten.TorsionSide.MonopoleCounts.exists_doubledSeries_mapSeries_eq`: the reading.
* `SeibergWitten.MengTaubes.exists_invariants_of_monopoleCounts`: first Betti number at least two.
* `SeibergWitten.MengTaubes.exists_stretchedCounts_of_monopoleCounts`: first Betti number one.
-/

universe u

open scoped Manifold ContDiff algebraMap LaurentPolynomial
open AlgebraicTopology Set Module GroupRing

noncomputable section

namespace GroupRing

/-- The image of the coefficients of an element of a group ring along a homomorphism to `ℤ`,
read in `T`. -/
theorem doubledSeries_mapSeries_coeff_ofAdd {L : Type*} [AddCommGroup L] (ψ : L →+ ℤ)
    (y : MonoidAlgebra ℤ (Multiplicative L)) :
    doubledSeries (mapSeries ψ fun c => y.coeff (Multiplicative.ofAdd c)) =
      doubleHom (AddMonoidAlgebra.mapDomain ψ
        ((AddMonoidAlgebra.toMultiplicative ℤ L).symm y)) := by
  obtain ⟨z, rfl⟩ := (AddMonoidAlgebra.toMultiplicative ℤ L).surjective y
  rw [RingEquiv.symm_apply_apply]
  have h : (fun c => (AddMonoidAlgebra.toMultiplicative ℤ L z).coeff (Multiplicative.ofAdd c)) =
      ⇑z.coeff := funext fun c => by
    simp [Finsupp.mapDomain_apply Multiplicative.ofAdd.injective]
  rw [h, mapSeries_coeff, doubledSeries_coeff]

end GroupRing

namespace SeibergWitten

open TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

variable {K : Comparison}

/-- **The reading of a closed piece**: if the series of a datum is, up to a sign and a translation,
a function on a group isomorphic to the classes of the piece, then along the class of the datum
that function is finite below and, in `T`, a signed power of `T` times the valuation. -/
theorem TorsionSide.MonopoleCounts.exists_doubledSeries_mapSeries_eq {L : Type*} [AddCommGroup L]
    (D : MonopoleCounts K) {P : K.Piece} (e : P.manifold.H ≃+ L) (m₀ : L) {ψ : L →+ ℤ}
    (hc : P.manifold.IsAdmissible (ψ.comp e.toAddMonoidHom)) {d : D.Datum P}
    (hd : D.cl d = intClass (D.basis P) (ψ.comp e.toAddMonoidHom)) {ν : ℤˣ} {F : L → ℤ}
    (hF : ∀ h, D.datumSeries d h = ν * F (e h + m₀)) :
    IsFiniteBelow ψ F ∧ doubledSeries (mapSeries ψ F) =
      HahnSeries.single (2 * ψ m₀) (ν : ℤ) *
        doubledSeries (D.valuation.valueAlong P (ψ.comp e.toAddMonoidHom : P.manifold.H →+ ℤ)) := by
  set c := ψ.comp e.toAddMonoidHom with hc'
  have hF' : ∀ x, F x = ν * D.series P c (e.symm (x - m₀)) := fun x => by
    rw [D.series_eq_datumSeries hc hd, hF, AddEquiv.apply_symm_apply, sub_add_cancel, ← mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  refine ⟨fun k => (((D.isFiniteBelow_series hc (k - ψ m₀)).image fun h => e h + m₀)).subset
    fun x hx => ⟨e.symm (x - m₀), ⟨fun h0 => hx.1 (by rw [hF', h0, mul_zero]), ?_⟩, ?_⟩, ?_⟩
  · show ψ (e (e.symm (x - m₀))) ≤ _
    rw [AddEquiv.apply_symm_apply, map_sub]
    linarith [hx.2]
  · simp
  have hv : IsFiniteBelow (AddMonoidHom.id ℤ) (D.valuation.valueAlong P c) :=
    D.valuation.isFiniteBelow_valueAlong hc
  have hmap : mapSeries ψ F =
      seriesAction (AddMonoidAlgebra.single (ψ m₀) (ν : ℤ)) (D.valuation.valueAlong P c) :=
    funext fun n => by
      rw [seriesAction_single]
      show ∑ᶠ x ∈ ψ ⁻¹' {n}, F x = (ν : ℤ) * ∑ᶠ h ∈ c ⁻¹' {n - ψ m₀}, D.series P c h
      rw [mul_finsum_mem]
      refine finsum_mem_eq_of_bijOn (fun x => e.symm (x - m₀)) ⟨fun x hx => ?_, ?_, fun h hh =>
        ⟨e h + m₀, ?_, by simp⟩⟩ fun x _ => hF' x
      · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
        simp [c, hx, map_sub]
      · exact fun x _ x' _ h => sub_left_injective (e.symm.injective h)
      · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hh ⊢
        simp only [c, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hh
        rw [map_add, hh, sub_add_cancel]
  rw [hmap, doubledSeries_seriesAction hv, doubleHom_single]

namespace MengTaubes

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [Topology.CWComplex (Set.univ : Set M)] [Topology.CWComplex.Finite (Set.univ : Set M)]

/-- **First Betti number at least two.**  Let `SW` be the invariants, every structure have a half
Chern class and each class finitely many structures.  If for the data of a closed piece along an
open cone the monopoles count the sums over the classes and every structure with `SW S ≠ 0` has
one in its class, and the valuation is compared with an integral Milnor torsion along the cone,
then the invariants are finitely many and, as their sums are even in the class, the inverted
torsion is a torsion and the sums are so compared with its inverted coefficients. -/
theorem exists_invariants_of_monopoleCounts (o : Manifold.Orientation (𝓡∂ 3) M)
    (hb₂ : 2 ≤ bettiNumber 1 M) (D : MonopoleCounts K) {P : K.Piece}
    (hP : P.manifold.numEnds = 0)
    (e : P.manifold.H ≃+ ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))
    (m₀ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
    (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ) (hinv : ∀ S, IsInvariant o S (SW S))
    (hcls : ∀ S, ∃ c, IsHalfChernClass o S c)
    (hfib : ∀ c, {S : SmoothEulerStructure (𝓡∂ 3) M | IsHalfChernClass o S c}.Finite)
    {U : Set (((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ)}
    (hU : IsOpenCone U) (hne : U.Nonempty) (hU₀ : ∀ ψ ∈ U, ψ ≠ 0)
    (hread : ∀ ψ ∈ U, ∀ d : D.Datum P,
      D.cl d = intClass (D.basis P) (ψ.comp e.toAddMonoidHom) →
      (∃ ν : ℤˣ, ∀ h, D.datumSeries d h = ν *
        ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S (e h + m₀)), SW S) ∧
      ∀ S c, IsHalfChernClass o S c → SW S ≠ 0 → ∃ z : D.Zero d, e (D.cls z) + m₀ = c)
    (y : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))
    (hy : Topology.CWComplex.IsMilnorTorsion (X := M) (y : FractionRing _))
    (hmatch : ∀ ψ ∈ U, ∃ Q : LaurentSeries ℤ, Q ≠ 0 ∧ ∃ (k : ℤ) (σ : ℤˣ),
      Q * doubledSeries (D.valuation.valueAlong P (ψ.comp e.toAddMonoidHom : P.manifold.H →+ ℤ)) =
        HahnSeries.single k (σ : ℤ) * (Q * doubleHom (AddMonoidAlgebra.mapDomain ψ
          ((AddMonoidAlgebra.toMultiplicative ℤ _).symm y)))) :
    ∃ SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ,
      (∀ S, IsInvariant o S (SW S)) ∧ (Function.support SW).Finite ∧
      ∃ y : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
        Topology.CWComplex.IsMilnorTorsion (X := M) (y : FractionRing _) ∧
      ∃ U : Set (((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ),
        IsOpenCone U ∧ U.Nonempty ∧ ∀ ψ ∈ U,
          (IsFiniteBelow ψ fun c =>
            ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S) ∧
          ∃ P : LaurentSeries ℤ, P ≠ 0 ∧ ∃ (k : ℤ) (σ : ℤˣ),
            P * doubledSeries (mapSeries ψ fun c =>
                ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S) =
              HahnSeries.single k (σ : ℤ) * (P * doubledSeries
                (mapSeries ψ fun c => y.coeff (Multiplicative.ofAdd (-c)))) := by
  have hadm : ∀ ψ ∈ U, P.manifold.IsAdmissible (ψ.comp e.toAddMonoidHom) := fun ψ hψ =>
    TorusManifold.isAdmissible_of_numEnds_eq_zero _ hP fun h => hU₀ ψ hψ
      (AddMonoidHom.ext fun x => by
        simpa using DFunLike.congr_fun h (e.symm x))
  have hconj : ∀ S, SW S.conj = SW S := fun S => by
    have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡∂ 3) M
    have hiff : ∀ T n, IsInvariant o T n ↔ n = SW T := fun T n => by
      obtain ⟨-, -, η, g, f, hf, u, hu, hg, ho, -, hS, hη, hn⟩ := hinv T
      exact isInvariant_iff_eq_of_count hb₂ g hu hg ho hS hη hn n
    exact (hiff S _).1 ((isInvariant_conj_iff o S _).1 (hinv S.conj))
  set F := fun c => ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S
    with hF
  have hrel : ∀ ψ ∈ U, IsFiniteBelow ψ F ∧ ∃ Q : LaurentSeries ℤ, Q ≠ 0 ∧ ∃ (k : ℤ) (σ : ℤˣ),
      Q * doubledSeries (mapSeries ψ F) = HahnSeries.single k (σ : ℤ) * (Q * doubledSeries
        (mapSeries ψ fun c => y.coeff (Multiplicative.ofAdd c))) := fun ψ hψ => by
    obtain ⟨d, hd⟩ := D.exists_datum_intClass (hadm ψ hψ)
    obtain ⟨ν, hν⟩ := (hread ψ hψ d hd).1
    obtain ⟨hfin, hW⟩ := D.exists_doubledSeries_mapSeries_eq e m₀ (hadm ψ hψ) hd (F := F) hν
    obtain ⟨Q, hQ, k, σ, h⟩ := hmatch ψ hψ
    refine ⟨hfin, Q, hQ, 2 * ψ m₀ + k, ν * σ, ?_⟩
    rw [hW, mul_left_comm, h, doubledSeries_mapSeries_coeff_ofAdd, ← mul_assoc,
      HahnSeries.single_mul_single, Units.val_mul]
  -- the inverted torsion is a torsion
  have := Module.Finite.equiv e.toIntLinearEquiv
  have := Module.Free.of_equiv e.toIntLinearEquiv
  obtain ⟨ε, g, hg⟩ := exists_eq_translate_of_forall_mul_doubledSeries hU hne
    (fun ψ hψ => (hrel ψ hψ).1) (m := fun c => y.coeff (Multiplicative.ofAdd c))
    (fun φ _ => isFiniteBelow_of_finite ((y.coeff.support.finite_toSet.preimage
      (f := fun c => Multiplicative.ofAdd c) fun _ _ _ _ hcd =>
        Multiplicative.ofAdd.injective hcd).subset fun _ hc => Finsupp.mem_support_iff.2 hc))
    fun ψ hψ => (hrel ψ hψ).2
  have hinvy : MonoidAlgebra.mapDomain (fun h => h⁻¹) y =
      MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (g + g)) * y := by
    ext c
    obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective c
    rw [MonoidAlgebra.coeff_mapDomain_inv, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single_mul_apply, one_mul, ← ofAdd_neg, ← ofAdd_neg, ← ofAdd_add,
      neg_add_eq_sub]
    have h1 := (hg (g - c)).symm.trans (((congrArg F (neg_sub c g)).symm.trans
      (finsum_isHalfChernClass_neg SW hconj (c - g))).trans (hg (c - g)))
    rw [sub_sub_cancel_left, sub_sub] at h1
    exact mul_left_cancel₀ ε.ne_zero h1
  have hy' : Topology.CWComplex.IsMilnorTorsion (X := M)
      ((MonoidAlgebra.mapDomain (fun h => h⁻¹) y : MonoidAlgebra ℤ _) : FractionRing _) := by
    rw [hinvy]
    simpa using hy.mul 1 (Multiplicative.ofAdd (g + g))
  refine ⟨SW, hinv, ?_, _, hy', U, hU, hne, fun ψ hψ => ⟨(hrel ψ hψ).1, ?_⟩⟩
  · obtain ⟨ψ, hψ⟩ := hne
    obtain ⟨d, hd⟩ := D.exists_datum_intClass (hadm ψ hψ)
    refine finite_support_of_finite_below hconj hcls ψ ((((D.finite_cls_le hd (-ψ m₀)).image
      fun z => e (D.cls z) + m₀).biUnion fun c _ => hfib c).subset ?_)
    rintro S ⟨hS, c, hc, hle⟩
    obtain ⟨z, rfl⟩ := (hread ψ hψ d hd).2 S c hc hS
    refine Set.mem_biUnion
      (Set.mem_image_of_mem (fun z => e (D.cls z) + m₀) (show z ∈ _ from ?_)) hc
    simp only [map_add] at hle
    simp only [Set.mem_ofPred_eq, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    linarith
  · simpa only [MonoidAlgebra.coeff_mapDomain_inv, ofAdd_neg, inv_inv] using (hrel ψ hψ).2

omit [SecondCountableTopology M] in
/-- **First Betti number one.**  Let `SW` be the counts in the chamber of `c₀` and each class
have finitely many structures.  If the monopoles of a datum of a closed piece along the class
which is `α` count the sums over the classes, and the valuation times the denominator of a
Milnor torsion is compared with its numerator, then the sums are the coefficients of the
expansion of a Milnor torsion. -/
theorem exists_stretchedCounts_of_monopoleCounts (o : Manifold.Orientation (𝓡∂ 3) M)
    (hb : bettiNumber 1 M = 1) (D : MonopoleCounts K) {P : K.Piece}
    (hP : P.manifold.numEnds = 0)
    (e : P.manifold.H ≃+ ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))
    (m₀ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
    (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ)
    {c₀ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} (hc₀ : α c₀ = 1)
    (β : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ)
    (hβ : ∀ g, β (QuotientAddGroup.mk g) = α g)
    (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ) (hcount : ∀ S, HasStretchedCount o S c₀ (SW S))
    (hfib : ∀ c, {S : SmoothEulerStructure (𝓡∂ 3) M | IsHalfChernClass o S c}.Finite)
    (hread : ∀ d : D.Datum P, D.cl d = intClass (D.basis P) (β.comp e.toAddMonoidHom) →
      ∃ ν : ℤˣ, ∀ h, D.datumSeries d h = ν *
        ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S (e h + m₀)), SW S)
    {τ : FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))}
    (hτ : Topology.CWComplex.IsMilnorTorsion (X := M) τ)
    {s x : MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))}
    (hs : s ∈ expansionDenominators _) (hτs : τ * algebraMap _ _ s = algebraMap _ _ x)
    (hmatch : ∃ Q : LaurentSeries ℤ, Q ≠ 0 ∧ ∃ (k : ℤ) (σ : ℤˣ),
      Q * (doubleHom (AddMonoidAlgebra.mapDomain β
          ((AddMonoidAlgebra.toMultiplicative ℤ _).symm s)) *
        doubledSeries
          (D.valuation.valueAlong P (β.comp e.toAddMonoidHom : P.manifold.H →+ ℤ))) =
      HahnSeries.single k (σ : ℤ) * (Q * doubleHom (AddMonoidAlgebra.mapDomain β
          ((AddMonoidAlgebra.toMultiplicative ℤ _).symm x)))) :
    ∃ SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ,
        (∀ S, HasStretchedCount o S c₀ (SW S)) ∧
        (∀ j : ℤ, {S | SW S ≠ 0 ∧
          IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))}.Finite) ∧
        ∃ (a : GroupRing.expansionSubalgebra (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))) (ε : ℤˣ) (m : ℤ),
          Topology.CWComplex.IsMilnorTorsion (X := M) (a : FractionRing _) ∧
          ∀ j : ℤ, ((∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
                (_ : IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))), SW S : ℤ) : ℚ) =
            ε * GroupRing.tExpansion (Multiplicative.ofAdd (QuotientAddGroup.mk c₀)) a
              (Multiplicative.ofAdd (QuotientAddGroup.mk ((j - m) • c₀))) := by
  refine ⟨SW, hcount, fun j => (hfib _).subset fun S hS => hS.2, ?_⟩
  have hβ₀ : β (QuotientAddGroup.mk c₀) = 1 := (hβ c₀).trans hc₀
  have hadm : P.manifold.IsAdmissible (β.comp e.toAddMonoidHom) :=
    TorusManifold.isAdmissible_of_numEnds_eq_zero _ hP fun h => by
      simpa [hβ₀] using DFunLike.congr_fun h (e.symm (QuotientAddGroup.mk c₀))
  obtain ⟨d, hd⟩ := D.exists_datum_intClass hadm
  obtain ⟨ν, hν⟩ := hread d hd
  obtain ⟨hfin, hW⟩ := D.exists_doubledSeries_mapSeries_eq e m₀ hadm hd
    (F := fun c => ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S) hν
  have hinj : Function.Injective β := (injective_iff_map_eq_zero β).2 fun q hq => by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine (QuotientAddGroup.eq_zero_iff g).2
      (AddCommGroup.isOfFinAddOrder_of_apply_eq_zero_of_rank_le_one ?_ hc₀ (hβ g ▸ hq))
    rw [← bettiNumber_eq_rank 1 M, hb]
  have hlevel : ∀ j : ℤ, β (QuotientAddGroup.mk (j • c₀)) = j := fun j => by
    rw [hβ, map_zsmul, hc₀, smul_eq_mul, mul_one]
  have hsums : (fun j : ℤ => ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
      (_ : IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))), SW S) = mapSeries β fun c =>
      ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S :=
    funext fun j => by
      conv_rhs => rw [← hlevel j]
      rw [mapSeries_eq_apply fun a _ h => hinj h]
  obtain ⟨Q, hQ, k, σ, h⟩ := hmatch
  refine exists_milnorTorsion_expansion_of_doubledSeries hb α hc₀ β hβ ?_ hτ hs hτs hQ
    (k := 2 * β m₀ + k) (σ := ν * σ) ?_
  · rw [hsums]
    exact IsFiniteBelow.mapSeries (π := β) (ψ := AddMonoidHom.id ℤ) hfin
  · rw [hsums, hW, mul_left_comm (doubleHom _), mul_left_comm, h, ← mul_assoc,
      HahnSeries.single_mul_single, Units.val_mul]

end MengTaubes

end SeibergWitten

end
