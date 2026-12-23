import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplexExists
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverExists
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FieldImages
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.PositiveBasisExists
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Specialisation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Uniqueness
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.LocallyPathConnected
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Existence of Turaev torsion and of the maximal abelian torsion

On a finite connected CW complex every Euler structure and homology orientation has a torsion at
every homomorphism to a field, and it commutes with extensions of fields. For a Noetherian group
ring the ring of fractions is a finite product of fields, so these values are the images of one
element of `Q(ℤ[H])`.
-/

noncomputable section

namespace Canon

open Topology nonZeroDivisors

namespace BasedChainComplex

variable {F F' : Type*} [Field F] [Field F'] (C : BasedChainComplex F)

/-- Acyclicity and torsion of a complex over a field commute with an extension of the field. -/
theorem isAcyclic_baseChange_field (ι : F →+* F') :
    (C.IsAcyclic ↔ (C.baseChange ι).IsAcyclic) ∧
      ∀ (h : C.IsAcyclic) (h' : (C.baseChange ι).IsAcyclic), h'.torsion = ι h.torsion := by
  have hid : C.baseChange (RingHom.id F) = C := by simp [baseChange]
  have down (h' : (C.baseChange ι).IsAcyclic) :
      ∃ h : C.IsAcyclic, h'.torsion = ι h.torsion := by
    obtain ⟨h, a, b, -, hb, e', e⟩ :=
      exists_torsion_baseChange_eq_div (C := C) ι (RingHom.id F) (fun _ _ e => e) h'
    revert h
    generalize C.baseChange (RingHom.id F) = D at hid
    subst hid
    intro h e
    refine ⟨h, mul_right_cancel₀ hb ?_⟩
    simp only [RingHom.id_apply] at e
    rw [e', ← map_mul, e]
  refine ⟨⟨fun h => ?_, fun h' => (down h').1⟩, fun _ h' => (down h').2⟩
  obtain ⟨h', -⟩ := exists_torsion_baseChange_eq_div (C := C) (RingHom.id F) ι ι.injective
    (hid.symm ▸ h)
  exact h'

end BasedChainComplex

/-- For a reduced Noetherian ring of fractions, a family of field values that commutes with
extensions of fields is the family of images of one element. -/
theorem exists_forall_field_eq {A : Type} [CommRing A] [IsNoetherianRing A] [IsReduced A]
    (t : ∀ (F : Type) [Field F], (A →+* F) → F)
    (ht : ∀ (F F' : Type) [Field F] [Field F'] (φ : A →+* F) (ι : F →+* F'),
      t F' (ι.comp φ) = ι (t F φ)) :
    ∃ τ : FractionRing A, ∀ (F : Type) [Field F] (ψ : FractionRing A →+* F),
      ψ τ = t F (ψ.comp (algebraMap A (FractionRing A))) := by
  let Q := FractionRing A
  have : IsReduced Q := inferInstanceAs (IsReduced (Localization _))
  have : IsNoetherianRing Q := IsLocalization.isNoetherianRing A⁰ Q inferInstance
  -- a maximal ideal consists of zero divisors, so prime avoidance makes it a minimal prime
  have hmax : ∀ M : Ideal Q, M.IsMaximal → M ∈ minimalPrimes Q := fun M hM => by
    have hsub : (M : Set Q) ⊆ ⋃ p ∈ (⊥ : Ideal Q).minimalPrimes, (p : Set Q) := fun x hx => by
      rw [Ideal.iUnion_minimalPrimes]
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj A⁰ x
      have ha : a ∉ A⁰ := fun ha => hM.ne_top (Ideal.eq_top_of_isUnit_mem M hx
        (isUnit_of_mul_isUnit_left (hs ▸ IsLocalization.map_units Q ⟨a, ha⟩)))
      simp only [mem_nonZeroDivisors_iff_right, not_forall] at ha
      obtain ⟨y, hya, hy⟩ := ha
      have hrad : (⊥ : Ideal Q).radical = ⊥ := nilradical_eq_zero Q
      refine ⟨algebraMap A Q y, ?_, ?_⟩ <;> rw [hrad, Ideal.mem_bot]
      · exact (map_ne_zero_iff _ (IsFractionRing.injective A Q)).mpr hy
      · refine (IsLocalization.map_units Q s).mul_right_cancel ?_
        rw [zero_mul, mul_right_comm, hs, ← map_mul, mul_comm a, hya, map_zero]
    obtain ⟨p, hp, hMp⟩ := (Ideal.subset_union_prime_finite
      (Ideal.finite_minimalPrimes_of_isNoetherianRing Q ⊥) ⊥ ⊥
      (fun p hp _ _ => hp.1.1)).mp hsub
    exact (hM.eq_of_le hp.1.1.ne_top hMp) ▸ hp
  have : Ring.KrullDimLE 0 Q := .mk₀ fun P hP => by
    obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hP.ne_top
    exact le_antisymm hPM ((hmax M hM).2 ⟨hP, bot_le⟩ hPM) ▸ hM
  have : IsArtinianRing Q := isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
  let : ∀ m : MaximalSpectrum Q, Field (Q ⧸ m.asIdeal) := fun m => Ideal.Quotient.field _
  refine ⟨(IsArtinianRing.equivPi Q).symm fun m =>
    t _ ((Ideal.Quotient.mk m.asIdeal).comp (algebraMap A Q)), fun F _ ψ => ?_⟩
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  set m : MaximalSpectrum Q := ⟨RingHom.ker ψ, inferInstance⟩
  let ι : Q ⧸ m.asIdeal →+* F := Ideal.Quotient.lift m.asIdeal ψ fun _ h => h
  have hι : ι.comp (Ideal.Quotient.mk m.asIdeal) = ψ := Ideal.Quotient.lift_comp_mk _ _ _
  conv_rhs => rw [← hι, RingHom.comp_assoc, ht]
  conv_lhs => rw [← hι, RingHom.comp_apply, ← IsArtinianRing.equivPi_apply]
  rw [AlgEquiv.apply_symm_apply]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [RelCWComplex.Finite (Set.univ : Set X)] {x : X}

/-- A finite connected CW complex has a torsion for each Euler structure, homology orientation
and homomorphism to a field. -/
theorem exists_isTuraevTorsion [ConnectedSpace X] {F : Type*} [Field F]
    (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) : ∃ t, IsTuraevTorsion φ e ω t := by
  have := locallyPathConnectedSpace_of_finite X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨P⟩ := MaximalAbelianCover.nonempty x
  obtain ⟨x₀, hx₀⟩ := P.isQuotientCoveringMap.surjective x
  obtain ⟨s, hs⟩ := EulerStructure.exists_spider x e
  obtain ⟨K, hK⟩ := CellularChainComplex.exists_center_eq P fun i a =>
    P.isQuotientCoveringMap.isCoveringMap.monodromy (s.arc ⟨i, a⟩) ⟨x₀, hx₀⟩
  by_cases hac : (K.complex.baseChange φ).IsAcyclic
  · obtain ⟨hb, hp⟩ := K.exists_isPositiveBasis ω
    exact ⟨_, P, ⟨x₀, hx₀⟩, s, K, hs, hK, Or.inr ⟨hac, hb, hp, rfl⟩⟩
  · exact ⟨0, P, ⟨x₀, hx₀⟩, s, K, hs, hK, Or.inl ⟨hac, rfl⟩⟩

/-- The torsion commutes with homomorphisms of fields. -/
theorem IsTuraevTorsion.comp [ConnectedSpace X] {F F' : Type*} [Field F] [Field F']
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsTuraevTorsion φ e ω t) (ι : F →+* F') : IsTuraevTorsion (ι.comp φ) e ω (ι t) := by
  obtain ⟨P, x₀, s, K, hs, hK, h⟩ := h
  have hC : (K.complex.baseChange φ).baseChange ι = K.complex.baseChange (ι.comp φ) := by
    simp [BasedChainComplex.baseChange, Matrix.map_map]
  have key := (K.complex.baseChange φ).isAcyclic_baseChange_field ι
  rw [hC] at key
  refine ⟨P, x₀, s, K, hs, hK, ?_⟩
  rcases h with ⟨hn, rfl⟩ | ⟨hac, hb, hp, rfl⟩
  · exact Or.inl ⟨fun h' => hn (key.1.mpr h'), map_zero ι⟩
  · exact Or.inr ⟨key.1.mp hac, hb, hp, by rw [map_mul, map_intCast, key.2 hac]⟩

/-- A finite connected CW complex has a maximal abelian torsion for each Euler structure and
homology orientation. -/
theorem exists_isMaximalAbelianTorsion [ConnectedSpace X] (x : X) (e : EulerStructure X)
    (ω : HomologyOrientation X) :
    ∃ τ : FractionRing (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))),
      IsMaximalAbelianTorsion e ω τ := by
  have := locallyPathConnectedSpace_of_finite X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := fundamentalGroup_fg_of_finite_cwComplex X x
  have : Group.FG (Abelianization (FundamentalGroup X x)) :=
    Group.fg_of_surjective (f := Abelianization.of) Quot.mk_surjective
  let A := MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))
  have : Monoid.FG (Abelianization (FundamentalGroup X x)) :=
    Group.fg_iff_monoid_fg.mp inferInstance
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  have : IsReduced A := isReduced_monoidAlgebra_int
  choose t ht using fun (F : Type) [Field F] (φ : A →+* F) => exists_isTuraevTorsion φ e ω
  obtain ⟨τ, hτ⟩ := exists_forall_field_eq t fun F F' _ _ φ ι =>
    (ht F' (ι.comp φ)).unique ((ht F φ).comp ι)
  exact ⟨τ, fun F _ ψ => by
    show IsTuraevTorsion _ _ _ _
    rw [hτ]
    exact ht F _⟩

end Canon

end
