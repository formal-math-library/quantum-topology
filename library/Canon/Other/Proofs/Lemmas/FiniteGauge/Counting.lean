import Canon.Other.Proofs.Lemmas.FiniteGauge.Finiteness
import Canon.Other.Proofs.Lemmas.FiniteGauge.Mass
import Canon.Other.Proofs.TQFT.FiniteGauge.PartitionFunction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Counting bundles and conjugation orbits

Isomorphism classes of bundles correspond to conjugation orbits of homomorphisms of `π₁`, and the
orbit–stabiliser theorem turns the sum of `1/#C_β` over orbits into `#Hom/#G`.
-/

universe u v

open MulOpposite

namespace Canon.FiniteGauge

variable {A : Type v} [Group A] {G : Type u} [Group G]

/-- The conjugate of a homomorphism. -/
def conjHom (g : G) (β : A →* G) : A →* G :=
  (MulAut.conj g).toMonoidHom.comp β

theorem isConjHom_conjHom (g : G) (β : A →* G) : IsConjHom β (conjHom g β) :=
  ⟨g, fun _ ↦ rfl⟩

/-- An orbit times its stabiliser has as many elements as the group. -/
theorem card_orbit_mul_card_imageCentralizer (β : A →* G) :
    Nat.card {β' : A →* G // homConjClass β' = homConjClass β} * Nat.card (imageCentralizer β) =
      Nat.card G := by
  have key : ∀ g g' : G, conjHom g β = conjHom g' β ↔ g⁻¹ * g' ∈ imageCentralizer β := fun g g' ↦ by
    rw [mem_imageCentralizer_iff, DFunLike.ext_iff]
    refine forall_congr' fun a ↦ ?_
    change g * β a * g⁻¹ = g' * β a * g'⁻¹ ↔ g⁻¹ * g' * β a * (g⁻¹ * g')⁻¹ = β a
    constructor <;> intro h
    · calc g⁻¹ * g' * β a * (g⁻¹ * g')⁻¹ = g⁻¹ * (g' * β a * g'⁻¹) * g := by group
        _ = β a := by rw [← h]; group
    · calc g * β a * g⁻¹ = g * (g⁻¹ * g' * β a * (g⁻¹ * g')⁻¹) * g⁻¹ := by rw [h]
        _ = g' * β a * g'⁻¹ := by group
  let f : G ⧸ imageCentralizer β → {β' : A →* G // homConjClass β' = homConjClass β} :=
    Quotient.lift (fun g ↦ ⟨conjHom g β,
      (homConjClass_eq_iff.mpr (isConjHom_conjHom g β)).symm⟩)
      fun g g' h ↦ Subtype.ext ((key g g').mpr (QuotientGroup.leftRel_apply.mp h))
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · refine Quotient.ind₂ fun g g' h ↦ ?_
      exact Quotient.sound
        (QuotientGroup.leftRel_apply.mpr ((key g g').mp (congrArg Subtype.val h)))
    · rintro ⟨β', h⟩
      obtain ⟨g, hg⟩ := homConjClass_eq_iff.mp h.symm
      exact ⟨QuotientGroup.mk g, Subtype.ext (MonoidHom.ext fun a ↦ (hg a).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

/-- The orbit-counting identity behind the homomorphism count. -/
theorem finsum_inv_card_imageCentralizer [Finite G] [Finite (A →* G)]
    (rep : HomConjClasses A G → (A →* G)) (hrep : ∀ c, homConjClass (rep c) = c) :
    ∑ᶠ c, ((Nat.card (imageCentralizer (rep c)) : ℚ))⁻¹ =
      (Nat.card G : ℚ)⁻¹ * (Nat.card (A →* G) : ℚ) := by
  have : Finite (HomConjClasses A G) := Finite.of_surjective homConjClass exists_homConjClass_eq
  cases nonempty_fintype (HomConjClasses A G)
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (homConjClass (A := A) (G := G))), Nat.card_sigma,
    Nat.cast_sum, Finset.mul_sum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h := card_orbit_mul_card_imageCentralizer (rep c)
  rw [hrep c] at h
  have hC : (Nat.card (imageCentralizer (rep c)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp
  exact_mod_cast h.symm.trans (mul_comm _ _)

variable {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Isomorphism classes of bundles correspond to conjugation orbits of homomorphisms. -/
theorem exists_equiv_homConjClasses (hU : ∀ y : X, ∃ U, IsOpen U ∧ y ∈ U ∧ IsSimplyConnected U)
    (x : X) :
    ∃ Φ : IsoClasses G X ≃ HomConjClasses (FundamentalGroup X x) G,
      ∀ (P : PrincipalBundle G X) (e : P.proj ⁻¹' {x}),
        Φ P.isoClass = homConjClass (P.monodromyHom e) := by
  let f : IsoClasses G X → HomConjClasses (FundamentalGroup X x) G :=
    Quot.lift (fun P ↦ homConjClass (P.monodromyHom (P.exists_mem_fiber x).some))
      fun P Q h ↦ homConjClass_eq_iff.mpr ((PrincipalBundle.nonempty_iso_iff _ _).mp h)
  have hf : ∀ (P : PrincipalBundle G X) (e : P.proj ⁻¹' {x}),
      f P.isoClass = homConjClass (P.monodromyHom e) := fun P e ↦
    homConjClass_eq_iff.mpr (PrincipalBundle.isConjHom_monodromyHom _ e)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro a b
    refine Quot.induction_on₂ a b fun P Q h ↦ ?_
    exact Quot.sound ((PrincipalBundle.nonempty_iso_iff _ _).mpr (homConjClass_eq_iff.mp h))
  · refine Quot.ind fun β ↦ ?_
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    choose U hUo hyU hUs using hU
    obtain ⟨P, e, he⟩ := exists_monodromyHom_eq β ⟨U, hUo, hyU, hUs⟩
    exact ⟨P.isoClass, (hf P e).trans (congrArg homConjClass he)⟩

/-- The partition function is the sum over orbits of the inverse orders of centralisers. -/
theorem partitionFunction_eq_finsum
    (hU : ∀ y : X, ∃ U, IsOpen U ∧ y ∈ U ∧ IsSimplyConnected U) (x : X)
    (rep : HomConjClasses (FundamentalGroup X x) G → (FundamentalGroup X x →* G))
    (hrep : ∀ c, homConjClass (rep c) = c) :
    partitionFunction G X = ∑ᶠ c, ((Nat.card (imageCentralizer (rep c)) : ℚ))⁻¹ := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_homConjClasses (G := G) hU x
  refine finsum_eq_of_bijective Φ Φ.bijective fun c ↦ ?_
  induction c using Quot.ind with | _ P => ?_
  obtain ⟨e⟩ := P.exists_mem_fiber x
  obtain ⟨g, hg⟩ := homConjClass_eq_iff.mp ((hrep (Φ P.isoClass)).trans (hΦ P e))
  have hconj : P.monodromyHom (P.fiberSMul (op g) e) = rep (Φ P.isoClass) :=
    MonoidHom.ext fun a ↦ by simp [PrincipalBundle.monodromyHom_fiberSMul, hg, mul_assoc]
  change (P.isoClass).mass = _
  rw [mass_isoClass, PrincipalBundle.card_aut (P.fiberSMul (op g) e), hconj]
  rfl

end Canon.FiniteGauge
