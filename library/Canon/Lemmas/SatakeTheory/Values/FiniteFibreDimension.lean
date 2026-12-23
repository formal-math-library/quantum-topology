import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The dimension under maps with finitely many rational points in each fibre

Over an algebraically closed field a map of affine varieties with finitely many rational points
over each rational point does not raise the dimension, also on closed subvarieties.

## Main results

* `SatakeTheory.ringKrullDim_le_of_finite_rationalFibres`;
* `SatakeTheory.ringKrullDim_quotient_le_of_finite_rationalFibres`: on closed subvarieties.
-/

universe u

open DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Type u} [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (f : B →ₐ[k] A)
  (h : ∀ g : B →ₐ[k] k, Finite {x : A →ₐ[k] k // x.comp f = g})

include h

/-- **Maps with finite rational fibres do not raise the dimension.** -/
theorem ringKrullDim_le_of_finite_rationalFibres : ringKrullDim A ≤ ringKrullDim B := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro M hM
  obtain ⟨x, rfl⟩ := exists_algHom_ker_eq (k := k) M
  let m : Ideal B := RingHom.ker (x.comp f)
  have hm : m.IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, hs, hcard⟩ := m.exists_finset_card_eq_height_of_isNoetherianRing
  have hmin : RingHom.ker x ∈ (Ideal.span ((s.image f : Finset A) : Set A)).minimalPrimes := by
    refine ⟨⟨hM.isPrime, Ideal.span_le.2 fun z hz => ?_⟩, fun P ⟨hP, hsP⟩ hPM => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact hs.1.2 (Ideal.subset_span hb)
    have hmP : m ≤ P.comap f := hs.2 ⟨hP.comap f, Ideal.span_le.2 fun b hb =>
      hsP (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem f hb)))⟩
      fun b hb => hPM hb
    have := h (x.comp f)
    have : Finite ((A ⧸ P) →ₐ[k] k) := Finite.of_injective
      (β := {y : A →ₐ[k] k // y.comp f = x.comp f})
      (fun y => ⟨y.comp (Ideal.Quotient.mkₐ k P), AlgHom.ext fun b => by
        have hb : f (b - algebraMap k B (x (f b))) ∈ P :=
          hmP (show b - algebraMap k B (x (f b)) ∈ m by simp [m, RingHom.mem_ker])
        have h0 := congrArg y (Ideal.Quotient.eq_zero_iff_mem.2 hb)
        simpa [sub_eq_zero] using h0⟩)
      fun y y' hy => Ideal.Quotient.algHom_ext k (congrArg Subtype.val hy)
    have : Algebra.FiniteType k (A ⧸ P) :=
      (inferInstance : Algebra.FiniteType k A).of_surjective (Ideal.Quotient.mkₐ k P)
        (Ideal.Quotient.mkₐ_surjective k P)
    have : Ring.KrullDimLE 0 (A ⧸ P) :=
      Ring.krullDimLE_iff.2 (ringKrullDim_eq_zero_of_finite (k := k)).le
    exact ((Ideal.Quotient.maximal_of_isField P Ring.KrullDimLE.isField_of_isDomain).eq_of_le
      hM.ne_top hPM).ge
  calc ((RingHom.ker x).height : WithBot ℕ∞) ≤ ((s.image f).card : ℕ∞) := by
        exact_mod_cast Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    _ ≤ (s.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
    _ = m.height := by rw [hcard]
    _ ≤ ringKrullDim B := Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top

/-- **Maps with finite rational fibres do not raise the dimension of closed subvarieties.** -/
theorem ringKrullDim_quotient_le_of_finite_rationalFibres (Q : Ideal A) :
    ringKrullDim (A ⧸ Q) ≤ ringKrullDim (B ⧸ Q.comap f) := by
  have hA : Algebra.FiniteType k (A ⧸ Q) :=
    (inferInstance : Algebra.FiniteType k A).of_surjective (Ideal.Quotient.mkₐ k Q)
      (Ideal.Quotient.mkₐ_surjective k Q)
  have hB : Algebra.FiniteType k (B ⧸ Q.comap f) :=
    (inferInstance : Algebra.FiniteType k B).of_surjective (Ideal.Quotient.mkₐ k _)
      (Ideal.Quotient.mkₐ_surjective k _)
  refine ringKrullDim_le_of_finite_rationalFibres (Ideal.quotientMapₐ Q f le_rfl) fun g => ?_
  have := h (g.comp (Ideal.Quotient.mkₐ k _))
  refine Finite.of_injective
    (β := {x : A →ₐ[k] k // x.comp f = g.comp (Ideal.Quotient.mkₐ k (Q.comap f))})
    (fun x => ⟨x.1.comp (Ideal.Quotient.mkₐ k Q), AlgHom.ext fun b =>
      AlgHom.congr_fun x.2 (Ideal.Quotient.mk _ b)⟩)
    fun x y hxy => Subtype.ext (Ideal.Quotient.algHom_ext k (congrArg Subtype.val hxy))

end SatakeTheory
