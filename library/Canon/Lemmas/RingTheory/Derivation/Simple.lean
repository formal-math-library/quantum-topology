/-
Derivations without stable ideals.
-/
import Canon.Lemmas.RingTheory.Derivation.Euler
import Canon.Lemmas.Unicity.Density
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Simple derivations

A derivation of an algebra over a field is simple if its constants are the scalars and it has no
stable ideals besides the two trivial ones. The field of an étale coordinate of an affine curve is
simple. A submodule of a free module that is stable under a simple derivation of the coordinates is
zero if it contains no constants.

* `Derivation.IsSimple`, `Derivation.isSimple_of_etale`
* `Derivation.IsSimple.eq_bot`
-/

open Polynomial

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

namespace Derivation

/-- A derivation is simple if its constants are the scalars and it has no stable ideals besides the
two trivial ones. -/
structure IsSimple (D : Derivation k A A) : Prop where
  eq_top : ∀ I : Ideal A, (∀ a ∈ I, D a ∈ I) → I ≠ ⊥ → I = ⊤
  mem_range : ∀ a, D a = 0 → a ∈ Set.range (algebraMap k A)

variable {D : Derivation k A A}

/-- **A stable submodule without constants is zero.** -/
theorem IsSimple.eq_bot {ι : Type*} (h : D.IsSimple) {N : Submodule A (ι →₀ A)}
    (hN : ∀ x ∈ N, x.mapRange D (map_zero D) ∈ N)
    (h₀ : ∀ c : ι →₀ k, c.mapRange (algebraMap k A) (map_zero _) ∈ N → c = 0) : N = ⊥ := by
  classical
  by_contra hN'
  obtain ⟨x₀, hx₀, hx₀'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN'
  obtain ⟨x, ⟨hx, hx'⟩, hmin⟩ := WellFounded.has_min
    (measure fun x : ι →₀ A ↦ x.support.card).wf {x | x ∈ N ∧ x ≠ 0} ⟨x₀, hx₀, hx₀'⟩
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hx'
  let I : Ideal A := (N ⊓ Finsupp.supported A A x.support).map (Finsupp.lapply i)
  have hI : I = ⊤ := h.eq_top I (by
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    refine ⟨y.mapRange D (map_zero D), ⟨hN y hy, ?_⟩, rfl⟩
    exact (Finset.coe_subset.2 Finsupp.support_mapRange).trans hy') fun e ↦
    Finsupp.mem_support_iff.1 hi ((Submodule.mem_bot A).1
      (e ▸ ⟨x, ⟨hx, (Finsupp.mem_supported A x).2 subset_rfl⟩, rfl⟩))
  obtain ⟨y, ⟨hy, hy'⟩, hyi⟩ : (1 : A) ∈ I := hI ▸ Submodule.mem_top
  have hyi : y i = 1 := hyi
  have hz : y.mapRange D (map_zero D) = 0 := by
    by_contra hne
    refine hmin _ ⟨hN y hy, hne⟩ (Finset.card_lt_card
      ⟨Finsupp.support_mapRange.trans hy', fun hs ↦ ?_⟩)
    have := Finsupp.mem_support_iff.1 (hs hi)
    simp [hyi] at this
  choose c hc using fun j ↦ h.mem_range (y j) (by simpa using DFunLike.congr_fun hz j)
  have : Nontrivial A := ⟨x i, 0, Finsupp.mem_support_iff.1 hi⟩
  have hinj := (injective_iff_map_eq_zero _).1 (algebraMap k A).injective
  let c' : ι →₀ k := .onFinset y.support c fun j hj ↦ Finsupp.mem_support_iff.2 fun h ↦
    hj (hinj _ ((hc j).trans h))
  have hc' : c'.mapRange (algebraMap k A) (map_zero _) = y := Finsupp.ext hc
  have := h₀ c' (hc'.symm ▸ hy)
  rw [← hc', this] at hyi
  simp at hyi

/-- **The field of an étale coordinate is simple.** -/
theorem isSimple_of_etale [CharZero k] [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    {φ : k[X] →ₐ[k] A} (hφ : φ.toRingHom.Etale) (h : D (φ X) = 1) : D.IsSimple := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have key (w : A →ₐ[k] k) {a : A} (I : Ideal A) (hI : ∀ a ∈ I, D a ∈ I)
      (hw : I ≤ RingHom.ker w) (ha : a ∈ I) : a = 0 := by
    have hn (n : ℕ) : I ≤ RingHom.ker w ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rcases n with _ | n
        · simpa using hw
        intro b hb
        have h₁ := (isEulerAt_of_etale hφ h w).nsmul_sub_mem (n + 1) (ih hb)
        have h₂ : (φ X - algebraMap k A (w (φ X))) * D b ∈ RingHom.ker w ^ (n + 1 + 1) := by
          rw [pow_succ']
          exact Ideal.mul_mem_mul (isEulerAt_of_etale hφ h w).mem (ih (hI b hb))
        have h₃ := add_mem h₁ h₂
        rw [sub_add_cancel] at h₃
        have h₄ := (RingHom.ker w ^ (n + 1 + 1)).mul_mem_left
          (algebraMap k A ((n + 1 : ℕ) : k)⁻¹) h₃
        rwa [nsmul_eq_mul, ← _root_.map_natCast (algebraMap k A), ← mul_assoc, ← _root_.map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero), _root_.map_one, one_mul] at h₄
    have := Ideal.iInf_pow_eq_bot_of_isDomain (RingHom.ker w) (RingHom.ker_ne_top w)
    exact (Submodule.mem_bot A).1 (this ▸ (Submodule.mem_iInf _).2 fun n ↦ hn n ha)
  have hex (I : Ideal A) (hI : I ≠ ⊤) : ∃ w : A →ₐ[k] k, I ≤ RingHom.ker w := by
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨w, hw⟩ := Unicity.exists_algHom_ker_eq (k := k) m
    exact ⟨w, hw ▸ hIm⟩
  refine ⟨fun I hI h' ↦ ?_, fun a ha ↦ ?_⟩
  · by_contra hne
    obtain ⟨w, hw⟩ := hex I hne
    exact h' ((Submodule.eq_bot_iff I).2 fun a ↦ key w I hI hw)
  · obtain ⟨w, -⟩ := hex ⊥ bot_ne_top
    refine ⟨w a, (sub_eq_zero.1 (key w (Ideal.span {a - algebraMap k A (w a)}) (fun b hb ↦ ?_)
      ((Ideal.span_singleton_le_iff_mem _).2 (by simp [RingHom.mem_ker]))
      (Ideal.mem_span_singleton_self _))).symm⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [leibniz, map_sub, ha, map_algebraMap, sub_zero, smul_zero, zero_add, smul_eq_mul, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end Derivation
