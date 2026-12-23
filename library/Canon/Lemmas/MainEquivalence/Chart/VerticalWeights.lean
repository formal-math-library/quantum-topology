import Canon.Lemmas.MainEquivalence.Chart.LeadingTerm
import Canon.Lemmas.MainEquivalence.Frame.WeightProjection

/-!
# Weights of vertical derivations

Let the multiplicative group act on a torsor over its base. The vertical derivations have finitely
many weights. Those that raise the weights of functions by at least `r` are the sums of derivations
of weights at least `r`.

## Main results

* `SatakeTheory.CoarseFunctor.IsGrading.mem_iSup_weightDerivations`
* `SatakeTheory.CoarseFunctor.IsGrading.exists_eq_zero_of_mem_raising`
* `SatakeTheory.CoarseFunctor.IsGrading.exists_sub_mem_raising`: leading terms.
-/

noncomputable section

open HopfAlgebra (AffineTorsor)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {P : AffineTorsor k H B} {e η η' : Module.End k P} {m m' : ℤ}

/-- Commutators of vertical derivations. -/
theorem commutator_mem_verticalDerivations (h : η ∈ verticalDerivations P)
    (h' : η' ∈ verticalDerivations P) : η.commutator η' ∈ verticalDerivations P := by
  have := IsTorsorDerivation.lie (fun _ ↦ rfl) h h'
  rwa [LinearMap.comp_zero, sub_zero] at this

theorem mem_weightDerivations : η ∈ weightDerivations P e m ↔
    η ∈ verticalDerivations P ∧ η ∈ e.commutator.eigenspace (m : k) :=
  and_congr_right fun _ ↦ ⟨fun h ↦ Module.End.mem_eigenspace_iff.2 (LinearMap.ext h),
    fun h ↦ LinearMap.congr_fun (Module.End.mem_eigenspace_iff.1 h)⟩

/-- Commutators of derivations of two weights. -/
theorem commutator_mem_weightDerivations (h : η ∈ weightDerivations P e m)
    (h' : η' ∈ weightDerivations P e m') : η.commutator η' ∈ weightDerivations P e (m + m') := by
  refine ⟨commutator_mem_verticalDerivations h.1 h'.1, fun a ↦ ?_⟩
  have h₁ (a) : e (η a) = (m : k) • η a + η (e a) := sub_eq_iff_eq_add.1 (h.2 a)
  have h₂ (a) : e (η' a) = (m' : k) • η' a + η' (e a) := sub_eq_iff_eq_add.1 (h'.2 a)
  simp only [Module.End.commutator_apply, map_sub, h₁, h₂, map_add, map_smul, smul_sub, Int.cast_add,
    add_smul]
  abel

namespace IsGrading

variable [Algebra.FiniteType k H] (he : IsGrading P e)

include he

theorem verticalDerivations_le [CharZero k] :
    verticalDerivations P ≤ ⨆ m : ℤ, e.commutator.eigenspace (m : k) := by
  rw [← he.iSup_weightDerivations]
  exact iSup_mono fun m η hη ↦ (mem_weightDerivations.1 hη).2

variable [CharZero k]

/-- Vertical derivations have finitely many weights. -/
theorem exists_weightDerivations_eq_bot :
    ∃ N : ℤ, ∀ m, N < |m| → weightDerivations P e m = ⊥ := by
  obtain ⟨r, b, d, hd, hc⟩ := exists_adjointMatrix k H
  have h : IsTorsorDerivation (AffineTorsor.Hom.id P) 0 e := he.mem
  have : Module.Finite B (P.rows _) := P.isTorsor.finite_equivariantRows hc
  obtain ⟨N, hN⟩ := Module.End.exists_forall_eigenspace_eq_bot (B := B)
    (he.iSup_eigenspace_mapRows (fun i j ↦ HopfAlgebra.antipode k (d j i)) h)
    fun b v ↦ by simp [h.mapRows_smul]
  refine ⟨N, fun m hm ↦ (Submodule.eq_bot_iff _).2 fun η hη ↦ ?_⟩
  obtain ⟨v, hv⟩ := (adjointDerivation P hd).surjective ⟨η, hη.1⟩
  obtain rfl : (adjointDerivation P hd v).1 = η := congrArg Subtype.val hv
  have h₁ : v ∈ Module.End.eigenspace h.mapRows (m : k) := by
    refine Module.End.mem_eigenspace_iff.2 ((adjointDerivation P hd).injective (Subtype.ext ?_))
    rw [map_smul, adjointDerivation_mapRows]
    exact LinearMap.ext hη.2
  rw [hN m hm, Submodule.mem_bot] at h₁
  rw [h₁, map_zero]
  rfl

variable {r : ℤ} (hη : η ∈ verticalDerivations P)

include hη

/-- **Vertical derivations that raise the weights** are sums of those of large weights. -/
theorem mem_iSup_weightDerivations (h : η ∈ e.raising r) :
    η ∈ ⨆ m : Set.Ici r, weightDerivations P e m := by
  have h₁ : ⨆ m : Set.Ici r, e.commutator.eigenspace ((m : ℤ) : k) ⊓ verticalDerivations P ≤
      ⨆ m : Set.Ici r, weightDerivations P e m :=
    iSup_mono fun m η h ↦ mem_weightDerivations.2 ⟨h.2, h.1⟩
  exact h₁ (Module.End.mem_iSup_eigenspace_inf (fun _ ↦ commutator_mem_verticalDerivations he.mem)
    (Int.cast_injective.comp Subtype.val_injective) hη
    (Module.End.mem_eigenspaceGE_of_mem_raising he.iSup_eigenspace (he.verticalDerivations_le hη) h))

/-- **The leading term** of a vertical derivation. -/
theorem exists_sub_mem_raising (h : η ∈ e.raising r) :
    ∃ η₀ ∈ weightDerivations P e r, η - η₀ ∈ e.raising (r + 1) := by
  have h₁ : ⨆ m : Set.Ici r, weightDerivations P e m ≤
      weightDerivations P e r ⊔ e.raising (r + 1) := iSup_le fun m η h' ↦ by
    obtain hm | hm := eq_or_lt_of_le (Set.mem_Ici.1 m.2)
    · exact Submodule.mem_sup_left (hm ▸ h')
    · exact Submodule.mem_sup_right
        (Module.End.raising_anti hm (mem_raising_of_mem_weightDerivations h'))
  obtain ⟨η₀, h₀, η₁, h₁, rfl⟩ := Submodule.mem_sup.1 (h₁ (he.mem_iSup_weightDerivations hη h))
  exact ⟨η₀, h₀, by rwa [add_sub_cancel_left]⟩

omit hη

/-- Vertical derivations that raise the weights by a large integer are zero. -/
theorem exists_eq_zero_of_mem_raising :
    ∃ N, ∀ η ∈ verticalDerivations P, η ∈ e.raising N → η = 0 := by
  obtain ⟨N, hN⟩ := he.exists_weightDerivations_eq_bot
  refine ⟨N + 1, fun η hη h ↦ ?_⟩
  have := he.mem_iSup_weightDerivations hη h
  rwa [iSup_eq_bot.2 fun m ↦ hN _ (by
    have := Set.mem_Ici.1 m.2
    have := le_abs_self (m : ℤ)
    omega), Submodule.mem_bot] at this

end IsGrading

end SatakeTheory.CoarseFunctor
