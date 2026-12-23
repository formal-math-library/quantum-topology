import Canon.Other.Proofs.CharacterVariety.NonabelianPart
import Canon.Other.Proofs.Lemmas.CharacterVariety.EqualCharacters
import Canon.Other.Proofs.Lemmas.CharacterVariety.SharedEigenvector
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# The irreducible characters of a group with two components

Where the characters of the abelian representations make one of two components of the character
variety, the characters of the irreducible representations lie on the other. So a regular
function that vanishes at those with the trace of an element off a finite set vanishes at all.

## Main results

* `Canon.CharacterVariety.IsIrreducible.character_ne_of_commute`
* `Canon.CharacterVariety.apply_character_eq_zero_of_trace_notMem`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G : Type*} [Group G]

/-- No commutative representation has the character of an irreducible one. -/
theorem IsIrreducible.character_ne_of_commute {σ ρ : G →* SL(2, ℂ)} (hσ : IsIrreducible σ)
    (hρ : ∀ g h, ρ g * ρ h = ρ h * ρ g) : character ρ ≠ character σ := fun he => by
  obtain ⟨P, hP⟩ := exists_conj_eq_of_character_eq (ρ := ρ) (ρ' := σ) (congrFun he)
    (span_range_eq_top_of_isIrreducible hσ)
  have hcomm : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ, M * N = N * M := fun M N => by
    have hmem : ∀ M, M ∈ Submodule.span ℂ (Set.range fun g => (σ g).1) := fun M => by
      rw [span_range_eq_top_of_isIrreducible hσ]
      trivial
    refine Submodule.span_induction₂ (p := fun M N _ _ => M * N = N * M) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (hmem M) (hmem N)
    · rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      simp only [← SpecialLinearGroup.coe_mul, ← hP, ← map_mul, MonoidHom.comp_apply, hρ g h]
    · simp
    · simp
    · intro x y z _ _ _ hx hy; rw [add_mul, mul_add, hx, hy]
    · intro x y z _ _ _ hx hy; rw [add_mul, mul_add, hx, hy]
    · intro r x y _ _ hx; rw [smul_mul_assoc, mul_smul_comm, hx]
    · intro r x y _ _ hx; rw [smul_mul_assoc, mul_smul_comm, hx]
  simpa [mul_apply, Fin.sum_univ_two] using
    congrFun (congrFun (hcomm !![0, 1; 0, 0] !![0, 0; 1, 0]) 0) 0

/-- In a character variety of two components, one of them abelian, a regular function that
vanishes at the irreducible characters with the trace of `μ` off a finite set vanishes at all
irreducible characters, if that trace takes infinitely many values on them. -/
theorem apply_character_eq_zero_of_trace_notMem (hG : HasAbelianAndNonabelianComponent G) {μ : G}
    {S : Finset ℂ}
    (hinf : ∀ T : Finset ℂ, ∃ σ : G →* SL(2, ℂ), IsIrreducible σ ∧ character σ μ ∉ T)
    {f : coordinateRing G}
    (hf : ∀ σ : G →* SL(2, ℂ), IsIrreducible σ → character σ μ ∉ S →
      f.1 ⟨character σ, σ, rfl⟩ = 0)
    {σ : G →* SL(2, ℂ)} (hσ : IsIrreducible σ) : f.1 ⟨character σ, σ, rfl⟩ = 0 := by
  classical
  obtain ⟨P, Q, hPQ, hP, χ₀, hQ₀, hχ₀⟩ := hG
  have hmin : ∀ I ∈ ({P, Q} : Set (Ideal (coordinateRing G))), I ∈ minimalPrimes _ := fun I hI => by
    rw [← hPQ] at hI
    exact hI
  have hQp : Q.IsPrime := (hmin Q (by simp)).1.1
  have : IsReduced (coordinateRing G) :=
    isReduced_of_injective (coordinateRing G).val Subtype.val_injective
  have hmeet : P ⊓ Q = ⊥ := by
    rw [← sInf_pair, ← hPQ]
    exact Ideal.sInf_minimalPrimes.trans (nilradical_eq_zero _)
  -- every non-abelian character lies on `Q`
  have hon : ∀ (ρ : G →* SL(2, ℂ)), IsIrreducible ρ → ∀ g ∈ Q, g.1 ⟨character ρ, ρ, rfl⟩ = 0 :=
      fun ρ hρ g hg => by
    obtain ⟨a, haP, ha⟩ : ∃ a ∈ P, a.1 ⟨character ρ, ρ, rfl⟩ ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨τ, hτ, he⟩ := (hP _).1 h
      exact hρ.character_ne_of_commute hτ he
    have h0 : a * g = 0 := by
      rw [← Ideal.mem_bot, ← hmeet]
      exact ⟨P.mul_mem_right g haP, Q.mul_mem_left a hg⟩
    exact (mul_eq_zero.1 (congrArg (fun z : coordinateRing G => z.1 ⟨character ρ, ρ, rfl⟩) h0))
      |>.resolve_left ha
  obtain ⟨a, haP, haQ⟩ : ∃ a ∈ P, a ∉ Q := by
    by_contra h
    push Not at h
    exact hχ₀ ((hP χ₀).1 fun g hg => hQ₀ g (h g hg))
  let x : coordinateRing G := ⟨traceFunction G μ, Algebra.subset_adjoin ⟨μ, rfl⟩⟩
  set w := ∏ s ∈ S, (x - algebraMap ℂ (coordinateRing G) s)
  have hzero : f * w * a = 0 := Subtype.ext (funext fun ⟨_, ρ, rfl⟩ => by
    show f.1 _ * w.1 _ * a.1 _ = 0
    by_cases hρ : IsReducible ρ
    · obtain ⟨v, hv, hvg⟩ := hρ
      obtain ⟨τ, hτ, he⟩ := exists_commute_of_common_eigenvector hv hvg
      rw [(hP _).2 ⟨τ, hτ, he⟩ a haP, mul_zero]
    · by_cases hS : character ρ μ ∈ S
      · have hw : w.1 ⟨character ρ, ρ, rfl⟩ = 0 := by
          simp only [w, SubmonoidClass.coe_finsetProd,
            Finset.prod_apply]
          exact Finset.prod_eq_zero hS (by simp [x, traceFunction])
        rw [hw, mul_zero, zero_mul]
      · rw [hf ρ hρ hS, zero_mul, zero_mul])
  have hfw : f * w ∈ Q := (hQp.mem_or_mem (hzero ▸ Q.zero_mem)).resolve_right haQ
  refine hon σ hσ f ((hQp.mem_or_mem hfw).resolve_right fun hw => ?_)
  obtain ⟨s, -, hs⟩ := (hQp.prod_mem_iff).1 hw
  obtain ⟨ρ, hρ, hρs⟩ := hinf {s}
  have := hon ρ hρ _ hs
  simp [x, traceFunction, sub_eq_zero] at this
  simp [this] at hρs

end Canon.CharacterVariety

end
