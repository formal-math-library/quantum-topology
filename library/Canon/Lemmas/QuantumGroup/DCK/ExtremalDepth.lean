/-
Depths of the extremal vectors of a graded simple module with small defect.
-/
import Canon.Lemmas.QuantumGroup.DCK.ExtremalVector
import Canon.Lemmas.QuantumGroup.DCK.ReflectedDefect

/-!
# Depths of extremal vectors

Let the torus part act on a highest weight vector of a graded simple module by a character `χ` with
small defect.  For every element `y` of the root lattice the module has a vector whose depth has
almost the smallest form with `y` that a sum `∑ n_β β` over the positive roots can have with
`0 ≤ n_β < l`.  The difference is known if `y` is an integral root of `χ`, or orthogonal to all of
them.

## Main results

* `QuantumGroup.Uq.IsHighest.exists_depth`
-/

noncomputable section

open Finsupp Multiplicative

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] {C : CartanDatum I}
  {ζ : kˣ} {l : ℕ} {L : Type*} [AddCommGroup L] [Module k L]

/-- **The depth of an extremal vector**: twice its form with `y` is the least possible value of such
a form, up to the difference of two values of the defect. -/
theorem IsHighest.exists_depth (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (hl : 1 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) {u : List I}
    (hu : C.IsLongestWord u) {P : (I →₀ ℤ) → Submodule k L} {y₀ : I →₀ ℤ} (y : I →₀ ℤ)
    {ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L} {w : (I →₀ ℤ) →+ (I →₀ ℤ)}
    (hw : Function.Injective w) (hwy : ∀ x, C.latticeForm (w x) y₀ = C.latticeForm x y)
    (hP : IsDepthGrading ρ P w) (hs : IsGradedSimple ρ P) {γ : I →₀ ℤ} {v : L}
    (ψ : Multiplicative (I →₀ ℤ) →* kˣ) (h : IsHighest ρ P γ v fun μ => ψ (ofAdd μ))
    {A : (I →₀ ℤ) →+ ℚ} (hA : IsSmallDefect C ζ l (fun μ => (ψ (ofAdd μ) : k)) A) :
    ∃ (γ' : I →₀ ℤ) (t : ℚ), P γ' ≠ ⊥ ∧
      2 * (C.latticeForm (γ' - γ) y₀ : ℚ) = 2 * (l - 1) * C.negativeSum u y + A y - t ∧
      (IsIntegralRoot C l (fun μ => (ψ (ofAdd μ) : k)) y → |t| ≤ C.latticeForm y y) ∧
      ((∀ β, IsIntegralRoot C l (fun μ => (ψ (ofAdd μ) : k)) β → C.latticeForm β y = 0) →
        t = A y) := by
  induction hN : (-C.negativeSum u y).toNat using Nat.strong_induction_on
    generalizing y ρ w γ v ψ A with
  | _ N ih =>
  by_cases hy : ∀ i, 0 ≤ C.latticeForm (single i 1) y
  · refine ⟨γ, A y, fun h0 => h.ne_zero ((Submodule.mem_bot k).1 (h0 ▸ h.mem)), ?_, fun hI => ?_,
      fun _ => rfl⟩
    · rw [sub_self, map_zero, AddMonoidHom.zero_apply, hu.negativeSum_eq_zero hy]
      simp
    · obtain ⟨a, ha, -, h₁, -⟩ := hA y hI
      have h0 : (0 : ℚ) ≤ C.latticeForm y y := by
        rw [← C.rootNorm_coe]
        exact_mod_cast hC.rootNorm_nonneg y
      rw [h₁, abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left h0 (by exact_mod_cast ha)
  · push Not at hy
    obtain ⟨i, hi⟩ := hy
    obtain ⟨n, hn, hχ, hχ', hint, A', hA', hAA'⟩ :=
      hA.exists_reflection hC hl hodd hd (IsPrimitiveRoot.coe_units_iff.1 hζ) (fun μ => rfl) i
    obtain ⟨hP', hs', h'⟩ := h.comp_braidSpec hC hg hl hodd hd hζ hw hP hs i hn hχ hχ'
    let ψ' : Multiplicative (I →₀ ℤ) →* kˣ :=
      ψ.comp (C.rootLatticeReflection i).toMultiplicative *
        (zpowersHom kˣ (ζ ^ n)).comp (C.latticeForm (single i 1)).toMultiplicative
    have hψ' (μ : I →₀ ℤ) : (ψ' (ofAdd μ) : k) =
        reflectedCharacter C ζ (fun μ => (ψ (ofAdd μ) : k)) i n μ := by
      rw [reflectedCharacter, zpow_mul, zpow_natCast]
      rfl
    have hψ'' : reflectedCharacter C ζ (fun μ => (ψ (ofAdd μ) : k)) i n =
        fun μ => (ψ' (ofAdd μ) : k) := funext fun μ => (hψ' μ).symm
    have hneg := hu.negativeSum_rootLatticeReflection i y
    have hneg' := CartanDatum.negativeSum_nonpos (C := C) u (C.rootLatticeReflection i y)
    have hrr := C.rootLatticeReflection_rootLatticeReflection i
    have hrf (μ ν) : C.latticeForm μ (C.rootLatticeReflection i ν) =
        C.latticeForm (C.rootLatticeReflection i μ) ν := by
      rw [← C.latticeForm_rootLatticeReflection i, hrr]
    have hI' (β : I →₀ ℤ) : IsIntegralRoot C l (fun μ => (ψ' (ofAdd μ) : k)) β ↔
        IsIntegralRoot C l (fun μ => (ψ (ofAdd μ) : k)) (C.rootLatticeReflection i β) := by
      rw [← hψ'']
      exact isIntegralRoot_reflectedCharacter_iff
        (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one i n
    rw [hψ''] at hA'
    change IsHighest _ _ _ _ (reflectedCharacter C ζ (fun μ => (ψ (ofAdd μ) : k)) i n) at h'
    rw [hψ''] at h'
    obtain ⟨γ', t, hγ', ht, ht₁, ht₂⟩ := ih _ (by omega) (C.rootLatticeReflection i y)
      (w := w.comp (C.rootLatticeReflection i))
      (hw.comp (Function.LeftInverse.injective hrr)) (fun x => by
        rw [hrf, ← hwy]
        rfl) hP' hs' ψ' h' hA' rfl
    refine ⟨γ', t, hγ', ?_, fun hI => ?_, fun hI => ?_⟩
    · have h₁ : C.latticeForm (γ' - γ) y₀ = C.latticeForm (γ' - (γ + n • w (single i 1))) y₀ +
          n * C.latticeForm (single i 1) y := by
        rw [← hwy]
        simp only [map_sub, map_add, map_nsmul, AddMonoidHom.sub_apply, AddMonoidHom.add_apply,
          AddMonoidHom.nsmul_apply, nsmul_eq_mul]
        ring
      have h₂ := hAA' y
      rw [h₁]
      push_cast
      rw [mul_add, ht, hneg]
      push_cast
      linear_combination h₂
    · rw [← C.latticeForm_rootLatticeReflection i]
      exact ht₁ ((hI' _).2 ((hrr y).symm ▸ hI))
    · have hn : n + 1 = l := hint.resolve_left fun h₀ => hi.ne (hI _ h₀)
      have h₂ := hAA' y
      rw [← hn] at h₂
      push_cast at h₂
      rw [ht₂ fun β hβ => (hrf β y).trans (hI _ ((hI' β).1 hβ)), ← h₂]
      ring

end Uq

end QuantumGroup

end
