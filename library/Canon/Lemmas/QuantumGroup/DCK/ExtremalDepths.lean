/-
Extremal depths of simple modules over the specialised quantum group.
-/
import Canon.Lemmas.QuantumGroup.DCK.ExtremalVector
import Canon.Lemmas.QuantumGroup.DCK.ReflectedDefect

/-!
# Extremal depths

Let `L` be a simple module of the specialised form `U_ζ` with a highest weight vector of depth `0`
on which the torus part acts by a character with small defect. The depths of its extremal vectors
in the chambers are nearly those of the Steinberg module: for each `y` there is a depth `γ` of `L`
such that `(γ, y)` is nearly `(l - 1)` times the sum of the negative numbers among the `(β, y)`.

## Main results

* `QuantumGroup.Uq.IsHighest.exists_depth_le`
-/

noncomputable section

open Finsupp

namespace QuantumGroup.Uq

variable {I : Type} {k : Type} [Field k] {C : CartanDatum I} {ζ : kˣ} {L : Type}
  [AddCommGroup L] [Module k L] {ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L}
  {P : (I →₀ ℤ) → Submodule k L} {w : (I →₀ ℤ) →+ (I →₀ ℤ)} {γ : I →₀ ℤ} {v : L}
  {χ : (I →₀ ℤ) → k} {l : ℕ} [Fintype I] [DecidableEq I]

/-- The depth of the extremal vector in the chamber of `x`, from a highest weight vector in another
chamber. -/
private theorem IsHighest.exists_depth_le_of_isSmallDefect (hC : C.IsFiniteType)
    (hg : IsGoodValue C ζ) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : ∀ x y, C.latticeForm (w x) (w y) = C.latticeForm x y)
    (hw' : Function.Injective w) (hP : IsDepthGrading ρ P w) (hs : IsGradedSimple ρ P)
    (h : IsHighest ρ P γ v χ) {A : (I →₀ ℤ) →+ ℚ} (hA : IsSmallDefect C ζ l χ A) {u : List I}
    (hu : C.IsLongestWord u) (x : I →₀ ℤ) {c : ℚ}
    (hc : (IsIntegralRoot C l χ x ∧ c = C.latticeForm x x + A x) ∨
      (∀ β, IsIntegralRoot C l χ β → C.latticeForm β x = 0) ∧ c = 0) :
    ∃ γ', P γ' ≠ ⊥ ∧
      2 * (C.latticeForm (γ' - γ) (w x) : ℚ) ≤ 2 * (l - 1) * C.negativeSum u x + c := by
  induction hm : (-C.negativeSum u x).toNat using Nat.strong_induction_on
    generalizing ρ w γ v χ A x c with
  | _ m ih =>
  subst hm
  by_cases hx : ∀ i, 0 ≤ C.latticeForm (single i 1) x
  · refine ⟨γ, fun h' => h.ne_zero ((Submodule.mem_bot k).1 (h' ▸ h.mem)), ?_⟩
    rw [sub_self, map_zero, hu.negativeSum_eq_zero hx]
    have hc₀ : 0 ≤ c := by
      obtain ⟨hx, rfl⟩ | ⟨-, rfl⟩ := hc
      · obtain ⟨a, ha, -, h₁, -⟩ := hA x hx
        have h₂ : (0 : ℚ) ≤ C.latticeForm x x := by
          exact_mod_cast C.rootNorm_coe x ▸ hC.rootNorm_nonneg x
        have h₃ : (-1 : ℚ) ≤ a := by exact_mod_cast neg_le_of_abs_le ha
        rw [h₁]
        nlinarith
      · rfl
    simpa using hc₀
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨ψ, hψ⟩ := h.exists_character hg
  obtain ⟨n, hn, h₁, h₂, h₃, A', hA', h₄⟩ := hA.exists_reflection hC hl hodd hd
    (IsPrimitiveRoot.coe_units_iff.1 hζ) hψ i
  obtain ⟨hP', hs', h'⟩ := h.comp_braidSpec hC hg hl hodd hd hζ hw' hP hs i hn h₁ h₂
  have h₅ := hu.negativeSum_rootLatticeReflection i x
  have h₆ := C.negativeSum_nonpos u (C.rootLatticeReflection i x)
  have h₇ : ∀ β, IsIntegralRoot C l (reflectedCharacter C ζ χ i n) β ↔
      IsIntegralRoot C l χ (C.rootLatticeReflection i β) := fun β =>
    isIntegralRoot_reflectedCharacter_iff (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one i n
  obtain ⟨γ', hγ', h₈⟩ := ih _ (by omega) (w := w.comp (C.rootLatticeReflection i))
    (fun x y => (hw _ _).trans (C.latticeForm_rootLatticeReflection i x y))
    (hw'.comp (Function.LeftInverse.injective (C.rootLatticeReflection_rootLatticeReflection i)))
    hP' hs' h' hA' (C.rootLatticeReflection i x)
    (c := c - 2 * (n + 1 - l) * C.latticeForm (single i 1) x) (by
      refine hc.imp (fun ⟨hx, hc⟩ => ⟨(h₇ _).2 ?_, ?_⟩) fun ⟨hx, hc⟩ => ⟨fun β hβ => ?_, ?_⟩
      · rwa [C.rootLatticeReflection_rootLatticeReflection]
      · rw [C.latticeForm_rootLatticeReflection, hc, ← h₄ x]
        ring
      · rw [← hx _ ((h₇ β).1 hβ), ← C.latticeForm_rootLatticeReflection i β,
          C.rootLatticeReflection_rootLatticeReflection]
      · have h₈ : n + 1 = l := h₃.resolve_left fun h => hi.ne (hx _ h)
        have h₉ : (n : ℚ) + 1 = l := by exact_mod_cast h₈
        rw [hc, h₉]
        ring) rfl
  refine ⟨γ', hγ', ?_⟩
  have h₉ : C.latticeForm (γ' - (γ + n • w (single i 1))) (w x) =
      C.latticeForm (γ' - γ) (w x) - n * C.latticeForm (single i 1) x := by
    rw [← sub_sub, map_sub _ (γ' - γ), AddMonoidHom.sub_apply, map_nsmul, AddMonoidHom.nsmul_apply,
      hw, nsmul_eq_mul]
  rw [AddMonoidHom.comp_apply, C.rootLatticeReflection_rootLatticeReflection, h₉, h₅] at h₈
  push_cast at h₈
  linarith

/-- **Extremal depths in every chamber.** -/
theorem IsHighest.exists_depth_le (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (hl : 1 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hP : IsDepthGrading ρ P (AddMonoidHom.id _)) (hs : IsGradedSimple ρ P)
    (h : IsHighest ρ P 0 v χ) (hχ : HasSmallDefect C ζ l χ) {u : List I} (hu : C.IsLongestWord u)
    (y : I →₀ ℤ) : ∃ γ, P γ ≠ ⊥ ∧
      (IsIntegralRoot C l χ y →
        C.latticeForm γ y ≤ (l - 1) * C.negativeSum u y + C.latticeForm y y) ∧
      ((∀ β, IsIntegralRoot C l χ β → C.latticeForm β y = 0) →
        C.latticeForm γ y ≤ (l - 1) * C.negativeSum u y) := by
  obtain ⟨A, hA⟩ := hχ
  have key {c : ℚ} (hc : (IsIntegralRoot C l χ y ∧ c = C.latticeForm y y + A y) ∨
      (∀ β, IsIntegralRoot C l χ β → C.latticeForm β y = 0) ∧ c = 0) : ∃ γ, P γ ≠ ⊥ ∧
        2 * (C.latticeForm γ y : ℚ) ≤ 2 * (l - 1) * C.negativeSum u y + c := by
    obtain ⟨γ, hγ, h₁⟩ := h.exists_depth_le_of_isSmallDefect hC hg hl hodd hd hζ
      (w := AddMonoidHom.id _) (fun _ _ => rfl) Function.injective_id hP hs hA hu y hc
    rw [sub_zero] at h₁
    exact ⟨γ, hγ, h₁⟩
  by_cases hy : IsIntegralRoot C l χ y
  · obtain ⟨γ, hγ, h₁⟩ := key (.inl ⟨hy, rfl⟩)
    obtain ⟨a, ha, -, h₂, -⟩ := hA y hy
    have h₃ : C.latticeForm γ y ≤ (l - 1) * C.negativeSum u y + C.latticeForm y y := by
      have h₄ : (0 : ℚ) ≤ C.latticeForm y y := by
        exact_mod_cast C.rootNorm_coe y ▸ hC.rootNorm_nonneg y
      have h₅ : (a : ℚ) ≤ 1 := by exact_mod_cast le_of_abs_le ha
      have h₆ : (C.latticeForm γ y : ℚ) ≤ (l - 1) * C.negativeSum u y + C.latticeForm y y := by
        rw [h₂] at h₁
        nlinarith
      exact_mod_cast h₆
    exact ⟨γ, hγ, fun _ => h₃, fun h => by rwa [h y hy, add_zero] at h₃⟩
  by_cases hy' : ∀ β, IsIntegralRoot C l χ β → C.latticeForm β y = 0
  · obtain ⟨γ, hγ, h₁⟩ := key (.inr ⟨hy', rfl⟩)
    refine ⟨γ, hγ, fun h => absurd h hy, fun _ => ?_⟩
    rw [add_zero, mul_assoc] at h₁
    exact_mod_cast le_of_mul_le_mul_left h₁ two_pos
  · exact ⟨0, fun h' => h.ne_zero ((Submodule.mem_bot k).1 (h' ▸ h.mem)), fun h => absurd h hy,
      fun h => absurd h hy'⟩

end QuantumGroup.Uq
