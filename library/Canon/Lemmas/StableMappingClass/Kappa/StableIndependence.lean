/-
Independence of stable additive classes down to the range of stability.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Independence
import Canon.Lemmas.StableMappingClass.Kappa.Stabilisation

/-!
# Independence in the range of stability

A stable family of additive classes of the stabilisers of the words that does not vanish in the
range is algebraically independent in weight `d` in genus `g` with `3 d + 3 ≤ g`: adding handles
is injective there and takes the question to a genus large against `d`.

## Main results

* `StableMappingClass.Graded.pull_evenEval`: naturality of evaluation.
* `StableMappingClass.Kappa.eq_zero_of_evenEval_stable`: the independence.
-/

open CategoryTheory DirectSum groupCohomology StableMappingClass.Graded MvPolynomial
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass.Graded

variable {k : Type} [CommRing k] {G H : Type} [Group G] [Group H] {σ : Type*} {w : σ → ℕ}

/-- Evaluation of polynomials commutes with pull-backs. -/
theorem pull_evenEval (f : G →* H)
    {κ : (j : σ) → groupCohomology (Rep.trivial k H k) (2 * w j)}
    {κ' : (j : σ) → groupCohomology (Rep.trivial k G k) (2 * w j)}
    (h : ∀ j, pullAt f (2 * w j) (κ j) = κ' j) (p : MvPolynomial σ k) :
    pull f (evenEval κ p) = evenEval κ' p :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (pull f).comp (evenEval κ)) fun j => by
    rw [AlgHom.comp_apply, evenEval_X, evenEval_X, pull_of]
    exact congrArg _ (h j)) p

/-- A pull-back injective in one degree is injective on the values of homogeneous polynomials. -/
theorem evenEval_eq_zero_of_injective (f : G →* H)
    {κ : (j : σ) → groupCohomology (Rep.trivial k H k) (2 * w j)}
    {κ' : (j : σ) → groupCohomology (Rep.trivial k G k) (2 * w j)}
    (h : ∀ j, pullAt f (2 * w j) (κ j) = κ' j) {d : ℕ}
    (hf : Function.Injective (pullAt (k := k) f d)) {p : MvPolynomial σ k}
    (hp : IsWeightedHomogeneous (fun j => 2 * w j) p d) (h0 : evenEval κ' p = 0) :
    evenEval κ p = 0 := by
  rw [← pull_evenEval f h, ← of_component_evenEval κ hp, pull_of] at h0
  rw [← of_component_evenEval κ hp, hf ((of_injective (β := Graded k G) d
    (h0.trans (map_zero _).symm)).trans (map_zero _).symm), map_zero]

end StableMappingClass.Graded

namespace StableMappingClass.Kappa

/-- **Stable additive classes that do not vanish are independent in the range of stability.** -/
theorem eq_zero_of_evenEval_stable
    (κ : ∀ a (j : ℕ), groupCohomology (Rep.trivial ℚ (wordStabilizer a) ℚ) (2 * (j + 1)))
    (hadd : ∀ a b, 2 ≤ a → 2 ≤ b → ∀ j,
      groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer (a + b)) ℚ)
          (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ) (blockSum a b) (𝟙 _)
          (2 * (j + 1)) (κ (a + b) j) =
        groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer a) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ)
            (MonoidHom.fst (wordStabilizer a) (wordStabilizer b)) (𝟙 _) (2 * (j + 1)) (κ a j) +
          groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer b) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ)
            (MonoidHom.snd (wordStabilizer a) (wordStabilizer b)) (𝟙 _) (2 * (j + 1)) (κ b j))
    (hstab : ∀ a b, 2 ≤ a → 2 ≤ b → ∀ j,
      groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer (a + b)) ℚ)
          (B := Rep.trivial ℚ (wordStabilizer a) ℚ)
          ((blockSum a b).comp (MonoidHom.inl _ _)) (𝟙 _) (2 * (j + 1)) (κ (a + b) j) = κ a j)
    (hne : ∀ a j, 6 * (j + 1) + 3 ≤ a → κ a j ≠ 0)
    {g d : ℕ} (hd : 3 * d + 3 ≤ g) {p : MvPolynomial ℕ ℚ}
    (hp : IsWeightedHomogeneous kappaWeight p d) (h0 : evenEval (κ g) p = 0) : p = 0 :=
  eq_zero_of_evenEval_eq_zero κ blockSum hadd hne (c := g + (5 * d + 2)) (by omega) hp
    (evenEval_eq_zero_of_injective ((blockSum g (5 * d + 2)).comp (MonoidHom.inl _ _))
      (hstab g _ (by omega) (by omega)) (map_blockSum_inl_injective hd) hp h0)

end StableMappingClass.Kappa
