import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.GammaEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Inverse
import Canon.Other.Proofs.Lemmas.Knot.Tie.ConnectedSum

/-!
# The groups of knots modulo deep pure braids

The classes of knots under `γₙ`-equivalence form an abelian group under connected sum.

## Main results

* `Canon.GammaEquiv.exists_inverse`
* `Canon.GammaEquiv.exists_commGroup`
-/

namespace Canon

open SlicedTangle BraidGroup

/-- Every knot has an inverse under `γₙ`-equivalence. -/
theorem GammaEquiv.exists_inverse (n : ℕ) (K : Knot) {O : Knot} (hO : O.HasWord (closeLong [])) :
    ∃ K' L : Knot, K'.IsConnectedSum K L ∧ GammaEquiv n L O := by
  obtain ⟨k, w, hw, hK⟩ := GammaEquiv.exists_shortCircuit_hasWord K
  obtain ⟨l, m, w', h, hw', hh, i⟩ := exists_shortCircuit_inverse n hw
  obtain ⟨K', hK'⟩ := exists_knot_shortCircuit hw'
  obtain ⟨L, hL⟩ := Knot.exists_isConnectedSum K K'
  have hs := Knot.hasWord_connectedSum hK hK' (isPath_shortCircuitWord hw)
    (isPath_shortCircuitWord hw') hL
  exact ⟨K', L, Link.IsConnectedSum.comm hL, GammaEquiv.iff_gammaChange.2 ⟨_, _,
    hs.congr (plainIsotopic_closeLong i),
    hO.congr (plainIsotopic_closeLong (plainIsotopic_shortCircuitWord_nil m)).symm,
    gammaChange_shortCircuit (w' := []) (pureGamma_le_pure _ _ hh) (one_mem _)
      (show ofWord h * 1⁻¹ ∈ pureGamma n (2 * m + 1) by simpa using hh)⟩⟩

/-- The classes form an abelian group under connected sum. -/
theorem GammaEquiv.exists_commGroup (n : ℕ) :
    Equivalence (GammaEquiv n) ∧ ∃ G : CommGroup (Quot (GammaEquiv n)),
      (∀ K₁ K₂ : Knot, ∃ K : Knot, K₁.IsConnectedSum K₂ K) ∧
        ∀ K₁ K₂ K : Knot, K₁.IsConnectedSum K₂ K →
          G.mul (Quot.mk _ K₁) (Quot.mk _ K₂) = Quot.mk _ K := by
  have heq := GammaEquiv.equivalence n
  choose f hf using Knot.exists_isConnectedSum
  obtain ⟨O, hO⟩ := exists_knot_shortCircuit (k := 0) (w := []) (one_mem _)
  replace hO : O.HasWord (closeLong []) := hO
  choose g L hg hL using fun K => GammaEquiv.exists_inverse n K hO
  let mk : Knot → Quot (GammaEquiv n) := Quot.mk _
  have sound : ∀ {A B}, GammaEquiv n A B → mk A = mk B := fun h => Quot.sound h
  let mul : Quot (GammaEquiv n) → Quot (GammaEquiv n) → Quot (GammaEquiv n) :=
    Quot.lift₂ (fun A B => mk (f A B))
      (fun A B B' h => sound (GammaEquiv.sum_congr (heq.refl A) h (hf A B) (hf A B')))
      (fun A A' B h => sound (GammaEquiv.sum_congr h (heq.refl B) (hf A B) (hf A' B)))
  have hmul : ∀ A B C : Knot, A.IsConnectedSum B C → mul (mk A) (mk B) = mk C := fun A B C h =>
    sound (GammaEquiv.sum_congr (heq.refl A) (heq.refl B) (hf A B) h)
  have hcomm : ∀ a b, mul a b = mul b a := by
    rintro ⟨A⟩ ⟨B⟩
    exact hmul A B _ (Link.IsConnectedSum.comm (hf B A))
  have hone : ∀ a, mul a (mk O) = a := by
    rintro ⟨A⟩
    exact sound (GammaEquiv.sum_neutral hO (hf A O))
  let inv : Quot (GammaEquiv n) → Quot (GammaEquiv n) := fun a => mk (g a.out)
  have hinv : ∀ a, mul (inv a) a = mk O := by
    intro a
    conv_lhs => arg 2; rw [← a.out_eq]
    exact (hmul _ _ _ (hg a.out)).trans (sound (hL a.out))
  let G : CommGroup (Quot (GammaEquiv n)) :=
    { mul := mul
      one := mk O
      inv := inv
      mul_assoc := by
        rintro ⟨A⟩ ⟨B⟩ ⟨C⟩
        exact sound (GammaEquiv.of_isIsotopic (Knot.IsConnectedSum.assoc (hf A B) (hf B C)
          (hf (f A B) C) (hf A (f B C))))
      one_mul := fun a => (hcomm _ a).trans (hone a)
      mul_one := hone
      inv_mul_cancel := hinv
      mul_comm := hcomm }
  exact ⟨heq, G, Knot.exists_isConnectedSum, hmul⟩

end Canon
