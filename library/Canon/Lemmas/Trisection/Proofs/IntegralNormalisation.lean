import Canon.Lemmas.Trisection.IntegralStateSum
import Canon.Trisection.Proofs

/-!
# The invariant of Hopf triplets with the normalised integrals on the curves

The normalisation of the state sum of a semisimple Hopf triplet that has the two-sided integrals of
counit `1` on the curves, instead of the cotraces of the trisection bracket.

## Main result

* `Trisection.exists_normalisation_stateSum`.
-/

open scoped Manifold ContDiff

namespace Trisection

/-- **The state sum with the integrals `Λ` of counit `1` on the curves gives an invariant of
4-manifolds.**  If its value at the standard stabilising datum is not zero, there is a nowhere zero
function `N` of `(g; k 0, k 1, k 2)` for which `N` times the sum is unchanged by diffeomorphisms,
isotopies and moves, and the product is the same for all balanced diagrams of diffeomorphic
manifolds. -/
theorem exists_normalisation_stateSum {A B C : Type} [Ring A] [HopfAlgebra ℂ A]
    [FiniteDimensional ℂ A] [Ring B] [HopfAlgebra ℂ B] [FiniteDimensional ℂ B] [Ring C]
    [HopfAlgebra ℂ C] [FiniteDimensional ℂ C] [IsSemisimpleRing A] [IsSemisimpleRing B]
    [IsSemisimpleRing C] {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} {Q : B →ₗ[ℂ] C →ₗ[ℂ] ℂ}
    {R : C →ₗ[ℂ] A →ₗ[ℂ] ℂ}
    (h : Hopf.IsTriplet P Q R) {ΛA : A} {ΛB : B} {ΛC : C}
    (hA : FurtherTheory.IsTwoSidedIntegral ℂ ΛA) (hB : FurtherTheory.IsTwoSidedIntegral ℂ ΛB)
    (hC : FurtherTheory.IsTwoSidedIntegral ℂ ΛC) (h1A : Coalgebra.counit (R := ℂ) ΛA = 1)
    (h1B : Coalgebra.counit (R := ℂ) ΛB = 1) (h1C : Coalgebra.counit (R := ℂ) ΛC = 1)
    (hst : Code.stabilising.stateSum P Q R ΛA ΛB ΛC ≠ 0) :
    ∃ N : ℕ → (Fin 3 → ℕ) → ℂ, (∀ g k, N g k ≠ 0) ∧
      (∀ (T T' : Diagram) (D : Code T.genus) (D' : Code T'.genus),
        IsDiffeomorphic T T' ∨ IsIsotopic T T' ∨ IsMove T T' → IsCode T D → IsCode T' D' →
          N T.genus T.k * D.stateSum P Q R ΛA ΛB ΛC =
            N T'.genus T'.k * D'.stateSum P Q R ΛA ΛB ΛC) ∧
      ∀ (T T' : Diagram) (X X' : Manifold.OrientedManifold.{0} (𝓡 4)),
        CompactSpace X.carrier → ConnectedSpace X.carrier →
        CompactSpace X'.carrier → ConnectedSpace X'.carrier →
        (∃ ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier,
          X.orientation.Preserves X'.orientation ψ) →
        IsDiagramOf T X → IsDiagramOf T' X' →
        T.k 0 = T.k 1 → T.k 1 = T.k 2 → T'.k 0 = T'.k 1 → T'.k 1 = T'.k 2 →
        ∀ (D : Code T.genus) (D' : Code T'.genus), IsCode T D → IsCode T' D' →
          N T.genus T.k * D.stateSum P Q R ΛA ΛB ΛC =
            N T'.genus T'.k * D'.stateSum P Q R ΛA ΛB ΛC := by
  obtain ⟨⟨iA, iB, iC⟩, -, -, -, -, -, -, -, H⟩ :=
    exists_normalisation_isMove_invariant_proved P Q R h
  have hb {g : ℕ} (D : Code g) :=
    D.bracket_eq_pow_mul_stateSum iA iB iC P Q R hA hB hC h1A h1B h1C
  set d : ℂ := (Module.finrank ℂ A : ℂ) * Module.finrank ℂ B * Module.finrank ℂ C with hd
  have hd0 : d ≠ 0 := by
    have hX {X : Type} [Ring X] [HopfAlgebra ℂ X] [FiniteDimensional ℂ X] {Λ : X}
        (h1 : Coalgebra.counit (R := ℂ) Λ = 1) : (Module.finrank ℂ X : ℂ) ≠ 0 := by
      have : Nontrivial X := ⟨Λ, 0, fun h0 => by simp [h0] at h1⟩
      exact_mod_cast (Module.finrank_pos (R := ℂ) (M := X)).ne'
    exact mul_ne_zero (mul_ne_zero (hX h1A) (hX h1B)) (hX h1C)
  obtain ⟨N, hN, hmove, hdiff⟩ := H (by rw [hb]; exact mul_ne_zero (pow_ne_zero _ hd0) hst)
  refine ⟨fun g k => N g k * d ^ g, fun g k => mul_ne_zero (hN g k) (pow_ne_zero _ hd0),
    fun T T' D D' hT hD hD' => ?_,
    fun T T' X X' c1 c2 c3 c4 hX hT hT' e1 e2 e3 e4 D D' hD hD' => ?_⟩
  · have := hmove T T' D D' hT hD hD'
    rw [hb, hb] at this
    simpa only [mul_assoc] using this
  · have := hdiff T T' X X' c1 c2 c3 c4 hX hT hT' e1 e2 e3 e4 D D' hD hD'
    rw [hb, hb] at this
    simpa only [mul_assoc] using this

end Trisection
