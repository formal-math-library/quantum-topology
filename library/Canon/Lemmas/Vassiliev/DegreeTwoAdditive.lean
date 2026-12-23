/-
An additive Vassiliev invariant of order two.
-/
import Canon.Vassiliev.Symbol
import Canon.Lemmas.Kontsevich.KnotSum
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo
import Canon.Lemmas.ChordDiagram.ReducedSmall

/-!
# An additive invariant of order two

The coefficient of the diagram of two crossing chords in the normalised Kontsevich integral is a
Vassiliev invariant of order at most two that is additive under connected sum and is one on the
left trefoil.
-/

noncomputable section

open scoped Manifold

namespace Vassiliev

open Knot ChordDiagram

/-- A constant function of knots is a Vassiliev invariant of every order. -/
theorem const_mem_invariantsOfOrderLE_knot {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    (fun _ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 => c) ∈
      invariantsOfOrderLE R 1 n := by
  refine ⟨fun _ _ _ => rfl, fun k K T hk _ => ?_⟩
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact Cube.sum_const_eq_zero c

/-- The space of unframed chord diagrams with one chord is zero. -/
theorem degree_one_eq_bot_complex : ReducedSpace.degree ℂ 1 1 = ⊥ := by
  unfold ReducedSpace.degree
  rw [Submodule.span_eq_bot]
  rintro _ ⟨D, hD, rfl⟩
  refine ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ ?_
  have key : ∀ D ∈ OnCircles.ofOrder 1 1, D.HasIsolatedChord := by decide
  exact key D (OnCircles.mem_ofOrder.2 hD)

/-- The coefficient of the diagram of two crossing chords in the normalised Kontsevich integral
is of order at most two, additive under connected sum, and one on the left trefoil. -/
theorem exists_mem_invariantsOfOrderLE_two_additive :
    ∃ v ∈ invariantsOfOrderLE ℂ 1 2,
      (∀ K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        IsConnectedSum K₁ K₂ K → v K = v K₁ + v K₂) ∧ v leftTrefoil = 1 := by
  obtain ⟨φ, hφX, -⟩ := ReducedSpace.exists_functional_cross ℂ
  obtain ⟨u, hM, hV, -, -⟩ := Kontsevich.exists_finalIntegral_degree_isSymbol_of
    (fun _ _ hK hK' h => Kontsevich.Invariance.finalIntegral_eq_of_isotopic hK hK' h) 2
  let f : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ :=
    fun K => φ (Kontsevich.normalizedIntegral K 2 : ReducedSpace ℂ 1)
  have hf : f = (fun K => φ (u K : ReducedSpace ℂ 1))
      + fun _ => φ (Kontsevich.integral Kontsevich.hump 2 : ReducedSpace ℂ 1) := by
    funext K
    obtain ⟨K', h, hK'⟩ := K.exists_isotopic_isMorse
    simp only [Pi.add_apply, f]
    rw [Kontsevich.normalizedIntegral_eq_of_isotopicB h,
      Kontsevich.normalizedIntegral_knot_apply_two hK', map_add, hV.1 K K' h, hM K' hK', add_comm]
  refine ⟨f, ?_, fun K₁ K₂ K h => ?_, ?_⟩
  · rw [hf]
    refine (invariantsOfOrderLE ℂ 1 2).add_mem ?_
      (const_mem_invariantsOfOrderLE_knot _ 2)
    exact isVassilievOfOrderLE_map hV
      (φ.comp (ReducedSpace.degree ℂ 1 2).subtype).toAddMonoidHom
  · have h0 : ∀ J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        (Kontsevich.normalizedIntegral J 0 : ReducedSpace ℂ 1) = 1 := by
      intro J
      obtain ⟨J', e, hJ'⟩ := J.exists_isotopic_isMorse
      rw [Kontsevich.normalizedIntegral_eq_of_isotopicB e,
        Kontsevich.normalizedIntegral_eq_mul_finalIntegral hJ', Completed.mul_apply]
      simp [Kontsevich.finalIntegral_knot_apply_zero J' hJ',
        Kontsevich.integral_knot_apply_zero]
    have h1 : ∀ J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        (Kontsevich.normalizedIntegral J 1 : ReducedSpace ℂ 1) = 0 := fun J => by
      exact (Submodule.eq_bot_iff _).1 degree_one_eq_bot_complex _ (Kontsevich.normalizedIntegral J 1).2
    simp only [f]
    rw [h.normalizedIntegral_eq_mul, Completed.mul_apply, map_sum,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp [h0, h1, add_comm]
  · simp only [f]
    rw [Kontsevich.normalizedIntegral_leftTrefoil_apply_two, hφX]

end Vassiliev

end
