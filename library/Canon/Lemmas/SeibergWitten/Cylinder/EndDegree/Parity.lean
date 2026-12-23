/-
The degree of a field which is horizontal on the ends is a half integer, and a change of the
frame and of the field which keeps this changes it by an integer.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Integrality
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Interpolation
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.PlaneFrame

/-!
# Parity of the degree of a field horizontal on the ends

A map to the sphere which is horizontal outside a compact set agrees there with its reflection in
the horizontal plane, whose pairing is the negative: so twice its degree is an integer.  For two
positive frames with one horizontal plane outside a compact set and fields horizontal there, not
antipodal except on an open set, the degrees differ by an integer.

## Main results

* `SeibergWitten.Cylinder.exists_int_two_mul_degree`: twice the degree is an integer.
* `SeibergWitten.Cylinder.exists_int_degree_sub_degree`: the difference of two degrees.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Manifold Matrix MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The reflection in the horizontal plane changes the sign of the pull-back of the area form. -/
theorem areaComponent_reflect {n : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (i j : Fin 3) (x : M) :
    areaComponent e (fun y => ![n y 0, n y 1, -n y 2]) i j x = -areaComponent e n i j x := by
  have hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) n x := (hn x).mdifferentiableAt (by simp)
  set L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, -ContinuousLinearMap.proj 2]
  have hL : ∀ v, L v = ![v 0, v 1, -v 2] := fun v => by
    ext k
    fin_cases k <;> simp [L]
  have hD : ∀ l, frameDeriv e l (fun y => ![n y 0, n y 1, -n y 2]) x =
      ![frameDeriv e l n x 0, frameDeriv e l n x 1, -frameDeriv e l n x 2] := fun l => by
    rw [show (fun y => ![n y 0, n y 1, -n y 2]) = fun y => L (n y) from
      funext fun y => (hL _).symm, frameDeriv_clm_apply e l L hd, hL]
  simp only [areaComponent, hD, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M] {θ : M → ℂ}

/-- **Parity of the pairing.**  A map horizontal outside a compact set pairs with the form of a
map to the circle to an integral multiple of `2π`. -/
theorem exists_int_integral_pairing (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {K : Set M}
    (hK : IsCompact K) (h2 : ∀ x ∉ K, n x 2 = 0) :
    ∃ k : ℤ, ∫ x, ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x
      ∂frameVolume e = k * (2 * π) := by
  have hc := contMDiff_pi_space.1 hn
  obtain ⟨k, hk⟩ := exists_int_integral_pairing_sub he hθ hθ1 hn
    (n' := fun y => ![n y 0, n y 1, -n y 2])
    (contMDiff_pi_space.2 fun j => by
      fin_cases j <;> simp
      · exact hc 0
      · exact hc 1
      · exact (hc 2).neg)
    hn1 (fun x => by
      rw [← hn1 x]
      simp [dotProduct, Fin.sum_univ_three])
    hK (fun x hx => by
      ext j
      fin_cases j <;> simp [h2 x hx]) h2
  simp only [areaComponent_reflect hn, mul_neg, Finset.sum_neg_distrib, integral_neg,
    sub_neg_eq_add] at hk
  exact ⟨k, by linarith⟩

/-- **Independence up to `4π`.**  Two maps horizontal outside a compact set, antipodal there on
an open set only, pair equally up to an integral multiple of `4π`. -/
theorem exists_int_integral_pairing_sub_of_isOpen
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {n n' : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n')
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) (hn'1 : ∀ x, n' x ⬝ᵥ n' x = 1) {K : Set M} (hK : IsCompact K)
    (h2 : ∀ x ∉ K, n x 2 = 0) (h2' : ∀ x ∉ K, n' x 2 = 0)
    (hopen : IsOpen {x | x ∉ K ∧ 1 + n x ⬝ᵥ n' x = 0}) :
    ∃ k : ℤ,
      ∫ x, ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x
          ∂frameVolume e
        - ∫ x, ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n' (k + 1) (k + 2) x
          ∂frameVolume e = k * (4 * π) := by
  obtain ⟨n₁, K₁, hn₁, hn₁1, hK₁, hout, hint⟩ :=
    exists_eq_outside_compact he hn hn' hn1 hn'1 hK h2 h2' hopen
  rw [hint _ (fun l => contMDiff_angularForm_frame he hθ l)
    (frameCurl_angularForm_eq_zero he hθ hθ1)]
  exact exists_int_integral_pairing_sub he hθ hθ1 hn₁ hn' hn₁1 hn'1 hK₁
    (fun x hx => (hout x hx).1) fun x hx => by
      rw [(hout x hx).1]
      exact (hout x hx).2

variable (o : Manifold.Orientation I M)

/-- **Twice the degree is an integer** for a field horizontal outside a compact set. -/
theorem exists_int_two_mul_degree (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {K : Set M} (hK : IsCompact K) (hu2 : ∀ x ∉ K, direction he u x 2 = 0) :
    ∃ k : ℤ, 2 * IsTuraevClass.degree o he θ u = k := by
  obtain ⟨k, hk⟩ := exists_int_integral_pairing he hθ hθ1 (contMDiff_direction he u hu hu0)
    (fun x => dotProduct_direction_self he u (hu0 x)) hK hu2
  refine ⟨k, ?_⟩
  rw [degree_eq_integral_of_horizontal o he ho he hθ hu hu0 hK hu2, hk]
  field_simp
  ring

/-- **Parity.**  For two positive frames whose first two members span one plane outside a
compact set, and fields which lie in it there and point opposite on an open set only, the
degrees differ by an integer. -/
theorem exists_int_degree_sub_degree {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    {u u' : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle I M))) (hu'0 : ∀ x, u' x ≠ 0)
    {K : Set M} (hK : IsCompact K) (hu2 : ∀ x ∉ K, direction he u x 2 = 0)
    (hu'2 : ∀ x ∉ K, direction he' u' x 2 = 0)
    (h0 : ∀ x ∉ K, he.coeff 2 x (e' 0 x) = 0) (h1 : ∀ x ∉ K, he.coeff 2 x (e' 1 x) = 0)
    (hopen : IsOpen {x | x ∉ K ∧ 1 + direction he u x ⬝ᵥ direction he u' x = 0}) :
    ∃ k : ℤ, IsTuraevClass.degree o he θ u - IsTuraevClass.degree o he' θ u' = k := by
  set a : Fin 3 → M → Fin 3 → ℝ := fun i x k => he.coeff k x (e' i x) with ha
  have hn := contMDiff_direction he u hu hu0
  have hn' := contMDiff_direction he u' hu' hu'0
  have hn'' := contMDiff_direction he' u' hu' hu'0
  have hn1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu0 x)
  have hn'1 : ∀ x, direction he u' x ⬝ᵥ direction he u' x = 1 := fun x =>
    dotProduct_direction_self he u' (hu'0 x)
  have hrel := fun x => exists_direction_eq_smul_sum he he' u' (hu'0 x)
  have h2' : ∀ x ∉ K, direction he u' x 2 = 0 := fun x hx => by
    obtain ⟨c, -, hc⟩ := hrel x
    simp only [hc, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_three, h0 x hx,
      h1 x hx, hu'2 x hx]
    ring
  have hplane := integral_sum_mul_areaComponent_eq_of_smul he
    (fun l => contMDiff_angularForm_frame he hθ l) (frameCurl_angularForm_eq_zero he hθ hθ1)
    hn' hn'' hn'1 (fun x => dotProduct_direction_self he' u' (hu'0 x))
    (a := a) (fun i => contMDiff_coeff_frame he he' i)
    (fun x => dotProduct_cross_coeff_frame_pos he he' _ ((ho x).trans (ho' x).symm))
    hrel hK h0 h1 hu'2
  obtain ⟨k, hk⟩ := exists_int_integral_pairing_sub_of_isOpen he hθ hθ1 hn hn' hn1 hn'1 hK hu2 h2'
    hopen
  refine ⟨k, ?_⟩
  rw [degree_eq_integral_of_horizontal o he ho he hθ hu hu0 hK hu2,
    degree_eq_integral_of_horizontal o he ho he' hθ hu' hu'0 hK hu'2, ← hplane, ← mul_sub, hk]
  field_simp

end SeibergWitten.Cylinder

end
