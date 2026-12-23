/-
The Jones projections of a planar algebra and those of the tower of a subfactor.
-/
import Canon.Lemmas.SharedLemmasB.JonesProjections
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Subfactor
import Canon.PlanarAlgebra.SubfactorPlanarAlgebra.Proofs

/-!
# Jones projections in planar algebras and in towers

A subfactor planar algebra with loop parameter `δ` has the Jones projections
`ShadedPlanar.Operations.jonesProjection`, and the tower of a subfactor has the renormalised Jones
projections `Subfactor.renormalizedProjection`.  Every subfactor planar algebra is carried to the
relative commutants of the tower of an extremal subfactor of index `δ ^ 2`, and there `δ` times
the one is the other.

## Main results

* `SharedLemmasB.exists_jonesTower_jonesProjection`
-/

noncomputable section

open PlanarAlgebraB PlanarEmbedding ShadedPlanar Subfactor

universe u

namespace SharedLemmasB

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- **The Jones projections of a planar algebra are those of a subfactor.**  A subfactor planar
algebra with loop parameter `δ` is isomorphic to the relative commutants of the tower of an extremal
subfactor, with their products, adjoints, inclusions and traces; `δ` is the square root of the
index, and `δ` times the Jones projections of the planar algebra go to the renormalised Jones
projections of the tower. -/
theorem exists_jonesTower_jonesProjection (h : ShadedPlanar.IsSubfactor O δ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (hT : IsJonesTower N M T e tr)
      (ε : ∀ n, P (false, n) ≃ₗ[ℂ] relativeCommutant (T 0) (T n)),
      IsExtremal N M ∧ jonesDelta N M = δ ∧
      (∀ n, ε n (O.unit false n) = 1) ∧
      (∀ n a b, ε n (O.mul a b) = ε n a * ε n b) ∧
      (∀ n a, ε n (O.star a) = star (ε n a)) ∧
      (∀ n a, (ε (n + 1) (O.incl a) : B) = ε n a) ∧
      (∀ n a, O.rightTrace a = (δ : ℂ) ^ n * tr (ε n a)) ∧
      ∀ m, (ε (m + 2) ((δ : ℂ) • O.jonesProjection m) : B) =
        renormalizedProjection hT (m + 1) := by
  set K := subfactorCalculus h
  obtain ⟨H, _, _, _, N, M, B, _, _, _, _, T, e, tr, inclT, Ψ, Ω, hext, hindex, hT, hincl, htr, -,
      hjones, hΨ, -⟩ := exists_extremal_subfactor_of_isSubfactorPlanarAlgebra_proved K.presentation
    K.presentation_isSubfactorPlanarAlgebra δ h.pos_delta K.presentation_loopParameter
  have hδ : jonesDelta N M = δ := by
    rw [jonesDelta, hindex, ENNReal.toReal_ofReal (sq_nonneg δ), Real.sqrt_sq h.pos_delta.le]
  let ε : ∀ n, P (false, n) ≃ₗ[ℂ] relativeCommutant (T 0) (T n) := fun n =>
    (boxEquiv h n).trans (Ω n).symm.toAlgEquiv.toLinearEquiv
  have hε : ∀ n a, ε n a = (Ω n).symm (boxEquiv h n a) := fun _ _ => rfl
  have hΩ : ∀ n a, Ω n (ε n a) = boxEquiv h n a := fun n a => (Ω n).apply_symm_apply _
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast h.pos_delta.ne'
  refine ⟨H, inferInstance, inferInstance, inferInstance, N, M, B, inferInstance, inferInstance,
    inferInstance, inferInstance, T, e, tr, hT, ε, hext, hδ, fun n => ?_, fun n a b => ?_,
    fun n a => ?_, fun n a => ?_, fun n a => ?_, fun m => ?_⟩
  · rw [hε, boxEquiv_unit, map_one]
  · rw [hε, boxEquiv_mul, map_mul]; rfl
  · rw [hε, boxEquiv_star, map_star]; rfl
  · have h1 := (hΨ.2.2.1 n (ε n a)).2.1
    suffices h2 : inclT n (ε n a) = ε (n + 1) (O.incl a) by rw [← h2, h1]
    refine EquivLike.injective (Ω (n + 1)) ((hincl n _ _ h1).trans ?_)
    rw [hΩ, hΩ]
    refine SubfactorCalculus.EndBox.ext ?_
    rw [val_boxEquiv, towerSingle_incl h]
    rfl
  · have h1 : K.presentation.rightTrace n (boxEquiv h n a) = O.rightTrace a := by
      have h2 := K.presentation.rightTrace_toFun n
        (MonoidAlgebra.of ℂ _ (TangleB.box (boxEquiv h n a)))
      rw [K.presentation_of, K.valHom_box, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single,
        TangleB.closureRight_eq_closure] at h2
      rw [h2, trace_eq_closure h a, K.partitionFunction_eq]
      refine (K.netValue_of _).trans ?_
      rw [K.netHom_apply, K.tangleVal_closure K.label_mem, K.tangleVal_box K.label_mem]
      rfl
    rw [← htr, hΩ, Presentation.normalizedTrace, h1, K.presentation_loopParameter, ← mul_assoc,
      ← mul_pow]
    change _ = ((δ : ℂ) * (δ : ℂ)⁻¹) ^ n * _
    rw [mul_inv_cancel₀ hδ0, one_pow, one_mul]
  · obtain ⟨x, hx, hE⟩ := hjones (m + 1) (by omega)
    have hx' : ε (m + 2) (O.jonesProjection m) = x :=
      EquivLike.injective (Ω (m + 2)) (by
        rw [hΩ, hE, JonesProjections.presentation_jonesE, inv_smul_smul₀ hδ0])
    rw [map_smul, hx']
    change (δ : ℂ) • (x : B) = (jonesDelta N M : ℂ) • e (m + 1)
    rw [hδ, hx]

end SharedLemmasB

end
