/-
Forms on a product are detected by products with forms on the two factors.
-/
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.Manifold.WedgeAlgebra.SecondFactor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Forms on a product of two spaces

A form `b` on `E × F` with `π₁*a ∧ b ∧ π₂*c = 0` for all forms `a` on `E` and `c` on `F` of
complementary total degree is zero: on coordinate vectors `w`, the forms `a`, `c` can be the
determinants of the coordinates missing from `w`.

## Main results

* `Manifold.WedgeAlgebra.wedgeAt_det_left`, `Manifold.WedgeAlgebra.wedgeAt_det_right`: products
  with a determinant of coordinates.
* `Manifold.WedgeAlgebra.eq_zero_of_forall_wedgeAt_fst_snd`: the detection.
-/

open Module Manifold

noncomputable section

namespace Manifold.WedgeAlgebra

section det

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p d : ℕ}
  (π : V →L[ℝ] (Fin p → ℝ)) (b : V [⋀^Fin d]→L[ℝ] ℝ) (v : Fin p → V) (w : Fin d → V)
  (hv : ∀ i, π (v i) = Pi.single i (1 : ℝ)) (hw : ∀ j, π (w j) = 0)

include hv hw in
/-- A determinant of coordinates as first factor, on vectors with the standard coordinates
followed by vectors with zero coordinates. -/
theorem wedgeAt_det_left :
    wedgeAt ((AngularForm.detForm (Pi.basisFun ℝ (Fin p))).compContinuousLinearMap π) b
      (Fin.append v w) = b w := by
  set Φ : (Fin p → ℝ) × (Fin d → ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap
    ((Fintype.linearCombination ℝ v).coprod (Fintype.linearCombination ℝ w))
  have hπΦ : π.comp Φ = ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin d → ℝ) := by
    refine ContinuousLinearMap.ext fun x => ?_
    show π (Fintype.linearCombination ℝ v x.1 + Fintype.linearCombination ℝ w x.2) = x.1
    simp only [Fintype.linearCombination_apply, map_add, map_sum, map_smul, hv, hw, smul_zero,
      Finset.sum_const_zero, add_zero]
    exact (pi_eq_sum_univ' x.1).symm
  have hu : Fin.append v w = Φ ∘ Fin.append (fun i => (Pi.single i (1 : ℝ), (0 : Fin d → ℝ)))
      fun j => ((0 : Fin p → ℝ), Pi.single j (1 : ℝ)) := by
    funext a
    induction a using Fin.addCases with
    | left i => simp [Φ, Fintype.linearCombination_apply_single]
    | right j => simp [Φ, Fintype.linearCombination_apply_single]
  have h := wedgeAt_fst (AngularForm.detForm (Pi.basisFun ℝ (Fin p))) (b.compContinuousLinearMap Φ)
    (fun i => Pi.single i (1 : ℝ)) fun j => Pi.single j (1 : ℝ)
  rw [show (AngularForm.detForm (Pi.basisFun ℝ (Fin p))).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin d → ℝ)) =
    ((AngularForm.detForm (Pi.basisFun ℝ (Fin p))).compContinuousLinearMap
      π).compContinuousLinearMap Φ by rw [← hπΦ]; rfl, wedgeAt_compContinuousLinearMap] at h
  rw [hu]
  refine h.trans ?_
  rw [show (fun i => Pi.single i (1 : ℝ)) = ⇑(Pi.basisFun ℝ (Fin p)) from
      funext fun i => (Pi.basisFun_apply ℝ (Fin p) i).symm, AngularForm.detForm_apply,
    Basis.det_self, one_mul]
  exact congrArg b (funext fun j => by simp [Φ, Fintype.linearCombination_apply_single])

include hv hw in
/-- A determinant of coordinates as second factor. -/
theorem wedgeAt_det_right :
    wedgeAt b ((AngularForm.detForm (Pi.basisFun ℝ (Fin p))).compContinuousLinearMap π)
      (Fin.append w v) = b w := by
  set Φ : (Fin d → ℝ) × (Fin p → ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap
    ((Fintype.linearCombination ℝ w).coprod (Fintype.linearCombination ℝ v))
  have hπΦ : π.comp Φ = ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin p → ℝ) := by
    refine ContinuousLinearMap.ext fun x => ?_
    show π (Fintype.linearCombination ℝ w x.1 + Fintype.linearCombination ℝ v x.2) = x.2
    simp only [Fintype.linearCombination_apply, map_add, map_sum, map_smul, hv, hw, smul_zero,
      Finset.sum_const_zero, zero_add]
    exact (pi_eq_sum_univ' x.2).symm
  have hu : Fin.append w v = Φ ∘ Fin.append (fun i => (Pi.single i (1 : ℝ), (0 : Fin p → ℝ)))
      fun j => ((0 : Fin d → ℝ), Pi.single j (1 : ℝ)) := by
    funext a
    induction a using Fin.addCases with
    | left i => simp [Φ, Fintype.linearCombination_apply_single]
    | right j => simp [Φ, Fintype.linearCombination_apply_single]
  have h := wedgeAt_snd (b.compContinuousLinearMap Φ) (AngularForm.detForm (Pi.basisFun ℝ (Fin p)))
    (fun i => Pi.single i (1 : ℝ)) fun j => Pi.single j (1 : ℝ)
  rw [show (AngularForm.detForm (Pi.basisFun ℝ (Fin p))).compContinuousLinearMap
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin p → ℝ)) =
    ((AngularForm.detForm (Pi.basisFun ℝ (Fin p))).compContinuousLinearMap
      π).compContinuousLinearMap Φ by rw [← hπΦ]; rfl, wedgeAt_compContinuousLinearMap] at h
  rw [hu]
  refine h.trans ?_
  rw [show (fun i => Pi.single i (1 : ℝ)) = ⇑(Pi.basisFun ℝ (Fin p)) from
      funext fun i => (Pi.basisFun_apply ℝ (Fin p) i).symm, AngularForm.detForm_apply,
    Basis.det_self, mul_one]
  exact congrArg b (funext fun j => by simp [Φ, Fintype.linearCombination_apply_single])

end det

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {e : ℕ}

/-- **Forms on a product are detected by products with forms on the factors.** -/
theorem eq_zero_of_forall_wedgeAt_fst_snd {b : (E × F) [⋀^Fin e]→L[ℝ] ℝ}
    (h : ∀ (p q : ℕ), p + (e + q) = finrank ℝ E + finrank ℝ F →
      ∀ (a : E [⋀^Fin p]→L[ℝ] ℝ) (c : F [⋀^Fin q]→L[ℝ] ℝ),
      wedgeAt (a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F))
        (wedgeAt b (c.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F))) = 0) : b = 0 := by
  classical
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  refine Basis.ext_alternating ((finBasis ℝ E).prod (finBasis ℝ F)) fun s hs => ?_
  set rA := {i : Fin (finrank ℝ E) // ∀ j, s j ≠ Sum.inl i}
  set rC := {i : Fin (finrank ℝ F) // ∀ j, s j ≠ Sum.inr i}
  set A := (Fintype.equivFin rA).symm
  set C := (Fintype.equivFin rC).symm
  set πA : E →L[ℝ] (Fin (Fintype.card rA) → ℝ) :=
    ContinuousLinearMap.pi fun i => LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord (A i).1)
  set πC : F →L[ℝ] (Fin (Fintype.card rC) → ℝ) :=
    ContinuousLinearMap.pi fun i => LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord (C i).1)
  set B := (finBasis ℝ E).prod (finBasis ℝ F)
  have hcount : Fintype.card rA + (e + Fintype.card rC) = finrank ℝ E + finrank ℝ F := by
    let f : rA ⊕ Fin e ⊕ rC → Fin (finrank ℝ E) ⊕ Fin (finrank ℝ F) :=
      Sum.elim (fun i => Sum.inl i.1) (Sum.elim s fun i => Sum.inr i.1)
    have hf : Function.Bijective f := by
      refine ⟨?_, fun x => ?_⟩
      · rintro (i | j | i) (i' | j' | i') hx
        all_goals simp only [f, Sum.elim_inl, Sum.elim_inr] at hx
        · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective hx))
        · exact absurd hx.symm (i.2 j')
        · cases hx
        · exact absurd hx (i'.2 j)
        · exact congrArg (Sum.inr ∘ Sum.inl) (hs hx)
        · exact absurd hx (i'.2 j)
        · cases hx
        · exact absurd hx.symm (i.2 j')
        · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Sum.inr_injective hx))
      · by_cases hx : ∃ j, s j = x
        · obtain ⟨j, rfl⟩ := hx
          exact ⟨Sum.inr (Sum.inl j), rfl⟩
        · push Not at hx
          rcases x with i | i
          · exact ⟨Sum.inl ⟨i, hx⟩, rfl⟩
          · exact ⟨Sum.inr (Sum.inr ⟨i, hx⟩), rfl⟩
    have := Fintype.card_of_bijective hf
    simpa only [Fintype.card_sum, Fintype.card_fin] using this
  have h0 := congrArg (fun T : (E × F) [⋀^Fin _]→L[ℝ] ℝ => T (Fin.append
    (fun i => B (Sum.inl (A i).1)) (Fin.append (fun j => B (s j)) fun i => B (Sum.inr (C i).1))))
    (h _ _ hcount ((AngularForm.detForm (Pi.basisFun ℝ _)).compContinuousLinearMap πA)
      ((AngularForm.detForm (Pi.basisFun ℝ _)).compContinuousLinearMap πC))
  refine Eq.trans ?_ (h0.trans rfl)
  symm
  refine (wedgeAt_det_left (πA.comp (ContinuousLinearMap.fst ℝ E F)) _ _ _ ?_ ?_).trans
    (wedgeAt_det_right (πC.comp (ContinuousLinearMap.snd ℝ E F)) b _ _ ?_ ?_)
  · intro i
    funext k
    simp [πA, B, Finsupp.single_apply, Pi.single_apply, Subtype.val_inj, eq_comm]
  · intro j
    funext k
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      rcases hsj : s j with i | i
      · have hne : i ≠ (A k).1 := fun hh => (A k).2 j (hh ▸ hsj)
        simp [πA, B, hne]
      · simp [πA, B]
    | right i => simp [πA, B]
  · intro i
    funext k
    simp [πC, B, Finsupp.single_apply, Pi.single_apply, Subtype.val_inj, eq_comm]
  · intro j
    funext k
    rcases hsj : s j with i | i
    · simp [πC, B]
    · have hne : i ≠ (C k).1 := fun hh => (C k).2 j (hh ▸ hsj)
      simp [πC, B, hne]

end Manifold.WedgeAlgebra
