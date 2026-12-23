/-
The skein algebra of the torus as a quotient of that of the once-punctured torus: a proof with the
cyclic commutator relations.
-/
import Canon.Lemmas.SharedLemmas.Switch.TorusCapping.Curves

/-!
# The theorem of Bullock and Przytycki with the cyclic commutator relations

A proof of the statement `Skein.skeinAlgebra_torus_quotient_puncturedTorus` which takes the
relations of the once-punctured torus in the form `Skein.cyclicCommutatorRelators`.
-/

open scoped Manifold ContDiff
open SharedLemmas.TorusCapping

namespace Skein

attribute [local instance high] ContMDiffAdd.toIsManifold IsSimpleModule.instIsNoetherian in
attribute [local instance 0] Module.Finite.prod instIsManifoldOfNatWithTopENatOfMinSmoothness_1
  instIsManifoldOfNatWithTopENatOfMinSmoothness CompletePartialOrder.toOrderBot in
/-- **The skein algebra of the torus as a quotient of that of the once-punctured torus.**

Route: two simple closed curves which cross once have slopes `u`, `v` of determinant one, and the
curves crossing both once have the slopes `u + ε v`, `u - ε v`
(`SharedLemmas.TorusCapping.exists_links_crossOnce`), for the sign `ε` of the product rule of slopes.
The three classes generate and obey the cyclic commutator relations
(`SharedLemmas.TorusCapping.slopeClass_relators`).  A product of them can be sorted up to shorter
products and multiples of the element `r` of the statement
(`SharedLemmas.TorusCapping.shortSpan_succ_le`), which is a unit multiple of `∂ + A² + A⁻²`, so that
multiplication by it is injective and it generates the kernel of the filling of the puncture; the
sorted products stay linearly independent on the torus.  Hence there are no further relations
(`SharedLemmas.TorusCapping.injective_of_relators`). -/
theorem skeinAlgebra_torus_quotient_puncturedTorus_switched
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    (R : Type*) [CommRing R] (A : Rˣ)
    (K₁ K₂ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1)
    (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    (x₁ x₂ : SkeinModule (thickenedOrientation o') R A)
    (hx₁ : x₁ = curveClass o' R A K₁.carrier) (hx₂ : x₂ = curveClass o' R A K₂.carrier) :
    ∃ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
      Surface.CrossOnce K₃.carrier K₁.carrier ∧ Surface.CrossOnce K₃.carrier K₂.carrier ∧
      Surface.CrossOnce K₄.carrier K₁.carrier ∧ Surface.CrossOnce K₄.carrier K₂.carrier ∧
      ¬ Surface.IsotopicB K₃.carrier K₄.carrier ∧
      (∀ K : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
        Surface.CrossOnce K.carrier K₁.carrier → Surface.CrossOnce K.carrier K₂.carrier →
          Surface.IsotopicB K.carrier K₃.carrier ∨ Surface.IsotopicB K.carrier K₄.carrier) ∧
      ∃ x₃ z : SkeinModule (thickenedOrientation o') R A,
        x₃ = curveClass o' R A K₃.carrier ∧ z = curveClass o' R A K₄.carrier ∧
        x₁ * x₂ = (A : R) • x₃ + ((A⁻¹ : Rˣ) : R) • z ∧
        Algebra.adjoin R {x₁, x₂, x₃} = ⊤ ∧
        (∃ J : TwoSidedIdeal (FreeAlgebra R (Fin 3)),
          J = TwoSidedIdeal.span
            {(A : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) -
                ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) -
                ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 2,
              (A : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
                ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) -
                ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 0,
              (A : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) -
                ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) -
                ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 1} ∧
          ∃ e : J.ringCon.Quotient ≃ₐ[R] SkeinModule (thickenedOrientation o') R A,
            e (J.ringCon.mk' (FreeAlgebra.ι R 0)) = x₁ ∧
            e (J.ringCon.mk' (FreeAlgebra.ι R 1)) = x₂ ∧
            e (J.ringCon.mk' (FreeAlgebra.ι R 2)) = x₃) ∧
        ∃ π : SkeinModule (thickenedOrientation o') R A →ₐ[R]
            SkeinModule (thickenedOrientation o) R A,
          π.toLinearMap = SkeinModule.map (thickenedOrientation o') (thickenedOrientation o) R A
            (Prod.map Subtype.val id) ∧
          Function.Surjective π ∧
          ∃ r : SkeinModule (thickenedOrientation o') R A,
            r = (A : R) ^ 2 • x₁ ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 • x₂ ^ 2 + (A : R) ^ 2 • x₃ ^ 2 -
                (A : R) • (x₁ * x₂ * x₃) -
                algebraMap R (SkeinModule (thickenedOrientation o') R A)
                  (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) ∧
            TwoSidedIdeal.ker π = TwoSidedIdeal.span {r} ∧
            (∃ e : (TwoSidedIdeal.span {r}).ringCon.Quotient ≃ₐ[R]
                SkeinModule (thickenedOrientation o) R A,
              ∀ x, e ((TwoSidedIdeal.span {r}).ringCon.mk' x) = π x) ∧
            ∃ I : TwoSidedIdeal (FreeAlgebra R (Fin 3)),
              I = TwoSidedIdeal.span
                {(A : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) -
                    ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) -
                    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 2,
                  (A : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
                    ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) -
                    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 0,
                  (A : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) -
                    ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) -
                    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 1,
                  (A : R) ^ 2 • FreeAlgebra.ι R 0 ^ 2 +
                      ((A⁻¹ : Rˣ) : R) ^ 2 • FreeAlgebra.ι R 1 ^ 2 +
                      (A : R) ^ 2 • FreeAlgebra.ι R 2 ^ 2 -
                    (A : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
                    algebraMap R (FreeAlgebra R (Fin 3))
                      (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2)} ∧
              ∃ e : I.ringCon.Quotient ≃ₐ[R] SkeinModule (thickenedOrientation o) R A,
                e (I.ringCon.mk' (FreeAlgebra.ι R 0)) = π x₁ ∧
                e (I.ringCon.mk' (FreeAlgebra.ι R 1)) = π x₂ ∧
                e (I.ringCon.mk' (FreeAlgebra.ι R 2)) = π x₃ := by
  -- the statement is kept as a hypothesis, so that the case analysis does not check it again
  refine (fun H : ∀ C : Prop, (_ → C) → C => H _ id) fun C hC => ?_
  obtain ⟨ε, c, hε, hP1, hP2⟩ := Punctured.exists_sign_unit_slopeClass_relations o' R A
  obtain ⟨u, v, K₃, K₄, huv, e₁, e₂, e₃, e₄, h31, h32, h41, h42, hni, hall⟩ :=
    exists_links_crossOnce o' R A hε K₁ K₂ h₁₂
  have hx : ![x₁, x₂, curveClass o' R A K₃.carrier] = ![Punctured.slopeClass o' R A u,
      Punctured.slopeClass o' R A v, Punctured.slopeClass o' R A (u + ε • v)] := by
    rw [hx₁, hx₂, e₁, e₂, e₃]
  obtain ⟨e, he⟩ := exists_algEquiv_quotient_slopeClass ho hε hP1 huv hx
    (by rw [hx]; exact hP2 u v huv)
  have hpres := Punctured.presentation_of_slopeClass_mul o' R A ho hε huv (hP1 u v huv)
    (hx₁.trans e₁) (hx₂.trans e₂) e₃
  have hsurj := Punctured.surjective_mapAlgHom_val o' R A ho
  have hker := Punctured.ker_mapAlgHom_val o' R A ho
  rw [← TwoSidedIdeal.span_singleton_neg_smul_eq c, ← hP2 u v huv, ← e₁, ← e₂, ← e₃, ← hx₁, ← hx₂]
    at hker
  refine hC ⟨K₃, K₄, h31, h32, h41, h42, hni, hall, _, _, rfl, rfl, ?_, ?_,
    ⟨_, congrArg TwoSidedIdeal.span ?_, e, he 0, he 1, he 2⟩,
    SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective ho, rfl, hsurj, _, rfl,
    hker, TwoSidedIdeal.exists_algEquiv_quotient_of_ker_eq _ hsurj hker,
    TorusProductToSum.exists_algEquiv_quotient_of_presentation A hpres.1 hpres.2⟩
  · rw [hx₁, hx₂, e₁, e₂, e₃, e₄]
    exact hP1 u v huv
  · rw [hx₁, hx₂, e₁, e₂, e₃]
    exact Punctured.adjoin_slopeClass_eq_top o' R A hε hP1 huv (hP2 u v huv)
  · refine Set.ext fun r => ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

end Skein
