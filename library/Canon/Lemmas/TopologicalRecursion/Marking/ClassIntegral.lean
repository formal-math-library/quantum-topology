/-
Path integrals on the classes of closed curves.
-/
import Canon.Lemmas.ComplementaryLemmas.PathIntegral
import Canon.Lemmas.StandardForms.Blanchfield.CurveClass

/-!
# Path integrals on the classes of closed curves

The integral of a path integral round a closed curve depends only on the class of the curve in the
first integral homology, and it is additive in this class.

## Main results

* `TopologicalRecursion.exists_addMonoidHom_curveClass`: the homomorphism on homology.
-/

open CategoryTheory AlgebraicTopology FundamentalGroup StandardForms.Blanchfield ComplementaryLemmas

noncomputable section

namespace TopologicalRecursion

/-- **A path integral is a homomorphism on first homology.** -/
theorem exists_addMonoidHom_curveClass {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {V : Type*} [AddCommGroup V] {I : ∀ x y : X, Path x y → V} (hI : IsPathIntegral I) :
    ∃ P : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X) →+ V, ∀ c : C(Circle, X), P (curveClass c) = I _ _ (circleLoop c) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  -- the integral as a homomorphism on the fundamental group
  let h : FundamentalGroup X x →* Multiplicative V :=
    { toFun := fun g => .ofAdd (Quotient.lift (I x x) (fun _ _ h => hI.eq_of_homotopic h) g)
      map_one' := congrArg Multiplicative.ofAdd (hI.refl x)
      map_mul' := by
        rintro ⟨γ⟩ ⟨δ⟩
        exact congrArg Multiplicative.ofAdd ((hI.trans δ γ).trans (add_comm _ _)) }
  let A := Hurewicz.hurewiczAddEquiv (X := X) (coeffEquiv.{0} ℤ) x
  refine ⟨(MonoidHom.toAdditiveLeft (Abelianization.lift h)).comp A.symm.toAddMonoidHom,
    fun c => ?_⟩
  -- a loop at the base point freely homotopic to the curve
  let q := PathConnectedSpace.somePath x (c 1)
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep ((fundamentalGroupMulEquivOfPath q).symm
    (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))))
  have hc : fundamentalGroupMulEquivOfPath q (fromPath ⟦γ⟧) =
      fromPath (Path.Homotopic.Quotient.mk (circleLoop c)) :=
    (congrArg _ hγ).trans (MulEquiv.apply_symm_apply _ _)
  have h1 : I _ _ (q.symm.trans (γ.trans q)) = I _ _ (circleLoop c) :=
    hI.eq_of_homotopic (Quotient.exact hc)
  have h2 : I _ _ (q.trans q.symm) = 0 :=
    (hI.eq_of_homotopic ⟨(Path.Homotopy.reflTransSymm q).symm⟩).trans (hI.refl x)
  rw [hI.trans, hI.trans] at h1
  rw [hI.trans] at h2
  have h3 : A.symm (curveClass c) = Additive.ofMul (Abelianization.of (fromPath ⟦γ⟧)) :=
    A.symm_apply_eq.2 (curveClass_eq_hurewicz ⟨q, hc⟩)
  show MonoidHom.toAdditiveLeft (Abelianization.lift h) (A.symm (curveClass c)) = _
  rw [h3]
  show I x x γ = _
  rw [← h1, add_left_comm, add_comm (I _ _ q.symm), h2, add_zero]

end TopologicalRecursion
