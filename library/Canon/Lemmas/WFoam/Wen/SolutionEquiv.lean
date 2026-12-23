import Canon.Lemmas.WFoam.Wen.FromExpansion

/-!
# The bijection of expansions of w-tangled foams with even solutions

The group-like, v-small homomorphic expansions of w-tangled foams with trivial value on the wen
correspond one to one to the solutions of the Kashiwara–Vergne problem with even Duflo function,
as soon as every such solution has an expansion. This is the second part of Theorem 4.8 of
Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*.

## Main results

* `WFoamB.exists_equiv_evenSolutions`.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace

variable {K : Type*} [Field K] [CharZero K]

/-- **The bijection**, if every even solution has a corresponding expansion: the series on the
cap is half the Duflo function, and every other series with the same exponential of wheels on
the cap has the same coefficients from degree two on. -/
theorem exists_equiv_evenSolutions
    (hex : ∀ {L : tder K 2}, IsSolution L → ∀ {a : PowerSeries K}, IsDufloFunction L a →
      PowerSeries.evalNegHom a = a →
      ∃ Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace K false α m,
        IsHomomorphicExpansion K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K false (Z α x)) ∧
          IsVSmall K false Z ∧ IsWenValue K Z 1 ∧ Corresponds K false Z (L, a)) :
    ∃ e : {Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace K false α m //
          IsHomomorphicExpansion K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K false (Z α x)) ∧
            ArrowSpace.IsVSmall K false Z ∧ ArrowSpace.IsWenValue K Z 1} ≃
        {p : tder K 2 × PowerSeries K // IsSolution p.1 ∧ IsDufloFunction p.1 p.2 ∧
          PowerSeries.constantCoeff p.2 = 0 ∧ PowerSeries.evalNegHom p.2 = p.2},
      ∀ Z, ∃ (V : Series K 2) (c : Ass K (Fin 1)),
        IsVertexValue K false Z.1 V ∧ IsVertexTangentialAut V (e Z).1.1 ∧
          IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1))
            (exp (wheelsOfTr (tr.mk c))) (capValue K false Z.1) ∧
          (∀ c' : Ass K (Fin 1),
            IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1))
              (exp (wheelsOfTr (tr.mk c'))) (capValue K false Z.1) →
              ∀ k, 2 ≤ k → component (FreeAlgebra.gradedPart K (Fin 1)) k c' =
                component (FreeAlgebra.gradedPart K (Fin 1)) k c) ∧
          ∀ k, PowerSeries.coeff k (e Z).1.2 • FreeAlgebra.ι K (0 : Fin 1) ^ k =
            (2 : K) • component (FreeAlgebra.gradedPart K (Fin 1)) k c := by
  have hfwd := fun Z : {Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace K false α m //
      IsHomomorphicExpansion K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K false (Z α x)) ∧
        ArrowSpace.IsVSmall K false Z ∧ ArrowSpace.IsWenValue K Z 1} =>
    Z.2.1.exists_corresponds_solution Z.2.2.1 Z.2.2.2.1
  choose p hp hsol ha h0 heven using hfwd
  refine ⟨Equiv.ofBijective (fun Z => ⟨p Z, hsol Z, ha Z, h0 Z, heven Z⟩)
    ⟨fun Z Z' h => Subtype.ext ?_, fun q => ?_⟩, fun Z => ?_⟩
  · have e : p Z = p Z' := congrArg Subtype.val h
    exact (hp Z).left_unique_wTF (e ▸ hp Z') Z.2.1 Z'.2.1 Z.2.2.1 Z'.2.2.1 Z.2.2.2.1 Z'.2.2.2.1
      Z.2.2.2.2 Z'.2.2.2.2
  · obtain ⟨Z, hZ, hg, hv, hw, hc⟩ := hex q.2.1 q.2.2.1 q.2.2.2.2
    exact ⟨⟨Z, hZ, hg, hv, hw⟩, Subtype.ext
      ((hp ⟨Z, hZ, hg, hv, hw⟩).right_unique_wTF hc (ha _) q.2.2.1)⟩
  · obtain ⟨V, c, hV, hL, hC, hc⟩ := hp Z
    refine ⟨V, c, hV, hL, hC, fun c' hc' k hk => ?_, hc⟩
    exact smul_right_injective _ (two_ne_zero' K)
      ((Z.2.1.coeff_smul_eq_two_smul_component Z.2.2.1 Z.2.2.2.1 hV hL (ha Z) hc' hk).symm.trans
        (hc k))

end WFoamB
