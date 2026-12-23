/-
Uniformisations of a surface that differ from a given homeomorphism by a homotopy.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.FurtherProofs.LaszloTransport.MarkedDeck

/-!
# Uniformisations in a homotopy class

A homeomorphism of a closed surface onto a quotient of the upper half-plane that preserves the
orientation is homotopic to a diffeomorphism that takes two given points to two given points.

## Main results

* `LaszloTransport.exists_isSmoothUniformisation_homotopic`: the uniformisation.
-/

open FlatConnection LaszloRoute QuantumRep.SUn Set UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace LaszloTransport

variable {g : ℕ} {S : BordismB.ClosedOrientedManifold 2}

/-- **A uniformisation in the homotopy class of a homeomorphism**, with given images of two
points. -/
theorem exists_isSmoothUniformisation_homotopic (hS : Surface.IsOfType S.carrier g 0 0)
    {T : BordismB.ClosedOrientedManifold 2} {Γ : Subgroup SL(2, ℝ)} {P : ℂ → T.carrier}
    (hP : IsSmoothUniformisation T Γ P) (f : S.carrier ≃ₜ T.carrier)
    (hf : S.orientation.HomeomorphPreserves T.orientation f) {z w : ℂ} (hzw : P z ≠ P w)
    {p q : S.carrier} (hpq : p ≠ q) :
    ∃ (P' : ℂ → S.carrier) (φ : C(S.carrier, S.carrier)), IsSmoothUniformisation S Γ P' ∧
      (ContinuousMap.id S.carrier).Homotopic φ ∧ (∀ z, P' z = φ (f.symm (P z))) ∧
      P' z = p ∧ P' w = q := by
  have := hS.connectedSpace
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType T.orientation S.orientation
    (hS.of_homeomorph f) hS
  obtain ⟨d, hd, hiso⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough S.orientation
    (f := f.trans e.toHomeomorph) (Surface.mem_homeoGroup_empty (hf.trans_of_isInteriorPoint
      ((BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves e).1 he)
      fun _ _ => BoundarylessManifold.isInteriorPoint))
  have hd' := inv_mem hd
  let D : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier := ⟨d.symm.toEquiv, hd'.1.1.1, hd'.1.1.2.1⟩
  have hpair : ∀ {a b : S.carrier}, a ≠ b → Function.Injective ![a, b] := fun h => by
    simpa [Function.Injective, Fin.forall_fin_two] using ⟨h, h.symm⟩
  obtain ⟨ψ, hψ, hψo, hψi⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := 𝓡 2)
    (M := S.carrier) (by simp) (fun x => BoundarylessManifold.isInteriorPoint)
    (x := ![D (e (P z)), D (e (P w))]) (y := ![p, q])
    (hpair fun h => hzw (e.injective (D.injective h))) (hpair hpq)
  refine ⟨fun z => ψ (D (e (P z))), ⟨fun x => ψ (D (e (f x))), by fun_prop⟩,
    diffeomorph_comp (diffeomorph_comp (diffeomorph_comp hP e he) D hd'.1.1.2.2) ψ (hψo _), ?_,
    fun z => by simp, hψ 0, hψ 1⟩
  have h : ((ψ.toHomeomorph : C(S.carrier, S.carrier)).comp ((d⁻¹ : S.carrier ≃ₜ S.carrier) :
      C(S.carrier, S.carrier))).comp (d : C(S.carrier, S.carrier)) = ψ.toHomeomorph :=
    ContinuousMap.ext fun x => congrArg ψ (d.symm_apply_apply x)
  exact (Homeomorph.IsotopicThrough.homotopic
    (Surface.SmoothIsotopicThrough.isotopicThrough hψi)).trans
    (h ▸ (ContinuousMap.Homotopic.refl _).comp hiso.homotopic.symm)

end LaszloTransport
