import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Links3.Proofs.Skein.Thickening
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.AlgebraMap
import Canon.Skein.TraceHom

/-!
# The trace homomorphism of a representation

A representation `ρ` of the fundamental group of a surface gives a homomorphism from its skein
algebra at `A = -1` to the ring of coefficients, a link going to the product of the negated traces
of its components.  The version `Canon.Skein.traceHom` of some proofs agrees with the published
`Skein.SkeinAlgebra.traceHom`.

## Main results

* `Published3.Links.loopRepresents_iff_representsLoop`: the elements of the fundamental group that
  represent a closed curve are the same for both.
* `Published3.Links.traceHom_eq`: the trace homomorphisms agree.
-/

open Set Function
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Published3.Links

open FundamentalGroup

/-- **Free loops.**  An element of the fundamental group represents the closed curve `γ`, a map of
the circle, exactly when it represents `t ↦ γ (exp (2πit))` as a curve of period one. -/
theorem loopRepresents_iff_representsLoop {X : Type*} [TopologicalSpace X] {x₀ : X}
    (g : FundamentalGroup X x₀) (γ : C(Circle, X)) :
    Canon.LoopRepresents (fun t => γ (Circle.exp (2 * Real.pi * t))) g ↔ RepresentsLoop g γ := by
  have hγ : Canon.LoopRepresents (fun t => γ (Circle.exp (2 * Real.pi * t))) (circleClass γ) := by
    have h0 : γ (Circle.exp (2 * Real.pi * 0)) = γ 1 := by simp
    have key : ∀ {y : X} (h : y = γ 1), Path.Homotopic.Quotient.mk (circleLoop γ) =
        .mk ((((Path.refl (γ 1)).cast rfl h).trans ((circleLoop γ).cast h h)).trans
          ((Path.refl (γ 1)).cast rfl h).symm) := by
      rintro _ rfl
      exact Quotient.sound ⟨((Path.Homotopy.transRefl _).trans (Path.Homotopy.reflTrans _)).symm⟩
    exact ⟨(circleLoop γ).cast h0 h0, (Path.refl _).cast rfl h0, fun t => rfl,
      congrArg fromPath (key h0)⟩
  have key : ∀ q : Path x₀ (γ 1), Canon.LoopRepresents (fun t => γ (Circle.exp (2 * Real.pi * t)))
      (fundamentalGroupMulEquivOfPath q.symm (circleClass γ)) := fun q => hγ.mulEquivOfPath q.symm
  constructor
  · intro h
    obtain ⟨-, p, -, -⟩ := id h
    exact ((representsLoop_mulEquivOfPath_iff _).2 (representsLoop_circleClass γ)).iff_isConj.2
      ((key (p.cast rfl (by simp))).isConj h)
  · rintro ⟨q, hq⟩
    have := key q
    rwa [circleClass, ← hq, fundamentalGroupMulEquivOfPath_symm_apply] at this

open Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] [BoundarylessManifold I F] [PathConnectedSpace F]

/-- **Trace homomorphisms.**  Let `F` be a connected oriented surface without boundary.  The skein
algebra of `F` at `A = -1` that is made from curves with vector fields in `F × (0, 1)` is isomorphic
to the published one by a map that sends the class of a link to that of every thickening, once the
link is carried to `F × ℝ` by an increasing change of height.  For every representation `ρ` of the
fundamental group of `F` in `SL₂(ℂ)` this isomorphism carries the trace homomorphism
`Canon.Skein.traceHom` of `ρ` to the published `Skein.SkeinAlgebra.traceHom`.  The first is also
defined for representations over other commutative rings. -/
theorem traceHom_eq (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I F) :
    ∃ Ψ : Canon.SkeinAlgebra o.toOther ℂ (-1) ≃ₐ[ℂ] Skein.SkeinAlgebra o ℂ (-1),
      (∀ (L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval))
        (K : Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)),
        IsThickening (L.map contMDiff_fromThickening fromThickening_injective
          injective_mfderiv_fromThickening) K →
        Ψ (Canon.SkeinAlgebra.mk o.toOther ℂ (-1) L) = Skein.SkeinModule.mk _ ℂ (-1) K) ∧
      ∀ (x : F) (ρ : FundamentalGroup F x →* SL(2, ℂ)) (u : Canon.SkeinAlgebra o.toOther ℂ (-1)),
        Skein.SkeinAlgebra.traceHom hE o x ρ (Ψ u) = Canon.Skein.traceHom ρ o.toOther u := by
  refine ⟨skeinAlgebraEquiv ℂ (-1) o hE, fun L K h => skeinAlgebraEquiv_mk ℂ (-1) o hE L K
    h.linkClass_eq, fun x ρ u => ?_⟩
  let Ψ := skeinAlgebraEquiv ℂ (-1) o hE
  suffices h : Skein.SkeinAlgebra.traceHom hE o x ρ =
      (Canon.Skein.traceHom ρ o.toOther).comp Ψ.symm.toAlgHom by
    rw [h]
    exact congrArg _ (Ψ.symm_apply_apply u)
  have hu := Skein.SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hE o x ρ
  refine hu.unique (Classical.choose_spec hu.exists) ?_
  rintro K c γ ⟨b, hb, hK, hc⟩ hγ
  let L₁ := bandLink hb.isBandGerm
  let L := L₁.map contMDiff_toThickening toThickening_injective
    (isOrientationPreserving_toThickening o).injective_mfderiv
  have hL : Ψ.symm (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ (-1) K) =
      Canon.SkeinAlgebra.mk o.toOther ℂ (-1) L := by
    have hK₁ : IsThickening L₁ (K : Set (F × ℝ)) := ⟨b, hb, hK, fun i t => ⟨1, one_pos, rfl⟩⟩
    exact Ψ.symm_apply_eq.2 (skeinAlgebraEquiv_mk ℂ (-1) o hE L K
      ((thickeningClass_map_toThickening o L₁).trans hK₁.linkClass_eq)).symm
  refine (congrArg (Canon.Skein.traceHom ρ o.toOther) hL).trans
    ((Canon.Skein.traceHom_mk ρ o.toOther L (fun _ => γ) fun i => ?_).trans (Fin.prod_univ_one _))
  have h := (loopRepresents_iff_representsLoop γ _).2 hγ
  rwa [show (fun t => (ContinuousMap.fst.comp c) (Circle.exp (2 * Real.pi * t))) =
    fun t => (L.curve i t).1 from funext fun t => congrArg Prod.fst (hc i t)] at h

end Published3.Links
