/-
The sign of the paths of positive matrices of size three.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.Skein.FrameSign.Basic
import Canon.Lemmas.SpinTQFT.Rigid.HomotopicCircleLoops
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.PuncturedSpace
import Canon.Manifold.SpinStructure

/-!
# The sign of the paths of positive matrices of size three

The homomorphism `Skein.FrameSign.spin`, closed up by chosen paths, is a transport on the paths
of real `3 × 3` matrices of positive determinant.  It is `-1` on every loop that turns two
columns, or two rows, once around, as the space is connected.

## Main result

* `Matrix.exists_transport_detPos`
-/

noncomputable section

namespace Matrix

/-- The transport of the paths of positive matrices of size three that is `-1` on the turns of
two columns and of two rows. -/
theorem exists_transport_detPos {n : ℕ} (hn : n = 3) :
    ∃ τ : PathTransport ↥(DetPos (Fin n)) ℤˣ,
      (∀ (A : ↥(DetPos (Fin n))) (i j : Fin n) (h : i ≠ j),
        τ.toFun (FundamentalGroup.circleLoop
          ((ContinuousMap.const Circle A) * rotationLoop i j h)) = -1) ∧
      ∀ (A : ↥(DetPos (Fin n))) (i j : Fin n) (h : i ≠ j),
        τ.toFun (FundamentalGroup.circleLoop
          (rotationLoop i j h * (ContinuousMap.const Circle A))) = -1 := by
  subst hn
  let X := ↥(DetPos (Fin 3))
  let e : ℤˣ ≃* ℤˣᵐᵒᵖ :=
    { MulOpposite.opEquiv with map_mul' := fun a b => congrArg MulOpposite.op (mul_comm a b) }
  let τ : PathTransport X ℤˣ :=
    PathTransport.ofMonoidHom (e.toMonoidHom.comp Skein.FrameSign.spin)
  have hright : ∀ (A : X) (i j : Fin 3) (h : i ≠ j),
      τ.toFun (FundamentalGroup.circleLoop
        ((ContinuousMap.const Circle A) * rotationLoop i j h)) = -1 := by
    intro A i j h
    let γ : C(Circle, X) := (ContinuousMap.const Circle A) * rotationLoop i j h
    let q : Path (1 : X) (γ 1) := PathConnectedSpace.somePath 1 (γ 1)
    let g := (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop γ)))
    have hg : FundamentalGroup.RepresentsLoop g (Skein.FrameSign.turn A i j h) :=
      ⟨q, MulEquiv.apply_symm_apply _ _⟩
    show (e (Skein.FrameSign.spin _)).unop = -1
    refine (Eq.trans ?_ (Skein.FrameSign.spin_eq_neg_one hg))
    rfl
  refine ⟨τ, hright, fun A i j h => ?_⟩
  obtain ⟨P⟩ := PathConnectedSpace.joined (X := X) A 1
  let F : ((rotationLoop i j h) * (ContinuousMap.const Circle A) : C(Circle, X)).Homotopy
      ((ContinuousMap.const Circle 1) * rotationLoop i j h) :=
    { toFun := fun p => rotationLoop i j h p.2 * P p.1
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp }
  exact (τ.toFun_circleLoop_eq_of_homotopic F).trans (hright 1 i j h)

end Matrix

end
