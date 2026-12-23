import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Lemmas.Topology.LoopSpaceComponents

/-!
# Weak homotopy equivalences: path components and homeomorphisms

* `ContinuousMap.IsWeakHomotopyEquiv.zerothHomotopyEquiv`: a weak homotopy equivalence induces a
  bijection between the sets of path components.
* `Homeomorph.isWeakHomotopyEquiv`: a homeomorphism is a weak homotopy equivalence.
-/

open scoped Topology.Homotopy ContinuousMap unitInterval

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A weak homotopy equivalence induces a bijection between the sets of path components. -/
noncomputable def ContinuousMap.IsWeakHomotopyEquiv.zerothHomotopyEquiv {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquiv) : ZerothHomotopy X ≃ ZerothHomotopy Y :=
  Equiv.ofBijective _ hf.1

/-- A homeomorphism is a weak homotopy equivalence. -/
theorem Homeomorph.isWeakHomotopyEquiv (e : X ≃ₜ Y) : (e : C(X, Y)).IsWeakHomotopyEquiv := by
  refine ⟨⟨?_, ?_⟩, fun n x => ⟨?_, ?_⟩⟩
  · intro a b
    induction a using ZerothHomotopy.rec with
    | mk a =>
      induction b using ZerothHomotopy.rec with
      | mk b =>
        intro h
        obtain ⟨p⟩ := Quotient.exact h
        exact ZerothHomotopy.sound ((p.map e.symm.continuous).cast
          (e.symm_apply_apply a).symm (e.symm_apply_apply b).symm)
  · intro c
    induction c using ZerothHomotopy.rec with
    | mk y =>
      exact ⟨ZerothHomotopy.mk (e.symm y), congrArg ZerothHomotopy.mk (e.apply_symm_apply y)⟩
  · intro a b
    refine Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun p q h => ?_
    obtain ⟨H⟩ := Quotient.exact h
    refine Quotient.sound ⟨{
      toFun := fun z => e.symm (H z)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp
      map_one_left := fun t => by simp
      prop' := fun s t ht => ?_ }⟩
    have h1 := H.eq_fst s ht
    simpa using congrArg e.symm h1
  · intro c
    refine Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) (e x)) c fun q => ?_
    refine ⟨Quotient.mk _ ⟨(e.symm : C(Y, X)).comp q.1, fun t ht => ?_⟩, ?_⟩
    · simp [q.2 t ht]
    · exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => by simp))
