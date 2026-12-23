import Canon.AlgebraicTopology.LoopSpace.Recognition

/-!
# The projection of a cylinder is a weak homotopy equivalence

* `ContinuousMap.isWeakHomotopyEquiv_snd_unitInterval`: the projection `I × X → X` is a weak
  homotopy equivalence.
-/

open scoped Topology.Homotopy ContinuousMap unitInterval

universe u

/-- The affine path `(1 - s) a + s b` between two points of the unit interval. -/
private def unitInterval.segment (s a b : I) : I :=
  ⟨(1 - (s : ℝ)) * a + (s : ℝ) * b, by
    have := s.2.1; have := s.2.2; have := a.2.1; have := a.2.2; have := b.2.1; have := b.2.2
    constructor <;> nlinarith⟩

/-- The projection of the cylinder `I × X` to `X` is a weak homotopy equivalence. -/
theorem ContinuousMap.isWeakHomotopyEquiv_snd_unitInterval (X : Type u) [TopologicalSpace X] :
    (ContinuousMap.snd : C(I × X, X)).IsWeakHomotopyEquiv := by
  refine ⟨⟨?_, ?_⟩, fun n p => ⟨?_, ?_⟩⟩
  · intro a b
    induction a using ZerothHomotopy.rec with
    | mk a =>
      induction b using ZerothHomotopy.rec with
      | mk b =>
        intro h
        obtain ⟨q⟩ := Quotient.exact h
        let r : Path a.1 b.1 :=
          { toFun := fun s => unitInterval.segment s a.1 b.1
            continuous_toFun := by unfold unitInterval.segment; fun_prop
            source' := Subtype.ext (by simp [unitInterval.segment])
            target' := Subtype.ext (by simp [unitInterval.segment]) }
        exact ZerothHomotopy.sound (r.prod q)
  · intro c
    induction c using ZerothHomotopy.rec with
    | mk x => exact ⟨ZerothHomotopy.mk (0, x), rfl⟩
  · intro a b
    refine Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) p)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) p) a b fun γ δ h => ?_
    obtain ⟨H⟩ := Quotient.exact h
    refine Quotient.sound ⟨{
      toFun := fun z => (unitInterval.segment z.1 (γ z.2).1 (δ z.2).1, H z)
      continuous_toFun := by
        have hγ : Continuous fun t => γ t := γ.1.continuous
        have hδ : Continuous fun t => δ t := δ.1.continuous
        unfold unitInterval.segment
        fun_prop
      map_zero_left := fun t => Prod.ext (Subtype.ext (by simp [unitInterval.segment]))
        (by rw [H.apply_zero]; rfl)
      map_one_left := fun t => Prod.ext (Subtype.ext (by simp [unitInterval.segment]))
        (by rw [H.apply_one]; rfl)
      prop' := fun s t ht => ?_ }⟩
    have h1 := H.eq_fst s ht
    have e1 : γ t = p := γ.2 t ht
    have e2 : δ t = p := δ.2 t ht
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (1 - (s : ℝ)) * (γ t).1 + (s : ℝ) * (δ t).1 = (γ.1 t).1
      rw [e1, e2, show (γ.1 t : I × X) = p from e1]
      ring
    · exact h1
  · intro c
    refine Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) p.2) c fun q => ?_
    refine ⟨Quotient.mk _ ⟨⟨fun t => (p.1, q t), by
        have hq : Continuous fun t => q t := q.1.continuous
        fun_prop⟩, fun t ht => Prod.ext rfl (q.2 t ht)⟩, ?_⟩
    exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => rfl))
