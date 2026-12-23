import Canon.Lemmas.StatementNotions.Supercohomology.Loops.TotalSpace

/-!
# The classes of families of supercohomology cocycles form a Kan fibration

A family of supercohomology cocycles with a given class is translated into any other by exactly one
cocycle.  The cocycles form a Kan complex, so the map that takes a family to its class is a Kan
fibration.

## Main results

* `StatementNotions.fibration_toClassSpace`: this statement.
-/

open CategoryTheory Simplicial Opposite HigherFusion HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace StatementNotions

open Supersimplex TotalSimplex

/-- The translate of a family by a cocycle, whose trivialisation of the twist is adapted to that of
the family. -/
noncomputable def TotalSimplex.act {ι : Type} (y : Supersimplex ι) (x : TotalSimplex ι) :
    TotalSimplex ι :=
  smul (withParity x.parity y) x (parity_withParity _ _).symm

theorem TotalSimplex.act_eq_smul {ι : Type} (y : Supersimplex ι) (x : TotalSimplex ι)
    (h : x.parity = y.parity) : act y x = smul y x h := by
  have h' : withParity x.parity y = y := by rw [h, withParity_parity]
  unfold act
  congr 1

theorem TotalSimplex.eq_of_act_eq {ι : Type} [Nonempty ι] {y y' : Supersimplex ι}
    {x : TotalSimplex ι} (h : x.parity = y.parity) (h' : x.parity = y'.parity)
    (e : act y x = act y' x) : y = y' :=
  eq_of_smul_eq ((act_eq_smul y x h).symm.trans (e.trans (act_eq_smul y' x h')))

theorem TotalSimplex.pullback_act {ι κ : Type} (φ : κ → ι) (y : Supersimplex ι)
    (x : TotalSimplex ι) : TotalSimplex.pullback φ (act y x) =
      act (Supersimplex.pullback φ y) (TotalSimplex.pullback φ x) := rfl

variable {K L : SSet.{0}}

/-- The translates of a map to the space of families by a map to the space of cocycles. -/
noncomputable def actMap (y : K ⟶ supercohomologySpace.X) (x : K ⟶ totalSpace.X) :
    K ⟶ totalSpace.X where
  app n := ↾fun s => act (ι := Fin (n.unop.len + 1)) (y.app n s) (x.app n s)
  naturality m n θ := by
    ext s
    refine Eq.trans ?_ (pullback_act θ.unop.toOrderHom _ _).symm
    exact congrArg₂ (act (ι := Fin (n.unop.len + 1))) (NatTrans.naturality_apply y θ s)
      (NatTrans.naturality_apply x θ s)

theorem actMap_comp_toClassSpace (y : K ⟶ supercohomologySpace.X) (x : K ⟶ totalSpace.X) :
    actMap y x ≫ toClassSpace.hom = x ≫ toClassSpace.hom := by
  ext n s
  exact mk_smul _ _ (parity_withParity _ _).symm

/-- Two maps with the same classes are translates. -/
theorem exists_actMap_eq {x x' : K ⟶ totalSpace.X}
    (h : x ≫ toClassSpace.hom = x' ≫ toClassSpace.hom) : ∃ y, actMap y x = x' := by
  choose y hy e using fun (n : SimplexCategoryᵒᵖ) (s : K.obj n) =>
    exists_smul_eq (congrArg (fun f => f.app n s) h)
  have e' (n s) : act (ι := Fin (n.unop.len + 1)) (y n s) (x.app n s) = x'.app n s :=
    (act_eq_smul _ _ (hy n s)).trans (e n s)
  refine ⟨{ app := fun n => ↾(y n), naturality := fun n m θ => ?_ }, ?_⟩
  · ext s
    have hx : x.app m (K.map θ s) = TotalSimplex.pullback θ.unop.toOrderHom (x.app n s) :=
      NatTrans.naturality_apply x θ s
    have hx' : x'.app m (K.map θ s) = TotalSimplex.pullback θ.unop.toOrderHom (x'.app n s) :=
      NatTrans.naturality_apply x' θ s
    refine eq_of_act_eq (x := x.app m (K.map θ s)) (hy m _) ?_ ?_
    · rw [hx]
      exact congrArg (fun p a b => p (θ.unop.toOrderHom a) (θ.unop.toOrderHom b)) (hy n s)
    · exact (e' m _).trans (hx'.trans ((congrArg (TotalSimplex.pullback _) (e' n s).symm).trans
        ((pullback_act _ _ _).trans (congrArg (act _) hx.symm))))
  · ext n s
    exact e' n s

/-- **The map that takes a family of cocycles to its class is a Kan fibration.** -/
theorem fibration_toClassSpace : Fibration toClassSpace.hom := by
  refine (fibration_iff _).2 fun X Y j hj => ?_
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : Δ[m + 1] ⟶ totalSpace.X, d ≫ toClassSpace.hom = b := by
    obtain ⟨d, hd⟩ : ∃ d : totalSpace.X _⦋m + 1⦌, toClassSpace.hom.app _ d = SSet.yonedaEquiv b :=
      Quotient.exists_rep _
    refine ⟨SSet.yonedaEquiv.symm d, SSet.yonedaEquiv.injective ?_⟩
    refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ hd)
    exact congrArg (toClassSpace.hom.app _) (Equiv.apply_symm_apply _ d)
  obtain ⟨y, hy⟩ := exists_actMap_eq (x := Λ[m + 1, k].ι ≫ d) (x' := a)
    (by rw [Category.assoc, hd, sq.w])
  have := kanComplex_supercohomologySpace
  obtain ⟨σ, rfl⟩ := SSet.KanComplex.hornFilling y
  exact ⟨⟨⟨actMap σ d, hy, (actMap_comp_toClassSpace _ _).trans hd⟩⟩⟩

end StatementNotions
