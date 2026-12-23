/-
The classes of loops in the first homology of a space.
-/
import Canon.Lemmas.Goldman.Loops.FreeClass
import Canon.Lemmas.Manifold.LinkingFormPieces
import Canon.Lemmas.SingularCohomology.LoopClassKronecker
import Canon.FurtherTheorems.Hurewicz

/-!
# The homology class of a loop

The homology class of a loop is natural and depends on the free homotopy class only, and the value
of a first cohomology class on it is the value of a cocycle on the loop.  The classes of loops span
the first homology of a compact space which is locally path-connected.

## Main results

* `FurtherTheorems.loopHomologyClass_eq_of_freeClassOf_eq`: freely homotopic loops are homologous.
* `FurtherTheorems.span_loopHomologyClass_eq_top`: loops span the first homology.
-/

open AlgebraicTopology CategoryTheory Goldman Set SingularHomology

noncomputable section

namespace FurtherTheorems

variable {X : Type} [TopologicalSpace X]

/-- The value of a first cohomology class on the homology class of a loop is the value of a cocycle
on the loop. -/
theorem kronecker_loopHomologyClass {x : X} (γ : Path x x) (v : singularCohomologyB ℤ X ℤ 1) :
    singularCohomologyB.kronecker ℤ X ℤ 1 v (loopHomologyClass (.mk γ)) =
      singularCohomologyB.evalLoop ℤ ℤ γ v := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq v
  rw [loopHomologyClass_eq_loopClass]
  exact singularCohomologyB.kronecker_mk_loopClass φ γ

/-- The homology class of the image of a loop. -/
theorem map_loopHomologyClass {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) {x : X} {y : Y}
    (γ : Path x x) (δ : Path y y) (h : ∀ t, f (γ t) = δ t) :
    integralH1.map f (loopHomologyClass (.mk γ)) = loopHomologyClass (.mk δ) := by
  obtain rfl : f x = y := by simpa using h 0
  obtain rfl : γ.map f.continuous = δ := Path.ext (funext h)
  rw [loopHomologyClass_eq_loopClass, loopHomologyClass_eq_loopClass]
  exact Hurewicz.loopClass_map (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv f x
    (Additive.ofMul (FundamentalGroup.fromPath (.mk γ)))

/-- Loops in one free homotopy class have the same homology class. -/
theorem loopHomologyClass_eq_of_freeClassOf_eq {x y : X} {a : Path.Homotopic.Quotient x x}
    {b : Path.Homotopic.Quotient y y} (h : freeClassOf a = freeClassOf b) :
    loopHomologyClass a = loopHomologyClass b := by
  obtain ⟨e, rfl⟩ := exists_conj_of_freeClassOf_eq h
  induction e using Path.Homotopic.Quotient.ind with | mk e =>
  have h1 := Hurewicz.loopClass_fundamentalGroupMulEquivOfPath
    (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv e.symm
    (Additive.ofMul (FundamentalGroup.fromPath a))
  rw [loopHomologyClass_eq_loopClass, loopHomologyClass_eq_loopClass]
  have h2 : FundamentalGroup.fundamentalGroupMulEquivOfPath e.symm (FundamentalGroup.fromPath a) =
      FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk e).trans a).trans
        (Path.Homotopic.Quotient.mk e).symm) := by
    rw [Path.Homotopic.Quotient.trans_assoc]
    show ((Path.Homotopic.Quotient.mk e.symm.symm).trans
      (a.trans (Path.Homotopic.Quotient.mk e.symm))) = _
    rw [Path.symm_symm]
    rfl
  rw [← h2]
  exact h1.symm

variable (X) in
/-- The first homology of a compact space that is locally path-connected is spanned by the classes
of loops. -/
theorem span_loopHomologyClass_eq_top [CompactSpace X] [LocallyPathConnectedSpace X] :
    Submodule.span ℤ (range fun p : Σ x : X, Path.Homotopic.Quotient x x =>
      loopHomologyClass p.2) = ⊤ := by
  have := finite_of_compact_of_discrete (X := ConnectedComponents X)
  have := Fintype.ofFinite (ConnectedComponents X)
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨w, rfl⟩ := exists_eq_sum_map_connectedComponents y
  refine Submodule.sum_mem _ fun a _ => Submodule.subset_span ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  have : PathConnectedSpace (componentOpens (x : ConnectedComponents X)) := by
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    show IsPathConnected (ConnectedComponents.mk ⁻¹' {(x : ConnectedComponents X)})
    rw [connectedComponents_preimage_singleton, ← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent
  obtain ⟨p, hp⟩ := Hurewicz.loopClass_surjective (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv (⟨x, rfl⟩ : componentOpens (x : ConnectedComponents X)) (w x)
  have h := Hurewicz.loopClass_map (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    (⟨Subtype.val, continuous_subtype_val⟩ : C(componentOpens (x : ConnectedComponents X), X))
    ⟨x, rfl⟩ p
  exact ⟨⟨x, _⟩, (loopHomologyClass_eq_loopClass _).trans (h.symm.trans (by rw [hp]))⟩

end FurtherTheorems
