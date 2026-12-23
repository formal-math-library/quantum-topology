import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnderlyingObjects
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.AlgebraLimits

/-!
# Underlying objects detect invertible maps of bimodules

A map of composite algebras is invertible if its values at the letters are.  The letters over the
ends belong to the algebras at the ends, so a map of bimodules that does not change the ends is
invertible if the map of underlying objects is.

## Main results

* `Supplements.isInvertibleEdge_of_letters`
* `Supplements.isInvertibleEdge_of_underlyingObjects`
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat ComparisonTheorems.CompositeAlgebra

noncomputable section

namespace Supplements

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}

/-- A map of composite algebras is invertible if its values at the letters are. -/
theorem isInvertibleEdge_of_letters (hp : IsDeltaMonoidal n p)
    {s t : (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) _⦋0⦌} (ε : SSet.Edge s t)
    (h : ∀ c : DeltaN.corolla.{u} n ⟶ DeltaN.of I,
      C.IsInvertibleEdge ((SSet.evalAt C (corollaVertex c).1).app _ ε.edge.1)) :
    IsInvertibleEdge ε := by
  let p' : C ⟶ nerve (DeltaN.{u} n)ᵒᵖ := p
  have : SSet.InnerFibration p' := hp.isCoCartesianFibration.1
  have hε := eq_σ_of_mem_fibre ε.edge.2.1
  refine isInvertibleEdge_sections (p := p') (u := NDelta.overProj.{u} I) _ ε hε
    (fun a ha hv => ⟨?_, fun v => ?_⟩) fun b => ?_
  · exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, ha.symm⟩
  · rcases hv v with e | e
    · exact Eq.mpr (congrArg (· ∈ _) e) ((vertex_mem_fullSubcomplex_iff _).1 s.2.2)
    · exact Eq.mpr (congrArg (· ∈ _) e) ((vertex_mem_fullSubcomplex_iff _).1 t.2.2)
  · obtain ⟨⟨b⟩, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨F, hF, hE⟩ := hp.segal b.left.shape
    let g (c : DeltaN.Cell b.left.shape) :
        Over.mk (DeltaN.cellHom.{u} b.left.shape c ≫ b.hom) ⟶ b :=
      Over.homMk (DeltaN.cellHom.{u} b.left.shape c) rfl
    have hcc (w : (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) _⦋0⦌)
        (c : DeltaN.Cell b.left.shape) : IsCoCartesianEdge p
          (((homVertexEquiv _ C).symm w.1).app _ (nerve.edgeMk (g c).op).edge) :=
      ((vertex_mem_fullSubcomplex_iff _).1 w.2.2).2.2.1.2 _
        (isCoCartesianEdge_nerveMap_over_forget_op _ (g c).op)
        ((congrArg NDelta.IsInertEdge
          (CategoryTheory.nerveMap_app_mk₁ (Over.forget (DeltaN.of.{u} I)).op (g c).op)).mpr
            (DeltaN.isInert_cellHom b.left.shape c))
    refine isInvertibleEdge_evalAt_of_segal (u := NDelta.overProj.{u} I)
      (ε.map (predAlg p (DeltaAlg.IsComposite p) I).ι) hε (fun c => nerve.edgeMk (g c).op) F
      (fun c => ?_) hE (hcc s) (hcc t) fun c => h _
    have e : (nerve.edgeMk (g c).op).map (NDelta.overProj.{u} I) =
        NDelta.cellEdge b.left.shape c := SSet.Edge.ext
      (CategoryTheory.nerveMap_app_mk₁ (Over.forget (DeltaN.of.{u} I)).op (g c).op)
    exact e ▸ hF c

/-- **A map of bimodules is invertible if it is so at the ends and on underlying objects.** -/
theorem isInvertibleEdge_of_underlyingObjects (hp : IsDeltaMonoidal n p)
    (hP : PredStable p (DeltaAlg.IsComposite p))
    {s t : (predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋1⦌) : SSet.{u}) _⦋0⦌}
    (ε : SSet.Edge s t)
    (h : ∀ i : Fin 2, IsInvertibleEdge
      (ε.map (restrAlg hP ((lastShape n).map (SimplexCategory.δ i)))))
    (hε : IsInvertibleEdge (ε.map (underlyingObjects p))) : IsInvertibleEdge ε := by
  have := hp.isCoCartesianFibration.1
  have : SSet.Quasicategory (NDelta.{u} n) := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory C := SSet.quasicategory_of_innerFibration p
  refine isInvertibleEdge_of_letters hp ε fun c => ?_
  by_cases hc : ∃ (i : Fin 2) (c' : DeltaN.corolla.{u} n ⟶ DeltaN.of.{u} ((lastShape n).obj ⦋0⦌)),
      c' ≫ (DeltaN.lift.{u} n).map ((lastShape n).map (SimplexCategory.δ i)) = c
  · obtain ⟨i, c', rfl⟩ := hc
    exact (isInvertibleEdge_iff_edge _).1 ((h i).map ((predAlg p (DeltaAlg.IsComposite p)
      ((lastShape n).obj ⦋0⦌)).ι ≫ SSet.evalAt C (corollaVertex c').1))
  · let c₀ : CrossingLetter.{u} n := ⟨c, fun i c' e => hc ⟨i, c', e⟩⟩
    have e := (isInvertibleEdge_iff_edge _).1 (hε.map (Pi.π _ c₀ ≫ (deltaUnderlying n p).ι))
    have h₁ : underlyingObjects p ≫ Pi.π _ c₀ = compositeValue p _ (corollaVertex c).1 :=
      Pi.lift_π _ _
    have h₂ := congrArg (fun φ => φ.app _ ε.edge) h₁
    exact (congrArg (fun x : (deltaUnderlying n p : SSet.{u}) _⦋1⦌ => C.IsInvertibleEdge x.1)
      h₂).mp e

end Supplements

end
