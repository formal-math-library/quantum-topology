/-
The bimodule of diagrams with crossing red strands before and after the local relations.
-/
import Canon.KLR.BraidingBimodule
import Canon.Lemmas.KLR.StendhalDiagramAlgebra

/-!
# The two bimodules of diagrams with crossing red strands

The span `KLR.WStendhalModule.bimodule` of the diagrams is a bimodule over diagrams up to isotopy,
and `KLR.LocalWQuotient.bimodule` one over diagrams modulo local relations.  The second is the
quotient of the first, along the quotient maps of the two algebras.
-/

open KLR
open scoped TensorProduct

universe u v

namespace SharedLemmasB.StendhalQuotient

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) (ν : Multiset I)

/-- The local relations are imposed on the scalars, at the top and at the bottom. -/
noncomputable def scalars :
    StendhalDiagramAlgebra.Block k lam ν ⊗[k] (StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ
      →ₐ[k] StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ :=
  Algebra.TensorProduct.map (StendhalDiagramAlgebra.toStendhal k lam Q)
    (AlgHom.op (StendhalDiagramAlgebra.toStendhal k (lam ∘ ⇑w⁻¹) Q))

variable {Q lam w ν}

/-- Stacking on the top, before and after the local relations. -/
theorem mk_topAction (a : StendhalDiagramAlgebra.Block k lam ν) (x : WStendhalModule k lam w ν) :
    (LocalWQuotient.mk (WStendhalModule.topAction k lam w ν a x) : LocalWQuotient Q lam w ν) =
      LocalWQuotient.topAction Q lam w ν (StendhalDiagramAlgebra.toStendhal k lam Q a)
        (LocalWQuotient.mk x) := by
  obtain ⟨p, rfl⟩ := StendhalDiagramAlgebra.mk_surjective k lam a
  rw [StendhalDiagramAlgebra.toStendhal_mk, LocalWQuotient.topAction_mk]
  refine congrArg LocalWQuotient.mk (LinearMap.congr_fun ?_ x)
  exact RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- Attaching at the bottom, before and after the local relations. -/
theorem mk_bottomAction (b : StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)
    (x : WStendhalModule k lam w ν) :
    (LocalWQuotient.mk ((WStendhalModule.bottomAction k lam w ν b).unop x) :
        LocalWQuotient Q lam w ν) =
      (LocalWQuotient.bottomAction Q lam w ν
        (StendhalDiagramAlgebra.toStendhal k (lam ∘ ⇑w⁻¹) Q b)).unop (LocalWQuotient.mk x) := by
  obtain ⟨p, rfl⟩ := StendhalDiagramAlgebra.mk_surjective k _ b
  rw [StendhalDiagramAlgebra.toStendhal_mk, LocalWQuotient.bottomAction_mk]
  refine congrArg LocalWQuotient.mk (LinearMap.congr_fun (congrArg MulOpposite.unop ?_) x)
  exact RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- Both actions at once, before and after the local relations. -/
theorem mk_action
    (r : StendhalDiagramAlgebra.Block k lam ν ⊗[k]
      (StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ) (x : WStendhalModule k lam w ν) :
    (LocalWQuotient.mk (WStendhalModule.action k lam w ν r x) : LocalWQuotient Q lam w ν) =
      LocalWQuotient.action Q lam w ν (scalars Q lam w ν r) (LocalWQuotient.mk x) := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a b => exact (mk_topAction a _).trans (congrArg _ (mk_bottomAction b.unop x))
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

variable (Q lam w ν) in
/-- **The second bimodule is a quotient of the first**: taking classes is additive, onto and
compatible with both actions, along the quotient maps of the two algebras, and the combinations of
diagrams that go to zero are those of the local relations. -/
theorem exists_quotientMap :
    ∃ f : WStendhalModule.bimodule k lam w ν →+ LocalWQuotient.bimodule Q lam w ν,
      Function.Surjective f ∧ (∀ r x, f (r • x) = scalars Q lam w ν r • f x) ∧
        ∀ x : WStendhalModule k lam w ν,
          f x = 0 ↔ x ∈ WStendhalDiagram.localRelationSpan Q lam w ν :=
  let f : WStendhalModule k lam w ν →+ LocalWQuotient Q lam w ν := LocalWQuotient.mk.toAddMonoidHom
  have h : Function.Surjective f := Submodule.mkQ_surjective _
  ⟨f, h, mk_action, fun _ => Submodule.Quotient.mk_eq_zero _⟩

end SharedLemmasB.StendhalQuotient
