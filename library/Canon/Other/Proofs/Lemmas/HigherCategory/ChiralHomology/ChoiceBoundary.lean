import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Choices
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Choices over the boundary of a simplex

The map from choices to framed bordisms lifts against all monomorphisms as soon as compatible
choices over the proper faces of a family of bordisms extend to the family.
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Bordism

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} {V : PieceValues n S} {m : SegalGamma}
  {k : MultiSimplex n}

/-- Choices over the proper faces of a family of bordisms, compatible with restriction. -/
structure BoundaryChoice (V : PieceValues n S) {a : SimplexCategory}
    (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a) where
  /-- The choice over a face. -/
  choice : ∀ {a' : SimplexCategory} (u : a' ⟶ a), ¬ Function.Surjective u.toOrderHom →
    Choice V m k a'
  fst_eq : ∀ {a' : SimplexCategory} (u : a' ⟶ a) (hu : ¬ Function.Surjective u.toOrderHom),
    (choice u hu).1 = b.reindex some (fun _ ↦ OrderHom.id) u
  reindex_choice : ∀ {a' a'' : SimplexCategory} (u : a' ⟶ a) (v : a'' ⟶ a')
    (hu : ¬ Function.Surjective u.toOrderHom) (hv : ¬ Function.Surjective (v ≫ u).toOrderHom),
    (choice u hu).reindex (𝟙 m) (𝟙 k) v = choice (v ≫ u) hv

namespace choices

/-- The map from choices to bordisms lifts against all monomorphisms when choices over the proper
faces extend. -/
theorem rlp_forget_app_of_exists
    (h : ∀ {m : SegalGamma} {k : MultiSimplex n} (q : ℕ)
      (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) ⦋q⦌)
      (c : BoundaryChoice V b), ∃ C : Choice V m k ⦋q⦌, C.1 = b ∧
        ∀ {a' : SimplexCategory} (u : a' ⟶ ⦋q⦌) (hu : ¬ Function.Surjective u.toOrderHom),
          C.reindex (𝟙 m) (𝟙 k) u = c.choice u hu)
    (A : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((forget V).app A) := by
  obtain ⟨m, k⟩ := A
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨q⟩
  refine ⟨fun {σ β} sq ↦ ?_⟩
  let b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k.unop i).len) ⦋q⦌ :=
    (SSet.yonedaEquiv β).down
  have hmem : ∀ {a' : SimplexCategory} (u : a' ⟶ ⦋q⦌), ¬ Function.Surjective u.toOrderHom →
      (SSet.stdSimplex.objEquiv.{u}.symm u : (Δ[q] : SSet.{u}).obj (op a')) ∈
        (∂Δ[q] : SSet.Subcomplex.{u} _).obj (op a') := fun {a'} u hu ↦ by
    obtain ⟨j, hj⟩ := not_forall.1 hu
    exact (SSet.mem_boundary_iff_notMem_range (d := a'.len) _).2
      ⟨j, fun ⟨i, hi⟩ ↦ hj ⟨i, hi⟩⟩
  let c : BoundaryChoice V b :=
    { choice := fun {a'} u hu ↦ σ.app (op a') ⟨_, hmem u hu⟩
      fst_eq := fun {a'} u hu ↦ by
        have hw := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op a')) ⟨_, hmem u hu⟩
        have key := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv β) u
        rw [Equiv.symm_apply_apply] at key
        exact (congrArg ULift.down hw).trans (congrArg ULift.down key)
      reindex_choice := fun {a' a''} u v hu hv ↦
        (NatTrans.naturality_apply σ v.op ⟨_, hmem u hu⟩).symm }
  obtain ⟨C, hC, hC'⟩ := h q b c
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm C, ?_, ?_⟩
  · refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ ↦ ?_)
    obtain ⟨u, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
    have hu : ¬ Function.Surjective u.toOrderHom := fun hs ↦ by
      obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range (d := d.unop.len) _).1 hx
      exact hj (hs j)
    exact (hC' u hu)
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    exact congrArg ULift.up hC

end choices

end Canon.Bordism
