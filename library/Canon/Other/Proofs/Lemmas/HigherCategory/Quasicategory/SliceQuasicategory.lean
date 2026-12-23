import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Full parts and slices of quasicategories

An inner horn has all vertices of the simplex, so fillers in a quasicategory of horns in a full
part lie in it; a slice over a vertex is a quasicategory, being right fibred over one.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- A full simplicial subset of a quasicategory is a quasicategory. -/
theorem quasicategory_fullSubcomplex [Quasicategory X] (P : X _⦋0⦌ → Prop) :
    Quasicategory (X.fullSubcomplex_o P : SSet.{u}) where
  hornFilling' n i σ₀ h₀ h₁ := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h₀ h₁ (σ₀ ≫ (X.fullSubcomplex_o P).ι)
    refine ⟨Subfunctor.lift σ ?_, (cancel_mono (X.fullSubcomplex_o P).ι).1 ?_⟩
    · rintro m - ⟨x, rfl⟩ k
      let c : ⦋0⦌ ⟶ (⦋n + 2⦌ : SimplexCategory) :=
        SimplexCategory.const ⦋0⦌ m.unop k ≫ stdSimplex.objEquiv x
      have hc : stdSimplex.objEquiv.symm c ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj
          (op ⦋0⦌) := (mem_horn_iff i _).2 fun h ↦ by
        have h' : ({c.toOrderHom 0, i} : Finset (Fin (n + 3))) = Finset.univ := by
          refine Finset.eq_univ_iff_forall.2 fun a ↦ ?_
          rcases Set.eq_univ_iff_forall.1 h a with ⟨z, hz⟩ | ha
          · obtain rfl : z = 0 := Subsingleton.elim (α := Fin 1) _ _
            exact Finset.mem_insert.2 (Or.inl hz.symm)
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 ha)
        have := (congrArg Finset.card h').symm.trans_le Finset.card_le_two
        simp at this
      have hP := (σ₀.app (op ⦋0⦌) ⟨_, hc⟩).2 0
      rw [SimplexCategory.const_eq_id, op_id, X.map_id_apply,
        show (σ₀.app (op ⦋0⦌) ⟨_, hc⟩).1 = σ.app (op ⦋0⦌) (stdSimplex.objEquiv.symm c) by
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌))
            (⟨stdSimplex.objEquiv.symm c, hc⟩ : (Λ[n + 2, i] : SSet.{u}).obj (op ⦋0⦌))] at hP
      exact (congrArg P (NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ m.unop k).op x)).mp
        hP
    · refine hσ.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rfl

/-- A right fibration is an inner fibration. -/
theorem IsRightFibration_o.innerFibration {q : X ⟶ Y} (hq : IsRightFibration_o q) :
    InnerFibration q :=
  ⟨fun _ _ _ h ↦ by
    obtain ⟨i, h₀, -⟩ := h
    exact hq _ i h₀⟩

/-- The slice of a quasicategory over a vertex is a quasicategory. -/
theorem quasicategory_overVertex [Quasicategory X] (x : X _⦋0⦌) : Quasicategory (overVertex x) :=
  have := (isRightFibration_overVertex_forget x).innerFibration
  quasicategory_of_innerFibration (overVertex.forget x)

end SSet
