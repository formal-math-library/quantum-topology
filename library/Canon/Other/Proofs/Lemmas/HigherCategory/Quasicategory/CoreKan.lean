import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeHorn
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The core of a quasicategory

In a quasicategory with fillers of horns of index `0` with invertible first edge, the equivalences
form a Kan complex, and an edge followed and preceded by others into equivalences is one.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open SSet.Truncated (HomotopyCategory₂)

universe u

namespace SSet

/-- A morphism with isomorphisms as composites on both sides is an isomorphism. -/
theorem isIso_of_isIso_comp_comp {C : Type*} [Category C] {w x y z : C} {e : w ⟶ x} {f : x ⟶ y}
    {g : y ⟶ z} (hef : IsIso (e ≫ f)) (hfg : IsIso (f ≫ g)) : IsIso f := by
  have h₁ : f ≫ g ≫ inv (f ≫ g) = 𝟙 x := by rw [← Category.assoc, IsIso.hom_inv_id]
  refine ⟨g ≫ inv (f ≫ g), h₁, ?_⟩
  rw [← cancel_epi (e ≫ f), Category.comp_id, Category.assoc e f, ← Category.assoc f,
    ← Category.assoc f, Category.assoc f g, h₁, Category.id_comp]

variable {S : SSet.{u}} [Quasicategory S]

/-- The core is a Kan complex. -/
theorem kanComplex_core (hS : HasEquivalenceHornFillers S) : KanComplex (S.core : SSet.{u}) := by
  rw [KanComplex.iff]
  intro n i f hf
  let D := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).unionProd
    (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  let π : (D : SSet.{u}) ⟶ (Λ[n + 1, i] : SSet.{u}) :=
    Subcomplex.lift (D.ι ≫ snd _ _) (by
      rintro m _ ⟨⟨⟨x, y⟩, ⟨-, hy⟩ | ⟨hx, -⟩⟩, rfl⟩
      · exact hy
      · exact hx.elim)
  obtain ⟨F, hF, hFe⟩ := exists_extension_horn hS (⊥ : (Δ[0] : SSet.{u}).Subcomplex) i
    (π ≫ hf.desc ≫ S.core.ι) fun b e h ↦ by
      have := ((π ≫ hf.desc).app _ ⟨_, h⟩).2 (𝟙 _)
      rw [op_id, S.map_id_apply] at this
      exact this
  let p : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let φ : (Δ[n + 1] : SSet.{u}) ⟶ S := lift (const p) (𝟙 _) ≫ F
  have hφ : Subcomplex.range φ ≤ S.core := by
    rintro m _ ⟨y, rfl⟩ g
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (hFe p ((Δ[n + 1] : SSet.{u}).map g.op y))
    refine Eq.trans (congrArg (F.app _) (Prod.ext ?_ rfl)) (NatTrans.naturality_apply φ g.op y)
    apply stdSimplex.objEquiv.injective
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
  refine ⟨Subcomplex.lift φ hφ, fun j hj ↦ ?_⟩
  rw [← cancel_mono S.core.ι, Category.assoc, Subcomplex.lift_ι, ← horn.ι_ι_assoc i j hj,
    ← hf.ι_desc j hj, Category.assoc]
  refine congrArg (horn.ι i j hj ≫ ·) (SSet.hom_ext fun m ↦ ?_)
  ext x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hF m)
    ⟨(_, x.1), Or.inl ⟨trivial, x.2⟩⟩

/-- An edge is an equivalence if it is the first edge of one triangle and the second of another,
both with composite an equivalence. -/
theorem isEquivalenceEdge_of_triangles (s t : S _⦋2⦌) (h : S.δ 2 s = S.δ 0 t)
    (hs : IsEquivalenceEdge_o (Edge.mk' (S.δ 1 s))) (ht : IsEquivalenceEdge_o (Edge.mk' (S.δ 1 t))) :
    IsEquivalenceEdge_o (Edge.mk' (S.δ 2 s)) := by
  obtain ⟨x₀, x₁, _, a, b, c, H, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  obtain ⟨y₀, y₁, y₂, a', b', c', H', rfl⟩ := Edge.CompStruct.exists_of_simplex t
  have hab : b'.edge = a.edge := H'.d₀.symm.trans (h.symm.trans H.d₂)
  obtain rfl : y₁ = x₀ := b'.src_eq.symm.trans ((congrArg _ hab).trans a.src_eq)
  obtain rfl : y₂ = x₁ := b'.tgt_eq.symm.trans ((congrArg _ hab).trans a.tgt_eq)
  obtain rfl : b' = a := Edge.ext hab
  refine isEquivalenceEdge_of_edge_eq (e := b') H.d₂.symm ?_
  have hc : IsEquivalenceEdge_o c := isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) H.d₁ hs
  have hc' : IsEquivalenceEdge_o c' := isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) H'.d₁ ht
  rw [Canon.isEquivalenceEdge_iff_isIso_homMk] at hc hc' ⊢
  have h₁ := H.toTruncated.homotopyCategory₂_fac
  have h₂ := H'.toTruncated.homotopyCategory₂_fac
  rw [← h₁] at hc
  rw [← h₂] at hc'
  exact isIso_of_isIso_comp_comp hc' hc

end SSet
