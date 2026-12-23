/-
1-cells with an inverse up to isomorphism.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Algebra
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.DiagramEdges

/-!
# 1-cells with an inverse up to isomorphism

The 1-cells of a bicategory whose edges in the Duskin nerve are equivalences have an inverse up to
isomorphism.

## Main definitions and results

* `Supplements.HasInverse`: 1-cells with an inverse up to isomorphism.
* `Supplements.hasInverse_of_isEquivalenceEdge`: 1-cells whose edges are equivalences.
* `Supplements.HasInverse.isEquivalence`: their functors are equivalences.
* `Supplements.HasInverse.isUnitCell`: constant chains of 1-cells with an inverse that keep the
  indices.
-/

universe w u v v'

open CategoryTheory Simplicial SSet Bicategory HigherCat.Bridge InfinityCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation

namespace Supplements

variable {B : Type u} [Bicategory.{v, v'} B] {x y z : B}

/-- A 1-cell *has an inverse* if it has one up to isomorphism. -/
def HasInverse (f : x ⟶ y) : Prop :=
  ∃ g : y ⟶ x, Nonempty (f ≫ g ≅ 𝟙 x) ∧ Nonempty (g ≫ f ≅ 𝟙 y)

/-- An inverse of a composite, on one side. -/
def compIsoId {f : x ⟶ y} {f' : y ⟶ x} {g : y ⟶ z} {g' : z ⟶ y} (η : f ≫ f' ≅ 𝟙 x)
    (θ : g ≫ g' ≅ 𝟙 y) : (f ≫ g) ≫ g' ≫ f' ≅ 𝟙 x :=
  α_ _ _ _ ≪≫ whiskerLeftIso f ((α_ _ _ _).symm ≪≫ whiskerRightIso θ f' ≪≫ λ_ _) ≪≫ η

/-- Composites of 1-cells with inverses have inverses. -/
theorem HasInverse.comp {f : x ⟶ y} {g : y ⟶ z} (hf : HasInverse f) (hg : HasInverse g) :
    HasInverse (f ≫ g) := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  obtain ⟨g', ⟨η'⟩, ⟨ε'⟩⟩ := hg
  exact ⟨g' ≫ f', ⟨compIsoId η η'⟩, ⟨compIsoId ε' ε⟩⟩

/-- A 1-cell whose edge is an equivalence has an inverse. -/
theorem hasInverse_of_isEquivalenceEdge {f : x ⟶ y}
    (h : IsEquivalenceEdge_o (Edge.mk' (X := duskinNerve B) (cellEdge f))) : HasInverse f := by
  obtain ⟨e, c, c'⟩ := h
  obtain ⟨g, hg⟩ := exists_cellEdge_eq (e.src_eq.trans (δ_zero_cellEdge f))
    (e.tgt_eq.trans (δ_one_cellEdge f))
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨θ, -⟩ := exists_cellTriangle_eq (h := 𝟙 x) c.d₂ (c.d₀.trans hg.symm)
      (c.d₁.trans ((congrArg ((duskinNerve B).σ 0) (δ_one_cellEdge f)).trans (σ_cellVertex x)))
    exact ⟨θ⟩
  · obtain ⟨θ, -⟩ := exists_cellTriangle_eq (h := 𝟙 y) (c'.d₂.trans hg.symm) c'.d₀
      (c'.d₁.trans ((congrArg ((duskinNerve B).σ 0) (δ_zero_cellEdge f)).trans (σ_cellVertex y)))
    exact ⟨θ⟩

/-- The functor of a 1-cell with an inverse is an equivalence. -/
theorem HasInverse.isEquivalence {k : Type w} [Field k] {X Y : RexOp.{w} k} {f : X ⟶ Y}
    (hf : HasInverse f) : f.functor.IsEquivalence :=
  have ⟨_, ⟨η⟩, ⟨ε⟩⟩ := hf
  (CategoryTheory.Equivalence.mk _ _ (natIso η).symm (natIso ε)).isEquivalence_functor

section Chains

variable {B : Type u} [Bicategory.{v, v'} B] {l : SimplexCategory}

/-- The places of a chain with an inverse have inverses. -/
theorem HasInverse.obj {a b : Chains B l} {f : a ⟶ b} (hf : HasInverse f) (i : Fin (l.len + 1)) :
    HasInverse (Functor.obj f i) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨Functor.obj g i, ⟨η.app i⟩, ⟨ε.app i⟩⟩

/-- Constant chains of 1-cells with an inverse have inverses. -/
theorem HasInverse.const {x y : B} {f : x ⟶ y} (hf : HasInverse f) :
    HasInverse (Chains.const l f) := by
  have h {x y z : B} (f : x ⟶ y) (g : y ⟶ z) {e : x ⟶ z} (η : f ≫ g ≅ e) :
      Nonempty (Chains.const l f ≫ Chains.const l g ≅ Chains.const l e) :=
    ⟨NatIso.ofComponents (fun _ => η) fun _ =>
      show (𝟙 f ▷ g ≫ f ◁ 𝟙 g) ≫ η.hom = η.hom ≫ 𝟙 e by simp⟩
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨Chains.const l g, h f g η, h g f ε⟩

end Chains

section Units

variable {k : Type w} [Field k] {l : SimplexCategory}

/-- The functors of equivalences over identities keep the indices. -/
theorem index_of_isUnitCell {a b : Chains (RexOp.{w} k) l} {f : a ⟶ b} (hf : IsUnitCell f)
    (i : Fin a.as.size) : ((Functor.obj f 0).index i).map Fin.val = some (i : ℕ) :=
  map_val_eq_of_mk₁_eq hf.2 rfl

/-- A 1-cell with an inverse that keeps the indices is an equivalence over an identity. -/
theorem HasInverse.isUnitCell {x y : RexOp.{w} k} {f : x ⟶ y} (hf : HasInverse f)
    (h : ∀ i : Fin x.size, (f.index i).map Fin.val = some (i : ℕ)) :
    IsUnitCell (Chains.const l f) := by
  obtain ⟨_, ⟨η⟩, ⟨ε⟩⟩ := hf.const (l := l)
  obtain ⟨g, -, ⟨ε'⟩⟩ := hf
  have hs : x.size = y.size := by
    refine le_antisymm (le_of_forall_lt fun i hi => ?_) (le_of_forall_lt fun j hj => ?_)
    · obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 (h ⟨i, hi⟩)
      exact hj.symm.trans_lt j.2
    · have e : (g.index ⟨j, hj⟩).bind f.index = some ⟨j, hj⟩ := congrFun ε'.hom.2 ⟨j, hj⟩
      obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 e
      have := h i
      rw [hi] at this
      exact (Option.some_injective _ this).trans_lt i.2
  exact ⟨isEquivalenceEdge_cellEdge η ε, mk₁_finPtd_eq rfl hs.symm fun i j hij =>
    (h i).trans (congrArg some hij)⟩

end Units

end Supplements
