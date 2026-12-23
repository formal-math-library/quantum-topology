import Canon.Bridge.Proofs.Export.Higher.SliceOverVertex
import Canon.Lemmas.Links3.SimplicialSet.SliceDecalage
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Slices
import Canon.Published3.InfinityCategory.SliceOver

/-!
# Slices over a simplex

The simplices of the join with `⦋n⦌` form a row of the total décalage.  Those with a given last face
are the simplices of the slice over it, also with a condition on the vertices on the left, and this
is compatible with restriction along an operator.  Over a vertex, the degenerate edge is the
identity object of the slice.

## Main results

* `Published3.Links.SimplexSlice.joinShift_eq`: the row of the total décalage.
* `Published3.Links.SimplexSlice.fullIso`: the slice over a simplex.
* `Published3.Links.SimplexSlice.fullRestrict_comp_fullIso_hom`: restriction along an operator.
* `Published3.Links.SimplexSlice.iso_hom_identity`: the identity object.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory (inclusion tensorHomOf inl' inr')
open Canon.RelativeJoin (joinMap joinShift left leftIncl rightIncl)
open Canon.RelativeExtension (overSimplex restrictRight rightMap)
open Published3.SliceOver (full fullRestrict identity forget)
open Published3.SliceDecalage (augment idSimplex subsingleton_star toDecalage)

universe u

namespace Published3.Links.SimplexSlice

variable {n k : ℕ} {X : SSet.{u}}

theorem inl'_eq (a : SimplexCategory) : inl' a ⦋n⦌ = leftIncl n a :=
  Canon.RelativeJoin.hom_ext fun i ↦ by
    rw [AugmentedSimplexCategory.inl'_eval]
    rfl

theorem inr'_eq (a : SimplexCategory) : inr' a ⦋n⦌ = rightIncl n a :=
  Canon.RelativeJoin.hom_ext fun i ↦ by
    rw [AugmentedSimplexCategory.inr'_eval]
    rfl

theorem tensorHomOf_id {a b : SimplexCategory} (f : a ⟶ b) :
    tensorHomOf f (𝟙 ⦋n⦌) = joinMap n f := by
  refine AugmentedSimplexCategory.tensorObj_hom_ext (x := .of a) (y := .of ⦋n⦌)
    (z := .of (Canon.RelativeJoin.joinObj n b)) _ _ ?_ ?_
  · refine (AugmentedSimplexCategory.inl_comp_tensorHom (x₁ := .of a) (y₁ := .of b) f
      (𝟙 (WithInitial.of ⦋n⦌))).trans ?_
    change f ≫ inl' b ⦋n⦌ = inl' a ⦋n⦌ ≫ joinMap n f
    rw [inl'_eq, inl'_eq, Canon.RelativeJoin.leftIncl_comp]
  · refine (AugmentedSimplexCategory.inr_comp_tensorHom (x₁ := .of a) (y₁ := .of b) f
      (𝟙 (WithInitial.of ⦋n⦌))).trans ?_
    change 𝟙 ⦋n⦌ ≫ inr' b ⦋n⦌ = inr' a ⦋n⦌ ≫ joinMap n f
    rw [inr'_eq, inr'_eq, Canon.RelativeJoin.rightIncl_comp, Category.id_comp]

/-- **The row of the total décalage.** The simplices of the joins with `⦋n⦌` form the value of the
total décalage at `⦋n⦌`. -/
theorem joinShift_eq (n : ℕ) (X : SSet.{u}) :
    joinShift n X = (totalDecalage X).obj (op ⦋n⦌) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ by
    change X.map (joinMap n f.unop).op = 𝟙 _ ≫ X.map (tensorHomOf f.unop (𝟙 ⦋n⦌)).op ≫ 𝟙 _
    rw [tensorHomOf_id, Category.id_comp, Category.comp_id]

variable (P : X _⦋0⦌ → Prop) (p : Δ[n] ⟶ X)

theorem forget_app {a : SimplexCategoryᵒᵖ} (s : (SSet.sliceOver p).obj a) :
    (forget p).app a s = X.map (leftIncl n a.unop).op ((toDecalage p).app a s) := by
  let g : op (WithInitial.of ⦋n⦌) ⟶ op (WithInitial.star : AugmentedSimplexCategory) :=
    (WithInitial.starInitial.to _).op
  have h := (congrArg _ (subsingleton_star _ (Limits.Types.terminalIso.inv PUnit.unit)
    ((augment Δ[n]).map g (idSimplex ⦋n⦌)))).trans (NatTrans.naturality_apply s.1 g _)
  rw [← inl'_eq]
  refine (congrArg ((augment X).map (ρ_ (inclusion.obj a.unop)).inv.op) h).trans ?_
  change (augment X).map _ ((augment X).map (inclusion.obj a.unop ◁ g.unop).op _) = _
  exact (Functor.map_comp_apply (augment X) _ _ _).symm

theorem mem_full_iff {a : SimplexCategoryᵒᵖ} (s : (SSet.sliceOver p).obj a) :
    s ∈ (full {x | P x} p).obj a ↔
      (toDecalage p).app a s ∈ (overSimplex P (SSet.yonedaEquiv p)).obj a := by
  have h (i : Fin (a.unop.len + 1)) :
      X.map (SimplexCategory.const ⦋0⦌ a.unop i).op ((forget p).app a s) =
        X.map (SimplexCategory.const ⦋0⦌ _ (left (n := n) i)).op ((toDecalage p).app a s) := by
    rw [forget_app]
    exact Canon.RelativeExtension.map_vertexMap (leftIncl n a.unop) _ i
  constructor
  · refine fun hs ↦ ⟨?_, fun i ↦ (congrArg P (h i)).mp (hs (SimplexCategory.const ⦋0⦌ _ i))⟩
    rw [← inr'_eq]
    exact SliceDecalage.toDecalage_face p s
  · intro hs v
    obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ _ i :=
      ⟨v.toOrderHom 0, SimplexCategory.Hom.ext_zero_left _ _ rfl⟩
    exact (congrArg P (h i)).mpr (hs.2 i)

/-- **The slice over a simplex.** The simplices of the slice over an `n`-simplex whose vertices on
the left have a property are the simplices of the joins with `⦋n⦌` that end in it. -/
noncomputable def fullIso :
    (full {x | P x} p : SSet.{u}) ≅ overSimplex P (SSet.yonedaEquiv p) :=
  NatIso.ofComponents (fun a ↦ (Equiv.ofBijective
    (fun s : (full {x | P x} p).obj a ↦ (⟨(toDecalage p).app a s.1, (mem_full_iff P p s.1).1 s.2⟩ :
      (overSimplex P (SSet.yonedaEquiv p)).obj a))
    ⟨fun s t h ↦ Subtype.ext (SliceDecalage.toDecalage_injective p a.unop (congrArg Subtype.val h)),
      fun τ ↦ by
        obtain ⟨s, hs⟩ := SliceDecalage.exists_toDecalage_eq p (k := a.unop) τ.1
          (by rw [inr'_eq]; exact τ.2.1)
        exact ⟨⟨s, (mem_full_iff P p s).2 (by rw [hs]; exact τ.2)⟩, Subtype.ext hs⟩⟩).toIso)
    fun {a b} f ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (by
      refine (NatTrans.naturality_apply (toDecalage p) f s.1).trans ?_
      exact congrArg (fun g ↦ X.map (Quiver.Hom.op g) ((toDecalage p).app a s.1))
        (tensorHomOf_id f.unop))

theorem tensorHomOf_id_left (v : ⦋k⦌ ⟶ ⦋n⦌) (a : SimplexCategory) :
    tensorHomOf (𝟙 a) v = rightMap v a := by
  refine AugmentedSimplexCategory.tensorObj_hom_ext (x := .of a) (y := .of ⦋k⦌)
    (z := .of (Canon.RelativeJoin.joinObj n a)) _ _ ?_ ?_
  · refine (AugmentedSimplexCategory.inl_comp_tensorHom (x₂ := .of ⦋k⦌) (y₂ := .of ⦋n⦌)
      (𝟙 (WithInitial.of a)) v).trans ?_
    change 𝟙 a ≫ inl' a ⦋n⦌ = inl' a ⦋k⦌ ≫ rightMap v a
    rw [inl'_eq, inl'_eq, Category.id_comp]
    exact Canon.RelativeJoin.hom_ext fun i ↦ (Canon.RelativeExtension.rightFun_left v i).symm
  · refine (AugmentedSimplexCategory.inr_comp_tensorHom (x₂ := .of ⦋k⦌) (y₂ := .of ⦋n⦌)
      (𝟙 (WithInitial.of a)) v).trans ?_
    change v ≫ inr' a ⦋n⦌ = inr' a ⦋k⦌ ≫ rightMap v a
    rw [inr'_eq, inr'_eq, Canon.RelativeExtension.rightIncl_rightMap]

/-- **Restriction of slices.** On the slice over a simplex, restriction along an operator acts on
the simplices of the joins through their last vertices. -/
theorem fullRestrict_comp_fullIso_hom (v : ⦋k⦌ ⟶ ⦋n⦌) :
    fullRestrict {x | P x} (SSet.stdSimplex.map v) p ≫
        (fullIso P (SSet.stdSimplex.map v ≫ p)).hom =
      (fullIso P p).hom ≫ restrictRight P v (SSet.yonedaEquiv_naturality v p) := by
  refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_)
  have h : (SSet.stdSimplex.map v).app (op ⦋k⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) =
      Δ[n].map v.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) :=
    congrArg SSet.stdSimplex.objEquiv.symm ((Category.id_comp v).trans (Category.comp_id v).symm)
  refine ((congrArg (s.1.1.app (op (.of ⦋k⦌))) h).trans
    (NatTrans.naturality_apply s.1.1 (inclusion.map v).op (idSimplex ⦋n⦌))).trans ?_
  exact congrArg (fun g ↦ X.map (Quiver.Hom.op g) ((toDecalage p).app a s.1))
    (tensorHomOf_id_left v a.unop)

/-- **The identity object.** The identity of a vertex, as an object of the slice over it, is the
degenerate edge at it. -/
theorem iso_hom_identity (x : X _⦋0⦌) :
    (Export.SliceOverVertexBridge.iso x).hom.app _ (identity x) = SSet.overVertex.idVertex x :=
  Subtype.ext (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map f.op x) (Subsingleton.elim _ _))

end Published3.Links.SimplexSlice
