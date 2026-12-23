import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Pinned
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Invariance of classifications

A trivial fibration of simplicial sets which restricts to a trivial fibration of the objects gives
trivial fibrations of classifications: a lift is chosen on the vertices first, inside the objects,
and then extended.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

variable {S S' P : SSet.{u}}

/-- The simplices of a simplicial set which are degenerate on a vertex. -/
def vertexPart (P : SSet.{u}) : P.Subcomplex where
  obj l := Set.range fun p ↦ P.map (SimplexCategory.const l.unop ⦋0⦌ 0).op p
  map {l m} g := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p, (P.map_comp_apply (SimplexCategory.const l.unop ⦋0⦌ 0).op g p)⟩

/-- The vertex on which a simplex of the vertex part is degenerate. -/
def theVertex {l : SimplexCategoryᵒᵖ} (x : (vertexPart P : SSet).obj l) : P _⦋0⦌ :=
  P.map (SimplexCategory.const ⦋0⦌ l.unop 0).op x.1

theorem map_theVertex {l : SimplexCategoryᵒᵖ} (x : (vertexPart P : SSet).obj l) :
    P.map (SimplexCategory.const l.unop ⦋0⦌ 0).op (theVertex x) = x.1 := by
  obtain ⟨_, p, rfl⟩ := x
  refine congrArg (P.map _) ?_
  refine (P.map_comp_apply _ _ p).symm.trans ?_
  rw [← op_comp, show SimplexCategory.const ⦋0⦌ l.unop 0 ≫ SimplexCategory.const l.unop ⦋0⦌ 0 = 𝟙 _
    from Subsingleton.elim _ _]
  exact P.map_id_apply _ p

/-- Maps on each vertex give one on the product with the vertex part. -/
def vertexDesc {B : SSet.{u}} (τ : P _⦋0⦌ → (B ⟶ S)) :
    (vertexPart P : SSet) ⊗ B ⟶ S where
  app l := ↾fun z ↦ (τ (theVertex z.1)).app l z.2
  naturality l m g := by
    ext ⟨x, y⟩
    have e : theVertex ((vertexPart P : SSet).map g x) = theVertex x := by
      obtain ⟨_, p, rfl⟩ := x
      simp only [theVertex]
      refine (P.map_comp_apply _ _ _).symm.trans ?_
      refine (P.map_comp_apply _ _ p).symm.trans (Eq.trans ?_ (P.map_comp_apply _ _ p))
      exact congrArg (fun h ↦ P.map h p) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    exact (congrArg (fun q ↦ (τ q).app m (B.map g y)) e).trans
      (NatTrans.naturality_apply (τ (theVertex x)) g y)

private lemma lift_const_uncurry {A : SSet.{u}} (u : A ⟶ (ihom P).obj S) (p : P _⦋0⦌) :
    lift (SSet.const p) (𝟙 A) ≫ uncurry u = u ≫ evalVertex p S := by
  rw [evalVertex, uncurry_eq, CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp,
    CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- A trivial fibration restricting to a trivial fibration of objects gives trivial fibrations of
classifications. -/
theorem rlp_pinnedDiagramMap_app {T : S.Subcomplex} {T' : S'.Subcomplex} (F : S ⟶ S')
    (h : T ≤ T'.preimage F) (hF : (MorphismProperty.monomorphisms SSet.{u}).rlp F)
    (hT : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SSet.Subcomplex.lift (T.ι ≫ F) (by rintro m _ ⟨x, rfl⟩; exact h m x.2) :
        (T : SSet) ⟶ (T' : SSet)))
    (b : SimplexCategoryᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((pinnedDiagramMap F h).app b) := by
  let P : SSet.{u} := SSet.stdSimplex.obj b.unop
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  let i := (∂Δ[n] : SSet.Subcomplex Δ[n]).ι
  let u₀ : (∂Δ[n] : SSet.{u}) ⟶ (ihom P).obj S := u ≫ (pinnedMaps T P).ι
  let v₀ : (Δ[n] : SSet.{u}) ⟶ (ihom P).obj S' := v ≫ (pinnedMaps T' P).ι
  have w₀ : u₀ ≫ (ihom P).map F = i ≫ v₀ :=
    (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) rfl).trans
      ((Category.assoc _ _ _).symm.trans ((sq.w =≫ (pinnedMaps T' P).ι).trans
          (Category.assoc _ _ _))))
  have τ : ∀ p : P _⦋0⦌, ∃ τ : (Δ[n] : SSet.{u}) ⟶ S, SSet.Subcomplex.range τ ≤ T ∧
      i ≫ τ = u₀ ≫ evalVertex p S ∧ τ ≫ F = v₀ ≫ evalVertex p S' := fun p ↦ by
    let a : (∂Δ[n] : SSet.{u}) ⟶ (T : SSet) := SSet.Subcomplex.lift (u₀ ≫ evalVertex p S) (by
      rintro m _ ⟨x, rfl⟩; exact (mem_pinnedMaps_iff T P _).1 (u.app m x).2 p)
    let c : (Δ[n] : SSet.{u}) ⟶ (T' : SSet) := SSet.Subcomplex.lift (v₀ ≫ evalVertex p S') (by
      rintro m _ ⟨x, rfl⟩; exact (mem_pinnedMaps_iff T' P _).1 (v.app m x).2 p)
    let t : (T : SSet) ⟶ (T' : SSet) := SSet.Subcomplex.lift (T.ι ≫ F) (by
      rintro m _ ⟨x, rfl⟩; exact h m x.2)
    have : HasLiftingProperty i t := hT i (inferInstanceAs (Mono _))
    have sq' : CommSq a i t c := ⟨by
      refine (cancel_mono T'.ι).1 ?_
      show (u₀ ≫ evalVertex p S) ≫ F = i ≫ v₀ ≫ evalVertex p S'
      rw [Category.assoc, ← ihom_map_evalVertex, reassoc_of% w₀]⟩
    refine ⟨sq'.lift ≫ T.ι, ?_, ?_, ?_⟩
    · rintro m _ ⟨x, rfl⟩
      exact (sq'.lift.app m x).2
    · exact (Category.assoc _ _ _).symm.trans (sq'.fac_left =≫ T.ι)
    · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans (sq'.fac_right =≫ T'.ι))
  choose τ hτT hτ₁ hτ₂ using τ
  have po := SSet.Subcomplex.unionProd.isPushout (vertexPart P) (∂Δ[n] : SSet.Subcomplex Δ[n])
  have wV : (vertexPart P).ι ▷ _ ≫ uncurry u₀ = _ ◁ i ≫ vertexDesc τ := by
    refine SSet.hom_ext fun l ↦ ?_
    ext ⟨x, y⟩
    refine Eq.trans ?_ ((congrArg (fun G ↦ NatTrans.app G l) (hτ₁ (theVertex x)).symm ▸ rfl :
      ((u₀ ≫ evalVertex (theVertex x) S).app l y) = (i ≫ τ (theVertex x)).app l y))
    rw [← lift_const_uncurry]
    exact congrArg (fun z ↦ (uncurry u₀).app l (z, y)) (map_theVertex x).symm
  let g : ((vertexPart P).unionProd (∂Δ[n] : SSet.Subcomplex Δ[n]) : SSet) ⟶ S :=
    po.desc (uncurry u₀) (vertexDesc τ) wV
  have := hF ((vertexPart P).unionProd (∂Δ[n] : SSet.Subcomplex Δ[n])).ι (inferInstanceAs (Mono _))
  have sq₂ : CommSq g ((vertexPart P).unionProd (∂Δ[n] : SSet.Subcomplex Δ[n])).ι F
      (uncurry v₀) := ⟨po.hom_ext (by
    rw [IsPushout.inl_desc_assoc, SSet.Subcomplex.unionProd.ι₁_ι_assoc, ← uncurry_natural_right,
      w₀, uncurry_natural_left]) (by
    rw [IsPushout.inr_desc_assoc, SSet.Subcomplex.unionProd.ι₂_ι_assoc]
    refine SSet.hom_ext fun l ↦ ?_
    ext ⟨x, y⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hτ₂ (theVertex x)) l) y).trans ?_
    rw [← lift_const_uncurry]
    exact congrArg (fun z ↦ (uncurry v₀).app l (z, y)) (map_theVertex x))⟩
  let L : P ⊗ (Δ[n] : SSet.{u}) ⟶ S := sq₂.lift
  have hL : SSet.Subcomplex.range (curry L) ≤ pinnedMaps T P := by
    refine (range_le_pinnedMaps_iff T _).2 fun p ↦ ?_
    rw [uncurry_curry]
    refine le_trans (le_of_eq (congrArg SSet.Subcomplex.range ?_)) (hτT p)
    have e : lift (SSet.const p) (𝟙 (Δ[n] : SSet.{u})) =
        lift (SSet.const (⟨p, p, (congrArg (fun h ↦ P.map h p) (Quiver.Hom.unop_inj
          (Subsingleton.elim _ (𝟙 ⦋0⦌)))).trans (P.map_id_apply _ p)⟩ : (vertexPart P :
          SSet) _⦋0⦌)) (𝟙 _) ≫
          (vertexPart P).ι ▷ _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
      simp only [CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc]
      exact SSet.hom_ext fun _ ↦ rfl
    rw [e, Category.assoc, ← SSet.Subcomplex.unionProd.ι₂_ι_assoc]
    show _ ≫ _ ≫ _ ≫ sq₂.lift = _
    rw [sq₂.fac_left, IsPushout.inr_desc]
    refine SSet.hom_ext fun l ↦ ?_
    ext y
    exact congrArg (fun q ↦ (τ q).app l y)
      ((P.map_comp_apply _ _ p).symm.trans ((congrArg (fun h ↦ P.map h p)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ (𝟙 _)))).trans (P.map_id_apply _ p)))
  refine CommSq.HasLift.mk' ⟨SSet.Subcomplex.lift (curry L) hL, ?_, ?_⟩
  · refine (cancel_mono (pinnedMaps T P).ι).1 ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans ?_
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry, ← SSet.Subcomplex.unionProd.ι₁_ι_assoc]
    exact (congrArg (_ ≫ ·) sq₂.fac_left).trans (IsPushout.inl_desc _ _ _ _)
  · refine (cancel_mono (pinnedMaps T' P).ι).1 ((Category.assoc _ _ _).trans ?_)
    refine uncurry_injective ?_
    show uncurry (curry L ≫ (ihom P).map F) = uncurry v₀
    rw [uncurry_natural_right, uncurry_curry]
    exact sq₂.fac_right

end Canon
