import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Glue

/-!
# Classification is a Segal space in the other directions

In an injectively fibrant diagram which is a Segal space along a direction the classification
along it is a Segal space in every later direction in which the diagram is one, and in an earlier
direction as soon as gluing there is a trivial fibration on vertices and the ends of edges are
Kan fibrations of cores over indices vanishing above the classified one. It stays essentially
constant above a vanishing index in a later direction.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- A simplicial space all of whose maps are isomorphisms glues by trivial fibrations. -/
theorem SimplicialSpace.rlp_spineMap_of_isIso {X : SimplicialSpace.{u}}
    (h : ∀ {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b), IsIso (X.map f)) (m l : ℕ)
    (W : MorphismProperty SSet.{u}) : W.rlp (SimplicialSpace.spineMap X m l) := by
  have := h (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op
  have := h (SimplicialSpace.frontIncl m l).op
  have e : SimplicialSpace.spineMap X m l ≫ pullback.fst _ _ =
      X.map (SimplicialSpace.frontIncl m l).op := pullback.lift_fst _ _ _
  have : IsIso (SimplicialSpace.spineMap X m l ≫ pullback.fst _ _) := e ▸ inferInstance
  have := IsIso.of_isIso_comp_right (SimplicialSpace.spineMap X m l) (pullback.fst _ _)
  exact MorphismProperty.of_isIso _ _

namespace MultiSimplicialSpace

variable {n : ℕ} {i j : Fin n} {X : MultiSimplicialSpace.{u} n}

/-- A map of indices which is an identity away from a direction induces an isomorphism of the
vertices along it. -/
theorem isIso_map_of_eqToHom {a b : MultiSimplex n} (u : a ⟶ b)
    (h : ∀ l, l ≠ i → ∃ e : a l = b l, u l = eqToHom e) :
    IsIso ((directionVertices i X).map u.op) := by
  rw [directionVertices_map_congr u (agreeMap fun l hl ↦ (h l hl).1) fun l hl ↦ by
    rw [agreeMap, dif_neg hl]
    exact (h l hl).2]
  exact isIso_map_agreeMap X _

/-- Above the classified direction the vertices over indices vanishing there are constant. -/
theorem isIso_zeroVertexFamily_map (hij : i < j) (k : MultiSimplex n) {a b : SimplexCategoryᵒᵖ}
    (f : a ⟶ b) : IsIso ((zeroVertexFamily i j X k).map f) := by
  refine isIso_map_of_eqToHom _ fun l _ ↦ ?_
  show ∃ e, zeroAboveMap i ((directionFunctor j k).map f.unop) l = eqToHom e
  by_cases hl : i < l
  · exact ⟨_, dif_pos hl⟩
  · have hlj : l ≠ j := fun e ↦ hl (e ▸ hij)
    refine ⟨(if_neg hl).trans ((directionFunctor_obj_of_ne hlj _).trans
      ((directionFunctor_obj_of_ne hlj _).symm.trans (if_neg hl).symm)), ?_⟩
    rw [zeroAboveMap, dif_neg hl, directionFunctor_map_of_ne hlj]
    simp only [Category.assoc]
    repeat' erw [eqToHom_trans]

/-- Below the classified direction the vertices over indices vanishing above it are vertices at
such an index. -/
noncomputable def zeroVertexFamilyIso (hij : j < i) (k : MultiSimplex n) :
    vertexFamily i j X (zeroAbove i k) ≅ zeroVertexFamily i j X k :=
  agreeIso X
    (fun b l _ ↦ show zeroAbove i ((directionFunctor j k).obj b) l = _ by
      rcases eq_or_ne l j with rfl | hlj
      · rw [directionFunctor_obj_self]
        exact (if_neg (not_lt.2 hij.le)).trans (directionFunctor_obj_self _)
      · rw [directionFunctor_obj_of_ne hlj]
        exact if_congr Iff.rfl rfl (directionFunctor_obj_of_ne hlj _))
    fun {b b'} f l _ ↦ by
      show zeroAboveMap i ((directionFunctor j k).map f) l ≫ _ = _
      by_cases hl : i < l
      · have hlj : l ≠ j := fun e ↦ (lt_asymm hij) (e ▸ hl)
        rw [zeroAboveMap, dif_pos hl, directionFunctor_map_of_ne hlj]
        repeat' erw [eqToHom_trans]
        rfl
      · rw [zeroAboveMap, dif_neg hl]
        rcases eq_or_ne l j with rfl | hlj
        · rw [directionFunctor_map_self, directionFunctor_map_self]
          simp only [Category.assoc]
          repeat' erw [eqToHom_trans_assoc]
          repeat' erw [eqToHom_trans]
          erw [Category.assoc, Category.assoc, eqToHom_trans]
          rfl
        · rw [directionFunctor_map_of_ne hlj, directionFunctor_map_of_ne hlj]
          simp only [Category.assoc]
          repeat' erw [eqToHom_trans]
          rfl

/-- The section of the projection to the index vanishing above a direction is a
monomorphism. -/
theorem mono_fromZeroAbove (j : Fin n) (k : MultiSimplex n) :
    ∀ l, Mono (fromZeroAbove j k l) := fun l ↦ by
  by_cases hl : j < l
  · refine SimplexCategory.mono_iff_injective.2 fun r r' _ ↦ ?_
    have : Subsingleton (Fin ((zeroAbove j k l).len + 1)) := by
      rw [show zeroAbove j k l = ⦋0⦌ from if_pos hl]
      exact inferInstanceAs (Subsingleton (Fin 1))
    exact Subsingleton.elim _ _
  · rw [show fromZeroAbove j k l = eqToHom (if_neg hl) from dif_neg hl]
    exact (inferInstance : Mono (eqToIso (if_neg hl : zeroAbove j k l = k l)).hom)

/-- A map of indices restricting by a trivial fibration on vertices, and on their cores over the
indices vanishing above a direction, gives trivial fibrations of classifications. -/
theorem rlp_classifyFamily_map {a b : MultiSimplex n} (s : a ⟶ b)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp ((directionVertices i X).map s.op))
    (h₀ : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SSet.coreMap ((directionVertices i X).map (zeroAboveMap i s).op)))
    (p : SimplexCategoryᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (((classifyFamily i X).map s.op).app p) := by
  let D := directionVertices i X
  have : Mono (D.map (toZeroAbove i b).op) := mono_degeneracy (i := i) (X := X) (op b)
  have : Mono (D.map (toZeroAbove i a).op) := mono_degeneracy (i := i) (X := X) (op a)
  have c : D.map (toZeroAbove i b).op ≫ D.map s.op =
      D.map (zeroAboveMap i s).op ≫ D.map (toZeroAbove i a).op := by
    rw [← D.map_comp, ← D.map_comp, ← op_comp, ← op_comp, comp_toZeroAbove]
  exact rlp_pinnedDiagramMap_app (D.map s.op) (directionObjects_le_preimage i X s.op) h
    (rlp_restrictMap_map_image _ c (SSet.core_le_preimage _)
      (directionObjects_le_preimage i X s.op) h₀) p

end MultiSimplicialSpace

namespace GammaSpace

open MultiSimplicialSpace

variable {n : ℕ} {i j : Fin n} {A : GammaSpace.{u} n} (hA : IsInjectivelyFibrant A)
  {γ : SegalGamma} (hi : IsSegalAlong i (A.levels.obj γ)) (k : MultiSimplex n)

include hA hi

/-- The classification is a Segal space in a later direction if the diagram is one. -/
theorem isSegalSpace_classify_of_gt (hij : i < j)
    (hj : ∀ k', ((A.levels.obj γ).direction j k').IsSegalSpace) :
    ((MultiSimplicialSpace.classify i (A.levels.obj γ)).direction j k).IsSegalSpace := by
  have : Mono (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)) :=
    SimplexCategory.mono_iff_injective.2 fun r s _ ↦ Subsingleton.elim (α := Fin 1) r s
  refine isSegalSpace_direction_classify hi hij.ne (isSegalSpace_classifiedFamily hi
    (isDiscreteFibration_glueMap γ k hA _)
    (fun m ↦ rlp_spineMap_vertexFamily γ k hA hij.ne hi hj m 1)
    (fun m ↦ SimplicialSpace.rlp_spineMap_of_isIso (isIso_zeroVertexFamily_map hij k) m 1 _)
    fun e ↦ ?_)
  have := isIso_zeroVertexFamily_map (X := A.levels.obj γ) hij k
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op
  have := isIso_coreMap ((zeroVertexFamily i j (A.levels.obj γ) k).map
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op)
  infer_instance

/-- The classification is a Segal space in an earlier direction if gluing there is a trivial
fibration on vertices and the ends of edges give Kan fibrations of cores. -/
theorem isSegalSpace_classify_of_lt (hij : j < i)
    (hV : ∀ k' m, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SimplicialSpace.spineMap (vertexFamily i j (A.levels.obj γ) k') m 1))
    (hg : ∀ k', (∀ l, i < l → k' l = ⦋0⦌) → ∀ e : Fin 2, Fibration (SSet.coreMap
      ((vertexFamily i j (A.levels.obj γ) k').map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op))) :
    ((MultiSimplicialSpace.classify i (A.levels.obj γ)).direction j k).IsSegalSpace := by
  have : Mono (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)) :=
    SimplexCategory.mono_iff_injective.2 fun r s _ ↦ Subsingleton.elim (α := Fin 1) r s
  let η := zeroVertexFamilyIso (X := A.levels.obj γ) hij k
  refine isSegalSpace_direction_classify hi hij.ne' (isSegalSpace_classifiedFamily hi
    (isDiscreteFibration_glueMap γ k hA _) (fun m ↦ hV k m)
    (fun m ↦ SimplicialSpace.rlp_spineMap_of_iso η (hV _ m)) fun e ↦ ?_)
  have := hg (zeroAbove i k) (fun l hl ↦ if_pos hl) e
  rw [← NatIso.naturality_1 η (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op, SSet.coreMap_comp,
    SSet.coreMap_comp]
  have := isIso_coreMap (η.inv.app (op ⦋1⦌))
  have := isIso_coreMap (η.hom.app (op ⦋0⦌))
  infer_instance

/-- Restriction along a monomorphism of indices which is a weak equivalence on the lines is a
trivial fibration on the vertices along them. -/
theorem rlp_directionVertices_map_of_mono {a b : MultiSimplex n} (s : a ⟶ b) [∀ l, Mono (s l)]
    (hw : ∀ c, IsWeakEquivalence
      ((A.levels.obj γ).map (((directionFunctors i).map s).app c).op)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((directionVertices i (A.levels.obj γ)).map s.op) := by
  have hG := isInjectiveFibration_map (i := i) hA
    (show ((γ, op b) : SegalGamma × (MultiSimplex n)ᵒᵖ) ⟶ (γ, op a) from (𝟙 γ, s.op))
    fun x ↦ by
      rintro ⟨e, u⟩ ⟨e', u'⟩ he
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
      exact Prod.ext ((cancel_epi (𝟙 γ)).1 h₁)
        (funext fun l ↦ (cancel_mono (s l.1)).1 (congrFun h₂ l))
  rw [directionFamily_map_id] at hG
  exact SimplicialSpace.rlp_levelVerticesMap_of_levelwise (.of_isInjectiveFibration hG)
    (hi.isDiscretelyFibrant b) (hi.isDiscretelyFibrant a) (hi.isSegalSpace b)
    (hi.isSegalSpace a) fun c ↦ hw c.unop

/-- Classification keeps essential constancy above a vanishing index in a later direction. -/
theorem isWeakEquivalence_classify_toZeroAbove_of_gt (hij : i < j)
    (hj : ∀ k, k j = ⦋0⦌ → IsWeakEquivalence ((A.levels.obj γ).map (toZeroAbove j k).op))
    (k : MultiSimplex n) (hk : k j = ⦋0⦌) :
    IsWeakEquivalence
      ((MultiSimplicialSpace.classify i (A.levels.obj γ)).map (toZeroAbove j k).op) := by
  let X := A.levels.obj γ
  let D := directionVertices i X
  let F := classifyFamily i X
  let z := zeroAbove j k
  let s : z ⟶ k := fromZeroAbove j k
  have := mono_fromZeroAbove j k
  have hw : ∀ a, IsWeakEquivalence (X.map (((directionFunctors i).map s).app a).op) := fun a ↦ by
    have e : (directionFunctor i z).obj a = zeroAbove j ((directionFunctor i k).obj a) :=
      funext fun l ↦ by
        rcases eq_or_ne l i with rfl | hl
        · exact (directionFunctor_obj_self a).trans
            ((directionFunctor_obj_self a).symm.trans (if_neg (lt_asymm hij)).symm)
        · rw [directionFunctor_obj_of_ne hl]
          exact if_congr Iff.rfl rfl (directionFunctor_obj_of_ne hl a).symm
    have he : ((directionFunctors i).map s).app a ≫ toZeroAbove j ((directionFunctor i k).obj a) =
        eqToHom e := funext fun l ↦ by
      change (directionMap i s).app a l ≫ toZeroAbove j _ l = (eqToHom e : _ ⟶ _) l
      by_cases hl : j < l
      · have : Subsingleton
            ((directionFunctor i z).obj a l ⟶ zeroAbove j ((directionFunctor i k).obj a) l) := by
          rw [show zeroAbove j ((directionFunctor i k).obj a) l = ⦋0⦌ from if_pos hl]
          infer_instance
        exact Subsingleton.elim _ _
      · rw [Functor.eqToHom_proj, toZeroAbove, dif_neg hl]
        rcases eq_or_ne l i with rfl | hli
        · rw [show (directionMap l s).app a l = _ from dif_pos rfl]
          exact eqToHom_trans _ _
        · rw [show (directionMap i s).app a l = _ from dif_neg hli,
            show s l = eqToHom (if_neg hl) from dif_neg hl]
          simp only [Category.assoc]
          repeat' erw [eqToHom_trans]
    have hk' : (directionFunctor i k).obj a j = ⦋0⦌ :=
      (directionFunctor_obj_of_ne hij.ne' a).trans hk
    refine (IsWeakEquivalence.comp_iff_right (hj _ hk')).1 ?_
    change IsWeakEquivalence (X.map _ ≫ X.map (((directionFunctors i).map s).app a).op)
    exact (congrArg IsWeakEquivalence ((X.map_comp _ _).symm.trans
      (congrArg (fun f ↦ X.map f.op) he))).mpr
        (@IsWeakEquivalence.of_isIso _ _ _ (X.mapIso (eqToIso e).op).isIso_hom)
  have : IsIso (D.map (zeroAboveMap i s).op) := isIso_map_of_eqToHom _ fun l _ ↦ by
    by_cases hl : i < l
    · exact ⟨_, dif_pos hl⟩
    · have hl' : ¬j < l := fun h ↦ hl (hij.trans h)
      refine ⟨(if_neg hl).trans ((if_neg hl').trans (if_neg hl).symm), ?_⟩
      rw [zeroAboveMap, dif_neg hl, show s l = eqToHom (if_neg hl') from dif_neg hl']
      repeat' erw [eqToHom_trans]
  have := isIso_coreMap (D.map (zeroAboveMap i s).op)
  have hr := rlp_classifyFamily_map s (rlp_directionVertices_map_of_mono hA hi s hw)
    (show (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SSet.coreMap (D.map (zeroAboveMap i s).op)) from MorphismProperty.of_isIso _ _)
  have hd : ∀ b, IsWeakEquivalence ((F.map (toZeroAbove j k).op).app b) := fun b ↦ by
    refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp (hr b))).1 ?_
    change IsWeakEquivalence ((F.map (toZeroAbove j k).op).app b ≫ (F.map s.op).app b)
    rw [← NatTrans.comp_app, ← F.map_comp, ← op_comp, fromZeroAbove_toZeroAbove, op_id, F.map_id]
    exact .of_isIso _
  change IsWeakEquivalence ((F.map (toZeroAbove j k).op).app (op (zeroAbove j k i)) ≫
    (F.obj (op k)).map (toZeroAbove j k i).op)
  have : IsIso (toZeroAbove j k i) := by
    rw [show toZeroAbove j k i = _ from dif_neg (lt_asymm hij)]
    exact (eqToIso (if_neg (lt_asymm hij) : zeroAbove j k i = k i).symm).isIso_hom
  exact (hd _).comp (.of_isIso _)

end GammaSpace

end Canon
