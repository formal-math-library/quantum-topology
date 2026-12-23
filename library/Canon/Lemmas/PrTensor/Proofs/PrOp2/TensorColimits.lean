/-
The tensor product of locally presentable linear categories preserves bicolimits.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.Triangles
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Bicolimits
import Canon.Lemmas.PrTensor.Proofs.PrOp2.PairCocones

/-!
# The tensor product of locally presentable linear categories preserves bicolimits

The tensor product of the members of a pair with a fixed second member is the value of the functor
over the fold of two points.  It carries the bicolimits that detect cocontinuity, such as those of
the diagrams on the nerve of a small category, to colimits.

* `PrTensor.exists_isBicolimit_detects`: the bicolimits of small diagrams detect cocontinuity.
* `PrTensor.PrOp2.isUniversalAmong_pairCocone`: the bicolimit cocone followed by the universal
  functor of two variables is universal among the cocones of functors of two variables.
* `PrTensor.PrOp2.preservesColimitsOfShape_pairRow`: the tensor product with a fixed category
  preserves colimits.
-/

universe w

open CategoryTheory Bicategory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat HigherCat Published2.DuskinNerve ComparisonTheorems.TCPresentation

noncomputable section

namespace PrTensor

variable {k : Type w} [Field k]

section

open scoped Pseudofunctor.StrongTrans
open FactorizationHomology.Bridge

variable {J : Type w} [SmallCategory J]
  {F : StrictlyUnitaryPseudofunctor (LocallyDiscrete (AsSmall.{w + 2} J)) (Pr.{w, w, w + 1} k)}

/-- The cocone of a bicolimit detects cocontinuity. -/
theorem detects_cocone {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {σ : diag F ⟶ Canon.constPseudofunctor _ D} (hσ : Canon.IsBicolimit σ) :
    PrOp2.Detects (cocone σ) := by
  intro V W B h l
  have key := IsTested.of_bijective_whiskerLeft (T := glueDescend σ) (D := W)
    (isUniversal_glueDescend hσ).bijective (X := V) (B ⋙ PrOp2.functors (toPr D) W)
    (fun v => isTested_id_iff.2
      ⟨(B.obj v).additive, (B.obj v).linear, (B.obj v).preservesColimits⟩)
    (fun a => by
      obtain ⟨⟨j, x⟩, rfl⟩ :=
        (Localization.Construction.objEquiv (invertedArrows (diag F))).surjective a
      obtain ⟨h₁, h₂, h₃⟩ := h (nerveEquiv.symm (AsSmall.up.obj j)) x
      exact ⟨h₁, h₂, h₃⟩) l
  exact ⟨key.additive, key.linear, key.preservesColimits⟩

variable (J) in
/-- **Diagrams on the nerve of a small category have bicolimits that detect cocontinuity.** -/
theorem exists_isBicolimit_detects
    (X : Diagrams (nerve (AsSmall.{w + 2} J)) (Pr.{w, w, w + 1} k)) :
    ∃ (L : Pr.{w, w, w + 1} k) (c : X ⟶ Diagrams.const _ L),
      Diagrams.IsBicolimit c ∧ PrOp2.Detects c := by
  obtain ⟨X⟩ := X
  obtain ⟨F, rfl⟩ := nerveDiagram_surjective X
  obtain ⟨D, σ, hσ⟩ := exists_isBicolimit (F := diag F)
  exact ⟨_, _, isBicolimit_cocone hσ, detects_cocone hσ⟩

end

namespace PrOp2

variable (k) in
/-- The projection of the Duskin nerve of the category of operators to the pointed finite sets. -/
abbrev operatorProj : duskinNerve (PrOp2.{w} k) ⟶ NFin.{w + 2} :=
  firstRow (PrOp2.{w} k) ≫ rowProj k ⦋0⦌

/-- The edge of the pointed finite sets under a 1-cell. -/
theorem operatorProj_cellEdge {X Y : PrOp2.{w} k} (f : X ⟶ Y) :
    (operatorProj k).app _ (cellEdge f) = ComposableArrows.mk₁ f.index :=
  (congrArg ((rowProj k ⦋0⦌).app _) (firstRow_cellEdge f)).trans (rowsProj_app_cellEdge _ _ _)

/-- The invertible 2-cells between cocontinuous linear functors are those between the operations. -/
theorem map₂Iso_onePseudofunctor_bijective {C D : Pr.{w, w, w + 1} k} (f g : C ⟶ D) :
    Function.Bijective fun θ : f ≅ g => onePseudofunctor.map₂Iso θ :=
  ⟨(oneFunctor C D).mapIso_injective, fun θ =>
    ⟨(oneFunctor C D).preimageIso θ, Iso.ext ((oneFunctor C D).map_preimage _)⟩⟩

/-- A functor that is bijective on the morphisms between two objects, in both directions, and
injective on their endomorphisms is bijective on isomorphisms. -/
theorem bijective_mapIso {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b : C}
    (h : Function.Bijective fun f : a ⟶ b => F.map f)
    (h' : Function.Bijective fun f : b ⟶ a => F.map f)
    (ha : Function.Injective fun f : a ⟶ a => F.map f)
    (hb : Function.Injective fun f : b ⟶ b => F.map f) :
    Function.Bijective fun f : a ≅ b => F.mapIso f := by
  refine ⟨fun f g H => Iso.ext (h.1 (congrArg Iso.hom H)), fun e => ?_⟩
  obtain ⟨f, hf⟩ := h.2 e.hom
  obtain ⟨g, hg⟩ := h'.2 e.inv
  simp only at hf hg
  exact ⟨⟨f, g, ha (by simp [hf, hg]), hb (by simp [hf, hg])⟩, Iso.ext hf⟩

variable {K : SSet.{w + 2}} {X : Diagrams K (Pr.{w, w, w + 1} k)} {L V Q : Pr.{w, w, w + 1} k}
  {c : X ⟶ Diagrams.const K L}

/-- **The bicolimit cocone followed by the universal functor of two variables is universal** among
the cocones of functors of two variables under the pairs with second member `V`. -/
theorem isUniversalAmong_pairCocone (hc : Diagrams.IsBicolimit c) (hd : Detects c)
    {u : pair L V ⟶ one Q} (hu : IsFold u) (hu' : IsCoCartesianEdge (operatorProj k) (cellEdge u)) :
    Diagrams.IsUniversalAmong onePseudofunctor
      (fun x W (f : pair (X.as.obj x) V ⟶ one W) => IsFold f)
      (pairCocone V c ≫ Diagrams.constMap K u : pairs V X ⟶ Diagrams.const K (one Q)) where
  exists_iso {W} G hG := by
    obtain ⟨h, hh, ⟨α⟩⟩ := exists_pairCocone_iso hc hd (W := W) (G := G) hG
    obtain ⟨g, -, ⟨β⟩⟩ := exists_comp_iso_of_isCoCartesianEdge hu' (h := h)
      ((operatorProj_cellEdge h).trans ((congrArg ComposableArrows.mk₁
        (funext fun i => (hh i).trans (hu i).symm)).trans (operatorProj_cellEdge u).symm))
    have hg : g.index = 𝟙 _ := funext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      have h₁ : (u ≫ g).index (0 : Fin 2) = some (0 : Fin 1) :=
        (congrFun β.hom.2 (0 : Fin 2)).trans (hh 0)
      have h₂ : (u ≫ g).index (0 : Fin 2) = g.index (0 : Fin 1) :=
        congrArg (fun i : Option (Fin 1) => i.bind g.index) (hu 0)
      exact h₂.symm.trans h₁
    obtain ⟨g, rfl⟩ := exists_oneFunctor_obj_eq g hg
    exact ⟨g, ⟨(α_ _ _ _) ≪≫ whiskerLeftIso (pairCocone V c) (Diagrams.constComp K β) ≪≫ α⟩⟩
  bijective {W} g g' := by
    have hg (g : Q ⟶ W) : IsFold (u ≫ (oneFunctor Q W).obj g) := fun i =>
      congrArg (fun i : Option (Fin 1) => i.bind (𝟙 (FinPtd.of.{w + 2} 1))) (hu i)
    have h₁ := bijective_mapIso (Diagrams.post (pairCocone V c) (one W))
      (bijective_post_pairCocone hc (hg g) (hg g')) (bijective_post_pairCocone hc (hg g') (hg g))
      (bijective_post_pairCocone hc (hg g) (hg g)).1
      (bijective_post_pairCocone hc (hg g') (hg g')).1
    have h₂ : Function.Bijective fun θ : (oneFunctor Q W).obj g ≅ (oneFunctor Q W).obj g' =>
        whiskerLeftIso u θ :=
      ⟨whiskerLeftIso_injective hu', exists_whiskerLeftIso_eq hu'
        ((operatorProj_cellEdge ((oneFunctor Q W).obj g)).trans
          (operatorProj_cellEdge ((oneFunctor Q W).obj g')).symm)⟩
    let A (g : Q ⟶ W) : (pairCocone V c ≫ Diagrams.constMap K u) ≫
        Diagrams.constMap K ((oneFunctor Q W).obj g) ≅ pairCocone V c ≫
          Diagrams.constMap K (u ≫ (oneFunctor Q W).obj g) :=
      (α_ _ _ _) ≪≫ whiskerLeftIso (pairCocone V c) (Diagrams.constComp K (Iso.refl _))
    have h : (fun θ : g ≅ g' => whiskerLeftIso (pairCocone V c ≫ Diagrams.constMap K u)
        ((constPseudofunctor K (PrOp2 k)).map₂Iso (onePseudofunctor.map₂Iso θ))) =
      Iso.isoCongr (A g).symm (A g').symm ∘
        (fun θ => (Diagrams.post (pairCocone V c) (one W)).mapIso θ) ∘
          (fun θ => whiskerLeftIso u θ) ∘ fun θ : g ≅ g' => onePseudofunctor.map₂Iso θ := by
      refine funext fun θ => Iso.ext ?_
      refine ((Iso.eq_comp_inv (A g')).2 ?_).trans (Category.assoc _ _ _)
      refine Diagrams.modification_ext fun x => ?_
      have key {a b c d : PrOp2.{w} k} (p : a ⟶ b) (u : b ⟶ c) {g g' : c ⟶ d} (θ : g ⟶ g') :
          (p ≫ u) ◁ θ ≫ (α_ p u g').hom ≫ p ◁ 𝟙 (u ≫ g') =
            ((α_ p u g).hom ≫ p ◁ 𝟙 (u ≫ g)) ≫ p ◁ (u ◁ θ) := by
        simp
      exact key (Diagrams.leg (pairCocone V c) x) u ((oneFunctor Q W).map θ.hom)
    exact (congrArg Function.Bijective h).mpr ((Equiv.bijective _).comp
      (h₁.comp (h₂.comp (map₂Iso_onePseudofunctor_bijective g g'))))

variable (k) in
/-- The projection of the Duskin nerve is that of the first row. -/
theorem isPullback_firstRow :
    IsPullback (firstRow (PrOp2.{w} k)) (operatorProj k) (rowProj k ⦋0⦌) (𝟙 _) :=
  .of_horiz_isIso ⟨(Category.comp_id _).symm⟩

variable (k) in
/-- The infinity-category underlying the category of operators is the Duskin nerve of the bicategory
of locally presentable categories. -/
theorem exists_underlying_iso :
    ∃ e : duskinNerve (Pr.{w, w, w + 1} k) ≅ underlying (operatorProj k),
      e.hom ≫ (underlying (operatorProj k)).ι = duskinMap onePseudofunctor := by
  obtain ⟨ε, hε⟩ := exists_fibre_iso_of_isPullback (isPullback_firstRow k) (s := NFin.pt 1)
    (v := NFin.pt 1) rfl
  refine ⟨asIso (toFirstRow k) ≪≫ ε.symm, ?_⟩
  rw [← cancel_mono (firstRow (PrOp2.{w} k)), ← toFirstRow_comp_ι]
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc, ← hε, Iso.inv_hom_id_assoc]

variable (V) in
/-- **The tensor product with a fixed category preserves colimits** if the diagrams of their shape
have bicolimits that detect cocontinuity. -/
theorem preservesColimitsOfShape_pairRow (hK : ∀ X : Diagrams K (Pr.{w, w, w + 1} k),
      ∃ (L : Pr.{w, w, w + 1} k) (c : X ⟶ Diagrams.const K L), Diagrams.IsBicolimit c ∧ Detects c)
    {T : (fibre (rowProj k ⦋0⦌) (NFin.pt 2) : SSet.{w + 2}) ⟶ fibre (rowProj k ⦋0⦌) (NFin.pt 1)}
    (hT : IsAssociatedFunctor (rowProj k ⦋0⦌) (NFin.fold 2) T) :
    PreservesColimitsOfShape K (pairRow V ≫ T) := by
  have hp := isSymmetricMonoidal_rowsProj k (op fun _ => ⦋0⦌)
  have := FoundationalLemmas.quasicategory_underlying ⟨_, rowProj k ⦋0⦌, hp⟩
  refine preservesColimitsOfShape_of_exists _ fun d => ?_
  obtain ⟨X, rfl⟩ := Diagram.homEquiv.surjective d
  obtain ⟨L, c, hc, hd⟩ := hK ⟨X⟩
  obtain ⟨h, h₀, hr, hh⟩ := hc.isUniversal.exists_isColimitCocone
  refine ⟨h, _, h₀, hh, ?_⟩
  obtain ⟨H, hH, H₀, H₁⟩ := hT
  obtain ⟨e, he⟩ := exists_underlying_iso k
  let h' : K ⊗ Δ[1] ⟶ duskinNerve (Pr.{w, w, w + 1} k) :=
    h ≫ pairRow V ≫ T ≫ inv (toFirstRow k)
  let S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ duskinNerve (PrOp2.{w} k) :=
    (h ≫ pairRow V) ▷ Δ[1] ≫ H ≫ inv (firstRow _)
  have hP : pairRow V ≫ (fibre (rowProj k ⦋0⦌) (NFin.pt 2)).ι ≫ inv (firstRow _) =
      duskinMap (pairPseudofunctor V) := by
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact Subcomplex.lift_ι _ _
  have hO : T ≫ (fibre (rowProj k ⦋0⦌) (NFin.pt 1)).ι ≫ inv (firstRow _) =
      (T ≫ inv (toFirstRow k)) ≫ duskinMap onePseudofunctor := by
    have h : (fibre (rowProj k ⦋0⦌) (NFin.pt 1)).ι ≫ inv (firstRow _) =
        inv (toFirstRow k) ≫ duskinMap onePseudofunctor := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
      exact toFirstRow_comp_ι k
    rw [h, Category.assoc]
  have S₀ : ι₀ ≫ S = h ≫ duskinMap (pairPseudofunctor V) := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, H₀, Category.assoc, hP]
  have S₁ : ι₁ ≫ S = h' ≫ duskinMap onePseudofunctor := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, H₁, Category.assoc T, hO]
    simp only [h', Category.assoc]
  obtain ⟨Q, hQ⟩ := exists_cellVertex_eq
    ((pairRow V ≫ T ≫ inv (toFirstRow k)).app _ (cellVertex L))
  have hE (v : (fibre (rowProj k ⦋0⦌) (NFin.pt 2) : SSet.{w + 2}) _⦋0⦌) :
      IsCoCartesianEdge (operatorProj k)
        (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H ≫ inv (firstRow _))) := by
    refine .of_isPullback (isPullback_firstRow k) ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact hH.2 v
  obtain ⟨u, hu⟩ := exists_cellEdge_eq (x := pair L V) (y := one Q) (E := SSet.yonedaEquiv
    (lift (SSet.const ((pairRow V).app _ (cellVertex L))) (𝟙 Δ[1]) ≫ H ≫ inv (firstRow _)))
      ((δ_one_component _ _).trans (by
        rw [← Category.assoc ι₀, H₀]
        exact (congrArg (fun φ => φ.app _ (cellVertex L)) hP).trans (duskinMap_cellVertex _ L)))
      ((δ_zero_component _ _).trans (by
        rw [← Category.assoc ι₁, H₁, Category.assoc, hO]
        exact (congrArg ((duskinMap onePseudofunctor).app _) hQ.symm).trans
          (duskinMap_cellVertex _ Q)))
  have hS : ι₁ ▷ Δ[1] ≫ S = snd K Δ[1] ≫ SSet.yonedaEquiv.symm (cellEdge u) := by
    have hc : SSet.const ((pairRow V).app _ (cellVertex L)) ▷ Δ[1] = snd K Δ[1] ≫
        lift (SSet.const ((pairRow V).app _ (cellVertex L))) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hu, Equiv.symm_apply_apply, ← Category.assoc (snd K Δ[1]), ← hc,
      ← MonoidalCategory.comp_whiskerRight_assoc, ← Category.assoc ι₁, hh.1, const_comp]
  have hu₁ : IsFold u := by
    have h : (operatorProj k).app _ (cellEdge u) = (NFin.fold 2).edge := by
      rw [hu, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, hH.1,
        lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    have hi : u.index = FinPtd.fold.{w + 2} 2 := eq_of_heq (congr_arg_heq
      (fun A : ComposableArrows FinPtd.{w + 2} 1 => A.hom) ((operatorProj_cellEdge u).symm.trans h))
    exact fun i => congrFun hi i
  have hu₂ : IsCoCartesianEdge (operatorProj k) (cellEdge u) := hu ▸ hE _
  obtain ⟨T₁, T₂, h₁, h₂, h₃, h₄, h₅⟩ := exists_triangles_of_square S
  obtain ⟨F, hF, ⟨α⟩⟩ := exists_isReadAs_comp (G := T₁) (Λ := pairCocone V c)
    (F := Diagrams.constMap K u) (by rw [h₁, S₀]; exact hr.mapCocone _)
      (by rw [h₂, hS]; exact isReadAs_constMap u)
  have key : IsColimitCocone h' (cellVertex Q) :=
    ((isUniversalAmong_pairCocone hc hd hu₁ hu₂).of_iso α).isColimitCocone he
      (fun f g => map₂Iso_onePseudofunctor_bijective f g) (G := T₂) (h₄.trans S₁)
      (by rw [← Category.assoc, hh.1, const_comp, hQ])
      (fun x => by
        rw [h₃]
        exact isCoCartesianEdge_component_whiskerRight ι₀
          (isCoCartesianEdge_component_whiskerRight (h ≫ pairRow V) hE) x) (h₅ ▸ hF)
      fun x W f hf i => by
        have hf' : Hom.index f = Hom.index (Diagrams.leg F x) := eq_of_heq (congr_arg_heq
          (fun A : ComposableArrows FinPtd.{w + 2} 1 => A.hom)
            ((operatorProj_cellEdge f).symm.trans (hf.trans (operatorProj_cellEdge _))))
        exact (congrFun (hf'.trans (α.hom.app x).2.symm) i).trans
          (isFold_pairCocone_comp c hu₁ x i)
  refine (congrArg₂ IsColimitCocone ?_ ?_).mp (key.comp_iso (asIso (toFirstRow k)))
  · simp [h']
  · have h : (pairRow V ≫ T ≫ inv (toFirstRow k)) ≫ toFirstRow k = pairRow V ≫ T := by simp
    exact (congrArg ((toFirstRow k).app _) hQ).trans
      (congrArg (fun φ => φ.app _ (cellVertex L)) h)

end PrOp2

end PrTensor

end
