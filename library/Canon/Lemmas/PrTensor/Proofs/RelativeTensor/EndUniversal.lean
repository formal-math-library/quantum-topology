/-
The universal property of the cocone of end points.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Fibre.ActiveCocones
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.EndUniversal
import Canon.Lemmas.PrTensor.Proofs.RelativeTensor.EndBalanced

/-!
# The universal property of the cocone of end points

The relative tensor product of two bimodule categories is the colimit of their bar construction: the
cocone of end points is universal among the cocones with active 1-cells to a category, because these
are the balanced functors of pairs of cells.

## Main definitions and results

* `PrTensor.endBalanced`: the balanced functor of the composite of the cocone of end points and a
  1-cell is the composition of cells, followed by the functor of the 1-cell.
* `PrTensor.isUniversalWithin_endCocone`: the universal property.
-/

universe w

open CategoryTheory Simplicial Limits Published2.DuskinNerve
open ComparisonTheorems.TCPresentation hiding spine
open SSet hiding spine
open BraidedDualizability.TensModel (Collage CollagePoint)
open BraidedDualizability.TensModel.CollagePoint (cellFunctor spine)

namespace PrTensor

section Exact

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (PrOp2.{w} k)} (ρ : PointReading B X.as)
  {D : Pr.{w, w, w + 1} k} (g : X.as.obj (chainVertex ends) ⟶ PrOp2.one D)

/-- A 1-cell to a category that forgets no variable sends all of them to the only index. -/
theorem index_eq_some {Y : PrOp2.{w} k} {f : Y ⟶ PrOp2.one D} (hf : ∀ i, f.index i ≠ none)
    (i : Fin Y.size) : f.index i = some (0 : Fin 1) := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
  exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- The functor of the cells between the ends is cocontinuous and linear. -/
theorem isCocontinuousLinear_outerFunctor (hg : ∀ i, g.index i ≠ none) :
    IsCocontinuousLinear k (outerFunctor ρ g) :=
  isCocontinuousLinear_total ρ g (index_eq_some hg) (cellSpine B) 0
    (isCocontinuousLinear_id k (M := B.Cell 0 2 (by decide)))
    ((cellSpine B).obj (⊥_ (B.Cell 0 2 (by decide)))) fun j hj =>
      absurd (Subsingleton.elim (α := Fin 1) _ _) hj

/-- The cocontinuous functor of the cells between the ends that an active 1-cell is. -/
def endCocontinuous (hg : ∀ i, g.index i ≠ none) :
    Canon.CocontinuousLinearFunctor k (B.Cell 0 2 (by decide)) D :=
  ⟨outerFunctor ρ g, (isCocontinuousLinear_outerFunctor ρ g hg).1,
    (isCocontinuousLinear_outerFunctor ρ g hg).2.1, (isCocontinuousLinear_outerFunctor ρ g hg).2.2⟩

end Exact

section Balanced

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (PrOp2.{w} k)} (ρ : PointReading B X.as)
  {D : Pr.{w, w, w + 1} k} (g : X.as.obj (chainVertex ends) ⟶ PrOp2.one D)

/-- The value of the composite of the cocone of end points and a 1-cell, as a functor of two
variables. -/
noncomputable def endNatIso : legFunctor ρ (endCompose g) ≅
    B.comp (i := 0) (j := 1) (l := 2) (by decide) (by decide) ⋙
      (Functor.whiskeringRight _ _ _).obj (outerFunctor ρ g) :=
  NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => (endPair ρ g).app (m, n))
    fun {n n'} f => ((endPair ρ g).hom.naturality
      (CategoryTheory.Prod.mkHom (𝟙 m) f : (m, n) ⟶ (m, n'))).trans
        (congrArg (fun a => _ ≫ (outerFunctor ρ g).map a) (uncurry_map_right _ m f)))
    fun {m m'} f => NatTrans.ext (funext fun n => ((endPair ρ g).hom.naturality
      (CategoryTheory.Prod.mkHom f (𝟙 n) : (m, n) ⟶ (m', n))).trans
        (congrArg (fun a => _ ≫ (outerFunctor ρ g).map a) (uncurry_map_left _ f n)))

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- The balanced functor of a cocone, with its cocontinuity. -/
noncomputable abbrev cocontinuousLeg
    (F : Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape (PrOp2.one D))
    (hF : IsActiveCocone F) :
    Canon.CocontinuousBalancedFunctor k (B.Cell 1 1 le_rfl) (B.Cell 0 1 (by decide))
      (B.Cell 1 2 (by decide)) D :=
  ⟨balancedLeg ρ F hF, isCocontinuousBilinear_legFunctor ρ F hF⟩

variable (B D) in
/-- Composition with the composition of cells, from cocontinuous linear functors to balanced
functors. -/
def postcompMul : Canon.CocontinuousLinearFunctor k (B.Cell 0 2 (by decide)) D ⥤
    Canon.CocontinuousBalancedFunctor k (B.Cell 1 1 le_rfl) (B.Cell 0 1 (by decide))
      (B.Cell 1 2 (by decide)) D :=
  Canon.BalancedFunctor.cocontinuousPostcomp
    (B := B.balanced (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    ⟨B.cocontinuous_left _ _, B.cocontinuous_right _ _⟩ D

/-- Composition with the composition of cells is an equivalence for a Morita collage. -/
theorem isEquivalence_postcompMul (hB : B.IsMoritaDiagram) : (postcompMul B D).IsEquivalence :=
  (hB.universal (i := 0) (j := 1) (l := 2) (by decide) (by decide)).isEquivalence D

/-- **The balanced functor of the cocone of end points** is the composition of cells. -/
noncomputable def endBalanced (hF : IsActiveCocone (endCompose g)) (hg : ∀ i, g.index i ≠ none) :
    cocontinuousLeg ρ (endCompose g) hF ≅ (postcompMul B D).obj (endCocontinuous ρ g hg) :=
  ObjectProperty.isoMk _ <| balancedIso (endNatIso ρ g) fun m c n => by
    obtain ⟨e, he⟩ := exists_triple_eq (B := B) (m, c, n)
    obtain rfl : e.cell 0 1 (by decide) = m := congrArg (fun p => p.1) he
    obtain rfl : e.cell 1 2 (by decide) = c := congrArg (fun p => p.2.1) he
    obtain rfl : e.cell 2 3 (by decide) = n := congrArg (fun p => p.2.2) he
    exact legBalancing_endPair ρ g e

end Balanced

section OneCells

variable {k : Type w} [Field k]

/-- The inverse of a cocontinuous linear equivalence is cocontinuous and linear. -/
theorem isCocontinuousLinear_inverse {A A' : Type (w + 1)} [Category.{w} A] [Preadditive A]
    [Linear k A] [Category.{w} A'] [Preadditive A'] [Linear k A'] (e : A ≌ A')
    (h : IsCocontinuousLinear k e.functor) : IsCocontinuousLinear k e.inverse := by
  obtain ⟨h₁, h₂, -⟩ := h
  exact ⟨e.inverse_additive, e.inverseLinear k, inferInstance⟩

variable {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (PrOp2.{w} k)} (ρ : PointReading B X.as)
  {D : Pr.{w, w, w + 1} k}

/-- The cells between the ends are the family at the chain `0, 2`. -/
instance : (endTotal ρ).IsEquivalence := by
  have h₁ : (cellSpine B).IsEquivalence :=
    { faithful := ⟨fun h => congrFun h 0⟩
      full := ⟨fun f => ⟨f 0, funext fun i => match i with
        | 0 => rfl⟩⟩
      essSurj := Functor.essSurj_of_surj fun s => ⟨s 0, funext fun i => match i with
        | 0 => rfl⟩ }
  have h₂ := isEquivalence_total ρ.toCellReading ends
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ (cellSpine B) (ρ.total ends) h₁ h₂

/-- Every cocontinuous linear functor of the cells between the ends is a 1-cell. -/
theorem exists_outerFunctor_iso {G : B.Cell 0 2 (by decide) ⥤ D}
    (hG : Canon.IsCocontinuousLinear k G) :
    ∃ g : X.as.obj (chainVertex ends) ⟶ PrOp2.one D, (∀ i, g.index i ≠ none) ∧
      Nonempty (outerFunctor ρ g ≅ G) := by
  let E := (endTotal ρ).asEquivalence
  refine ⟨PrOp2.Hom.ofMulti (E.inverse ⋙ G) fun i x => ?_, fun i => Option.some_ne_none _,
    ⟨Functor.isoWhiskerRight E.unitIso.symm G⟩⟩
  have hi (j : Fin (X.as.obj (chainVertex ends)).size) : i = j :=
    Fin.cast_injective (ρ.size_eq (chainVertex ends)) (Subsingleton.elim (α := Fin 1) _ _)
  obtain ⟨η⟩ := nonempty_iso_comp_single (𝟭 (X.as.obj (chainVertex ends)).total) i x fun j h =>
    absurd (hi j) h
  let E' : B.Cell 0 2 (by decide) ≌ (X.as.obj (chainVertex ends)).cat i :=
    .mk (endTotal ρ ⋙ Pi.eval _ i) (single x i ⋙ E.inverse)
      (E.unitIso ≪≫ Functor.isoWhiskerLeft (endTotal ρ) (Functor.isoWhiskerRight η E.inverse))
      (Functor.isoWhiskerLeft (single x i) (Functor.isoWhiskerRight E.counitIso (Pi.eval _ i)) ≪≫
        eqToIso (single_comp_eval_self x i))
  have h₁ (j : Fin 1) : IsCocontinuousLinear k (cellSpine B ⋙ Pi.eval _ j) := match j with
    | 0 => isCocontinuousLinear_id k (M := B.Cell 0 2 (by decide))
  have h₂ : IsCocontinuousLinear k E'.functor := (h₁ _).comp k
    (ρ.isCocontinuousLinear_cell (chainVertex ends) i)
  exact (isCocontinuousLinear_inverse E' h₂).comp k ⟨hG.1, hG.2, hG.3⟩

end OneCells

section Universal

variable {k : Type w} [Field k]

/-- A family with a single member is a category. -/
theorem PrOp2.exists_one_eq {X : PrOp2.{w} k} (h : X.size = 1) :
    ∃ C : Pr.{w, w, w + 1} k, PrOp2.one C = X := by
  obtain ⟨n, X⟩ := X
  obtain rfl : n = 1 := h
  exact ⟨X 0, congrArg (Sigma.mk 1) (funext fun i => congrArg X (Subsingleton.elim _ _))⟩

variable {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (PrOp2.{w} k)} (ρ : PointReading B X.as)
  {D : Pr.{w, w, w + 1} k} {g g' : X.as.obj (chainVertex ends) ⟶ PrOp2.one D}

/-- A 2-cell between two active 1-cells as a transformation of cocontinuous functors of the cells
between the ends. -/
def endHom (hg : ∀ i, g.index i ≠ none) (hg' : ∀ i, g'.index i ≠ none) (θ : g ⟶ g') :
    endCocontinuous ρ g hg ⟶ endCocontinuous ρ g' hg' :=
  ObjectProperty.homMk (Functor.whiskerLeft (endTotal ρ)
    (Functor.whiskerRight θ.natTrans (Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0)))

/-- The 2-cells between active 1-cells are the transformations of the cocontinuous functors. -/
theorem bijective_endHom (hg : ∀ i, g.index i ≠ none) (hg' : ∀ i, g'.index i ≠ none) :
    Function.Bijective (endHom ρ hg hg') := by
  have h (η : endCocontinuous ρ g hg ⟶ endCocontinuous ρ g' hg') :
      ∃! θ, endHom ρ hg hg' θ = η := by
    obtain ⟨θ, hθ, h⟩ := PrOp2.Hom.existsUnique_whiskerLeft_multi_eq (endTotal ρ)
      (funext fun i => (index_eq_some hg i).trans (index_eq_some hg' i).symm) η.hom
    exact ⟨θ, ObjectProperty.hom_ext _ (NatTrans.ext (funext hθ)), fun θ' h' =>
      h θ' fun e => NatTrans.congr_app (congrArg (fun f => f.hom) h') e⟩
  exact Function.bijective_iff_existsUnique _ |>.2 h

/-- The modification of the composites of the cocone of end points that a 2-cell gives. -/
noncomputable def composeHom (θ : g ⟶ g') : endCompose g ⟶ endCompose g' :=
  Bicategory.whiskerLeft (endCocone X) (Diagrams.constHom _ θ)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

variable {F G : Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape (PrOp2.one D)}

/-- The transformation of cocontinuous balanced functors that a modification of cocones is. -/
noncomputable def cocontinuousHom (hF : IsActiveCocone F) (hG : IsActiveCocone G) (α : F ⟶ G) :
    cocontinuousLeg ρ F hF ⟶ cocontinuousLeg ρ G hG :=
  ObjectProperty.homMk (balancedHom ρ hF hG α)

/-- Modifications of cocones are transformations of cocontinuous balanced functors. -/
theorem bijective_cocontinuousHom (hF : IsActiveCocone F) (hG : IsActiveCocone G) :
    Function.Bijective (cocontinuousHom ρ hF hG) :=
  ⟨fun _ _ h => (bijective_balancedHom ρ hF hG).1 (congrArg (fun f => f.hom) h), fun η =>
    let ⟨α, hα⟩ := (bijective_balancedHom ρ hF hG).2 η.hom
    ⟨α, ObjectProperty.hom_ext _ hα⟩⟩

/-- The transformation of balanced functors that the modification gives. -/
theorem cocontinuousHom_composeHom (hF : IsActiveCocone (endCompose g))
    (hF' : IsActiveCocone (endCompose g')) (hg : ∀ i, g.index i ≠ none)
    (hg' : ∀ i, g'.index i ≠ none) (θ : g ⟶ g') :
    cocontinuousHom ρ hF hF' (composeHom θ) ≫ (endBalanced ρ g' hF' hg').hom =
      (endBalanced ρ g hF hg).hom ≫ (postcompMul B D).map (endHom ρ hg hg' θ) :=
  ObjectProperty.hom_ext _ <| Canon.BalancedFunctor.hom_ext (NatTrans.ext (funext fun m =>
    NatTrans.ext (funext fun n => congrFun (θ.natTrans.naturality
      ((endMul ρ isBarChain_id).hom.app ((pairSpine B).obj (m, n)))) (0 : Fin 1) |>.symm)))

/-- The composites of the cocone of end points with active 1-cells are active. -/
theorem isActiveCocone_endCompose
    (hX : ∀ i, (Diagrams.leg (endCocone X) (barVertex isBarChain_id)).index i ≠ none)
    (hg : ∀ i, g.index i ≠ none) : IsActiveCocone (endCompose g) :=
  index_eq_some fun i => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hX i)
    have h : (Diagrams.leg (endCompose g) (barVertex isBarChain_id)).index i = g.index j :=
      congrArg (fun a : Option _ => a.bind g.index) hj
    exact h ▸ hg j

include ρ in
/-- The modifications of the composites of the cocone of end points are the 2-cells. -/
theorem bijective_composeHom (hB : B.IsMoritaDiagram)
    (hX : ∀ i, (Diagrams.leg (endCocone X) (barVertex isBarChain_id)).index i ≠ none)
    (hg : ∀ i, g.index i ≠ none) (hg' : ∀ i, g'.index i ≠ none) :
    Function.Bijective (composeHom : (g ⟶ g') → _) := by
  have hF := isActiveCocone_endCompose hX hg
  have hF' := isActiveCocone_endCompose hX hg'
  have := isEquivalence_postcompMul (D := D) hB
  refine (Function.Bijective.of_comp_iff' (bijective_cocontinuousHom ρ hF hF') _).1 ?_
  have h : cocontinuousHom ρ hF hF' ∘ (composeHom : (g ⟶ g') → _) =
      (Iso.homCongr (endBalanced ρ g hF hg).symm (endBalanced ρ g' hF' hg').symm) ∘
        (postcompMul B D).map ∘ endHom ρ hg hg' := funext fun θ =>
    ((Iso.eq_comp_inv (endBalanced ρ g' hF' hg')).2
      (cocontinuousHom_composeHom ρ hF hF' hg hg' θ)).trans (Category.assoc _ _ _)
  rw [h]
  exact (Equiv.bijective _).comp (((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _).comp
    (bijective_endHom ρ hg hg'))

/-- Cocones with isomorphic balanced functors are isomorphic. -/
theorem nonempty_iso_of_cocontinuousLeg {hF : IsActiveCocone F} {hG : IsActiveCocone G}
    (φ : cocontinuousLeg ρ F hF ≅ cocontinuousLeg ρ G hG) : Nonempty (F ≅ G) := by
  obtain ⟨α, hα⟩ := (bijective_cocontinuousHom ρ hF hG).2 φ.hom
  obtain ⟨β, hβ⟩ := (bijective_cocontinuousHom ρ hG hF).2 φ.inv
  refine ⟨⟨α, β, (bijective_cocontinuousHom ρ hF hF).1 ?_,
    (bijective_cocontinuousHom ρ hG hG).1 ?_⟩⟩
  · have h : cocontinuousHom ρ hF hF (α ≫ β) =
        cocontinuousHom ρ hF hG α ≫ cocontinuousHom ρ hG hF β := rfl
    rw [h, hα, hβ, φ.hom_inv_id]
    rfl
  · have h : cocontinuousHom ρ hG hG (β ≫ α) =
        cocontinuousHom ρ hG hF β ≫ cocontinuousHom ρ hF hG α := rfl
    rw [h, hα, hβ, φ.inv_hom_id]
    rfl

include ρ in
/-- **The relative tensor product is the colimit of the bar construction.**  For a diagram that is
written by a Morita collage, the cocone of end points is universal among the cocones with active
1-cells to a category. -/
theorem isUniversalWithin_endCocone (hB : B.IsMoritaDiagram)
    (hX : ∀ i, (Diagrams.leg (endCocone X) (barVertex isBarChain_id)).index i ≠ none) :
    Diagrams.IsUniversalWithin (IsActiveToOne (PrOp2.proj k)) (endCocone X) where
  exists_iso {W} G hG := by
    obtain ⟨D, rfl⟩ := PrOp2.exists_one_eq (hG (barVertex isBarChain_id)).1
    have hG' : IsActiveCocone G := index_eq_some (hG (barVertex isBarChain_id)).2
    have := isEquivalence_postcompMul (D := D) hB
    obtain ⟨g, hg, ⟨i⟩⟩ := exists_outerFunctor_iso ρ
      ((postcompMul B D).objPreimage (cocontinuousLeg ρ G hG')).property
    let i : endCocontinuous ρ g hg ≅ (postcompMul B D).objPreimage (cocontinuousLeg ρ G hG') :=
      ObjectProperty.isoMk _ i
    exact ⟨g, ⟨rfl, hg⟩, nonempty_iso_of_cocontinuousLeg ρ (endBalanced ρ g
      (isActiveCocone_endCompose hX hg) hg ≪≫ (postcompMul B D).mapIso i ≪≫
        (postcompMul B D).objObjPreimageIso (cocontinuousLeg ρ G hG'))⟩
  bijective {W g g'} hg hg' := by
    obtain ⟨D, rfl⟩ := PrOp2.exists_one_eq hg.1
    exact bijective_mapIso ((constPseudofunctor barShape (PrOp2.{w} k)).mapFunctor _ (PrOp2.one D) ⋙
      Bicategory.precomp _ (endCocone X)) (fun g => ∀ i, g.index i ≠ none)
        (fun hg hg' => bijective_composeHom ρ hB hX hg hg') hg.2 hg'.2

end Universal

end PrTensor
