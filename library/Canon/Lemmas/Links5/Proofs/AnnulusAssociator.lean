/-
The associativity of the action of annuli on a marked disc in the reduction of factorization
homology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CompareImages
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GapPaths
import Canon.Lemmas.Links5.Proofs.AnnulusLayers
import Canon.Lemmas.Published5.IsotopyIsomorphism

/-!
# The associativity of the action of annuli on a marked disc

Two annuli can be put around a marked disc in each other first or one after the other, and a functor
on marked surfaces compares the results along an isotopy.  This is the associativity isomorphism of
the action of annuli on the marked disc, `Published5.IsAnnulusAssociator`.  The reduction of
factorization homology to marked discs makes the same comparison, `RingLayers.inTurn`, with three
differences.

* It goes in the opposite direction, from two annuli in turn to their product.
* Its first annulus is the outer one.
* It embeds the annuli by other radial maps.  Radial maps form a convex set, so that all isotopies
  through them compare the results in the same way.

## Main results

* `Links5.AnnulusAction.exists_isAnnulusAssociator`: the associativity isomorphism exists.
* `Links5.AnnulusAction.inTurn_inv_eq`: **the comparison of the reduction is the inverse of the
  associativity isomorphism**, between two isotopies through radial maps.
-/

universe u w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve
open FactorizationHomology FactorizationHomology.Bridge FactorizationHomology.MarkedPointSurface
open DiskFunctor DiskFunctor.Elements PrTensor PrTensor.PrOp.Fam Published5

noncomputable section

namespace Links5.AnnulusAction

/-! ### Comparisons along paths -/

section Path

universe v uC vC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}

theorem fibre_carry_comp_carry {X Y Z : {D : C // P D}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    (x : F.obj X) :
    Hom.fibre (carry f x ≫ carry g _) = (F.mapComp f g _ rfl).hom.app x := by
  refine (comp_fibre _ _).trans ?_
  change _ ≫ (F.app g).map (𝟙 _) ≫ 𝟙 _ = _
  simp

/-- The comparison along a path between composites, in terms of the functor. -/
theorem pathCompare_carry {X Y Y' Z : {D : C // P D}} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1}
    {f' : X.1 ⟶ Y'.1} {g' : Y'.1 ⟶ Z.1} (γ : Path (f ≫ g) (f' ≫ g')) (x : F.obj X) :
    (pathCompare (carry f x ≫ carry g _) (carry f' x ≫ carry g' _) γ).hom =
      (F.mapComp f g _ rfl).inv.app x ≫ ((F.map X Z).map (X := ⟨f ≫ g⟩) (Y := ⟨f' ≫ g'⟩)
        (Path.Homotopic.Quotient.mk γ)).app x ≫ (F.mapComp f' g' _ rfl).hom.app x := by
  rw [← cancel_epi ((F.mapComp f g _ rfl).hom.app x), Iso.hom_inv_id_app_assoc,
    ← fibre_carry_comp_carry f' g', ← fibre_carry_comp_carry f g]
  exact (asIso (Hom.fibre (Y := ⟨Z, _⟩) (carry f x ≫ carry g _))).hom_inv_id_assoc _

end Path

section Layers

universe uC vC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P} {G : RingOverlap F}
  (L : RingLayers G) {T T₁ T₀ : {D : C // P D}} (r : L.four.1 ⟶ T.1) (f f' : T.1 ⟶ T₁.1)
  (g : T₁.1 ⟶ T₀.1) (o : T₀.1 ⟶ G.right₀.1)
  (P₀ : F.obj G.left₀) (z₁ z₂ : F.obj G.ring) (m : F.obj G.right₀)

/-- The element of the four, carried to the marked object by four morphisms in turn. -/
abbrev toMarked : L.fourPt P₀ z₁ z₂ m ⟶
    ⟨G.right₀, (F.app o).obj ((F.app g).obj ((F.app f).obj ((F.app r).obj
      (L.fourObj P₀ z₁ z₂ m))))⟩ :=
  (carry r _ ≫ carry f _ ≫ carry g _) ≫ postHom o _

/-- The product of two rings glued to the marked object, compared along a path. -/
def productCompare (δ : Path ((L.middle ≫ G.left) ≫ G.snd) ((r ≫ f ≫ g) ≫ o)) :
    (G.actIn.obj m).obj ((L.mul.obj z₁).obj z₂) ≅ (F.app o).obj ((F.app g).obj ((F.app f).obj
      ((F.app r).obj (L.fourObj P₀ z₁ z₂ m)))) :=
  pathCompare (L.inProduct P₀ z₁ z₂ m) (toMarked L r f g o P₀ z₁ z₂ m)
    (δ.cast (L.inProduct_base P₀ z₁ z₂ m) rfl)

/-- Two rings glued to the marked object in turn, compared along a path. -/
def twiceCompare (δ : Path ((r ≫ f ≫ g) ≫ o) ((L.first ≫ G.left) ≫ G.snd)) :
    (F.app o).obj ((F.app g).obj ((F.app f).obj ((F.app r).obj (L.fourObj P₀ z₁ z₂ m)))) ≅
      (G.actIn.obj ((G.actIn.obj m).obj z₂)).obj z₁ :=
  pathCompare (toMarked L r f g o P₀ z₁ z₂ m) (L.inTwice P₀ z₁ z₂ m)
    (δ.cast rfl (L.inTwice_base P₀ z₁ z₂ m))

/-- The associativity of the action of rings, through other morphisms. -/
theorem inTurn_inv (γ : Path (f ≫ g) (f' ≫ g))
    (δ : Path ((L.middle ≫ G.left) ≫ G.snd) ((r ≫ f ≫ g) ≫ o))
    (δ' : Path ((r ≫ f' ≫ g) ≫ o) ((L.first ≫ G.left) ≫ G.snd))
    (h : (pathPostcomp hC L.leftPath G.snd rfl rfl).symm.Homotopic
      (δ.trans ((pathPostcomp hC (pathPrecomp hC r γ rfl rfl) o rfl rfl).trans δ'))) :
    (L.inTurn P₀ z₁ z₂ m).inv = (productCompare L r f g o P₀ z₁ z₂ m δ).hom ≫
      (F.app o).map (pathCompare (carry f _ ≫ carry g _) (carry f' _ ≫ carry g _) γ).hom ≫
        (twiceCompare L r f' g o P₀ z₁ z₂ m δ').hom := by
  have e₁ := pathCompare_postHom (n := carry r (L.fourObj P₀ z₁ z₂ m) ≫ carry f _ ≫ carry g _)
    (n' := carry r (L.fourObj P₀ z₁ z₂ m) ≫ carry f' _ ≫ carry g _)
    (pathPrecomp hC r γ rfl rfl) o (pathPostcomp hC (pathPrecomp hC r γ rfl rfl) o rfl rfl)
    fun _ => rfl
  have e₂ := pathCompare_precomp (carry r (L.fourObj P₀ z₁ z₂ m))
    (m := carry f ((F.app r).obj (L.fourObj P₀ z₁ z₂ m)) ≫ carry g _)
    (m' := carry f' ((F.app r).obj (L.fourObj P₀ z₁ z₂ m)) ≫ carry g _)
    (pathPrecomp hC r γ rfl rfl) γ rfl rfl fun _ => rfl
  rw [← e₂, ← e₁, RingLayers.inTurn, pathCompare_inv, productCompare, twiceCompare,
    pathCompare_trans, pathCompare_trans]
  exact congrArg Iso.hom (pathCompare_homotopic (homotopic_cast h (L.inProduct_base P₀ z₁ z₂ m)
    (L.inTwice_base P₀ z₁ z₂ m) (fun _ => rfl) (trans_apply_congr (fun _ => rfl)
      (trans_apply_congr (fun _ => rfl) fun _ => rfl))))

end Layers

/-! ### The associativity isomorphism -/

/-- Two annuli put in each other, beside the marked disc. -/
def stack : (discBeside.{w} 2).1 ⟶ (discBeside 1).1 :=
  ⟨exists_stack.choose, exists_stack.choose_spec.coversMarks⟩

/-- The first of two annuli put around the marked disc, the second beside it. -/
def attachFirst : (discBeside.{w} 2).1 ⟶ (discBeside 1).1 :=
  ⟨exists_attachFirst.choose, exists_attachFirst.choose_spec.coversMarks⟩

/-- An annulus put around the marked disc. -/
def attach : (discBeside.{w} 1).1 ⟶ (discBeside 0).1 :=
  ⟨exists_attach.choose, exists_attach.choose_spec.coversMarks⟩

/-- The isotopy between the two ways to put two annuli around the marked disc. -/
def around : Path (stack.{w} ≫ attach) (attachFirst ≫ attach) :=
  FamClass.liftPath (exists_around exists_stack.choose_spec exists_attachFirst.choose_spec
    exists_attach.choose_spec).choose

theorem isGivenBy_around (t : unitInterval) :
    IsGivenBy (around.{w} t).1 fun i => (0, aroundMaps t i) := fun i => by
  have h := (exists_around exists_stack.{w + 1}.choose_spec exists_attachFirst.choose_spec
    exists_attach.choose_spec).choose_spec t i
  fin_cases i <;> exact h

section Associator

variable {k : Type w} [CommRing k]

/-- Every map on marked surfaces has an associativity isomorphism between the composites of its
values. -/
theorem exists_isAnnulusAssociator (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) :
    ∃ α, IsAnnulusAssociator 𝔾 (readHom (markedData 𝔾) stack) (readHom (markedData 𝔾) attachFirst)
      (readHom (markedData 𝔾) attach) α := by
  have hF := exists_stack.{w + 1}.choose_spec
  have hF' := exists_attachFirst.{w + 1}.choose_spec
  have hG := exists_attach.{w + 1}.choose_spec
  exact ⟨_, _, _, _, _, hF, hF', hG, (exists_around hF hF' hG).choose_spec,
    (congrArg (fun 𝔾 => IsInducedByIsotopy 𝔾 _ _ _ _ _ _) (CellMap.toHom_ofHom 𝔾)).mp
      ((isInducedByIsotopy_iff (CellMap.ofHom 𝔾) hF.coversMarks hG.coversMarks hF'.coversMarks
        hG.coversMarks _ _).2 (IsIso.hom_inv_id_assoc _ _))⟩

variable {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  {α : readHom (markedData 𝔾) stack ≫ readHom (markedData 𝔾) attach ⟶
    readHom (markedData 𝔾) attachFirst ≫ readHom (markedData 𝔾) attach}

/-- The components of the associativity isomorphism are comparisons along the isotopy. -/
theorem cellApp_eq (hα : IsAnnulusAssociator 𝔾 (readHom (markedData 𝔾) stack)
      (readHom (markedData 𝔾) attachFirst) (readHom (markedData 𝔾) attach) α)
    (x : (markedReading 𝔾).obj (discBeside 2)) :
    cellApp α x = (pathCompare (F := markedReading 𝔾) (carry stack x ≫ carry attach _)
      (carry attachFirst x ≫ carry attach _) around).hom := by
  obtain ⟨F, F', G, γ, hF, hF', hG, hγ, h⟩ := hα
  obtain rfl := hF.unique exists_stack.choose_spec
  obtain rfl := hF'.unique exists_attachFirst.choose_spec
  obtain rfl := hG.unique exists_attach.choose_spec
  obtain rfl : γ = (exists_around hF hF' hG).choose := Path.ext (funext fun t =>
    (hγ t).unique ((exists_around hF hF' hG).choose_spec t))
  have h' := congrArg (cellApp · x) ((isInducedByIsotopy_iff (CellMap.ofHom 𝔾) hF.coversMarks
    hG.coversMarks hF'.coversMarks hG.coversMarks _ α).1 ((congrArg
      (fun 𝔾 => IsInducedByIsotopy 𝔾 _ _ _ _ _ α) (CellMap.toHom_ofHom 𝔾)).mpr h))
  rw [pathCompare_carry]
  exact (Iso.eq_inv_comp (((markedReading 𝔾).mapComp (D := discBeside 2) (D' := discBeside 1)
    (D'' := discBeside 0) stack attach _ rfl).app x)).2 h'

end Associator

/-! ### The agreement -/

section Agreement

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : Set.range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  (P₀ : (markedReading 𝔾).obj (markedOverlap h hG hr).left₀)
  (z₁ z₂ : (markedReading 𝔾).obj (markedOverlap h hG hr).ring)
  (m : (markedReading 𝔾).obj (markedOverlap h hG hr).right₀)

/-- The isotopy between two embeddings of two annuli around the marked disc through radial maps. -/
def radialPath (S' : Surface.{w + 1} false) (p q : leftTriples) :
    Path (leftTripleHom S' p ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2))
      (leftTripleHom S' q ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2)) :=
  pathPostcomp coveringClass.continuous_comp
    ((straightPath convex_leftTriples p q).map continuous_leftTripleHom) _ rfl rfl

/-- The object of the marked disc with two annuli beside it, the inner one first. -/
def annuli : (markedReading 𝔾).obj (discBeside 2) :=
  ((markedReading 𝔾).app (X := (markedRingLayers h hG hr).four) (ofQuad S')).obj
    ((markedRingLayers h hG hr).fourObj P₀ z₁ z₂ m)

/-- Two annuli put around the marked disc in each other first: the embeddings of the reduction
compared with those of the action along an isotopy through radial maps. -/
def productIso : ((markedOverlap h hG hr).actIn.obj m).obj
      (((markedRingLayers h hG hr).mul.obj z₁).obj z₂) ≅
    ((markedReading 𝔾).app (X := discBeside 0) (Y := (markedOverlap h hG hr).right₀) toOne).obj
      (((markedReading 𝔾).app attach).obj (((markedReading 𝔾).app stack).obj
        (annuli h hG hr P₀ z₁ z₂ m))) :=
  productCompare (markedRingLayers h hG hr) (T := discBeside 2) (T₁ := discBeside 1)
    (T₀ := discBeside 0) (ofQuad S') stack attach toOne P₀ z₁ z₂ m
    ((radialPath S' (middleLeft (standardMiddle, standardLeft)) (aroundLayers 0)).cast
      (congrArg (· ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2))
        (middleHom_leftHom standardMiddle standardLeft))
      ((Category.assoc _ _ _).trans (ofQuad_comp (around.source ▸ isGivenBy_around 0))))

/-- Two annuli put around the marked disc one after the other: the embeddings of the action
compared with those of the reduction along an isotopy through radial maps. -/
def twiceIso : ((markedReading 𝔾).app (X := discBeside 0) (Y := (markedOverlap h hG hr).right₀)
      toOne).obj (((markedReading 𝔾).app attach).obj (((markedReading 𝔾).app attachFirst).obj
        (annuli h hG hr P₀ z₁ z₂ m))) ≅
    ((markedOverlap h hG hr).actIn.obj (((markedOverlap h hG hr).actIn.obj m).obj z₂)).obj z₁ :=
  twiceCompare (markedRingLayers h hG hr) (T := discBeside 2) (T₁ := discBeside 1)
    (T₀ := discBeside 0) (ofQuad S') attachFirst attach toOne P₀ z₁ z₂ m
    ((radialPath S' (aroundLayers 1) (firstLeft (standardLeft, standardLeft))).cast
      ((Category.assoc _ _ _).trans (ofQuad_comp (around.target ▸ isGivenBy_around 1)))
      (congrArg (· ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2))
        (firstHom_leftHom standardLeft standardLeft)))

/-- **The comparison of the reduction is the inverse of the associativity isomorphism** of the
action of annuli on the marked disc, between two isotopies through radial maps. -/
theorem inTurn_inv_eq {α : readHom (markedData 𝔾) stack ≫ readHom (markedData 𝔾) attach ⟶
      readHom (markedData 𝔾) attachFirst ≫ readHom (markedData 𝔾) attach}
    (hα : IsAnnulusAssociator 𝔾 (readHom (markedData 𝔾) stack) (readHom (markedData 𝔾) attachFirst)
      (readHom (markedData 𝔾) attach) α) :
    ((markedRingLayers h hG hr).inTurn P₀ z₁ z₂ m).inv =
      (productIso h hG hr P₀ z₁ z₂ m).hom ≫
        ((markedReading 𝔾).app (X := discBeside 0) (Y := (markedOverlap h hG hr).right₀) toOne).map
          (cellApp α (annuli h hG hr P₀ z₁ z₂ m)) ≫ (twiceIso h hG hr P₀ z₁ z₂ m).hom := by
  let f (p : leftTriples) :=
    leftTripleHom S' p ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2)
  rw [cellApp_eq hα]
  refine inTurn_inv (markedRingLayers h hG hr) (T := discBeside 2) (T₁ := discBeside 1)
    (T₀ := discBeside 0) (ofQuad S') stack attachFirst attach toOne P₀ z₁ z₂ m around _ _ ?_
  exact homotopic_image_of_convex convex_leftTriples (f := f)
    ((coveringClass.continuous_comp _ _ _).comp (continuous_leftTripleHom.prodMk continuous_const))
    (straightPath convex_leftTriples (firstLeft (standardLeft, standardLeft))
      (middleLeft (standardMiddle, standardLeft))).symm
    ((straightPath convex_leftTriples _ (aroundLayers 0)).trans
      (Path.trans ⟨⟨aroundLayers, continuous_aroundLayers⟩, rfl, rfl⟩
        (straightPath convex_leftTriples (aroundLayers 1) _)))
    (fun t => congrArg (· ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2))
      (quadLeftPath_eq (unitInterval.symm t)))
    (trans_apply_image (f := f) (fun _ => rfl) (trans_apply_image (f := f)
      (fun t => (Category.assoc _ _ _).trans (ofQuad_comp (isGivenBy_around t))) fun _ => rfl))

end Agreement

end Links5.AnnulusAction
