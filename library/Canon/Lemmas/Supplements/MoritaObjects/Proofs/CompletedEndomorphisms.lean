import Canon.Lemmas.Supplements.CobordismAction.DoubleDeloopings
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LoopedFamilies
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.CompletionOfOne
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.EndomorphismVertices
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.LoopedFibres
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.LoopingDirection

/-!
# The 2-endomorphisms of completions

Let `p : E ⟶ D` be the completion of a map `p₀ : X ⟶ Y` of 3-fold Segal spaces, and let `p₀` be an
equivalence below 3-morphisms along which composites of 3-morphisms lift.  Then the 2-endomorphisms
of the objects of `E` are the completions, in the last direction, of those of the objects of `X`.

The 2-endomorphisms of an object are the homotopy fibre of a map from grids of cells to their data,
and double loopings of looped parts are trivial.  So the double looping of the 2-endomorphisms is
the homotopy fibre of the double looping of `p₀`.

## Main results

* `Supplements.isDwyerKanEquivalence_iteratedLoopingMap_lifts`: double loopings of lifts.
* `Supplements.isLastCompletion_postcomp`: the 2-endomorphisms of completions.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Checks.FunctorSpace
open HigherFusion.UnitTransport (isWeakEquivalence_toUnit_loops)

noncomputable section

namespace Supplements

section Lifts

variable {X Y E D : NUpleSimplicialSpace.{u} 3} {p₀ : X ⟶ Y} {p : E ⟶ D} {e : X ⟶ E} {d : Y ⟶ D}
  (h : p₀ ≫ d = e ≫ p) {J : Type} [SmallCategory J] {S A B : J ⥤ NUpleSimplicialSpace.{u} 3}
  (i : S ⟶ A) {r : A ⟶ B} (U : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Jᵒᵖ) (he : IsCompletion e)
  (hd : IsCompletion d)
  (h₀ : ∀ K : Fin 3 → SimplexCategory, (∃ i, K i = ⦋0⦌) → IsWeakEquivalence (p₀.app (op K)))
  (h₁ : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (p₀.naturality lastComposite))))
  (hS : ∀ (G : NUpleSimplicialSpace.{u} 3), (∀ K, SSet.KanComplex (G.obj K)) →
    ∀ (b : NUpleSimplicialSpace.Obj (n := 1 + 2) (U ⋙ S.op ⋙ transformations G)) K,
      IsWeakEquivalence
        (toUnit ((iteratedLooping (n := 1) 2 (U ⋙ S.op ⋙ transformations G) b).obj K)))
  (a : ∀ G : NUpleSimplicialSpace.{u} 3, G ⟶ U ⋙ A.op ⋙ transformations G)
  (ha : ∀ {G G'} (f : G ⟶ G'), f ≫ a G' =
    a G ≫ Functor.whiskerLeft U (Functor.whiskerLeft A.op (transformationsMap f)))
  (ha' : ∀ {G}, (∀ K, SSet.KanComplex (G.obj K)) → ∀ K, IsWeakEquivalence ((a G).app K))

include he hd h₀ h₁ hS ha ha' in
/-- The double loopings of the homotopy fibres of the data of transformations.  Here the
transformations out of the values of `S` have trivial double loopings, and those out of the values
of `A` are the cells. -/
theorem isDwyerKanEquivalence_iteratedLoopingMap_liftsData {B : NUpleSimplicialSpace.{u} 3}
    {g : B ⟶ U ⋙ liftsData p₀ i} {g' : B ⟶ U ⋙ liftsData p i}
    (hg : g ≫ Functor.whiskerLeft U (liftsData.postcomp e d h i) = 𝟙 _ ≫ g')
    (kB : ∀ K, SSet.KanComplex (B.obj K)) (hB : ∀ K, IsWeakEquivalence (toUnit (B.obj K)))
    (hF : IsNFoldSegal (n := 3) (hoPullbackFunctor (Functor.whiskerLeft U (toLiftsData p₀ i)) g))
    (hF' : ∀ x, IsCompleteNFoldSegal (iteratedLooping (n := 1) 2
      (hoPullbackFunctor (Functor.whiskerLeft U (toLiftsData p i)) g') x))
    (x : NUpleSimplicialSpace.Obj (n := 1 + 2)
      (hoPullbackFunctor (Functor.whiskerLeft U (toLiftsData p₀ i)) g)) :
    IsDwyerKanEquivalence (iteratedLoopingMap (n := 1) 2 (hoPullbackFunctor.map
      (Functor.whiskerLeft U (Functor.whiskerLeft A.op (transformationsMap e))) (𝟙 _)
      (Functor.whiskerLeft U (liftsData.postcomp e d h i)) (toLiftsData_postcomp e d h i U) hg)
      (x := x) rfl) := by
  have k {G : NUpleSimplicialSpace.{u} 3} (hG : ∀ K, SSet.KanComplex (G.obj K)) (F) :
      SSet.KanComplex (coherentNat F G) := coherentNat.kanComplex_of_kanComplex hG
  have kX := he.1.kanComplex_level
  have kY := hd.1.kanComplex_level
  have kE := he.2.1.1.kanComplex_level
  have kD := hd.2.1.1.kanComplex_level
  have q {G G' : NUpleSimplicialSpace.{u} 3} {f : G ⟶ G'} (hf : IsCompletion f) : IsCompletion
      (n := 3) (Functor.whiskerLeft U (Functor.whiskerLeft A.op (transformationsMap f))) :=
    hf.of_levelwise_square (ha f) (ha' hf.1.kanComplex_level) (ha' hf.2.1.1.kanComplex_level)
      (fun _ => k hf.1.kanComplex_level _) (fun _ => k hf.2.1.1.kanComplex_level _)
  have hb (b : B.Obj) (K) : IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 B b).obj K)) :=
    isWeakEquivalence_toUnit_loops 2 kB hB b K
  have h₀' (K : Fin 3 → SimplexCategory) (hK : ∃ i, K i = ⦋0⦌) : IsWeakEquivalence
      ((Functor.whiskerLeft U (Functor.whiskerLeft A.op (transformationsMap p₀))).app (op K)) :=
    (ha' kX (op K)).of_comp_left ((congrArg IsWeakEquivalence
      (NatTrans.congr_app (ha p₀) (op K))).mp ((h₀ K hK).comp (ha' kY _)))
  have h₁' := surjective_lift_of_isWeakEquivalence (ha p₀) kX kY (fun _ => k kX _) (fun _ => k kY _)
    (ha' kX) (ha' kY) lastComposite h₁
  let α {E D : NUpleSimplicialSpace.{u} 3} (p : E ⟶ D) :=
    Functor.whiskerLeft U (Functor.whiskerLeft S.op (transformationsMap p))
  let β (D : NUpleSimplicialSpace.{u} 3) :=
    Functor.whiskerLeft U (Functor.whiskerRight (NatTrans.op i) (transformations D))
  refine isDwyerKanEquivalence_iteratedLoopingMap_map (α := α p₀) (β := β Y) (α' := α p) (β' := β D)
    (Functor.whiskerLeft U (toLiftsData p₀ i)) (Functor.whiskerLeft U (toLiftsData p i)) g g'
    (c := Functor.whiskerLeft U (Functor.whiskerLeft A.op (transformationsMap d)))
    (toLiftsData_postcomp e d h i U) hg ?_ (fun _ => k kX _) (fun _ => k kY _) kB (fun _ => k kE _)
    (fun _ => k kD _) kB (hS X kX) (hS Y kY) (hS E kE) (hS D kD) hb hb (q he) (q hd) hF hF' ?_ h₀'
    h₁' x
  · exact NatTrans.ext (funext fun k => hoPullback.map_snd _ _ _
      (by rw [← coherentNat.postcomp_comp, h, coherentNat.postcomp_comp])
      (coherentNat.precomp_postcomp (i.app (U.obj k).unop) d).symm)
  · exact NatTrans.ext (funext fun k => hoPullback.lift_snd
      (coherentNat.precomp_postcomp (i.app (U.obj k).unop) p₀).symm)

/-- The functor to transformations with given values. -/
def elementsOver {K : Type} [SmallCategory K] {E : NUpleSimplicialSpace.{u} 3} {U : K ⥤ Jᵒᵖ}
    (z : ∀ k, (transformationVertices E B).obj (U.obj k))
    (hz : ∀ {k k'} (f : k ⟶ k'), (transformationVertices E B).map (U.map f) (z k) = z k') :
    K ⥤ (transformationVertices E B).Elements where
  obj k := ⟨U.obj k, z k⟩
  map f := ⟨U.map f, hz f⟩
  map_id _ := Subtype.ext (U.map_id _)
  map_comp _ _ := Subtype.ext (U.map_comp _ _)

variable {i U} {z : ∀ k, (transformationVertices X B).obj (U.obj k)}
  {z' : ∀ k, (transformationVertices E B).obj (U.obj k)}
  {hz : ∀ {k k'} (f : k ⟶ k'), (transformationVertices X B).map (U.map f) (z k) = z k'}
  {hz' : ∀ {k k'} (f : k ⟶ k'), (transformationVertices E B).map (U.map f) (z' k) = z' k'}

include he hd h₀ h₁ hS ha ha' in
/-- **The double loopings of spaces of lifts.** -/
theorem isDwyerKanEquivalence_iteratedLoopingMap_lifts
    (hzz : ∀ k, (coherentNat.postcomp _ e).app _ (z k) = z' k) {F F' : NUpleSimplicialSpace.{u} 3}
    (eF : F = elementsOver z hz ⋙ lifts p₀ i r) (eF' : F' = elementsOver z' hz' ⋙ lifts p i r)
    (t : F ⟶ F') (ht : ∀ k, HEq (t.app k) (liftSpace.postcomp e d h (i.app (U.obj k).unop) (r.app _)
      (hzz k))) (hF : IsNFoldSegal F)
    (hF' : ∀ x, IsCompleteNFoldSegal (iteratedLooping (n := 1) 2 F' x)) (x : F.Obj) :
    IsDwyerKanEquivalence (iteratedLoopingMap (n := 1) 2 t (x := x) rfl) := by
  subst eF eF'
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  let g : (Functor.const _).obj Δ[0] ⟶ U ⋙ liftsData p₀ i :=
    Functor.whiskerLeft (elementsOver z hz) (liftsPoint p₀ i r)
  let g' : (Functor.const _).obj Δ[0] ⟶ U ⋙ liftsData p i :=
    Functor.whiskerLeft (elementsOver z' hz') (liftsPoint p i r)
  have hg : g ≫ Functor.whiskerLeft U (liftsData.postcomp e d h i) = 𝟙 _ ≫ g' :=
    NatTrans.ext (funext fun k => const_liftData_postcomp e d h _ _ (hzz k))
  obtain rfl : t = hoPullbackFunctor.map
      (Functor.whiskerLeft U (Functor.whiskerLeft A.op (transformationsMap e))) (𝟙 _)
      (Functor.whiskerLeft U (liftsData.postcomp e d h i)) (toLiftsData_postcomp e d h i U) hg :=
    NatTrans.ext (funext fun k => eq_of_heq (ht k))
  exact isDwyerKanEquivalence_iteratedLoopingMap_liftsData h i U he hd h₀ h₁ hS a ha ha' hg
    (fun _ => kanComplex_stdSimplex_zero) (fun _ => isWeakEquivalence_of_isIso (toUnit Δ[0])) hF
    hF' x

end Lifts

section Cells

variable {G G' : NUpleSimplicialSpace.{u} 3} (f : G ⟶ G')

/-- The cells as transformations are natural in the target. -/
theorem comp_toLiftedCells : f ≫ toLiftedCells G' =
    toLiftedCells G ≫ Functor.whiskerLeft (yoneda ⋙ discreteCells).op (transformationsMap f) := by
  unfold toLiftedCells
  rw [← Category.assoc, ← cobar.unit_map, Category.assoc, Category.assoc]
  rfl

/-- Constant families are natural in the target. -/
theorem comp_constantFamilies (F : (Fin 3 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type)
    (L : SimplexCategory) :
    Functor.whiskerLeft (F ⋙ discreteCells).op (transformationsMap f) ≫ constantFamilies F L G' =
      constantFamilies F L G ≫ Functor.whiskerLeft (Prod.sectL _ L ⋙ ((CategoryTheory.Prod.fst _ _ ⋙
        F ⋙ discreteCells) ⊗ familyParam)).op (transformationsMap f) :=
  NatTrans.ext (funext fun _ => (coherentNat.precomp_postcomp _ f).symm)

/-- The cells as constant families are natural. -/
theorem comp_toCellFamilies (L : SimplexCategory) : f ≫ toCellFamilies L G' = toCellFamilies L G ≫
    Functor.whiskerLeft (Prod.sectL _ L ⋙ familyShape).op (transformationsMap f) :=
  (congrArg (· ≫ constantFamilies yoneda L G') (comp_toLiftedCells f)).trans
    (congrArg (toLiftedCells G ≫ ·) (comp_constantFamilies f yoneda L))

end Cells

section Endomorphisms

variable {X Y E D : NUpleSimplicialSpace.{u} 3} {p₀ : X ⟶ Y} {p : E ⟶ D} {e : X ⟶ E} {d : Y ⟶ D}
  (h : p₀ ≫ d = e ≫ p)

/-- The double loopings of the 2-endomorphisms are complete. -/
theorem isCompleteNFoldSegal_iteratedLooping_twoEndomorphismFamilies (hE : IsCompleteNFoldSegal E)
    (hD : IsCompleteNFoldSegal D) (x) (y : ((twoEndomorphismFamilies p).obj x).Obj) :
    IsCompleteNFoldSegal (iteratedLooping (n := 1) 2 ((twoEndomorphismFamilies p).obj x) y) :=
  have h := IsHybrid.iteratedLooping (n := 1) 2 (isKMonoidal_twoEndomorphismFamilies p hE hD x).1 y
  ⟨h.1, h.2.1, fun i => h.2.2.1 i (Nat.zero_le _)⟩

/-- The constant family of cells at an object. -/
def constantCellFamily (E : NUpleSimplicialSpace.{u} 3) (v : E.core _⦋0⦌)
    (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    (transformationVertices E familyParam).obj (pointFamilyIndex.obj k) :=
  ((familyCells E).obj (E.core.elementsMk _ v, k)).2

/-- The constant families are natural in the shape of the cells. -/
theorem map_constantCellFamily (E : NUpleSimplicialSpace.{u} 3) (v : E.core _⦋0⦌)
    {k k' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : k ⟶ k') : (transformationVertices E familyParam).map
      (pointFamilyIndex.map f) (constantCellFamily E v k) = constantCellFamily E v k' :=
  ((familyCells E).map (Prod.mkHom (𝟙 (E.core.elementsMk _ v)) f)).2

/-- The constant families are natural in the target. -/
theorem postcomp_constantCellFamily (e : X ⟶ E) (v : X.core _⦋0⦌) (k) :
    (coherentNat.postcomp _ e).app _ (constantCellFamily X v k) =
      constantCellFamily E ((e.app (op (zeroIndex 3))).app _ v) k :=
  postcomp_familyCells e (X.core.elementsMk _ v, k)

/-- The 2-endomorphisms of an object are the lifts of its constant families of cells. -/
theorem twoEndomorphismFamilies_obj_vertex (p : E ⟶ D) (v : E.core _⦋0⦌) :
    (twoEndomorphismFamilies p).obj ⟨op ⦋0⦌, v⟩ = elementsOver (constantCellFamily E v)
      (map_constantCellFamily E v) ⋙ lifts p loopedFamilyShape.ι familyShape.param :=
  rfl

/-- The map on the 2-endomorphisms of an object composes lifts with a commutative square. -/
theorem postcomp_app_vertex (v : X.core _⦋0⦌) (k) :
    HEq (((twoEndomorphismFamilies.postcomp e d h).app ⟨op ⦋0⦌, v⟩).app k)
      (liftSpace.postcomp e d h (loopedFamilyShape.ι.app (pointFamilyIndex.obj k).unop)
        (familyShape.param.app _) (postcomp_constantCellFamily e v k)) :=
  HEq.rfl

variable (he : IsCompletion e) (hd : IsCompletion d)
  (h₀ : ∀ K : Fin 3 → SimplexCategory, (∃ i, K i = ⦋0⦌) → IsWeakEquivalence (p₀.app (op K)))
  (h₁ : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (p₀.naturality lastComposite))))
include he hd h₀ h₁

/-- The double loopings of the 2-endomorphisms of an object. -/
theorem isDwyerKanEquivalence_iteratedLoopingMap_postcomp (v : X.core _⦋0⦌)
    (x : ((twoEndomorphismFamilies p₀).obj ⟨op ⦋0⦌, v⟩).Obj) :
    IsDwyerKanEquivalence (iteratedLoopingMap (n := 1) 2
      ((twoEndomorphismFamilies.postcomp e d h).app ⟨op ⦋0⦌, v⟩) (x := x) rfl) :=
  isDwyerKanEquivalence_iteratedLoopingMap_lifts (i := loopedFamilyShape.ι) (r := familyShape.param)
    (hz := map_constantCellFamily X v)
    (hz' := map_constantCellFamily E ((e.app (op (zeroIndex 3))).app _ v)) h he hd h₀ h₁
    (fun _ => isWeakEquivalence_toUnit_loops_looped) (toCellFamilies ⦋0⦌)
    (fun f => comp_toCellFamilies f ⦋0⦌) (isWeakEquivalence_toCellFamilies ⦋0⦌)
    (postcomp_constantCellFamily e v)
    (twoEndomorphismFamilies_obj_vertex p₀ v) (twoEndomorphismFamilies_obj_vertex p _) _
    (postcomp_app_vertex h v) (isNFoldSegal_two
      (isNUpleSegal_twoEndomorphismFamilies p₀ he.1.1 hd.1.1 _) fun _ =>
        isWeakEquivalence_toUnit_twoEndomorphismFamilies p₀ he.1.kanComplex_level
          hd.1.kanComplex_level _)
    (isCompleteNFoldSegal_iteratedLooping_twoEndomorphismFamilies he.2.1 hd.2.1 _) x

/-- **The 2-endomorphisms of completions.**  The objects of the completion `p` of `p₀` have the
completions of the 2-endomorphisms of the objects of `X`. -/
theorem isLastCompletion_postcomp (x) :
    IsLastCompletion ((twoEndomorphismFamilies.postcomp e d h).app x) := by
  have s (x) := isNUpleSegal_twoEndomorphismFamilies p₀ he.1.1 hd.1.1 x
  have s' (x) := isNUpleSegal_twoEndomorphismFamilies p he.2.1.1.1 hd.2.1.1.1 x
  have c (x) (K : Fin 3 → SimplexCategory) (hK : K 0 = ⦋0⦌ ∨ K 1 = ⦋0⦌) :
      IsWeakEquivalence (toUnit (((twoEndomorphismFamilies p₀).obj x).obj (op K))) :=
    isWeakEquivalence_toUnit_twoEndomorphismFamilies p₀ he.1.kanComplex_level
      hd.1.kanComplex_level x hK
  have c' (x) (K : Fin 3 → SimplexCategory) (hK : K 0 = ⦋0⦌ ∨ K 1 = ⦋0⦌) :
      IsWeakEquivalence (toUnit (((twoEndomorphismFamilies p).obj x).obj (op K))) :=
    isWeakEquivalence_toUnit_twoEndomorphismFamilies p he.2.1.1.kanComplex_level
      hd.2.1.1.kanComplex_level x hK
  refine isLastCompletion_of_one (s _) (s' _) (c _) (c' _)
    (isCompleteSegalSpace_slice_twoEndomorphismFamilies p he.2.1 hd.2.1 _)
    (isDwyerKanEquivalence_postcomp_of_vertex h he.1.1 hd.1.1 he.2.1.1.1 hd.2.1.1.1 _
      (fun v => ?_) x)
  let y : X.core.Elements := ⟨op ⦋0⦌, v⟩
  obtain ⟨a, -⟩ := (c y (zeroIndex 3) (.inl rfl)).bijective_mapπ₀.2 (SSet.π₀.mk PUnit.unit)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  exact isDwyerKanEquivalence_lastDirection_of_iteratedLooping (s y) (s' _) (c y) (c' _) a
    (isDwyerKanEquivalence_iteratedLoopingMap_postcomp h he hd h₀ h₁ v a)

end Endomorphisms

end Supplements

end
