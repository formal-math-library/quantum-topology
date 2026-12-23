import Canon.Lemmas.HigherCat.Proofs.LoopingTotalSpace
import Canon.Lemmas.Supplements.CobordismAction.DoubleDeloopingMaps
import Canon.Lemmas.Supplements.CobordismAction.LiftPullbacks
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.CompletedEndomorphisms

/-!
# Completions that keep the 2-endomorphisms

A completion of a 3-fold Segal space that is complete in its last direction changes neither the
double loopings of the families of cells nor, therefore, the 2-endomorphisms of its objects.  The
same is true for the 2-endomorphisms over another such space.

## Main results

* `Supplements.isWeakEquivalence_postcomp_toPointUple`: the 2-endomorphisms over the point.
* `Supplements.isWeakEquivalence_postcomp_of_isCompletion`: the 2-endomorphisms over a target.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Checks.FunctorSpace
open HigherFusion.UnitTransport (isWeakEquivalence_toUnit_loops iteratedLoopingMap_square)

noncomputable section

namespace Supplements

section Lifts

variable {J : Type} [SmallCategory J] {S A B : J ⥤ NUpleSimplicialSpace.{u} 3} (i : S ⟶ A)
  (r : A ⟶ B) {U : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Jᵒᵖ} {X : NUpleSimplicialSpace.{u} 3}
  {z : ∀ k, (transformationVertices X B).obj (U.obj k)}
  {hz : ∀ {k k'} (f : k ⟶ k'), (transformationVertices X B).map (U.map f) (z k) = z k'}

/-- **Double loopings of lifts over the point.**  If the transformations out of the values of `S`
have trivial double loopings, then the lifts have those of the transformations out of the values of
`A`. -/
theorem isWeakEquivalence_iteratedLoopingMap_forget (hX : ∀ K, SSet.KanComplex (X.obj K))
    (hS : ∀ (b : NUpleSimplicialSpace.Obj (n := 1 + 2) (U ⋙ S.op ⋙ transformations X)) K,
      IsWeakEquivalence
        (toUnit ((iteratedLooping (n := 1) 2 (U ⋙ S.op ⋙ transformations X) b).obj K)))
    {F : NUpleSimplicialSpace.{u} 3} (eF : F = elementsOver z hz ⋙ lifts (toPointUple X) i r)
    {q : F ⟶ U ⋙ A.op ⋙ transformations X}
    (hq : HEq q (Functor.whiskerLeft (elementsOver z hz) (lifts.forget (toPointUple X) i r)))
    (x : F.Obj) (K) : IsWeakEquivalence ((iteratedLoopingMap (n := 1) 2 q (x := x) rfl).app K) := by
  have hP (k) : SSet.KanComplex (pointUple.{u}.obj k) := kanComplex_stdSimplex_zero
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have h (F : J ⥤ NUpleSimplicialSpace.{u} 3) :=
    isWeakEquivalence_toUnit_loops 2 (X := U ⋙ F.op ⋙ transformations pointUple)
      (kanComplex_transformations hP (U ⋙ F.op)) fun _ => isWeakEquivalence_toUnit_transformations
        hP fun _ => isWeakEquivalence_of_isIso (toUnit Δ[0])
  exact isWeakEquivalence_iteratedLoopingMap_fst_of_hoPullback (n := 1) 2
    (α := Functor.whiskerLeft U (Functor.whiskerLeft S.op (transformationsMap (toPointUple X))))
    (β := Functor.whiskerLeft U (Functor.whiskerRight (NatTrans.op i) (transformations pointUple)))
    (Functor.whiskerLeft U (toLiftsData (toPointUple X) i))
    (Functor.whiskerLeft (elementsOver z hz) (liftsPoint (toPointUple X) i r))
    (kanComplex_transformations hX (U ⋙ S.op)) (kanComplex_transformations hP (U ⋙ S.op))
    (kanComplex_transformations hP (U ⋙ A.op)) (kanComplex_transformations hX (U ⋙ A.op))
    (fun _ => kanComplex_stdSimplex_zero) hS (h S) (h A) (isWeakEquivalence_toUnit_loops 2
      (fun _ => kanComplex_stdSimplex_zero) fun _ => isWeakEquivalence_of_isIso (toUnit Δ[0]))
    eF hq x K

end Lifts

/-- The map of lifts that a commutative square gives composes transformations. -/
theorem liftSpace.postcomp_forget {K : Type} [SmallCategory K] {E D E' D' S A B : K ⥤ SSet.{u}}
    {p : E ⟶ D} {p' : E' ⟶ D'} (e : E ⟶ E') (d : D ⟶ D') (h : p ≫ d = e ≫ p') (i : S ⟶ A)
    (r : A ⟶ B) {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B E') _⦋0⦌}
    (hz : (coherentNat.postcomp B e).app _ z = z') :
    liftSpace.postcomp e d h i r hz ≫ liftSpace.forget p' i r z' =
      liftSpace.forget p i r z ≫ coherentNat.postcomp A e :=
  hoPullback.map_fst _ _ _ _ _

/-- Let the double loopings of `F` and `F'` be those of `G` and `G'`.  A map from `F` to `F'` over a
completion of `G`, which is complete in the last direction, does not change the double loopings. -/
theorem isWeakEquivalence_iteratedLoopingMap_of_square {F F' G G' : NUpleSimplicialSpace.{u} 3}
    {t : F ⟶ F'} {q : F ⟶ G} {q' : F' ⟶ G'} {m : G ⟶ G'} (w : t ≫ q' = q ≫ m)
    (hq : ∀ x K, IsWeakEquivalence ((iteratedLoopingMap (n := 1) 2 q (x := x) rfl).app K))
    (hq' : ∀ x K, IsWeakEquivalence ((iteratedLoopingMap (n := 1) 2 q' (x := x) rfl).app K))
    (hm : IsCompletion m) (hG : SatisfiesCSS G 2) (x : F.Obj) (K) :
    IsWeakEquivalence ((iteratedLoopingMap (n := 1) 2 t (x := x) rfl).app K) := by
  have e : objMap m (objMap q x) = objMap q' (objMap t x) := (congrArg (fun t => objMap t x) w).symm
  refine (hq' _ K).of_comp_right ((congrArg IsWeakEquivalence (NatTrans.congr_app
    (iteratedLoopingMap_square (n := 1) 2 w (x := x) rfl rfl rfl e) K)).mpr ((hq x K).comp ?_))
  exact hm.isWeakEquivalence_iteratedLoopingMap (n := 1) 2 hm.1.kanComplex_level
    (fun i => Subsingleton.elim i 0 ▸ hG) e K

/-- The 2-endomorphisms of a family of objects are families of cells. -/
def underlyingFamilies {E D : NUpleSimplicialSpace.{u} 3} (p : E ⟶ D) (x : E.core.Elements) :
    (twoEndomorphismFamilies p).obj x ⟶ families yoneda x.1.unop E :=
  Functor.whiskerLeft (Prod.sectR x _ ⋙ familyCells E)
    (lifts.forget p loopedFamilyShape.ι familyShape.param)

/-- The map of 2-endomorphisms that a commutative square gives composes families of cells. -/
theorem postcomp_underlyingFamilies {X Y E D : NUpleSimplicialSpace.{u} 3} {p₀ : X ⟶ Y} {p : E ⟶ D}
    {e : X ⟶ E} {d : Y ⟶ D} (h : p₀ ≫ d = e ≫ p) (x : X.core.Elements) :
    (twoEndomorphismFamilies.postcomp e d h).app x ≫ underlyingFamilies p _ =
      underlyingFamilies p₀ x ≫
        Functor.whiskerLeft (Prod.sectL _ x.1.unop ⋙ familyShape).op (transformationsMap e) :=
  NatTrans.ext (funext fun K => liftSpace.postcomp_forget e d h _ _ (postcomp_familyCells e (x, K)))

section Point

variable {X E : NUpleSimplicialSpace.{u} 3} {f : X ⟶ E}

/-- The double loopings of 2-endomorphisms over the point are those of families of cells. -/
theorem isWeakEquivalence_iteratedLoopingMap_underlyingFamilies
    (hX : ∀ K, SSet.KanComplex (X.obj K)) (v : X.core _⦋0⦌)
    (x : ((twoEndomorphismFamilies (toPointUple X)).obj ⟨op ⦋0⦌, v⟩).Obj) (K) :
    IsWeakEquivalence ((iteratedLoopingMap (n := 1) 2
      (underlyingFamilies (toPointUple X) ⟨op ⦋0⦌, v⟩) (x := x) rfl).app K) :=
  isWeakEquivalence_iteratedLoopingMap_forget loopedFamilyShape.ι familyShape.param hX
    (isWeakEquivalence_toUnit_loops_looped hX) (twoEndomorphismFamilies_obj_vertex _ v) HEq.rfl x K

variable (f) in
/-- The map of 2-endomorphisms of an object over the point. -/
def postcompPoint (v : X.core _⦋0⦌) : (twoEndomorphismFamilies (toPointUple X)).obj ⟨op ⦋0⦌, v⟩ ⟶
    (twoEndomorphismFamilies (toPointUple E)).obj ⟨op ⦋0⦌, (f.app (op (zeroIndex 3))).app _ v⟩ :=
  (twoEndomorphismFamilies.postcomp f (𝟙 pointUple) (hom_pointUple_ext _ _)).app ⟨op ⦋0⦌, v⟩

variable (f) in
/-- The map of 2-endomorphisms of an object composes families of cells. -/
theorem postcompPoint_comp_underlyingFamilies (v : X.core _⦋0⦌) :
    postcompPoint f v ≫ underlyingFamilies (toPointUple E) _ =
      underlyingFamilies (toPointUple X) ⟨op ⦋0⦌, v⟩ ≫
        Functor.whiskerLeft (Prod.sectL _ ⦋0⦌ ⋙ familyShape).op (transformationsMap f) :=
  postcomp_underlyingFamilies _ ⟨op ⦋0⦌, v⟩

/-- The double loopings of the 2-endomorphisms over the point do not change under completion. -/
theorem isWeakEquivalence_iteratedLoopingMap_postcomp (hf : IsCompletion f) (hX : SatisfiesCSS X 2)
    (v : X.core _⦋0⦌) (x : ((twoEndomorphismFamilies (toPointUple X)).obj ⟨op ⦋0⦌, v⟩).Obj) (K) :
    IsWeakEquivalence
      ((iteratedLoopingMap (n := 1) 2 (postcompPoint f v) (x := x) rfl).app K) := by
  have kX := hf.1.kanComplex_level
  have kE := hf.2.1.1.kanComplex_level
  have k {G : NUpleSimplicialSpace.{u} 3} (kG : ∀ K, SSet.KanComplex (G.obj K)) (K) :
      SSet.KanComplex ((families yoneda ⦋0⦌ G).obj K) := coherentNat.kanComplex_of_kanComplex kG
  have hm := hf.of_levelwise_square (comp_toCellFamilies f ⦋0⦌)
    (isWeakEquivalence_toCellFamilies ⦋0⦌ kX) (isWeakEquivalence_toCellFamilies ⦋0⦌ kE)
    (k kX) (k kE)
  have hc : SatisfiesCSS (families yoneda ⦋0⦌ X) 2 := fun l =>
    (isCompleteSegalSpace_iff_of_isWeakEquivalence
      (Functor.whiskerLeft (sliceFunctor 2 _).op (toCellFamilies ⦋0⦌ X))
      (fun _ => isWeakEquivalence_toCellFamilies ⦋0⦌ kX _) (fun _ => kX _) fun _ => k kX _).1 (hX l)
  exact isWeakEquivalence_iteratedLoopingMap_of_square (postcompPoint_comp_underlyingFamilies f v)
    (isWeakEquivalence_iteratedLoopingMap_underlyingFamilies kX v)
    (isWeakEquivalence_iteratedLoopingMap_underlyingFamilies kE _) hm hc x K

/-- The 2-endomorphisms over the point do not change under completion. -/
theorem isWeakEquivalence_postcomp_toPointUple (hf : IsCompletion f) (hX : SatisfiesCSS X 2)
    (x : X.core.Elements) (k) : IsWeakEquivalence (((twoEndomorphismFamilies.postcomp
      (p := toPointUple X) (p' := toPointUple E) f (𝟙 pointUple) (hom_pointUple_ext _ _)).app
        x).app k) := by
  have kX := hf.1.kanComplex_level
  have kE := hf.2.1.1.kanComplex_level
  have kP (k) : SSet.KanComplex (pointUple.{u}.obj k) := kanComplex_stdSimplex_zero
  have hP : IsNUpleSegal pointUple.{u} := fun _ _ =>
    (isSegalSpace_const_iff _).2 kanComplex_stdSimplex_zero
  have hv (v : X.core _⦋0⦌) (k) : IsWeakEquivalence ((postcompPoint f v).app k) := by
    have c (K : Fin 3 → SimplexCategory) (hK : K 0 = ⦋0⦌ ∨ K 1 = ⦋0⦌) :=
      isWeakEquivalence_toUnit_twoEndomorphismFamilies (toPointUple X) kX kP ⟨op ⦋0⦌, v⟩ hK
    obtain ⟨a, -⟩ := (c (zeroIndex 3) (.inl rfl)).bijective_mapπ₀.2 (SSet.π₀.mk PUnit.unit)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    exact isWeakEquivalence_app_of_iteratedLooping
      (isNUpleSegal_twoEndomorphismFamilies _ hf.1.1 hP _)
      (isNUpleSegal_twoEndomorphismFamilies _ hf.2.1.1.1 hP _) c
      (fun K hK => isWeakEquivalence_toUnit_twoEndomorphismFamilies _ kE kP _ hK) a
      (isWeakEquivalence_iteratedLoopingMap_postcomp hf hX v a) k.unop
  let ι := (SimplexCategory.const ⦋0⦌ x.1.unop 0).op
  let g : x ⟶ ⟨op ⦋0⦌, X.core.map ι x.2⟩ := ⟨ι, rfl⟩
  refine (isWeakEquivalence_twoEndomorphismFamilies_map (toPointUple E) kE kP
    ((CategoryOfElements.map _).map g) k).of_comp_right ((congrArg IsWeakEquivalence
      (NatTrans.congr_app ((twoEndomorphismFamilies.postcomp (p := toPointUple X)
        (p' := toPointUple E) f (𝟙 pointUple) (hom_pointUple_ext _ _)).naturality g) k)).mp ?_)
  exact (isWeakEquivalence_twoEndomorphismFamilies_map (toPointUple X) kX kP g k).comp (hv _ k)

end Point

/-- **Completions that keep the 2-endomorphisms.**  Let the map `p` be the completion of `p₀`.  If
the source and the target of `p₀` are complete in the last direction, then the 2-endomorphisms of
the objects of the source over the target do not change under completion. -/
theorem isWeakEquivalence_postcomp_of_isCompletion {X Y E D : NUpleSimplicialSpace.{u} 3}
    {p₀ : X ⟶ Y} {p : E ⟶ D} {e : X ⟶ E} {d : Y ⟶ D} (h : p₀ ≫ d = e ≫ p) (he : IsCompletion e)
    (hd : IsCompletion d) (hX : SatisfiesCSS X 2) (hY : SatisfiesCSS Y 2) (x k) :
    IsWeakEquivalence (((twoEndomorphismFamilies.postcomp e d h).app x).app k) :=
  isWeakEquivalence_postcomp_of_point h he.1.kanComplex_level hd.1.kanComplex_level
    he.2.1.1.kanComplex_level hd.2.1.1.kanComplex_level
    (isWeakEquivalence_postcomp_toPointUple he hX) (isWeakEquivalence_postcomp_toPointUple hd hY)
    x k

end Supplements

end
