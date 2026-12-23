import Canon.Lemmas.Supplements.PresentableMorita.Duals.NamedSides
import Canon.Lemmas.Supplements.PresentableMorita.Duals.PointFamily
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FixedEnds
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointCategories
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointValues
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Pointing
import Canon.Lemmas.FurtherNotions.SelfModule.Pairs

/-!
# The points of a Morita category of presentable infinity-categories

The points of an arrow of a Morita category of presentable infinity-categories form a presentable
infinity-category, up to the direction of the arrows.  Morphisms of arrows and composition with a
point keep small colimits of points.

## Main results

* `Supplements.PointedMorita.isPresentable_pointsOver`
* `Supplements.PointedMorita.preservesSmallColimits_pointsOver`
* `Supplements.PointedMorita.exists_after`, `Supplements.PointedMorita.exists_before`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat InfinityCat
open Supplements.FamilyBicat
open SSet (ι₀ ι₁ Edge opFunctor)

noncomputable section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Supplements

section Sides

variable {Φ : SimplicialObject SSet.{u}} {a b c : Φ _⦋0⦌ _⦋0⦌} {d : SimplexCategoryᵒᵖ}
  (t : (triangles a b c).obj d)

/-- The first side of a triangle. -/
theorem firstSide_val : ((firstSide a b c).app d t).1 = (Φ.δ (2 : Fin 3)).app d t.1 :=
  congrArg (fun φ : triangles a b c ⟶ Φ _⦋1⦌ => φ.app d t) firstSide_ι

/-- The second side of a triangle. -/
theorem secondSide_val : ((secondSide a b c).app d t).1 = (Φ.δ (0 : Fin 3)).app d t.1 :=
  congrArg (fun φ : triangles a b c ⟶ Φ _⦋1⦌ => φ.app d t) secondSide_ι

/-- The long side of a triangle. -/
theorem longSide_val : ((longSide a b c).app d t).1 = (Φ.δ (1 : Fin 3)).app d t.1 :=
  congrArg (fun φ : triangles a b c ⟶ Φ _⦋1⦌ => φ.app d t) longSide_ι

end Sides

namespace PointValues

variable {Ψ Φ : SimplicialObject SSet.{u}} {π : Ψ ⟶ Φ} {V W : SSet.{u}} {q : V ⟶ NFin.{u}}
  {w : W ⟶ V} (v : PointValues π q w)

/-- **The points of a simplex are the points of its value.** -/
theorem rlp_fibre (k : ℕ) (M : Φ _⦋k⦌ _⦋0⦌) : (MorphismProperty.monomorphisms SSet.{u}).rlp
    (fibreMapOver (v.value k) (v.point k) (v.point_comp k) M) := by
  refine fun K L i (hi : Mono i) => ⟨fun {a b} s => ?_⟩
  have hι : fibreMapOver (v.value k) (v.point k) (v.point_comp k) M ≫ (fibre w _).ι =
      (fibre (π.app (op ⦋k⦌)) M).ι ≫ v.point k := SSet.Subcomplex.lift_ι _ _
  obtain ⟨l, hl, hlb, hlx⟩ := v.exists_lift k i (a ≫ (fibre _ M).ι) (SSet.const M)
    (b ≫ (fibre w _).ι)
    (by rw [Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const])
    (by rw [Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.const_comp])
    (by rw [← reassoc_of% s.w, hι, Category.assoc])
  refine ⟨⟨SSet.Subcomplex.lift l (range_le_fibre _ _ _ hlb), ?_, ?_⟩⟩
  · rw [← cancel_mono (fibre _ M).ι, Category.assoc, SSet.Subcomplex.lift_ι, hl]
  · rw [← cancel_mono (fibre w _).ι, Category.assoc, hι, ← Category.assoc,
      SSet.Subcomplex.lift_ι, hlx]

variable {a b c : Ψ _⦋0⦌ _⦋0⦌}

/-- A point of an arrow with given ends gives a point of its value. -/
theorem arrow_comp (a b : Ψ _⦋0⦌ _⦋0⦌) : ((arrowsBetween Ψ a b).ι ≫ v.point 1) ≫ w =
    arrowsMap π a b ≫ (arrowsBetween Φ _ _).ι ≫ v.value 1 := by
  have h : arrowsMap π a b ≫ (arrowsBetween Φ _ _).ι = (arrowsBetween Ψ a b).ι ≫ π.app (op ⦋1⦌) :=
    SSet.Subcomplex.lift_ι _ _
  rw [Category.assoc, v.point_comp, reassoc_of% h]

/-- The points of an arrow with given ends, as points of its value. -/
abbrev ofArrow (M : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a)
    ((π.app (op ⦋0⦌)).app _ b) : SSet.{u}) _⦋0⦌) :
    pointsOver π a b M ⟶ (fibre w ((v.value 1).app _ M.1) : SSet.{u}) :=
  fibreMapOver ((arrowsBetween Φ _ _).ι ≫ v.value 1) ((arrowsBetween Ψ a b).ι ≫ v.point 1)
    (v.arrow_comp a b) M

/-- The points of an arrow with given ends are the points of its value. -/
theorem isEquivalence_ofArrow (hρ : IsCoCartesianFibration (relEnds π))
    (h₀ : (MorphismProperty.monomorphisms SSet.{u}).rlp (π.app (op ⦋0⦌)))
    [SSet.Quasicategory (Φ _⦋1⦌)] (hπ : IsIsofibration (π.app (op ⦋1⦌)))
    [hw : SSet.InnerFibration w] (M) : IsEquivalence (v.ofArrow (a := a) (b := b) M) := by
  have h := isEquivalence_forgetEnds π M hρ h₀ hπ
  have := quasicategory_fibre w ((v.value 1).app _ M.1)
  exact h.comp (FurtherNotions.isEquivalence_of_rlp (v.rlp_fibre 1 M.1))

section Sides

variable {t : Φ _⦋2⦌ _⦋0⦌} {B : SSet.{u}} (l : B ⟶ Ψ _⦋2⦌) (hl : l ≫ π.app (op ⦋2⦌) = SSet.const t)

include hl in
/-- The sides of triangles with points over `t` have points over the sides of `t`. -/
theorem side_comp (j : Fin 3) {m : Φ _⦋1⦌ _⦋0⦌} (hm : (Φ.δ j).app _ t = m) :
    (l ≫ Ψ.δ j ≫ v.point 1) ≫ w = SSet.const ((v.value 1).app _ m) := by
  have h : Ψ.δ j ≫ π.app (op ⦋1⦌) = π.app (op ⦋2⦌) ≫ Φ.δ j := π.naturality _
  rw [Category.assoc, Category.assoc, v.point_comp, reassoc_of% h, reassoc_of% hl, SSet.const_comp,
    ← hm]
  rfl

/-- The points of the sides of triangles with points over `t`. -/
def ofSide (j : Fin 3) {m : Φ _⦋1⦌ _⦋0⦌} (hm : (Φ.δ j).app _ t = m) :
    B ⟶ (fibre w ((v.value 1).app _ m) : SSet.{u}) :=
  SSet.Subcomplex.lift (l ≫ Ψ.δ j ≫ v.point 1) (range_le_fibre _ _ _ (v.side_comp l hl j hm))

/-- The points of triangles with points over `t`. -/
def ofTriangle : B ⟶ (fibre w ((v.value 2).app _ t) : SSet.{u}) :=
  SSet.Subcomplex.lift l (range_le_fibre _ _ _ hl) ≫
    fibreMapOver (v.value 2) (v.point 2) (v.point_comp 2) t

/-- The points of the sides are transported from those of the triangle. -/
theorem areNaturallyEquivalent_ofSide (hw : IsCoCartesianFibration w) (j : Fin 3)
    {F : (fibre w ((v.value 2).app _ t) : SSet.{u}) ⟶
      fibre w ((v.value 1).app _ ((Φ.δ j).app _ t))} (hF : IsAssociatedFunctor w (v.side j t) F) :
    AreNaturallyEquivalent (v.ofTriangle l hl ≫ F) (v.ofSide l hl j rfl) := by
  obtain ⟨H, hH, h₀, h₁⟩ := v.exists_transport j t
  let a : B ⟶ (fibre (π.app (op ⦋2⦌)) t : SSet.{u}) :=
    SSet.Subcomplex.lift l (range_le_fibre _ _ _ hl)
  have ha : a ≫ (fibre _ t).ι = l := SSet.Subcomplex.lift_ι _ _
  refine hF.areNaturallyEquivalent_comp_of_transformation hw
    (isCoCartesianTransformation_restrict hH a) ?_ ?_
  · rw [SSet.ι₀_comp_assoc, h₀, reassoc_of% ha, ofTriangle, Category.assoc]
    exact ((congrArg (a ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans (by rw [reassoc_of% ha])).symm
  · rw [SSet.ι₁_comp_assoc, h₁, reassoc_of% ha, ofSide, SSet.Subcomplex.lift_ι]

end Sides

end PointValues

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : IsOpposite T)
  {Ψ Φ : SimplicialObject SSet.{1}} {π : Ψ ⟶ Φ} (v : PointValues π S.proj (S.pointsProj T))

/-- The value of an arrow is one presentable infinity-category. -/
theorem PointValues.proj_value_vertex (M : Φ _⦋1⦌ _⦋0⦌) :
    S.proj.app _ ((v.value 1).app _ M) = NFin.pt 1 := by
  have h := congrArg (NFin.{1}.δ 0) (v.proj_value ((Φ _⦋1⦌).σ 0 M))
  rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply] at h
  exact (congrArg (fun x => S.proj.app _ ((v.value 1).app _ x))
    (SSet.δ_comp_σ_self_apply (0 : Fin 1) M)).symm.trans
      (h.trans (SSet.δ_comp_σ_self_apply (0 : Fin 1) (NFin.pt 1)))

/-- Points form infinity-categories in both directions. -/
theorem PrLModel.quasicategory_op_points (y : S.V _⦋0⦌) :
    SSet.Quasicategory (opFunctor.obj (fibre (S.pointsProj T) y : SSet.{1})) :=
  have := S.quasicategory_points (T := T) y
  SSet.JoyalHorn.quasicategory_op

include hT

/-- **Composition keeps small colimits of points**: if one short side of a family of triangles with
points varies so that small colimits are kept, and the other is fixed, then the long side varies in
the same way. -/
theorem PointValues.preservesSmallColimits_long {t : Φ _⦋2⦌ _⦋0⦌} {B : SSet.{1}} (l : B ⟶ Ψ _⦋2⦌)
    (hl : l ≫ π.app (op ⦋2⦌) = SSet.const t) (i : Fin 2)
    (hi : ∃ (m : Φ _⦋1⦌ _⦋0⦌) (hm : (Φ.δ (shortSide i)).app _ t = m),
      SSet.PreservesSmallColimits.{0} (opFunctor.map (v.ofSide l hl (shortSide i) hm)))
    (hj : ∀ j, j ≠ i → ∃ (m : Φ _⦋1⦌ _⦋0⦌) (hm : (Φ.δ (shortSide j)).app _ t = m),
      ∃ x, v.ofSide l hl (shortSide j) hm = SSet.const x) {m : Φ _⦋1⦌ _⦋0⦌}
    (hm : (Φ.δ 1).app _ t = m) :
    SSet.PreservesSmallColimits.{0} (opFunctor.map (v.ofSide l hl 1 hm)) := by
  subst hm
  obtain ⟨_, rfl, hi⟩ := hi
  have hw := isCoCartesianFibration_catElementsProj (S.categories ≫ T)
  obtain ⟨σ, hσ⟩ := v.exists_perm t
  choose F hF using fun j => hw.exists_isAssociatedFunctor (v.side (shortSide (σ j)) t)
  obtain ⟨G, hG⟩ := hw.exists_isAssociatedFunctor (v.side 1 t)
  have hV : ∀ j, ∃ x, j ≠ i → v.ofSide l hl (shortSide j) rfl = SSet.const x := fun j => by
    by_cases h : j = i
    · obtain ⟨_, hp⟩ := S.isPresentable_points hT
        (v.proj_value_vertex ((Φ.δ (shortSide j)).app _ t))
      obtain ⟨x⟩ := nonempty_of_isPresentable hp
      exact ⟨SSet.opObjEquiv x, fun h' => absurd h h'⟩
    · obtain ⟨_, rfl, x, hx⟩ := hj j h
      exact ⟨x, fun _ => hx⟩
  choose x hx using hV
  have := S.quasicategory_points (T := T)
  have := PrLModel.quasicategory_op_points (S := S) (T := T)
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (v.areNaturallyEquivalent_ofSide l hl hw 1 hG).op).2 ?_
  refine S.preservesSmallColimits_of_members hT hσ (v.proj_side_one t) hF hG (σ.symm i)
    (fun j => x (σ j)) (v.areNaturallyEquivalent_ofSide l hl hw _ (hF _)) ?_ fun j hj' => ?_
  · exact (congrArg (fun j => SSet.PreservesSmallColimits.{0}
      (opFunctor.map (v.ofSide l hl (shortSide j) rfl))) (σ.apply_symm_apply i)).mpr hi
  · rw [← hx (σ j) fun h => hj' (σ.injective (h.trans (σ.apply_symm_apply i).symm))]
    exact v.areNaturallyEquivalent_ofSide l hl hw _ (hF j)

omit hT in
/-- A functor preserves small colimits if it does so after an equivalence. -/
theorem preservesSmallColimits_of_comp {A B C : SSet.{1}} {F : A ⟶ B} {E : B ⟶ C}
    (hE : IsEquivalence E)
    (h : SSet.PreservesSmallColimits.{0} (opFunctor.map (F ≫ E))) :
    SSet.PreservesSmallColimits.{0} (opFunctor.map F) := by
  obtain ⟨hB, hC, E', h₁, h₂⟩ := hE
  have := SSet.JoyalHorn.quasicategory_op (S := B)
  have a := (h₁.comp_left F).op
  rw [Category.comp_id, ← Category.assoc, Functor.map_comp] at a
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent a).1 ?_
  exact PresentableObj.preservesSmallColimits_comp h (IsEquivalence.preservesSmallColimits
    (InfinityCat.IsEquivalence.op ⟨hC, hB, E, h₂.symm, h₁.symm⟩))

namespace PointedMorita

variable {n : ℕ} {P : PointedMorita S.proj (S.pointsProj T) n} (hn : 1 ≤ n)
  {a b c : P.pointedLast _⦋0⦌ _⦋0⦌}

include hn

/-- The points of an arrow are the points of its value. -/
theorem isEquivalence_ofArrow (v : PointValues P.forgetLast S.proj (S.pointsProj T)) (M) :
    IsEquivalence (v.ofArrow (a := a) (b := b) M) := by
  have h := PrLModel.isPointing hT S
  have hw := isCoCartesianFibration_catElementsProj (S.categories ≫ T)
  have := hw.1
  have := (P.isSegalFamily h hn).isIsofibration_ends.1
  exact v.isEquivalence_ofArrow (isCoCartesianFibration_relEnds h hn) (rlp_forgetLast_zero h hn)
    (isIsofibration_of_isCoCartesianFibration
      (isCoCartesianFibration_forgetLast h hn (𝟙 (op ⦋1⦌))).1) M

/-- The points of an arrow have the colimits of the points of its value. -/
theorem preservesSmallColimits_ofArrow (v : PointValues P.forgetLast S.proj (S.pointsProj T)) (M) :
    SSet.PreservesSmallColimits.{0} (opFunctor.map (v.ofArrow (a := a) (b := b) M)) := by
  have hε := (isEquivalence_ofArrow hT hn v M).op
  have := hε.1
  have := hε.2.1
  exact IsEquivalence.preservesSmallColimits hε

/-- **The points of an arrow** form a presentable infinity-category, up to the direction of their
arrows. -/
theorem isPresentable_pointsOver (M) :
    ∃ _ : SSet.Quasicategory (opFunctor.obj (pointsOver P.forgetLast a b M)),
      InfinityCat.IsPresentable.{0} (opFunctor.obj (pointsOver P.forgetLast a b M)) := by
  obtain ⟨v⟩ := P.nonempty_pointValues (PrLModel.isPointing hT S) hn
  have e := (isEquivalence_ofArrow hT hn v M).op
  obtain ⟨_, hp⟩ := S.isPresentable_points hT (v.proj_value_vertex M.1)
  have := e.1
  exact ⟨inferInstance, e.isPresentable_iff.2 hp⟩

/-- **Morphisms of arrows keep small colimits of points.** -/
theorem preservesSmallColimits_pointsOver {M M'} (g : Edge M M')
    {F : pointsOver P.forgetLast a b M ⟶ pointsOver P.forgetLast a b M'}
    (hF : IsAssociatedFunctor (arrowsMap P.forgetLast a b) g F) :
    SSet.PreservesSmallColimits.{0} (opFunctor.map F) := by
  have h := PrLModel.isPointing hT S
  obtain ⟨v⟩ := P.nonempty_pointValues h hn
  have hw := isCoCartesianFibration_catElementsProj (S.categories ≫ T)
  have := (P.isSegalFamily h hn).isIsofibration_ends.1
  obtain ⟨G, hG⟩ := hw.exists_isAssociatedFunctor
    (g.map ((arrowsBetween P.plainLast _ _).ι ≫ v.value 1))
  have e := FurtherNotions.areNaturallyEquivalent_comp_fibreMapOver hw _ _ (v.arrow_comp a b)
    (fun e he => v.isCoCartesianEdge_point 1 _ ((isCoCartesianEdge_arrowsMap_iff
      (isCoCartesianFibration_relEnds h hn) (rlp_forgetLast_zero h hn) e).1 he)) hF hG
  refine preservesSmallColimits_of_comp (isEquivalence_ofArrow hT hn v M') ?_
  have := PrLModel.quasicategory_op_points (S := S) (T := T)
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e.op).1 ?_
  rw [Functor.map_comp]
  exact PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_ofArrow hT hn v M)
    (S.preservesSmallColimits_points hT (f := g.map ((arrowsBetween P.plainLast _ _).ι ≫ v.value 1))
      (v.proj_value g.edge.1) hG)

/-- **Composition keeps coCartesian morphisms.** -/
theorem isCoCartesianEdge_longSide {E : (triangles a b c) _⦋1⦌}
    (h₁ : IsCoCartesianEdge (arrowsMap P.forgetLast a b) ((firstSide a b c).app _ E))
    (h₂ : IsCoCartesianEdge (arrowsMap P.forgetLast b c) ((secondSide a b c).app _ E)) :
    IsCoCartesianEdge (arrowsMap P.forgetLast a c) ((longSide a b c).app _ E) := by
  have h := PrLModel.isPointing hT S
  have := (P.isSegalFamily h hn).isIsofibration_ends.1
  have hρ := isCoCartesianFibration_relEnds (P := P) h hn
  have h₀ := rlp_forgetLast_zero (P := P) h hn
  rw [isCoCartesianEdge_arrowsMap_iff hρ h₀] at h₁ h₂ ⊢
  rw [firstSide_val] at h₁
  rw [secondSide_val] at h₂
  rw [longSide_val]
  exact (isCoCartesianFibration_forgetLast h hn (SimplexCategory.δ (1 : Fin 3)).op).2 _
    (isCoCartesianEdge_of_triangle_sides hρ h₀ (hasTriangleLifts h hn) h₁ h₂)

omit hT in
/-- Families of points of the short sides of a triangle are families of points of the triangle. -/
theorem exists_triangles (h : IsPointing S.proj (S.pointsProj T))
    (t : (triangles ((P.forgetLast.app (op ⦋0⦌)).app _ a) ((P.forgetLast.app (op ⦋0⦌)).app _ b)
      ((P.forgetLast.app (op ⦋0⦌)).app _ c)) _⦋0⦌) {B : SSet.{1}}
    (c₁ : B ⟶ (arrowsBetween P.pointedLast a b : SSet.{1}))
    (c₂ : B ⟶ (arrowsBetween P.pointedLast b c : SSet.{1}))
    (h₁ : c₁ ≫ arrowsMap P.forgetLast a b = SSet.const ((firstSide _ _ _).app _ t))
    (h₂ : c₂ ≫ arrowsMap P.forgetLast b c = SSet.const ((secondSide _ _ _).app _ t)) :
    ∃ τ : B ⟶ triangles a b c, τ ≫ trianglesMap P.forgetLast a b c = SSet.const t ∧
      τ ≫ firstSide a b c = c₁ ∧ τ ≫ secondSide a b c = c₂ := by
  let E : B.Subcomplex := ⊥
  have hE : ∀ {X : SSet.{1}} (f g : (E : SSet.{1}) ⟶ X), f = g := fun f g =>
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => x.2.elim
  let e : (E : SSet.{1}) ⟶ P.pointedLast _⦋2⦌ :=
    { app := fun d => ↾fun x => x.2.elim
      naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim }
  have hι : ∀ x y : P.pointedLast _⦋0⦌ _⦋0⦌, (arrowsBetween P.pointedLast x y).ι ≫
      P.forgetLast.app (op ⦋1⦌) = arrowsMap P.forgetLast x y ≫ (arrowsBetween P.plainLast _ _).ι :=
    fun _ _ => (SSet.Subcomplex.lift_ι _ _).symm
  obtain ⟨l, -, hlt, hl₁, hl₂⟩ := hasTriangleLifts (P := P) h hn E.ι e (SSet.const t.1)
    (c₁ ≫ (arrowsBetween _ a b).ι) (c₂ ≫ (arrowsBetween _ b c).ι) (hE _ _) (hE _ _) (hE _ _)
    (by
      rw [Category.assoc, hι, reassoc_of% h₁, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const (firstSide_val t))
    (by
      rw [Category.assoc, hι, reassoc_of% h₂, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const (secondSide_val t))
    (by
      have e₁ := arrowsBetween_ι_vertexOf (Φ := P.pointedLast) a b 1
      have e₂ := arrowsBetween_ι_vertexOf (Φ := P.pointedLast) b c 0
      rw [vertexOf_one_one] at e₁
      rw [vertexOf_one_zero] at e₂
      rw [Category.assoc, Category.assoc, e₁, e₂, SSet.comp_const, SSet.comp_const]
      rfl)
  refine ⟨SSet.Subcomplex.lift l (range_le_triangles hl₁ hl₂), ?_, ?_, ?_⟩
  · refine (cancel_mono (simplicesWith P.plainLast 2 _).ι).1 ?_
    rw [SSet.const_comp]
    exact hlt
  · refine (cancel_mono (arrowsBetween P.pointedLast a b).ι).1 ?_
    rw [Category.assoc, firstSide_ι, SSet.Subcomplex.lift_ι_assoc, hl₁]
  · refine (cancel_mono (arrowsBetween P.pointedLast b c).ι).1 ?_
    rw [Category.assoc, secondSide_ι, SSet.Subcomplex.lift_ι_assoc, hl₂]

/-- **The long sides of families of triangles with points** keep small colimits if one short side
does so and the other is fixed. -/
theorem exists_longSide (t : (triangles ((P.forgetLast.app (op ⦋0⦌)).app _ a)
      ((P.forgetLast.app (op ⦋0⦌)).app _ b) ((P.forgetLast.app (op ⦋0⦌)).app _ c)) _⦋0⦌)
    {B : SSet.{1}} (τ : B ⟶ triangles a b c)
    (hτ : τ ≫ trianglesMap P.forgetLast a b c = SSet.const t) (i : Fin 2)
    (h : ∀ (v : PointValues P.forgetLast S.proj (S.pointsProj T))
      (hl : (τ ≫ (simplicesWith P.pointedLast 2 _).ι) ≫ P.forgetLast.app (op ⦋2⦌) = SSet.const t.1),
      (∃ (m : P.plainLast _⦋1⦌ _⦋0⦌) (hm : (P.plainLast.δ (shortSide i)).app _ t.1 = m),
        SSet.PreservesSmallColimits.{0} (opFunctor.map (v.ofSide _ hl (shortSide i) hm))) ∧
      ∀ j, j ≠ i → ∃ (m : P.plainLast _⦋1⦌ _⦋0⦌)
        (hm : (P.plainLast.δ (shortSide j)).app _ t.1 = m),
          ∃ x, v.ofSide _ hl (shortSide j) hm = SSet.const x) :
    ∃ F : B ⟶ pointsOver P.forgetLast a c ((longSide _ _ _).app _ t),
      τ ≫ longSide a b c = F ≫ (fibre _ _).ι ∧
        SSet.PreservesSmallColimits.{0} (opFunctor.map F) := by
  have hm : longSide a b c ≫ arrowsMap P.forgetLast a c =
      trianglesMap P.forgetLast a b c ≫ longSide _ _ _ :=
    simplicesWithMap_simplicesMap P.forgetLast _ _ _ _ rfl
  have hF : (τ ≫ longSide a b c) ≫ arrowsMap P.forgetLast a c =
      SSet.const ((longSide _ _ _).app _ t) := by
    rw [Category.assoc, hm, reassoc_of% hτ, SSet.const_comp]
  let F : B ⟶ pointsOver P.forgetLast a c ((longSide _ _ _).app _ t) :=
    SSet.Subcomplex.lift (τ ≫ longSide a b c) (range_le_fibre _ _ _ hF)
  have hFι : F ≫ (fibre _ _).ι = τ ≫ longSide a b c := SSet.Subcomplex.lift_ι _ _
  refine ⟨F, hFι.symm, ?_⟩
  obtain ⟨v⟩ := P.nonempty_pointValues (PrLModel.isPointing hT S) hn
  have hl : (τ ≫ (simplicesWith P.pointedLast 2 _).ι) ≫ P.forgetLast.app (op ⦋2⦌) =
      SSet.const t.1 := by
    have e : (simplicesWith P.pointedLast 2 _).ι ≫ P.forgetLast.app (op ⦋2⦌) =
        trianglesMap P.forgetLast a b c ≫ (simplicesWith P.plainLast 2 _).ι :=
      (SSet.Subcomplex.lift_ι _ _).symm
    rw [Category.assoc, e, reassoc_of% hτ, SSet.const_comp]
    rfl
  refine preservesSmallColimits_of_comp (isEquivalence_ofArrow hT hn v _) ?_
  have hm : (P.plainLast.δ 1).app _ t.1 = ((longSide _ _ _).app _ t).1 :=
    (longSide_val t).symm
  have e : F ≫ v.ofArrow ((longSide _ _ _).app _ t) = v.ofSide _ hl 1 hm := by
    refine (cancel_mono (fibre (S.pointsProj T) _).ι).1 ?_
    refine ((Category.assoc _ _ _).trans (congrArg (F ≫ ·) (SSet.Subcomplex.lift_ι _ _))).trans
      (Eq.trans ?_ (SSet.Subcomplex.lift_ι _ _).symm)
    rw [reassoc_of% hFι, reassoc_of% (longSide_ι (Φ := P.pointedLast) (a := a) (b := b) (c := c))]
    simp only [Category.assoc]
  rw [e]
  exact v.preservesSmallColimits_long hT _ hl i (h v hl).1 (h v hl).2 hm

omit hT hn in
/-- The points of a varying side. -/
theorem ofSide_eq (v : PointValues P.forgetLast S.proj (S.pointsProj T))
    {x y : P.pointedLast _⦋0⦌ _⦋0⦌}
    {t : P.plainLast _⦋2⦌ _⦋0⦌} {B : SSet.{1}} {l : B ⟶ P.pointedLast _⦋2⦌}
    (hl : l ≫ P.forgetLast.app (op ⦋2⦌) = SSet.const t) (j : Fin 3)
    {m : (arrowsBetween P.plainLast ((P.forgetLast.app (op ⦋0⦌)).app _ x)
      ((P.forgetLast.app (op ⦋0⦌)).app _ y) : SSet.{1}) _⦋0⦌} (hm : (P.plainLast.δ j).app _ t = m.1)
    {g : B ⟶ pointsOver P.forgetLast x y m}
    (hg : l ≫ P.pointedLast.δ j = g ≫ (fibre _ _).ι ≫ (arrowsBetween _ x y).ι) :
    v.ofSide l hl j hm = g ≫ v.ofArrow m := by
  refine (cancel_mono (fibre (S.pointsProj T) _).ι).1 ((SSet.Subcomplex.lift_ι _ _).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (g ≫ ·) (SSet.Subcomplex.lift_ι _ _))).symm
  rw [reassoc_of% hg]

/-- **Composition with a point of the first side** of a triangle keeps small colimits. -/
theorem exists_after (t : (triangles ((P.forgetLast.app (op ⦋0⦌)).app _ a)
      ((P.forgetLast.app (op ⦋0⦌)).app _ b) ((P.forgetLast.app (op ⦋0⦌)).app _ c)) _⦋0⦌)
    (x : (pointsOver P.forgetLast a b ((firstSide _ _ _).app _ t)) _⦋0⦌) :
    ∃ (τ : pointsOver P.forgetLast b c ((secondSide _ _ _).app _ t) ⟶ triangles a b c)
      (F : pointsOver P.forgetLast b c ((secondSide _ _ _).app _ t) ⟶
        pointsOver P.forgetLast a c ((longSide _ _ _).app _ t)),
      τ ≫ trianglesMap P.forgetLast a b c = SSet.const t ∧ τ ≫ firstSide a b c = SSet.const x.1 ∧
        τ ≫ secondSide a b c = (fibre _ _).ι ∧ τ ≫ longSide a b c = F ≫ (fibre _ _).ι ∧
          SSet.PreservesSmallColimits.{0} (opFunctor.map F) := by
  obtain ⟨τ, hτ, hτ₁, hτ₂⟩ := exists_triangles hn (PrLModel.isPointing hT S) t
    (SSet.const x.1 : pointsOver P.forgetLast b c ((secondSide _ _ _).app _ t) ⟶ _) (fibre _ _).ι
    (by rw [SSet.const_comp]; exact congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 x.2))
    (fibre_ι_comp _ _)
  obtain ⟨F, hF, hFc⟩ := exists_longSide hT hn t τ hτ 1 fun v hl => by
    constructor
    · refine ⟨_, (secondSide_val t).symm, ?_⟩
      have e := ofSide_eq v hl (shortSide 1) (secondSide_val t).symm (g := 𝟙 _) (by
        rw [Category.id_comp, Category.assoc]
        exact (congrArg (τ ≫ ·) secondSide_ι).symm.trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hτ₂)))
      refine (congrArg (fun φ => SSet.PreservesSmallColimits.{0} (opFunctor.map φ))
        (e.trans (Category.id_comp _))).mpr ?_
      exact preservesSmallColimits_ofArrow hT hn v _
    · intro j hj
      obtain rfl : j = 0 := by omega
      refine ⟨_, (firstSide_val t).symm, (v.ofArrow _).app _ x, ?_⟩
      refine (ofSide_eq v hl (shortSide 0) (firstSide_val t).symm (g := SSet.const x) ?_).trans
        (SSet.const_comp _ _)
      rw [← Category.assoc (SSet.const x), SSet.const_comp, Category.assoc]
      exact (congrArg (τ ≫ ·) firstSide_ι).symm.trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hτ₁))
  exact ⟨τ, F, hτ, hτ₁, hτ₂, hF, hFc⟩

/-- **Composition with a point of the second side** of a triangle keeps small colimits. -/
theorem exists_before (t : (triangles ((P.forgetLast.app (op ⦋0⦌)).app _ a)
      ((P.forgetLast.app (op ⦋0⦌)).app _ b) ((P.forgetLast.app (op ⦋0⦌)).app _ c)) _⦋0⦌)
    (x : (pointsOver P.forgetLast b c ((secondSide _ _ _).app _ t)) _⦋0⦌) :
    ∃ (τ : pointsOver P.forgetLast a b ((firstSide _ _ _).app _ t) ⟶ triangles a b c)
      (F : pointsOver P.forgetLast a b ((firstSide _ _ _).app _ t) ⟶
        pointsOver P.forgetLast a c ((longSide _ _ _).app _ t)),
      τ ≫ trianglesMap P.forgetLast a b c = SSet.const t ∧ τ ≫ firstSide a b c = (fibre _ _).ι ∧
        τ ≫ secondSide a b c = SSet.const x.1 ∧ τ ≫ longSide a b c = F ≫ (fibre _ _).ι ∧
          SSet.PreservesSmallColimits.{0} (opFunctor.map F) := by
  obtain ⟨τ, hτ, hτ₁, hτ₂⟩ := exists_triangles hn (PrLModel.isPointing hT S) t (fibre _ _).ι
    (SSet.const x.1 : pointsOver P.forgetLast a b ((firstSide _ _ _).app _ t) ⟶ _)
    (fibre_ι_comp _ _)
    (by rw [SSet.const_comp]; exact congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 x.2))
  obtain ⟨F, hF, hFc⟩ := exists_longSide hT hn t τ hτ 0 fun v hl => by
    constructor
    · refine ⟨_, (firstSide_val t).symm, ?_⟩
      have e := ofSide_eq v hl (shortSide 0) (firstSide_val t).symm (g := 𝟙 _) (by
        rw [Category.id_comp, Category.assoc]
        exact (congrArg (τ ≫ ·) firstSide_ι).symm.trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hτ₁)))
      refine (congrArg (fun φ => SSet.PreservesSmallColimits.{0} (opFunctor.map φ))
        (e.trans (Category.id_comp _))).mpr ?_
      exact preservesSmallColimits_ofArrow hT hn v _
    · intro j hj
      obtain rfl : j = 1 := by omega
      refine ⟨_, (secondSide_val t).symm, (v.ofArrow _).app _ x, ?_⟩
      refine (ofSide_eq v hl (shortSide 1) (secondSide_val t).symm (g := SSet.const x) ?_).trans
        (SSet.const_comp _ _)
      rw [← Category.assoc (SSet.const x), SSet.const_comp, Category.assoc]
      exact (congrArg (τ ≫ ·) secondSide_ι).symm.trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hτ₂))
  exact ⟨τ, F, hτ, hτ₁, hτ₂, hF, hFc⟩

end PointedMorita

end Supplements

end
