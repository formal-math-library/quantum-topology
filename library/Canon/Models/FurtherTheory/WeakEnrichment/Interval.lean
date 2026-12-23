import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Free
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.CompositeIso
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.SSet.ArrowVertex

/-!
# The interval over `N(Δᵒᵖ)` and the marked vertex

The functor `Δᵒᵖ × [1] ⥤ Δᵒᵖ` with `([n], 0) ↦ [n + 2]` and `([n], 1) ↦ [n + 1]` sends the edge
`([n], 0) ⟶ ([n], 1)` to the map that forgets the last vertex. On nerves it detects the inclusion
of an interval `Δ[1] × {[n]}`: a map to `N(Δᵒᵖ × [1])` whose composite with it forgets a marked
vertex, and which is `([n], 1)` at the end, is `([n], 0) ⟶ ([n], 1)`.

## Main results

* `FurtherTheory.WeakEnrichment.eq_intervalTimesDeltaOp`: this characterisation.
* `FurtherTheory.WeakEnrichment.isCoCartesianEdge_shiftMap`: the edges `([n], 0) ⟶ ([n], 1)` are
  coCartesian over `N(Δᵒᵖ)`.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open InfinityCat

noncomputable section

namespace FurtherTheory.WeakEnrichment

/-- Two maps to the nerve of a category are equal if they agree on vertices and after a faithful
functor. -/
theorem nerve_hom_ext {C : Type u} [Category.{v} C] {E : Type*} [Category* E] (F : C ⥤ E)
    [F.Faithful] {L : SSet.{max u v}} {a b : L ⟶ nerve C}
    (h₀ : ∀ x : L _⦋0⦌, a.app _ x = b.app _ x)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (x : L.obj n),
      (a.app n x : ComposableArrows C n.unop.len) ⋙ F =
        (b.app n x : ComposableArrows C n.unop.len) ⋙ F) : a = b := by
  ext n x
  have ho : ∀ i, (a.app n x : ComposableArrows C n.unop.len).obj i =
      (b.app n x : ComposableArrows C n.unop.len).obj i := by
    intro i
    have := h₀ (L.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at this
    exact congrArg (fun f : ComposableArrows C 0 => f.obj 0) this
  refine CategoryTheory.Functor.hext ho fun i j f => ?_
  have key : ∀ {X Y X' Y' : C} (g : X ⟶ Y) (g' : X' ⟶ Y') (_ : X = X') (_ : Y = Y'),
      F.map g ≍ F.map g' → g ≍ g' := by
    rintro X Y _ _ g g' rfl rfl hg
    exact heq_of_eq (F.map_injective (eq_of_heq hg))
  exact key _ _ (ho i) (ho j)
    (congr_arg_heq (fun G : ComposableArrows E n.unop.len => G.map f) (h n x))

/-- The functor `[n] ↦ [n + 1]` that adds a marked last vertex. -/
def mark : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ :=
  AsSmall.down ⋙ AssociativeCut.ofSimplexOp ⋙ DeltaN.addMarked.op

/-- The functor `(i, X) ↦ X` with one or two marked last vertices, two for `i = 0`. -/
abbrev pairShift : Fin 2 × (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ :=
  (𝟭 (Fin 2)).prod DeltaN.addMarked.{u}.op ⋙
    transformationFunctor (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _)

/-- The functor `([n], 0) ↦ [n + 2]`, `([n], 1) ↦ [n + 1]` that forgets the last vertex along
`([n], 0) ⟶ ([n], 1)`. -/
def shift : AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2) ⥤ (DeltaN.{u} 1)ᵒᵖ :=
  AsSmall.down ⋙ (CategoryTheory.Prod.swap _ _ ⋙
    (𝟭 (Fin 2)).prod (AssociativeCut.ofSimplexOp.{u} ⋙ DeltaN.addMarked.{u}.op)) ⋙
      transformationFunctor (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _)

/-- The map of nerves of `mark`. -/
def markMap : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ NDelta.{u} 1 where
  app _ := ↾fun x => x ⋙ mark
  naturality _ _ _ := rfl

/-- The map of nerves of `shift`. -/
def shiftMap : deltaOpArrowNerve.{u} ⟶ NDelta.{u} 1 where
  app _ := ↾fun x => x ⋙ shift
  naturality _ _ _ := rfl

theorem deltaOpArrowEnd_shiftMap : deltaOpArrowEnd 1 ≫ shiftMap.{u} = markMap := by
  ext n x
  exact Functor.hext (fun _ ↦ rfl) (fun a b f ↦ heq_of_eq (Category.id_comp _))

theorem intervalTimesDeltaOp_shiftMap :
    intervalTimesDeltaOp ≫ shiftMap.{u} = uncurry (markMap ≫ NDelta.markedArrow) := by
  rw [MonoidalClosed.uncurry_natural_left, NDelta.markedArrow, MonoidalClosed.uncurry_curry]
  rfl

theorem intervalTimesDeltaOp_end :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ intervalTimesDeltaOp.{u} =
      deltaOpArrowEnd 1 := by
  ext n x
  exact Functor.hext (fun _ ↦ rfl) (fun a b f ↦ HEq.rfl)

/-! ### The marked vertex is detected -/

instance (X : DeltaN.{u} 1) : Mono (DeltaN.skipMarked.app X) :=
  ⟨fun _ _ h => funext fun k =>
    (cancel_mono (SimplexCategory.δ (Fin.last ((X.shape k).len + 1)))).1 (congrFun h k)⟩

instance : DeltaN.addMarked.{u}.Faithful where
  map_injective {_ Y f g} h := (cancel_mono (DeltaN.skipMarked.app Y)).1 (by
    have h₁ := DeltaN.skipMarked.naturality f
    rw [h, ← DeltaN.skipMarked.naturality g] at h₁
    exact h₁)

instance : (transformationFunctor
    (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _)).Faithful where
  map_injective {X Y f g} h := by
    obtain ⟨i, X⟩ := X
    obtain ⟨j, Y⟩ := Y
    obtain ⟨t, f⟩ := f
    obtain ⟨t', g⟩ := g
    obtain rfl : t = t' := Subsingleton.elim _ _
    refine Prod.ext rfl ?_
    fin_cases i <;> fin_cases j
    · exact DeltaN.addMarked.{u}.op.map_injective
        ((Category.id_comp _).symm.trans (h.trans (Category.id_comp _)))
    · exact Quiver.Hom.unop_inj ((cancel_mono (DeltaN.skipMarked.app X.unop)).1
        (congrArg Quiver.Hom.unop h))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom t) (by decide)
    · exact (Category.id_comp _).symm.trans (h.trans (Category.id_comp _))

instance : shift.{u}.Faithful where
  map_injective h := by
    have h' := congrArg Prod.snd (Functor.map_injective (transformationFunctor
      (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _)) h)
    refine ULift.ext _ _ (Prod.ext (Quiver.Hom.unop_inj ?_) (Subsingleton.elim _ _))
    exact congrArg (fun x => x.unop 0) (DeltaN.addMarked.{u}.op.map_injective h')

/-- The ends of the edge over `0 ⟶ 1` that a map on `Δ[1] × K` has at a vertex of `K`. -/
theorem ends_component {K S : SSet.{u}} (κ : (Δ[1] : SSet.{u}) ⊗ K ⟶ S) (k : K _⦋0⦌) :
    S.δ 1 (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ κ)) =
        κ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, k) ∧
      S.δ 0 (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ κ)) =
        κ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, k) := by
  constructor <;> rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
  · refine (δ_naturality_apply κ 1 _).symm.trans (congrArg (κ.app (op ⦋0⦌)) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun i => ?_) (δ_comp_σ_succ_apply (i := (0 : Fin 1)) k)))
    fin_cases i
    rfl
  · refine (δ_naturality_apply κ 0 _).symm.trans (congrArg (κ.app (op ⦋0⦌)) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun i => ?_) (δ_comp_σ_self_apply (i := (0 : Fin 1)) k)))
    fin_cases i
    rfl

/-- A map from `Δ[1] × K` to `N(Δᵒᵖ × [1])` is the interval over a map `τ : K ⟶ N(Δᵒᵖ)` if it is
so at the end `1` and if it forgets the marked vertex after `shiftMap`. -/
theorem eq_intervalTimesDeltaOp {K : SSet.{u}} (κ : (Δ[1] : SSet.{u}) ⊗ K ⟶ deltaOpArrowNerve)
    (τ : K ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ))
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ κ = τ ≫ deltaOpArrowEnd 1)
    (h : κ ≫ shiftMap = uncurry ((τ ≫ markMap) ≫ NDelta.markedArrow)) :
    κ = (Δ[1] : SSet.{u}) ◁ τ ≫ intervalTimesDeltaOp := by
  have hκ : κ ≫ shiftMap = ((Δ[1] : SSet.{u}) ◁ τ ≫ intervalTimesDeltaOp) ≫ shiftMap := by
    rw [h, Category.assoc (_ ◁ τ), intervalTimesDeltaOp_shiftMap,
      ← MonoidalClosed.uncurry_natural_left, Category.assoc]
  refine nerve_hom_ext shift (fun x => ?_) fun n x => congrArg (fun φ => φ.app n x) hκ
  obtain ⟨i, k⟩ := x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  have hone : κ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, k) =
      (deltaOpArrowEnd 1).app _ (τ.app _ k) :=
    (congrArg (κ.app (op ⦋0⦌)) (Prod.ext (ArrowVertex.const_app _ k).symm rfl)).trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) k) h₁)
  match i with
  | 1 => exact hone.trans (ComposableArrows.ext₀ rfl)
  | 0 =>
    let E := SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ κ)
    obtain ⟨c, d, g, hg⟩ := ComposableArrows.mk₁_surjective E
    obtain ⟨t, ht⟩ := ComposableArrows.mk₀_surjective (τ.app _ k)
    have hE : shiftMap.app _ E = ComposableArrows.mk₁
        ((NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _).app (mark.obj t)) := by
      rw [← ihomEdge_markedArrow]
      refine Eq.trans ?_ (Eq.trans (ihomEdge_app ((τ ≫ markMap) ≫ NDelta.markedArrow) k).symm
        (congrArg ihomEdge (congrArg (NDelta.markedArrow.app (op ⦋0⦌)) ?_)))
      · rw [← SSet.yonedaEquiv_comp, Category.assoc, h]
      · change markMap.app _ (τ.app _ k) = _
        rw [ht]
        exact ComposableArrows.ext₀ rfl
    have hd : d = AsSmall.up.obj (AsSmall.down.obj t, (1 : Fin 2)) := by
      have h := (ends_component κ k).2.trans hone
      change deltaOpArrowNerve.δ 0 E = _ at h
      rw [hg, ht] at h
      exact congrArg (fun x : ComposableArrows (AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2)) 0 =>
        x.obj 0) h
    subst hd
    have hc : κ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, k) = ComposableArrows.mk₀ c := by
      rw [← (ends_component κ k).1]
      change deltaOpArrowNerve.δ 1 E = _
      rw [hg]
      exact ComposableArrows.ext₀ rfl
    have hs : ComposableArrows.mk₁ (shift.map g) = ComposableArrows.mk₁
        ((NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _).app (mark.obj t)) := by
      rw [← hE, hg]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    suffices hct : c = AsSmall.up.obj (AsSmall.down.obj t, (0 : Fin 2)) by
      rw [hc, hct]
      change _ = intervalTimesDeltaOp.app _ (stdSimplex.obj₀Equiv.symm 0, τ.app _ k)
      rw [ht]
      exact ComposableArrows.ext₀ rfl
    obtain ⟨m, ε⟩ := c
    obtain ⟨n⟩ := t
    match ε with
    | 0 =>
      have hl : m.unop.len + 1 + 1 = n.unop.len + 1 + 1 :=
        congrArg (fun e : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 => ((e.obj 0).unop.shape 0).len) hs
      obtain rfl : m = n := Opposite.unop_injective (SimplexCategory.ext (by omega))
      rfl
    | 1 =>
      exfalso
      let P : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 → Prop := fun e =>
        (e.hom.unop 0).toOrderHom (Fin.last _) = Fin.last _
      have h₁ : P (ComposableArrows.mk₁ (shift.map g)) := by
        rw [show shift.map g = DeltaN.addMarked.{u}.op.map
          (AssociativeCut.ofSimplexOp.map (AsSmall.down.map g).1) from Category.id_comp _]
        exact SimplexCategory.addTop_map_apply_last _
      rw [hs] at h₁
      exact Fin.succAbove_ne _ _ h₁

/-! ### The edges over the interval are coCartesian -/

/-- The interval over `N(Δᵒᵖ)` as the nerve of the pairs. -/
def pairsIso : nerve (Fin 2 × (DeltaN.{u} 1)ᵒᵖ) ≅ deltaOpArrowNerve.{u} where
  hom :=
    { app := fun _ => ↾fun x => x ⋙ (𝟭 (Fin 2)).prod AssociativeCut.toSimplexOp ⋙
        CategoryTheory.Prod.swap _ _ ⋙ AsSmall.up
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun x => x ⋙ AsSmall.down ⋙ CategoryTheory.Prod.swap _ _ ⋙
        (𝟭 (Fin 2)).prod AssociativeCut.ofSimplexOp
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    ext n x
    exact congrArg (fun F => x ⋙ (𝟭 (Fin 2)).prod F) AssociativeCut.toSimplexOp_comp_ofSimplexOp
  inv_hom_id := rfl

theorem pairsIso_hom_shiftMap : pairsIso.hom ≫ shiftMap.{u} = nerveMap pairShift.{u} := by
  have h : pairsIso.inv ≫ nerveMap pairShift.{u} = shiftMap.{u} := rfl
  rw [← h]
  exact Iso.hom_inv_id_assoc _ _

theorem isCoCartesianEdge_pairShift (X : (DeltaN.{u} 1)ᵒᵖ) :
    IsCoCartesianEdge (nerveMap pairShift.{u}) (ComposableArrows.mk₁
      ((homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 X) : ((0 : Fin 2), X) ⟶ ((1 : Fin 2), X))) := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  have e₁ : pairShift.map ((homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 X) :
      ((0 : Fin 2), X) ⟶ ((1 : Fin 2), X)) =
        (DeltaN.skipMarked.app (DeltaN.addMarked.obj X.unop)).op := by
    change (DeltaN.skipMarked.app (DeltaN.addMarked.obj X.unop)).op ≫
      DeltaN.addMarked.op.map (𝟙 X) = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [e₁]
  rintro ⟨k, Z⟩ ⟨t, g⟩ w hw
  match k with
  | 0 =>
    exfalso
    rw [show pairShift.map ((t, g) : ((0 : Fin 2), X) ⟶ ((0 : Fin 2), Z)) =
      DeltaN.addMarked.op.map (DeltaN.addMarked.op.map g) from Category.id_comp _] at hw
    exact Fin.succAbove_ne (Fin.last _) _ ((congrArg (fun f => (f.unop 0).toOrderHom (Fin.last _))
      hw).trans (SimplexCategory.addTop_map_apply_last _))
  | 1 =>
    have hw' : w = DeltaN.addMarked.op.map g := by
      rw [show pairShift.map ((t, g) : ((0 : Fin 2), X) ⟶ ((1 : Fin 2), Z)) =
        (DeltaN.skipMarked.app (DeltaN.addMarked.obj X.unop)).op ≫
          DeltaN.addMarked.op.map g from rfl] at hw
      exact Quiver.Hom.unop_inj ((cancel_mono
        (DeltaN.skipMarked.app (DeltaN.addMarked.obj X.unop))).1 (congrArg Quiver.Hom.unop hw))
    exact ⟨(𝟙 _, g), ⟨(Category.id_comp _).trans hw'.symm,
      Prod.ext (Subsingleton.elim _ _) (Category.id_comp _)⟩, fun h hh =>
        Prod.ext (Subsingleton.elim _ _) ((Category.id_comp _).symm.trans (congrArg Prod.snd hh.2))⟩

/-- The edge `([n], 0) ⟶ ([n], 1)` is coCartesian over `N(Δᵒᵖ)`. -/
theorem isCoCartesianEdge_shiftMap (y : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋0⦌) :
    IsCoCartesianEdge shiftMap.{u} (intervalTimesDeltaOp.app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (𝟙 _), (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)).σ 0 y)) := by
  obtain ⟨t, rfl⟩ := ComposableArrows.mk₀_surjective y
  refine (congrArg (IsCoCartesianEdge shiftMap) ?_).mp
    (IsCoCartesianEdge.map_iso_over pairsIso.{u} pairsIso_hom_shiftMap
      (isCoCartesianEdge_pairShift (AssociativeCut.ofSimplexOp.obj (AsSmall.down.obj t))))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end FurtherTheory.WeakEnrichment
