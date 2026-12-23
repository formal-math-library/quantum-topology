import Canon.InfinityCat.LinearFunctors.Sanity
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.OrderedAction
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Canon.Lemmas.InfinityCat.OrderedElementsVertices
import Canon.Lemmas.InfinityCat.OrderedMonoidModule

/-!
# Linear endofunctors of an ordered action

An ordered monoid `G` that acts on a partial order `X` gives a left-tensored infinity-category.
Its colimit-preserving linear endofunctors are the maps from `X` to itself that preserve least upper
bounds and commute with the action, and equivalent actions are isomorphic.

## Main results

* `FurtherNotions.OrderedEndofunctors.isIso_lift`: the linear endofunctors.
* `FurtherNotions.OrderedEndofunctors.exists_equiv`: equivalent ordered actions are isomorphic.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat OrderedAction MonoidBar
open MonoidalClosed (curry uncurry)

noncomputable section

namespace FurtherNotions.OrderedEndofunctors

variable (G X : Type) [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

/-- The maps from `X` to itself that preserve all least upper bounds and commute with the action. -/
def Endomorphism : Type :=
  {f : X → X // (∀ s a, IsLUB s a → IsLUB (f '' s) (f a)) ∧ ∀ (g : G) x, f (g • x) = g • f x}

instance : PartialOrder (Endomorphism G X) := inferInstanceAs (PartialOrder {_f : X → X // _})

variable {G X}

omit [PartialOrder G] [MulLeftMono G] [MulRightMono G] [IsOrderedSMul G X] in
/-- The maps are monotone. -/
theorem Endomorphism.monotone (f : Endomorphism G X) : Monotone f.1 := fun a b h =>
  (f.2.1 {a, b} b ⟨by rintro _ (rfl | rfl); exacts [h, le_rfl], fun _ hc => hc (Or.inr rfl)⟩).1
    ⟨a, Or.inl rfl, rfl⟩

variable (G X) in
/-- The infinity-category of the action. -/
abbrev Total : SSet.{0} := nerve (OrderedElements (actFunctor G X))

variable (G X) in
/-- The endomorphisms, applied to the marked elements. -/
def applyFunctor : OrderedElements (actFunctor G X) × Endomorphism G X ⥤
    OrderedElements (actFunctor G X) :=
  OrderedElements.lift _ (CategoryTheory.Prod.fst _ _ ⋙ OrderedElements.π _)
    (fun x => (x.1.val.1, x.2.1 x.1.val.2)) fun {x _} f =>
      ⟨f.1.2.1, (x.2.2.2 _ _).ge.trans ((x.2.monotone f.1.2.2).trans (leOfHom f.2 _))⟩

variable (G X) in
/-- The endomorphisms as functors. -/
def toFunctors : nerve (Endomorphism G X) ⟶ (ihom (Total G X)).obj (Total G X) :=
  curry ((nerveProdIso _ _).inv ≫ nerveMap (applyFunctor G X))

/-- The functor of an endomorphism. -/
def toFunctor (f : Endomorphism G X) : OrderedElements (actFunctor G X) ⥤
    OrderedElements (actFunctor G X) :=
  CategoryTheory.Prod.sectL _ f ⋙ applyFunctor G X

/-- The functor of an endomorphism is its vertex. -/
theorem toFunctors_app (f : Endomorphism G X) :
    (toFunctors G X).app (op ⦋0⦌) (nerveEquiv.symm f : (nerve (Endomorphism G X)) _⦋0⦌) =
      homVertexEquiv _ _ (nerveMap (toFunctor f)) := by
  refine (Equiv.symm_apply_eq _).1 ?_
  refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (toFunctors G X) _).trans ?_
  rw [toFunctors, MonoidalClosed.uncurry_curry]
  exact OrderedElements.nerve_hom_ext _ rfl fun v => ComposableArrows.ext₀ rfl

/-- The functor of an endomorphism is linear. -/
theorem isLinearFunctor_toFunctor (f : Endomorphism G X) :
    IsLinearFunctor (orderedBarProj G) (proj G X) (proj G X) (nerveMap (toFunctor f)) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h := (OrderedElements.isCoCartesianEdge_iff (actFunctor G X) g).1 he
  rw [InfinityCat.nerveMap_app_mk₁]
  refine (OrderedElements.isCoCartesianEdge_iff (actFunctor G X) _).2 ?_
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ ((f.2.2 _ _).symm.trans (congrArg f.1 h₂))

/-- The functor of an endomorphism on an element of `X`. -/
theorem underlying_toFunctor_elementPt (f : Endomorphism G X) (x : X) :
    (isLinearFunctor_toFunctor f).underlying.app (op ⦋0⦌) (elementPt G X x) =
      elementPt G X (f.1 x) :=
  Subtype.ext ((congrArg ((nerveMap (toFunctor f)).app (op ⦋0⦌)) (fibrePt_val _)).trans
    ((nerveMap_app_mk₀ _ _).trans
      (fibrePt_val (F := actFunctor G X) (b := level.{0} 0) (fun i => i.elim0, f.1 x)).symm))

/-- The functor of an endomorphism on the elements of `X`. -/
theorem underlying_toFunctor (f : Endomorphism G X) :
    (isLinearFunctor_toFunctor f).underlying =
      (elementIso G X).inv ≫ nerveMap f.monotone.functor ≫ (elementIso G X).hom := by
  refine (cancel_mono (elementIso G X).inv).1 (nerve_hom_ext_of_isThin fun v => ?_)
  obtain ⟨x, rfl⟩ := exists_elementPt G X v
  refine (congrArg ((elementIso G X).inv.app (op ⦋0⦌))
    (underlying_toFunctor_elementPt f x)).trans ?_
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine (elementIso_inv_app G X _).trans ?_
  refine Eq.trans ?_ (congrArg ((nerveMap f.monotone.functor).app (op ⦋0⦌))
    (elementIso_inv_app G X x)).symm
  exact ComposableArrows.ext₀ rfl

/-- The functor of an endomorphism is a colimit-preserving linear functor. -/
theorem mem_toFunctor (f : Endomorphism G X) : homVertexEquiv _ _ (nerveMap (toFunctor f)) ∈
    (cocontinuousLinearFunctors.{0} (orderedBarProj G) (proj G X) (proj G X)).obj (op ⦋0⦌) := by
  refine (LinearFunctorsSanity.vertex_mem_cocontinuousLinearFunctors_iff _).2
    ⟨isLinearFunctor_toFunctor f, ?_⟩
  rw [underlying_toFunctor]
  have h {Y Z : SSet.{0}} (e : Y ≅ Z) : SSet.PreservesSmallColimits.{0} e.hom :=
    fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso e.hom hc
  exact SSet.FoundationsSanity.PreservesSmallColimits.comp (h (elementIso G X).symm)
    (SSet.FoundationsSanity.PreservesSmallColimits.comp
      (OrderedMonoidModule.preservesSmallColimits_nerveMap f.monotone f.2.1) (h (elementIso G X)))

/-- A map of ordered elements over the base that preserves coCartesian edges is natural. -/
theorem exists_natural {B : Type} [Category.{0} B] {F F' : B ⥤ PartOrd.{0}}
    {φ : nerve (OrderedElements F) ⟶ nerve (OrderedElements F')}
    (hφ : φ ≫ nerveMap (OrderedElements.π F') = nerveMap (OrderedElements.π F))
    (hc : ∀ e, IsCoCartesianEdge (nerveMap (OrderedElements.π F)) e →
      IsCoCartesianEdge (nerveMap (OrderedElements.π F')) (φ.app _ e)) :
    ∃ t : ∀ b, F.obj b → F'.obj b,
      (∀ b x, φ.app (op ⦋0⦌) (nerveEquiv.symm (⟨b, x⟩ : OrderedElements F)) =
        (nerveEquiv.symm (⟨b, t b x⟩ : OrderedElements F') : (nerve _) _⦋0⦌)) ∧
      ∀ {b b' : B} (f : b ⟶ b') x, t b' (F.map f x) = F'.map f (t b x) := by
  have h (b : B) (x : F.obj b) : ∃ y : F'.obj b,
      φ.app (op ⦋0⦌) (nerveEquiv.symm (⟨b, x⟩ : OrderedElements F)) =
        (nerveEquiv.symm (⟨b, y⟩ : OrderedElements F') : (nerve _) _⦋0⦌) := by
    obtain ⟨⟨b', y⟩, hy⟩ := nerveEquiv.symm.surjective
      (φ.app (op ⦋0⦌) (nerveEquiv.symm (⟨b, x⟩ : OrderedElements F)))
    have hb : b' = b := by
      have := congrArg (fun ψ : nerve (OrderedElements F) ⟶ nerve B => nerveEquiv (ψ.app (op ⦋0⦌)
        (nerveEquiv.symm (⟨b, x⟩ : OrderedElements F)))) hφ
      refine Eq.trans ?_ this
      exact congrArg (fun v => nerveEquiv ((nerveMap (OrderedElements.π F')).app (op ⦋0⦌) v)) hy
    subst hb
    exact ⟨y, hy.symm⟩
  choose t ht using h
  refine ⟨t, ht, fun {b b'} f x => ?_⟩
  let g : (⟨b, x⟩ : OrderedElements F) ⟶ ⟨b', F.map f x⟩ := ⟨f, le_rfl⟩
  have hg := hc _ ((OrderedElements.isCoCartesianEdge_iff F g).2 rfl)
  have e₁ : (nerve (OrderedElements F)).δ 1 (ComposableArrows.mk₁ g) =
      nerveEquiv.symm (⟨b, x⟩ : OrderedElements F) := ComposableArrows.ext₀ rfl
  have e₀ : (nerve (OrderedElements F)).δ 0 (ComposableArrows.mk₁ g) =
      nerveEquiv.symm (⟨b', F.map f x⟩ : OrderedElements F) := ComposableArrows.ext₀ rfl
  refine OrderedElements.eq_map_of_isCoCartesianEdge F' (f := f)
    (e := φ.app _ (ComposableArrows.mk₁ g)) ?_ ?_ ?_ hg
  · exact (SSet.δ_naturality_apply φ (n := 0) 1 _).symm.trans
      ((congrArg (φ.app (op ⦋0⦌)) e₁).trans (ht b x))
  · exact (SSet.δ_naturality_apply φ (n := 0) 0 _).symm.trans
      ((congrArg (φ.app (op ⦋0⦌)) e₀).trans (ht b' _))
  · refine (congrArg (fun ψ : nerve (OrderedElements F) ⟶ nerve B =>
      ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) hφ).trans ?_
    exact InfinityCat.nerveMap_app_mk₁ _ _

/-- The morphism of the last vertex. -/
abbrev lastVertex (b : (DeltaN.{0} 1)ᵒᵖ) : b ⟶ level.{0} 0 :=
  Quiver.Hom.op (X := DeltaN.of fun _ => ⦋0⦌) (Y := b.unop)
    fun k => SimplexCategory.const ⦋0⦌ (b.unop.shape k) (Fin.last _)

omit [MulLeftMono G] [MulRightMono G] in
/-- The last vertex keeps the marked element. -/
theorem map_lastVertex [MulLeftMono G] [MulRightMono G] (b : (DeltaN.{0} 1)ᵒᵖ)
    (v : (actFunctor G X).obj b) :
    (actFunctor G X).map (lastVertex b) v = ((fun i => i.elim0, v.2) : (Fin 0 → G) × X) := by
  refine Prod.ext (funext fun i => i.elim0) ?_
  change segProd v.1 (b.unop.shape 0).len (b.unop.shape 0).len • v.2 = v.2
  rw [segProd_self, one_smul]

/-- The inner vertex lets the monoid act. -/
theorem map_endHom (g : G) (x : X) :
    (actFunctor G X).map (endHom.{0} 1) ((fun _ => g, x) : (Fin 1 → G) × X) =
      ((fun i => i.elim0, g • x) : (Fin 0 → G) × X) := by
  refine Prod.ext (funext fun i => i.elim0) ?_
  change segProd (fun _ : Fin 1 => g) 0 1 • x = g • x
  rw [segProd_succ _ 0 Nat.one_pos]

/-- **A linear functor between ordered actions is an equivariant map**: it changes the marked
elements alone. -/
theorem exists_equivariant {Y : Type} [PartialOrder Y] [MulAction G Y] [IsOrderedSMul G Y]
    {φ : Total G X ⟶ Total G Y}
    (hφ : IsLinearFunctor (orderedBarProj G) (proj G X) (proj G Y) φ) :
    ∃ f : X → Y, (∀ (b : (DeltaN.{0} 1)ᵒᵖ) (v : (actFunctor G X).obj b), φ.app (op ⦋0⦌)
      (nerveEquiv.symm (⟨b, v⟩ : OrderedElements (actFunctor G X))) =
        (nerveEquiv.symm (⟨b, (v.1, f v.2)⟩ : OrderedElements (actFunctor G Y)) :
          (nerve _) _⦋0⦌)) ∧ ∀ (g : G) x, f (g • x) = g • f x := by
  obtain ⟨t, ht, hn⟩ := exists_natural (φ := φ) (congrArg (· ≫ orderedBarProj G) hφ.1) hφ.2
  have h₁ (b : (DeltaN.{0} 1)ᵒᵖ) (v : (actFunctor G X).obj b) : (t b v).1 = v.1 := by
    refine OrderedElements.val_injective (orderedBarFunctor G) (b := b)
      (nerveEquiv.symm.injective ?_)
    have h := congrArg (fun ψ : Total G X ⟶ nerve (OrderedElements (orderedBarFunctor G)) =>
      ψ.app (op ⦋0⦌) (nerveEquiv.symm (⟨b, v⟩ : OrderedElements (actFunctor G X)))) hφ.1
    refine Eq.trans ?_ (h.trans (ComposableArrows.ext₀ rfl))
    exact (ComposableArrows.ext₀ rfl).trans (congrArg ((proj G Y).app (op ⦋0⦌)) (ht b v)).symm
  have h₂ (b : (DeltaN.{0} 1)ᵒᵖ) (v : (actFunctor G X).obj b) :
      (t b v).2 = (t (level.{0} 0) (fun i => i.elim0, v.2)).2 := by
    have h := congrArg Prod.snd ((hn (lastVertex b) v).trans (map_lastVertex b (t b v)))
    rw [map_lastVertex] at h
    exact h.symm
  refine ⟨fun x => (t (level.{0} 0) (fun i => i.elim0, x)).2, fun b v => (ht b v).trans
    (congrArg (fun w => nerveEquiv.symm (⟨b, w⟩ : OrderedElements (actFunctor G Y)))
      (Prod.ext (h₁ b v) (h₂ b v))), fun g x => ?_⟩
  have h := hn (endHom.{0} 1) ((fun _ => g, x) : (Fin 1 → G) × X)
  rw [map_endHom, show t (level.{0} 1) ((fun _ => g, x) : (Fin 1 → G) × X) =
    ((fun _ => g, (t (level.{0} 0) (fun i => i.elim0, x)).2) : (Fin 1 → G) × Y) from
      Prod.ext (h₁ (level.{0} 1) _) (h₂ (level.{0} 1) _), map_endHom] at h
  exact congrArg Prod.snd h

/-- **The colimit-preserving linear functors are the endomorphisms.** -/
theorem exists_eq_toFunctor {φ : Total G X ⟶ Total G X} (h : homVertexEquiv _ _ φ ∈
    (cocontinuousLinearFunctors.{0} (orderedBarProj G) (proj G X) (proj G X)).obj (op ⦋0⦌)) :
    ∃ f : Endomorphism G X, φ = nerveMap (toFunctor f) := by
  obtain ⟨hφ, hc⟩ := (LinearFunctorsSanity.vertex_mem_cocontinuousLinearFunctors_iff _).1 h
  obtain ⟨f, hv, hf⟩ := exists_equivariant hφ
  have h {Y Z : SSet.{0}} (e : Y ≅ Z) : SSet.PreservesSmallColimits.{0} e.hom :=
    fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso e.hom hc
  have hc' := SSet.FoundationsSanity.PreservesSmallColimits.comp (h (elementIso G X))
    (SSet.FoundationsSanity.PreservesSmallColimits.comp hc (h (elementIso G X).symm))
  have he (x : X) : hφ.underlying.app (op ⦋0⦌) (elementPt G X x) = elementPt G X (f x) := by
    refine Subtype.ext ((congrArg (φ.app (op ⦋0⦌)) (fibrePt_val _)).trans ?_)
    exact (hv (level.{0} 0) (fun i => i.elim0, x)).trans
      (fibrePt_val (F := actFunctor G X) (b := level.{0} 0) (fun i => i.elim0, f x)).symm
  refine ⟨⟨f, fun s a ha => ?_, hf⟩, OrderedElements.nerve_hom_ext _
    (congrArg (· ≫ orderedBarProj G) hφ.1) fun z => ?_⟩
  · have hx (x : X) : nerveEquiv (((elementIso G X).hom ≫ hφ.underlying ≫
        (elementIso G X).symm.hom).app (op ⦋0⦌) (nerveEquiv.symm x)) = f x := by
      refine (congrArg nerveEquiv ((congrArg (fun w => (elementIso G X).inv.app (op ⦋0⦌)
        (hφ.underlying.app (op ⦋0⦌) w)) (elementIso_hom_app G X x)).trans
          ((congrArg ((elementIso G X).inv.app (op ⦋0⦌)) (he x)).trans
            (elementIso_inv_app G X _)))).trans (Equiv.apply_symm_apply _ _)
    have := (SSet.FoundationsSanity.preservesSmallColimits_nerve_iff _).1 hc' s a inferInstance ha
    simpa only [hx] using this
  · obtain ⟨⟨b, v⟩, rfl⟩ := nerveEquiv.symm.surjective z
    exact (hv b v).trans (ComposableArrows.ext₀ rfl)

/-- A map to the nerve of a preorder is given by a function of vertices that grows along edges. -/
def ofVertices {Z : SSet.{0}} {P : Type} [Preorder P] (f : Z _⦋0⦌ → P)
    (hf : ∀ e : Z _⦋1⦌, f (Z.δ 1 e) ≤ f (Z.δ 0 e)) : Z ⟶ nerve P where
  app d := ↾fun z => (show ComposableArrows P d.unop.len from Monotone.functor
    (f := fun i : Fin (d.unop.len + 1) => f (Z.map (SimplexCategory.const ⦋0⦌ d.unop i).op z))
    fun i j h => by
      have h' := hf (Z.map (SimplexCategory.mkOfLe i j h).op z)
      refine le_of_eq_of_le (congrArg f ?_) (h'.trans_eq (congrArg f ?_))
      · refine Eq.trans ?_ (Functor.map_comp_apply Z (SimplexCategory.mkOfLe i j h).op
          (SimplexCategory.δ (1 : Fin 2)).op z)
        refine congrArg (fun θ : ⦋0⦌ ⟶ d.unop => Z.map θ.op z) (SimplexCategory.Hom.ext _ _ ?_)
        ext k
        obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl
      · refine (Functor.map_comp_apply Z (SimplexCategory.mkOfLe i j h).op
          (SimplexCategory.δ (0 : Fin 2)).op z).symm.trans ?_
        refine congrArg (fun θ : ⦋0⦌ ⟶ d.unop => Z.map θ.op z) (SimplexCategory.Hom.ext _ _ ?_)
        ext k
        obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl)
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun z =>
    CategoryTheory.Functor.ext (D := P) (fun i => congrArg f
      (Functor.map_comp_apply Z θ (SimplexCategory.const ⦋0⦌ d'.unop i).op z).symm)
      fun _ _ _ => Subsingleton.elim _ _

/-- The map has the given values. -/
theorem ofVertices_app {Z : SSet.{0}} {P : Type} [Preorder P] (f : Z _⦋0⦌ → P)
    (hf : ∀ e : Z _⦋1⦌, f (Z.δ 1 e) ≤ f (Z.δ 0 e)) (z : Z _⦋0⦌) :
    (ofVertices f hf).app (op ⦋0⦌) z = nerveEquiv.symm (f z) := by
  refine nerveEquiv.injective (congrArg f ?_)
  refine (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => Z.map θ.op z) (Subsingleton.elim _ (𝟙 _))).trans ?_
  exact Functor.map_id_apply Z _ z

variable (G X) in
/-- The infinity-category of colimit-preserving linear endofunctors. -/
abbrev linearEndofunctors : ((ihom (Total G X)).obj (Total G X)).Subcomplex :=
  cocontinuousLinearFunctors.{0} (orderedBarProj G) (proj G X) (proj G X)

/-- The linear endofunctors lie over the monoid. -/
theorem uncurry_ι_comp_proj : uncurry (linearEndofunctors G X).ι ≫ proj G X =
    fst (Total G X) (linearEndofunctors G X : SSet.{0}) ≫ proj G X := by
  have h : (linearEndofunctors G X).ι ≫ (ihom (Total G X)).map (proj G X) =
      curry (fst (Total G X) (linearEndofunctors G X : SSet.{0}) ≫ proj G X) := by
    have hle : linearEndofunctors G X ≤ fibre ((ihom _).map (proj G X))
        (homVertexEquiv _ _ (proj G X)) := inf_le_left.trans inf_le_left
    rw [← Subcomplex.homOfLE_ι hle, Category.assoc, fibre_ι_comp, comp_const]
    apply SSet.hom_ext
    intro ⟨⟨k⟩⟩
    rfl
  rw [← MonoidalClosed.uncurry_natural_right, h, MonoidalClosed.uncurry_curry]

/-- The value of a linear endofunctor. -/
theorem uncurry_ι_app (v : (linearEndofunctors G X : SSet.{0}) _⦋0⦌) (z : (Total G X) _⦋0⦌) :
    (uncurry (linearEndofunctors G X).ι).app (op ⦋0⦌) (z, v) =
      ((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) z := by
  have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry (linearEndofunctors G X).ι v
  refine Eq.trans ?_ (congrArg (fun φ : Total G X ⟶ Total G X => φ.app (op ⦋0⦌) z) h).symm
  exact congrArg (fun w => (uncurry (linearEndofunctors G X).ι).app (op ⦋0⦌) (z, w))
    (SSet.const_app_vertex v z).symm

/-- The endomorphism of an object of the linear endofunctors. -/
theorem exists_endomorphism (v : (linearEndofunctors G X : SSet.{0}) _⦋0⦌) :
    ∃ f : Endomorphism G X, (homVertexEquiv _ _).symm v.1 = nerveMap (toFunctor f) :=
  exists_eq_toFunctor (by rw [Equiv.apply_symm_apply]; exact v.2)

/-- A transformation of linear endofunctors is an inequality. -/
theorem le_of_edge (e : (linearEndofunctors G X : SSet.{0}) _⦋1⦌) {f f' : Endomorphism G X}
    (hf : (homVertexEquiv _ _).symm ((linearEndofunctors G X : SSet.{0}).δ 1 e).1 =
      nerveMap (toFunctor f))
    (hf' : (homVertexEquiv _ _).symm ((linearEndofunctors G X : SSet.{0}).δ 0 e).1 =
      nerveMap (toFunctor f')) : f ≤ f' := by
  intro x
  let z : (Total G X) _⦋0⦌ := nerveEquiv.symm
    (⟨level.{0} 0, ((fun i => i.elim0, x) : (Fin 0 → G) × X)⟩ : OrderedElements (actFunctor G X))
  have hv (v : (linearEndofunctors G X : SSet.{0}) _⦋0⦌) {f : Endomorphism G X}
      (hf : (homVertexEquiv _ _).symm v.1 = nerveMap (toFunctor f)) :
      (lift (SSet.const z) (𝟙 _) ≫ uncurry (linearEndofunctors G X).ι).app (op ⦋0⦌) v =
        (nerveEquiv.symm (⟨level.{0} 0, ((fun i => i.elim0, f.1 x) : (Fin 0 → G) × X)⟩ :
          OrderedElements (actFunctor G X)) : (Total G X) _⦋0⦌) := by
    refine (congrArg (fun w => (uncurry (linearEndofunctors G X).ι).app (op ⦋0⦌) (w, v))
      (SSet.const_app_vertex z v)).trans ((uncurry_ι_app v z).trans ?_)
    rw [hf]
    exact ComposableArrows.ext₀ rfl
  have := OrderedElements.val_le_of_edge (actFunctor G X)
    (lift (SSet.const z) (𝟙 _) ≫ uncurry (linearEndofunctors G X).ι) (b := level.{0} 0) ?_
    (Edge.mk' e) (hv _ hf) (hv _ hf')
  · exact this.2
  · have h := congrArg (lift (SSet.const z) (𝟙 _) ≫ · ≫ orderedBarProj G)
      (uncurry_ι_comp_proj (G := G) (X := X))
    refine (Category.assoc _ _ _).trans (h.trans ?_)
    rw [Category.assoc, lift_fst_assoc, const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- An endomorphism is determined by its functor. -/
theorem nerveMap_toFunctor_injective {f f' : Endomorphism G X}
    (h : nerveMap (toFunctor f) = nerveMap (toFunctor f')) : f = f' := by
  refine Subtype.ext (funext fun x => ?_)
  have h' := congrArg (fun φ : Total G X ⟶ Total G X => nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm
    (⟨level.{0} 0, ((fun i => i.elim0, x) : (Fin 0 → G) × X)⟩ :
      OrderedElements (actFunctor G X))))) h
  exact congrArg Prod.snd (OrderedElements.val_injective (actFunctor G X) (b := level.{0} 0)
    (a := ((fun i => i.elim0, f.1 x) : (Fin 0 → G) × X))
    (a' := ((fun i => i.elim0, f'.1 x) : (Fin 0 → G) × X)) h')

/-- The functors of the endomorphisms are linear and preserve colimits. -/
theorem range_toFunctors_le : Subcomplex.range (toFunctors G X) ≤ linearEndofunctors G X := by
  have h (v : (nerve (Endomorphism G X)) _⦋0⦌) :
      (toFunctors G X).app (op ⦋0⦌) v ∈ (linearEndofunctors G X).obj (op ⦋0⦌) := by
    obtain ⟨f, rfl⟩ := nerveEquiv.symm.surjective v
    exact (toFunctors_app f).symm ▸ mem_toFunctor f
  refine le_inf (le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun v => ?_))
    (range_le_fullSubcomplex _ fun v => ?_)
  · rw [toFunctors, ← MonoidalClosed.curry_natural_right]
    apply SSet.hom_ext
    intro ⟨⟨k⟩⟩
    rfl
  · exact (vertex_mem_fullSubcomplex_iff _).1 (h v).1.2
  · exact (vertex_mem_fullSubcomplex_iff _).1 (h v).2

/-- **The colimit-preserving linear endofunctors of an ordered action** are the maps that preserve
least upper bounds and commute with the action. -/
theorem isIso_lift :
    IsIso (Subcomplex.lift (toFunctors G X) range_toFunctors_le) := by
  choose val hval using exists_endomorphism (G := G) (X := X)
  have hle (e : (linearEndofunctors G X : SSet.{0}) _⦋1⦌) :
      val ((linearEndofunctors G X : SSet.{0}).δ 1 e) ≤
        val ((linearEndofunctors G X : SSet.{0}).δ 0 e) := le_of_edge e (hval _) (hval _)
  refine ⟨ofVertices val hle, ?_, ?_⟩
  · refine nerve_hom_ext_of_isThin fun v => ?_
    obtain ⟨f, rfl⟩ := nerveEquiv.symm.surjective v
    refine (ofVertices_app val hle _).trans (congrArg nerveEquiv.symm
      (nerveMap_toFunctor_injective ((hval _).symm.trans ?_)))
    exact (Equiv.symm_apply_eq _).2 (toFunctors_app f)
  · rw [← cancel_mono (linearEndofunctors G X).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    refine MonoidalClosed.uncurry_injective (OrderedElements.nerve_hom_ext _ ?_ fun ⟨z, v⟩ => ?_)
    · rw [MonoidalClosed.uncurry_natural_left, toFunctors, MonoidalClosed.uncurry_curry]
      exact (congrArg (· ≫ orderedBarProj G) (uncurry_ι_comp_proj (G := G) (X := X))).symm
    · rw [MonoidalClosed.uncurry_natural_left, toFunctors, MonoidalClosed.uncurry_curry]
      refine Eq.trans ?_ ((uncurry_ι_app v z).trans (congrArg (fun φ => φ.app _ z) (hval v))).symm
      refine (congrArg (fun w => ((nerveProdIso _ _).inv ≫ nerveMap (applyFunctor G X)).app (op ⦋0⦌)
        (z, w)) (ofVertices_app val hle v)).trans ?_
      exact ComposableArrows.ext₀ rfl

/-- An edge between elements of `X` is an inequality. -/
theorem le_of_edge_total {y z : (Total G X) _⦋0⦌} (e : Edge y z) {a b : X}
    (hy : y = nerveEquiv.symm (⟨level.{0} 0, (fun i => i.elim0, a)⟩ :
      OrderedElements (actFunctor G X)))
    (hz : z = nerveEquiv.symm (⟨level.{0} 0, (fun i => i.elim0, b)⟩ :
      OrderedElements (actFunctor G X))) : a ≤ b := by
  subst hy hz
  obtain ⟨k, h⟩ := nerve.homEquiv e
  obtain rfl : k = lastVertex (level.{0} 0) :=
    Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _)
  exact (congrArg Prod.snd (map_lastVertex (level.{0} 0)
    ((fun i => i.elim0, a) : (Fin 0 → G) × X))).ge.trans h.2

/-- **Only equalities are invertible** transformations of endomorphisms. -/
theorem le_of_isInvertibleEdge {f f' : Endomorphism G X} (h : f ≤ f') (hi : IsInvertibleEdge
    (Edge.mk' ((toFunctors G X).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE h))))) :
    f' ≤ f := fun x =>
  let ⟨e, _⟩ := hi.map (lift (SSet.const (nerveEquiv.symm (⟨level.{0} 0, (fun i => i.elim0, x)⟩ :
    OrderedElements (actFunctor G X)))) (𝟙 _) ≫ uncurry (𝟙 _))
  le_of_edge_total e (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

section
variable {B : Type} [Category.{0} B] {F : B ⥤ PartOrd.{0}} {K : SSet.{0}}
  {f g : K ⟶ nerve (OrderedElements F)}

/-- Along a transformation over the base the elements grow. -/
theorem le_of_areNaturallyEquivalentOver
    (h : AreNaturallyEquivalentOver (nerveMap (OrderedElements.π F)) f g) {k : K _⦋0⦌} {b : B}
    {a a' : F.obj b} (hf : f.app _ k = nerveEquiv.symm (⟨b, a⟩ : OrderedElements F))
    (hg : g.app _ k = nerveEquiv.symm (⟨b, a'⟩ : OrderedElements F)) : a ≤ a' := by
  obtain ⟨-, H, rfl, rfl, -, hk⟩ := h
  obtain ⟨e, he, -⟩ := hk k
  have hs : ((ι₀ ≫ H) ≫ nerveMap (OrderedElements.π F)).app (op ⦋0⦌) k = nerveEquiv.symm b :=
    (congrArg ((nerveMap (OrderedElements.π F)).app (op ⦋0⦌)) hf).trans (ComposableArrows.ext₀ rfl)
  refine OrderedElements.val_le_of_edge F (Subcomplex.ι _) (b := b)
    ((fibre_ι_comp _ _).trans (congrArg SSet.const hs)) (Edge.mk' e) ?_ ?_
  · exact (congrArg ((nerve (OrderedElements F)).δ 1) he).trans ((δ_one_component H k).trans hf)
  · exact (congrArg ((nerve (OrderedElements F)).δ 0) he).trans ((δ_zero_component H k).trans hg)

/-- Maps that are equivalent over the base are equal. -/
theorem eq_of_areNaturallyEquivalentOver
    (h : AreNaturallyEquivalentOver (nerveMap (OrderedElements.π F)) f g) : f = g := by
  have hq : f ≫ nerveMap (OrderedElements.π F) = g ≫ nerveMap (OrderedElements.π F) := by
    obtain ⟨-, H, rfl, rfl, hq, -⟩ := h
    rw [Category.assoc, Category.assoc, hq]
    simp
  refine OrderedElements.nerve_hom_ext F hq fun k => ?_
  obtain ⟨⟨b, a⟩, ha⟩ := nerveEquiv.symm.surjective (f.app _ k)
  obtain ⟨⟨b', a'⟩, ha'⟩ := nerveEquiv.symm.surjective (g.app _ k)
  obtain rfl : b = b' := by
    have h' := congrArg (fun φ : K ⟶ nerve B => nerveEquiv (φ.app (op ⦋0⦌) k)) hq
    exact (congrArg
      (fun v => nerveEquiv ((nerveMap (OrderedElements.π F)).app (op ⦋0⦌) v)) ha).trans
      (h'.trans (congrArg (fun v => nerveEquiv ((nerveMap (OrderedElements.π F)).app (op ⦋0⦌) v))
        ha').symm)
  obtain rfl : a = a' := le_antisymm (le_of_areNaturallyEquivalentOver h ha.symm ha'.symm)
    (le_of_areNaturallyEquivalentOver (CatTransfer.areNaturallyEquivalentOver_symm
      (OrderedElements.isCoCartesianFibration_nerveMap_π F) h) ha'.symm ha.symm)
  exact ha.symm.trans ha'
end


/-- An equivalence over the base of ordered elements is a natural bijection. -/
theorem exists_naturalEquiv {B : Type} [Category.{0} B] {F F' : B ⥤ PartOrd.{0}}
    {φ : nerve (OrderedElements F) ⟶ nerve (OrderedElements F')}
    (h : IsEquivalenceOver (nerveMap (OrderedElements.π F)) (nerveMap (OrderedElements.π F')) φ) :
    ∃ t : ∀ b, F.obj b ≃ F'.obj b,
      (∀ b x, φ.app (op ⦋0⦌) (nerveEquiv.symm (⟨b, x⟩ : OrderedElements F)) =
        (nerveEquiv.symm (⟨b, t b x⟩ : OrderedElements F') : (nerve _) _⦋0⦌)) ∧
      ∀ {b b' : B} (f : b ⟶ b') x, t b' (F.map f x) = F'.map f (t b x) := by
  obtain ⟨hφ, hc, ψ, hψ, hc', h₁, h₂⟩ := CatTransfer.exists_inverse_preserving
    (OrderedElements.isCoCartesianFibration_nerveMap_π F)
    (OrderedElements.isCoCartesianFibration_nerveMap_π F') h
  obtain ⟨t, ht, hn⟩ := exists_natural hφ hc
  obtain ⟨t', ht', -⟩ := exists_natural hψ hc'
  have e₁ := (eq_of_areNaturallyEquivalentOver h₁).symm
  have e₂ := eq_of_areNaturallyEquivalentOver h₂
  refine ⟨fun b => ⟨t b, t' b, fun x => ?_, fun x => ?_⟩, ht, hn⟩
  · have := congrArg (fun χ => χ.app (op ⦋0⦌) (nerveEquiv.symm (⟨b, x⟩ : OrderedElements F))) e₁
    refine OrderedElements.val_injective F (nerveEquiv.symm.injective (Eq.trans ?_ this))
    exact ((congrArg (ψ.app (op ⦋0⦌)) (ht b x)).trans (ht' b _)).symm
  · have := congrArg (fun χ => χ.app (op ⦋0⦌) (nerveEquiv.symm (⟨b, x⟩ : OrderedElements F'))) e₂
    refine OrderedElements.val_injective F' (nerveEquiv.symm.injective (Eq.trans ?_ this))
    exact ((congrArg (φ.app (op ⦋0⦌)) (ht' b x)).trans (ht b _)).symm

/-- **Equivalent ordered actions are isomorphic.** -/
theorem exists_equiv {G' X' : Type} [Monoid G'] [PartialOrder G'] [MulLeftMono G'] [MulRightMono G']
    [PartialOrder X'] [MulAction G' X'] [IsOrderedSMul G' X'] {m : Total G X ⟶ Total G' X'}
    {t : nerve (OrderedElements (orderedBarFunctor G)) ⟶
      nerve (OrderedElements (orderedBarFunctor G'))}
    (hm : IsEquivalenceOver (proj G X ≫ orderedBarProj G) (proj G' X' ≫ orderedBarProj G') m)
    (ht : IsEquivalenceOver (orderedBarProj G) (orderedBarProj G') t)
    (hmt : AreNaturallyEquivalentOver (orderedBarProj G') (m ≫ proj G' X') (proj G X ≫ t)) :
    ∃ (τ : G ≃ G') (μ : X ≃ X'), ∀ g x, μ (g • x) = τ g • μ x := by
  have hs := eq_of_areNaturallyEquivalentOver hmt
  obtain ⟨μ, hμ, hμn⟩ := exists_naturalEquiv hm
  obtain ⟨τ, hτ, -⟩ := exists_naturalEquiv ht
  have h₁ (b : (DeltaN.{0} 1)ᵒᵖ) (v : (actFunctor G X).obj b) : (μ b v).1 = τ b v.1 := by
    refine OrderedElements.val_injective (orderedBarFunctor G') (b := b)
      (nerveEquiv.symm.injective ?_)
    have h := congrArg (fun ψ : Total G X ⟶ nerve (OrderedElements (orderedBarFunctor G')) =>
      ψ.app (op ⦋0⦌) (nerveEquiv.symm (⟨b, v⟩ : OrderedElements (actFunctor G X)))) hs
    refine Eq.trans ?_ (h.trans ((congrArg (t.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans
      (hτ b v.1)))
    exact (ComposableArrows.ext₀ rfl).trans (congrArg ((proj G' X').app (op ⦋0⦌)) (hμ b v)).symm
  have h₂ (b : (DeltaN.{0} 1)ᵒᵖ) (v : (actFunctor G X).obj b) :
      (μ b v).2 = (μ (level.{0} 0) (fun i => i.elim0, v.2)).2 := by
    have h := congrArg Prod.snd ((hμn (lastVertex b) v).trans (map_lastVertex b (μ b v)))
    rw [map_lastVertex] at h
    exact h.symm
  let e₀ (Z W : Type) : (Fin 0 → Z) × W ≃ W := Equiv.uniqueProd W (Fin 0 → Z)
  refine ⟨(Equiv.funUnique (Fin 1) G).symm.trans ((τ (level.{0} 1)).trans
    (Equiv.funUnique (Fin 1) G')), (e₀ G X).symm.trans ((μ (level.{0} 0)).trans (e₀ G' X')),
    fun g x => ?_⟩
  have h := hμn (endHom.{0} 1) ((fun _ => g, x) : (Fin 1 → G) × X)
  have hc (w : Fin 1 → G') : w = fun _ => w 0 := funext fun i => congrArg w (Subsingleton.elim _ _)
  rw [map_endHom, show μ (level.{0} 1) ((fun _ => g, x) : (Fin 1 → G) × X) =
    ((fun _ => τ (level.{0} 1) (fun _ => g) 0, (μ (level.{0} 0) (fun i => i.elim0, x)).2) :
      (Fin 1 → G') × X') from Prod.ext ((h₁ (level.{0} 1) _).trans (hc _)) (h₂ (level.{0} 1) _),
    map_endHom] at h
  have hx (y : X) : (e₀ G X).symm y = (fun i => i.elim0, y) :=
    Prod.ext (funext fun i => i.elim0) rfl
  exact (congrArg (fun v => (μ (level.{0} 0) v).2) (hx _)).trans ((congrArg Prod.snd h).trans
    (congrArg (fun v => τ (level.{0} 1) (fun _ => g) 0 • (μ (level.{0} 0) v).2) (hx x).symm))

end FurtherNotions.OrderedEndofunctors
