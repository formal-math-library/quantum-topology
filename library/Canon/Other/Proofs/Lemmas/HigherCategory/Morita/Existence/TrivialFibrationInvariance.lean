import Canon.Other.Proofs.HigherCategory.Morita.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.BarIndex
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeIso
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Composite algebras along a levelwise trivial fibration of diagrams

Algebras, composite algebras and families of them are preserved and reflected by a map of diagrams
which is a trivial fibration at every object, and the map of spaces of composite algebras it
induces is a trivial fibration at every index.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {n : ℕ}

/-- The value of a section at a degenerate simplex is the degeneracy of its value, after pushing
forward. -/
theorem NerveSection.map_app_degenerate {I : Type} [SmallCategory I] {X : SSet.{0}}
    {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}} (s : NerveSection p F) {m : SimplexCategoryᵒᵖ}
    (g : op ⦋0⦌ ⟶ m) (x : X _⦋0⦌) {z : X.obj m} (hz : z = X.map g x) {c : I}
    (a : (NerveSection.chain p z).right ⟶ c) (b : (NerveSection.chain p x).right ⟶ c)
    (ha : a = eqToHom (congrArg (fun y ↦ (NerveSection.chain p y).right) hz) ≫
      NerveSection.lastHom p g x ≫ b) :
    (F.map a).app m (s.app z) = (F.obj c).map g ((F.map b).app _ (s.app x)) := by
  subst hz ha
  rw [eqToHom_refl, Category.id_comp, ← NatTrans.naturality_apply (F.map b) g, ← s.compat g x]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) m) _

open MultiSimplex in
/-- The bar construction ends in a constant map. -/
theorem exists_ι₁_barMap {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}
    (s : NerveSection (nerveMap (Over.forget k).op) F) (φ : one n ⟶ k) :
    ∃ x, SSet.ι₁ ≫ barMap s φ = SSet.const x := by
  refine ⟨(F.map ((endsTransform k).app (op ⟨Over.mk φ⟩))).app _
    (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (op (Over.mk φ)))), ?_⟩
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ⟩ ↦ ?_
  refine s.map_app_degenerate (SimplexCategory.const m.unop ⦋0⦌ 0).op
    (ComposableArrows.mk₀ (op (Over.mk φ)))
    (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦
      Quiver.Hom.unop_inj (Over.OverMorphism.ext (by simp))) _
    ((endsTransform k).app (op ⟨Over.mk φ⟩)) ?_
  simp [NerveSection.lastHom]
  rfl

variable {F G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {α : F ⟶ G}

/-- Algebras are preserved by maps and reflected by levelwise trivial fibrations. -/
theorem NerveSection.isAlgebra_push_iff {D : Type} [SmallCategory D]
    {H : D ⥤ (MultiSimplex n)ᵒᵖ} (s : NerveSection (nerveMap H) F)
    (hα : ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp (α.app c))
    (W : MorphismProperty (MultiSimplex n)ᵒᵖ) :
    (s.push α).PreservesCocartesian W ↔ s.PreservesCocartesian W := by
  constructor
  · exact fun h e he hW ↦ SSet.isEquivalenceEdge_of_rlp (hα _) (SSet.isEquivalenceEdge_of_edge_eq
      (e := SSet.Edge.mk' ((s.push α).app (m := op ⦋1⦌) e)) rfl (h e he hW))
  · exact fun h e he hW ↦ SSet.isEquivalenceEdge_mk'_app (h e he hW) _

/-- Constant maps on the bar index agree only at equal points. -/
theorem const_barIndex_injective {k : MultiSimplex n} {φ : MultiSimplex.one n ⟶ k}
    {Z : SSet.{u}} {z z' : Z _⦋0⦌}
    (e : (SSet.const z : SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex.BarIndex φ)ᵒᵖ) ⟶ Z) =
      SSet.const z') : z = z' := by
  simpa using ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌))
    ⟨ComposableArrows.mk₀ (op (MultiSimplex.thickIndex φ))⟩

/-- A section is composite when the bar construction at every map from a unit cell is a colimit
cylinder at the point at which it ends. -/
theorem isCompositeAlgebra_iff_cylinder {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}
    (s : NerveSection (nerveMap (Over.forget k).op) F) :
    IsCompositeAlgebra s ↔ ∀ φ x, SSet.ι₁ ≫ barMap s φ = SSet.const x →
      SSet.IsColimitCylinder (barMap s φ) x := by
  refine forall_congr' fun φ ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x', H, hH, hη⟩ x hx
    have e : SSet.const x' = SSet.const x :=
      (H.h₁.symm.trans (congrArg (SSet.ι₁ ≫ ·) hH)).trans hx
    obtain rfl := const_barIndex_injective e
    exact ⟨_, H, hH, hη⟩
  · obtain ⟨x, hx⟩ := exists_ι₁_barMap s φ
    exact ⟨x, (h x hx).exists_homotopy⟩

/-- At every map from a unit cell the bar construction of an image is a colimit cylinder exactly
when that of the section is, if the map of values preserves and reflects colimit cocones. -/
theorem isColimitCylinder_barMap_push_iff {k : MultiSimplex n}
    (s : NerveSection (nerveMap (Over.forget k).op) F) {φ : MultiSimplex.one n ⟶ k}
    {x : (F.obj (op (MultiSimplex.one n))) _⦋0⦌} (hx : SSet.ι₁ ≫ barMap s φ = SSet.const x)
    (hα : ∀ η : (SSet.coconeSpace_o (SSet.ι₀ ≫ barMap s φ)) _⦋0⦌,
      SSet.IsColimitCocone_o ((SSet.coconeSpace_o.map _ (α.app _)).app _ η) ↔
        SSet.IsColimitCocone_o η) :
    SSet.IsColimitCylinder (barMap (s.push α) φ)
        ((α.app (op (MultiSimplex.one n))).app _ x) ↔
      SSet.IsColimitCylinder (barMap s φ) x := by
  let H : SSet.Homotopy (SSet.ι₀ ≫ barMap s φ) (SSet.const x) :=
    { h := barMap s φ
      rel := by ext _ ⟨⟨_, hh⟩, _⟩; exact hh.elim
      h₀ := rfl
      h₁ := hx }
  rw [barMap_push]
  exact (SSet.isColimitCylinder_comp_iff H _).trans
    ((hα _).trans (SSet.isColimitCylinder_iff H).symm)

/-- Composite algebras are preserved and reflected by levelwise trivial fibrations. -/
theorem isCompositeAlgebra_push_iff {k : MultiSimplex n}
    (s : NerveSection (nerveMap (Over.forget k).op) F)
    (hα : ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp (α.app c)) :
    IsCompositeAlgebra (s.push α) ↔ IsCompositeAlgebra s := by
  rw [isCompositeAlgebra_iff_cylinder, isCompositeAlgebra_iff_cylinder]
  refine forall_congr' fun φ ↦ ?_
  obtain ⟨x, hx⟩ := exists_ι₁_barMap s φ
  have hα' := isColimitCylinder_barMap_push_iff (α := α) s hx
    (SSet.isColimitCocone_map_iff_of_rlp _ (hα _))
  have hx' : SSet.ι₁ ≫ barMap (s.push α) φ = SSet.const ((α.app _).app _ x) := by
    rw [barMap_push, reassoc_of% hx, SSet.const_comp]
  constructor
  · intro h y hy
    obtain rfl := const_barIndex_injective (hy.symm.trans hx)
    exact hα'.1 (h _ hx')
  · intro h y hy
    obtain rfl := const_barIndex_injective (hy.symm.trans hx')
    exact hα'.2 (h _ hx)

variable {J : Type} [SmallCategory J] {P Q : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {β : P ⟶ Q}

/-- Transport commutes with a map of parametrised diagrams. -/
theorem NerveSection.transport_push {j j' : J} {v v' : MultiSimplex (n + 1)}
    {q q' : SimplexCategory} (s : NerveSection (moritaProjection v q) (P.obj j)) (f : j ⟶ j')
    (g : v' ⟶ v) (h : q' ⟶ q) :
    (s.push (β.app j)).transport (Q.map f) g h =
      (s.transport (P.map f) g h).push (β.app j') := by
  refine NerveSection.ext (funext fun {m} ↦ funext fun x ↦ ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (β.naturality f) _) m)
    _).symm

/-- Families of composite algebras are preserved and reflected by levelwise trivial
fibrations. -/
theorem isMoritaFamily_push_iff
    (hβ : ∀ j c, (MorphismProperty.monomorphisms SSet.{u}).rlp ((β.app j).app c)) {j : J}
    {v : MultiSimplex (n + 1)} {q : SimplexCategory}
    (s : NerveSection (moritaProjection v q) (P.obj j)) :
    IsMoritaFamily Q (s.push (β.app j)) ↔ IsMoritaFamily P s := by
  refine and_congr (forall₂_congr fun i r ↦ ?_) (and_congr (forall₃_congr fun e _ _ ↦ ?_) ?_)
  · exact (s.atVertex i r).isAlgebra_push_iff (hβ j) _
  · exact ⟨fun h ↦ SSet.isEquivalenceEdge_of_rlp (hβ j _) (SSet.isEquivalenceEdge_of_edge_eq
      (e := SSet.Edge.mk' ((s.push (β.app j)).app (m := op ⦋1⦌) e)) rfl h),
      fun h ↦ SSet.isEquivalenceEdge_mk'_app h _⟩
  · have key : ∀ (j' : J) (f : j ⟶ j') (v' : MultiSimplex (n + 1)) (g : v' ⟶ v) i r,
        IsCompositeAlgebra (((s.push (β.app j)).transport (Q.map f) g (𝟙 q)).atVertex i r) ↔
          IsCompositeAlgebra ((s.transport (P.map f) g (𝟙 q)).atVertex i r) :=
      fun j' f v' g i r ↦ by
      rw [NerveSection.transport_push]
      exact isCompositeAlgebra_push_iff ((s.transport (P.map f) g (𝟙 q)).atVertex i r) (hβ j')
    exact ⟨fun h j' f v' g i r ↦ (key j' f v' g i r).1 (h f g i r),
      fun h j' f v' g i r ↦ (key j' f v' g i r).2 (h f g i r)⟩

/-- The map of spaces of composite algebras induced by a map of diagrams which carries families
of composite algebras to such families. -/
def moritaSpaceMap (β : P ⟶ Q)
    (h : ∀ ⦃j : J⦄ ⦃v : MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
      (s : NerveSection (moritaProjection v q) (P.obj j)), IsMoritaFamily P s →
        IsMoritaFamily Q (s.push (β.app j))) :
    moritaSpace P ⟶ moritaSpace Q where
  app a := { app := fun _ ↦ ↾fun s ↦ ⟨s.1.push (β.app a.1), h s.1 s.2⟩
             naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
               Subtype.ext (NerveSection.transport_push s.1 _ _ _).symm }
  naturality _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (NerveSection.transport_push s.1 _ _ _).symm)

/-- Reindexing a family in the simplices only reindexes the last parameter. -/
theorem NerveSection.app_transport_id {K : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {j : J}
    {v : MultiSimplex (n + 1)} {q q' : SimplexCategory}
    (s : NerveSection (moritaProjection v q) (K.obj j)) (h : q' ⟶ q) {m : SimplexCategoryᵒᵖ}
    (x : (moritaDomain v q').obj m) :
    (s.transport (K.map (𝟙 j)) (𝟙 v) h).app x =
      s.app (m := m)
        ((x.1, (x.2.1, (SSet.stdSimplex.map h).app m x.2.2)) : (moritaDomain v q).obj m) := by
  show ((K.map (𝟙 j)).app _).app m _ = _
  rw [CategoryTheory.Functor.map_id]
  refine eq_of_heq (NerveSection.app_heq s (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · show x.1 ⋙ (Over.map (𝟙 _)).op = x.1
    rw [Over.mapId_eq]
    rfl
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.stdSimplex.map_id (v (Fin.last n))) m) x.2.1

/-- A levelwise trivial fibration of diagrams gives a trivial fibration of spaces of composite
algebras at every index. -/
theorem rlp_moritaSpaceMap
    (hβ : ∀ j c, (MorphismProperty.monomorphisms SSet.{u}).rlp ((β.app j).app c))
    (a : J × (MultiSimplex (n + 1))ᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((moritaSpaceMap β fun _ _ _ s hs ↦ (isMoritaFamily_push_iff hβ s).2 hs).app a) := by
  obtain ⟨j, ⟨v⟩⟩ := a
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {f t} sq ↦ ?_⟩
  let A : NerveSection (moritaProjection v ⦋m⦌) (Q.obj j) := (SSet.yonedaEquiv t).1
  let B : SSet.{0} := (∂Δ[m] : SSet.{0})
  let lift' {l : SimplexCategoryᵒᵖ} (w : B.obj l) : (∂Δ[m] : SSet.{u}).obj l :=
    ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv w.1), w.2⟩
  have hfw : ∀ {l} (w : (∂Δ[m] : SSet.{u}).obj l),
      (f.app l w).1.push (β.app j) =
        A.transport (Q.map (𝟙 j)) (𝟙 v) (SSet.stdSimplex.objEquiv w.1) := fun {l} w ↦ by
    refine (congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w l) w)).trans ?_
    show (t.app l w.1).1 = _
    obtain ⟨g, hg⟩ := SSet.stdSimplex.objEquiv.symm.surjective w.1
    rw [← hg, Equiv.apply_symm_apply]
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply t]
    exact congrArg Subtype.val (SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv t) g)
  let top (l : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.obj l.unop : SSet.{0}).obj l :=
    SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)
  let S : (moritaDomain v ⦋m⦌).Subcomplex :=
    (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).preimage (snd _ _ ≫ snd _ _)
  let D₀ : SSet.{0} := S
  let atTop {l : SimplexCategoryᵒᵖ} (x : D₀.obj l) : (moritaDomain v l.unop).obj l :=
    (x.1.1, (x.1.2.1, top l))
  let param {l : SimplexCategoryᵒᵖ} (x : D₀.obj l) : B.obj l := ⟨x.1.2.2, x.2⟩
  let s₀ : NerveSection (S.ι ≫ moritaProjection v ⦋m⦌) (P.obj j) :=
    { app := fun {l} x ↦ (f.app l (lift' (param x))).1.app (m := l) (atTop x)
      compat := fun {l l'} g x ↦ by
        have e : (f.app l' (lift' (B.map g (param x)))).1 =
            (f.app l (lift' (param x))).1.transport (P.map (𝟙 j)) (𝟙 v) g.unop :=
          congrArg Subtype.val (NatTrans.naturality_apply f g (lift' (param x)))
        refine (congrArg (((P.obj j).map _).app l') ((congrArg
          (fun r : NerveSection (moritaProjection v l'.unop) (P.obj j) ↦
            r.app (m := l') (atTop (D₀.map g x))) e).trans
              (NerveSection.app_transport_id _ _ _))).trans ?_
        refine Eq.trans ?_ ((f.app l (lift' (param x))).1.compat g (atTop x))
        refine congrArg _ (eq_of_heq (NerveSection.app_heq (f.app l (lift' (param x))).1
          (Prod.ext rfl (Prod.ext rfl ?_))))
        exact SSet.stdSimplex.objEquiv.injective ((Category.id_comp g.unop).trans
          (Category.comp_id g.unop).symm) }
  have hs₀ : ∀ {l : SimplexCategoryᵒᵖ} (x : D₀.obj l),
      ((β.app j).app _).app l (s₀.app x) = A.app x.1 := fun {l} x ↦
      (congrArg (fun r : NerveSection (moritaProjection v l.unop) (Q.obj j) ↦
        r.app (m := l) (atTop x)) (hfw (lift' (param x)))).trans
          ((NerveSection.app_transport_id (K := Q) A _ (atTop x)).trans
            (eq_of_heq (NerveSection.app_heq A (Prod.ext rfl (Prod.ext rfl
              (SSet.stdSimplex.objEquiv.injective
                (Category.id_comp (SSet.stdSimplex.objEquiv x.1.2.2))))))))
  obtain ⟨L, hL, hLA'⟩ := NerveSection.exists_lift_of_rlp (β.app j) (hβ j) s₀ A hs₀
  have hLA : L.push (β.app j) = A := NerveSection.ext (funext fun {l} ↦ funext fun x ↦ hLA' x)
  have hLf : IsMoritaFamily P L :=
    (isMoritaFamily_push_iff hβ L).1 (hLA.symm ▸ (SSet.yonedaEquiv t).2)
  let e : ((moritaSpace P).obj (j, op v)) _⦋m⦌ := ⟨L, hLf⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm e, ?_, ?_⟩⟩⟩
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    show (SSet.yonedaEquiv.symm e).app l w.1 = _
    rw [← Equiv.symm_apply_apply SSet.stdSimplex.objEquiv w.1,
      SSet.yonedaEquiv_symm_app_objEquiv_symm]
    refine Subtype.ext (NerveSection.ext (funext fun {l'} ↦ funext fun x ↦ ?_))
    refine (NerveSection.app_transport_id (K := P) L _ x).trans ?_
    let g : l ⟶ l' := (SSet.stdSimplex.objEquiv x.2.2).op
    let w' : B.obj l' := ⟨SSet.stdSimplex.objEquiv.symm (g.unop ≫ SSet.stdSimplex.objEquiv w.1),
      ((∂Δ[m] : SSet.{u}).map g w).2⟩
    let x' : D₀.obj l' := ⟨(x.1, (x.2.1, w'.1)), w'.2⟩
    refine (hL x').trans ?_
    refine (congrArg (fun r : NerveSection (moritaProjection v l'.unop) (P.obj j) ↦
      r.app (m := l') (atTop x'))
        (congrArg Subtype.val (NatTrans.naturality_apply f g w))).trans ?_
    refine (NerveSection.app_transport_id (K := P) (f.app l w).1 g.unop
      (atTop x')).trans ?_
    refine eq_of_heq (NerveSection.app_heq (f.app l w).1 (Prod.ext rfl (Prod.ext rfl ?_)))
    exact SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv x.2.2))
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    exact Subtype.ext hLA

end Canon
