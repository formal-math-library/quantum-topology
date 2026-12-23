import Canon.Other.Proofs.HigherCategory.Morita.Composite
import Canon.Other.Proofs.HigherCategory.Quasicategory.PointedObjects
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PathFamily

/-!
# Pointing a section by its value at an initial object

Over a category with an initial object `o` a section comes with edges from its value at `o`: it
lifts to the diagram of objects under the images of that value.

## Main definitions

* `Canon.NerveSection.alongFunctor`
* `Canon.NerveSection.pointedLift`
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I J : Type} [SmallCategory I] [SmallCategory J] {F : J ⥤ SSet.{u}}

/-- A section over the whole of a category restricts along a functor to a section of the
restricted diagram. -/
def alongFunctor (s : NerveSection (nerveMap (𝟭 J)) F) (K : I ⥤ J) :
    NerveSection (nerveMap (𝟭 I)) (K ⋙ F) where
  app c := s.app (c ⋙ K)
  compat {m m'} g c := by
    refine Eq.trans (congrArg (fun a ↦ (F.map a).app m' _) ?_) (s.compat g (c ⋙ K))
    show K.map (lastHom (nerveMap (𝟭 I)) g c) = lastHom (nerveMap (𝟭 J)) g (c ⋙ K)
    rw [lastHom, K.map_comp, eqToHom_map]
    rfl

variable {o : J} (ho : IsInitial o)

/-- The functor on a prism which is `o` at the start and a given chain at the end. -/
def initialPrism {m : SimplexCategoryᵒᵖ} (c : ComposableArrows J m.unop.len) :
    Fin 2 × Fin (m.unop.len + 1) ⥤ J :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    ({ app := fun i ↦ ho.to (c.obj i), naturality := fun _ _ _ ↦ ho.hom_ext _ _ } :
      (Functor.const _).obj o ⟶ c))

/-- The arrows of a prism to its last vertex. -/
def toPrismTop (l : ℕ) :
    𝟭 (Fin 2 × Fin (l + 1)) ⟶ (Functor.const _).obj ((1, Fin.last l) : Fin 2 × Fin (l + 1)) where
  app x := (homOfLE (Fin.le_last x.1), homOfLE (Fin.le_last x.2))
  naturality _ _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- A simplex of a standard simplex as a chain of its vertices. -/
def simplexChain (l : SimplexCategory) :
    SSet.stdSimplex.{u}.obj l ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve (Fin (l.len + 1))) where
  app _ := ↾fun a ↦ ⟨(SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv a)).toFunctor⟩
  naturality _ _ _ := rfl

/-- The edges from the value at `o` to the values of a section over one simplex. -/
noncomputable def initialCylinder (s : NerveSection (nerveMap (𝟭 J)) F) {m : SimplexCategoryᵒᵖ}
    (c : ComposableArrows J m.unop.len) :
    ((Δ[0] : SSet.{u}) ⊗ SSet.stdSimplex.obj m.unop) ⊗ Δ[1] ⟶
      F.obj ((initialPrism ho c).obj (1, Fin.last m.unop.len)) :=
  (snd _ _ ≫ simplexChain m.unop) ▷ Δ[1] ≫ nerveCylinder _ ≫
    pushforwardNerve (G := 𝟭 _) (s.alongFunctor (initialPrism ho c)) (toPrismTop _)

/-- The prism on a restricted chain is the restricted prism. -/
theorem initialPrism_comp {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (c : ComposableArrows J m.unop.len) :
    (𝟭 (Fin 2)).prod (SimplexCategory.toCat.map g.unop).toFunctor ⋙ initialPrism ho c =
      initialPrism ho ((nerve J).map g c) := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => rfl

/-- The values of the edges from the value at `o`, read off on any copy of the chain. -/
theorem initialCylinder_app (s : NerveSection (nerveMap (𝟭 J)) F) {m k : SimplexCategoryᵒᵖ}
    (c : ComposableArrows J m.unop.len)
    (z : (((Δ[0] : SSet.{u}) ⊗ SSet.stdSimplex.obj m.unop) ⊗ Δ[1]).obj k)
    (c' : ComposableArrows J k.unop.len)
    (h : Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv z.2)).toFunctor
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv z.1.2)).toFunctor ⋙
        initialPrism ho c = c')
    (a : c'.right ⟶ c.right)
    (ha : (initialPrism ho c).map ((toPrismTop m.unop.len).app
        (SSet.stdSimplex.asOrderHom z.2 (Fin.last _), SSet.stdSimplex.asOrderHom
            z.1.2 (Fin.last _))) =
      eqToHom (congrArg ComposableArrows.right h) ≫ a) :
    (initialCylinder ho s c).app k z = (F.map a).app k (s.app c') :=
  map_app_congr s h _ a ha

/-- The edges from the value at `o` are natural in the simplex. -/
theorem initialCylinder_map (s : NerveSection (nerveMap (𝟭 J)) F) {m m' : SimplexCategoryᵒᵖ}
    (g : m ⟶ m') (c : (nerve J).obj m) :
    initialCylinder ho s ((nerve J).map g c) ≫ F.map (lastHom (nerveMap (𝟭 J)) g c) =
      ((Δ[0] : SSet.{u}) ◁ SSet.stdSimplex.map g.unop) ▷ Δ[1] ≫ initialCylinder ho s c := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨w₀, w₁⟩, e⟩ ↦ ?_
  let σ : ComposableArrows (Fin 2 × Fin (m'.unop.len + 1)) k.unop.len :=
    Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv w₁)).toFunctor
  let τ : (((Δ[0] : SSet.{u}) ⊗ SSet.stdSimplex.obj m.unop) ⊗ Δ[1]).obj k :=
    ((w₀, (SSet.stdSimplex.map g.unop).app k w₁), e)
  have h : Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv τ.2)).toFunctor
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv τ.1.2)).toFunctor ⋙ initialPrism ho c =
        σ ⋙ initialPrism ho ((nerve J).map g c) := by
    rw [← initialPrism_comp ho g c]
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  let x := (toPrismTop m'.unop.len).app
    (SSet.stdSimplex.asOrderHom e (Fin.last _), SSet.stdSimplex.asOrderHom w₁ (Fin.last _))
  let c' : ComposableArrows J k.unop.len := σ ⋙ initialPrism ho ((nerve J).map g c)
  let a : c'.right ⟶ c.right :=
    (initialPrism ho ((nerve J).map g c)).map x ≫ lastHom (nerveMap (𝟭 J)) g c
  refine Eq.trans (congrArg ((F.map (lastHom (nerveMap (𝟭 J)) g c)).app k)
    (initialCylinder_app ho s ((nerve J).map g c) ((w₀, w₁), e) c' rfl
      ((initialPrism ho ((nerve J).map g c)).map x) (Category.id_comp _).symm)) ?_
  refine Eq.trans ?_ (initialCylinder_app ho s c τ c' h a ?_).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) k) _).symm
  · have hx : ∀ (b : Fin 2) (v : Fin (m'.unop.len + 1))
        (e' : (initialPrism ho c).obj (b, g.unop.toOrderHom v) =
          (initialPrism ho ((nerve J).map g c)).obj (b, v)),
        (initialPrism ho c).map ((toPrismTop m.unop.len).app (b, g.unop.toOrderHom v)) =
          eqToHom e' ≫ (initialPrism ho ((nerve J).map g c)).map
            ((toPrismTop m'.unop.len).app (b, v)) ≫ lastHom (nerveMap (𝟭 J)) g c := by
      intro b v e'
      match b with
      | 0 => exact ho.hom_ext _ _
      | 1 =>
        refine (Category.id_comp _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (Category.id_comp _).symm (Category.id_comp _).symm)
        exact (congrArg c.map (Subsingleton.elim _ _)).trans (c.map_comp _ _)
    exact hx _ _ (congrArg ComposableArrows.right h)

variable (p : (Functor.const J).obj Δ[0] ⟶ F)

/-- A section lifts to the objects under the images of its value at an initial object. -/
noncomputable def pointedLift (s : NerveSection (nerveMap (𝟭 J)) F)
    (hp : ∀ j, p.app j = SSet.yonedaEquiv.symm
      ((F.map (ho.to j)).app _ (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ o)))) :
    NerveSection (nerveMap (𝟭 J)) (SSet.pointedDiagram F p) where
  app {m} c :=
    { apex := s.app c
      hom := initialCylinder ho s c
      hom_zero := by
        refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
        obtain ⟨w₀, w₁⟩ := w
        let g : op ⦋0⦌ ⟶ k := (SimplexCategory.const k.unop ⦋0⦌ 0).op
        refine (initialCylinder_app ho s c _ ((nerve J).map g (ComposableArrows.mk₀ o))
          (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (ho.hom_ext _ _))
          (ho.to c.right) (ho.hom_ext _ _)).trans ?_
        refine Eq.trans ?_
          (congrArg (fun q : (Δ[0] : SSet.{u}) ⟶ F.obj c.right ↦ q.app k w₀) (hp c.right)).symm
        obtain ⟨θ, hθ⟩ := SSet.stdSimplex.objEquiv.symm.surjective w₀
        obtain rfl : θ = g.unop := SimplexCategory.isTerminalZero.hom_ext _ _
        rw [← hθ]
        refine Eq.trans ?_ (SSet.yonedaEquiv_symm_app_objEquiv_symm _ g.unop).symm
        refine Eq.trans ?_ (NatTrans.naturality_apply (F.map (ho.to c.right)) g _)
        refine congrArg ((F.map (ho.to c.right)).app k) (Eq.trans ?_
          (s.compat g (ComposableArrows.mk₀ o : (nerve J).obj (op ⦋0⦌))))
        refine Eq.trans ?_ (congrArg (fun a ↦ (F.map a).app k _) (ho.hom_ext (𝟙 o) _))
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) k) _).symm
      hom_one := by
        refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
        obtain ⟨w₀, w₁⟩ := w
        obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective w₁
        refine (initialCylinder_app ho s c _ ((nerve J).map θ.op c)
          (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Category.id_comp _))
          (lastHom (nerveMap (𝟭 J)) θ.op c) ?_).trans ?_
        · show 𝟙 _ ≫ c.map _ = eqToHom _ ≫ eqToHom _ ≫ c.map _
          erw [eqToHom_trans_assoc, eqToHom_refl]
          rfl
        exact (s.compat θ.op c).trans (SSet.yonedaEquiv_symm_app_objEquiv_symm (s.app c) θ).symm }
  compat g c := SSet.CoconeSimplex.ext (s.compat g c) (initialCylinder_map ho s g c)

end Canon.NerveSection
