import Canon.CategoryTheory.Monoidal.Fusion.SVec
import Canon.CategoryTheory.Monoidal.Fusion.Symmetric
import Canon.CategoryTheory.Monoidal.Fusion.CategoryOver

noncomputable section

namespace SVecRepZ2

open CategoryTheory MonoidalCategory PointedFusion

open scoped PointedFusion.HMat PointedFusion.GMat

/-- The sign `b((a, b), (a', b')) = (-1)^{a a'}` on `ℤ/2 × ℤ/2`: the super sign of the first
coordinates.
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, `sVec`, pdf p. 12; Definition 5.10, pdf p. 27.
-/
def sign : SignForm (ZMod 2 × ZMod 2) where
  b p q := superSign.b p.1 q.1
  add_left x y z := superSign.add_left x.1 y.1 z.1
  add_right x y z := superSign.add_right x.1 y.1 z.1
  sq x y := superSign.sq x.1 y.1
  two x := Prod.ext (superSign.two x.1) (superSign.two x.2)

/-- `sVec ⊠ Rep(ℤ/2)`: graded matrices over `ℤ/2 × ℤ/2` with the sign `sign`.
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
-/
abbrev Cat : Type 1 := GMat sign

/-- The functor `sVec ⥤ sVec ⊠ Rep(ℤ/2)`, `X ↦ X` with each degree `a` sent to `(a, 0)`; on
morphisms the same matrix.
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
-/
def incl : SVecFD ⥤ Cat where
  obj X := ⟨X.X, fun a => (X.deg a, 0)⟩
  map f := ⟨f.1, fun a b h => f.2 a b fun e =>
    h (congrArg (fun g : ZMod 2 => (g, (0 : ZMod 2))) e)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The tensor structure of `incl`: the identity matrices.
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
-/
def inclCoreMonoidal : incl.CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := Subtype.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  μIso_hom_natural_right _ _ := Subtype.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity _ _ _ := by
    erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.id_comp, Category.comp_id, Category.comp_id]
    rfl
  left_unitality _ := by
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  right_unitality _ := by
    erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl

/-- `incl` is braided: the sign of `(a, 0)`, `(a', 0)` is the super sign of `a`, `a'`.
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
-/
@[instance_reducible]
def inclBraided : incl.Braided :=
  { inclCoreMonoidal.toMonoidal with
    braided := fun _ _ => Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm) }

/-- Every object of `sVec ⊠ Rep(ℤ/2)` is transparent: the sign is symmetric and squares to `1`.
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
-/
theorem transparent (X : Cat) : BraidedCategory.IsTransparent X := fun Y =>
  Subtype.ext (by
    rw [GMat.monodromy_val, GMat.id_val, HMat.id_eq_wperm]
    refine HMat.wperm_congr (fun _ => rfl) (fun p => ?_)
    have h : ∀ x y : ZMod 2, superSign.b x y * superSign.b y x = 1 := by decide
    simp only [GMat.bc]; exact_mod_cast h _ _)

/-- `sVec ⊠ Rep(ℤ/2)` as a braided category over `sVec`, through `incl`.
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27; Definition 3.10, pdf p. 12.
-/
def braidedOver : BraidedCategoryOver ℂ SVecFD Cat where
  toFunctor := incl
  braided := inclBraided
  additive := ⟨rfl⟩
  linear := ⟨fun _ _ => rfl⟩
  obj_mem_mugerCenter X := transparent (incl.obj X)

/-- `incl` is full: a matrix that preserves the degrees `(a, 0)` preserves the degrees `a`.
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
-/
theorem incl_map_surjective {X Y : SVecFD} (g : incl.obj X ⟶ incl.obj Y) :
    ∃ f : X ⟶ Y, incl.map f = g :=
  ⟨⟨g.1, fun a b h => g.2 a b fun e => h (congrArg Prod.fst e)⟩, rfl⟩

/-- `incl` is faithful.
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
-/
theorem incl_map_injective {X Y : SVecFD} {f g : X ⟶ Y} (h : incl.map f = incl.map g) :
    f = g := by
  have h' := congrArg (fun k : incl.obj X ⟶ incl.obj Y => k.1) h
  exact Subtype.ext h'

attribute [local instance] Abelian.hasFiniteBiproducts

/-- `sVec ⊠ Rep(ℤ/2)` as a fusion category over `sVec` in the sense of DGNO (the library's
`FusionCategoryOverSymmetric`): the central functor `X ↦ (incl X, c̃(incl X, -))` of
`braidedOver` (DGNO's Remark 4.17).
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
-/
def central : FusionCategoryOverSymmetric ℂ SVecFD Cat :=
  braidedOver.toFusionCategoryOverSymmetric

/-- The central functor of `central` is full.
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
-/
instance central_full : central.toFunctor.Full :=
  ⟨fun {_ _} g => by
    obtain ⟨f, hf⟩ := incl_map_surjective g.f
    exact ⟨f, Center.ext _ _ hf⟩⟩

/-- The central functor of `central` is faithful.
See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
-/
instance central_faithful : central.toFunctor.Faithful :=
  ⟨fun {_ _} _ _ h => incl_map_injective (congrArg Center.Hom.f h)⟩

end SVecRepZ2
