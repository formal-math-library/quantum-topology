import Canon.Models.PointwiseColimit

universe w v₁ u₁ v₂ u₂ v₃ u₃

noncomputable section

namespace ColimitLineator

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] {N : Type u₃} [Category.{v₃} N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  {J : Type w} [SmallCategory J] [HasColimitsOfShape J N]
  (K : J ⥤ M ⥤ N)

/-- The cocone of the colimit legs `ι_j : K_j ⟶ colim K`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[simps]
def cocone : Cocone K where
  pt := pt K
  ι :=
    { app j :=
        { app m := colimit.ι (K.flip.obj m) j
          naturality _ _ f := (ι_colimMap (K.flip.map f) j).symm }
      naturality j j' f := by
        ext m
        exact (colimit.w (K.flip.obj m) f).trans (Category.comp_id _).symm }

/-- The cocone of the components at `m` of a cocone over `K`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
abbrev coconeAt (s : Cocone K) (m : M) : Cocone (K.flip.obj m) where
  pt := s.pt.obj m
  ι :=
    { app j := (s.ι.app j).app m
      naturality _ _ f := (NatTrans.congr_app (s.w f) m).trans (Category.comp_id _).symm }

/-- The map `colim K ⟶ s.pt` out of the pointwise colimit, built on components.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[simps]
def desc (s : Cocone K) : pt K ⟶ s.pt where
  app m := colimit.desc (K.flip.obj m) (coconeAt K s m)
  naturality m m' f := colimit.hom_ext fun j => by
    change colimit.ι _ j ≫ colimMap (K.flip.map f) ≫ _ = _
    rw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
    exact (s.ι.app j).naturality f

/-- The pointwise colimit cocone is a colimit cocone in `M ⥤ N`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def isColimit : IsColimit (cocone K) where
  desc s := desc K s
  fac s j := by
    ext m
    exact colimit.ι_desc (coconeAt K s m) j
  uniq s g hg := by
    ext m
    refine colimit.hom_ext fun j => ?_
    rw [desc_app, colimit.ι_desc]
    exact NatTrans.congr_app (hg j) m

variable [∀ j, (K.obj j).LeftLinear C]
  (hK : ∀ ⦃j j' : J⦄ (f : j ⟶ j'), NatTrans.IsLeftLinear C (K.map f))
  [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)]

/-- The map out of the pointwise colimit is a left `C`-module transformation when the vertex of
the cocone is left `C`-linear and its legs are left `C`-module transformations.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem isLeftLinear_desc (s : Cocone K) [s.pt.LeftLinear C]
    (hs : ∀ j, NatTrans.IsLeftLinear C (F := K.obj j) (G := s.pt) (s.ι.app j)) :
    letI := leftLinear K hK
    NatTrans.IsLeftLinear C (desc K s) := fun c m => by
  refine hom_ext_action K fun j => ?_
  change c ⊴ₗ colimit.ι (K.flip.obj m) j ≫ c ⊴ₗ (desc K s).app m ≫ μₗ s.pt c m =
    c ⊴ₗ colimit.ι (K.flip.obj m) j ≫ μ K hK c m ≫ (desc K s).app (c ⊙ₗ m)
  rw [← actionHomRight_comp_assoc, desc_app, colimit.ι_desc, ι_μ_assoc, desc_app, colimit.ι_desc]
  exact hs j c m

end ColimitLineator

end

noncomputable section

namespace ColimitLineator

open CategoryTheory Limits

variable {k : Type w} [Field k]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]
  {J : Type} [SmallCategory J] [HasColimitsOfShape J N]
  (K : J ⥤ M ⥤ N)

/-- The pointwise colimit of additive functors is additive.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem additive [∀ j, (K.obj j).Additive] : (pt K).Additive :=
  ⟨fun {m m' f g} => colimit.hom_ext fun j => by
    change colimit.ι _ j ≫ colimMap (K.flip.map (f + g)) =
      colimit.ι _ j ≫ (colimMap (K.flip.map f) + colimMap (K.flip.map g))
    rw [ι_colimMap, Preadditive.comp_add, ι_colimMap, ι_colimMap, ← Preadditive.add_comp]
    exact congrArg (· ≫ colimit.ι (K.flip.obj m') j) (K.obj j).map_add⟩

/-- The pointwise colimit of `k`-linear functors is `k`-linear.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem linear [∀ j, (K.obj j).Linear k] : (pt K).Linear k :=
  ⟨fun {m m'} f r => colimit.hom_ext fun j => by
    change colimit.ι _ j ≫ colimMap (K.flip.map (r • f)) =
      colimit.ι _ j ≫ (r • colimMap (K.flip.map f))
    rw [ι_colimMap, Linear.comp_smul, ι_colimMap, ← Linear.smul_comp]
    exact congrArg (· ≫ colimit.ι (K.flip.obj m') j) ((K.obj j).map_smul r f)⟩

/-- The pointwise colimit is `K.flip ⋙ colim`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def ptIso : pt K ≅ K.flip ⋙ colim :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl

omit [Preadditive M] [Linear k M] [Preadditive N] [Linear k N] in
/-- The pointwise colimit of functors preserving finite colimits preserves finite colimits.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem preservesFiniteColimits [∀ j, PreservesFiniteColimits (K.obj j)] :
    PreservesFiniteColimits (pt K) := by
  have : PreservesFiniteColimits K.flip :=
    ⟨fun J' _ _ => preservesColimitsOfShape_of_evaluation _ _ fun j =>
      preservesColimitsOfShape_of_natIso (flipCompEvaluation K j).symm⟩
  exact preservesFiniteColimits_of_natIso (ptIso K).symm

end ColimitLineator

end

noncomputable section

namespace ColimitLineator

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  {J : Type} [SmallCategory J] [HasColimitsOfShape J N]
  [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)]
  (K : J ⥤ LeftModuleFunctor k C M N)

omit [HasColimitsOfShape J N] [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)] in
/-- The diagram of underlying functors.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
abbrev diagram : J ⥤ M ⥤ N where
  obj j := (K.obj j).functor
  map f := (K.map f).1
  map_id j := congrArg Subtype.val (K.map_id j)
  map_comp f g := congrArg Subtype.val (K.map_comp f g)

/-- The colimit of `K` in `Fun_C(M, N)`, computed on components.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def colimitObj : LeftModuleFunctor k C M N where
  functor := pt (diagram K)
  leftLinear := leftLinear (diagram K) fun _ _ f => (K.map f).2
  isRightExactLinear := by
    have : ∀ j, ((diagram K).obj j).Additive := fun j => by
      obtain ⟨h, _, _⟩ := (K.obj j).isRightExactLinear
      exact h
    have : ∀ j, ((diagram K).obj j).Linear k := fun j => by
      obtain ⟨_, h, _⟩ := (K.obj j).isRightExactLinear
      exact h
    have : ∀ j, PreservesFiniteColimits ((diagram K).obj j) := fun j => by
      obtain ⟨_, _, h⟩ := (K.obj j).isRightExactLinear
      exact h
    exact ⟨additive (diagram K), linear (diagram K), preservesFiniteColimits (diagram K)⟩

/-- The colimit cocone of `K` in `Fun_C(M, N)`: the colimit legs, which are left `C`-module
transformations.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def colimitCocone : Cocone K where
  pt := colimitObj K
  ι :=
    { app j := ⟨(cocone (diagram K)).ι.app j,
        isLeftLinear_ιNat (diagram K) (fun _ _ f => (K.map f).2) j⟩
      naturality _ _ f := LeftModuleFunctor.hom_ext
        (((cocone (diagram K)).w f).trans (Category.comp_id _).symm) }

omit [HasColimitsOfShape J N] [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)] in
/-- The cocone of underlying functors of a cocone in `Fun_C(M, N)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
abbrev forgetCocone (s : Cocone K) : Cocone (diagram K) where
  pt := s.pt.functor
  ι :=
    { app j := (s.ι.app j).1
      naturality _ _ f := congrArg Subtype.val (s.ι.naturality f) }

/-- The colimit cocone of `K` is a colimit in `Fun_C(M, N)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def isColimitCocone : IsColimit (colimitCocone K) where
  desc s := ⟨desc (diagram K) (forgetCocone K s),
    isLeftLinear_desc (diagram K) (fun _ _ f => (K.map f).2) (forgetCocone K s)
      fun j => (s.ι.app j).2⟩
  fac s j := LeftModuleFunctor.hom_ext ((isColimit (diagram K)).fac (forgetCocone K s) j)
  uniq s g hg := LeftModuleFunctor.hom_ext
    ((isColimit (diagram K)).uniq (forgetCocone K s) g.1 fun j => congrArg Subtype.val (hg j))

/-- Evaluation at `m` sends the colimit cocone of `K` to a colimit cocone in `N`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def isColimitEvaluation (m : M) :
    IsColimit ((LeftModuleFunctor.evaluation.obj m).mapCocone (colimitCocone K)) where
  desc s := colimit.desc ((diagram K).flip.obj m)
    { pt := s.pt
      ι :=
        { app j := s.ι.app j
          naturality _ _ f := s.ι.naturality f } }
  fac s j := colimit.ι_desc _ j
  uniq s g hg := colimit.hom_ext (F := (diagram K).flip.obj m) fun j => by
    rw [colimit.ι_desc]
    exact hg j

/-- `Fun_C(M, N)` has colimits of shape `J`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem hasColimitsOfShape : HasColimitsOfShape J (LeftModuleFunctor k C M N) :=
  ⟨fun K => HasColimit.mk ⟨colimitCocone K, isColimitCocone K⟩⟩

/-- Evaluation at `m` preserves colimits of shape `J`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem preservesColimitsOfShape_evaluation (m : M) :
    PreservesColimitsOfShape J
      ((LeftModuleFunctor.evaluation (k := k) (C := C) (M := M) (N := N)).obj m) :=
  ⟨fun {K} => preservesColimit_of_preserves_colimit_cocone (isColimitCocone K)
    (isColimitEvaluation K m)⟩

end ColimitLineator
