import Canon.CategoryTheory.Monoidal.Fusion.Dualizable

universe w v₁ u₁ v₂ u₂ v₃ u₃

noncomputable section

namespace ColimitLineator

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] {N : Type u₃} [Category.{v₃} N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  {J : Type w} [SmallCategory J] [HasColimitsOfShape J N]
  (K : J ⥤ M ⥤ N) [∀ j, (K.obj j).LeftLinear C]
  (hK : ∀ ⦃j j' : J⦄ (f : j ⟶ j'), NatTrans.IsLeftLinear C (K.map f))
  [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)]

omit [MonoidalLeftAction C M] [MonoidalLeftAction C N] [∀ j, (K.obj j).LeftLinear C] in
/-- The pointwise colimit `m ↦ colim_j K_j m` of a diagram of functors.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
abbrev pt : M ⥤ N where
  obj m := colimit (K.flip.obj m)
  map f := colimMap (K.flip.map f)
  map_id m := colimit.hom_ext fun j => by simp
  map_comp f g := colimit.hom_ext fun j => by simp

/-- `c ⊙ₗ colim_j K_j m` is a colimit of the `c ⊙ₗ K_j m`, as `c ⊙ₗ −` preserves colimits of
shape `J`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def isColimitAction (c : C) (m : M) :
    IsColimit ((actionLeft N c).mapCocone (colimit.cocone (K.flip.obj m))) :=
  isColimitOfPreserves (actionLeft N c) (colimit.isColimit _)

omit [MonoidalLeftAction C M] [∀ j, (K.obj j).LeftLinear C] in
/-- Two maps out of `c ⊙ₗ colim_j K_j m` agree when they agree after each `c ⊴ₗ ι_j`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem hom_ext_action {c : C} {m : M} {X : N} {f g : c ⊙ₗ colimit (K.flip.obj m) ⟶ X}
    (h : ∀ j, c ⊴ₗ colimit.ι (K.flip.obj m) j ≫ f = c ⊴ₗ colimit.ι (K.flip.obj m) j ≫ g) :
    f = g :=
  (isColimitAction K c m).hom_ext h

variable {K} in
include hK in
omit [HasColimitsOfShape J N] [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)] in
/-- The inverse lineators of the `K_j` commute with the transition maps.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[reassoc]
theorem app_δₗ {j j' : J} (f : j ⟶ j') (c : C) (m : M) :
    (K.map f).app (c ⊙ₗ m) ≫ δₗ (K.obj j') c m = δₗ (K.obj j) c m ≫ c ⊴ₗ (K.map f).app m := by
  rw [← cancel_epi (μₗ (K.obj j) c m), ← reassoc_of% (hK f c m)]
  simp

/-- The lineator `c ⊙ₗ colim_j K_j m ⟶ colim_j K_j (c ⊙ₗ m)`, induced by the lineators of the
`K_j`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def μ (c : C) (m : M) : c ⊙ₗ colimit (K.flip.obj m) ⟶ colimit (K.flip.obj (c ⊙ₗ m)) :=
  (isColimitAction K c m).desc
    { pt := colimit (K.flip.obj (c ⊙ₗ m))
      ι :=
        { app j := μₗ (K.obj j) c m ≫ colimit.ι (K.flip.obj (c ⊙ₗ m)) j
          naturality j j' f := by
            have := colimit.w (K.flip.obj (c ⊙ₗ m)) f
            dsimp at this ⊢
            change c ⊴ₗ (K.map f).app m ≫ μₗ (K.obj j') c m ≫ _ = _
            rw [Category.comp_id, reassoc_of% (hK f c m), this]
            rfl } }

/-- The lineator of the colimit restricts, on `c ⊙ₗ K_j m`, to that of `K_j`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[reassoc (attr := simp)]
theorem ι_μ (c : C) (m : M) (j : J) :
    c ⊴ₗ colimit.ι (K.flip.obj m) j ≫ μ K hK c m =
      μₗ (K.obj j) c m ≫ colimit.ι (K.flip.obj (c ⊙ₗ m)) j :=
  (isColimitAction K c m).fac _ j

/-- The inverse lineator `colim_j K_j (c ⊙ₗ m) ⟶ c ⊙ₗ colim_j K_j m`, induced by the inverse
lineators of the `K_j`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def δ (c : C) (m : M) : colimit (K.flip.obj (c ⊙ₗ m)) ⟶ c ⊙ₗ colimit (K.flip.obj m) :=
  colimit.desc (K.flip.obj (c ⊙ₗ m))
    { pt := c ⊙ₗ colimit (K.flip.obj m)
      ι :=
        { app j := δₗ (K.obj j) c m ≫ c ⊴ₗ colimit.ι (K.flip.obj m) j
          naturality j j' f := by
            have := colimit.w (K.flip.obj m) f
            dsimp at this ⊢
            rw [Category.comp_id, app_δₗ_assoc hK, ← actionHomRight_comp, this] } }

omit [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)] in
/-- The inverse lineator of the colimit restricts, on `K_j (c ⊙ₗ m)`, to that of `K_j`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[reassoc (attr := simp)]
theorem ι_δ (c : C) (m : M) (j : J) :
    colimit.ι (K.flip.obj (c ⊙ₗ m)) j ≫ δ K hK c m =
      δₗ (K.obj j) c m ≫ c ⊴ₗ colimit.ι (K.flip.obj m) j :=
  colimit.ι_desc _ j

/-- The lineator followed by its inverse is the identity.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[reassoc (attr := simp)]
theorem μ_δ (c : C) (m : M) : μ K hK c m ≫ δ K hK c m = 𝟙 _ :=
  hom_ext_action K fun j => by simp

/-- The inverse lineator followed by the lineator is the identity.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[reassoc (attr := simp)]
theorem δ_μ (c : C) (m : M) : δ K hK c m ≫ μ K hK c m = 𝟙 _ :=
  colimit.hom_ext fun j => by simp

end ColimitLineator

end

noncomputable section

namespace ColimitLineator

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] {N : Type u₃} [Category.{v₃} N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  {J : Type w} [SmallCategory J] [HasColimitsOfShape J N]
  (K : J ⥤ M ⥤ N) [∀ j, (K.obj j).LeftLinear C]
  (hK : ∀ ⦃j j' : J⦄ (f : j ⟶ j'), NatTrans.IsLeftLinear C (K.map f))
  [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)]

omit [MonoidalLeftAction C M] [MonoidalLeftAction C N] [∀ j, (K.obj j).LeftLinear C] in
/-- The colimit leg `ι_j` followed by the image of `f` under the pointwise colimit.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[reassoc (attr := simp)]
theorem ι_pt_map {m m' : M} (f : m ⟶ m') (j : J) :
    colimit.ι (K.flip.obj m) j ≫ (pt K).map f =
      (K.obj j).map f ≫ colimit.ι (K.flip.obj m') j := by
  simp [pt]

/-- The lax structure of the pointwise colimit: the lineator `μ` is natural in both variables
and compatible with the associator and the unitor of the actions.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[instance_reducible]
def laxLeftLinear : (pt K).LaxLeftLinear C where
  μₗ c m := μ K hK c m
  μₗ_naturality_left {c c'} f m := hom_ext_action K fun j => by
    simp only [action_exchange_assoc, ι_μ, ι_μ_assoc, ι_colimMap, Functor.flip_map_app]
    exact μₗ_naturality_left_assoc (K.obj j) f m _
  μₗ_naturality_right c {m m'} f := hom_ext_action K fun j => by
    rw [← actionHomRight_comp_assoc, ι_pt_map, actionHomRight_comp_assoc, ι_μ,
      μₗ_naturality_right_assoc, ι_μ_assoc, ι_pt_map]
  μₗ_associativity c c' m := hom_ext_action K fun j => by
    rw [ι_μ_assoc, ι_pt_map, μₗ_associativity_assoc, tensor_actionHomRight_assoc,
      Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, ι_μ, actionHomRight_comp_assoc, ι_μ]
    rfl
  μₗ_unitality m := hom_ext_action K fun j => by
    rw [ι_μ_assoc, ι_pt_map, ← μₗ_unitality_assoc, unit_actionHomRight, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

/-- The oplax structure of the pointwise colimit: the inverse lineator `δ` is natural in both
variables and compatible with the associator and the unitor of the actions.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[instance_reducible]
def oplaxLeftLinear : (pt K).OplaxLeftLinear C where
  δₗ c m := δ K hK c m
  δₗ_naturality_left {c c'} f m := colimit.hom_ext fun j => by
    rw [ι_pt_map_assoc, ι_δ, ι_δ_assoc, δₗ_naturality_left_assoc, action_exchange]
  δₗ_naturality_right c {m m'} f := colimit.hom_ext fun j => by
    rw [ι_pt_map_assoc, ι_δ, ι_δ_assoc, δₗ_naturality_right_assoc, ← actionHomRight_comp,
      ← actionHomRight_comp, ι_pt_map]
  δₗ_associativity c c' m := colimit.hom_ext fun j => by
    rw [ι_δ_assoc, ι_pt_map_assoc, ι_δ_assoc, tensor_actionHomRight_assoc, Iso.inv_hom_id,
      Category.comp_id, δₗ_associativity_assoc, ← actionHomRight_comp, ← actionHomRight_comp, ι_δ]
  δₗ_unitality_inv m := colimit.hom_ext fun j => by
    rw [ι_pt_map_assoc, ι_δ, ← δₗ_unitality_inv_assoc, unit_actionHomRight, Iso.inv_hom_id_assoc]

/-- The pointwise colimit of left `C`-linear functors along left `C`-module transformations,
with the lineator `μ` and its inverse `δ`, is a left `C`-linear functor.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[instance_reducible]
def leftLinear : (pt K).LeftLinear C where
  __ := laxLeftLinear K hK
  __ := oplaxLeftLinear K hK
  μₗ_comp_δₗ c m := μ_δ K hK c m
  δₗ_comp_μₗ c m := δ_μ K hK c m

/-- The colimit leg `K_j ⟶ colim K`, as a natural transformation.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[simps]
def ιNat (j : J) : K.obj j ⟶ pt K where
  app m := colimit.ι (K.flip.obj m) j
  naturality _ _ f := (ι_pt_map K f j).symm

/-- The colimit legs are left `C`-module transformations.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem isLeftLinear_ιNat (j : J) :
    letI := leftLinear K hK
    NatTrans.IsLeftLinear C (ιNat K j) := fun c m => ι_μ K hK c m j

end ColimitLineator
