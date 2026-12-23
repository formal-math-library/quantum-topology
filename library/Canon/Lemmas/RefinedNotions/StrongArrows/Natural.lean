import Canon.Lemmas.RefinedNotions.StrongArrows.Basic
import Canon.Lemmas.RefinedNotions.StrongArrows.Exchange

/-!
# The exchange of parameters is natural

A family of diagrams of shape `J` is a diagram of shape `J` of families.  This exchange of the
parameters commutes with the restriction of the parameters and with the maps between the values, so
that it is a natural map from the families of strong arrows to the chains of families of maps.

## Main results

* `RefinedNotions.exists_exchange`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite HigherCat InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open ComparisonTheorems.TCPresentation.StrongArrows

namespace RefinedNotions

section Values

variable {A A' O O' N V T : SSet.{u}} (g : T ⟶ (ihom O).obj ((ihom A).obj V ⊗ N))

/-- The values of a family whose inner parameter is restricted. -/
theorem total_comp_map_pre (α : A' ⟶ A) :
    total (g ≫ (ihom O).map ((MonoidalClosed.pre α).app V ▷ N)) = α ▷ _ ≫ total g := by
  rw [total, total, MonoidalClosed.uncurry_natural_right, Category.assoc,
    CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc, MonoidalClosed.uncurry_pre_app]

/-- The values of a family whose outer parameter is restricted. -/
theorem total_comp_pre (θ : O' ⟶ O) :
    total (g ≫ (MonoidalClosed.pre θ).app _) = A ◁ θ ▷ T ≫ total g := by
  rw [total, total, MonoidalClosed.uncurry_pre_app, Category.assoc,
    MonoidalClosed.uncurry_natural_left]

end Values

section Exchange

variable {J J' A A' O O' N V V' T : SSet.{u}}
  (g : T ⟶ (ihom O).obj ((ihom A).obj ((ihom J).obj V) ⊗ N))

/-- The exchange of parameters commutes with maps between the values. -/
theorem exchanged_comp_map (φ : V ⟶ V') :
    exchanged (g ≫ (ihom O).map ((ihom A).map ((ihom J).map φ) ▷ N)) =
      exchanged g ≫ (ihom O).map ((ihom A).map φ ▷ N) := by
  refine hom_ext_total ?_ ?_
  · rw [total_exchanged, total_comp_map, total_comp_map, total_exchanged,
      MonoidalClosed.uncurry_natural_right, Category.assoc]
  · rw [uncurry_comp_map_snd, uncurry_exchanged_snd, uncurry_exchanged_snd, uncurry_comp_map_snd]

/-- The exchange of parameters commutes with the restriction of the inner parameter. -/
theorem exchanged_comp_map_pre (α : A' ⟶ A) :
    exchanged (g ≫ (ihom O).map ((MonoidalClosed.pre α).app _ ▷ N)) =
      exchanged g ≫ (ihom O).map ((MonoidalClosed.pre α).app V ▷ N) := by
  refine hom_ext_total ?_ ?_
  · rw [total_exchanged, total_comp_map_pre, total_comp_map_pre, total_exchanged,
      MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (by cat_disch)
  · rw [uncurry_exchanged_snd, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.whiskerRight_snd,
      uncurry_exchanged_snd]

/-- The exchange of parameters commutes with the restriction of the outer parameter. -/
theorem exchanged_comp_pre (θ : O' ⟶ O) :
    exchanged (g ≫ (MonoidalClosed.pre θ).app _) = exchanged g ≫ (MonoidalClosed.pre θ).app _ := by
  refine hom_ext_total ?_ ?_
  · rw [total_exchanged, total_comp_pre, total_comp_pre, total_exchanged,
      MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (by cat_disch)
  · rw [uncurry_exchanged_snd, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app,
      Category.assoc, Category.assoc, uncurry_exchanged_snd, whisker_exchange_assoc]

/-- The exchange of parameters commutes with the restriction of the diagrams. -/
theorem exchanged_comp_map_map_pre (s : J' ⟶ J) :
    exchanged (g ≫ (ihom O).map ((ihom A).map ((MonoidalClosed.pre s).app V) ▷ N)) =
      s ▷ T ≫ exchanged g := by
  refine hom_ext_total ?_ ?_
  · rw [total_exchanged, total_comp_map, total_comp, total_exchanged,
      MonoidalClosed.uncurry_pre_app, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (by cat_disch)
  · rw [uncurry_exchanged_snd, uncurry_comp_map_snd, MonoidalClosed.uncurry_natural_left,
      Category.assoc, uncurry_exchanged_snd, ← MonoidalCategory.whiskerLeft_comp_assoc,
      CartesianMonoidalCategory.whiskerRight_snd]

variable {S S' : SSet.{u}}

/-- The map that sends a family of diagrams of a kind `i` to a diagram of families. -/
noncomputable abbrev exchange (O A N : SSet.{u}) (i : S ⟶ (ihom J).obj V) :
    (ihom O).obj ((ihom A).obj S ⊗ N) ⟶ (ihom J).obj ((ihom O).obj ((ihom A).obj V ⊗ N)) :=
  MonoidalClosed.curry (exchanged ((ihom O).map ((ihom A).map i ▷ N)))

/-- The diagram of families that a family gives. -/
theorem comp_exchange (i : S ⟶ (ihom J).obj V) (g : T ⟶ (ihom O).obj ((ihom A).obj S ⊗ N)) :
    g ≫ exchange O A N i =
      MonoidalClosed.curry (exchanged (g ≫ (ihom O).map ((ihom A).map i ▷ N))) := by
  rw [exchanged_comp, MonoidalClosed.curry_natural_left]

/-- The map `exchange` is natural in the inner parameter. -/
theorem map_pre_exchange (i : S ⟶ (ihom J).obj V) (α : A' ⟶ A) :
    (ihom O).map ((MonoidalClosed.pre α).app S ▷ N) ≫ exchange O A' N i =
      exchange O A N i ≫ (ihom J).map ((ihom O).map ((MonoidalClosed.pre α).app V ▷ N)) := by
  rw [comp_exchange, ← MonoidalClosed.curry_natural_right, ← exchanged_comp_map_pre,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← comp_whiskerRight,
    ← comp_whiskerRight, NatTrans.naturality]

/-- The map `exchange` is natural in the outer parameter and in the diagrams. -/
theorem map_map_pre_exchange {i : S ⟶ (ihom J).obj V} {i' : S' ⟶ (ihom J').obj V'} {σ : S ⟶ S'}
    {s : J' ⟶ J} {φ : V ⟶ V'} (h : σ ≫ i' = i ≫ (MonoidalClosed.pre s).app V ≫ (ihom J').map φ)
    (θ : O' ⟶ O) :
    ((ihom O).map ((ihom A).map σ ▷ N) ≫ (MonoidalClosed.pre θ).app _) ≫ exchange O' A N i' =
      exchange O A N i ≫ (ihom J).map ((ihom O).map ((ihom A).map φ ▷ N)) ≫
        (ihom J).map ((MonoidalClosed.pre θ).app _) ≫ (MonoidalClosed.pre s).app _ := by
  rw [comp_exchange, Category.assoc, ← NatTrans.naturality, ← Category.assoc, map_comp_map, h,
    exchanged_comp_pre, ← map_comp_map, ← Category.assoc, ← map_comp_map, ← Category.assoc,
    exchanged_comp_map, exchanged_comp_map_map_pre]
  simp only [Category.assoc]
  rw [← MonoidalClosed.curry_pre_app, MonoidalClosed.curry_natural_right,
    CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]

end Exchange

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ)

/-- The exchange of parameters is a natural map from the families of strong arrows to the chains of
families of maps in the rows. -/
theorem exists_exchange : ∃ χ : arrowsAmbient π n ⟶ rowsAmbient 𝒱 n,
    ∀ (k : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory),
      (χ.app k).app (op K) = MonoidalClosed.curry (exchanged
        ((ihom (NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)))).map
          ((ihom (gammaUnder.{u}.obj (op k))).map (strongArrows π
            (stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))
              ((dropFunctor (n + 1) m).obj K)).ι ▷ NDelta.{u} n))) :=
  ⟨{  app _ :=
        { app _ := exchange _ _ _ (strongArrows π _ _).ι
          naturality _ _ _ := map_map_pre_exchange
            (Subcomplex.lift_ι _ (range_strongArrows_comp_le π _ _)) _ }
      naturality _ _ _ := NatTrans.ext (funext fun _ => map_pre_exchange _ _) }, fun _ _ => rfl⟩

end RefinedNotions
