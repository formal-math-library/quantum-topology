import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Local
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.NextLevel
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSmall
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemLimits
import Canon.Lemmas.WeightDuality.SiteComparison
import Canon.Lemmas.WeightDuality.VanishingMaps

/-!
# Maps from complexes of all levels

Let `N` be a complex of sheaves on the charts of a quotient stack. If its levels below `i` are
replaced by the level `i`, then its transition maps up to the level `i` become isomorphisms. Suppose
that for these complexes the maps to a complex `M` over the charts of the levels up to `i` vanish
locally. Then the maps from `N` to `M` over the charts of every level vanish locally.

## Main definitions

* `WeightDuality.raisedLevels i R`: the sheaves whose levels below `i` are replaced by `i`.

## Main results

* `WeightDuality.locallyOrthogonal_of_raisedLevels`
-/

open CategoryTheory Limits Opposite DerivedCategory Pretriangulated MonoidalCategory
open WebsterWilliamson

noncomputable section

namespace WeightDuality

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A transformation of exact functors is invertible on a complex, if it is so on its cohomology. -/
theorem isIso_mapDerivedPlus_app (α : F ⟶ G) {N : Plus A}
    (h : ∀ n, IsIso (α.app ((Plus.homologyFunctor A n).obj N))) :
    IsIso ((NatTrans.mapDerivedPlus α).app N) := by
  have : IsIso (Plus.ι.map ((NatTrans.mapDerivedPlus α).app N)) :=
    (congrArg IsIso (NatTrans.ι_map_mapDerivedPlus_app α N)).mpr
      (ComplementaryLemmas.StratifiedSpace.isIso_mapDerived_app α N.obj h)
  exact isIso_of_reflects_iso _ Plus.ι

theorem isIso_map_mapDerivedPlus {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (H : B ⥤ C) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (α : F ⟶ G)
    (h : ∀ X, IsIso (H.map (α.app X))) (N : Plus A) :
    IsIso (H.mapDerivedPlus.map ((NatTrans.mapDerivedPlus α).app N)) := by
  have : IsIso (Plus.ι.map (H.mapDerivedPlus.map ((NatTrans.mapDerivedPlus α).app N))) :=
    (congrArg (fun f ↦ IsIso (H.mapDerivedCategory.map f))
      (NatTrans.ι_map_mapDerivedPlus_app α N)).mpr (isIso_map_mapDerived H α h N.obj)
  exact isIso_of_reflects_iso _ Plus.ι

/-- An exact functor kills the cohomology of the third object of a triangle, if it inverts the first
map. -/
theorem isZero_map_homology {Δ : Triangle (Plus A)} (hΔ : Δ ∈ distTriang _)
    (h : IsIso (F.mapDerivedPlus.map Δ.mor₁)) (n : ℤ) :
    IsZero (F.obj ((Plus.homologyFunctor A n).obj Δ.obj₃)) :=
  ((Plus.homologyFunctor B n).map_isZero (Triangle.isZero₃_of_isIso₁ _
    (F.mapDerivedPlus.map_distinguished _ hΔ) h)).of_iso
      ((F.mapDerivedPlusHomologyIso n).app Δ.obj₃).symm

end

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {X Y : C} {ι : X ⟶ Y}

/-- The restrictions of a sheaf to two objects agree, if every object on which the sheaf is not zero
has the same maps to both of them. -/
theorem isIso_extendedRestriction_map_app {K : Sheaf J (ModuleCat.{0} R)}
    (h : ∀ q : C, IsZero (K.obj.obj (op q)) ∨ Function.Bijective fun f : q ⟶ X ↦ f ≫ ι) :
    IsIso (((extendedRestriction J R).map ι).app K) := by
  let σ := Functor.whiskerRight (yoneda.map ι) (ModuleCat.free R) ▷ K.obj
  have : IsIso σ := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun q ↦ by
    obtain h | h := h q.unop
    · have h₁ (A : ModuleCat.{0} R) : IsZero (A ⊗ K.obj.obj q) := (tensorLeft A).map_isZero h
      exact (h₁ _).isIso (h₁ _) _
    · have : IsIso ((yoneda.map ι).app q) := (isIso_iff_bijective _).2 h
      exact inferInstanceAs (IsIso ((ModuleCat.free R).map ((yoneda.map ι).app q) ▷ K.obj.obj q))
  exact inferInstanceAs (IsIso ((presheafToSheaf J _).map σ))

variable [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]

theorem isIso_derivedRestriction_map_app {N : Plus (Sheaf J (ModuleCat.{0} R))}
    (h : ∀ n (q : C), IsZero (((Plus.homologyFunctor _ n).obj N).obj.obj (op q)) ∨
      Function.Bijective fun f : q ⟶ X ↦ f ≫ ι) :
    IsIso (((derivedRestriction J R).map ι).app N) :=
  isIso_mapDerivedPlus_app ((extendedRestriction J R).map ι) fun n ↦
    isIso_extendedRestriction_map_app (h n)

end

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- The functions that replace the levels below `i` by `i`. -/
def raiseLevel (i : ℕ) : ℕ →o ℕ := ⟨fun l ↦ max l i, fun _ _ h ↦ max_le_max_right i h⟩

variable (i : ℕ) (R : Type) [CommRing R]

/-- The sheaves whose levels below `i` are replaced by the level `i`. -/
abbrev raisedLevels : Charts.WeilSheaf S F R ⥤ Charts.WeilSheaf S F R :=
  siteRestriction (etaleTopology S F) (etaleTopology S F) (changeLevel S F (raiseLevel i)) R

theorem isIso_levelMap_id {p : Chart S F} {m n : ℕ} (h : m = n) :
    IsIso (Chart.levelMap (𝟙 p) h.le) := by
  subst h
  rw [Chart.levelMap_id]
  infer_instance

theorem isIso_raise {p : Chart S F} {m : ℕ} (h : p.level = m) : IsIso (p.raise h.le) :=
  isIso_levelMap_id (p := p) h

variable (S F) in
/-- The functor does not change anything if no level is below `i`. -/
def raiseZeroIso : 𝟭 _ ≅ changeLevel S F (raiseLevel 0) :=
  NatIso.ofComponents (fun p : Chart S F ↦ @asIso _ _ _ _ (p.raise (le_max_left p.level 0))
    (isIso_raise (max_eq_left p.level.zero_le).symm))
      fun f ↦ Chart.comp_raise f (le_max_left _ 0) (le_max_left _ 0)
        (max_le_max_right 0 f.level_le)

variable (S F) in
/-- The schemes of level `i` as charts of a higher level. -/
def chartsMap {i m : ℕ} (h : i ≤ m) : charts S F i ⟶ charts S F m where
  app p := chartMap (𝟙 p) h
  naturality p q f := by
    refine (chartMap_comp f (𝟙 q) (le_refl i) h).trans
      (Eq.trans ?_ (chartMap_comp (𝟙 p) f h (le_refl m)).symm)
    rw [Category.comp_id, Category.id_comp]

/-- The sections of a sheaf over a chart vanish, if the sheaf vanishes on the schemes of its
level. -/
theorem isZero_sections_of_charts {K : Charts.WeilSheaf S F R} {q : Chart S F}
    (h : IsZero ((siteRestriction (lisseEtaleTopology S F) _ (charts S F q.level) R).obj K)) :
    IsZero (K.obj.obj (op q)) :=
  IsZero.of_iso ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (q.scheme 0))).map_isZero h)
    (K.obj.mapIso (asIso (q.toScheme 0 le_rfl)).op).symm

theorem raiseLevel_le_succ : raiseLevel i ≤ raiseLevel (i + 1) := fun l ↦
  max_le_max_left l i.le_succ

variable (S F) in
/-- The map from the sheaves with level `i + 1` below `i + 1` to those with level `i` below `i`. -/
def lowerLevels : raisedLevels (S := S) (F := F) (i + 1) R ⟶ raisedLevels i R :=
  Functor.sheafPushforwardContinuousNatTrans (toHigherLevel S F (raiseLevel_le_succ i)) _ _ _

theorem isIso_lowerLevels_charts {l : ℕ} (h : i < l) (K : Charts.WeilSheaf S F R) :
    IsIso ((siteRestriction (lisseEtaleTopology S F) _ (charts S F l) R).map
      ((lowerLevels S F i R).app K)) := by
  let f := (siteRestriction (lisseEtaleTopology S F) _ (charts S F l) R).map
    ((lowerLevels S F i R).app K)
  have : IsIso ((sheafToPresheaf _ _).map f) := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun p ↦ by
    have : IsIso ((toHigherLevel S F (raiseLevel_le_succ i)).app (p.unop.toChart l)) :=
      isIso_levelMap_id ((max_eq_left h.le).trans (max_eq_left h).symm)
    exact inferInstanceAs
      (IsIso (K.obj.map ((toHigherLevel S F (raiseLevel_le_succ i)).app (p.unop.toChart l)).op))
  exact isIso_of_reflects_iso f (sheafToPresheaf _ _)

/-- The cohomology of the cone of the map between the complexes with raised levels vanishes on the
charts of levels above `i`. -/
theorem isZero_sections_cone {N C : Plus (Charts.WeilSheaf S F R)}
    {g : (raisedLevels i R).mapDerivedPlus.obj N ⟶ C} {δ}
    (hΔ : Triangle.mk ((NatTrans.mapDerivedPlus (lowerLevels S F i R)).app N) g δ ∈ distTriang _)
    (n : ℤ) {q : Chart S F} (hq : i < q.level) :
    IsZero (((Plus.homologyFunctor _ n).obj C).obj.obj (op q)) :=
  letI : HasDerivedCategory (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) := .standard _
  isZero_sections_of_charts R (isZero_map_homology hΔ
    (isIso_map_mapDerivedPlus _ (lowerLevels S F i R) (isIso_lowerLevels_charts i R hq) N) n)

variable {𝒬 : Type*} [Category* 𝒬] (Φ : 𝒬 ⥤ LisseEtale S F)

/-- The restrictions of complexes to the schemes `Φ Q`, as charts of level `i`, extended by zero. -/
def levelRestriction : 𝒬 ⥤ Plus (Charts.WeilSheaf S F R) ⥤ Plus (Charts.WeilSheaf S F R) :=
  Φ ⋙ charts S F i ⋙ derivedRestriction _ R

instance (Q : 𝒬) : ((levelRestriction i R Φ).obj Q).CommShift ℤ :=
  inferInstanceAs (((derivedRestriction _ R).obj ((Φ.obj Q).toChart i)).CommShift ℤ)

instance (Q : 𝒬) : ((levelRestriction i R Φ).obj Q).IsTriangulated :=
  inferInstanceAs ((derivedRestriction _ R).obj ((Φ.obj Q).toChart i)).IsTriangulated

instance {Q Q' : 𝒬} (b : Q' ⟶ Q) : NatTrans.CommShift ((levelRestriction i R Φ).map b) ℤ :=
  inferInstanceAs
    (NatTrans.CommShift ((derivedRestriction _ R).map ((charts S F i).map (Φ.map b))) ℤ)

/-- The charts of the levels up to `i` have the same maps to a scheme of level `i` and to the same
scheme with a higher level. -/
theorem bijective_comp_chartsMap {i m : ℕ} (h : i ≤ m) (p : LisseEtale S F) {q : Chart S F}
    (hq : q.level ≤ i) :
    Function.Bijective fun f : q ⟶ p.toChart i ↦ f ≫ (chartsMap S F h).app p := by
  have h₁ (f : q ⟶ p.toChart i) : (f ≫ chartMap (𝟙 p) h).power = f.power := add_zero _
  have h₂ (f : q ⟶ p.toChart i) : (f ≫ chartMap (𝟙 p) h).translation = f.translation :=
    (congrArg (· * f.translation) (map_one _)).trans (one_mul _)
  refine ⟨fun f g (e : f ≫ chartMap (𝟙 p) h = g ≫ chartMap (𝟙 p) h) ↦ ?_, fun f ↦ ?_⟩
  · exact Chart.Hom.ext (congrArg Chart.Hom.algHom e :)
      ((h₁ f).symm.trans (congr(Chart.Hom.power $e).trans (h₁ g)))
      ((h₂ f).symm.trans (congr(Chart.Hom.translation $e).trans (h₂ g)))
  · let f' : q ⟶ p.toChart i := .mk (q := p.toChart i) f.algHom f.power f.algHom_frobenius
      f.translation f.translation_smul hq
    exact ⟨f', Chart.Hom.ext rfl (h₁ f') (h₂ f')⟩

theorem isIso_levelRestriction {C : Plus (Charts.WeilSheaf S F R)}
    (hC : ∀ (n : ℤ) {q : Chart S F}, i < q.level →
      IsZero (((Plus.homologyFunctor _ n).obj C).obj.obj (op q))) {m : ℕ} (h : i ≤ m)
    (p : LisseEtale S F) :
    IsIso (((derivedRestriction _ R).map ((chartsMap S F h).app p)).app C) :=
  isIso_derivedRestriction_map_app fun n q ↦
    (lt_or_ge i q.level).imp (hC n) (bijective_comp_chartsMap h p)

variable {i R} {N M : Plus (Charts.WeilSheaf S F R)}

/-- If for the complexes with raised levels the maps to a complex `M` vanish locally, then they do
so for the given complex. -/
theorem locallyOrthogonal_of_raisedLevels
    (h : ∀ i j, i ≤ j →
      locallyOrthogonal (levelRestriction i R Φ) M ((raisedLevels j R).mapDerivedPlus.obj N))
    (m : ℕ) : locallyOrthogonal (levelRestriction m R Φ) M N := by
  suffices h' : ∀ i ≤ m, locallyOrthogonal (levelRestriction m R Φ) M
      ((raisedLevels i R).mapDerivedPlus.obj N) by
    let e : raisedLevels 0 R ≅ 𝟭 (Charts.WeilSheaf S F R) :=
      Functor.sheafPushforwardContinuousId' (raiseZeroIso S F).symm _ _
    exact (locallyOrthogonal _ M).prop_of_iso
      ((NatIso.mapDerivedPlus e ≪≫ Functor.mapDerivedPlusId _).app N) (h' 0 m.zero_le)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact h m m le_rfl
  | of_succ i hi ih =>
    obtain ⟨C, g, δ, hΔ⟩ :=
      distinguished_cocone_triangle ((NatTrans.mapDerivedPlus (lowerLevels S F i R)).app N)
    have h₁ : locallyOrthogonal (levelRestriction i R Φ) M C :=
      (locallyOrthogonal (levelRestriction i R Φ) M).ext_of_isTriangulatedClosed₃ _ hΔ
        (h i (i + 1) i.le_succ) (h i i le_rfl)
    have h₂ : locallyOrthogonal (levelRestriction m R Φ) M C := fun n ↦
      (h₁ n).of_isIso (Functor.whiskerLeft Φ (Functor.whiskerRight (chartsMap S F hi.le) _)) fun Q ↦
        isIso_levelRestriction i R (isZero_sections_cone i R hΔ) hi.le (Φ.obj Q)
    exact (locallyOrthogonal (levelRestriction m R Φ) M).ext_of_isTriangulatedClosed₂ _ hΔ ih h₂

end WeightDuality
