import Canon.Lemmas.CategoryTheory.Adjunction.IsoUnit
import Canon.Lemmas.CategoryTheory.Adjunction.SquareExtension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ForgetGroup
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ModuleCharts
import Canon.Lemmas.WebsterWilliamson.Resolution.SpaceMap

/-!
# Descent of Weil sheaves from the space along a map with affine fibres

Let `φ : S → T` be a smooth map of quotient stacks with affine fibres that is injective on the
groups. A Weil sheaf on `S` whose inverse image on the space of `S` comes from the space of `T`
comes from `T`.

## Main definition

* `WebsterWilliamson.QuotientStack.chartSquare`: the square of the charts of `S`, `T` and their
  spaces.

## Main result

* `WebsterWilliamson.QuotientStack.exists_inverseImage_iso`
-/

open CategoryTheory Functor FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth)

/-- A map from a chart of the source to a chart of the target classifies the maps from all charts of
the source, if it has the universal property of a fibre product. -/
theorem bijective_chartMap_comp {c : Chart S F} {q : Chart T F} (ε : (chartMap hφ).obj c ⟶ q)
    (hε : ε.power = 0) (hl : q.level ≤ c.level)
    (h : ∀ {C : Type} [CommRing C] [Algebra k C] (f : q.ring →ₐ[k] C) (x : S.Points C)
      (t : T.Group C), t • φ.onPoints x = mapPoint f q.point →
        ∃! σ : (c.ring →ₐ[k] C) × S.Group C, σ.1.comp ε.algHom = f ∧
          σ.2 • x = mapPoint σ.1 c.point ∧ mapGroup σ.1 ε.translation * φ.onGroup C σ.2 = t)
    (z : Chart S F) : Function.Bijective fun f : z ⟶ c ↦ (chartMap hφ).map f ≫ ε := by
  refine ⟨fun f g e ↦ ?_, fun g ↦ ?_⟩
  · have := (h _ z.point _ ((chartMap hφ).map f ≫ ε).translation_smul).unique
      (y₁ := (f.algHom, f.translation)) (y₂ := (g.algHom, g.translation))
      ⟨rfl, f.translation_smul, rfl⟩
      ⟨congr(($e).algHom).symm, g.translation_smul, congr(($e).translation).symm⟩
    exact Chart.Hom.ext congr($this.1) (add_right_cancel congr(($e).power)) congr($this.2)
  · obtain ⟨⟨s, t⟩, ⟨h₁, h₂, h₃⟩, -⟩ := h g.algHom z.point g.translation g.translation_smul
    have hs (a : F) : s (algebraMap F c.ring ((Chart.frobenius k F ^ g.power) a)) =
        algebraMap F z.ring a := by
      refine Eq.trans ?_ ((congr($h₁ _)).trans (g.algHom_frobenius a))
      have := ε.algHom_frobenius ((Chart.frobenius k F ^ g.power) a)
      rw [hε, zpow_zero, AlgEquiv.one_apply] at this
      exact congrArg s this.symm
    exact ⟨.mk s g.power hs t h₂ (g.level_le.trans hl), Chart.Hom.ext h₁ (by simp [hε]; rfl) h₃⟩

/-- If the fibres of a map are affine, then the fibre products with the charts of the target are
charts of the source. -/
theorem exists_chartAdjunction (hu : ∀ (A : Type) [CommRing A] [Algebra k A] (y : T.Points A),
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra A B) (_ : IsScalarTower k A B)
      (x : S.Points B), Algebra.FiniteType A B ∧ φ.IsUniversal y x 1) :
    ∃ v : Chart T F ⥤ Chart S F, Nonempty (chartMap hφ ⊣ v) := by
  have key (q : Chart T F) : ∃ (c : Chart S F) (ε : (chartMap hφ).obj c ⟶ q),
      ∀ z, Function.Bijective fun f : z ⟶ c ↦ (chartMap hφ).map f ≫ ε := by
    obtain ⟨B, _, _, _, _, x, _, hx⟩ := hu q.ring q.point
    let : Algebra F B := Algebra.compHom B (algebraMap F q.ring)
    have : IsScalarTower F q.ring B := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k F B := .of_algebraMap_eq fun c ↦
      (IsScalarTower.algebraMap_apply k q.ring B c).trans
        (congrArg _ (IsScalarTower.algebraMap_apply k F q.ring c))
    have : Algebra.FiniteType F B := .trans (S := q.ring) inferInstance inferInstance
    exact ⟨hx.chart, hx.projection hφ, hx.bijective_projection hφ⟩
  choose v ε hε using key
  exact ⟨_, ⟨chartAdjunction hφ ε hε⟩⟩

variable [S.IsAlgebraic] [T.IsAlgebraic] (hφ' : φ.onSpace.IsSmooth)

/-- A chart of the space of the source gives a chart of the target in two ways, by the source and by
the space of the target. -/
def chartSquare : chartMap (F := F) S.isSmooth_fromSpace ⋙ chartMap hφ ≅
    chartMap hφ' ⋙ chartMap T.isSmooth_fromSpace :=
  NatIso.ofComponents (fun _ ↦ .refl _) fun {p q} f ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact Chart.Hom.ext rfl rfl (map_one (φ.onGroup p.ring))

variable (hu : ∀ (A : Type) [CommRing A] [Algebra k A] (y : T.Points A),
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra A B) (_ : IsScalarTower k A B)
      (x : S.Points B), Algebra.FiniteType A B ∧ φ.IsUniversal y x 1)
  (hφi : ∀ (C : Type) [CommRing C] [Algebra k C], Function.Injective (φ.onGroup C))

include hu hφi

/-- The fibre product of a chart of the space of the target with the space of the source is the
fibre product of the chart with the source. -/
theorem exists_chart_isUniversal (q : Chart T.spaceStack F) : ∃ (c : Chart S.spaceStack F)
    (ε : (chartMap hφ').obj c ⟶ q),
    (∀ z, Function.Bijective fun f : z ⟶ c ↦ (chartMap hφ').map f ≫ ε) ∧
      ∀ z, Function.Bijective fun f : z ⟶ (chartMap S.isSmooth_fromSpace).obj c ↦
        (chartMap hφ).map f ≫ (chartSquare hφ hφ').hom.app c ≫
          (chartMap T.isSmooth_fromSpace).map ε := by
  obtain ⟨B, _, _, _, _, x, _, hx⟩ := hu q.ring q.point
  let : Algebra F B := Algebra.compHom B (algebraMap F q.ring)
  have : IsScalarTower F q.ring B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k F B := .of_algebraMap_eq fun c ↦
    (IsScalarTower.algebraMap_apply k q.ring B c).trans
      (congrArg _ (IsScalarTower.algebraMap_apply k F q.ring c))
  have : Algebra.FiniteType F B := .trans (S := q.ring) inferInstance inferInstance
  have hx' := hx.onSpace hφi
  refine ⟨hx'.chart, hx'.projection hφ', hx'.bijective_projection hφ',
    bijective_chartMap_comp hφ _ (zero_add _) le_rfl fun f x' t h' ↦ ?_⟩
  have h₁ : ((chartSquare hφ hφ').hom.app hx'.chart ≫
      (chartMap T.isSmooth_fromSpace).map (hx'.projection hφ')).translation = 1 :=
    (mul_one _).trans (map_one _)
  rw [h₁]
  exact hx.existsUnique f x' t h'

/-- A Weil sheaf on the source comes from the target, if its inverse image on the space comes from a
sheaf on the space of the target that is the direct image of its inverse image. -/
theorem exists_inverseImage_iso {R : Type} [CommRing R] {W : Charts.WeilSheaf S F R}
    {U : Charts.WeilSheaf T.spaceStack F R}
    (e : (inverseImage S.isSmooth_fromSpace R).obj W ≅ (inverseImage hφ' R).obj U)
    (hU : IsIso ((Adjunction.ofIsLeftAdjoint (inverseImage hφ' R)).unit.app U)) :
    ∃ V : Charts.WeilSheaf T F R, Nonempty ((inverseImage hφ R).obj V ≅ W) ∧
      Nonempty ((inverseImage T.isSmooth_fromSpace R).obj V ≅ U) := by
  obtain ⟨v, ⟨adj⟩⟩ := exists_chartAdjunction (F := F) hφ hu
  obtain ⟨v', ⟨adj'⟩⟩ := exists_chartAdjunction (F := F) hφ' fun A _ _ y ↦
    let ⟨B, i₁, i₂, i₃, i₄, x, h, h'⟩ := hu A y
    ⟨B, i₁, i₂, i₃, i₄, x, h, h'.onSpace hφi⟩
  let γ : TwoSquare (chartMap S.isSmooth_fromSpace) (chartMap hφ') (chartMap hφ)
    (chartMap T.isSmooth_fromSpace) := .mk _ _ _ _ (chartSquare (F := F) hφ hφ').hom
  have hγ (y) : IsIso ((mateEquiv adj' adj γ).app y) := by
    obtain ⟨c, ε, h, h'⟩ := exists_chart_isUniversal hφ hφ' hu hφi y
    exact isIso_mateEquiv_app adj adj' γ h h'
  have hU' (y) : IsIso (U.obj.map (adj'.counit.app y).op) := by
    have : IsIso ((adjointSectionsAdjunction R adj').unit.app U) :=
      Adjunction.isIso_unit_app_of_fullyFaithful _ (.ofIsLeftAdjoint _) (T := 𝟭 _) (U := 𝟭 _)
        (rightUnitor _ ≪≫ (leftUnitor _).symm) hU
    have : IsIso ((sheafToPresheaf _ _).map ((adjointSectionsAdjunction R adj').unit.app U)) :=
      inferInstance
    exact (NatTrans.isIso_iff_isIso_app _).1 this (.op y)
  let i := (sheafToPresheaf _ _).mapIso e
  have : IsIso ((sheafToPresheaf _ _).map ((adjointSectionsAdjunction R adj).counit.app W)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun p ↦
      have ⟨_, ⟨h⟩⟩ := exists_retract_chart S p.unop
      isIso_map_unit adj adj' γ i hU' hγ h
  have : IsIso ((adjointSectionsAdjunction R adj).counit.app W) :=
    isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  obtain ⟨j⟩ := nonempty_iso_of_mate adj adj' γ i hU' hγ
  exact ⟨(adjointSections R adj).obj W, ⟨asIso ((adjointSectionsAdjunction R adj).counit.app W)⟩,
    ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso j⟩⟩

end WebsterWilliamson.QuotientStack
