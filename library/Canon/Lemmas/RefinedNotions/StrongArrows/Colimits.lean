import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackColimit
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.RefinedNotions.StrongArrows.Evaluation

/-!
# Colimits of strong arrows

Let `L` be a simplicial set such that the infinity-category underlying the row at `(0, …, 0)` has
colimits of shape `L` and the degenerate cells of the row `l` preserve them. Then the strong arrows
of shape `(K, l)` have colimits of shape `L`, computed at the vertices of `K`.

## Main results

* `RefinedNotions.isColimitCocone_strong`
* `RefinedNotions.exists_isColimitCocone_strong`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite HigherCat InfinityCat Limits
open CartesianMonoidalCategory (fst snd lift)
open ComparisonTheorems.TCPresentation.StrongArrows

namespace RefinedNotions

attribute [local instance] quasicategory_fibre

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {K : SSet.{u}} {l : Fin m → SimplexCategory}

/-- The value at a vertex, between the underlying infinity-categories. -/
noncomputable def vertexValue (v₀ v : K _⦋0⦌) : (underlying (strongProj π K l v₀) : SSet.{u}) ⟶
    (underlying (π.app (op (zeroIndex m)) : 𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u}) : SSet.{u}) :=
  InfinityCat.fibreMap (strongEval π K l v) (strongEval_over v₀ v) _

/-- The value at a vertex, among all strong arrows. -/
theorem vertexValue_ι (v₀ v : K _⦋0⦌) : vertexValue (π := π) (l := l) v₀ v ≫ (underlying _).ι =
    (underlying _).ι ≫ strongEval π K l v :=
  Subcomplex.lift_ι _ (InfinityCat.range_fibre_le _ (strongEval_over v₀ v) _)

/-- The strong arrows are constant over the pointed finite sets. -/
private theorem strongArrows_ι_map (v : K _⦋0⦌) :
    (strongArrows π K l).ι ≫ (ihom K).map (π.app (op l)) =
      ((strongArrows π K l).ι ≫ evalVertex (𝒱.obj (op l)) v ≫ π.app (op l)) ≫
        MonoidalClosed.curry (snd K NFin.{u}) := by
  have hv : MonoidalClosed.curry (snd K NFin.{u}) ≫ evalVertex NFin.{u} v = 𝟙 _ := by
    rw [comp_evalVertex, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]
  refine Eq.trans ?_ (congrArg (fun z => ((strongArrows π K l).ι ≫ z) ≫ _)
    (map_evalVertex (π.app (op l)) v))
  ext Δ ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hx.1
  change ((ihom K).map (π.app (op l))).app Δ x = (MonoidalClosed.curry (snd K NFin.{u})).app Δ
    ((evalVertex NFin.{u} v).app Δ (((ihom K).map (π.app (op l))).app Δ x))
  rw [← hz]
  exact congrArg (fun φ => (MonoidalClosed.curry (snd K NFin.{u})).app Δ (φ.app Δ z)) hv.symm

/-- Strong arrows as maps from `K` to the infinity-category underlying a row. -/
theorem exists_underlyingMap (v₀ : K _⦋0⦌) : ∃ b : (underlying (strongProj π K l v₀) : SSet.{u}) ⟶
    (ihom K).obj (underlying (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) : SSet.{u}),
      b ≫ (ihom K).map (underlying _).ι = (underlying _).ι ≫ (strongArrows π K l).ι := by
  let g := (underlying (strongProj π K l v₀)).ι ≫ (strongArrows π K l).ι
  have h : g ≫ (ihom K).map (π.app (op l)) =
      SSet.const (NFin.pt 1) ≫ MonoidalClosed.curry (snd K NFin.{u}) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (strongArrows_ι_map v₀)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (fibre_ι_comp _ _))))
  have h' : MonoidalClosed.uncurry g ≫ π.app (op l) = SSet.const (NFin.pt 1) := by
    refine (MonoidalClosed.uncurry_natural_right _ _).symm.trans ?_
    refine (congrArg MonoidalClosed.uncurry h).trans ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    exact (CartesianMonoidalCategory.whiskerLeft_snd _ _).trans (comp_const _ _)
  refine ⟨MonoidalClosed.curry (Subcomplex.lift _ (range_le_fibre _ _ _ h')), ?_⟩
  rw [← MonoidalClosed.curry_natural_right, Subcomplex.lift_ι, MonoidalClosed.curry_uncurry]

variable {G : (underlying (π.app (op (zeroIndex m)) : 𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u}) :
    SSet.{u}) ⟶ (underlying (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) : SSet.{u})}
  (hG : G ≫ (underlying _).ι = (underlying _).ι ≫ 𝒱.map (toZero l).op)

include hG

variable {v₀ : K _⦋0⦌} {b : (underlying (strongProj π K l v₀) : SSet.{u}) ⟶
    (ihom K).obj (underlying (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) : SSet.{u})}
  (hb : b ≫ (ihom K).map (underlying _).ι = (underlying _).ι ≫ (strongArrows π K l).ι)

include hb

/-- The values of strong arrows, as maps from `K` to the infinity-category underlying a row. -/
theorem underlyingMap_evalVertex (v : K _⦋0⦌) : b ≫ evalVertex _ v = vertexValue v₀ v ≫ G := by
  rw [← cancel_mono (underlying (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u})).ι, Category.assoc,
    Category.assoc, hG, ← Category.assoc _ _ (𝒱.map _), vertexValue_ι, Category.assoc,
    strongEval_comp_map, ← map_evalVertex, ← Category.assoc, hb, Category.assoc]

/-- The infinity-category underlying the strong arrows consists of the maps from `K` to the one
underlying the row `l`, with values in the one underlying the row at `(0, …, 0)`. -/
theorem isPullback_underlying :
    IsPullback (vertexFamily (vertexValue v₀)) b ((ihom _).map G)
      ((MonoidalClosed.pre (vertexPart K).ι).app _) := by
  let p₀ : 𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u} := π.app (op (zeroIndex m))
  let p : 𝒱.obj (op l) ⟶ NFin.{u} := π.app (op l)
  have hmono {T : SSet.{u}} {t t' : T ⟶ (underlying (strongProj π K l v₀) : SSet.{u})}
      (h : t ≫ b = t' ≫ b) : t = t' := by
    rw [← cancel_mono (underlying (strongProj π K l v₀)).ι, ← cancel_mono (strongArrows π K l).ι,
      Category.assoc, Category.assoc, ← hb, ← Category.assoc, h, Category.assoc]
  have H (T : SSet.{u}) (x : T ⟶ (ihom (vertexPart K : SSet.{u})).obj (underlying p₀ : SSet.{u}))
      (y : T ⟶ (ihom K).obj (underlying p : SSet.{u}))
      (hxy : x ≫ (ihom _).map G = y ≫ (MonoidalClosed.pre (vertexPart K).ι).app _) :
      ∃ t : T ⟶ (underlying (strongProj π K l v₀) : SSet.{u}),
        t ≫ vertexFamily (vertexValue v₀) = x ∧ t ≫ b = y := by
    have hv (v : K _⦋0⦌) : (x ≫ evalVertex _ (vertexIn v)) ≫ G = y ≫ evalVertex _ v := by
      rw [Category.assoc, ← map_evalVertex, ← Category.assoc, hxy, Category.assoc,
        pre_vertexPart_evalVertex]
    obtain ⟨F, hF, hFe⟩ := exists_strongHom (π := π) (g := y ≫ (ihom K).map (underlying p).ι)
      (w := SSet.const (NFin.pt 1))
      (e := fun v => (x ≫ evalVertex _ (vertexIn v)) ≫ (underlying p₀).ι) (by
        refine (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (((ihom K).map_comp _ _).symm.trans
          (congrArg (ihom K).map (fibre_ι_comp p _)))).trans ?_)
        refine MonoidalClosed.uncurry_injective ?_
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry, comp_const]
        exact ((CartesianMonoidalCategory.whiskerLeft_snd _ _).trans (comp_const _ _)).symm)
      fun v => by
        rw [Category.assoc, map_evalVertex, ← Category.assoc, ← hv, Category.assoc, hG,
          Category.assoc, Category.assoc, Category.assoc]
    have hF₀ : F ≫ strongProj π K l v₀ = SSet.const (NFin.pt 1) := by
      rw [← strongEval_over v₀ v₀, ← Category.assoc, hFe, Category.assoc]
      exact (congrArg (_ ≫ ·) (fibre_ι_comp p₀ _)).trans (comp_const _ _)
    let t : T ⟶ (underlying (strongProj π K l v₀) : SSet.{u}) :=
      Subcomplex.lift F (range_le_fibre _ _ _ hF₀)
    have ht : t ≫ (underlying (strongProj π K l v₀)).ι = F := Subcomplex.lift_ι _ _
    refine ⟨t, vertexPart_hom_ext fun v => ?_, ?_⟩
    · rw [Category.assoc, vertexFamily_evalVertex, ← cancel_mono (underlying p₀).ι, Category.assoc,
        vertexValue_ι, ← Category.assoc, ht, hFe]
    · rw [← cancel_mono ((ihom K).map (underlying p).ι), Category.assoc, hb, ← Category.assoc, ht,
        hF]
  refine ⟨⟨vertexPart_hom_ext fun v => ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (H _ _ _ s.condition).choose) (fun s => (H _ _ _ s.condition).choose_spec.1)
    (fun s => (H _ _ _ s.condition).choose_spec.2)
    fun s t _ h => hmono (h.trans (H _ _ _ s.condition).choose_spec.2.symm)⟩⟩
  rw [Category.assoc, map_evalVertex, ← Category.assoc, vertexFamily_evalVertex, Category.assoc,
    pre_vertexPart_evalVertex, underlyingMap_evalVertex hG hb]

omit hb

omit hG in
/-- A colimit cocone along a map that factors. -/
theorem isColimitCocone_comp_comp {L P X Y : SSet.{u}} {h : L ⊗ Δ[1] ⟶ P} {x : P _⦋0⦌} {a : P ⟶ X}
    {c : X ⟶ Y} {f : P ⟶ Y} (e : a ≫ c = f) (H : IsColimitCocone (h ≫ f) (f.app _ x)) :
    IsColimitCocone ((h ≫ a) ≫ c) (c.app _ (a.app _ x)) := by
  subst e
  rwa [Category.assoc]

variable (hπ : ∀ l, IsCoCartesianFibration (π.app l : 𝒱.obj l ⟶ NFin.{u})) {L : SSet.{u}}
  (hGL : PreservesColimitsOfShape L G)

include hπ hGL

/-- A cocone of strong arrows is a colimit cocone if its values at the vertices are. -/
theorem isColimitCocone_strong {h : L ⊗ Δ[1] ⟶ (underlying (strongProj π K l v₀) : SSet.{u})}
    {x : (underlying (strongProj π K l v₀) : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hv : ∀ v, IsColimitCocone (h ≫ vertexValue v₀ v) ((vertexValue v₀ v).app _ x)) :
    IsColimitCocone h x := by
  obtain ⟨b, hb⟩ := exists_underlyingMap (π := π) (l := l) v₀
  have sq := isPullback_underlying hG hb
  have h' (l) : InnerFibration (π.app l : 𝒱.obj l ⟶ NFin.{u}) := (hπ l).1
  have hv' (v : K _⦋0⦌) : IsColimitCocone (h ≫ vertexValue v₀ v ≫ G)
      ((vertexValue v₀ v ≫ G).app _ x) := by
    rw [← Category.assoc]
    exact hGL _ _ (hv v)
  refine IsColimitCocone.of_isPullback_innerFibration sq hx
    (isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hx) fun k =>
      isColimitCocone_comp_comp (vertexFamily_evalVertex (vertexValue v₀) k.1) (hv k.1))
    (isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hx) fun k =>
      isColimitCocone_comp_comp (underlyingMap_evalVertex hG hb k) (hv' k))
    (isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ (ι₁_comp_comp_eq_const _ hx)) fun k =>
      isColimitCocone_comp_comp (pre_vertexPart_evalVertex k.1)
        (isColimitCocone_comp_comp (underlyingMap_evalVertex hG hb k.1) (hv' k.1)))

/-- Diagrams of strong arrows have colimits, computed at the vertices. -/
theorem exists_isColimitCocone_strong (hL : HasColimitsOfShape L
      (underlying (π.app (op (zeroIndex m)) : 𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u}) : SSet.{u}))
    (f : L ⟶ (underlying (strongProj π K l v₀) : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (underlying (strongProj π K l v₀) : SSet.{u}))
      (x : (underlying (strongProj π K l v₀) : SSet.{u}) _⦋0⦌), ι₀ ≫ h = f ∧ IsColimitCocone h x ∧
        ∀ v, IsColimitCocone (h ≫ vertexValue v₀ v) ((vertexValue v₀ v).app _ x) := by
  obtain ⟨b, hb⟩ := exists_underlyingMap (π := π) (l := l) v₀
  have sq := isPullback_underlying hG hb
  have h' (l) : InnerFibration (π.app l : 𝒱.obj l ⟶ NFin.{u}) := (hπ l).1
  obtain ⟨h₁, x₁, hp₁, hh₁, hv₁⟩ := exists_isColimitCocone_evalAt
    (f ≫ vertexFamily (vertexValue v₀)) fun k => by
      obtain ⟨c, y, hc, hcy⟩ := hL (f ≫ vertexValue v₀ k.1)
      refine ⟨c, y, hc.trans ?_, hcy⟩
      exact (congrArg (f ≫ ·) (vertexFamily_evalVertex (vertexValue v₀) k.1)).symm.trans
        (Category.assoc _ _ _).symm
  obtain ⟨h₂, x₂, hp₂, hh₂, hv₂⟩ := exists_isColimitCocone_evalAt (f ≫ b) fun k => by
    obtain ⟨c, y, hc, hcy⟩ := hL (f ≫ vertexValue v₀ k)
    refine ⟨c ≫ G, G.app _ y, ?_, hGL _ _ hcy⟩
    rw [← Category.assoc, hc, Category.assoc, ← underlyingMap_evalVertex hG hb, Category.assoc]
    rfl
  obtain ⟨h, x, hf, hh, rfl, rfl, -⟩ := exists_isColimitCocone_pullback
    (isIsofibration_pre (vertexPart K).ι) sq f hp₁ hh₁
    (isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hh₁.choose) fun k =>
      isColimitCocone_comp_comp (map_evalVertex G k) (by
        rw [← Category.assoc]
        exact hGL _ _ (hv₁ k))) hp₂ hh₂
    (isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hh₂.choose) fun k =>
      isColimitCocone_comp_comp (pre_vertexPart_evalVertex k.1) (hv₂ k.1))
  refine ⟨h, x, hf, hh, fun v => ?_⟩
  rw [← vertexFamily_evalVertex (vertexValue v₀) v, ← Category.assoc]
  exact hv₁ (vertexIn v)

end RefinedNotions
