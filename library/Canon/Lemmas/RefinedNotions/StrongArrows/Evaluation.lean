import Canon.Lemmas.InfinityCat.CoCartesianMarkedFibrewise
import Canon.Lemmas.RefinedNotions.StrongArrows.Basic

/-!
# The values of strong arrows at the vertices

A strong arrow of shape `(K, l)` has a value at every vertex of `K`, an object of the row at
`(0, …, 0)`. The strong arrows are the maps from `K` to the row `l`, over the pointed finite sets,
together with such values.

## Main results

* `RefinedNotions.exists_strongHom`: strong arrows from maps and values.
* `RefinedNotions.exists_strongHom_of_lift`: lifting problems for strong arrows with given values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite HigherCat InfinityCat Limits
open CartesianMonoidalCategory (fst snd lift)
open ComparisonTheorems.TCPresentation.StrongArrows

namespace RefinedNotions

section Vertices

variable {K T X : SSet.{u}}

/-- A family of maps indexed by the vertices of `K`, as one map. -/
noncomputable def vertexFamily (e : K _⦋0⦌ → (T ⟶ X)) :
    T ⟶ (ihom (vertexPart K : SSet.{u})).obj X :=
  MonoidalClosed.curry
    { app Δ := ↾fun x => (e (K.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x.1.1)).app Δ x.2
      naturality Δ Δ' θ := by
        ext ⟨⟨x, y, hy⟩, t⟩
        have h (k) : K.map (SimplexCategory.const ⦋0⦌ Δ'.unop k).op (K.map θ x) = y := by
          refine vertexPart_vertex ?_ k
          rw [hy, ← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp]
          rfl
        change (e (K.map _ (K.map θ x))).app Δ' (T.map θ t) =
          X.map θ ((e (K.map _ x)).app Δ t)
        rw [h, vertexPart_vertex hy, NatTrans.naturality_apply] }

/-- The vertices of `K` as vertices of the simplicial subset of degenerate simplices on them. -/
def vertexIn (v : K _⦋0⦌) : (vertexPart K : SSet.{u}) _⦋0⦌ :=
  ⟨v, v, by rw [Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _), op_id,
    Functor.map_id_apply]⟩

/-- The members of a family of maps indexed by the vertices. -/
theorem vertexFamily_evalVertex (e : K _⦋0⦌ → (T ⟶ X)) (v : K _⦋0⦌) :
    vertexFamily e ≫ evalVertex X (vertexIn v) = e v := by
  rw [comp_evalVertex, vertexFamily, MonoidalClosed.uncurry_curry]
  ext Δ t
  refine congrArg (fun w => (e w).app Δ t) ?_
  exact vertexPart_vertex (x := ((SSet.const v : T ⟶ K).app Δ t)) rfl 0

/-- Maps into the maps out of the vertices are determined by their values. -/
theorem vertexPart_hom_ext {f g : T ⟶ (ihom (vertexPart K : SSet.{u})).obj X}
    (h : ∀ v : K _⦋0⦌, f ≫ evalVertex X (vertexIn v) = g ≫ evalVertex X (vertexIn v)) : f = g := by
  refine MonoidalClosed.uncurry_injective ?_
  ext Δ ⟨⟨x, y, hy⟩, t⟩
  have e := congrArg (fun φ => φ.app Δ t) (h y)
  rw [comp_evalVertex, comp_evalVertex] at e
  have hx : (⟨x, y, hy⟩ : (vertexPart K : SSet.{u}).obj Δ) =
      (SSet.const (vertexIn y) : T ⟶ _).app Δ t := Subtype.ext hy
  rw [hx]
  exact e

/-- The value at a vertex of the restriction to the vertices. -/
theorem pre_vertexPart_evalVertex (v : K _⦋0⦌) :
    (MonoidalClosed.pre (vertexPart K).ι).app X ≫ evalVertex X (vertexIn v) = evalVertex X v :=
  SectionKan.pre_evalVertex _ _

/-- The value of a constant map at a vertex. -/
theorem curry_snd_evalVertex (v : K _⦋0⦌) :
    MonoidalClosed.curry (snd K X) ≫ evalVertex X v = 𝟙 X := by
  rw [comp_evalVertex, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]

variable {S P A B : SSet.{u}} {p : X ⟶ S} {a : P ⟶ (ihom (vertexPart K : SSet.{u})).obj X}
  {b : P ⟶ (ihom K).obj S} {q : (ihom K).obj X ⟶ P}

/-- A lifting problem for maps out of `K` with given values at the vertices. -/
theorem exists_lift_of_vertices
    (sq : IsPullback a b ((ihom _).map p) ((MonoidalClosed.pre (vertexPart K).ι).app S))
    (ha : q ≫ a = (MonoidalClosed.pre (vertexPart K).ι).app X) (hb : q ≫ b = (ihom K).map p)
    (i : A ⟶ B) (f : A ⟶ (ihom K).obj X) (c : B ⟶ (ihom K).obj S)
    (hf : f ≫ (ihom K).map p = i ≫ c) (e : K _⦋0⦌ → (B ⟶ X))
    (hi : ∀ v, i ≫ e v = f ≫ evalVertex X v) (he : ∀ v, e v ≫ p = c ≫ evalVertex S v)
    (hl : ∀ t : B ⟶ P, f ≫ q = i ≫ t → ∃ g, i ≫ g = f ∧ g ≫ q = t) :
    ∃ g : B ⟶ (ihom K).obj X, i ≫ g = f ∧ g ≫ (ihom K).map p = c ∧
      ∀ v, g ≫ evalVertex X v = e v := by
  have ht : vertexFamily e ≫ (ihom _).map p = c ≫ (MonoidalClosed.pre (vertexPart K).ι).app S :=
    vertexPart_hom_ext fun v => by
      rw [Category.assoc, map_evalVertex, ← Category.assoc, vertexFamily_evalVertex, Category.assoc,
        pre_vertexPart_evalVertex, he]
  obtain ⟨g, hg, hgt⟩ := hl (sq.lift _ c ht) (sq.hom_ext
    (by
      rw [Category.assoc, Category.assoc, ha, sq.lift_fst]
      refine vertexPart_hom_ext fun v => ?_
      rw [Category.assoc, Category.assoc, vertexFamily_evalVertex, hi, pre_vertexPart_evalVertex])
    (by rw [Category.assoc, Category.assoc, hb, sq.lift_snd, hf]))
  refine ⟨g, hg, by rw [← hb, ← Category.assoc, hgt, sq.lift_snd], fun v => ?_⟩
  rw [← pre_vertexPart_evalVertex, ← ha, ← Category.assoc, ← Category.assoc, hgt, sq.lift_fst,
    vertexFamily_evalVertex]

end Vertices

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

variable (𝒱) in
/-- The map from a row to the row at `(0, …, 0)` that sends a chain of cells to its start. -/
noncomputable def rowStart (l : Fin m → SimplexCategory) :
    𝒱.obj (op l) ⟶ 𝒱.obj (op (zeroIndex m)) :=
  𝒱.map (Quiver.Hom.op (fun _ => SimplexCategory.const _ _ 0 : zeroIndex m ⟶ l))

/-- The start of a chain of degenerate cells. -/
theorem map_toZero_rowStart (l : Fin m → SimplexCategory) :
    𝒱.map (toZero l).op ≫ rowStart 𝒱 l = 𝟙 _ := by
  rw [rowStart, ← 𝒱.map_comp, ← op_comp, hom_zeroIndex_ext (_ ≫ toZero l) (𝟙 _), op_id, 𝒱.map_id]

instance (l : Fin m → SimplexCategory) : Mono (𝒱.map (toZero l).op) :=
  mono_of_mono_fac (map_toZero_rowStart l)

variable (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (K : SSet.{u}) (l : Fin m → SimplexCategory)

/-- The value of strong arrows at a vertex. -/
noncomputable def strongEval (v : K _⦋0⦌) :
    (strongArrows π K l : SSet.{u}) ⟶ 𝒱.obj (op (zeroIndex m)) :=
  (strongArrows π K l).ι ≫ evalVertex _ v ≫ rowStart 𝒱 l

/-- The values of strong arrows, as degenerate cells of the row. -/
@[reassoc]
theorem strongEval_comp_map (v : K _⦋0⦌) :
    strongEval π K l v ≫ 𝒱.map (toZero l).op = (strongArrows π K l).ι ≫ evalVertex _ v := by
  ext Δ ⟨x, hx, hx'⟩
  obtain ⟨z, hz⟩ := iInf_le (fun v => (Subcomplex.range (𝒱.map (toZero l).op)).preimage
      (evalVertex (𝒱.obj (op l)) v)) v Δ hx'
  change (𝒱.map (toZero l).op).app Δ ((rowStart 𝒱 l).app Δ ((evalVertex _ v).app Δ x)) =
    (evalVertex _ v).app Δ x
  rw [← hz]
  exact congrArg (fun φ => (𝒱.map (toZero l).op).app Δ (φ.app Δ z)) (map_toZero_rowStart l)

/-- The degenerate cells lie over the pointed finite sets. -/
theorem map_toZero_comp_app :
    𝒱.map (toZero l).op ≫ (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) = π.app (op (zeroIndex m)) :=
  (π.naturality (toZero l).op).trans (Category.comp_id _)

variable {π K l}

/-- The strong arrows are constant over the pointed finite sets. -/
private theorem strongArrows_ι_map (v : K _⦋0⦌) :
    (strongArrows π K l).ι ≫ (ihom K).map (π.app (op l)) =
      ((strongArrows π K l).ι ≫ evalVertex (𝒱.obj (op l)) v ≫ π.app (op l)) ≫
        MonoidalClosed.curry (snd K NFin.{u}) := by
  have hv : MonoidalClosed.curry (snd K NFin.{u}) ≫ evalVertex NFin.{u} v = 𝟙 _ :=
    curry_snd_evalVertex v
  refine Eq.trans ?_ (congrArg (fun z => ((strongArrows π K l).ι ≫ z) ≫ _)
    (map_evalVertex (π.app (op l)) v))
  ext Δ ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hx.1
  change ((ihom K).map (π.app (op l))).app Δ x = (MonoidalClosed.curry (snd K NFin.{u})).app Δ
    ((evalVertex NFin.{u} v).app Δ (((ihom K).map (π.app (op l))).app Δ x))
  rw [← hz]
  exact congrArg (fun φ => (MonoidalClosed.curry (snd K NFin.{u})).app Δ (φ.app Δ z)) hv.symm

/-- The values of strong arrows lie over the pointed finite sets. -/
theorem strongEval_over (v₀ v : K _⦋0⦌) :
    strongEval π K l v ≫ (π.app (op (zeroIndex m)) : 𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u}) =
      strongProj π K l v₀ := by
  rw [← map_toZero_comp_app π l, strongEval_comp_map_assoc, strongProj_eq π K l v₀ v]
  rfl

/-- Maps into the strong arrows from their values. -/
theorem exists_strongHom {B : SSet.{u}} {g : B ⟶ (ihom K).obj (𝒱.obj (op l))} {w : B ⟶ NFin.{u}}
    {e : K _⦋0⦌ → (B ⟶ 𝒱.obj (op (zeroIndex m)))}
    (hg : g ≫ (ihom K).map (π.app (op l)) = w ≫ MonoidalClosed.curry (snd K NFin.{u}))
    (he : ∀ v, g ≫ evalVertex _ v = e v ≫ 𝒱.map (toZero l).op) :
    ∃ F : B ⟶ (strongArrows π K l : SSet.{u}), F ≫ (strongArrows π K l).ι = g ∧
      ∀ v, F ≫ strongEval π K l v = e v := by
  have hr : Subcomplex.range g ≤ strongArrows π K l := by
    refine le_inf ?_ (le_iInf fun v => ?_)
    · rintro Δ _ ⟨x, rfl⟩
      exact ⟨_, (congrArg (fun φ => φ.app Δ x) hg).symm⟩
    · rintro Δ _ ⟨x, rfl⟩
      exact ⟨_, (congrArg (fun φ => φ.app Δ x) (he v)).symm⟩
  refine ⟨Subcomplex.lift g hr, Subcomplex.lift_ι _ hr, fun v => ?_⟩
  rw [← cancel_mono (𝒱.map (toZero l).op), Category.assoc, strongEval_comp_map,
    Subcomplex.lift_ι_assoc, he]

/-- A lifting problem for strong arrows with given values at the vertices. -/
theorem exists_strongHom_of_lift {A B : SSet.{u}} (i : A ⟶ B)
    (f : A ⟶ (strongArrows π K l : SSet.{u})) (w : B ⟶ NFin.{u}) {v₀ : K _⦋0⦌}
    (hf : f ≫ strongProj π K l v₀ = i ≫ w)
    (e : K _⦋0⦌ → (B ⟶ 𝒱.obj (op (zeroIndex m)))) (hi : ∀ v, i ≫ e v = f ≫ strongEval π K l v)
    (he : ∀ v, e v ≫ π.app (op (zeroIndex m)) = w)
    {P : SSet.{u}} {a : P ⟶ (ihom (vertexPart K : SSet.{u})).obj (𝒱.obj (op l))}
    {b : P ⟶ (ihom K).obj NFin.{u}} {q : (ihom K).obj (𝒱.obj (op l)) ⟶ P}
    (sq : IsPullback a b ((ihom _).map (π.app (op l)))
      ((MonoidalClosed.pre (vertexPart K).ι).app NFin.{u}))
    (ha : q ≫ a = (MonoidalClosed.pre (vertexPart K).ι).app _)
    (hb : q ≫ b = (ihom K).map (π.app (op l)))
    (hl : ∀ t : B ⟶ P, (f ≫ (strongArrows π K l).ι) ≫ q = i ≫ t →
      ∃ g, i ≫ g = f ≫ (strongArrows π K l).ι ∧ g ≫ q = t) :
    ∃ F : B ⟶ (strongArrows π K l : SSet.{u}), i ≫ F = f ∧ F ≫ strongProj π K l v₀ = w ∧
      ∀ v, F ≫ strongEval π K l v = e v := by
  obtain ⟨g, hg, hgp, hge⟩ := exists_lift_of_vertices sq ha hb i (f ≫ (strongArrows π K l).ι)
    (w ≫ MonoidalClosed.curry (snd K NFin.{u}))
    ((congrArg (f ≫ ·) (strongArrows_ι_map v₀)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hf).trans (Category.assoc _ _ _))))
    (fun v => e v ≫ 𝒱.map (toZero l).op)
    (fun v => by rw [← Category.assoc, hi, Category.assoc, strongEval_comp_map, Category.assoc])
    (fun v => by
      rw [Category.assoc, Category.assoc, curry_snd_evalVertex, Category.comp_id]
      exact (congrArg (e v ≫ ·) (map_toZero_comp_app π l)).trans (he v)) hl
  obtain ⟨F, hF, hFe⟩ := exists_strongHom hgp hge
  refine ⟨F, ?_, ?_, hFe⟩
  · rw [← cancel_mono (strongArrows π K l).ι, Category.assoc, hF, hg]
  · rw [← strongEval_over v₀ v₀, ← Category.assoc, hFe]
    exact he v₀

end RefinedNotions
