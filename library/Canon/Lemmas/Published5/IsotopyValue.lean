/-
The values of data on marked surfaces at embeddings and at isotopies.
-/
import Canon.Lemmas.FactorizationHomology.MarkedLift
import Canon.Lemmas.PrOperad.CellMap.Sides
import Canon.Lemmas.PrOperad.Reading.Laws
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Values at isotopies

The simplices of marked surfaces are the part of the nerve given by the embeddings that cover the
marked points.

* `Published5.coversMarks_path`: an isotopy of embeddings preserves this property.
* `Published5.embeddingValue`, `Published5.compositeValue`, `Published5.isotopyValue`: the values of
  data on marked surfaces at embeddings, at two composable embeddings and at isotopies.
-/

universe u w

open CategoryTheory Simplicial Opposite
open FactorizationHomology FactorizationHomology.MarkedPointSurface FactorizationHomology.Bridge
open InfinityCat InfinityCat.OperadicNerve PrTensor CellMap

noncomputable section

namespace Published5

theorem coversMarks_comp {A B C : Families.{u}} {F : A ⟶ B} {G : B ⟶ C} (hF : CoversMarks F)
    (hG : CoversMarks G) : CoversMarks (F ≫ G) := fun l q hq => by
  obtain ⟨j, g, hg, y, rfl⟩ := hG l q hq
  obtain ⟨i, f, hf, x, rfl⟩ := hF j y ((g.2 y).1 hq)
  exact ⟨i, f ≫ g, (Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨j, f, g, hf, hg, rfl⟩, x, rfl⟩

/-- Covering the marked points, as a property of morphisms. -/
def covering : MorphismProperty Families.{u} :=
  fun _ _ F => CoversMarks F

instance : covering.{u}.IsMultiplicative where
  id_mem X := coversMarks_id X
  comp_mem _ _ hF hG := coversMarks_comp hF hG

/-- The morphisms that cover the marked points have the topology of all morphisms. -/
instance (A B : WideSubcategory covering.{u}) : TopologicalSpace (A ⟶ B) :=
  .induced (fun F => F.hom) inferInstance

theorem continuous_hom (A B : WideSubcategory covering.{u}) :
    Continuous fun F : A ⟶ B => F.hom :=
  continuous_induced_dom

/-- The simplices of marked surfaces as a part of the nerve. -/
def coveringPart : NervePart MarkedPointSurface.forget.{w + 1} MarkedPointSurface.continuous_comp
    (WideSubcategory covering.{w + 1}) where
  toFam := wideSubcategoryInclusion _
  continuous_map := continuous_hom
  continuous_comp A B C := continuous_induced_rng.2 ((Fam.continuous_comp_hom _ _ _).comp
    (((continuous_hom A B).comp continuous_fst).prodMk ((continuous_hom B C).comp continuous_snd)))
  mem _ := True
  sub := Mkd2Op.coveringSubcomplex
  vertex_mem _ := Mkd2Op.mem_zero _
  edge_mem _ _ f := Mkd2Op.edge_mem _ f.property
  triangle_mem _ _ _ f g h γ := Mkd2Op.triangle_mem γ f.property g.property h.property
  tetrahedron_mem s hs e := by
    have h : ¬ Function.Surjective e.toOrderHom := fun h => by
      simpa using Fintype.card_le_of_surjective _ h
    obtain ⟨l, e', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective e h
    have := hs l e'
    rwa [SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp] at this

/-- The value of a component at a point of its source. -/
def componentValue {A B : Families.{u}} {i : Fin A.1} (x : (A.2 i).surface) :
    Fam.Component A B i → PUnit.{u + 1} ⊕ Σ j : Fin B.1, (B.2 j).surface :=
  Sum.map id (Sigma.map id fun _ f => MarkedPointSurface.forget.map f x)

theorem continuous_componentValue {A B : Families.{u}} {i : Fin A.1} (x : (A.2 i).surface) :
    Continuous (componentValue (B := B) x) := by
  refine continuous_id.sumMap (Continuous.sigma_map fun j => ?_)
  exact (continuous_eval_const (F := C((A.2 i).surface, (B.2 j).surface)) x).comp
    (continuous_subtype_val.comp continuous_subtype_val)

/-- An embedding that covers the marked points still does so after an isotopy. -/
theorem coversMarks_path {A B : Families.{u}} {F F' : A ⟶ B} (hF : CoversMarks F) (γ : Path F F')
    (t : unitInterval) : CoversMarks (γ t) := fun j q hq => by
  obtain ⟨i, f, hf, x, hx⟩ := hF j q hq
  have hγ : Continuous fun t => componentValue (B := B) x ((γ t).1 i) :=
    (continuous_componentValue x).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp γ.continuous))
  have hm : x ∈ (A.2 i).marks := (f.2 x).1 (hx ▸ hq)
  let T : Set (PUnit.{u + 1} ⊕ Σ j : Fin B.1, (B.2 j).surface) :=
    Set.range (Sum.map id (Sigma.map id fun j (y : (B.2 j).marks) => y.1))
  have hd : IsDiscrete T := (Set.finite_range _).isDiscrete
  have hT : ∀ t, componentValue (B := B) x ((γ t).1 i) ∈ T := fun t => by
    rcases (γ t).1 i with c | ⟨j', f'⟩
    · exact ⟨Sum.inl c, rfl⟩
    · exact ⟨Sum.inr ⟨j', _, (f'.2 x).2 hm⟩, rfl⟩
  have h : componentValue (B := B) x ((γ t).1 i) = Sum.inr ⟨j, q⟩ := by
    refine (isPreconnected_univ.constant_of_mapsTo hd hγ.continuousOn (fun t _ => hT t)
      (Set.mem_univ t) (Set.mem_univ 0)).trans ?_
    rw [γ.source, hf]
    exact congrArg (fun y => Sum.inr (⟨j, y⟩ : Σ j : Fin B.1, (B.2 j).surface)) hx
  rcases e : (γ t).1 i with c | ⟨j', f'⟩
  · rw [e] at h
    exact absurd h (by simp [componentValue])
  · rw [e] at h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨i, f', e, x, eq_of_heq h⟩

/-- Isotopic embeddings of families have the same map of indices. -/
theorem index_eq_of_path {A B : Families.{u}} {F F' : A ⟶ B} (γ : Path F F') :
    Fam.Hom.index F = Fam.Hom.index F' := by
  simpa using ((Fam.isLocallyConstant_hom_index A B).comp_continuous
    γ.continuous).apply_eq_of_preconnectedSpace 0 1

/-- An isotopy between two embeddings that cover the marked points, in the space of such embeddings.
-/
def liftPath {A B : WideSubcategory covering.{u}} {F F' : A ⟶ B} (γ : Path F.hom F'.hom) :
    Path F F' where
  toFun t := ⟨γ t, coversMarks_path F.property γ t⟩
  continuous_toFun := continuous_induced_rng.2 γ.continuous
  source' := InducedWideCategory.Hom.ext γ.source
  target' := InducedWideCategory.Hom.ext γ.target

theorem liftPath_trans {A B : WideSubcategory covering.{u}} {F F' F'' : A ⟶ B}
    (γ : Path F.hom F'.hom) (γ' : Path F'.hom F''.hom) :
    liftPath (γ.trans γ') = (liftPath γ).trans (liftPath γ') := by
  refine Path.ext (funext fun t => InducedWideCategory.Hom.ext ?_)
  change (γ.trans γ') t = _
  rw [Path.trans_apply, Path.trans_apply]
  split <;> rfl

variable {k : Type w} [CommRing k]

section

variable (D : CellMap k (Mkd2Op.{w + 1}).1) {A B C : Families.{w + 1}} {F : A ⟶ B} {G : B ⟶ C}
  (hF : CoversMarks F) (hG : CoversMarks G)

/-- The value of data on marked surfaces at an embedding that covers the marked points. -/
def embeddingValue (hF : CoversMarks F) : D.obj ⟨vertex A, Mkd2Op.mem_zero _⟩ ⟶
    D.obj ⟨vertex B, Mkd2Op.mem_zero _⟩ :=
  readHom (P := coveringPart) D (X := ⟨⟨A⟩, trivial⟩) (Y := ⟨⟨B⟩, trivial⟩) ⟨F, hF⟩

/-- The value at a composite compared with the composite of the values. -/
def compositeValue : embeddingValue D (coversMarks_comp hF hG) ⟶
    embeddingValue D hF ≫ embeddingValue D hG :=
  readComp (P := coveringPart) D (X := ⟨⟨A⟩, trivial⟩) (Y := ⟨⟨B⟩, trivial⟩) (Z := ⟨⟨C⟩, trivial⟩)
    ⟨F, hF⟩ ⟨G, hG⟩ _ rfl

/-- The value at an isotopy. -/
def isotopyValue {H H' : A ⟶ C} (hH : CoversMarks H) (hH' : CoversMarks H') (γ : Path H H') :
    embeddingValue D hH ⟶ embeddingValue D hH' :=
  readPath (P := coveringPart) D (X := ⟨⟨A⟩, trivial⟩) (Y := ⟨⟨C⟩, trivial⟩)
    (liftPath (F := ⟨H, hH⟩) (F' := ⟨H', hH'⟩) γ)

theorem isotopyValue_refl {H : A ⟶ C} (hH : CoversMarks H) :
    isotopyValue D hH hH (Path.refl H) = 𝟙 _ :=
  readPath_refl (P := coveringPart) D (X := ⟨⟨A⟩, trivial⟩) (Y := ⟨⟨C⟩, trivial⟩) ⟨H, hH⟩

theorem isotopyValue_trans {H H' H'' : A ⟶ C} (hH : CoversMarks H) (hH' : CoversMarks H')
    (hH'' : CoversMarks H'') (γ : Path H H') (γ' : Path H' H'') :
    isotopyValue D hH hH'' (γ.trans γ') =
      isotopyValue D hH hH' γ ≫ isotopyValue D hH' hH'' γ' :=
  (congrArg _ (liftPath_trans (F := ⟨H, hH⟩) (F' := ⟨H', hH'⟩) (F'' := ⟨H'', hH''⟩) γ γ')).trans
    (readPath_trans (P := coveringPart) D (X := ⟨⟨A⟩, trivial⟩) (Y := ⟨⟨C⟩, trivial⟩) _ _)

/-- Homotopic isotopies have the same value. -/
theorem isotopyValue_congr {H H' : A ⟶ C} (hH : CoversMarks H) (hH' : CoversMarks H')
    {γ γ' : Path H H'} (h : γ.Homotopic γ') :
    isotopyValue D hH hH' γ = isotopyValue D hH hH' γ' := by
  obtain ⟨K⟩ := h
  exact readPath_congr (P := coveringPart) D (X := ⟨⟨A⟩, trivial⟩) (Y := ⟨⟨C⟩, trivial⟩) ⟨{
    toFun := fun p => ⟨K p, coversMarks_path hH (K.eval p.1) p.2⟩
    continuous_toFun := continuous_induced_rng.2 K.continuous
    map_zero_left := fun t => InducedWideCategory.Hom.ext (K.apply_zero t)
    map_one_left := fun t => InducedWideCategory.Hom.ext (K.apply_one t)
    prop' := fun s t ht => InducedWideCategory.Hom.ext (K.prop s t ht) }⟩

/-- The value at an identity is an identity. -/
theorem embeddingValue_id (A : Families.{w + 1}) : embeddingValue D (coversMarks_id A) = 𝟙 _ :=
  readHom_id (P := coveringPart) D (X := ⟨⟨A⟩, trivial⟩)

/-- The value at an isotopy of the second of two embeddings. -/
theorem isotopyValue_precomp {G' : B ⟶ C} (hG' : CoversMarks G') (β : Path G G') :
    isotopyValue D (coversMarks_comp hF hG) (coversMarks_comp hF hG')
        (pathPrecomp Fam.continuous_comp_hom F β rfl rfl) ≫ compositeValue D hF hG' =
      compositeValue D hF hG ≫ PrOp.Fam.whiskerLeft (embeddingValue D hF)
        (isotopyValue D hG hG' β) :=
  readComp_natural_right (P := coveringPart) D (X := ⟨⟨A⟩, trivial⟩) (Y := ⟨⟨B⟩, trivial⟩)
    (Z := ⟨⟨C⟩, trivial⟩) ⟨F, hF⟩ (g := ⟨G, hG⟩) (g' := ⟨G', hG'⟩) (liftPath β) rfl rfl

end

section

variable {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k} {A B C : Families.{w + 1}} {F : A ⟶ B} {G : B ⟶ C}
  {X Y Z : PrOp.Fam.{w} k} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem coversMarks_of_mem {A B : Families.{u}} {F : A ⟶ B}
    (h : edge F ∈ Mkd2Op.coveringSubcomplex.obj (op ⦋1⦌)) : CoversMarks F := by
  have := h (𝟙 _)
  rw [op_id, Functor.map_id_apply] at this
  exact (Mkd2Op.edgeCovers_edge_iff F).1 this

/-- The two sides of a triangle of embeddings and the sides of its image. -/
theorem exists_edge_eq {s : (Mkd2Op.{w + 1}).1 _⦋2⦌} {H : A ⟶ C} {δ : Path H (F ≫ G)}
    (hs : s.1 = OperadicNerve.triangle F G δ) {e : X ⟶ Z} {a : e ⟶ f ≫ g}
    (h : 𝔾.app _ s = PrOp.triangle f g a) :
    ∃ (hF : CoversMarks F) (hG : CoversMarks G),
      𝔾.app _ ⟨edge F, Mkd2Op.edge_mem F hF⟩ = PrOp.edge f ∧
        𝔾.app _ ⟨edge G, Mkd2Op.edge_mem G hG⟩ = PrOp.edge g := by
  have h₂ : ((Mkd2Op.{w + 1}).1.δ 2 s).1 = edge F :=
    (congrArg ((OperadicNerve _ _).δ 2) hs).trans (δ_two_triangle F G δ)
  have h₀ : ((Mkd2Op.{w + 1}).1.δ 0 s).1 = edge G :=
    (congrArg ((OperadicNerve _ _).δ 0) hs).trans (δ_zero_triangle F G δ)
  refine ⟨coversMarks_of_mem (h₂ ▸ ((Mkd2Op.{w + 1}).1.δ 2 s).2),
    coversMarks_of_mem (h₀ ▸ ((Mkd2Op.{w + 1}).1.δ 0 s).2), ?_, ?_⟩
  · exact (congrArg _ (Subtype.ext h₂.symm)).trans ((SSet.δ_naturality_apply 𝔾 2 s).trans
      ((congrArg _ h).trans (PrOp.δ_two_triangle f g a)))
  · exact (congrArg _ (Subtype.ext h₀.symm)).trans ((SSet.δ_naturality_apply 𝔾 0 s).trans
      ((congrArg _ h).trans (PrOp.δ_zero_triangle f g a)))

/-- The value of data at an embedding is the value of their map. -/
theorem arr_embeddingValue {D : CellMap k (Mkd2Op.{w + 1}).1} (hF : CoversMarks F)
    (h : D.toHom.app _ ⟨edge F, Mkd2Op.edge_mem F hF⟩ = PrOp.edge f) :
    (⟨_, _, embeddingValue D hF⟩ : Arr k) = ⟨X, Y, f⟩ := by
  have := arr_eq_of_app_edge D.toHom
    (partEdge (P := coveringPart) (X := ⟨⟨A⟩, trivial⟩) (Y := ⟨⟨B⟩, trivial⟩) ⟨F, hF⟩) f h
  rwa [ofHom_toHom] at this

end

end Published5
