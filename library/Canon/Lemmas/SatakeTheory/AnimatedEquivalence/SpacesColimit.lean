import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CellInduction
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.LastValue
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.LastVertex
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.ValuesCocones

/-!
# Colimits in the infinity-category of spaces by the formula of Bousfield and Kan

Let `G` be a diagram of Kan complexes over a shape `X`. The maps out of its values over `X` are the
cocones under it in the infinity-category of spaces: both sides are glued from simplices, and on a
simplex both are the maps out of the value at the last object. So a weak equivalence from the values
to a Kan complex gives a colimit cocone.

Original citation: Bousfield, Kan, Homotopy Limits, Completions and Localizations.
See more: Lurie, Kerodon, Proposition 7.5.7.1; Riehl, Verity, Recognizing quasi-categorical limits
and colimits in homotopy coherent nerves, arXiv:1808.09834, Theorem 6.1.4.

## Main results

* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_valuesToCocones`
* `SatakeTheory.AnimatedEquivalence.isColimitCocone_labelling`: the colimit cocone of a labelling.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory CoherentNerve
  InfinityCat SSet HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {A : Type} [Category.{u} A] {G : A ⥤ Kan.{u}} {T : Kan.{u}}

section LastVertex

variable {n : ℕ} (s : ComposableArrows A n)

/-- The last vertex of the simplex of a chain, as a shape. -/
abbrev lastVertexShape : Over (nerve A) :=
  Over.mk (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫
    (chainShape s).hom)

/-- The last vertex of the simplex of a chain. -/
abbrev lastVertexHom : lastVertexShape s ⟶ chainShape s :=
  Over.homMk (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)))

instance kanComplex_sHom (Y Z : Kan.{u}) : SSet.KanComplex (sHom Y Z) :=
  have := Z.property
  inferInstanceAs (SSet.KanComplex ((ihom Y.obj).obj Z.obj))

/-- The diagram is constant on the last vertex of the simplex of a chain. -/
theorem shapeDiagram_lastVertex : shapeDiagram (valueDiagram G) (lastVertexShape s) =
    SSet.const (vertexOf (G.obj (s.obj (Fin.last n)))) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Eq.trans (congrArg ((ofNerve Kan.{u}).app d) ?_) (NatTrans.naturality_apply
    (ofNerve Kan.{u}) (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (nerveEquiv.symm (G.obj (s.obj (Fin.last n)))))
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg G.map (s.map_id _)).trans (G.map_id _)

/-- The cocone of the last value consists of identities. -/
theorem labellingOfMap_lastVertex {e : SimplexCategoryᵒᵖ} (σ : (Δ[0] : SSet.{u}).obj e)
    (j : ULift.{u} (Fin (e.unop.len + 1))) (d : SimplexCategoryᵒᵖ)
    (t : (Chains (↑j : WithTop (ULift.{u} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    (⟨_, (labellingOfMap (X := lastVertexShape s) (S := G.obj (s.obj (Fin.last n)))
      ((shapeValuesFunctor G).map (lastVertexHom s) ≫ toLastValue s)).toStrictCocone.app σ j t⟩ :
      Σ x : Kan.{u}, (sHom x _).obj d) = ⟨_, sId _ d⟩ := by
  refine congrArg (Sigma.mk _) ?_
  refine Functor.functorHom_ext fun e φ => ConcreteCategory.hom_ext _ _ fun g => ?_
  change (G.map (s.map (homOfLE _))).hom.app e ((G.map (s.map (homOfLE _))).hom.app e
    ((G.map (s.map (homOfLE _) ≫ 𝟙 _)).hom.app e g)) = g
  rw [Category.comp_id]
  exact (map_chain_refl s (le_refl (Fin.last n)) _).trans
    ((map_chain_refl s (le_refl (Fin.last n)) _).trans (map_chain_refl s (le_refl (Fin.last n)) g))

/-- On a simplex the maps out of the values are the cocones. -/
theorem isWeakEquivalence_valuesToCocones_simplex :
    HigherCat.IsWeakEquivalence ((valuesToCocones G T).app (op (chainShape s))) := by
  have := T.property
  have : Quasicategory infinityCategoryOfSpaces.{u} := quasicategory_infinityCategoryOfSpaces
  let κ := (shapeValuesFunctor G).map (lastVertexHom s) ≫ toLastValue s
  have h₀ := isWeakEquivalence_postcompFibre_point
    (p := shapeDiagram (valueDiagram G) (lastVertexShape s))
    (labellingOfMap (X := lastVertexShape s) κ).toStrictCocone
    (shapeDiagram_lastVertex s) (fun e σ j d t => labellingOfMap_lastVertex s σ j d t) T
  replace h₀ := (congrArg HigherCat.IsWeakEquivalence
    (pre_valuesToCocones (X := lastVertexShape s) (T := T) κ)).mpr h₀
  have h₁ : SSet.uliftFunctor.{u + 1, u}.map ((MonoidalClosed.pre κ).app T.obj) ≫
      valuesToCoconesApp G (lastVertexShape s) T =
      SSet.uliftFunctor.{u + 1, u}.map ((MonoidalClosed.pre (toLastValue s)).app T.obj) ≫
        (valuesToCocones G T).app (op (chainShape s)) ≫
          (sliceFamily (valueDiagram G) (vertexOf T)).map (lastVertexHom s).op :=
    ((congrArg (fun f => SSet.uliftFunctor.{u + 1, u}.map (NatTrans.app f T.obj) ≫ _)
      (MonoidalClosed.pre_map _ _)).trans ((congrArg (· ≫ _)
        (SSet.uliftFunctor.{u + 1, u}.map_comp _ _)).trans (Category.assoc _ _ _))).trans
          (congrArg (_ ≫ ·) ((valuesToCocones G T).naturality (lastVertexHom s).op))
  have h₂ : HigherCat.IsWeakEquivalence (SSet.uliftFunctor.{u + 1, u}.map
      ((MonoidalClosed.pre (toLastValue (G := G) s)).app T.obj)) :=
    isWeakEquivalence_uliftFunctor_map ((isWeakEquivalence_toLastValue s).pre_app T.obj)
  exact (isWeakEquivalence_sliceFamily_lastVertex (valueDiagram G) (vertexOf T) _).of_comp_right
    (h₂.of_comp_left ((congrArg HigherCat.IsWeakEquivalence h₁).mp h₀))

end LastVertex

variable (T) in
/-- **The maps out of the values of a diagram of spaces are its cocones.** -/
theorem isWeakEquivalence_valuesToCocones (X : Over (nerve A)) :
    HigherCat.IsWeakEquivalence ((valuesToCocones G T).app (op X)) := by
  have := T.property
  have : Quasicategory infinityCategoryOfSpaces.{u} := quasicategory_infinityCategoryOfSpaces
  have : ∀ X, SSet.KanComplex ((mapsFunctor G T ⋙ SSet.uliftFunctor.{u + 1, u}).obj X) := fun X =>
    (SSet.Ulift.kanComplex_iff _).2 (inferInstanceAs (SSet.KanComplex ((ihom _).obj T.obj)))
  refine isWeakEquivalence_app_of_simplices (valuesToCocones G T)
    (IsSheafOnSimplicesOver.coyoneda_of_levels (IsSheafOnSimplicesOver.uliftFunctor_levels
      fun d C x hx => existsUnique_maps x hx))
    (isSheafOnSimplicesOver_sliceFamily _ _) (fun n s => ?_) (fun n s => ?_) (fun n s => ?_) X
  · have : Mono (boundaryOver s).left := inferInstanceAs (Mono ∂Δ[n].ι)
    exact @fibration_uliftFunctor_map _ _ _
      (HigherCat.fibration_pre_app ((shapeValuesFunctor G).map (boundaryOver s)) T.obj)
  · have : Mono (boundaryOver s).left := inferInstanceAs (Mono ∂Δ[n].ι)
    exact fibration_sliceFamily_map _ _ _
  · obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.symm.surjective s
    exact isWeakEquivalence_valuesToCocones_simplex t

/-- A weak equivalence out of the values of a diagram of spaces gives a colimit cocone. -/
theorem isColimitCocone_labellingOfMap {X : Over (nerve A)} {S : Kan.{u}}
    {κ : shapeValues G X ⟶ S.obj} (hκ : HigherCat.IsWeakEquivalence κ) :
    IsColimitCocone (labellingOfMap κ).toStrictCocone.cylinder (vertexOf S) := by
  refine isColimitCocone_cylinder (p := shapeDiagram (valueDiagram G) X)
    (labellingOfMap κ).toStrictCocone fun T => ?_
  have := T.property
  rw [← pre_valuesToCocones]
  exact (isWeakEquivalence_uliftFunctor_map (hκ.pre_app T.obj)).comp
    (isWeakEquivalence_valuesToCocones T X)

variable {S : Kan.{u}} {K : SSet.{u}} (P : PointsLabelling G S K)

/-- The shape of a labelling. -/
abbrev labelledShape : Over (nerve A) :=
  Over.mk (Y := K)
    { app := fun _ => ↾fun x => P.chain x
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun x => P.chain_map θ x }

/-- The map out of the values that a labelling gives. -/
def labelledValues : shapeValues G (labelledShape P) ⟶ S.obj where
  app d := ↾fun z => Functor.HomObj.app (P.point z.1.1) d (𝟙 d)
    (castValue (congrArg (fun t : ComposableArrows A d.unop.len => t.obj 0) z.2) z.1.2.2)
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨x, g, rfl⟩ := exists_eq_valueOver z
    have h₁ := ConcreteCategory.congr_hom (Functor.HomObj.congr_app
      (P.map_point θ x (P.chain_left θ x)) d' (𝟙 d')) ((G.obj _).obj.map θ g)
    have h₂ := ConcreteCategory.congr_hom (Functor.HomObj.naturality (P.point x) θ (𝟙 d)) g
    refine Eq.trans ?_ h₂
    refine Eq.trans ?_ (h₁.symm.trans ?_)
    · exact congrArg (Functor.HomObj.app (P.point (K.map θ x)) d' (𝟙 d')) (castValue_map _ _ _)
    · exact congrArg (fun φ => ConcreteCategory.hom (Functor.HomObj.app (P.point x) d' φ)
        ((G.obj _).obj.map θ g)) ((Category.comp_id θ).trans (Category.id_comp θ).symm)

/-- A labelling is the labelling of its map out of the values. -/
theorem labellingOfMap_labelledValues {d : SimplexCategoryᵒᵖ} (x : K.obj d) :
    (labellingOfMap (labelledValues P)).point x = P.point x := by
  refine Functor.functorHom_ext fun e φ => ConcreteCategory.hom_ext _ _ fun g => ?_
  have h₁ := ConcreteCategory.congr_hom (Functor.HomObj.congr_app
    (P.map_point φ x (P.chain_left φ x)) e (𝟙 e)) g
  refine Eq.trans ?_ (h₁.symm.trans ?_)
  · exact congrArg (Functor.HomObj.app (P.point (K.map φ x)) e (𝟙 e)) (castValue_map _ _ _)
  · exact congrArg (fun φ => ConcreteCategory.hom (Functor.HomObj.app (P.point x) e φ) g)
      (Category.comp_id φ)

/-- **The formula of Bousfield and Kan.** A labelling whose map out of the values is a weak
equivalence gives a colimit cocone in the infinity-category of spaces. -/
theorem isColimitCocone_labelling (hP : HigherCat.IsWeakEquivalence (labelledValues P)) :
    IsColimitCocone P.toStrictCocone.cylinder (vertexOf S) := by
  have h := isColimitCocone_labellingOfMap hP
  rwa [cylinder_congr (labellingOfMap (labelledValues P)) P (fun _ => rfl) fun x =>
    congrArg (Sigma.mk _) (labellingOfMap_labelledValues P x)] at h

end SatakeTheory.AnimatedEquivalence

end
