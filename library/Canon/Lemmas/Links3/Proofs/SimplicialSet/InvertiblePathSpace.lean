import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathDiagram
import Canon.Published3.SimplicialSet.InvertiblePathSpace

/-!
# The mapping path object described by its simplices

`SSet.pathSpace_o f` is the simplicial set of the pairs of a simplex `x` of `X` and a path of `Y`
from the image of `x` that is invertible at every vertex. It is isomorphic to the official mapping
path object `Export.mappingPathSpace f`, a pullback of the simplicial set of invertible arrows, and
the isomorphism carries the starts and the ends of paths, the constant paths and the maps induced by
commutative squares to the official ones.

## Main results

* `Published3.Links.InvertiblePathSpace.pathSpaceIso`: the isomorphism.
* `pathSpaceIso_hom_start`, `pathSpaceIso_hom_finish`, `constPath_comp_pathSpaceIso`,
  `pathMap_comp_pathSpaceIso`, in the same namespace: the four maps.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
  SSet Export Published3.InvertiblePathSpace

noncomputable section

namespace Published3.Links.InvertiblePathSpace

variable {A X Y X' Y' : SSet.{u}}

/-! ### Cylinders and arrows -/

/-- Maps out of a cylinder agree when they agree on the cylinders of all simplices. -/
theorem whiskerRight_ext {p q : A ⊗ Δ[1] ⟶ Y}
    (h : ∀ m (w : A.obj m), yonedaEquiv.symm w ▷ Δ[1] ≫ p = yonedaEquiv.symm w ▷ Δ[1] ≫ q) :
    p = q := by
  ext m ⟨w, e⟩
  let z : (stdSimplex.obj m.unop ⊗ Δ[1]).obj m := (stdSimplex.objEquiv.symm (𝟙 m.unop), e)
  have h1 : (yonedaEquiv.symm w ▷ Δ[1]).app m z = (w, e) :=
    Prod.ext ((yonedaEquiv_symm_app_objEquiv_symm w (𝟙 _)).trans (A.map_id_apply _ _)) rfl
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (h m w) m) z
  exact (congrArg (p.app m) h1).symm.trans (h2.trans (congrArg (q.app m) h1))

/-- A map from a cylinder, read as a map to the arrows and evaluated at an end. -/
theorem curry_comp_evalArrow (g : Δ[1] ⊗ A ⟶ Y) (i : Fin 2) :
    curry g ≫ evalArrow Y i = lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 A) ≫ g := by
  have h : curry g ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) =
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 A) ≫ (Δ[1] ◁ curry g) := by
    ext : 1 <;> simp [comp_const]
  rw [evalArrow, ← Category.assoc, h, Category.assoc, ← uncurry_eq, uncurry_curry]

/-- The two ends of a cylinder, with the factors exchanged. -/
theorem ends_comp_braiding (A : SSet.{u}) :
    ι₀ ≫ (β_ A Δ[1]).hom = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ∧
      ι₁ ≫ (β_ A Δ[1]).hom = lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) := by
  constructor <;> ext : 1 <;> simp

/-- The edge of a vertex of the arrows that comes from a cylinder. -/
theorem edgeOfArrowVertex_curry (h : A ⊗ Δ[1] ⟶ Y) (x : A _⦋0⦌) :
    edgeOfArrowVertex ((curry ((β_ Δ[1] A).hom ≫ h)).app _ x) =
      h.app (op ⦋1⦌) ((Edge.id x).edge, stdSimplex.objMk₁ 1) := by
  rw [edgeOfArrowVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    ← Category.assoc (Δ[1] ◁ _), BraidedCategory.braiding_naturality_right, ← Category.assoc,
    yonedaEquiv_comp]
  refine congrArg (h.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ (SSet.yonedaEquiv_symm_app_objEquiv_symm x (SimplexCategory.σ 0))
    refine congrArg ((yonedaEquiv.symm x).app (op ⦋1⦌)) ?_
    exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  · show yonedaEquiv (𝟙 Δ[1]) = stdSimplex.objMk₁ 1
    ext k
    fin_cases k <;> rfl

/-- The arrows of a cylinder are invertible when the edges are that its vertices trace. -/
theorem range_curry_le_iff (h : A ⊗ Δ[1] ⟶ Y) :
    Subcomplex.range (curry ((β_ Δ[1] A).hom ≫ h)) ≤ invertiblePaths Y ↔ ∀ x : A _⦋0⦌,
      IsInvertibleEdge Y (h.app (op ⦋1⦌) ((Edge.id x).edge, stdSimplex.objMk₁ 1)) := by
  constructor
  · intro hle x
    have h1 := hle _ ⟨x, rfl⟩ (𝟙 _)
    rw [op_id, Functor.map_id_apply, Set.mem_ofPred_eq, edgeOfArrowVertex_curry] at h1
    exact h1
  · rintro hinv U _ ⟨s, rfl⟩ g
    rw [← NatTrans.naturality_apply, Set.mem_ofPred_eq, edgeOfArrowVertex_curry]
    exact hinv _

/-! ### The map to the mapping path object -/

/-- The evaluation of the paths, as a homotopy from their starts to their ends. -/
def evalPath (f : X ⟶ Y) : Homotopy (𝟙 _ ≫ pathStart f ≫ f) (𝟙 _ ≫ pathEnd f) :=
  (exists_homotopy_pathSpace (𝟙 (pathSpace_o f))).choose

/-- The evaluation on the cylinder of a simplex is its path. -/
theorem yonedaEquiv_symm_comp_evalPath (f : X ⟶ Y) {m : SimplexCategoryᵒᵖ}
    (w : (pathSpace_o f).obj m) :
    yonedaEquiv.symm w ▷ Δ[1] ≫ (evalPath f).h = PathSimplex.path w :=
  (exists_homotopy_pathSpace (𝟙 (pathSpace_o f))).choose_spec.2 m w

/-- The map to the mapping path object. -/
def toMappingPathSpace (f : X ⟶ Y) : pathSpace_o f ⟶ mappingPathSpace f :=
  Limits.pullback.lift (pathStart f) (Subcomplex.lift (curry ((β_ _ _).hom ≫ (evalPath f).h))
    ((range_curry_le_iff _).2 fun x ↦ isEquivalenceEdge_of_edge_eq (e := (evalPath f).track x) rfl
      ((exists_homotopy_pathSpace (𝟙 (pathSpace_o f))).choose_spec.1 x))) (by
      rw [Subcomplex.lift_ι_assoc, curry_comp_evalArrow]
      exact (evalPath f).h₀.symm)

theorem toMappingPathSpace_comp_start (f : X ⟶ Y) :
    toMappingPathSpace f ≫ mappingPathSpace.start f = pathStart f :=
  Limits.pullback.lift_fst _ _ _

theorem toMappingPathSpace_comp_path (f : X ⟶ Y) :
    toMappingPathSpace f ≫ path f = curry ((β_ _ _).hom ≫ (evalPath f).h) :=
  (Limits.pullback.lift_snd_assoc _ _ _ _).trans (Subcomplex.lift_ι _ _)

/-! ### The map from the mapping path object -/

theorem ι₀_path (f : X ⟶ Y) :
    ι₀ ≫ (β_ _ _).hom ≫ uncurry (path f) = mappingPathSpace.start f ≫ f := by
  rw [← Category.assoc, (ends_comp_braiding _).1, ← curry_comp_evalArrow, curry_uncurry]
  exact (Category.assoc _ _ _).trans Limits.pullback.condition.symm

theorem ι₁_path (f : X ⟶ Y) : ι₁ ≫ (β_ _ _).hom ≫ uncurry (path f) = finish f := by
  rw [← Category.assoc, (ends_comp_braiding _).2, ← curry_comp_evalArrow, curry_uncurry, finish]

/-- The paths of the mapping path object, as a homotopy from their starts to their ends. -/
def pathHomotopy (f : X ⟶ Y) : Homotopy (mappingPathSpace.start f ≫ f) (finish f) where
  h := (β_ _ _).hom ≫ uncurry (path f)
  rel := by ext _ ⟨⟨_, e⟩, _⟩; exact e.elim
  h₀ := ι₀_path f
  h₁ := ι₁_path f

theorem curry_pathHomotopy (f : X ⟶ Y) :
    curry ((β_ Δ[1] _).hom ≫ (pathHomotopy f).h) = path f := by
  show curry ((β_ Δ[1] _).hom ≫ (β_ _ _).hom ≫ uncurry (path f)) = path f
  rw [SymmetricCategory.symmetry_assoc, curry_uncurry]

theorem isInvertible_pathHomotopy (f : X ⟶ Y) : (pathHomotopy f).IsInvertible := by
  have h := (range_curry_le_iff (pathHomotopy f).h).1 (by
    rw [curry_pathHomotopy]
    rintro U _ ⟨s, rfl⟩
    exact Subtype.property _)
  exact fun x ↦ isEquivalenceEdge_of_edge_eq (e := Edge.mk _ rfl rfl) rfl (h x)

/-- The map from the mapping path object. -/
def ofMappingPathSpace (f : X ⟶ Y) : mappingPathSpace f ⟶ pathSpace_o f :=
  (exists_hom_pathSpace (mappingPathSpace.start f) (pathHomotopy f)
    (isInvertible_pathHomotopy f)).choose

theorem ofMappingPathSpace_spec (f : X ⟶ Y) :
    ofMappingPathSpace f ≫ pathStart f = mappingPathSpace.start f ∧
      ofMappingPathSpace f ≫ pathEnd f = finish f ∧
        ∀ m (w : (mappingPathSpace f).obj m), PathSimplex.path ((ofMappingPathSpace f).app m w) =
          yonedaEquiv.symm w ▷ _ ≫ (pathHomotopy f).h :=
  (exists_hom_pathSpace (mappingPathSpace.start f) (pathHomotopy f)
    (isInvertible_pathHomotopy f)).choose_spec

/-! ### The isomorphism -/

/-- Two maps to the mapping path object with the same starts and the same paths are equal. -/
theorem hom_ext {f : X ⟶ Y} {p q : A ⟶ mappingPathSpace f}
    (h₁ : p ≫ mappingPathSpace.start f = q ≫ mappingPathSpace.start f)
    (h₂ : p ≫ path f = q ≫ path f) : p = q :=
  Limits.pullback.hom_ext h₁ ((cancel_mono (invertiblePaths Y).ι).1
    ((Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)))

theorem toMappingPathSpace_whiskerRight (f : X ⟶ Y) :
    toMappingPathSpace f ▷ Δ[1] ≫ (pathHomotopy f).h = (evalPath f).h := by
  show toMappingPathSpace f ▷ Δ[1] ≫ (β_ _ _).hom ≫ uncurry (path f) = _
  rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
    toMappingPathSpace_comp_path, uncurry_curry, SymmetricCategory.symmetry_assoc]

theorem ofMappingPathSpace_whiskerRight (f : X ⟶ Y) :
    ofMappingPathSpace f ▷ Δ[1] ≫ (evalPath f).h = (pathHomotopy f).h :=
  whiskerRight_ext fun m w ↦ by
    rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_comp_evalPath,
      (ofMappingPathSpace_spec f).2.2]

/-- **The two mapping path objects are isomorphic.** -/
def pathSpaceIso (f : X ⟶ Y) : pathSpace_o f ≅ mappingPathSpace f where
  hom := toMappingPathSpace f
  inv := ofMappingPathSpace f
  hom_inv_id := by
    ext m s
    refine PathSimplex.ext ?_ ?_
    · have h : (toMappingPathSpace f ≫ ofMappingPathSpace f) ≫ pathStart f = pathStart f := by
        rw [Category.assoc, (ofMappingPathSpace_spec f).1, toMappingPathSpace_comp_start]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) s
    · refine ((ofMappingPathSpace_spec f).2.2 m _).trans ?_
      refine (congrArg (· ▷ Δ[1] ≫ _) (SSet.yonedaEquiv_symm_comp s _).symm).trans ?_
      rw [comp_whiskerRight_assoc, toMappingPathSpace_whiskerRight, yonedaEquiv_symm_comp_evalPath]
      rfl
  inv_hom_id := by
    refine hom_ext ?_ ?_
    · rw [Category.assoc, toMappingPathSpace_comp_start, (ofMappingPathSpace_spec f).1,
        Category.id_comp]
    · rw [Category.assoc, toMappingPathSpace_comp_path, ← curry_natural_left,
        BraidedCategory.braiding_naturality_right_assoc, ofMappingPathSpace_whiskerRight,
        curry_pathHomotopy, Category.id_comp]

/-- **The isomorphism keeps the starts of paths.** -/
theorem pathSpaceIso_hom_start (f : X ⟶ Y) :
    (pathSpaceIso f).hom ≫ mappingPathSpace.start f = pathStart f :=
  toMappingPathSpace_comp_start f

/-- **The isomorphism keeps the ends of paths.** -/
theorem pathSpaceIso_hom_finish (f : X ⟶ Y) : (pathSpaceIso f).hom ≫ finish f = pathEnd f := by
  rw [← (ofMappingPathSpace_spec f).2.1]
  exact (pathSpaceIso f).hom_inv_id_assoc _

/-- **The isomorphism carries constant paths to constant paths**, the first map of the official
factorisation. -/
theorem constPath_comp_pathSpaceIso (f : X ⟶ Y) :
    SSet.constPath f ≫ (pathSpaceIso f).hom = (factorisation f).ι := by
  change _ = Published3.InvertiblePathSpace.constPath f
  have h : SSet.constPath f ▷ Δ[1] ≫ (evalPath f).h = fst _ _ ≫ f := whiskerRight_ext fun m w ↦ by
    rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_comp_evalPath,
      whiskerRight_fst_assoc]
    rfl
  refine hom_ext ?_ ?_
  · rw [Category.assoc, pathSpaceIso_hom_start]
    exact (Limits.pullback.lift_fst _ _ _).symm
  · have h' : Published3.InvertiblePathSpace.constPath f ≫ path f = f ≫ constArrow Y :=
      (Limits.pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (f ≫ ·) (Subcomplex.lift_ι _ _)))
    rw [Category.assoc, h']
    refine (congrArg (_ ≫ ·) (toMappingPathSpace_comp_path f)).trans ?_
    rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc, h, constArrow,
      ← curry_natural_left, whiskerLeft_snd]
    exact congrArg curry (braiding_hom_fst_assoc _ _ _)

/-- **The isomorphism is natural** for the maps that commutative squares induce. -/
theorem pathMap_comp_pathSpaceIso {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') :
    pathMap a b h ≫ (pathSpaceIso f').hom = (pathSpaceIso f).hom ≫ map a b h := by
  have h1 : pathMap a b h ▷ Δ[1] ≫ (evalPath f').h = (evalPath f).h ≫ b :=
    whiskerRight_ext fun m w ↦ by
      rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_comp_evalPath,
        ← Category.assoc, yonedaEquiv_symm_comp_evalPath]
      rfl
  refine hom_ext ?_ ?_
  · have h2 : map a b h ≫ mappingPathSpace.start f' = mappingPathSpace.start f ≫ a :=
      Limits.pullback.lift_fst _ _ _
    rw [Category.assoc, pathSpaceIso_hom_start, Category.assoc, h2, ← Category.assoc,
      pathSpaceIso_hom_start]
    rfl
  · have h2 : map a b h ≫ path f' = path f ≫ (ihom Δ[1]).map b :=
      (Limits.pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (Limits.pullback.snd _ _ ≫ ·) (Subcomplex.lift_ι _ _)).trans
          (Category.assoc _ _ _).symm))
    rw [Category.assoc, Category.assoc, h2, ← Category.assoc (pathSpaceIso f).hom]
    refine (congrArg (_ ≫ ·) (toMappingPathSpace_comp_path f')).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (toMappingPathSpace_comp_path f)).symm)
    rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc, h1,
      ← curry_natural_right, Category.assoc]

end Published3.Links.InvertiblePathSpace
