import Canon.Lemmas.HigherCat.RowsAmbientChains
import Canon.Lemmas.Supplements.MoritaObjects.Basic

/-!
# The numbers of members of composite algebras

The objects that a composite algebra of shape `I` takes as values lie over the pointed sets of cells
of the multi-indices over `I`.  So its value at `I` has no members if an index is zero.

## Main results

* `Supplements.IsAlgGammaEmbedding.comp_evalAt_comp`, `comp_value_comp`: chains of composite
  algebras and their values at one object lie over the pointed sets of cells.
* `Supplements.IsAlgGammaEmbedding.comp_value_comp_eq_pt_zero`: where an index is zero the values
  have no members.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat SSet
  InfinityCat
open ComparisonTheorems.TCPresentation.StrongArrows (powerMaps uncurry_comp_powerMaps_fst_map
  const_homVertexEquiv)

namespace Supplements

section Values

variable {J O S T X W : SSet.{u}}

/-- If the images of the members of a family are constant, so are those of chains of them. -/
theorem comp_map_comp_evalVertex (v : J _⦋0⦌) (t : T ⟶ (ihom J).obj S) {ρ : S ⟶ X} {φ : X ⟶ W}
    {c : W _⦋0⦌} (h : ρ ≫ φ = SSet.const c) :
    (t ≫ (ihom J).map ρ) ≫ evalVertex _ v ≫ φ = SSet.const c := by
  rw [Category.assoc, reassoc_of% (map_evalVertex ρ v), h, comp_const, comp_const]

/-- If the composites of a family of maps with `g` are one map `f`, then so are their values. -/
theorem comp_evalVertex_comp (t : T ⟶ S) (b : S ⟶ (ihom O).obj X) (g : X ⟶ W) {f : O ⟶ W}
    (h : t ≫ b ≫ (ihom O).map g = SSet.const (homVertexEquiv O W f)) (p : O _⦋0⦌) :
    t ≫ b ≫ evalVertex X p ≫ g = SSet.const (f.app _ p) := by
  have e := congrArg (· ≫ evalVertex W p) h
  simp only [Category.assoc, SSet.const_comp, map_evalVertex, evalVertex_homVertexEquiv] at e
  exact e

end Values

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ}

/-- The algebras in the first power lie over the pointed sets of cells. -/
theorem powerMaps_comp {I : Fin n → SimplexCategory}
    {R : ((ihom (NDelta.over.{u} I)).obj (deltaPower q n (1 : ℕ) : SSet.{u})).Subcomplex}
    (hR : R ≤ DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj q n (1 : ℕ))) :
    powerMaps R ≫ (ihom _).map (fst _ _ ≫ SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) ≫ q) =
      SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} I ≫ NDelta.cut n)) := by
  have h := uncurry_comp_powerMaps_fst_map hR (𝟙 _)
  rw [Category.id_comp] at h
  refine Eq.trans ?_ (const_homVertexEquiv _).symm
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    ← rowsAmbient.curry_gammaBase_comp_evalVertex, ← reassoc_of% h]
  exact congrArg (fun φ => _ ≫ fst _ _ ≫ φ) (map_evalVertex q _).symm

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {ι : Y ⟶ gammaAmbient V n}

namespace IsAlgGammaEmbedding

/-- The composite algebras in a chain lie over the pointed sets of cells. -/
theorem comp_evalAt_comp (h : IsAlgGammaEmbedding q ι) (K : Fin (n + 1) → SimplexCategory)
    (v : (stdSimplex.{u}.obj (K (Fin.last n))) _⦋0⦌) :
    (ι.app (1 : ℕ)).app (op K) ≫ SSet.evalAt _ v ≫
        (ihom _).map (fst _ _ ≫ SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) ≫ q) =
      SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} _ ≫ NDelta.cut n)) := by
  have key := comp_map_comp_evalVertex v (core ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
    (compositeAlg (deltaPower.proj q n (1 : ℕ)) ((initFunctor n).obj K) : SSet.{u}))).ι
      (powerMaps_comp (q := q) (R := compositeAlg (deltaPower.proj q n (1 : ℕ))
        ((initFunctor n).obj K)) inf_le_left)
  ext Δ a
  have ha : ((ι.app (1 : ℕ)).app (op K)).app Δ a ∈
      (Subcomplex.range ((ι.app (1 : ℕ)).app (op K))).obj Δ := ⟨a, rfl⟩
  rw [(h _ K).2] at ha
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := ha
  let φ : ((gammaAmbient V n).obj (1 : ℕ)).obj (op K) ⟶ (ihom (NDelta.over.{u} _)).obj NFin.{u} :=
    SSet.evalAt _ v ≫
      (ihom _).map (fst _ _ ≫ SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) ≫ q)
  change φ.app Δ (((ι.app (1 : ℕ)).app (op K)).app Δ a) = _
  rw [← hb]
  exact congrArg (fun φ => φ.app Δ b) key

/-- The values at one object of composite algebras lie over one pointed set of cells. -/
theorem comp_value_comp (h : IsAlgGammaEmbedding q ι) (K : Fin (n + 1) → SimplexCategory)
    (v : (stdSimplex.{u}.obj (K (Fin.last n))) _⦋0⦌)
    (p : (NDelta.over.{u} ((initFunctor n).obj K)) _⦋0⦌) :
    (ι.app (1 : ℕ)).app (op K) ≫ SSet.evalAt _ v ≫ SSet.evalAt _ p ≫ fst _ _ ≫
        SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) ≫ q =
      SSet.const ((NDelta.cut n).app _ ((NDelta.overProj _).app _ p)) :=
  comp_evalVertex_comp _ _ _ (h.comp_evalAt_comp K v) p

/-- Where an index is zero, composite algebras have values without members at the whole shape. -/
theorem comp_value_comp_eq_pt_zero (h : IsAlgGammaEmbedding q ι)
    {K : Fin (n + 1) → SimplexCategory} {i : Fin n} (hi : (initFunctor n).obj K i = ⦋0⦌)
    (v : (stdSimplex.{u}.obj (K (Fin.last n))) _⦋0⦌) :
    (ι.app (1 : ℕ)).app (op K) ≫ SSet.evalAt _ v ≫
        SSet.evalAt _ (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} _))))) ≫ fst _ _ ≫
          SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) ≫ q = SSet.const (NFin.pt 0) := by
  refine (h.comp_value_comp K v _).trans (congrArg SSet.const ?_)
  refine (NDelta.cut_pt ((initFunctor n).obj K)).trans (congrArg NFin.pt ?_)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi])

end IsAlgGammaEmbedding

end Supplements
