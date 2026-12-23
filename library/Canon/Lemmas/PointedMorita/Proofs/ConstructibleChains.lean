import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.MapsOver.Parts
import Canon.Lemmas.PointedMorita.Proofs.FactorizationCategories

/-!
# Chains of maps between factorization algebras

The objects of a chain of maps between constructible factorization algebras are such algebras.
Chains in the same path component have equivalent objects, which invert the same inclusions of open
subsets.  The algebras that are constructible for fewer flats span a part of the spaces of chains.

## Main definitions

* `FactorizationHomology.chainObject`: the objects of a chain.
* `FactorizationHomology.factorizationSpacesMap`: the inclusion of chains of algebras that are
  constructible for fewer flats.

## Main results

* `FactorizationHomology.isInvertibleEdge_chainObject_iff`
* `FactorizationHomology.isFullInclusion_factorizationSpacesMap`,
  `FactorizationHomology.mem_range_factorizationSpacesMap_iff`
* `FactorizationHomology.exists_comp_factorizationSpaces_map`
-/

universe u v w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite HigherCat InfinityCat TopologicalSpace

noncomputable section

namespace InfinityCat

/-- Maps in the same path component of the space of maps invert the same edges. -/
theorem mem_invertingVertices_iff_of_mk_eq {A T : SSet.{u}} [Quasicategory T] {S : A _⦋1⦌ → Prop}
    {f g : (core ((ihom A).obj T) : SSet.{u}) _⦋0⦌} (h : π₀.mk f = π₀.mk g) :
    f.1 ∈ invertingVertices S T ↔ g.1 ∈ invertingVertices S T := by
  let P (f : (core ((ihom A).obj T) : SSet.{u}) _⦋0⦌) : Prop := f.1 ∈ invertingVertices S T
  refine iff_of_eq (congrArg (π₀.lift P fun x y e => ?_) h)
  obtain ⟨e, rfl, rfl⟩ := e
  exact propext (mem_invertingVertices_iff_of_edge e.2)

end InfinityCat

namespace FactorizationHomology

namespace Stratification

variable {n m : ℕ} {X Y : Stratification n m}

/-- A collapse map that does not move the points of space acts on open subsets as the identity. -/
theorem opens_map_eq_id (r : SegalGamma) (f : X ⟶ Y) (hf : ∀ d, f.collapse d = OrderHom.id) :
    (opens.{u} n m).map (Quiver.Hom.op ((𝟙 r, f) : (r, X) ⟶ (r, Y))) =
      𝟙 (nerve (OpenFam (Copies.{u} n r))) := by
  have hs (x y : ULift.{u} (Fin n → ℝ)) : Sends f x y ↔ Sends (𝟙 X) x y :=
    forall_congr' fun d => by rw [hf d]; rfl
  have h : preimage.{u} (𝟙 r) f = OrderHom.id := OrderHom.ext _ _ (funext fun U =>
    (Opens.ext (Set.ext fun p => exists_congr fun q =>
      and_congr_right' (and_congr_right' (hs _ _)))).trans (preimage_id (X := X) U))
  exact (nerveMap_mapOpens_congr h _ fun _ _ h => h).trans rfl

end Stratification

open Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {𝒯 𝒯' : Set (Set (Fin n))}
  {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))} {x y : SegalGamma × Stratification n m}

/-- The objects of a chain of maps between constructible factorization algebras. -/
def chainObject (M : ((factorizationSpaces π 𝒯 h).obj x) _⦋0⦌)
    (k : (stdSimplex.{u}.obj (x.2.index (Fin.castAdd m (Fin.last n)))) _⦋0⦌) :
    (opens n m).obj (op x) ⟶ (rowIndex n m ⋙ 𝒱).obj x :=
  (homVertexEquiv _ _).symm
    ((SSet.evalAt ((factorizationCategories π 𝒯 h).obj x) k).app _ M.1).1

theorem chainObject_mem (M : ((factorizationSpaces π 𝒯 h).obj x) _⦋0⦌)
    (k : (stdSimplex.{u}.obj (x.2.index (Fin.castAdd m (Fin.last n)))) _⦋0⦌) :
    chainObject M k ∈ rowAlgebras π 𝒯 h x :=
  (sectionsWith_vertex ((SSet.evalAt ((factorizationCategories π 𝒯 h).obj x) k).app _ M.1)).2

theorem chainObject_map (f : x ⟶ y) (M : ((factorizationSpaces π 𝒯 h).obj x) _⦋0⦌)
    (k : (stdSimplex.{u}.obj (y.2.index (Fin.castAdd m (Fin.last n)))) _⦋0⦌) :
    chainObject (((factorizationSpaces π 𝒯 h).map f).app _ M) k = (opens n m).map f.op ≫
      chainObject M ((SSet.stdSimplex.map (f.2.index (Fin.castAdd m (Fin.last n)))).app _ k) ≫
        (rowIndex n m ⋙ 𝒱).map f :=
  (homVertexEquiv_symm_ihom_map _ _).trans
    ((congrArg (· ≫ _) (homVertexEquiv_symm_pre_app _ _ _)).trans (Category.assoc _ _ _))

/-- The objects of chains in the same path component invert the same edges. -/
theorem isInvertibleEdge_chainObject_iff {M M' : ((factorizationSpaces π 𝒯 h).obj x) _⦋0⦌}
    (hM : π₀.mk M = π₀.mk M')
    (k : (SSet.stdSimplex.{u}.obj (x.2.index (Fin.castAdd m (Fin.last n)))) _⦋0⦌) {T : SSet.{u}}
    [Quasicategory T] (G : (rowIndex n m ⋙ 𝒱).obj x ⟶ T) (e : ((opens n m).obj (op x)) _⦋1⦌) :
    T.IsInvertibleEdge ((chainObject M k ≫ G).app _ e) ↔
      T.IsInvertibleEdge ((chainObject M' k ≫ G).app _ e) := by
  let E := (factorizationCategories π 𝒯 h).obj x
  let Φ : (factorizationSpaces π 𝒯 h).obj x ⟶
      (InfinityCat.core ((ihom ((opens n m).obj (op x))).obj T) : SSet.{u}) :=
    coreMap (SSet.evalAt E k ≫ Subcomplex.ι _ ≫ (ihom _).map G)
  have key (M : ((factorizationSpaces π 𝒯 h).obj x) _⦋0⦌) :
      (Φ.app _ M).1 = homVertexEquiv _ _ (chainObject M k ≫ G) :=
    (Equiv.symm_apply_eq _).1 (homVertexEquiv_symm_ihom_map G _)
  have := mem_invertingVertices_iff_of_mk_eq (S := (· = e)) (f := Φ.app _ M) (g := Φ.app _ M')
    (by rw [← mapπ₀_mk, ← mapπ₀_mk, hM])
  rw [key, key] at this
  exact ⟨fun h => this.1 (fun _ hc => hc ▸ h) e rfl, fun h => this.2 (fun _ hc => hc ▸ h) e rfl⟩

section

variable (hT : ∀ (X : Stratification n m) (r : SegalGamma)
  (A : nerve (OpenFam (Copies.{u} n r)) ⟶ 𝒱.obj (op (zeroIndex m))),
    X.IsConstructible 𝒯 ⟨_, _, h⟩ A → X.IsConstructible 𝒯' ⟨_, _, h⟩ A)

/-- The inclusion of the factorization algebras that are constructible for fewer flats. -/
def factorizationCategoriesMap :
    factorizationCategories π 𝒯 h ⟶ factorizationCategories π 𝒯' h :=
  mapsOverFunctorMap _ _ _ _ fun x _ ⟨A, hA, h'⟩ => ⟨A, hT x.2 x.1 A hA, h'⟩

/-- The inclusion of the chains of maps between factorization algebras that are constructible for
fewer flats. -/
def factorizationSpacesMap : factorizationSpaces π 𝒯 h ⟶ factorizationSpaces π 𝒯' h :=
  Functor.whiskerRight (NatTrans.prod' (factorizationCategoriesMap hT) (𝟙 (chainIndex n m)))
    (Functor.uncurry.obj classifyingSegalSpace)

theorem factorizationSpacesMap_app (x : SegalGamma × Stratification n m) :
    (factorizationSpacesMap hT).app x =
      InfinityCat.coreMap ((ihom _).map ((factorizationCategoriesMap hT).app x)) :=
  (congrArg (_ ≫ ·) ((classifyingSegalSpace.obj _).map_id _)).trans (Category.comp_id _)

theorem isFullInclusion_factorizationCategoriesMap (x : SegalGamma × Stratification n m) :
    IsFullInclusion ((factorizationCategoriesMap (π := π) hT).app x) :=
  isFullInclusion_mapsOverFunctorMap _ _ _ _ _ x

/-- The algebras that are constructible for fewer flats span full parts of the spaces of chains. -/
theorem isFullInclusion_factorizationSpacesMap (x : SegalGamma × Stratification n m) :
    IsFullInclusion ((factorizationSpacesMap (π := π) hT).app x) := by
  rw [factorizationSpacesMap_app]
  exact isFullInclusion_coreMap ((isFullInclusion_factorizationCategoriesMap hT x).ihom _)

/-- A chain consists of algebras that are constructible for fewer flats if and only if its objects
are. -/
theorem mem_range_factorizationSpacesMap_iff (M : ((factorizationSpaces π 𝒯' h).obj x) _⦋0⦌) :
    M ∈ Set.range (((factorizationSpacesMap hT).app x).app (op ⦋0⦌)) ↔
      ∀ k, chainObject M k ∈ rowAlgebras π 𝒯 h x := by
  rw [factorizationSpacesMap_app]
  constructor
  · rintro ⟨M, rfl⟩ k
    exact chainObject_mem M k
  · intro hM
    obtain ⟨w, hw⟩ := (isFullInclusion_factorizationCategoriesMap hT x).exists_ihom_app_eq M.1
      fun k => ⟨⟨((SSet.evalAt ((factorizationCategories π 𝒯' h).obj x) k).app _ M.1).1,
        ((SSet.evalAt ((factorizationCategories π 𝒯' h).obj x) k).app _ M.1).2.1,
          (vertex_mem_fullSubcomplex_iff _).2 (hM k)⟩, congrArg (fun k => ((ihom.ev _).app
            ((factorizationCategories π 𝒯' h).obj x)).app _ (k, M.1)) (const_app_zero k M.1)⟩
    exact ⟨⟨w, vertex_mem_core _ w⟩, Subtype.ext hw⟩

variable {X Y : Stratification n m} {r : SegalGamma} {f : X ⟶ Y}
  (hf : ∀ d, f.collapse d = OrderHom.id)
  (hXY : ∀ A : nerve (OpenFam (Copies.{u} n r)) ⟶ 𝒱.obj (op (zeroIndex m)),
    Y.IsConstructible 𝒯 ⟨_, _, h⟩ A → X.IsConstructible 𝒯' ⟨_, _, h⟩ A)

include hf hXY

theorem exists_comp_factorizationCategories_map
    (hf' : ∀ i : Fin m, IsIso (f.index (Fin.natAdd (n + 1) i))) :
    ∃ s : (factorizationCategories π 𝒯 h).obj (r, Y) ⟶ (factorizationCategories π 𝒯' h).obj (r, X),
      s ≫ (factorizationCategories π 𝒯' h).map ((𝟙 r, f) : (r, X) ⟶ (r, Y)) =
        (factorizationCategoriesMap hT).app (r, Y) := by
  let g : (r, X) ⟶ (r, Y) := (𝟙 r, f)
  have hF := opens_map_eq_id r f hf
  have : IsIso ((opens n m).map g.op) := hF ▸ IsIso.id _
  have : IsIso ((dropFunctor (n + 1) m).map f.index) := (isIso_pi_iff _).2 hf'
  have : IsIso ((rowIndex n m ⋙ 𝒱).map g) :=
    inferInstanceAs (IsIso (𝒱.map ((dropFunctor (n + 1) m).map f.index).op))
  refine exists_comp_mapsOverFunctor_map (S := opens n m) (T := rowIndex n m ⋙ 𝒱) _ _ _ _ _ g ?_
  rintro - ⟨A, hA, rfl⟩
  refine ⟨_, ⟨A, hXY A hA, rfl⟩, ?_⟩
  refine (congrArg (· ≫ _) hF).trans ((Category.id_comp _).trans ((Category.assoc _ _ _).trans
    (congrArg (A ≫ ·) ((𝒱.map_comp _ _).symm.trans ?_))))
  exact congrArg (fun g => 𝒱.map (Quiver.Hom.op g)) (hom_zeroIndex_ext _ _)

/-- Let `f` be a collapse map that only adds hyperplanes.  If the algebras that are constructible
for some flats of its target are so for other flats of its source, chains of them come from chains
over its source. -/
theorem exists_comp_factorizationSpaces_map
    (hf' : ∀ i : Fin (n + 1 + m), n ≤ i.1 → IsIso (f.index i)) :
    ∃ s : (factorizationSpaces π 𝒯 h).obj (r, Y) ⟶ (factorizationSpaces π 𝒯' h).obj (r, X),
      s ≫ (factorizationSpaces π 𝒯' h).map ((𝟙 r, f) : (r, X) ⟶ (r, Y)) =
        (factorizationSpacesMap hT).app (r, Y) := by
  obtain ⟨s, hs⟩ := exists_comp_factorizationCategories_map (π := π) hT hf hXY
    fun i => hf' _ (by simp; omega)
  have : IsIso (f.index (Fin.castAdd m (Fin.last n))) := hf' _ (by simp)
  have : IsIso ((chainIndex n m).map ((𝟙 r, f) : (r, X) ⟶ (r, Y))) :=
    (isIso_op_iff _).2 ((isIso_pi_iff _).2 fun _ => this)
  exact ⟨(Functor.uncurry.obj classifyingSegalSpace.{u}).map (Prod.mkHom s
    (inv ((chainIndex n m).map ((𝟙 r, f) : (r, X) ⟶ (r, Y))))), (Functor.map_comp _ _ _).symm.trans
      (congrArg _ (Prod.ext hs (IsIso.inv_hom_id _)))⟩

end

end FactorizationHomology
