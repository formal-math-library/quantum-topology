import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.HigherCat.PointedMorita
import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.Lemmas.InfinityCat.MapsOver
import Canon.Lemmas.PointedMorita.Proofs.PreimageMaps

/-!
# The Morita category of factorization algebras

Factorization algebras on `ℝⁿ` that are constructible for hyperplanes perpendicular to the axes are
the objects, bimodules and iterated bimodules of a symmetric monoidal higher category, the Morita
category of factorization algebras.  Sources and targets, composites and identities are
push-forwards along collapse maps; tensor products are push-forwards from several copies of `ℝⁿ` to
one.  The maps of factorization algebras are the morphisms of the next degree, and the higher cells
come from those of the category of values.

See more: Gwilliam and Scheimbauer, *Duals and adjoints in higher Morita categories*, Section 3;
for the higher cells Johnson-Freyd and Scheimbauer, *(Op)lax natural transformations*, Section 8.

## Main definitions

* `FactorizationHomology.Stratification.IsConstructible`: the factorization algebras constructible
  for a stratification.
* `FactorizationHomology.rowAlgebras`: these algebras, read in the rows.
* `FactorizationHomology.factorizationCategories`: their infinity-categories, as a functor of the
  number of copies and of the stratification.
* `FactorizationHomology.Stratification.chains`, `FactorizationHomology.factorizationSpaces`: the
  spaces of chains of maps.
* `FactorizationHomology.IsFactorizationMorita`: the Morita category of factorization algebras.

## Main results

* `FactorizationHomology.Stratification.IsConstructible.comp_mapOpens`: push-forwards of
  constructible factorization algebras are constructible.
-/

universe u

open CategoryTheory HigherCat SSet Simplicial Opposite TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

namespace Stratification

variable {n m : ℕ} {X Y : Stratification n m} {r r' : SegalGamma}

/-- A factorization algebra `A` on `r` copies of `ℝⁿ` is *constructible* for the stratification `X`,
with flats in the directions `𝒯`, if the map from the value of `A` on some copies of an open box `U`
to its value on the same copies of an open box `W` that contains `U` is an equivalence whenever `U`
and `W` meet the same flats of `X`.

If `𝒯` consists of the first `j` directions for every `j`, and `C` has small colimits, these are the
constructible factorization algebras on a stratified space,
`isConstructible_iff_isConstructibleFactorizationAlgebra`, and one can take stratified discs instead
of boxes, `isConstructible_iff_isStratifiedDisc`. -/
def IsConstructible (𝒯 : Set (Set (Fin n))) (X : Stratification n m)
    (C : SymmetricMonoidalInfinityCategory.{u}) (A : nerve (OpenFam (Copies.{u} n r)) ⟶ C.total) :
    Prop :=
  IsFactorizationAlgebra C A ∧
    ∀ (a : Set (Fin r)) (U W : Opens (ULift.{u} (Fin n → ℝ))) (h : U ≤ W), IsOpenBox U →
      IsOpenBox W → X.MeetSameFlats 𝒯 U W → IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE ((copies a).monotone h))))))

variable {𝒯 : Set (Set (Fin n))} {C : SymmetricMonoidalInfinityCategory.{u}}

/-- **The push-forward of a constructible factorization algebra along a collapse map is
constructible**, also if copies are joined or forgotten. -/
theorem IsConstructible.comp_mapOpens {A : nerve (OpenFam (Copies.{u} n r)) ⟶ C.total}
    (hA : X.IsConstructible 𝒯 C A) (φ : r ⟶ r') (f : X ⟶ Y) :
    Y.IsConstructible 𝒯 C
      (nerveMap (OpenFam.mapOpens (preimage φ f) (disjoint_preimage φ f)) ≫ A) := by
  refine ⟨hA.1.comp_mapOpens (isPreimageMap_preimage φ f), fun a U W h hU hW hUW => ?_⟩
  have := hA.2 {i | ∃ i' ∈ a, (FinPtd.ofGamma.{u}.map φ : Fin r → Option (Fin r')) i = some i'}
    (comap f U) (comap f W) ((comap f).monotone h) (isOpenBox_comap f hU) (isOpenBox_comap f hW)
    (hUW.comap f)
  have key : ∀ {V V' W W' : Opens (Copies.{u} n r)} (_ : V = V') (_ : W = W') (h : V ≤ W)
      (h' : V' ≤ W'), ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h)) =
        ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h')) := by
    rintro _ _ _ _ rfl rfl _ _
    rfl
  have e := nerveMap_app_mk₁ (OpenFam.mapOpens (preimage φ f) (disjoint_preimage φ f))
    (OpenFam.single.map (homOfLE ((copies a).monotone h)))
  exact isInvertibleEdge_of_edge_eq (congrArg (A.app _) ((key (preimage_copies φ f a U).symm
    (preimage_copies φ f a W).symm _ ((preimage φ f).monotone ((copies a).monotone h))).trans
      e.symm)) this

/-- The last `m` entries of the multi-index of a stratification. -/
def rowIndex (n m : ℕ) : SegalGamma × Stratification n m ⥤ (Fin m → SimplexCategory)ᵒᵖ :=
  CategoryTheory.Prod.snd SegalGamma (Stratification n m) ⋙ toIndex n m ⋙ (dropFunctor (n + 1) m).op

/-- The entry `n` of the multi-index of a stratification. -/
def chainIndex (n m : ℕ) : SegalGamma × Stratification n m ⥤ (Fin 1 → SimplexCategory)ᵒᵖ :=
  CategoryTheory.Prod.snd SegalGamma (Stratification n m) ⋙ toIndex n m ⋙
    (Functor.pi' fun _ : Fin 1 =>
      Pi.eval (fun _ => SimplexCategory) (Fin.castAdd m (Fin.last n))).op

/-- For a functor `E` from numbers of copies and stratifications to infinity-categories, the spaces
of chains of maps in `E`.  The length of the chains is the entry `n` of the multi-index. -/
def chains (E : SegalGamma × Stratification n m ⥤ SSet.{u}) :
    SegalGamma × Stratification n m ⥤ SSet.{u} :=
  Functor.prod' E (chainIndex n m) ⋙ Functor.uncurry.obj classifyingSegalSpace

end Stratification

open Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})

/-- Let `π` be a natural family of maps `π l : 𝒱 l ⟶ N(Fin_*)`, indexed by the multi-indices `l` of
length `m`, whose member at `(0, …, 0)` is a symmetric monoidal infinity-category.  These are the
factorization algebras on `r` copies of `ℝⁿ` that are constructible for a stratification `X`, with
values in the row at `(0, …, 0)`, read in the row `π l`, where `l` consists of the last `m` entries
of the multi-index of `X`. -/
def rowAlgebras (𝒯 : Set (Set (Fin n))) (h : IsSymmetricMonoidal (π.app (op (zeroIndex m))))
    (x : SegalGamma × Stratification n m) :
    Set ((opens n m).obj (op x) ⟶ (rowIndex n m ⋙ 𝒱).obj x) :=
  {a | ∃ A, x.2.IsConstructible 𝒯 ⟨_, _, h⟩ A ∧
    A ≫ 𝒱.map (toZero ((rowIndex n m).obj x).unop).op = a}

theorem map_comp_mem_rowAlgebras {𝒯 : Set (Set (Fin n))}
    {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))} {x y : SegalGamma × Stratification n m}
    (f : x ⟶ y) {a : (opens n m).obj (op x) ⟶ (rowIndex n m ⋙ 𝒱).obj x}
    (ha : a ∈ rowAlgebras π 𝒯 h x) :
    (opens n m).map f.op ≫ a ≫ (rowIndex n m ⋙ 𝒱).map f ∈ rowAlgebras π 𝒯 h y := by
  obtain ⟨A, hA, rfl⟩ := ha
  refine ⟨_, hA.comp_mapOpens f.1 f.2, ?_⟩
  exact congrArg (fun g => (opens n m).map f.op ≫ A ≫ g)
    ((congrArg (fun g => 𝒱.map (Quiver.Hom.op g)) (hom_zeroIndex_ext _ _)).trans
      (𝒱.map_comp (toZero ((rowIndex n m).obj x).unop).op ((rowIndex n m).map f)))

/-- The functor that sends `r` and a stratification `X` of `ℝⁿ` to the infinity-category of
factorization algebras on `r` copies of `ℝⁿ` that are constructible for `X`.  The algebras have
their values in the row at `(0, …, 0)`, and the maps between them are taken in the row `π l`, where
`l` consists of the last `m` entries of the multi-index of `X`.  Pointed maps between sets of copies
and collapse maps act by push-forward. -/
def factorizationCategories (𝒯 : Set (Set (Fin n)))
    (h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))) :
    SegalGamma × Stratification n m ⥤ SSet.{u} :=
  mapsOverFunctor (S := opens n m) (T := rowIndex n m ⋙ 𝒱) { app := fun _ => OpenFam.proj _ }
    (Functor.whiskerLeft (rowIndex n m) π) (rowAlgebras π 𝒯 h)
    fun _ _ f _ => map_comp_mem_rowAlgebras π f

/-- The functor that sends `r` and a stratification `X` of `ℝⁿ` to the space of chains of maps
between constructible factorization algebras on `r` copies of `ℝⁿ`. -/
def factorizationSpaces (𝒯 : Set (Set (Fin n)))
    (h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))) :
    SegalGamma × Stratification n m ⥤ SSet.{u} :=
  chains (factorizationCategories π 𝒯 h)

/-- A functor `B` from Segal's category `Γ` to `(n + 1 + m)`-uple simplicial spaces *is the Morita
category of factorization algebras* on `ℝⁿ` with values in the rows `π` if it is the completion of
the `(n + 1 + m)`-fold Segal spaces underlying a functor `Z` whose levels are Kan complexes, weakly
equivalent to the spaces of chains of maps between constructible factorization algebras, naturally
in the number of copies and in the stratification.  A stratification consists of hyperplanes
perpendicular to the axes, and a factorization algebra is constructible if it is so for the flags
formed by their intersections in the first `r` directions, `r ≤ n`.  The Morita category of
factorization algebras is unique: `IsFactorizationMorita.areWeaklyEquivalent`.

Gwilliam and Scheimbauer complete nothing: their cells contain the hyperplanes, which can move in
the spaces of cells.  This gives the same Morita category
(`HigherCat.PointedPresentation.isFactorizationMorita_iff_isMovingFactorizationMorita`), for
`n ≥ 1`, if the rows present a complete symmetric monoidal `(∞, 1 + m)`-category with small sifted
colimits that the tensor product preserves.  They have the open cube `(0, 1)ⁿ` in the place of `ℝⁿ`;
the infinity-categories of factorization algebras are isomorphic
(`PointedMorita.cubeCategoriesIso`). -/
def IsFactorizationMorita (h : IsSymmetricMonoidal (π.app (op (zeroIndex m))))
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) : Prop :=
  ∃ (Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m))
    (i : Z ⋙ underlyingSegal (n + 1 + m) ⟶ B),
    CobordismProgram.AreWeaklyEquivalent
        ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Z)
        (factorizationSpaces π {T | IsLowerSet T} h) ∧
      (∀ k K, SSet.KanComplex ((Z.obj k).obj K)) ∧ ∀ k, IsCompletion (i.app k)

end FactorizationHomology
