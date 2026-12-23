/-
The Mayer–Vietoris boundary of two open subsets.
-/
import Canon.Lemmas.SingularHomology.OpenSquare

/-!
# The Mayer–Vietoris boundary of two open subsets

## Main results

* `SingularHomology.IsCoverSquare.bd`: the connecting map `H_(k+1)(S) → H_k(Q)`.
-/

universe w v t

open CategoryTheory Limits AlgebraicTopology

namespace SingularHomology

section ModuleCatBiprod

variable {S : Type*} [Ring S] {M N K : ModuleCat.{v} S}

/-- The value of the difference of two morphisms of modules, as a morphism from the
biproduct. -/
theorem biprod_desc_neg_apply (f : M ⟶ K) (g : N ⟶ K) (m : ↑(M ⊞ N)) :
    (biprod.desc f (-g)).hom m = f.hom ((biprod.fst : M ⊞ N ⟶ M).hom m) -
      g.hom ((biprod.snd : M ⊞ N ⟶ N).hom m) := by
  have h := congrArg (fun φ => φ.hom m) (biprod.desc_eq (f := f) (g := -g))
  simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply, ← sub_eq_add_neg] using h

end ModuleCatBiprod

namespace IsMayerVietorisSquare

variable {P A B Y : TopCat.{w}} {a : P ⟶ A} {b : P ⟶ B} {ja : A ⟶ Y} {jb : B ⟶ Y}
  {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The connecting map of a Mayer–Vietoris square kills the classes that come from one of the
two pieces. -/
theorem δ_map_left (h : IsMayerVietorisSquare a b ja jb) (n : ℕ)
    (u : ((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).obj A) :
    (h.δ M n).hom
      ((((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).map ja).hom u) = 0 := by
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom (biprod.inl ≫ φ) u) (h.desc_comp_δ M n)
  simpa only [biprod.inl_desc_assoc, comp_zero, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h1

/-- The connecting map of a Mayer–Vietoris square kills the classes that come from one of the
two pieces. -/
theorem δ_map_right (h : IsMayerVietorisSquare a b ja jb) (n : ℕ)
    (v : ((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).obj B) :
    (h.δ M n).hom
      ((((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).map jb).hom v) = 0 := by
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom (biprod.inr ≫ φ) v) (h.desc_comp_δ M n)
  simpa only [biprod.inr_desc_assoc, comp_zero, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply, Preadditive.neg_comp, ModuleCat.hom_neg,
    LinearMap.neg_apply, neg_eq_zero] using h1

/-- **Mayer–Vietoris sequence on elements, exactness at the union.**  A class of the union has
zero boundary exactly when it is a difference of classes of the two pieces. -/
theorem δ_apply_eq_zero_iff (h : IsMayerVietorisSquare a b ja jb) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).obj Y) :
    (h.δ M n).hom x = 0 ↔ ∃ u v,
      (((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).map ja).hom u -
        (((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).map jb).hom v = x := by
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff _).1 (h.exact₃ M n) x hx
    exact ⟨_, _, (biprod_desc_neg_apply _ _ m).symm.trans hm⟩
  · rintro ⟨u, v, rfl⟩
    rw [map_sub, h.δ_map_left M n u, h.δ_map_right M n v, sub_zero]

/-- **Mayer–Vietoris sequence on elements, the end.**  In degree zero every class of the union
is a difference of classes of the two pieces. -/
theorem exists_map_sub_map_eq (h : IsMayerVietorisSquare a b ja jb)
    (x : ((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj M).obj Y) :
    ∃ u v, (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj M).map ja).hom u -
      (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj M).map jb).hom v = x := by
  obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective _).1 (h.epi_desc_zero M) x
  exact ⟨_, _, (biprod_desc_neg_apply _ _ m).symm.trans hm⟩

end IsMayerVietorisSquare

section Maps

variable {X X' X'' : Type w} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The map induced on the singular homology of subspaces by a continuous map `f` that maps the
set `S` into the set `S'`. -/
noncomputable def subspaceHomologyMap (f : C(X, X')) {S : Set X} {S' : Set X'}
    (hf : Set.MapsTo f S S') (n : ℕ) : subspaceHomology M S n →ₗ[R] subspaceHomology M S' n :=
  (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
    (TopCat.ofHom (restrictPair f hf))).hom

/-- The map induced on singular homology by the inclusion of a subspace into a larger one. -/
noncomputable abbrev subspaceHomologyIncl {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    subspaceHomology M S n →ₗ[R] subspaceHomology M T n :=
  subspaceHomologyMap M (ContinuousMap.id X) (S := S) (S' := T) h n

/-- The identity map induces the identity on the homology of a subspace. -/
theorem subspaceHomologyMap_id (S : Set X) (n : ℕ) :
    subspaceHomologyMap M (ContinuousMap.id X) (Set.mapsTo_id S) n = LinearMap.id := by
  have e : TopCat.ofHom (restrictPair (ContinuousMap.id X) (Set.mapsTo_id S)) =
      𝟙 (TopCat.of S) := rfl
  unfold subspaceHomologyMap
  rw [e, CategoryTheory.Functor.map_id]
  rfl

/-- The maps induced on the homology of subspaces compose. -/
theorem subspaceHomologyMap_comp (g : C(X', X'')) (f : C(X, X')) {S : Set X} {S' : Set X'}
    {S'' : Set X''} (hg : Set.MapsTo g S' S'') (hf : Set.MapsTo f S S') (n : ℕ) :
    subspaceHomologyMap M (g.comp f) (hg.comp hf) n =
      subspaceHomologyMap M g hg n ∘ₗ subspaceHomologyMap M f hf n := by
  have e : TopCat.ofHom (restrictPair (g.comp f) (hg.comp hf)) =
      TopCat.ofHom (restrictPair f hf) ≫ TopCat.ofHom (restrictPair g hg) := rfl
  unfold subspaceHomologyMap
  rw [e, CategoryTheory.Functor.map_comp]
  rfl

/-- The maps induced on the homology of subspaces compose, on elements. -/
theorem subspaceHomologyMap_comp_apply (g : C(X', X'')) (f : C(X, X')) {S : Set X}
    {S' : Set X'} {S'' : Set X''} (hg : Set.MapsTo g S' S'') (hf : Set.MapsTo f S S') (n : ℕ)
    (x : subspaceHomology M S n) :
    subspaceHomologyMap M g hg n (subspaceHomologyMap M f hf n x) =
      subspaceHomologyMap M (g.comp f) (hg.comp hf) n x := by
  rw [subspaceHomologyMap_comp]
  rfl

/-- The maps induced by inclusions of subspaces compose. -/
theorem subspaceHomologyIncl_incl {S T U : Set X} (h : S ⊆ T) (h' : T ⊆ U) (n : ℕ)
    (x : subspaceHomology M S n) :
    subspaceHomologyIncl M h' n (subspaceHomologyIncl M h n x) =
      subspaceHomologyIncl M (h.trans h') n x :=
  subspaceHomologyMap_comp_apply M (ContinuousMap.id X) (ContinuousMap.id X) h' h n x

end Maps

section CoverSquare

variable {X : Type w} [TopologicalSpace X]

/-- The open sets `A` and `B` have intersection `Q` and union `S`.  The four sets are
parameters so that the squares of subsets met in practice, whose corners are given by different
expressions, need no rewriting. -/
structure IsCoverSquare (Q A B S : Set X) : Prop where
  /-- The first piece is open. -/
  isOpen_left : IsOpen A
  /-- The second piece is open. -/
  isOpen_right : IsOpen B
  /-- The first corner is the intersection of the two pieces. -/
  inter_eq : A ∩ B = Q
  /-- The last corner is the union of the two pieces. -/
  union_eq : A ∪ B = S

namespace IsCoverSquare

variable {Q A B S : Set X}

/-- The intersection lies in the first piece. -/
theorem subset_left (h : IsCoverSquare Q A B S) : Q ⊆ A :=
  h.inter_eq ▸ Set.inter_subset_left

/-- The intersection lies in the second piece. -/
theorem subset_right (h : IsCoverSquare Q A B S) : Q ⊆ B :=
  h.inter_eq ▸ Set.inter_subset_right

/-- The first piece lies in the union. -/
theorem left_subset (h : IsCoverSquare Q A B S) : A ⊆ S :=
  h.union_eq ▸ Set.subset_union_left

/-- The second piece lies in the union. -/
theorem right_subset (h : IsCoverSquare Q A B S) : B ⊆ S :=
  h.union_eq ▸ Set.subset_union_right

/-- A continuous map that maps the pieces of a square into the pieces of another maps the
intersection into the intersection. -/
theorem mapsTo_inter {X' : Type*} [TopologicalSpace X'] {Q' A' B' S' : Set X'} {f : X → X'}
    (h : IsCoverSquare Q A B S) (h' : IsCoverSquare Q' A' B' S') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') : Set.MapsTo f Q Q' :=
  fun _ hx => h'.inter_eq ▸ ⟨hA (h.subset_left hx), hB (h.subset_right hx)⟩

/-- A continuous map that maps the pieces of a square into the pieces of another maps the union
into the union. -/
theorem mapsTo_union {X' : Type*} [TopologicalSpace X'] {Q' A' B' S' : Set X'} {f : X → X'}
    (h : IsCoverSquare Q A B S) (h' : IsCoverSquare Q' A' B' S') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') : Set.MapsTo f S S' := by
  intro x hx
  rw [← h.union_eq] at hx
  exact hx.elim (fun hx => h'.left_subset (hA hx)) fun hx => h'.right_subset (hB hx)

/-- The inclusions of a square of subsets form a Mayer–Vietoris square of spaces. -/
theorem isMayerVietorisSquare (h : IsCoverSquare Q A B S) :
    IsMayerVietorisSquare (subspaceInclusion h.subset_left) (subspaceInclusion h.subset_right)
      (subspaceInclusion h.left_subset) (subspaceInclusion h.right_subset) := by
  obtain ⟨hA, hB, rfl, rfl⟩ := h
  exact isMayerVietorisSquare_of_isOpen hA hB

variable {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The connecting map of the Mayer–Vietoris sequence of a square of subsets: from the homology
of the union in degree `k + 1` to the homology of the intersection in degree `k`. -/
noncomputable def bd (h : IsCoverSquare Q A B S) (k : ℕ) :
    subspaceHomology M S (k + 1) →ₗ[R] subspaceHomology M Q k :=
  (h.isMayerVietorisSquare.δ M k).hom

/-- **Mayer–Vietoris for a square of subsets, exactness at the union.**  A class of the union
has zero boundary exactly when it is a difference of classes of the two pieces. -/
theorem bd_eq_zero_iff (h : IsCoverSquare Q A B S) (k : ℕ) (x : subspaceHomology M S (k + 1)) :
    h.bd M k x = 0 ↔ ∃ (u : subspaceHomology M A (k + 1)) (v : subspaceHomology M B (k + 1)),
      subspaceHomologyIncl M h.left_subset (k + 1) u -
        subspaceHomologyIncl M h.right_subset (k + 1) v = x :=
  h.isMayerVietorisSquare.δ_apply_eq_zero_iff M k x

/-- **Mayer–Vietoris for a square of subsets, the end.**  In degree zero every class of the
union is a difference of classes of the two pieces. -/
theorem exists_incl_sub_incl_eq (h : IsCoverSquare Q A B S) (x : subspaceHomology M S 0) :
    ∃ (u : subspaceHomology M A 0) (v : subspaceHomology M B 0),
      subspaceHomologyIncl M h.left_subset 0 u - subspaceHomologyIncl M h.right_subset 0 v = x :=
  h.isMayerVietorisSquare.exists_map_sub_map_eq M x

/-- **Naturality of the connecting map of a square of subsets.**  A continuous map that maps
the pieces of a square into the pieces of another commutes with the connecting maps. -/
theorem bd_map {X' : Type w} [TopologicalSpace X'] {Q' A' B' S' : Set X'}
    (h : IsCoverSquare Q A B S) (h' : IsCoverSquare Q' A' B' S') (f : C(X, X'))
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (k : ℕ)
    (x : subspaceHomology M S (k + 1)) :
    h'.bd M k (subspaceHomologyMap M f (h.mapsTo_union h' hA hB) (k + 1) x) =
      subspaceHomologyMap M f (h.mapsTo_inter h' hA hB) k (h.bd M k x) := by
  have h3 := h.isMayerVietorisSquare.δ_naturality M h'.isMayerVietorisSquare
    (TopCat.ofHom (restrictPair f (h.mapsTo_inter h' hA hB)))
    (TopCat.ofHom (restrictPair f hA)) (TopCat.ofHom (restrictPair f hB))
    (TopCat.ofHom (restrictPair f (h.mapsTo_union h' hA hB))) rfl rfl rfl rfl k
  have h4 := congrArg (fun φ => ModuleCat.Hom.hom φ x) h3
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h4
  exact h4.symm

end IsCoverSquare

end CoverSquare

end SingularHomology
