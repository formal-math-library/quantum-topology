/-
Homology cobordisms are the cobordisms without homology relative to their ends.
-/
import Canon.Lemmas.SingularHomology.TopPairSequence
import Canon.Manifold.HomologyCobordant

/-!
# Homology cobordisms by relative homology

The inclusion of a subspace is an isomorphism on singular homology exactly when the homology of the
pair vanishes.  So an oriented cobordism `W` from `Y₀` to `Y₁` is a homology cobordism when
`H_*(W, Y₀; R) = 0` and `H_*(W, Y₁; R) = 0`.

## Main results

* `TopPair.forall_subsingleton_singularHomology_iff`: the pairs without homology.
* `Manifold.areHomologyCobordant_iff_subsingleton`: homology cobordism by relative homology.
-/

universe u

open CategoryTheory AlgebraicTopology Set
open scoped Manifold ContDiff

/-- The homology of a pair vanishes in all degrees exactly when the inclusion of the subspace
induces isomorphisms of homology. -/
theorem TopPair.forall_subsingleton_singularHomology_iff (R : Type u) [CommRing R]
    (P : TopPair.{u}) : (∀ k, Subsingleton (P.singularHomology R k)) ↔
      ∀ k, IsIso (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (.of R R)).map P.map) := by
  have hS := TopPair.chainSequence_shortExact R P
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · have hz : ∀ k, Limits.IsZero ((TopPair.chainSequence R P).X₃.homology k) := fun k =>
      ModuleCat.isZero_of_iff_subsingleton.2 (h k)
    have : Mono (HomologicalComplex.homologyMap (TopPair.chainSequence R P).f k) :=
      (hS.homology_exact₁ (k + 1) k rfl).mono_g ((hz (k + 1)).eq_of_src _ _)
    have : Epi (HomologicalComplex.homologyMap (TopPair.chainSequence R P).f k) :=
      (hS.homology_exact₂ k).epi_f ((hz k).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi (HomologicalComplex.homologyMap (TopPair.chainSequence R P).f k)
  · have h' : ∀ k, IsIso (HomologicalComplex.homologyMap (TopPair.chainSequence R P).f k) := h
    have := h' k
    exact ModuleCat.subsingleton_of_isZero
      ((hS.exactAt_X₃ k inferInstance fun j _ => have := h' j; inferInstance).isZero_homology)

/-- The homology of a space relative to the image of an embedding vanishes exactly when the
embedding induces isomorphisms of homology. -/
theorem TopPair.forall_subsingleton_range_iff (R : Type u) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(Y, X)} (hf : Topology.IsEmbedding f) :
    (∀ k, Subsingleton ((TopPair.ofSubset (X := .of X) (range f)).singularHomology R k)) ↔
      ∀ k, IsIso (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (.of R R)).map
        (TopCat.ofHom f)) := by
  rw [TopPair.forall_subsingleton_singularHomology_iff]
  refine forall_congr' fun k => ?_
  let e : TopCat.of Y ≅ TopCat.of (range f) := TopCat.isoOfHomeo hf.toHomeomorph
  let i : TopCat.of (range f) ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  change IsIso (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (.of R R)).map i) ↔
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (.of R R)).map (e.hom ≫ i))
  rw [Functor.map_comp, isIso_comp_left_iff]

namespace Manifold

variable {R : Type} [CommRing R] {n : ℕ}
  {Y₀ : Type} [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀]
  [IsManifold (𝓡 n) ∞ Y₀]
  {Y₁ : Type} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁]
  [IsManifold (𝓡 n) ∞ Y₁] {o₀ : Orientation (𝓡 n) Y₀} {o₁ : Orientation (𝓡 n) Y₁}

/-- **Homology cobordism by relative homology**: two manifolds are homology cobordant exactly when a
compact oriented cobordism `W` joins them with `H_*(W, Y₀; R) = 0` and `H_*(W, Y₁; R) = 0`. -/
theorem areHomologyCobordant_iff_subsingleton : AreHomologyCobordant R o₀ o₁ ↔
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W) (_ : IsManifold (𝓡∂ (n + 1)) ∞ W)
      (oW : Orientation (𝓡∂ (n + 1)) W) (j : C(Y₀ ⊕ Y₁, W)), IsOrientedCobordism o₀ o₁ oW j ∧
        (∀ k, Subsingleton
          ((TopPair.ofSubset (range (j ∘ Sum.inl) : Set (TopCat.of W))).singularHomology R k)) ∧
        ∀ k, Subsingleton
          ((TopPair.ofSubset (range (j ∘ Sum.inr) : Set (TopCat.of W))).singularHomology R k) := by
  refine exists_congr fun W => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun oW => exists_congr fun j =>
      and_congr_right fun h => ?_
  have h₀ := TopPair.forall_subsingleton_range_iff R
    (f := j.comp ⟨Sum.inl, continuous_inl⟩) (h.2.2.1.comp .inl)
  have h₁ := TopPair.forall_subsingleton_range_iff R
    (f := j.comp ⟨Sum.inr, continuous_inr⟩) (h.2.2.1.comp .inr)
  exact forall_and.trans (and_congr h₀.symm h₁.symm)

end Manifold
