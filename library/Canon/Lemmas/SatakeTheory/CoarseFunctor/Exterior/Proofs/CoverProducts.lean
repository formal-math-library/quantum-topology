import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.PerfectArtinInvariance
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ConservativeProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.PerfectCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Isomorphisms

/-!
# Products of perfect covers

Every map with the homotopy invariant properties of a perfect cover gives one, its path
replacement, and products of perfect covers are perfect covers.

## Main results

* `SatakeTheory.CoarseFunctor.isPerfectCover_pathReplacement`
* `SatakeTheory.CoarseFunctor.IsPerfectCover.prodMap`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y Y' T T' : Prestack k}

/-- The other order. -/
theorem reflectsIsomorphisms_sheafPullback_prodMap_left (q : Y ⟶ T)
    [(sheafPullback q).ReflectsIsomorphisms] (D : Prestack k) :
    (sheafPullback (prod.map q (𝟙 D))).ReflectsIsomorphisms := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have hs : ∀ A B : Prestack k,
      (sheafPullback (prod.lift (prod.snd A B) (prod.fst A B))).IsEquivalence := fun A B =>
    (isPointwiseEquivalence_of_isIso (prodSwap A B).hom).isEquivalence_qcohHo_map
  have := hs Y D
  have := hs D T
  have := reflectsIsomorphisms_sheafPullback_prodMap D q
  have e : prod.lift (prod.snd Y D) (prod.fst Y D) ≫ prod.map (𝟙 D) q ≫
      prod.lift (prod.snd D T) (prod.fst D T) = prod.map q (𝟙 D) := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.map_snd, ← Category.assoc,
        prod.lift_snd, prod.map_fst]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.map_fst, ← Category.assoc,
        prod.lift_fst, prod.map_snd]
  rw [← e, sheafPullback_comp, sheafPullback_comp]
  infer_instance

/-- **The path replacement of a map** from a perfect stack is a perfect cover if pullback along the
map is conservative and universally left adjointable. -/
theorem isPerfectCover_pathReplacement (hY : IsPerfectArtinStack Y) {q : Y ⟶ T}
    (hq : IsUniversallyLeftAdjointable q) [(sheafPullback q).ReflectsIsomorphisms] :
    IsPerfectCover (pathReplacement.proj q) := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  let g := pathReplacement.proj q
  let i := pathReplacement.incl q
  have hi : IsPointwiseEquivalence i := isPointwiseEquivalence_of_section
    (pathReplacement.incl_snd q)
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id q.hom T.property)
  have hig : i ≫ g = q := pathReplacement.incl_proj q
  refine ⟨IsPerfectArtinStack.map_of_isEquivalence i
    (isEquivalence_points_of_isPointwiseEquivalence hi) hY,
    isUniversallyLeftAdjointable_iff_forall.2 fun A t =>
      (hasKeptUniversalArrows_comp_iff hi g t).1 ?_, pathReplacement.leftFibrations_points q, ?_⟩
  · rw [hig]
    exact isUniversallyLeftAdjointable_iff_forall.1 hq A t
  · have h : sheafPullback g ⋙ sheafPullback i = sheafPullback q := by
      rw [← sheafPullback_comp, hig]
    have : (sheafPullback g ⋙ sheafPullback i).ReflectsIsomorphisms := h ▸ inferInstance
    exact reflectsIsomorphisms_of_comp (sheafPullback g) (sheafPullback i)

namespace IsPerfectCover

variable {q : Y ⟶ T} {q' : Y' ⟶ T'}

/-- A perfect cover followed by an isomorphism is one. -/
theorem comp_isIso (hq : IsPerfectCover q) (e : T ⟶ T') [IsIso e] : IsPerfectCover (q ≫ e) := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have : (sheafPullback q).ReflectsIsomorphisms := hq.reflectsIsomorphisms
  have := (isPointwiseEquivalence_of_isIso e).isEquivalence_qcohHo_map
  have : IsIso (Hom.points e) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e))
  refine ⟨hq.isPerfectArtinStack, hq.isUniversallyLeftAdjointable.of_square
    (isPointwiseEquivalence_id Y) (isPointwiseEquivalence_of_isIso (inv e)) (by simp),
    leftHornInclusions.rlp.comp_mem _ _ hq.leftFibrations (MorphismProperty.rlp_of_isIso _ _), ?_⟩
  rw [sheafPullback_comp]
  exact inferInstanceAs (sheafPullback e ⋙ sheafPullback q).ReflectsIsomorphisms

/-- **Products of perfect covers are perfect covers.** -/
theorem prodMap (hq : IsPerfectCover q) (hq' : IsPerfectCover q') :
    IsPerfectCover (prod.map q q') := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have : (sheafPullback q).ReflectsIsomorphisms := hq.reflectsIsomorphisms
  have : (sheafPullback q').ReflectsIsomorphisms := hq'.reflectsIsomorphisms
  have e : prod.map q (𝟙 Y') ≫ prod.map (𝟙 T) q' = prod.map q q' := by
    rw [prodMap_comp_prodMap, Category.comp_id, Category.id_comp]
  have s₁ := isPullback_points_of_bases (isPullback_points_prodFst T Y')
    (isPullback_points_prodFst Y Y') (prod.map_fst q (𝟙 Y'))
    ((prod.map_snd _ _).trans (Category.comp_id _))
  have s₂ := isPullback_points_of_bases (isPullback_points_prodSnd T T')
    (isPullback_points_prodSnd T Y') (prod.map_snd (𝟙 T) q')
    ((prod.map_fst _ _).trans (Category.comp_id _))
  refine ⟨isPerfectArtinStack_prod hq.isPerfectArtinStack hq'.isPerfectArtinStack, ?_, ?_, ?_⟩
  · rw [← e]
    exact .comp (fun A t => (hq.isUniversallyLeftAdjointable.of_isPullback hq.leftFibrations
      s₁.flip).isLeftAdjointableAt_field _)
      (hq'.isUniversallyLeftAdjointable.of_isPullback hq'.leftFibrations s₂.flip)
  · rw [← e]
    exact leftHornInclusions.rlp.comp_mem _ _
      (MorphismProperty.of_isPullback s₁.flip hq.leftFibrations)
      (MorphismProperty.of_isPullback s₂.flip hq'.leftFibrations)
  · have := reflectsIsomorphisms_sheafPullback_prodMap T q'
    have := reflectsIsomorphisms_sheafPullback_prodMap_left q Y'
    rw [← e, sheafPullback_comp]
    exact inferInstanceAs (sheafPullback (prod.map (𝟙 T) q') ⋙
      sheafPullback (prod.map q (𝟙 Y'))).ReflectsIsomorphisms

end IsPerfectCover

end SatakeTheory.CoarseFunctor
