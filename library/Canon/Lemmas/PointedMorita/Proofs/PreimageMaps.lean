import Canon.Lemmas.Checks.PointedMorita.Proofs.Pushforward
import Canon.Lemmas.PointedMorita.Stratification

/-!
# Push-forwards of factorization algebras along partial maps

A continuous map that is defined on an open subset of a space `X`, with values in `Y`, takes open
subsets of `Y` to open subsets of `X`, their preimages.  So every factorization algebra on `X` has a
push-forward on `Y`, the push-forward of its restriction to the domain of the map.

## Main definitions

* `FactorizationHomology.IsPreimageMap`: the properties of preimages under such a map.

## Main results

* `FactorizationHomology.IsFactorizationAlgebra.comp_mapOpens`: push-forwards are factorization
  algebras.
* `FactorizationHomology.Stratification.isPreimageMap_preimage`: maps between sets of copies and
  collapse maps have push-forwards.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A monotone map from the open subsets of `Y` to those of `X` *is a preimage map* if it preserves
disjointness, unions and intersections, and every finite subset of a preimage comes from a finite
subset of `Y`. -/
structure IsPreimageMap (P : Opens Y →o Opens X) : Prop where
  disjoint : ∀ U V : Opens Y, Disjoint (U : Set Y) V → Disjoint (P U : Set X) (P V)
  iSup : ∀ {ι : Type} (U : ι → Opens Y), P (⨆ i, U i) = ⨆ i, P (U i)
  inf_le : ∀ U V, P U ⊓ P V ≤ P (U ⊓ V)
  exists_finset : ∀ (U : Opens Y) (t : Finset X), (t : Set X) ⊆ P U → ∃ t' : Finset Y,
    (t' : Set Y) ⊆ U ∧ ∀ W : Opens Y, (t' : Set Y) ⊆ W → (t : Set X) ⊆ P W

/-- The preimages under a partial map, given as a functional relation. -/
theorem IsPreimageMap.of_rel {P : Opens Y →o Opens X} {R : X → Y → Prop}
    (hR : ∀ x y y', R x y → R x y' → y = y') (h : ∀ U x, x ∈ P U ↔ ∃ y ∈ U, R x y) :
    IsPreimageMap P where
  disjoint U V hUV := Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨y, hy, hxy⟩ := (h U x).1 hx
    obtain ⟨y', hy', hxy'⟩ := (h V x).1 hx'
    exact Set.disjoint_left.1 hUV hy (hR x y y' hxy hxy' ▸ hy')
  iSup U := by
    ext x
    simp only [SetLike.mem_coe, h, Opens.mem_iSup]
    exact ⟨fun ⟨y, ⟨i, hi⟩, hy⟩ => ⟨i, y, hi, hy⟩, fun ⟨i, y, hi, hy⟩ => ⟨y, ⟨i, hi⟩, hy⟩⟩
  inf_le U V x hx := by
    obtain ⟨y, hy, hxy⟩ := (h U x).1 hx.1
    obtain ⟨y', hy', hxy'⟩ := (h V x).1 hx.2
    exact (h _ x).2 ⟨y, ⟨hy, hR x y y' hxy hxy' ▸ hy'⟩, hxy⟩
  exists_finset U t ht := by
    classical
    choose y hy hxy using fun x : t => (h U x).1 (ht x.2)
    refine ⟨Finset.univ.image y, ?_, fun W hW x hx => (h W x).2 ⟨y ⟨x, hx⟩, hW ?_, hxy ⟨x, hx⟩⟩⟩
    · intro z hz
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact hy x
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))

variable {P : Opens Y →o Opens X}

/-- The preimages of the opens of a sieve, in the sieve that the preimages of a cover generate. -/
def mapSieve (P : Opens Y →o Opens X) (S : Set (Opens Y)) :
    OpenFam.Sieve S ⥤ OpenFam.Sieve (P '' S) where
  obj W := ⟨P W.open', W.exists_le.elim fun W' h =>
    ⟨_, Set.mem_image_of_mem _ h.1, P.monotone h.2⟩⟩
  map g := ⟨P.monotone g.down⟩

/-- The preimages of the opens of a sieve are cofinal in the sieve of the preimages. -/
theorem IsPreimageMap.isCofinal_mapSieve (hP : IsPreimageMap P) (S : Set (Opens Y)) :
    InfinityCat.IsCofinal (nerveMap (mapSieve P S)) :=
  Checks.isCofinal_nerveMap_of_isCofiltered.{0, u} _ fun V =>
    { cone_objs := fun a b =>
        ⟨StructuredArrow.mk (Y := (⟨a.right.open' ⊓ b.right.open', a.right.exists_le.elim
            fun W' h => ⟨W', h.1, inf_le_left.trans h.2⟩⟩ : OpenFam.Sieve S))
            (PLift.up ((le_inf a.hom.down b.hom.down).trans (hP.inf_le _ _))),
          StructuredArrow.homMk (PLift.up inf_le_left) (Subsingleton.elim _ _),
          StructuredArrow.homMk (PLift.up inf_le_right) (Subsingleton.elim _ _), trivial⟩
      cone_maps := fun a _ _ _ => ⟨a, 𝟙 a, congrArg (𝟙 a ≫ ·) (StructuredArrow.ext _ _
        (Subsingleton.elim _ _))⟩
      nonempty := by
        obtain ⟨_, ⟨W, hW, rfl⟩, h⟩ := V.exists_le
        exact ⟨StructuredArrow.mk (Y := (⟨W, W, hW, le_rfl⟩ : OpenFam.Sieve S)) (PLift.up h)⟩ }

/-- **The push-forward of a factorization algebra along a partial map is a factorization
algebra.** -/
theorem IsFactorizationAlgebra.comp_mapOpens {C : SymmetricMonoidalInfinityCategory.{u}}
    {A : nerve (OpenFam X) ⟶ C.total} (hA : IsFactorizationAlgebra C A) (hP : IsPreimageMap P) :
    IsFactorizationAlgebra C (nerveMap (OpenFam.mapOpens P hP.disjoint) ≫ A) := by
  let F := OpenFam.mapOpens P hP.disjoint
  refine ⟨OpenFam.isOperadMap_mapOpens _ _ hA.1, fun U hU => ?_, fun U S hS h => ?_⟩
  · have hU' : Pairwise fun a a' => Disjoint ((F.obj U).mem a : Set X)
        ((F.obj U).mem a') := fun a a' hne => hP.disjoint _ _ (hU hne)
    have key : ∀ (V : Opens X) (e : V = ⨆ a, (F.obj U).mem a)
        (g : F.obj U ⟶ OpenFam.single.obj V)
        (_ : g.1 = fun _ => some (0 : Fin 1)),
        ComposableArrows.mk₁ g = ComposableArrows.mk₁ (OpenFam.toUnion _ hU') := by
      rintro V rfl g hg
      exact congrArg _ (Subtype.ext hg)
    have := hA.2.1 _ hU'
    rw [← key (P (⨆ a, U.mem a)) (hP.iSup _) (F.map (U.toUnion hU)) rfl] at this
    change IsCoCartesianEdge _ (A.app _ ((nerveMap F).app _ _))
    rw [nerveMap_app_mk₁]
    exact this
  · have hin := C.isSymmetricMonoidal.isCoCartesianFibration.1
    have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre C.proj _
    have hS' : ∀ W ∈ P '' S, W ≤ P U := by
      rintro _ ⟨W, hW, rfl⟩
      exact P.monotone (hS W hW)
    obtain ⟨k, c, h₁, h₂, h₃⟩ := hA.2.2 (P U) _ hS' fun t ht => by
      obtain ⟨t', ht', h'⟩ := hP.exists_finset U t ht
      obtain ⟨W, hW, hW'⟩ := h t' ht'
      exact ⟨_, Set.mem_image_of_mem _ hW, h' W hW'⟩
    refine ⟨nerveMap (mapSieve P S) ▷ Δ[1] ≫ k, c, ?_, h₂.trans ?_,
      ((hP.isCofinal_mapSieve S).isColimitCocone_precomp_iff h₃.1).2 h₃⟩
    · rw [Category.assoc, h₁, ← Category.assoc, whiskerRight_nerveMap_comp_nerveHomotopy,
        ← Category.assoc, nerveHomotopy_comp_nerveMap_eq_whiskerRight]
      rfl
    · exact congrArg _ (ComposableArrows.ext₀ rfl)

/-- Pointed maps between sets of copies and collapse maps have push-forwards. -/
theorem Stratification.isPreimageMap_preimage {n m : ℕ} {X Y : Stratification n m}
    {r r' : HigherCat.SegalGamma} (φ : r ⟶ r') (f : X ⟶ Y) :
    IsPreimageMap (preimage.{u} φ f) :=
  .of_rel (fun _ _ _ h h' => Prod.ext (Option.some_injective _ (h.1.symm.trans h'.1))
    (h.2.unique h'.2)) fun _ _ => Iff.rfl

end FactorizationHomology
