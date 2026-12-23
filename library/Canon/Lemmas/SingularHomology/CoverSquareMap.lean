/-
Maps of squares of open sets that are bijective on homology.
-/
import Canon.Lemmas.SingularHomology.CoverSquareIso

/-!
# Maps between covers by two open sets

A continuous map that sends one square of open sets into another and is bijective on homology on
three of the corners is bijective on the fourth: the five lemma for the Mayer–Vietoris sequences.

## Main results

* `SingularHomology.IsCoverSquare.bijective_map_union`: the union from the pieces and their
  intersection.
* `SingularHomology.IsCoverSquare.bijective_map_left`: a piece from the union and the intersection.
* `SingularHomology.bijective_map_of_openCover`, `SingularHomology.bijective_map_left_of_openCover`:
  the same for covers of whole spaces.
* `SingularHomology.bijective_map_of_homotopyInverse`, `SingularHomology.bijective_map_of_conj`:
  maps bijective on homology.
-/

universe w v t

open CategoryTheory Limits AlgebraicTopology Function

namespace SingularHomology

variable {X X' : Type w} [TopologicalSpace X] [TopologicalSpace X'] {R : Type v} [CommRing R]
  (M : ModuleCat.{max w t} R)

namespace IsCoverSquare

variable {Q A B S : Set X} {Q' A' B' S' : Set X'} (h : IsCoverSquare Q A B S)
  (h' : IsCoverSquare Q' A' B' S') (f : C(X, X')) (hA : Set.MapsTo f A A')
  (hB : Set.MapsTo f B B')

/-- **Five lemma, at the union.** A map of squares that is bijective on homology on the two pieces
and on their intersection is bijective on the union. -/
theorem bijective_map_union
    (hQ : ∀ k, Bijective (subspaceHomologyMap M f (h.mapsTo_inter h' hA hB) k))
    (hA' : ∀ k, Bijective (subspaceHomologyMap M f hA k))
    (hB' : ∀ k, Bijective (subspaceHomologyMap M f hB k)) (k : ℕ) :
    Bijective (subspaceHomologyMap M f (h.mapsTo_union h' hA hB) k) := by
  have hS := h.mapsTo_union h' hA hB
  have hQm := h.mapsTo_inter h' hA hB
  have lA := fun k u => subspaceHomologyMap_incl M f h.left_subset h'.left_subset hA hS k u
  have lB := fun k u => subspaceHomologyMap_incl M f h.right_subset h'.right_subset hB hS k u
  -- differences of classes of the pieces with zero image vanish
  have key : ∀ (k : ℕ) (u : subspaceHomology M A k) (v : subspaceHomology M B k),
      subspaceHomologyMap M f hS k (subspaceHomologyIncl M h.left_subset k u -
        subspaceHomologyIncl M h.right_subset k v) = 0 →
      subspaceHomologyIncl M h.left_subset k u - subspaceHomologyIncl M h.right_subset k v =
        0 := by
    intro k u v huv
    rw [map_sub, sub_eq_zero, lA, lB] at huv
    obtain ⟨z', hzA, hzB⟩ := (h'.incl_eq_incl_iff M k _ _).1 huv
    obtain ⟨z, rfl⟩ := (hQ k).2 z'
    rw [← subspaceHomologyMap_incl M f h.subset_left h'.subset_left hQm hA] at hzA
    rw [← subspaceHomologyMap_incl M f h.subset_right h'.subset_right hQm hB] at hzB
    rw [← (hA' k).1 hzA, ← (hB' k).1 hzB, h.incl_left_incl, sub_self]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    cases k with
    | zero =>
      obtain ⟨u, v, rfl⟩ := h.exists_incl_sub_incl_eq M x
      exact key 0 u v hx
    | succ k =>
      have hbd : h.bd M k x = 0 := by
        apply (hQ k).1
        rw [← h.bd_map M h' f hA hB k x, hx, map_zero, map_zero]
      obtain ⟨u, v, rfl⟩ := (h.bd_eq_zero_iff M k x).1 hbd
      exact key (k + 1) u v hx
  · intro x'
    -- differences of classes of the pieces are images
    have lift : ∀ (k : ℕ) (u' : subspaceHomology M A' k) (v' : subspaceHomology M B' k),
        ∃ x, subspaceHomologyMap M f hS k x = subspaceHomologyIncl M h'.left_subset k u' -
          subspaceHomologyIncl M h'.right_subset k v' := by
      intro k u' v'
      obtain ⟨u, rfl⟩ := (hA' k).2 u'
      obtain ⟨v, rfl⟩ := (hB' k).2 v'
      exact ⟨subspaceHomologyIncl M h.left_subset k u -
        subspaceHomologyIncl M h.right_subset k v, by rw [map_sub, lA, lB]⟩
    cases k with
    | zero =>
      obtain ⟨u', v', rfl⟩ := h'.exists_incl_sub_incl_eq M x'
      exact lift 0 u' v'
    | succ k =>
      obtain ⟨z, hz⟩ := (hQ k).2 (h'.bd M k x')
      obtain ⟨x, rfl⟩ : ∃ x, h.bd M k x = z := by
        refine (h.exists_bd_eq_iff M k z).2 ⟨(hA' k).1 ?_, (hB' k).1 ?_⟩
        · rw [subspaceHomologyMap_incl M f h.subset_left h'.subset_left hQm hA, hz,
            h'.incl_left_bd, map_zero]
        · rw [subspaceHomologyMap_incl M f h.subset_right h'.subset_right hQm hB, hz,
            h'.incl_right_bd, map_zero]
      obtain ⟨u', v', huv⟩ :=
        (h'.bd_eq_zero_iff M k (x' - subspaceHomologyMap M f hS (k + 1) x)).1 (by
          rw [map_sub, h.bd_map M h' f hA hB k x, hz, sub_self])
      obtain ⟨y, hy⟩ := lift (k + 1) u' v'
      exact ⟨x + y, by rw [map_add, hy, huv, add_sub_cancel]⟩

/-- **Five lemma, at a piece.** A map of squares that is bijective on homology on the union and on
the intersection is bijective on each piece. -/
theorem bijective_map_left
    (hQ : ∀ k, Bijective (subspaceHomologyMap M f (h.mapsTo_inter h' hA hB) k))
    (hS' : ∀ k, Bijective (subspaceHomologyMap M f (h.mapsTo_union h' hA hB) k)) (k : ℕ) :
    Bijective (subspaceHomologyMap M f hA k) := by
  have hS := h.mapsTo_union h' hA hB
  have hQm := h.mapsTo_inter h' hA hB
  have lA := fun k u => subspaceHomologyMap_incl M f h.left_subset h'.left_subset hA hS k u
  have lB := fun k u => subspaceHomologyMap_incl M f h.right_subset h'.right_subset hB hS k u
  have lQ := fun k z => subspaceHomologyMap_incl M f h.subset_left h'.subset_left hQm hA k z
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 : subspaceHomologyIncl M h.left_subset k u = 0 := by
      apply (hS' k).1
      rw [lA, hu, map_zero, map_zero]
    obtain ⟨z, rfl, hz⟩ := (h.incl_eq_incl_iff M k u 0).1 (by rw [h1, map_zero])
    obtain ⟨x', hx'⟩ := (h'.exists_bd_eq_iff M k (subspaceHomologyMap M f hQm k z)).2
      ⟨by rw [← lQ, hu],
        by rw [← subspaceHomologyMap_incl M f h.subset_right h'.subset_right hQm hB, hz,
          map_zero]⟩
    obtain ⟨x, rfl⟩ := (hS' (k + 1)).2 x'
    rw [h.bd_map M h' f hA hB k x] at hx'
    rw [← (hQ k).1 hx', h.incl_left_bd]
  · intro u'
    obtain ⟨x, hx⟩ := (hS' k).2 (subspaceHomologyIncl M h'.left_subset k u')
    obtain ⟨a, b, rfl⟩ : ∃ a b, subspaceHomologyIncl M h.left_subset k a -
        subspaceHomologyIncl M h.right_subset k b = x := by
      cases k with
      | zero => exact h.exists_incl_sub_incl_eq M x
      | succ k =>
        refine (h.bd_eq_zero_iff M k x).1 ((hQ k).1 ?_)
        rw [← h.bd_map M h' f hA hB k x, hx, map_zero]
        exact (h'.bd_eq_zero_iff M k _).2 ⟨u', 0, by rw [map_zero, sub_zero]⟩
    have h2 : subspaceHomologyIncl M h'.left_subset k (u' - subspaceHomologyMap M f hA k a) =
        subspaceHomologyIncl M h'.right_subset k (-subspaceHomologyMap M f hB k b) := by
      rw [map_sub, map_neg, ← hx, map_sub, lA, lB]
      abel
    obtain ⟨z', hz', -⟩ := (h'.incl_eq_incl_iff M k _ _).1 h2
    obtain ⟨z, rfl⟩ := (hQ k).2 z'
    exact ⟨a + subspaceHomologyIncl M h.subset_left k z, by
      rw [map_add, lQ, hz', add_sub_cancel]⟩

end IsCoverSquare

section Cover

variable {A B : Set X} {A' B' : Set X'} (f : C(X, X')) (hA : Set.MapsTo f A A')
  (hB : Set.MapsTo f B B')

/-- The map on the homology of a space, through the subspace `Set.univ`. -/
theorem bijective_map_iff_univ (k : ℕ) :
    Bijective (subspaceHomologyMap M f (Set.mapsTo_univ f Set.univ) k) ↔
      Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
        (TopCat.ofHom f)) := by
  have e : (univHomologyEquiv M k) ∘ subspaceHomologyMap M f (Set.mapsTo_univ f Set.univ) k =
      (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map (TopCat.ofHom f)).hom ∘
        univHomologyEquiv M k :=
    funext fun x => univHomologyEquiv_map M f k x
  rw [← (univHomologyEquiv (X := X') M k).bijective.of_comp_iff', e,
    Bijective.of_comp_iff _ (univHomologyEquiv (X := X) M k).bijective]

/-- A map of covers by two open sets that is bijective on homology on both sets and on their
intersections is bijective on homology. -/
theorem bijective_map_of_openCover (hAo : IsOpen A) (hBo : IsOpen B) (hAo' : IsOpen A')
    (hBo' : IsOpen B') (hcov : A ∪ B = Set.univ) (hcov' : A' ∪ B' = Set.univ)
    (hQ : ∀ k, Bijective (subspaceHomologyMap M f (hA.inter_inter hB) k))
    (hA' : ∀ k, Bijective (subspaceHomologyMap M f hA k))
    (hB' : ∀ k, Bijective (subspaceHomologyMap M f hB k)) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom f)) :=
  (bijective_map_iff_univ M f k).1
    (IsCoverSquare.bijective_map_union M ⟨hAo, hBo, rfl, hcov⟩ ⟨hAo', hBo', rfl, hcov'⟩ f hA hB
      hQ hA' hB' k)

/-- A map of covers by two open sets that is bijective on homology, also on the intersections, is
bijective on homology on the first set. -/
theorem bijective_map_left_of_openCover (hAo : IsOpen A) (hBo : IsOpen B) (hAo' : IsOpen A')
    (hBo' : IsOpen B') (hcov : A ∪ B = Set.univ) (hcov' : A' ∪ B' = Set.univ)
    (hQ : ∀ k, Bijective (subspaceHomologyMap M f (hA.inter_inter hB) k))
    (hf : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom f))) (k : ℕ) :
    Bijective (subspaceHomologyMap M f hA k) :=
  IsCoverSquare.bijective_map_left M ⟨hAo, hBo, rfl, hcov⟩ ⟨hAo', hBo', rfl, hcov'⟩ f hA hB hQ
    (fun k => (bijective_map_iff_univ M f k).2 (hf k)) k

end Cover

section Conj

variable {Y Y' : Type w} [TopologicalSpace Y] [TopologicalSpace Y']

/-- A map with a homotopy inverse is bijective on homology. -/
theorem bijective_map_of_homotopyInverse (f : C(X, Y)) (g : C(Y, X))
    (h₁ : (g.comp f).Homotopic (ContinuousMap.id X))
    (h₂ : (f.comp g).Homotopic (ContinuousMap.id Y)) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom f)) :=
  (singularHomologyIsoOfHomotopyEquiv M k ⟨f, g, h₁, h₂⟩).toLinearEquiv.bijective

/-- The map induced by a composite, at a class. -/
theorem map_comp_class (f : C(X, Y)) (g : C(Y, Y')) (k : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).obj (TopCat.of X)) :
    ((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map (TopCat.ofHom (g.comp f)) x =
      ((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map (TopCat.ofHom g)
        (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map (TopCat.ofHom f) x) := by
  rw [TopCat.ofHom_comp, Functor.map_comp]
  rfl

/-- A composite of maps that are bijective on homology is bijective on homology. -/
theorem bijective_map_comp (f : C(X, Y)) (g : C(Y, Y'))
    (hf : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom f)))
    (hg : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom g))) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom (g.comp f))) := by
  rw [funext (map_comp_class M f g k)]
  exact (hg k).comp (hf k)

/-- If a composite and its second map are bijective on homology, so is the first. -/
theorem bijective_map_of_comp (f : C(X, Y)) (g : C(Y, Y'))
    (hg : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom g)))
    (hgf : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom (g.comp f)))) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom f)) := by
  have h := hgf k
  rw [funext (map_comp_class M f g k)] at h
  exact (Bijective.of_comp_iff' (hg k) _).1 h

/-- A homeomorphism is bijective on homology. -/
theorem bijective_map_homeomorph (e : X ≃ₜ Y) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom (e : C(X, Y)))) :=
  bijective_map_of_homotopyInverse M (e : C(X, Y)) (e.symm : C(Y, X))
    e.toHomotopyEquiv.left_inv e.toHomotopyEquiv.right_inv k

/-- Maps conjugate by homeomorphisms are bijective on homology together. -/
theorem bijective_map_of_conj (f : C(X, Y)) (g : C(X', Y')) (e : X ≃ₜ X') (e' : Y ≃ₜ Y')
    (h : ∀ x, g (e x) = e' (f x))
    (hg : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom g))) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom f)) := by
  refine bijective_map_of_comp M f (e' : C(Y, Y')) (bijective_map_homeomorph M e') (fun k => ?_) k
  rw [show (e' : C(Y, Y')).comp f = g.comp (e : C(X, X')) from
    ContinuousMap.ext fun x => (h x).symm]
  exact bijective_map_comp M _ g (bijective_map_homeomorph M e) hg k

end Conj

end SingularHomology
