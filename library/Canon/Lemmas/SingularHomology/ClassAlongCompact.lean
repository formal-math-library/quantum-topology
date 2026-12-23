/-
Existence of classes along compact sets with prescribed restrictions to points.
-/
import Canon.Lemmas.SingularHomology.DetectionUnion
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Classes along compact sets

For closed subsets `A` and `B` of a space `Y`, a class along `A` and a class along `B` with the
same restriction to `A ∩ B` are the restrictions of a class along `A ∪ B`.  Consequently, when
the classes of degree `i + 1` along compact sets are detected by points, a family of local
classes which near every point of a compact set `K` comes from one class is the family of
restrictions of a class along `K`.

Route: Hatcher, Lemma 3.27 (a); the gluing is the Mayer–Vietoris sequence of the homology along
closed sets, read off the connecting maps of two triples.

## Main results

* `AlgebraicTopology.homologyAlong.exists_restrict_union_eq`: the union step.
* `AlgebraicTopology.homologyAlong.exists_restrict_eq_of_isCompact`: classes along compact sets.
-/

open CategoryTheory Limits Set
open scoped Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y]

/-- **Gluing along a union of two closed sets.**  Classes along closed sets `A` and `B` with the
same restriction to `A ∩ B` are the restrictions of a class along `A ∪ B`. -/
theorem homologyAlong.exists_restrict_union_eq {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (i : ℕ) (αA : homologyAlong R A (i + 1)) (αB : homologyAlong R B (i + 1))
    (h : (homologyAlong.restrict R (inter_subset_left : A ∩ B ⊆ A) (i + 1)).hom αA =
      (homologyAlong.restrict R (inter_subset_right : A ∩ B ⊆ B) (i + 1)).hom αB) :
    ∃ α : homologyAlong R (A ∪ B) (i + 1),
      (homologyAlong.restrict R (subset_union_left : A ⊆ A ∪ B) (i + 1)).hom α = αA ∧
        (homologyAlong.restrict R (subset_union_right : B ⊆ A ∪ B) (i + 1)).hom α = αB := by
  -- the two triples and the map of the first into the second
  have h₁ : Aᶜ ⊆ (univ : Set Y) := subset_univ _
  have h₂ : (A ∪ B)ᶜ ⊆ Aᶜ := compl_subset_compl.2 subset_union_left
  have k₁ : (A ∩ B)ᶜ ⊆ (univ : Set Y) := subset_univ _
  have k₂ : Bᶜ ⊆ (A ∩ B)ᶜ := compl_subset_compl.2 inter_subset_right
  have m₁ : MapsTo (ContinuousMap.id Y) Aᶜ (A ∩ B)ᶜ :=
    fun x hx => compl_subset_compl.2 inter_subset_left hx
  have m₂ : MapsTo (ContinuousMap.id Y) (A ∪ B)ᶜ Bᶜ :=
    fun x hx => compl_subset_compl.2 subset_union_right hx
  have hS := tripleShortComplex_shortExact R (univ : Set Y) Aᶜ (A ∪ B)ᶜ h₁ h₂
  have hT := tripleShortComplex_shortExact R (univ : Set Y) (A ∩ B)ᶜ Bᶜ k₁ k₂
  let φ : tripleShortComplex R (univ : Set Y) Aᶜ (A ∪ B)ᶜ h₁ h₂ ⟶
      tripleShortComplex R (univ : Set Y) (A ∩ B)ᶜ Bᶜ k₁ k₂ :=
    ShortComplex.homMk (relativeChainMap R (ContinuousMap.id Y) h₂ k₂ m₁ m₂)
      (relativeChainMap R (ContinuousMap.id Y) (h₂.trans h₁) (k₂.trans k₁) (fun _ hx => hx) m₂)
      (relativeChainMap R (ContinuousMap.id Y) h₁ k₁ (fun _ hx => hx) m₁)
      ((relativeChainMap_comp R _ _ h₂ k₂ (k₂.trans k₁) m₁ m₂ (mapsTo_univ _ _)
          (mapsTo_id _)).symm.trans
        (relativeChainMap_comp R _ _ h₂ (h₂.trans h₁) (k₂.trans k₁) (mapsTo_univ _ _) (mapsTo_id _)
          (mapsTo_univ _ _) m₂))
      ((relativeChainMap_comp R _ _ (h₂.trans h₁) (k₂.trans k₁) k₁ (mapsTo_univ _ _) m₂
          (mapsTo_univ _ _) (fun _ hx => k₂ hx)).symm.trans
        (relativeChainMap_comp R _ _ (h₂.trans h₁) h₁ k₁ (mapsTo_univ _ _) (fun _ hx => h₂ hx)
          (mapsTo_univ _ _) m₁))
  -- excision
  have hexc : ∀ j, IsIso (relativeHomology.map R (ContinuousMap.id Y) h₂ k₂ m₁ m₂ j) := by
    intro j
    refine relativeHomology.isIso_map_excision' R (Z := A \ B) (O := Bᶜ) k₂ h₂ ?_ ?_
      hB.isOpen_compl ?_ inter_subset_left _ _ j
    · ext x
      simp only [mem_compl_iff, mem_sdiff, mem_inter_iff]
      tauto
    · ext x
      simp only [mem_compl_iff, mem_sdiff, mem_union]
      tauto
    · rintro x ⟨hx, hxAB⟩
      have hxA : x ∈ A := hA.closure_subset_iff.2 sdiff_subset hx
      exact fun hxB => hxAB ⟨hxA, hxB⟩
  -- the class along `A` lifts to the union
  have hδT : (hT.δ (i + 1) i rfl).hom
      ((HomologicalComplex.homologyMap φ.τ₃ (i + 1)).hom αA) = 0 := by
    refine (congrArg (hT.δ (i + 1) i rfl).hom h).trans ?_
    exact congrArg (fun f => f.hom αB) (hT.comp_δ (i + 1) i rfl)
  have hnat : (HomologicalComplex.homologyMap φ.τ₁ i).hom ((hS.δ (i + 1) i rfl).hom αA) =
      (hT.δ (i + 1) i rfl).hom ((HomologicalComplex.homologyMap φ.τ₃ (i + 1)).hom αA) :=
    congrArg (fun f => f.hom αA)
      (HomologicalComplex.HomologySequence.δ_naturality φ hS hT (i + 1) i rfl)
  have hinj : Function.Injective
      (relativeHomology.map R (ContinuousMap.id Y) h₂ k₂ m₁ m₂ i).hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  have hδA : (hS.δ (i + 1) i rfl).hom αA = 0 :=
    hinj ((hnat.trans hδT).trans (map_zero _).symm)
  obtain ⟨α₀, hα₀'⟩ : ∃ α₀ : homologyAlong R (A ∪ B) (i + 1),
      (homologyAlong.restrict R (subset_union_left : A ⊆ A ∪ B) (i + 1)).hom α₀ = αA :=
    (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₃ (i + 1) i rfl) αA hδA
  -- correct it by a class which dies along `A`
  set d := αB -
    (homologyAlong.restrict R (subset_union_right : B ⊆ A ∪ B) (i + 1)).hom α₀ with hd
  have hd0 : (homologyAlong.restrict R (inter_subset_right : A ∩ B ⊆ B) (i + 1)).hom d = 0 := by
    rw [hd, map_sub, homologyAlong.restrict_restrict, ← h, ← hα₀',
      homologyAlong.restrict_restrict, sub_self]
  obtain ⟨β', hβ'⟩ : ∃ β' : relativeHomology R (A ∩ B)ᶜ Bᶜ k₂ (i + 1),
      (HomologicalComplex.homologyMap
        (tripleShortComplex R (univ : Set Y) (A ∩ B)ᶜ Bᶜ k₁ k₂).f (i + 1)).hom β' = d :=
    (ShortComplex.moduleCat_exact_iff _).1 (hT.homology_exact₂ (i + 1)) d hd0
  obtain ⟨β, hβ⟩ := (ConcreteCategory.bijective_of_isIso
    (relativeHomology.map R (ContinuousMap.id Y) h₂ k₂ m₁ m₂ (i + 1))).2 β'
  let f : relativeHomology R Aᶜ (A ∪ B)ᶜ h₂ (i + 1) ⟶ homologyAlong R (A ∪ B) (i + 1) :=
    HomologicalComplex.homologyMap (tripleShortComplex R (univ : Set Y) Aᶜ (A ∪ B)ᶜ h₁ h₂).f _
  let f' : relativeHomology R (A ∩ B)ᶜ Bᶜ k₂ (i + 1) ⟶ homologyAlong R B (i + 1) :=
    HomologicalComplex.homologyMap (tripleShortComplex R (univ : Set Y) (A ∩ B)ᶜ Bᶜ k₁ k₂).f _
  have hfA : f ≫ homologyAlong.restrict R (subset_union_left : A ⊆ A ∪ B) (i + 1) = 0 :=
    (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      ((congrArg (fun g => HomologicalComplex.homologyMap g (i + 1))
        (tripleShortComplex R (univ : Set Y) Aᶜ (A ∪ B)ᶜ h₁ h₂).zero).trans
          (HomologicalComplex.homologyMap_zero _ _ _))
  have hfB : f ≫ homologyAlong.restrict R (subset_union_right : B ⊆ A ∪ B) (i + 1) =
      relativeHomology.map R (ContinuousMap.id Y) h₂ k₂ m₁ m₂ (i + 1) ≫ f' :=
    ((HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      (congrArg (fun g => HomologicalComplex.homologyMap g (i + 1)) φ.comm₁₂.symm)).trans
        (HomologicalComplex.homologyMap_comp _ _ _)
  refine ⟨α₀ + f.hom β, ?_, ?_⟩
  · rw [map_add, hα₀', show (homologyAlong.restrict R (subset_union_left : A ⊆ A ∪ B)
      (i + 1)).hom (f.hom β) = 0 from congrArg (fun g => g.hom β) hfA, add_zero]
  · have hc : (homologyAlong.restrict R (subset_union_right : B ⊆ A ∪ B) (i + 1)).hom (f.hom β) =
        d :=
      (congrArg (fun g => g.hom β) hfB).trans ((congrArg f'.hom hβ).trans hβ')
    rw [map_add, hc, hd, add_sub_cancel]

variable {R}

/-- **Classes along compact sets.**  Let the classes of degree `i + 1` along the compact subsets
of a Hausdorff space be detected by points, and let `ν` be a family of classes at the points of
a compact set `K` such that every point of `K` has a closed neighbourhood with a class along it
restricting to `ν` at its points in `K`.  Then `ν` is the family of restrictions of a class
along `K`. -/
theorem homologyAlong.exists_restrict_eq_of_isCompact [T2Space Y] {i : ℕ}
    (hdet : ∀ A : Set Y, IsCompact A → IsDetectedAlong R (i + 1) A) {K : Set Y} (hK : IsCompact K)
    (ν : ∀ x ∈ K, homologyAlong R ({x} : Set Y) (i + 1))
    (hloc : ∀ x ∈ K, ∃ N ∈ 𝓝 x, IsClosed N ∧ ∃ z : homologyAlong R N (i + 1),
      ∀ y (hy : y ∈ N) (hyK : y ∈ K),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) (i + 1)).hom z = ν y hyK) :
    ∃ α : homologyAlong R K (i + 1), ∀ y (hy : y ∈ K),
      (homologyAlong.restrict R (singleton_subset_iff.2 hy) (i + 1)).hom α = ν y hy := by
  classical
  choose N hN hNc z hz using fun x : K => hloc x.1 x.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => interior (N x))
    (fun _ => isOpen_interior)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hN ⟨x, hx⟩)⟩
  have key : ∀ s : Finset K, ∃ α : homologyAlong R (⋃ x ∈ s, K ∩ N x) (i + 1),
      ∀ y (hy : y ∈ ⋃ x ∈ s, K ∩ N x) (hyK : y ∈ K),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) (i + 1)).hom α = ν y hyK := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun y hy => by simp at hy⟩
    | insert a s _ ih =>
      obtain ⟨β, hβ⟩ := ih
      let γ : homologyAlong R (K ∩ N a) (i + 1) :=
        (homologyAlong.restrict R (inter_subset_right : K ∩ N a ⊆ N a) (i + 1)).hom (z a)
      have hγ : ∀ y (hy : y ∈ K ∩ N a),
          (homologyAlong.restrict R (singleton_subset_iff.2 hy) (i + 1)).hom γ = ν y hy.1 :=
        fun y hy => (homologyAlong.restrict_restrict R _ _ _ _).trans (hz a y hy.2 hy.1)
      have hc : IsCompact (⋃ x ∈ s, K ∩ N x) :=
        s.isCompact_biUnion fun x _ => hK.inter_right (hNc x)
      have heq : (homologyAlong.restrict R
          (inter_subset_left : (K ∩ N a) ∩ (⋃ x ∈ s, K ∩ N x) ⊆ _) (i + 1)).hom γ =
          (homologyAlong.restrict R inter_subset_right (i + 1)).hom β := by
        refine sub_eq_zero.1
          (hdet _ ((hK.inter_right (hNc a)).inter hc) _ fun y hy => ?_)
        rw [map_sub]
        exact sub_eq_zero.2 (((homologyAlong.restrict_restrict R _ _ _ _).trans
          (hγ y hy.1)).trans ((homologyAlong.restrict_restrict R _ _ _ _).trans
          (hβ y hy.2 hy.1.1)).symm)
      obtain ⟨α, hαA, hαB⟩ := homologyAlong.exists_restrict_union_eq R
        (hK.inter_right (hNc a)).isClosed hc.isClosed i γ β heq
      refine ⟨(homologyAlong.restrict R (Finset.set_biUnion_insert a s _).subset (i + 1)).hom α,
        fun y hy hyK => ?_⟩
      rw [homologyAlong.restrict_restrict]
      rcases (Finset.set_biUnion_insert a s fun x => K ∩ N x).subset hy with hy' | hy'
      · rw [← homologyAlong.restrict_restrict R subset_union_left
          (singleton_subset_iff.2 hy') (i + 1) α, hαA, hγ y hy']
      · rw [← homologyAlong.restrict_restrict R subset_union_right
          (singleton_subset_iff.2 hy') (i + 1) α, hαB, hβ y hy' hyK]
  obtain ⟨α, hα⟩ := key t
  have hsub : K ⊆ ⋃ x ∈ t, K ∩ N x := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion₂.2 ⟨x, hx, hy, interior_subset hyx⟩
  exact ⟨(homologyAlong.restrict R hsub (i + 1)).hom α, fun y hy =>
    (homologyAlong.restrict_restrict R _ _ _ _).trans (hα y (hsub hy) hy)⟩

end AlgebraicTopology
