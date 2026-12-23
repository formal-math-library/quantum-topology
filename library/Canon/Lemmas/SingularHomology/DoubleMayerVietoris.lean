import Canon.Lemmas.SingularHomology.CoverSquare
import Canon.Lemmas.SingularHomology.GroupRingTorsion

/-!
# The iterated Mayer–Vietoris boundary of two covers by two open sets

Let a subspace `S` of a space be covered in two ways by two open sets, `S = A ∪ B = A' ∪ B'`,
and let `Q` be the intersection of the four sets.  The connecting map of the Mayer–Vietoris
sequence of `S = A ∪ B`, followed by the connecting map of the sequence of
`A ∩ B = (A ∩ B ∩ A') ∪ (A ∩ B ∩ B')`, is a map

  `H_(k+2)(S) → H_(k+1)(A ∩ B) → H_k(Q)`,

the *double boundary*.  This file defines it, on elements of singular homology with coefficients
in a module, and proves that it is natural, that it is injective when the pieces of the two
covers have no homology in the two degrees above `k`, and that its image consists of the classes
that die in the four triple intersections.  The case `S = Set.univ` is restated for the homology
of the space itself.

All statements are about elements: the homology groups are modules, the maps are linear maps.
Sets that are equal but are given by different expressions are never identified by rewriting: a
square of sets is given by its four corners and two equations.  These squares, their connecting
map `SingularHomology.IsCoverSquare.bd` and the maps induced on the homology of subspaces are
defined in `Canon.Lemmas.SingularHomology.CoverSquare`.

## Main definitions

* `SingularHomology.IsDoubleCover Q A B A' B' S`: two covers of `S` by two open sets, `Q` being
  the intersection of the four.
* `SingularHomology.IsDoubleCover.doubleBoundary`: the double boundary `H_(k+2)(S) → H_k(Q)`.
* `SingularHomology.univHomologyEquiv`, `SingularHomology.IsDoubleCover.spaceDoubleBoundary`:
  the homology of the subspace `Set.univ` is that of the space, and the double boundary on the
  homology of the space.

## Main results

* `SingularHomology.IsMayerVietorisSquare.exists_δ_apply_eq_iff`, `map_eq_map_iff`: exactness of
  the Mayer–Vietoris sequence of a square of spaces at the intersection and at the two pieces,
  on elements.
* `SingularHomology.IsCoverSquare.exists_bd_eq_iff`, `incl_eq_incl_iff`: the same for a square
  of subsets.
* `SingularHomology.IsCoverSquare.bd_injective`, `subsingleton_succ`: the connecting map is
  injective, and the union has no homology, when the pieces have none.
* `SingularHomology.IsDoubleCover.doubleBoundary_map`, `spaceDoubleBoundary_map`: the double
  boundary is natural; with the exchanged cover `h.symm` as target this covers maps that
  exchange the two covers.
* `SingularHomology.IsDoubleCover.doubleBoundary_injective`, `exists_doubleBoundary_eq_iff`,
  `spaceDoubleBoundary_injective`, `exists_spaceDoubleBoundary_eq_iff`: injectivity and image.
-/

universe w v t

open CategoryTheory Limits AlgebraicTopology

namespace SingularHomology

section ModuleCatBiprod

variable {S : Type*} [Ring S] {M N K : ModuleCat.{v} S}

/-- The value of a morphism into a biproduct of modules. -/
private theorem biprod_lift_apply (f : K ⟶ M) (g : K ⟶ N) (z : K) :
    (biprod.lift f g).hom z = (biprod.inl : M ⟶ M ⊞ N).hom (f.hom z) +
      (biprod.inr : N ⟶ M ⊞ N).hom (g.hom z) := by
  have h := congrArg (fun φ => φ.hom z) (biprod.lift_eq (f := f) (g := g))
  simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply] using h

/-- The first component of an element of a biproduct of modules given by its components. -/
private theorem biprod_fst_apply (a : M) (b : N) :
    (biprod.fst : M ⊞ N ⟶ M).hom ((biprod.inl : M ⟶ M ⊞ N).hom a +
      (biprod.inr : N ⟶ M ⊞ N).hom b) = a := by
  have h1 := congrArg (fun φ => φ.hom a) (biprod.inl_fst (X := M) (Y := N))
  have h2 := congrArg (fun φ => φ.hom b) (biprod.inr_fst (X := M) (Y := N))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h1 h2
  rw [map_add, h1, h2, add_zero]

/-- The second component of an element of a biproduct of modules given by its components. -/
private theorem biprod_snd_apply (a : M) (b : N) :
    (biprod.snd : M ⊞ N ⟶ N).hom ((biprod.inl : M ⟶ M ⊞ N).hom a +
      (biprod.inr : N ⟶ M ⊞ N).hom b) = b := by
  have h1 := congrArg (fun φ => φ.hom a) (biprod.inl_snd (X := M) (Y := N))
  have h2 := congrArg (fun φ => φ.hom b) (biprod.inr_snd (X := M) (Y := N))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h1 h2
  rw [map_add, h1, h2, zero_add]

/-- Elementwise exactness of `L ⟶ M ⊞ N ⟶ K`. -/
private theorem exists_eq_and_eq_of_exact {L : ModuleCat.{v} S} {i₀ : L ⟶ M} {i₁ : L ⟶ N}
    {f : M ⟶ K} {g : N ⟶ K} (w : biprod.lift i₀ i₁ ≫ biprod.desc f (-g) = 0)
    (hex : (ShortComplex.mk _ _ w).Exact) {a : M} {b : N} (hab : f.hom a = g.hom b) :
    ∃ z, i₀.hom z = a ∧ i₁.hom z = b := by
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex
    ((biprod.inl : M ⟶ M ⊞ N).hom a + (biprod.inr : N ⟶ M ⊞ N).hom b)
    ((biprod_desc_neg_apply f g _).trans (by
      rw [biprod_fst_apply, biprod_snd_apply]
      exact sub_eq_zero.2 hab))
  replace hz := (biprod_lift_apply i₀ i₁ z).symm.trans hz
  refine ⟨z, ?_, ?_⟩
  · have h3 := congrArg (biprod.fst : M ⊞ N ⟶ M).hom hz
    rwa [biprod_fst_apply, biprod_fst_apply] at h3
  · have h3 := congrArg (biprod.snd : M ⊞ N ⟶ N).hom hz
    rwa [biprod_snd_apply, biprod_snd_apply] at h3

end ModuleCatBiprod

namespace IsMayerVietorisSquare

variable {P A B Y : TopCat.{w}} {a : P ⟶ A} {b : P ⟶ B} {ja : A ⟶ Y} {jb : B ⟶ Y}
  {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The connecting map of a Mayer–Vietoris square followed by the map to the first piece is
zero. -/
theorem map_fst_δ (h : IsMayerVietorisSquare a b ja jb) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).obj Y) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map a).hom
      ((h.δ M n).hom x) = 0 := by
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom (φ ≫ biprod.fst) x) (h.δ_comp_lift M n)
  simpa only [Category.assoc, biprod.lift_fst, zero_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h1

/-- The connecting map of a Mayer–Vietoris square followed by the map to the second piece is
zero. -/
theorem map_snd_δ (h : IsMayerVietorisSquare a b ja jb) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).obj Y) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map b).hom
      ((h.δ M n).hom x) = 0 := by
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom (φ ≫ biprod.snd) x) (h.δ_comp_lift M n)
  simpa only [Category.assoc, biprod.lift_snd, zero_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h1

/-- **Mayer–Vietoris sequence on elements, exactness at the intersection.**  A class of the
intersection is a boundary exactly when it dies in both pieces. -/
theorem exists_δ_apply_eq_iff (h : IsMayerVietorisSquare a b ja jb) (n : ℕ)
    (z : ((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).obj P) :
    (∃ x, (h.δ M n).hom x = z) ↔
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map a).hom z = 0 ∧
        (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map b).hom z = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨h.map_fst_δ M n x, h.map_snd_δ M n x⟩
  · rintro ⟨hl, hr⟩
    refine (ShortComplex.moduleCat_exact_iff _).1 (h.exact₁ M n) z ?_
    exact (biprod_lift_apply _ _ z).trans (by rw [hl, hr, map_zero, map_zero, add_zero])

/-- **Mayer–Vietoris sequence on elements, exactness at the two pieces.**  Classes of the two
pieces have the same image in the union exactly when they come from one class of the
intersection. -/
theorem map_eq_map_iff (h : IsMayerVietorisSquare a b ja jb) (n : ℕ)
    (u : ((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).obj A)
    (v : ((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).obj B) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map ja).hom u =
        (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map jb).hom v ↔
      ∃ z, (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map a).hom z = u ∧
        (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map b).hom z = v := by
  constructor
  · intro huv
    exact exists_eq_and_eq_of_exact _ (h.exact₂ M n) huv
  · rintro ⟨z, rfl, rfl⟩
    have h1 := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj
      M).map f).hom z) h.w
    simpa only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using h1

end IsMayerVietorisSquare

section Maps

variable {X X' : Type w} [TopologicalSpace X] [TopologicalSpace X']
  {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The inclusion of a subspace into a larger one induces on homology the map induced by the
morphism `subspaceInclusion`. -/
theorem subspaceHomologyIncl_eq {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    subspaceHomologyIncl M h n =
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
        (subspaceInclusion h)).hom :=
  rfl

/-- Continuous maps that agree on a subspace induce the same map on its homology. -/
theorem subspaceHomologyMap_congr {f g : C(X, X')} {S : Set X} {S' : Set X'}
    (hf : Set.MapsTo f S S') (hg : Set.MapsTo g S S') (h : ∀ x ∈ S, f x = g x) (n : ℕ) :
    subspaceHomologyMap M f hf n = subspaceHomologyMap M g hg n := by
  have e : restrictPair f hf = restrictPair g hg := by
    ext x
    exact h x x.2
  unfold subspaceHomologyMap
  rw [e]

/-- The maps induced by a continuous map on the homology of subspaces commute with the maps
induced by inclusions. -/
theorem subspaceHomologyMap_incl (f : C(X, X')) {S T : Set X} {S' T' : Set X'} (h : S ⊆ T)
    (h' : S' ⊆ T') (hS : Set.MapsTo f S S') (hT : Set.MapsTo f T T') (n : ℕ)
    (x : subspaceHomology M S n) :
    subspaceHomologyMap M f hT n (subspaceHomologyIncl M h n x) =
      subspaceHomologyIncl M h' n (subspaceHomologyMap M f hS n x) :=
  (subspaceHomologyMap_comp_apply M f (ContinuousMap.id X) hT h n x).trans
    (subspaceHomologyMap_comp_apply M (ContinuousMap.id X') f h' hS n x).symm

end Maps

section CoverSquare

variable {X : Type w} [TopologicalSpace X]

namespace IsCoverSquare

variable {Q A B S : Set X}

/-- The square with the two pieces exchanged. -/
theorem symm (h : IsCoverSquare Q A B S) : IsCoverSquare Q B A S :=
  ⟨h.isOpen_right, h.isOpen_left, (Set.inter_comm B A).trans h.inter_eq,
    (Set.union_comm B A).trans h.union_eq⟩

variable {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The connecting map kills the classes that come from the second piece. -/
theorem bd_incl_right (h : IsCoverSquare Q A B S) (k : ℕ) (v : subspaceHomology M B (k + 1)) :
    h.bd M k (subspaceHomologyIncl M h.right_subset (k + 1) v) = 0 :=
  h.isMayerVietorisSquare.δ_map_right M k v

/-- A boundary dies in the first piece. -/
theorem incl_left_bd (h : IsCoverSquare Q A B S) (k : ℕ) (x : subspaceHomology M S (k + 1)) :
    subspaceHomologyIncl M h.subset_left k (h.bd M k x) = 0 :=
  h.isMayerVietorisSquare.map_fst_δ M k x

/-- A boundary dies in the second piece. -/
theorem incl_right_bd (h : IsCoverSquare Q A B S) (k : ℕ) (x : subspaceHomology M S (k + 1)) :
    subspaceHomologyIncl M h.subset_right k (h.bd M k x) = 0 :=
  h.isMayerVietorisSquare.map_snd_δ M k x

/-- **Mayer–Vietoris for a square of subsets, exactness at the intersection.**  A class of the
intersection is a boundary exactly when it dies in both pieces. -/
theorem exists_bd_eq_iff (h : IsCoverSquare Q A B S) (k : ℕ) (z : subspaceHomology M Q k) :
    (∃ x, h.bd M k x = z) ↔ subspaceHomologyIncl M h.subset_left k z = 0 ∧
      subspaceHomologyIncl M h.subset_right k z = 0 :=
  h.isMayerVietorisSquare.exists_δ_apply_eq_iff M k z

/-- **Mayer–Vietoris for a square of subsets, exactness at the two pieces.**  Classes of the
two pieces have the same image in the union exactly when they come from one class of the
intersection. -/
theorem incl_eq_incl_iff (h : IsCoverSquare Q A B S) (k : ℕ) (u : subspaceHomology M A k)
    (v : subspaceHomology M B k) :
    subspaceHomologyIncl M h.left_subset k u = subspaceHomologyIncl M h.right_subset k v ↔
      ∃ z, subspaceHomologyIncl M h.subset_left k z = u ∧
        subspaceHomologyIncl M h.subset_right k z = v :=
  h.isMayerVietorisSquare.map_eq_map_iff M k u v

/-- The connecting map is injective when the two pieces have no homology in its source
degree. -/
theorem bd_injective (h : IsCoverSquare Q A B S) (k : ℕ)
    [Subsingleton (subspaceHomology M A (k + 1))] [Subsingleton (subspaceHomology M B (k + 1))] :
    Function.Injective (h.bd M k) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨u, v, rfl⟩ := (h.bd_eq_zero_iff M k x).1 hx
  rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, sub_zero]

/-- The union has no homology in degree `k + 1` when the two pieces have none and the
intersection has none in degree `k`. -/
theorem subsingleton_succ (h : IsCoverSquare Q A B S) (k : ℕ)
    [Subsingleton (subspaceHomology M A (k + 1))] [Subsingleton (subspaceHomology M B (k + 1))]
    [Subsingleton (subspaceHomology M Q k)] : Subsingleton (subspaceHomology M S (k + 1)) :=
  (h.bd_injective M k).subsingleton

end IsCoverSquare

end CoverSquare

section DoubleCover

variable {X : Type w} [TopologicalSpace X]

/-- Two covers `S = A ∪ B = A' ∪ B'` of a set by two open sets each, with `Q` the intersection
of the four open sets. -/
structure IsDoubleCover (Q A B A' B' S : Set X) : Prop where
  /-- The first set of the first cover is open. -/
  isOpen_left : IsOpen A
  /-- The second set of the first cover is open. -/
  isOpen_right : IsOpen B
  /-- The first set of the second cover is open. -/
  isOpen_left' : IsOpen A'
  /-- The second set of the second cover is open. -/
  isOpen_right' : IsOpen B'
  /-- The first cover. -/
  union_eq : A ∪ B = S
  /-- The second cover. -/
  union_eq' : A' ∪ B' = S
  /-- The first corner is the intersection of the four sets. -/
  inter_eq : A ∩ B ∩ (A' ∩ B') = Q

namespace IsDoubleCover

variable {Q A B A' B' S : Set X}

/-- The double cover with the two covers exchanged. -/
theorem symm (h : IsDoubleCover Q A B A' B' S) : IsDoubleCover Q A' B' A B S :=
  ⟨h.isOpen_left', h.isOpen_right', h.isOpen_left, h.isOpen_right, h.union_eq', h.union_eq,
    (Set.inter_comm _ _).trans h.inter_eq⟩

/-- The square of the first cover. -/
theorem first (h : IsDoubleCover Q A B A' B' S) : IsCoverSquare (A ∩ B) A B S :=
  ⟨h.isOpen_left, h.isOpen_right, rfl, h.union_eq⟩

/-- The square cut out by the second cover on the intersection of the sets of the first. -/
theorem second (h : IsDoubleCover Q A B A' B' S) :
    IsCoverSquare Q (A ∩ B ∩ A') (A ∩ B ∩ B') (A ∩ B) := by
  refine ⟨(h.isOpen_left.inter h.isOpen_right).inter h.isOpen_left',
    (h.isOpen_left.inter h.isOpen_right).inter h.isOpen_right', ?_, ?_⟩
  · rw [← h.inter_eq]
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  · ext x
    have hx : x ∈ A → x ∈ A' ∪ B' := fun hx => h.union_eq'.symm ▸ h.union_eq ▸ Or.inl hx
    simp only [Set.mem_union, Set.mem_inter_iff] at hx ⊢
    tauto

/-- The square cut out by the second cover on the first set of the first cover. -/
theorem left (h : IsDoubleCover Q A B A' B' S) :
    IsCoverSquare (A ∩ A' ∩ B') (A ∩ A') (A ∩ B') A := by
  refine ⟨h.isOpen_left.inter h.isOpen_left', h.isOpen_left.inter h.isOpen_right', ?_, ?_⟩
  · ext x
    simp only [Set.mem_inter_iff]
    tauto
  · ext x
    have hx : x ∈ A → x ∈ A' ∪ B' := fun hx => h.union_eq'.symm ▸ h.union_eq ▸ Or.inl hx
    simp only [Set.mem_union, Set.mem_inter_iff] at hx ⊢
    tauto

/-- The square cut out by the second cover on the second set of the first cover. -/
theorem right (h : IsDoubleCover Q A B A' B' S) :
    IsCoverSquare (B ∩ A' ∩ B') (B ∩ A') (B ∩ B') B := by
  refine ⟨h.isOpen_right.inter h.isOpen_left', h.isOpen_right.inter h.isOpen_right', ?_, ?_⟩
  · ext x
    simp only [Set.mem_inter_iff]
    tauto
  · ext x
    have hx : x ∈ B → x ∈ A' ∪ B' := fun hx => h.union_eq'.symm ▸ h.union_eq ▸ Or.inr hx
    simp only [Set.mem_union, Set.mem_inter_iff] at hx ⊢
    tauto

/-- The intersection of the four sets lies in the intersection of the first set of the first
cover with the two sets of the second. -/
theorem subset_left (h : IsDoubleCover Q A B A' B' S) : Q ⊆ A ∩ A' ∩ B' := by
  rw [← h.inter_eq]
  exact fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.2.2⟩

/-- The intersection of the four sets lies in the intersection of the second set of the first
cover with the two sets of the second. -/
theorem subset_right (h : IsDoubleCover Q A B A' B' S) : Q ⊆ B ∩ A' ∩ B' := by
  rw [← h.inter_eq]
  exact fun x hx => ⟨⟨hx.1.2, hx.2.1⟩, hx.2.2⟩

/-- A map that maps the four sets of a double cover into the four sets of another maps the
intersection of the four into the intersection of the four. -/
theorem mapsTo {X₂ : Type*} [TopologicalSpace X₂] {Q₂ C D C' D' S₂ : Set X₂} {f : X → X₂}
    (h : IsDoubleCover Q A B A' B' S) (h₂ : IsDoubleCover Q₂ C D C' D' S₂)
    (hA : Set.MapsTo f A C) (hB : Set.MapsTo f B D) (hA' : Set.MapsTo f A' C')
    (hB' : Set.MapsTo f B' D') : Set.MapsTo f Q Q₂ := by
  intro x hx
  rw [← h.inter_eq] at hx
  rw [← h₂.inter_eq]
  exact ⟨⟨hA hx.1.1, hB hx.1.2⟩, hA' hx.2.1, hB' hx.2.2⟩

variable {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The **double boundary** of two covers `S = A ∪ B = A' ∪ B'` by two open sets: the
connecting map of the Mayer–Vietoris sequence of `S = A ∪ B`, followed by the connecting map of
the sequence of `A ∩ B = (A ∩ B ∩ A') ∪ (A ∩ B ∩ B')`, from the homology of `S` in degree
`k + 2` to the homology of the intersection `Q` of the four sets in degree `k`. -/
noncomputable def doubleBoundary (h : IsDoubleCover Q A B A' B' S) (k : ℕ) :
    subspaceHomology M S (k + 2) →ₗ[R] subspaceHomology M Q k :=
  h.second.bd M k ∘ₗ h.first.bd M (k + 1)

/-- The double boundary is the composite of two connecting maps. -/
theorem doubleBoundary_apply (h : IsDoubleCover Q A B A' B' S) (k : ℕ)
    (x : subspaceHomology M S (k + 2)) :
    h.doubleBoundary M k x = h.second.bd M k (h.first.bd M (k + 1) x) :=
  rfl

/-- **Naturality of the double boundary.**  A continuous map that maps the four sets of a
double cover into the four sets of another commutes with the double boundaries. -/
theorem doubleBoundary_map {X₂ : Type w} [TopologicalSpace X₂] {Q₂ C D C' D' S₂ : Set X₂}
    (h : IsDoubleCover Q A B A' B' S) (h₂ : IsDoubleCover Q₂ C D C' D' S₂) (f : C(X, X₂))
    (hA : Set.MapsTo f A C) (hB : Set.MapsTo f B D) (hA' : Set.MapsTo f A' C')
    (hB' : Set.MapsTo f B' D') (k : ℕ) (x : subspaceHomology M S (k + 2)) :
    h₂.doubleBoundary M k
        (subspaceHomologyMap M f (h.first.mapsTo_union h₂.first hA hB) (k + 2) x) =
      subspaceHomologyMap M f (h.mapsTo h₂ hA hB hA' hB') k (h.doubleBoundary M k x) := by
  rw [doubleBoundary_apply, doubleBoundary_apply, h.first.bd_map M h₂.first f hA hB (k + 1) x]
  exact h.second.bd_map M h₂.second f (fun _ hx => ⟨⟨hA hx.1.1, hB hx.1.2⟩, hA' hx.2⟩)
    (fun _ hx => ⟨⟨hA hx.1.1, hB hx.1.2⟩, hB' hx.2⟩) k _

/-- The double boundary of a class dies in the four triple intersections. -/
theorem incl_doubleBoundary (h : IsDoubleCover Q A B A' B' S) (k : ℕ)
    (x : subspaceHomology M S (k + 2)) :
    subspaceHomologyIncl M h.second.subset_left k (h.doubleBoundary M k x) = 0 ∧
      subspaceHomologyIncl M h.second.subset_right k (h.doubleBoundary M k x) = 0 ∧
      subspaceHomologyIncl M h.subset_left k (h.doubleBoundary M k x) = 0 ∧
      subspaceHomologyIncl M h.subset_right k (h.doubleBoundary M k x) = 0 := by
  refine ⟨h.second.incl_left_bd M k _, h.second.incl_right_bd M k _, ?_, ?_⟩
  · have h1 := h.second.bd_map M h.left (ContinuousMap.id X)
      (fun _ hx => ⟨hx.1.1, hx.2⟩) (fun _ hx => ⟨hx.1.1, hx.2⟩) k (h.first.bd M (k + 1) x)
    have h2 : subspaceHomologyIncl M h.first.subset_left (k + 1) (h.first.bd M (k + 1) x) = 0 :=
      h.first.incl_left_bd M (k + 1) x
    exact h1.symm.trans (by rw [h2, map_zero])
  · have h1 := h.second.bd_map M h.right (ContinuousMap.id X)
      (fun _ hx => ⟨hx.1.2, hx.2⟩) (fun _ hx => ⟨hx.1.2, hx.2⟩) k (h.first.bd M (k + 1) x)
    have h2 : subspaceHomologyIncl M h.first.subset_right (k + 1) (h.first.bd M (k + 1) x) = 0 :=
      h.first.incl_right_bd M (k + 1) x
    exact h1.symm.trans (by rw [h2, map_zero])

/-- **The double boundary is injective** when the two sets of the first cover have no homology
in degree `k + 2` and the two pieces of their intersection have none in degree `k + 1`. -/
theorem doubleBoundary_injective (h : IsDoubleCover Q A B A' B' S) (k : ℕ)
    [Subsingleton (subspaceHomology M A (k + 2))] [Subsingleton (subspaceHomology M B (k + 2))]
    [Subsingleton (subspaceHomology M (A ∩ B ∩ A') (k + 1))]
    [Subsingleton (subspaceHomology M (A ∩ B ∩ B') (k + 1))] :
    Function.Injective (h.doubleBoundary M k) :=
  (h.second.bd_injective M k).comp (h.first.bd_injective M (k + 1))

/-- **The image of the double boundary**: when the four intersections of a set of the first
cover with a set of the second have no homology in degree `k + 1`, a class of the intersection
of the four sets is a double boundary exactly when it dies in the four triple intersections. -/
theorem exists_doubleBoundary_eq_iff (h : IsDoubleCover Q A B A' B' S) (k : ℕ)
    [Subsingleton (subspaceHomology M (A ∩ A') (k + 1))]
    [Subsingleton (subspaceHomology M (A ∩ B') (k + 1))]
    [Subsingleton (subspaceHomology M (B ∩ A') (k + 1))]
    [Subsingleton (subspaceHomology M (B ∩ B') (k + 1))] (z : subspaceHomology M Q k) :
    (∃ x, h.doubleBoundary M k x = z) ↔
      subspaceHomologyIncl M h.second.subset_left k z = 0 ∧
        subspaceHomologyIncl M h.second.subset_right k z = 0 ∧
        subspaceHomologyIncl M h.subset_left k z = 0 ∧
        subspaceHomologyIncl M h.subset_right k z = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact h.incl_doubleBoundary M k x
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨y, rfl⟩ := (h.second.exists_bd_eq_iff M k z).2 ⟨h1, h2⟩
    have hl : subspaceHomologyIncl M h.first.subset_left (k + 1) y = 0 := by
      have e := h.second.bd_map M h.left (ContinuousMap.id X)
        (fun _ hx => ⟨hx.1.1, hx.2⟩) (fun _ hx => ⟨hx.1.1, hx.2⟩) k y
      obtain ⟨u, v, huv⟩ := (h.left.bd_eq_zero_iff M k _).1 (e.trans h3)
      rw [← huv, Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, sub_zero]
    have hr : subspaceHomologyIncl M h.first.subset_right (k + 1) y = 0 := by
      have e := h.second.bd_map M h.right (ContinuousMap.id X)
        (fun _ hx => ⟨hx.1.2, hx.2⟩) (fun _ hx => ⟨hx.1.2, hx.2⟩) k y
      obtain ⟨u, v, huv⟩ := (h.right.bd_eq_zero_iff M k _).1 (e.trans h4)
      rw [← huv, Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, sub_zero]
    obtain ⟨x, rfl⟩ := (h.first.exists_bd_eq_iff M (k + 1) y).2 ⟨hl, hr⟩
    exact ⟨x, rfl⟩

end IsDoubleCover

end DoubleCover

section Space

variable {X : Type w} [TopologicalSpace X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max w t} R)

/-- The homology of the subspace `Set.univ` of a space is the homology of the space: the
isomorphism induced by the inclusion. -/
noncomputable def univHomologyEquiv (n : ℕ) :
    subspaceHomology M (Set.univ : Set X) n ≃ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).obj (TopCat.of X) :=
  (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).mapIso
    (TopCat.isoOfHomeo (Homeomorph.Set.univ X))).toLinearEquiv

/-- The isomorphism `univHomologyEquiv` commutes with the maps induced by a continuous map. -/
theorem univHomologyEquiv_map {X' : Type w} [TopologicalSpace X'] (f : C(X, X')) (n : ℕ)
    (x : subspaceHomology M (Set.univ : Set X) n) :
    univHomologyEquiv M n (subspaceHomologyMap M f (Set.mapsTo_univ f Set.univ) n x) =
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map (TopCat.ofHom f)).hom
        (univHomologyEquiv M n x) := by
  have e : TopCat.ofHom (restrictPair f (Set.mapsTo_univ f Set.univ)) ≫
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X')).hom =
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X)).hom ≫ TopCat.ofHom f := rfl
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map φ) x) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  exact h1

/-- The inverse of the isomorphism `univHomologyEquiv` commutes with the maps induced by a
continuous map. -/
theorem univHomologyEquiv_symm_map {X' : Type w} [TopologicalSpace X'] (f : C(X, X')) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).obj (TopCat.of X)) :
    (univHomologyEquiv M n).symm
        ((((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
          (TopCat.ofHom f)).hom x) =
      subspaceHomologyMap M f (Set.mapsTo_univ f Set.univ) n ((univHomologyEquiv M n).symm x) := by
  rw [LinearEquiv.symm_apply_eq, univHomologyEquiv_map, LinearEquiv.apply_symm_apply]

namespace IsDoubleCover

variable {Q A B A' B' : Set X}

/-- The double boundary of two covers of a whole space by two open sets, on the homology of the
space: from the homology of the space in degree `k + 2` to the homology of the intersection of
the four sets in degree `k`. -/
noncomputable def spaceDoubleBoundary (h : IsDoubleCover Q A B A' B' Set.univ) (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{max w t} R) (k + 2)).obj M).obj (TopCat.of X) →ₗ[R]
      subspaceHomology M Q k :=
  h.doubleBoundary M k ∘ₗ (univHomologyEquiv M (k + 2)).symm.toLinearMap

/-- The double boundary of a space is the double boundary of the subspace `Set.univ`. -/
theorem spaceDoubleBoundary_apply (h : IsDoubleCover Q A B A' B' Set.univ) (k : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{max w t} R) (k + 2)).obj M).obj (TopCat.of X)) :
    h.spaceDoubleBoundary M k x = h.doubleBoundary M k ((univHomologyEquiv M (k + 2)).symm x) :=
  rfl

/-- **Naturality of the double boundary of a space.**  A continuous map that maps the four sets
of a double cover of a space into the four sets of a double cover of another commutes with the
double boundaries. -/
theorem spaceDoubleBoundary_map {X₂ : Type w} [TopologicalSpace X₂] {Q₂ C D C' D' : Set X₂}
    (h : IsDoubleCover Q A B A' B' Set.univ) (h₂ : IsDoubleCover Q₂ C D C' D' Set.univ)
    (f : C(X, X₂)) (hA : Set.MapsTo f A C) (hB : Set.MapsTo f B D) (hA' : Set.MapsTo f A' C')
    (hB' : Set.MapsTo f B' D') (k : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{max w t} R) (k + 2)).obj M).obj (TopCat.of X)) :
    h₂.spaceDoubleBoundary M k
        ((((singularHomologyFunctor (ModuleCat.{max w t} R) (k + 2)).obj M).map
          (TopCat.ofHom f)).hom x) =
      subspaceHomologyMap M f (h.mapsTo h₂ hA hB hA' hB') k (h.spaceDoubleBoundary M k x) := by
  rw [spaceDoubleBoundary_apply, spaceDoubleBoundary_apply, univHomologyEquiv_symm_map]
  exact h.doubleBoundary_map M h₂ f hA hB hA' hB' k _

/-- **The double boundary of a space is injective** when the two sets of the first cover have
no homology in degree `k + 2` and the two pieces of their intersection have none in degree
`k + 1`. -/
theorem spaceDoubleBoundary_injective (h : IsDoubleCover Q A B A' B' Set.univ) (k : ℕ)
    [Subsingleton (subspaceHomology M A (k + 2))] [Subsingleton (subspaceHomology M B (k + 2))]
    [Subsingleton (subspaceHomology M (A ∩ B ∩ A') (k + 1))]
    [Subsingleton (subspaceHomology M (A ∩ B ∩ B') (k + 1))] :
    Function.Injective (h.spaceDoubleBoundary M k) :=
  (h.doubleBoundary_injective M k).comp (univHomologyEquiv M (k + 2)).symm.injective

/-- **The image of the double boundary of a space**: when the four intersections of a set of
the first cover with a set of the second have no homology in degree `k + 1`, a class of the
intersection of the four sets is a double boundary exactly when it dies in the four triple
intersections. -/
theorem exists_spaceDoubleBoundary_eq_iff (h : IsDoubleCover Q A B A' B' Set.univ) (k : ℕ)
    [Subsingleton (subspaceHomology M (A ∩ A') (k + 1))]
    [Subsingleton (subspaceHomology M (A ∩ B') (k + 1))]
    [Subsingleton (subspaceHomology M (B ∩ A') (k + 1))]
    [Subsingleton (subspaceHomology M (B ∩ B') (k + 1))] (z : subspaceHomology M Q k) :
    (∃ x, h.spaceDoubleBoundary M k x = z) ↔
      subspaceHomologyIncl M h.second.subset_left k z = 0 ∧
        subspaceHomologyIncl M h.second.subset_right k z = 0 ∧
        subspaceHomologyIncl M h.subset_left k z = 0 ∧
        subspaceHomologyIncl M h.subset_right k z = 0 := by
  rw [← h.exists_doubleBoundary_eq_iff M k z]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨univHomologyEquiv M (k + 2) x, by
      rw [spaceDoubleBoundary_apply, LinearEquiv.symm_apply_apply]⟩

end IsDoubleCover

end Space

end SingularHomology
