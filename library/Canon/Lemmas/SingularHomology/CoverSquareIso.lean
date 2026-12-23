import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# Inclusions which are bijective on homology, in a square of open sets

Let `A` and `B` be open subsets of a space, with intersection `Q` and union `S`.  The
Mayer–Vietoris sequence transfers bijectivity on singular homology across the square:

* if the inclusion of `B` into `S` is bijective on homology in all degrees, so is the inclusion
  of `Q` into `A` (`SingularHomology.IsCoverSquare.bijective_incl_subset_left`);
* if the inclusion of `Q` into `B` is bijective on homology in all degrees, so is the inclusion
  of `A` into `S` (`SingularHomology.IsCoverSquare.bijective_incl_left_subset`).

Both are proved degree by degree, with the hypotheses that each degree needs.  The file also
relates such inclusions to acyclic sets (`SingularHomology.IsAcyclic`): an inclusion of acyclic
sets is bijective on homology (`SingularHomology.bijective_incl_of_isAcyclic`), and a set whose
inclusion into an acyclic set is injective on homology is acyclic, provided that it is not empty
(`SingularHomology.isAcyclic_of_injective_incl`) or that the inclusion is also surjective in
degree zero (`SingularHomology.isAcyclic_of_bijective_incl`).  Hence the intersection of two
acyclic open sets with acyclic union is acyclic (`SingularHomology.isAcyclic_inter`).
-/

universe w v t

open CategoryTheory Limits AlgebraicTopology

namespace SingularHomology

variable {X : Type w} [TopologicalSpace X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max w t} R)

namespace IsCoverSquare

variable {Q A B S : Set X}

/-- The two maps from the homology of the intersection to the homology of the union, through
the two pieces, agree. -/
theorem incl_left_incl (h : IsCoverSquare Q A B S) (k : ℕ) (z : subspaceHomology M Q k) :
    subspaceHomologyIncl M h.left_subset k (subspaceHomologyIncl M h.subset_left k z) =
      subspaceHomologyIncl M h.right_subset k (subspaceHomologyIncl M h.subset_right k z) :=
  (h.incl_eq_incl_iff M k _ _).2 ⟨z, rfl, rfl⟩

/-- If the inclusion of the second piece into the union is surjective on homology in degree
`k`, so is the inclusion of the intersection into the first piece. -/
theorem surjective_incl_subset_left (h : IsCoverSquare Q A B S) (k : ℕ)
    (hs : Function.Surjective (subspaceHomologyIncl M h.right_subset k)) :
    Function.Surjective (subspaceHomologyIncl M h.subset_left k) := by
  intro u
  obtain ⟨v, hv⟩ := hs (subspaceHomologyIncl M h.left_subset k u)
  obtain ⟨z, hz, -⟩ := (h.incl_eq_incl_iff M k u v).1 hv.symm
  exact ⟨z, hz⟩

/-- If the inclusion of the second piece into the union is injective on homology in degree `k`
and surjective in degree `k + 1`, the inclusion of the intersection into the first piece is
injective in degree `k`. -/
theorem injective_incl_subset_left (h : IsCoverSquare Q A B S) (k : ℕ)
    (hi : Function.Injective (subspaceHomologyIncl M h.right_subset k))
    (hs : Function.Surjective (subspaceHomologyIncl M h.right_subset (k + 1))) :
    Function.Injective (subspaceHomologyIncl M h.subset_left k) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have hv : subspaceHomologyIncl M h.subset_right k z = 0 := by
    apply hi
    rw [← h.incl_left_incl M k z, hz, map_zero, map_zero]
  obtain ⟨x, rfl⟩ := (h.exists_bd_eq_iff M k z).2 ⟨hz, hv⟩
  obtain ⟨v, rfl⟩ := hs x
  exact h.bd_incl_right M k v

/-- If the inclusion of the second piece into the union is bijective on homology in all
degrees, so is the inclusion of the intersection into the first piece. -/
theorem bijective_incl_subset_left (h : IsCoverSquare Q A B S)
    (hb : ∀ k, Function.Bijective (subspaceHomologyIncl M h.right_subset k)) (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M h.subset_left k) :=
  ⟨h.injective_incl_subset_left M k (hb k).1 (hb (k + 1)).2,
    h.surjective_incl_subset_left M k (hb k).2⟩

/-- If the inclusion of the intersection into the second piece is injective on homology in
degree `k`, so is the inclusion of the first piece into the union. -/
theorem injective_incl_left_subset (h : IsCoverSquare Q A B S) (k : ℕ)
    (hi : Function.Injective (subspaceHomologyIncl M h.subset_right k)) :
    Function.Injective (subspaceHomologyIncl M h.left_subset k) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  obtain ⟨z, rfl, hz⟩ := (h.incl_eq_incl_iff M k u 0).1 (by rw [hu, map_zero])
  rw [hi (hz.trans (map_zero _).symm), map_zero]

/-- If the inclusion of the intersection into the second piece is surjective on homology in
degree zero, so is the inclusion of the first piece into the union. -/
theorem surjective_incl_left_subset_zero (h : IsCoverSquare Q A B S)
    (hs : Function.Surjective (subspaceHomologyIncl M h.subset_right 0)) :
    Function.Surjective (subspaceHomologyIncl M h.left_subset 0) := by
  intro x
  obtain ⟨u, v, rfl⟩ := h.exists_incl_sub_incl_eq M x
  obtain ⟨z, rfl⟩ := hs v
  exact ⟨u - subspaceHomologyIncl M h.subset_left 0 z, by rw [map_sub, h.incl_left_incl M 0 z]⟩

/-- If the inclusion of the intersection into the second piece is injective on homology in
degree `k` and surjective in degree `k + 1`, the inclusion of the first piece into the union is
surjective in degree `k + 1`. -/
theorem surjective_incl_left_subset_succ (h : IsCoverSquare Q A B S) (k : ℕ)
    (hi : Function.Injective (subspaceHomologyIncl M h.subset_right k))
    (hs : Function.Surjective (subspaceHomologyIncl M h.subset_right (k + 1))) :
    Function.Surjective (subspaceHomologyIncl M h.left_subset (k + 1)) := by
  intro x
  have hx : h.bd M k x = 0 := by
    apply hi
    rw [h.incl_right_bd M k x, map_zero]
  obtain ⟨u, v, rfl⟩ := (h.bd_eq_zero_iff M k x).1 hx
  obtain ⟨z, rfl⟩ := hs v
  exact ⟨u - subspaceHomologyIncl M h.subset_left (k + 1) z,
    by rw [map_sub, h.incl_left_incl M (k + 1) z]⟩

/-- If the inclusion of the intersection into the second piece is bijective on homology in all
degrees, so is the inclusion of the first piece into the union. -/
theorem bijective_incl_left_subset (h : IsCoverSquare Q A B S)
    (hb : ∀ k, Function.Bijective (subspaceHomologyIncl M h.subset_right k)) (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M h.left_subset k) := by
  refine ⟨h.injective_incl_left_subset M k (hb k).1, ?_⟩
  cases k with
  | zero => exact h.surjective_incl_left_subset_zero M (hb 0).2
  | succ k => exact h.surjective_incl_left_subset_succ M k (hb k).1 (hb (k + 1)).2

end IsCoverSquare

section Acyclic

variable {W W' : Set X}

/-- The augmentation of the zeroth homology of a subspace is the augmentation of a larger
subspace after the map induced by the inclusion. -/
theorem singularHomology₀ε_subspaceHomologyIncl (h : W ⊆ W') (z : subspaceHomology M W 0) :
    ((TopCat.of ↥W').singularHomology₀ε M).hom (subspaceHomologyIncl M h 0 z) =
      ((TopCat.of ↥W).singularHomology₀ε M).hom z :=
  congrArg (fun φ => φ.hom z)
    (singularHomologyFunctor_map_singularHomology₀ε (subspaceInclusion h) M)

/-- An inclusion of acyclic sets is bijective on homology in all degrees. -/
theorem bijective_incl_of_isAcyclic (h : W ⊆ W') (hW : IsAcyclic M W) (hW' : IsAcyclic M W')
    (k : ℕ) : Function.Bijective (subspaceHomologyIncl M h k) := by
  cases k with
  | zero =>
    have := hW.pathConnectedSpace
    have := hW'.pathConnectedSpace
    have h₁ : Function.Bijective ((TopCat.of ↥W).singularHomology₀ε M).hom :=
      ConcreteCategory.bijective_of_isIso _
    have h₂ : Function.Bijective ((TopCat.of ↥W').singularHomology₀ε M).hom :=
      ConcreteCategory.bijective_of_isIso _
    have hc : ((TopCat.of ↥W').singularHomology₀ε M).hom ∘ subspaceHomologyIncl M h 0 =
        ((TopCat.of ↥W).singularHomology₀ε M).hom :=
      funext (singularHomology₀ε_subspaceHomologyIncl M h)
    exact (Function.Bijective.of_comp_iff' h₂ _).1 (hc ▸ h₁)
  | succ k =>
    have h₁ : Subsingleton (subspaceHomology M W (k + 1)) :=
      ModuleCat.isZero_iff_subsingleton.1 (hW.2 (k + 1) k.succ_ne_zero)
    have h₂ : Subsingleton (subspaceHomology M W' (k + 1)) :=
      ModuleCat.isZero_iff_subsingleton.1 (hW'.2 (k + 1) k.succ_ne_zero)
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

/-- A set whose inclusion into a non-empty set is surjective on homology in degree zero, with
coefficients in a non-zero module, is not empty. -/
theorem nonempty_of_surjective_incl_zero [Nontrivial M] (h : W ⊆ W') (hne : W'.Nonempty)
    (hs : Function.Surjective (subspaceHomologyIncl M h 0)) : W.Nonempty := by
  by_contra hW
  rw [Set.not_nonempty_iff_eq_empty] at hW
  have hempty : IsEmpty ↥W := by
    rw [hW]
    infer_instance
  have hsub : Subsingleton (subspaceHomology M W 0) :=
    (singularHomologyZeroLinearEquivOfTotallyDisconnected M ↥W).toEquiv.subsingleton
  have hsub' : Subsingleton (subspaceHomology M W' 0) := hs.subsingleton
  have : Nonempty ↥W' := hne.to_subtype
  obtain ⟨s, hs'⟩ := exists_section_singularHomology₀ε M ↥W'
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  apply hm
  have h1 := congrArg (fun φ => φ.hom m) hs'
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    at h1
  rw [← h1, Subsingleton.elim (s.hom m) 0, map_zero]

/-- A non-empty set whose inclusion into an acyclic set is injective on homology in all
degrees, with coefficients in a non-zero module, is acyclic. -/
theorem isAcyclic_of_injective_incl [Nontrivial M] (h : W ⊆ W') (hW' : IsAcyclic M W')
    (hne : W.Nonempty) (hi : ∀ k, Function.Injective (subspaceHomologyIncl M h k)) :
    IsAcyclic M W := by
  have hM : ¬ IsZero M := by
    rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
    infer_instance
  have : Nonempty ↥W := hne.to_subtype
  have := hW'.pathConnectedSpace
  refine ⟨?_, fun i hi' => ?_⟩
  · have hmono : Mono ((TopCat.of ↥W).singularHomology₀ε M) := by
      rw [ModuleCat.mono_iff_injective]
      have h₂ : Function.Injective ((TopCat.of ↥W').singularHomology₀ε M).hom :=
        (ModuleCat.mono_iff_injective _).1 inferInstance
      have hc : ((TopCat.of ↥W').singularHomology₀ε M).hom ∘ subspaceHomologyIncl M h 0 =
          ((TopCat.of ↥W).singularHomology₀ε M).hom :=
        funext (singularHomology₀ε_subspaceHomologyIncl M h)
      rw [← hc]
      exact h₂.comp (hi 0)
    exact isPathConnected_iff_pathConnectedSpace.2
      (pathConnectedSpace_of_mono_singularHomology₀ε (TopCat.of ↥W) hM)
  · rw [ModuleCat.isZero_iff_subsingleton]
    have h₂ : Subsingleton (subspaceHomology M W' i) :=
      ModuleCat.isZero_iff_subsingleton.1 (hW'.2 i hi')
    exact (hi i).subsingleton

/-- A set whose inclusion into an acyclic set is bijective on homology in all degrees, with
coefficients in a non-zero module, is acyclic. -/
theorem isAcyclic_of_bijective_incl [Nontrivial M] (h : W ⊆ W') (hW' : IsAcyclic M W')
    (hb : ∀ k, Function.Bijective (subspaceHomologyIncl M h k)) : IsAcyclic M W :=
  isAcyclic_of_injective_incl M h hW'
    (nonempty_of_surjective_incl_zero M h hW'.1.nonempty (hb 0).2) fun k => (hb k).1

/-- **Two acyclic open sets with acyclic union have acyclic intersection**, for coefficients in
a non-zero module. -/
theorem isAcyclic_inter [Nontrivial M] {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (a : IsAcyclic M A) (b : IsAcyclic M B) (ab : IsAcyclic M (A ∪ B)) :
    IsAcyclic M (A ∩ B) := by
  have h : IsCoverSquare (A ∩ B) A B (A ∪ B) := ⟨hA, hB, rfl, rfl⟩
  exact isAcyclic_of_bijective_incl M h.subset_left a
    (h.bijective_incl_subset_left M fun k => bijective_incl_of_isAcyclic M h.right_subset b ab k)

end Acyclic

end SingularHomology
