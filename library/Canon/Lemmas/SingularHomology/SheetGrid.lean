/-
The first homology of a space covered by two families of contractible open sets.
-/
import Canon.Lemmas.SingularHomology.ContractibleSheets
import Canon.Lemmas.SingularHomology.MayerVietoris

/-!
# First homology and a grid of sheets

Let a space be covered by two finite families of contractible open sets, the *sheets*, such that
the sheets of one family are pairwise disjoint and each sheet of the first family meets each sheet
of the second in a path-connected set.  By the Mayer–Vietoris sequence a class in the first homology
of the space is determined by a function on the pairs of sheets, and the sums of this function over
the rows and over the columns of the grid vanish.  So one row and one column can be left out.

## Main results

* `AlgebraicTopology.exists_injective_of_sheets`: the first homology embeds in the functions on the
  grid whose sums over the rows and over the columns vanish.
* `AlgebraicTopology.exists_injective_of_sheets_ne`: it embeds in the functions on the grid without
  one row and one column.
-/

open CategoryTheory Limits SingularHomology Set

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {J K : Type}

/-- The index of the set that contains a point, for pairwise disjoint open sets, as a continuous
map. -/
theorem exists_continuous_index [TopologicalSpace J] [DiscreteTopology J] (P : J → Set X)
    (hP : ∀ j, IsOpen (P j)) (hPd : ∀ j j' x, x ∈ P j → x ∈ P j' → j = j') :
    ∃ ℓ : ↥(⋃ j, P j) → J, Continuous ℓ ∧ ∀ p j, ℓ p = j ↔ (p : X) ∈ P j := by
  choose ℓ hℓ using fun p : ↥(⋃ j, P j) => mem_iUnion.1 p.2
  have h : ∀ p j, ℓ p = j ↔ (p : X) ∈ P j := fun p j =>
    ⟨fun h => h ▸ hℓ p, fun h => hPd _ _ _ (hℓ p) h⟩
  refine ⟨ℓ, continuous_discrete_rng.2 fun j => ?_, h⟩
  have hj : ℓ ⁻¹' {j} = Subtype.val ⁻¹' P j := Set.ext fun p => h p j
  rw [hj]
  exact (hP j).preimage continuous_subtype_val

/-- The sum of a function on a grid over a row. -/
theorem mapDomain_fst_apply [Fintype J] [Fintype K] {M : Type} [AddCommMonoid M]
    (a : J × K →₀ M) (j : J) : Finsupp.mapDomain Prod.fst a j = ∑ k, a (j, k) := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single j fun i hi => by simp [hi]]
  simp

/-- The sum of a function on a grid over a column. -/
theorem mapDomain_snd_apply [Fintype J] [Fintype K] {M : Type} [AddCommMonoid M]
    (a : J × K →₀ M) (k : K) : Finsupp.mapDomain Prod.snd a k = ∑ j, a (j, k) := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, Fintype.sum_prod_type]

variable {R : Type} [Ring R] (A : ModuleCat.{0} R)

/-- **First homology of a space covered by two families of sheets.**  It embeds in the functions on
the grid of pairs of sheets whose sums over the rows and over the columns vanish. -/
theorem exists_injective_of_sheets [Fintype J] [Fintype K] (P : J → Set X) (Q : K → Set X)
    (hP : ∀ j, IsOpen (P j)) (hQ : ∀ k, IsOpen (Q k))
    (hPd : ∀ j j' x, x ∈ P j → x ∈ P j' → j = j') (hQd : ∀ k k' x, x ∈ Q k → x ∈ Q k' → k = k')
    (hPc : ∀ j, ContractibleSpace (P j)) (hQc : ∀ k, ContractibleSpace (Q k))
    (hI : ∀ j k, IsPathConnected (P j ∩ Q k)) (hcover : (⋃ j, P j) ∪ ⋃ k, Q k = univ) :
    ∃ f : (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj A).obj (TopCat.of X)) →ₗ[R]
        (J × K → A), Function.Injective f ∧
      ∀ x, (∀ j, ∑ k, f x (j, k) = 0) ∧ ∀ k, ∑ j, f x (j, k) = 0 := by
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  let U := ⋃ j, P j
  let V := ⋃ k, Q k
  obtain ⟨ℓ, hℓ, hℓP⟩ : ∃ ℓ : U → J, Continuous ℓ ∧ ∀ p j, ℓ p = j ↔ (p : X) ∈ P j :=
    exists_continuous_index P hP hPd
  obtain ⟨m, hm, hmQ⟩ : ∃ m : V → K, Continuous m ∧ ∀ p k, m p = k ↔ (p : X) ∈ Q k :=
    exists_continuous_index Q hQ hQd
  have hUV : interior U ∪ interior V = univ := by
    rw [(isOpen_iUnion hP).interior_eq, (isOpen_iUnion hQ).interior_eq, hcover]
  -- the fibres of the index maps are the sheets and their intersections
  have hU : ∀ j, ContractibleSpace (ℓ ⁻¹' {j}) := fun j =>
    Homeomorph.contractibleSpace (Y := P j)
      { toFun := fun p => ⟨p.1.1, (hℓP _ _).1 p.2⟩
        invFun := fun p => ⟨⟨p.1, mem_iUnion.2 ⟨j, p.2⟩⟩, (hℓP _ _).2 p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hV : ∀ k, ContractibleSpace (m ⁻¹' {k}) := fun k =>
    Homeomorph.contractibleSpace (Y := Q k)
      { toFun := fun p => ⟨p.1.1, (hmQ _ _).1 p.2⟩
        invFun := fun p => ⟨⟨p.1, mem_iUnion.2 ⟨k, p.2⟩⟩, (hmQ _ _).2 p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let n : ↥(U ∩ V) → J × K := fun p => (ℓ ⟨p, p.2.1⟩, m ⟨p, p.2.2⟩)
  have hn : Continuous n := (hℓ.comp (by fun_prop)).prodMk (hm.comp (by fun_prop))
  have hfib : ∀ a, PathConnectedSpace (n ⁻¹' {a}) := fun ⟨j, k⟩ => by
    have := isPathConnected_iff_pathConnectedSpace.1 (hI j k)
    let g : ↥(P j ∩ Q k) → n ⁻¹' {(j, k)} := fun p =>
      ⟨⟨p, mem_iUnion.2 ⟨j, p.2.1⟩, mem_iUnion.2 ⟨k, p.2.2⟩⟩,
        Prod.ext ((hℓP _ _).2 p.2.1) ((hmQ _ _).2 p.2.2)⟩
    refine Function.Surjective.pathConnectedSpace (f := g) (fun p => ?_) (by fun_prop)
    exact ⟨⟨p.1.1, (hℓP _ _).1 (congrArg Prod.fst p.2), (hmQ _ _).1 (congrArg Prod.snd p.2)⟩, rfl⟩
  have h1 := subsingleton_singularHomology_of_contractibleSpace_fibres A hℓ hU one_ne_zero
  have h2 := subsingleton_singularHomology_of_contractibleSpace_fibres A hm hV one_ne_zero
  have hmono := mono_mayerVietorisδ A U V hUV 0 (ModuleCat.isZero_of_subsingleton _)
    (ModuleCat.isZero_of_subsingleton _)
  let F := Finsupp.linearEquivFunOnFinite R A (J × K)
  refine ⟨F.toLinearMap ∘ₗ (sheetEquiv A n hn hfib).toLinearMap ∘ₗ (mayerVietorisδ A U V hUV 0).hom,
    F.injective.comp ((sheetEquiv A n hn hfib).injective.comp
      ((ModuleCat.mono_iff_injective _).1 hmono)), fun x => ⟨fun j => ?_, fun k => ?_⟩⟩
  · have h := congrArg (fun g => g ≫ biprod.fst) (mayerVietorisδ_comp_lift A U V hUV 0)
    simp only [Category.assoc, biprod.lift_fst, zero_comp] at h
    have h3 := (sheetEquiv_map A n hn hfib ℓ hℓ (fun j => inferInstance)
      (subspaceInclusion (Set.inter_subset_left : U ∩ V ⊆ U)).hom Prod.fst (fun _ => rfl)
      ((mayerVietorisδ A U V hUV 0).hom x)).symm.trans
        ((congrArg (sheetEquiv A ℓ hℓ fun j => inferInstance)
          (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x)).trans (map_zero _))
    exact (mapDomain_fst_apply _ j).symm.trans (DFunLike.congr_fun h3 j)
  · have h := congrArg (fun g => g ≫ biprod.snd) (mayerVietorisδ_comp_lift A U V hUV 0)
    simp only [Category.assoc, biprod.lift_snd, zero_comp] at h
    have h3 := (sheetEquiv_map A n hn hfib m hm (fun k => inferInstance)
      (subspaceInclusion (Set.inter_subset_right : U ∩ V ⊆ V)).hom Prod.snd (fun _ => rfl)
      ((mayerVietorisδ A U V hUV 0).hom x)).symm.trans
        ((congrArg (sheetEquiv A m hm fun k => inferInstance)
          (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x)).trans (map_zero _))
    exact (mapDomain_snd_apply _ k).symm.trans (DFunLike.congr_fun h3 k)

/-- The first homology of a space covered by two families of sheets embeds in the functions on the
grid of pairs of sheets without one row and one column. -/
theorem exists_injective_of_sheets_ne [Fintype J] [Fintype K] (P : J → Set X) (Q : K → Set X)
    (hP : ∀ j, IsOpen (P j)) (hQ : ∀ k, IsOpen (Q k))
    (hPd : ∀ j j' x, x ∈ P j → x ∈ P j' → j = j') (hQd : ∀ k k' x, x ∈ Q k → x ∈ Q k' → k = k')
    (hPc : ∀ j, ContractibleSpace (P j)) (hQc : ∀ k, ContractibleSpace (Q k))
    (hI : ∀ j k, IsPathConnected (P j ∩ Q k)) (hcover : (⋃ j, P j) ∪ ⋃ k, Q k = univ)
    (j₀ : J) (k₀ : K) :
    ∃ f : (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj A).obj (TopCat.of X)) →ₗ[R]
        ({j // j ≠ j₀} × {k // k ≠ k₀} → A), Function.Injective f := by
  classical
  obtain ⟨f, hf, hsum⟩ := exists_injective_of_sheets A P Q hP hQ hPd hQd hPc hQc hI hcover
  refine ⟨LinearMap.funLeft R A (Prod.map Subtype.val Subtype.val) ∘ₗ f,
    (injective_iff_map_eq_zero _).2 fun x hx => hf ?_⟩
  have h1 : ∀ j ≠ j₀, ∀ k ≠ k₀, f x (j, k) = 0 := fun j hj k hk =>
    congrFun hx (⟨j, hj⟩, ⟨k, hk⟩)
  have h2 : ∀ j ≠ j₀, f x (j, k₀) = 0 := fun j hj =>
    (Fintype.sum_eq_single k₀ (h1 j hj)).symm.trans ((hsum x).1 j)
  have h3 : ∀ k, f x (j₀, k) = 0 := fun k => by
    refine (Fintype.sum_eq_single j₀ fun j hj => ?_).symm.trans ((hsum x).2 k)
    by_cases hk : k = k₀
    · exact hk ▸ h2 j hj
    · exact h1 j hj k hk
  rw [map_zero]
  funext ⟨j, k⟩
  by_cases hj : j = j₀
  · exact hj ▸ h3 k
  by_cases hk : k = k₀
  · exact hk ▸ h2 j hj
  · exact h1 j hj k hk

end AlgebraicTopology
