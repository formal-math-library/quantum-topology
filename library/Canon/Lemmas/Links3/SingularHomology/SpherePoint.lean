import Canon.Lemmas.SingularHomology.Augmentation
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# The local homology of a sphere at a point

For a point `x` of the sphere `Sⁿ⁺¹` the map `H_{n+1}(Sⁿ⁺¹; ℤ) → H_{n+1}(Sⁿ⁺¹, Sⁿ⁺¹ ∖ x; ℤ)` is
bijective, because the complement of `x` is contractible, and so is, by excision, the map from
`H_{n+1}(U, U ∖ x; ℤ)` for an open neighbourhood `U` of `x`.

## Main results

* `Published3.SpherePoint.bijective_fromAbsolute`
* `Published3.SpherePoint.bijective_map_of_isOpen`
* `Published3.SpherePoint.nonempty_homology_univ_addEquiv`
* `Published3.SpherePoint.exists_forall_eq_zsmul`
-/

open CategoryTheory Limits AlgebraicTopology Metric

namespace Published3.SpherePoint

variable {n : ℕ} (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)

/-- The inclusion of the complement of a point in the sphere `Sⁿ⁺¹` is injective on the homology of
degree `n`. -/
theorem mono_homologyMap_inclusionChainMap :
    Mono (HomologicalComplex.homologyMap (inclusionChainMap ℤ
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) {x}ᶜ (Set.subset_univ _))
      n) := by
  have hc := Metric.contractibleSpace_sphere_compl_singleton x
  cases n with
  | zero =>
    have := EuclideanSpace.pathConnectedSpace_sphere 0
    have : PathConnectedSpace (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (0 + 2))) 1)) :=
      isPathConnected_iff_pathConnectedSpace.1 isPathConnected_univ
    have h : IsIso (((singularHomologyFunctor (ModuleCat ℤ) 0).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (restrictPair
          (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin (0 + 2))) 1))
          (fun _ _ => Set.mem_univ _ : Set.MapsTo _ ({x}ᶜ : Set _) Set.univ)))) :=
      isIso_singularHomologyFunctor_zero_map _ _
    exact h.mono_of_iso _
  | succ n =>
    exact IsZero.mono (isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n.succ_ne_zero _) _

/-- The map `H_{n+1}(Sⁿ⁺¹; ℤ) → H_{n+1}(Sⁿ⁺¹, Sⁿ⁺¹ ∖ x; ℤ)` is bijective. -/
theorem bijective_fromAbsolute :
    Function.Bijective (relativeHomology.fromAbsolute ℤ
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) {x}ᶜ (Set.subset_univ _)
      (n + 1)).hom := by
  have hc := Metric.contractibleSpace_sphere_compl_singleton x
  have hS := pairShortComplex_shortExact ℤ
    (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) {x}ᶜ (Set.subset_univ _)
  have hinj := mono_homologyMap_inclusionChainMap x
  constructor
  · refine (ModuleCat.mono_iff_injective _).1 ((hS.homology_exact₂ (n + 1)).mono_g ?_)
    exact (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      n.succ_ne_zero _).eq_of_src _ _
  · refine (ModuleCat.epi_iff_surjective _).1 ((hS.homology_exact₃ (n + 1) n rfl).epi_f ?_)
    exact hinj.right_cancellation _ _ ((hS.δ_comp (n + 1) n rfl).trans zero_comp.symm)

/-- For an open neighbourhood `U` of the point `x` of a sphere, the inclusion of pairs induces a
bijection `H_k(U, U ∖ x; ℤ) → H_k(Sⁿ⁺¹, Sⁿ⁺¹ ∖ x; ℤ)`. -/
theorem bijective_map_of_isOpen {U : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
    (hU : IsOpen U) (hx : x ∈ U)
    (hm : Set.MapsTo (ContinuousMap.id _) (U \ {x}) {x}ᶜ) (k : ℕ) :
    Function.Bijective (relativeHomology.map ℤ (ContinuousMap.id _)
      (Set.sdiff_subset : U \ {x} ⊆ U) (Set.subset_univ {x}ᶜ) (Set.mapsTo_univ _ _) hm k).hom := by
  have := relativeHomology.isIso_map_excision' ℤ (Set.subset_univ ({x}ᶜ : Set
    (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))) (Set.sdiff_subset : U \ {x} ⊆ U) (Z := Uᶜ)
    (O := {x}ᶜ) (by simp) (by ext; simp [and_comm]) isOpen_compl_singleton (by
      rw [hU.isClosed_compl.closure_eq]
      rintro y ⟨hy, -⟩ rfl
      exact hy hx) (by simp) (Set.mapsTo_univ _ _) hm k
  exact ConcreteCategory.bijective_of_isIso (C := ModuleCat ℤ) _

/-- The homology group `H_{n+1}(Sⁿ⁺¹; ℤ)` is infinite cyclic. -/
theorem nonempty_homology_univ_addEquiv :
    Nonempty ((singularChainComplexB ℤ
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))).homology (n + 1) ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℤ (ULift.{0} ℤ))
    n.succ_ne_zero
  let i := singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)
    (Homeomorph.Set.univ (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))
  exact ⟨(i.trans (e.trans ULift.moduleEquiv)).toAddEquiv⟩

/-- Let `i : A → P` and `j' : H → Q` be isomorphisms of abelian groups, `H` being cyclic, and let
`j : H → P` and `k : A → Q` be homomorphisms. There is an integer `d` such that `i α = j γ` implies
`k α = d j' γ`. -/
theorem exists_forall_eq_zsmul {H A P Q : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup P]
    [AddCommGroup Q] [IsAddCyclic H] {i : A →+ P} (j : H →+ P) (k : A →+ Q) {j' : H →+ Q}
    (hi : Function.Bijective i) (hj' : Function.Bijective j') :
    ∃ d : ℤ, ∀ α γ, i α = j γ → k α = d • j' γ := by
  let e := AddEquiv.ofBijective i hi
  let e' := AddEquiv.ofBijective j' hj'
  obtain ⟨d, hd⟩ := AddMonoidHom.map_addCyclic
    ((e'.symm.toAddMonoidHom.comp k).comp (e.symm.toAddMonoidHom.comp j))
  refine ⟨d, fun α γ h => ?_⟩
  have h1 : e.symm (j γ) = α := (AddEquiv.symm_apply_eq e).2 h.symm
  have h2 : e'.symm (k α) = d • γ := by simpa [h1] using hd γ
  rw [← map_zsmul, ← h2]
  exact (e'.apply_symm_apply _).symm

end Published3.SpherePoint
