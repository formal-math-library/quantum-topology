/-
The Euler characteristic of a space covered by two unions of disjoint contractible open sets.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.CyclicCoveringMayerVietoris
import Canon.Lemmas.Topology.DisjointContractible
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Prod
import Canon.Lemmas.SingularHomology.CyclicCoveringMayerVietoris.Core

/-!
# The Euler characteristic of a cover by contractible pieces

The Mayer–Vietoris sequence computes the Euler characteristic of a space covered by two sets
each of which, like their intersection, is homotopy equivalent to a finite discrete space.

## Main results

* `AlgebraicTopology.eulerCharacteristic_eq_finsum_finrank`: the Euler characteristic is the
  alternating sum of the `finrank`s of the integral homology groups.
* `AlgebraicTopology.eulerCharacteristic_eq_of_cover`: if the interiors of `U` and `V` cover `X`
  and `U`, `V`, `U ∩ V` are homotopy equivalent to finite discrete spaces `A`, `B`, `C`, then
  `χ(X) = |A| + |B| - |C|`.
* `AlgebraicTopology.eulerCharacteristic_eq_of_contractible_cover`: the same for two finite
  families of pairwise disjoint contractible open sets that together cover the space, when the
  intersection of the two unions is again such a family.
-/

universe u

open CategoryTheory Limits Module

namespace AlgebraicTopology

/-- The alternating sum of the ranks in an exact sequence `0 → A → B → C → D → 0` of modules
over a domain, with `B` and `C` finitely generated, is zero. -/
theorem finrank_sub_finrank_of_exact {R : Type*} [CommRing R] [IsDomain R] {A B C D : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [Module R A] [Module R B]
    [Module R C] [Module R D] [Module.Finite R B] [Module.Finite R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    (finrank R D : ℤ) - finrank R A = finrank R C - finrank R B := by
  have h1 : finrank R A = finrank R (LinearMap.ker g) := by
    rw [← LinearMap.finrank_range_of_inj hf, hfg.linearMap_ker_eq]
  have h2 : finrank R (LinearMap.range g) + finrank R (LinearMap.ker g) = finrank R B := by
    rw [← (LinearMap.quotKerEquivRange g).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  have h3 : finrank R D + finrank R (LinearMap.ker h) = finrank R C := by
    rw [← (LinearMap.quotKerEquivOfSurjective h hh).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  have h4 : finrank R (LinearMap.ker h) = finrank R (LinearMap.range g) := by
    rw [hgh.linearMap_ker_eq]
  omega

/-- The biproduct of two finitely generated free modules is finitely generated, and its rank is
the sum of their ranks. -/
theorem finite_biprod_and_finrank_biprod {R : Type*} [CommRing R] [IsDomain R]
    (M N : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R N] [Module.Free R M]
    [Module.Free R N] :
    Module.Finite R ↑(M ⊞ N) ∧ finrank R ↑(M ⊞ N) = finrank R M + finrank R N := by
  let e := (ModuleCat.biprodIsoProd M N).toLinearEquiv
  have : Module.Finite R ↑(ModuleCat.of R (M × N)) := inferInstanceAs (Module.Finite R (M × N))
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq]; exact Module.finrank_prod⟩

/-- A space homotopy equivalent to a finite discrete space has the homology of that space: it
vanishes in positive degrees, and in degree zero it is finitely generated and free, of rank the
number of points. -/
theorem homology_of_homotopyEquiv_discrete {W : Type u} [TopologicalSpace W] {D : Type*}
    [TopologicalSpace D] [DiscreteTopology D] [Finite D] (e : ContinuousMap.HomotopyEquiv W D) :
    (∀ n : ℕ, n ≠ 0 → Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W))) ∧
      Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) ∧
      Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) ∧
      (bettiNumber 0 W).toNat = Nat.card D := by
  let D' : Type u := ULift.{u} (Fin (Nat.card D))
  let φ : D ≃ₜ D' := Homeomorph.ofDiscrete ((Finite.equivFin D).trans Equiv.ulift.symm)
  let e' : ContinuousMap.HomotopyEquiv W D' := e.trans φ.toHomotopyEquiv
  have hcard : Nat.card D' = Nat.card D := Nat.card_congr φ.toEquiv.symm
  let ψ := (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{u} ℤ)) 0 e').trans
    (singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of ℤ (ULift.{u} ℤ)) D')
  refine ⟨fun n hn => ?_, Module.Finite.equiv ψ.symm, Module.Free.of_equiv ψ.symm, ?_⟩
  · have := subsingleton_singularHomology_of_totallyDisconnectedSpace
      (ModuleCat.of ℤ (ULift.{u} ℤ)) hn D'
    exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{u} ℤ)) n
      e').subsingleton
  · rw [← hcard]
    exact (congrArg Cardinal.toNat (bettiNumber_eq_of_homotopyEquiv 0 e')).trans
      (toNat_bettiNumber_zero_of_totallyDisconnectedSpace D')

/-- The Euler characteristic is the alternating sum of the `finrank`s of the `ℤ`-modules
`H_n(X; ℤ)`. -/
theorem eulerCharacteristic_eq_finsum_finrank (X : Type u) [TopologicalSpace X] :
    eulerCharacteristic X = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank ℤ
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) : ℤ) := by
  unfold eulerCharacteristic
  simp only [toNat_bettiNumber]

variable {X : Type u} [TopologicalSpace X]

open SingularHomology in
/-- Additivity of the Euler characteristic for a cover by two sets whose interiors cover the
space, when the two sets and their intersection are homotopy equivalent to finite discrete spaces
`A`, `B` and `C`: the Euler characteristic of the space is `|A| + |B| - |C|`. -/
theorem eulerCharacteristic_eq_of_cover (U V : Set X) (hUV : interior U ∪ interior V = Set.univ)
    {A B C : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [TopologicalSpace B]
    [DiscreteTopology B] [Finite B] [TopologicalSpace C] [DiscreteTopology C] [Finite C]
    (eU : ContinuousMap.HomotopyEquiv U A) (eV : ContinuousMap.HomotopyEquiv V B)
    (eI : ContinuousMap.HomotopyEquiv ↥(U ∩ V) C) :
    eulerCharacteristic X = Nat.card A + Nat.card B - Nat.card C := by
  obtain ⟨hU0, hUfin, hUfree, hUrank⟩ := homology_of_homotopyEquiv_discrete eU
  obtain ⟨hV0, hVfin, hVfree, hVrank⟩ := homology_of_homotopyEquiv_discrete eV
  obtain ⟨hI0, hIfin, -, hIrank⟩ := homology_of_homotopyEquiv_discrete eI
  let R : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
  have hzU : ∀ n : ℕ, n ≠ 0 →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj R).obj (TopCat.of U)) :=
    fun n hn =>
      have := hU0 n hn
      ModuleCat.isZero_of_subsingleton _
  have hzV : ∀ n : ℕ, n ≠ 0 →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj R).obj (TopCat.of V)) :=
    fun n hn =>
      have := hV0 n hn
      ModuleCat.isZero_of_subsingleton _
  have hz : ∀ m : ℕ, bettiNumber (m + 2) X = 0 := by
    intro m
    have hmono := mono_mayerVietorisδ R U V hUV (m + 1) (hzU _ (by omega)) (hzV _ (by omega))
    have hinj := (ModuleCat.mono_iff_injective _).1 hmono
    have := hI0 (m + 1) (by omega)
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) (m + 2)).obj R).obj
        (TopCat.of X)) := hinj.subsingleton
    exact bettiNumber_eq_zero_of_subsingleton (m + 2) X
  have hmono := mono_mayerVietorisδ R U V hUV 0 (hzU 1 one_ne_zero) (hzV 1 one_ne_zero)
  have hinj := (ModuleCat.mono_iff_injective _).1 hmono
  have hex1 := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (mayerVietoris_exact₁ R U V hUV 0)
  have hex2 := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (mayerVietoris_exact₂ R U V hUV 0)
  have hepi : Epi (biprod.desc (SSet.homologyMap (TopCat.toSSet.map (subspaceι U)) R 0)
      (-SSet.homologyMap (TopCat.toSSet.map (subspaceι V)) R 0)) := by
    rw [← desc_homologyMap_coverMap_comp_coverHomologyIso_hom R U V hUV 0]
    have := (isUnionSquare_cover U V).epi_desc_zero R
    exact epi_comp _ _
  have hsurj := (ModuleCat.epi_iff_surjective _).1 hepi
  obtain ⟨hfin, hC⟩ := finite_biprod_and_finrank_biprod
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj R).obj (TopCat.of U))
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj R).obj (TopCat.of V))
  rw [show finrank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj R).obj (TopCat.of U))
    = Nat.card A from (toNat_bettiNumber 0 U).symm.trans hUrank,
    show finrank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj
    R).obj (TopCat.of V)) = Nat.card B from (toNat_bettiNumber 0 V).symm.trans hVrank] at hC
  have key := finrank_sub_finrank_of_exact (R := ℤ) _ _ _ hinj hex1 hex2 hsurj
  rw [hC, show finrank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj R).obj
    (TopCat.of ↥(U ∩ V))) = Nat.card C from (toNat_bettiNumber 0 _).symm.trans hIrank] at key
  have hχ : eulerCharacteristic X =
      ((bettiNumber 0 X).toNat : ℤ) - ((bettiNumber 1 X).toNat : ℤ) := by
    unfold eulerCharacteristic
    rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
      exact eq_sub_iff_add_eq.2 (neg_add_cancel_right _ _)
    · intro n hn
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact hn (by simp [hz m])
  rw [hχ, toNat_bettiNumber, toNat_bettiNumber]
  exact_mod_cast key

/-- The Euler characteristic of a space covered by two finite families `P` and `Q` of pairwise
disjoint contractible open sets, when the part of the space covered twice is the union of a third
such family `I`: it is the number of sets in `P` plus the number of sets in `Q` minus the number
of sets in `I`. -/
theorem eulerCharacteristic_eq_of_contractible_cover {J K L : Type*} [Finite J] [Finite K]
    [Finite L] (P : J → Set X) (Q : K → Set X) (I : L → Set X)
    (hP : ∀ j, IsOpen (P j)) (hQ : ∀ k, IsOpen (Q k)) (hI : ∀ l, IsOpen (I l))
    (hPd : ∀ j j' x, x ∈ P j → x ∈ P j' → j = j') (hQd : ∀ k k' x, x ∈ Q k → x ∈ Q k' → k = k')
    (hId : ∀ l l' x, x ∈ I l → x ∈ I l' → l = l')
    [∀ j, ContractibleSpace (P j)] [∀ k, ContractibleSpace (Q k)] [∀ l, ContractibleSpace (I l)]
    (hcover : (⋃ j, P j) ∪ ⋃ k, Q k = Set.univ)
    (hinter : (⋃ j, P j) ∩ ⋃ k, Q k = ⋃ l, I l) :
    eulerCharacteristic X = Nat.card J + Nat.card K - Nat.card L := by
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  let _ : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  obtain ⟨eU⟩ := nonempty_homotopyEquiv_iUnion_of_contractibleSpace P hP hPd
  obtain ⟨eV⟩ := nonempty_homotopyEquiv_iUnion_of_contractibleSpace Q hQ hQd
  obtain ⟨eI⟩ := nonempty_homotopyEquiv_iUnion_of_contractibleSpace I hI hId
  have hUV : interior (⋃ j, P j) ∪ interior (⋃ k, Q k) = Set.univ := by
    rw [(isOpen_iUnion hP).interior_eq, (isOpen_iUnion hQ).interior_eq, hcover]
  exact eulerCharacteristic_eq_of_cover _ _ hUV eU eV (hinter ▸ eI)

/-- The Euler characteristic of a space homeomorphic to a space `M` covered by two finite families
of pairwise disjoint contractible open sets whose unions meet in the union of a third such
family. -/
theorem eulerCharacteristic_eq_of_homeomorph_of_contractible_cover {M : Type*}
    [TopologicalSpace M] (h : M ≃ₜ X) {J K L : Type*} [Finite J] [Finite K] [Finite L]
    (P : J → Set M) (Q : K → Set M) (I : L → Set M)
    (hP : ∀ j, IsOpen (P j)) (hQ : ∀ k, IsOpen (Q k)) (hI : ∀ l, IsOpen (I l))
    (hPd : ∀ j j' x, x ∈ P j → x ∈ P j' → j = j') (hQd : ∀ k k' x, x ∈ Q k → x ∈ Q k' → k = k')
    (hId : ∀ l l' x, x ∈ I l → x ∈ I l' → l = l')
    [∀ j, ContractibleSpace (P j)] [∀ k, ContractibleSpace (Q k)] [∀ l, ContractibleSpace (I l)]
    (hcover : (⋃ j, P j) ∪ ⋃ k, Q k = Set.univ)
    (hinter : (⋃ j, P j) ∩ ⋃ k, Q k = ⋃ l, I l) :
    eulerCharacteristic X = Nat.card J + Nat.card K - Nat.card L := by
  have hd : ∀ (A B : Set M) (x : X), x ∈ h '' A → x ∈ h '' B → ∃ z, z ∈ A ∧ z ∈ B := by
    rintro A B _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
    exact ⟨z, hz, h.injective hzz' ▸ hz'⟩
  have : ∀ j, ContractibleSpace (h '' P j) := fun j => (h.image (P j)).symm.contractibleSpace
  have : ∀ k, ContractibleSpace (h '' Q k) := fun k => (h.image (Q k)).symm.contractibleSpace
  have : ∀ l, ContractibleSpace (h '' I l) := fun l => (h.image (I l)).symm.contractibleSpace
  refine eulerCharacteristic_eq_of_contractible_cover (fun j => h '' P j) (fun k => h '' Q k)
    (fun l => h '' I l) (fun j => h.isOpenMap _ (hP j)) (fun k => h.isOpenMap _ (hQ k))
    (fun l => h.isOpenMap _ (hI l)) ?_ ?_ ?_ ?_ ?_
  · intro j j' x hx hx'
    obtain ⟨z, hz, hz'⟩ := hd _ _ x hx hx'
    exact hPd j j' z hz hz'
  · intro k k' x hx hx'
    obtain ⟨z, hz, hz'⟩ := hd _ _ x hx hx'
    exact hQd k k' z hz hz'
  · intro l l' x hx hx'
    obtain ⟨z, hz, hz'⟩ := hd _ _ x hx hx'
    exact hId l l' z hz hz'
  · rw [← Set.image_iUnion, ← Set.image_iUnion, ← Set.image_union, hcover,
      Set.image_univ, h.surjective.range_eq]
  · rw [← Set.image_iUnion, ← Set.image_iUnion, ← Set.image_iUnion,
      ← Set.image_inter h.injective, hinter]

end AlgebraicTopology
