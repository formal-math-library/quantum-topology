/-
The Euler characteristic of a union of two sets and of a product with a sphere, from the
Mayer–Vietoris sequence.
-/
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.SingularHomology.EulerCover
import Canon.Lemmas.SingularHomology.SphereTopology

/-!
# Additivity and multiplicativity of the Euler characteristic

The Mayer–Vietoris sequence gives the inclusion–exclusion formula for the Euler characteristic
of a space covered by the interiors of two sets `U` and `V`, when the integral homology of `U`,
`V` and `U ∩ V` is finitely generated and vanishes in high degrees.  Applied to the cover of a
sphere by two punctured spheres, it gives the Euler characteristic of a product with a sphere.

## Main definitions and results

* `AlgebraicTopology.finrank_add_of_longExact`: the ranks in a long exact sequence
  `⋯ → Cₙ₊₁ → Aₙ → Bₙ → Cₙ → ⋯ → C₀ → 0` of modules over a noetherian domain.
* `AlgebraicTopology.eulerCharacteristic_eq_add_sub_of_cover`:
  `χ(X) = χ(U) + χ(V) - χ(U ∩ V)`, and the homology of `X` is again finitely generated.
* `AlgebraicTopology.IsHomologyFinite`: the integral homology of a space is finitely generated
  in every degree and zero from a given degree on; this holds for contractible spaces, spheres
  and finite CW complexes, and passes to homotopy equivalent spaces.
* `AlgebraicTopology.IsHomologyFinite.prod_sphere`: `χ(X × S^d) = χ(X) · (1 + (-1)^d)` when the
  homology of `X` is of finite type.
-/

universe u

open CategoryTheory Limits Module

namespace AlgebraicTopology

section Algebra

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Rank and nullity of a linear map from a finitely generated module over a domain add up to
the rank of the module. -/
theorem finrank_range_add_finrank_ker_of_finite {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] (f : M →ₗ[R] N) :
    finrank R (LinearMap.range f) + finrank R (LinearMap.ker f) = finrank R M := by
  rw [← (LinearMap.quotKerEquivRange f).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- The ranks in a long exact sequence `⋯ → Cₙ₊₁ → Aₙ → Bₙ → Cₙ → ⋯ → B₀ → C₀ → 0` of modules
over a noetherian domain, with the `Aₙ` and `Bₙ` finitely generated: the `Cₙ` are finitely
generated, and there are natural numbers `kₙ` (the ranks of the kernels of `Aₙ → Bₙ`), zero when
`Aₙ` is zero, with `rank C₀ + rank A₀ = rank B₀ + k₀` and
`rank Cₙ₊₁ + rank Aₙ₊₁ = rank Bₙ₊₁ + kₙ₊₁ + kₙ`. -/
theorem finrank_add_of_longExact [IsNoetherianRing R] {A B C : ℕ → Type u}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, Module R (B n)] [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [∀ n, Module.Finite R (A n)] [∀ n, Module.Finite R (B n)]
    (α : ∀ n, A n →ₗ[R] B n) (β : ∀ n, B n →ₗ[R] C n) (δ : ∀ n, C (n + 1) →ₗ[R] A n)
    (h₁ : ∀ n, Function.Exact (δ n) (α n)) (h₂ : ∀ n, Function.Exact (α n) (β n))
    (h₃ : ∀ n, Function.Exact (β (n + 1)) (δ n)) (h₀ : Function.Surjective (β 0)) :
    (∀ n, Module.Finite R (C n)) ∧ ∃ k : ℕ → ℕ, (∀ n, Subsingleton (A n) → k n = 0) ∧
      finrank R (C 0) + finrank R (A 0) = finrank R (B 0) + k 0 ∧
      ∀ n, finrank R (C (n + 1)) + finrank R (A (n + 1)) =
        finrank R (B (n + 1)) + k (n + 1) + k n := by
  have hA : ∀ n, finrank R (LinearMap.range (α n)) + finrank R (LinearMap.ker (α n)) =
      finrank R (A n) := fun n => finrank_range_add_finrank_ker_of_finite (α n)
  have hB : ∀ n, finrank R (LinearMap.range (β n)) + finrank R (LinearMap.range (α n)) =
      finrank R (B n) := by
    intro n
    rw [← (h₂ n).linearMap_ker_eq]
    exact finrank_range_add_finrank_ker_of_finite (β n)
  have hfin : ∀ n, Module.Finite R (C (n + 1)) := by
    intro n
    have h1 : Module.Finite R (LinearMap.ker (δ n)) := by
      rw [(h₃ n).linearMap_ker_eq]
      infer_instance
    have h2 : Module.Finite R (C (n + 1) ⧸ LinearMap.ker (δ n)) :=
      Module.Finite.equiv (LinearMap.quotKerEquivRange (δ n)).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker (δ n))
  refine ⟨fun n => ?_, fun n => finrank R (LinearMap.ker (α n)), fun n hn => ?_, ?_, fun n => ?_⟩
  · cases n with
    | zero => exact Module.Finite.of_surjective (β 0) h₀
    | succ n => exact hfin n
  · have := (LinearMap.ker (α n)).injective_subtype.subsingleton
    exact Module.finrank_zero_of_subsingleton
  · have h := hB 0
    rw [LinearMap.range_eq_top.2 h₀, finrank_top] at h
    have := hA 0
    beta_reduce
    omega
  · have := hfin n
    have hC := finrank_range_add_finrank_ker_of_finite (δ n)
    rw [(h₃ n).linearMap_ker_eq, ← (h₁ n).linearMap_ker_eq] at hC
    have := hA (n + 1)
    have := hB (n + 1)
    beta_reduce
    omega

/-- The rank of a product of two finitely generated modules over a domain is the sum of their
ranks. -/
theorem finrank_prod_of_finite {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module.Finite R M] [Module.Finite R N] :
    finrank R (M × N) = finrank R M + finrank R N := by
  have h := finrank_range_add_finrank_ker_of_finite (LinearMap.snd R M N)
  rw [LinearMap.range_eq_top.2 LinearMap.snd_surjective, finrank_top, LinearMap.ker_snd,
    LinearMap.finrank_range_of_inj LinearMap.inl_injective] at h
  omega

/-- The biproduct of two finitely generated modules over a domain is finitely generated, and its
rank is the sum of their ranks. -/
theorem finite_biprod_and_finrank_biprod_of_finite (M N : ModuleCat.{u} R) [Module.Finite R M]
    [Module.Finite R N] :
    Module.Finite R ↑(M ⊞ N) ∧ finrank R ↑(M ⊞ N) = finrank R M + finrank R N := by
  let e := (ModuleCat.biprodIsoProd M N).toLinearEquiv
  have : Module.Finite R ↑(ModuleCat.of R (M × N)) := inferInstanceAs (Module.Finite R (M × N))
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq]; exact finrank_prod_of_finite⟩

end Algebra

section Topology

variable {X : Type u} [TopologicalSpace X]

/-- When the Betti numbers of a space vanish from degree `N` on, its Euler characteristic is the
alternating sum of the first `N` of them. -/
theorem eulerCharacteristic_eq_sum_range (N : ℕ) (h : ∀ n, N ≤ n → bettiNumber n X = 0) :
    eulerCharacteristic X =
      ∑ n ∈ Finset.range N, (-1) ^ n * ((bettiNumber n X).toNat : ℤ) := by
  unfold eulerCharacteristic
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hN
  exact hn (by simp [h n (not_lt.1 hN)])

open SingularHomology in
/-- **Inclusion–exclusion for the Euler characteristic.**  Let the interiors of two subsets `U`
and `V` of a space `X` cover `X`, and let the integral homology groups of `U`, of `V` and of
`U ∩ V` be finitely generated in every degree and zero in the degrees `n ≥ N`.  Then the homology
groups of `X` are finitely generated in every degree and zero in the degrees `n ≥ N + 1`, and
`χ(X) = χ(U) + χ(V) - χ(U ∩ V)`. -/
theorem eulerCharacteristic_eq_add_sub_of_cover (U V : Set X)
    (hUV : interior U ∪ interior V = Set.univ) (N : ℕ)
    (hU : ∀ n, Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of U)))
    (hV : ∀ n, Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of V)))
    (hI : ∀ n, Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(U ∩ V))))
    (hU0 : ∀ n, N ≤ n → Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of U)))
    (hV0 : ∀ n, N ≤ n → Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of V)))
    (hI0 : ∀ n, N ≤ n → Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(U ∩ V)))) :
    (∀ n, Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) ∧
      (∀ n, N + 1 ≤ n → Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) ∧
      eulerCharacteristic X =
        eulerCharacteristic U + eulerCharacteristic V - eulerCharacteristic ↥(U ∩ V) := by
  let R : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
  let S₁ := fun n => ShortComplex.mk _ _ (mayerVietorisδ_comp_lift R U V hUV n)
  let S₂ := fun n => ShortComplex.mk _ _ (lift_comp_desc_subspaceι R U V n)
  let S₃ := fun n => ShortComplex.mk _ _ (desc_subspaceι_comp_mayerVietorisδ R U V hUV n)
  have hB := fun n => finite_biprod_and_finrank_biprod_of_finite (R := ℤ)
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj R).obj (TopCat.of U))
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj R).obj (TopCat.of V))
  have hBfin := fun n => (hB n).1
  have hepi : Epi (biprod.desc (SSet.homologyMap (TopCat.toSSet.map (subspaceι U)) R 0)
      (-SSet.homologyMap (TopCat.toSSet.map (subspaceι V)) R 0)) := by
    rw [← desc_homologyMap_coverMap_comp_coverHomologyIso_hom R U V hUV 0]
    have := (isUnionSquare_cover U V).epi_desc_zero R
    exact epi_comp _ _
  have hsurj := (ModuleCat.epi_iff_surjective _).1 hepi
  have h₁ : ∀ n, Function.Exact (S₃ n).g.hom (S₂ n).f.hom := fun n =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (mayerVietoris_exact₁ R U V hUV n)
  have h₂ : ∀ n, Function.Exact (S₂ n).f.hom (S₂ n).g.hom := fun n =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (mayerVietoris_exact₂ R U V hUV n)
  have h₃ : ∀ n, Function.Exact (S₂ (n + 1)).g.hom (S₃ n).g.hom := fun n =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (mayerVietoris_exact₃ R U V hUV n)
  obtain ⟨hfin, k, hk, h0, hsucc⟩ := finrank_add_of_longExact (R := ℤ)
    (fun n => (S₂ n).f.hom) (fun n => (S₂ n).g.hom) (fun n => (S₃ n).g.hom) h₁ h₂ h₃ hsurj
  have hX0 : ∀ n, N + 1 ≤ n → Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      R).obj (TopCat.of X)) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := hI0 m (by omega)
    have := hU0 (m + 1) (by omega)
    have := hV0 (m + 1) (by omega)
    have hsub : Subsingleton ↑(((singularHomologyFunctor (ModuleCat.{u} ℤ) (m + 1)).obj R).obj
        (TopCat.of U) ⊞ ((singularHomologyFunctor (ModuleCat.{u} ℤ) (m + 1)).obj R).obj
        (TopCat.of V)) :=
      (ModuleCat.biprodIsoProd _ _).toLinearEquiv.injective.subsingleton
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := (h₃ m x).1 (Subsingleton.elim _ _)
    obtain ⟨b, rfl⟩ := (h₃ m y).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim a b]
  refine ⟨hfin, hX0, ?_⟩
  have h0' : (bettiNumber 0 X).toNat + (bettiNumber 0 ↥(U ∩ V)).toNat =
      (bettiNumber 0 U).toNat + (bettiNumber 0 V).toNat + k 0 := by
    simp only [toNat_bettiNumber]
    have h := h0
    rw [(hB 0).2] at h
    exact h
  have hsucc' : ∀ n, (bettiNumber (n + 1) X).toNat + (bettiNumber (n + 1) ↥(U ∩ V)).toNat =
      (bettiNumber (n + 1) U).toNat + (bettiNumber (n + 1) V).toNat + k (n + 1) + k n := by
    intro n
    simp only [toNat_bettiNumber]
    have h := hsucc n
    rw [(hB (n + 1)).2] at h
    exact h
  have key : ∀ M : ℕ,
      ∑ n ∈ Finset.range (M + 1), (-1 : ℤ) ^ n * ((bettiNumber n X).toNat : ℤ) =
      ∑ n ∈ Finset.range (M + 1), (-1 : ℤ) ^ n * ((bettiNumber n U).toNat : ℤ) +
        ∑ n ∈ Finset.range (M + 1), (-1 : ℤ) ^ n * ((bettiNumber n V).toNat : ℤ) -
        ∑ n ∈ Finset.range (M + 1),
          (-1 : ℤ) ^ n * ((bettiNumber n ↥(U ∩ V)).toNat : ℤ) +
        (-1 : ℤ) ^ M * (k M : ℤ) := by
    intro M
    induction M with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
      omega
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ _ (M + 1),
        Finset.sum_range_succ _ (M + 1), ih]
      have h' : ((bettiNumber (M + 1) X).toNat : ℤ) + (bettiNumber (M + 1) ↥(U ∩ V)).toNat =
          (bettiNumber (M + 1) U).toNat + (bettiNumber (M + 1) V).toNat + k (M + 1) + k M := by
        exact_mod_cast hsucc' M
      linear_combination (-1 : ℤ) ^ (M + 1) * h'
  have hbU : ∀ n, N + 1 ≤ n → bettiNumber n U = 0 := fun n hn =>
    have := hU0 n (by omega)
    bettiNumber_eq_zero_of_subsingleton n _
  have hbV : ∀ n, N + 1 ≤ n → bettiNumber n V = 0 := fun n hn =>
    have := hV0 n (by omega)
    bettiNumber_eq_zero_of_subsingleton n _
  have hbI : ∀ n, N + 1 ≤ n → bettiNumber n ↥(U ∩ V) = 0 := fun n hn =>
    have := hI0 n (by omega)
    bettiNumber_eq_zero_of_subsingleton n _
  have hbX : ∀ n, N + 1 ≤ n → bettiNumber n X = 0 := fun n hn =>
    have := hX0 n hn
    bettiNumber_eq_zero_of_subsingleton n _
  rw [eulerCharacteristic_eq_sum_range (N + 1) hbX, eulerCharacteristic_eq_sum_range (N + 1) hbU,
    eulerCharacteristic_eq_sum_range (N + 1) hbV, eulerCharacteristic_eq_sum_range (N + 1) hbI,
    key N, hk N (hI0 N le_rfl), Nat.cast_zero, mul_zero, add_zero]

end Topology

section FiniteType

/-- The integral singular homology of the space `X` is of finite type below `N`: it is finitely
generated in every degree, and zero in the degrees `n ≥ N`. -/
def IsHomologyFinite (X : Type u) [TopologicalSpace X] (N : ℕ) : Prop :=
  (∀ n, Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) ∧
    ∀ n, N ≤ n → Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Finite type of the homology passes along homotopy equivalences. -/
theorem IsHomologyFinite.of_homotopyEquiv {N : ℕ} (h : IsHomologyFinite Y N)
    (e : ContinuousMap.HomotopyEquiv X Y) : IsHomologyFinite X N :=
  ⟨fun n =>
    have := h.1 n
    Module.Finite.equiv
      (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{u} ℤ)) n e).symm,
    fun n hn =>
    have := h.2 n hn
    (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{u} ℤ)) n
      e).injective.subsingleton⟩

/-- Homology of finite type below `N` is of finite type below every `N' ≥ N`. -/
theorem IsHomologyFinite.mono {N N' : ℕ} (h : IsHomologyFinite X N) (hN : N ≤ N') :
    IsHomologyFinite X N' :=
  ⟨h.1, fun n hn => h.2 n (hN.trans hn)⟩

/-- Homotopy equivalent spaces have the same Euler characteristic. -/
theorem eulerCharacteristic_eq_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    eulerCharacteristic X = eulerCharacteristic Y := by
  unfold eulerCharacteristic
  simp only [bettiNumber_eq_of_homotopyEquiv _ e]

/-- The homology of the empty space is zero. -/
theorem isHomologyFinite_of_isEmpty [IsEmpty X] : IsHomologyFinite X 0 := by
  have hsub : ∀ n, Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) := by
    intro n
    cases n with
    | zero =>
      exact (singularHomologyZeroLinearEquivOfTotallyDisconnected
        (ModuleCat.of ℤ (ULift.{u} ℤ)) X).toEquiv.subsingleton
    | succ k =>
      exact subsingleton_singularHomology_of_totallyDisconnectedSpace
        (ModuleCat.of ℤ (ULift.{u} ℤ)) (Nat.succ_ne_zero k) X
  exact ⟨fun n =>
    have := hsub n
    inferInstance, fun n _ => hsub n⟩

/-- The Euler characteristic of the empty space is `0`. -/
theorem eulerCharacteristic_of_isEmpty [IsEmpty X] : eulerCharacteristic X = 0 := by
  rw [eulerCharacteristic_eq_sum_range 0 fun n hn =>
    have := (isHomologyFinite_of_isEmpty (X := X)).2 n hn
    bettiNumber_eq_zero_of_subsingleton n _]
  simp

/-- The homology of a contractible space is of finite type below `1`. -/
theorem isHomologyFinite_of_contractibleSpace [ContractibleSpace X] : IsHomologyFinite X 1 := by
  refine ⟨fun n => ?_, fun n hn => subsingleton_singularHomology_of_contractibleSpace
    (ModuleCat.of ℤ (ULift.{u} ℤ)) (by omega) X⟩
  cases n with
  | zero =>
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
    let e' : ContinuousMap.HomotopyEquiv X PUnit.{u + 1} :=
      e.trans (Homeomorph.homeomorphOfUnique Unit PUnit.{u + 1}).toHomotopyEquiv
    exact Module.Finite.equiv
      ((singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{u} ℤ)) 0 e').trans
        (singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of ℤ (ULift.{u} ℤ))
          PUnit.{u + 1})).symm
  | succ k =>
    have := subsingleton_singularHomology_of_contractibleSpace
      (ModuleCat.of ℤ (ULift.{u} ℤ)) (Nat.succ_ne_zero k) X
    infer_instance

/-- **Inclusion–exclusion for the Euler characteristic**, for spaces with homology of finite
type: if the interiors of `U` and `V` cover `X`, then `χ(X) = χ(U) + χ(V) - χ(U ∩ V)`. -/
theorem IsHomologyFinite.of_cover {N : ℕ} (U V : Set X)
    (hUV : interior U ∪ interior V = Set.univ) (hU : IsHomologyFinite U N)
    (hV : IsHomologyFinite V N) (hI : IsHomologyFinite ↥(U ∩ V) N) :
    IsHomologyFinite X (N + 1) ∧ eulerCharacteristic X =
      eulerCharacteristic U + eulerCharacteristic V - eulerCharacteristic ↥(U ∩ V) := by
  obtain ⟨h1, h2, h3⟩ := eulerCharacteristic_eq_add_sub_of_cover U V hUV N hU.1 hV.1 hI.1
    hU.2 hV.2 hI.2
  exact ⟨⟨h1, h2⟩, h3⟩

end FiniteType

section Product

variable {X : Type u} {Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The part of a product `X × Y` that lies over a subset `A` of `Y` is the product of `X` and
`A`. -/
def sndPreimageHomeomorph (X : Type u) {Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set Y) : ↥(Prod.snd ⁻¹' A : Set (X × Y)) ≃ₜ X × ↥A where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Inclusion–exclusion for a product `X × Y` whose second factor is covered by the interiors of
two sets `A` and `B`. -/
theorem IsHomologyFinite.prod_of_cover {N : ℕ} (A B : Set Y)
    (hAB : interior A ∪ interior B = Set.univ) (hA : IsHomologyFinite (X × ↥A) N)
    (hB : IsHomologyFinite (X × ↥B) N) (hI : IsHomologyFinite (X × ↥(A ∩ B)) N) :
    IsHomologyFinite (X × Y) (N + 1) ∧ eulerCharacteristic (X × Y) =
      eulerCharacteristic (X × ↥A) + eulerCharacteristic (X × ↥B) -
        eulerCharacteristic (X × ↥(A ∩ B)) := by
  have hUV : interior (Prod.snd ⁻¹' A : Set (X × Y)) ∪ interior (Prod.snd ⁻¹' B) = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    have hp : p.2 ∈ interior A ∪ interior B := hAB ▸ Set.mem_univ _
    rcases hp with hp | hp
    · exact Or.inl (preimage_interior_subset_interior_preimage continuous_snd hp)
    · exact Or.inr (preimage_interior_subset_interior_preimage continuous_snd hp)
  have eI : ContinuousMap.HomotopyEquiv
      ↥((Prod.snd ⁻¹' A : Set (X × Y)) ∩ Prod.snd ⁻¹' B) (X × ↥(A ∩ B)) :=
    (sndPreimageHomeomorph X (A ∩ B)).toHomotopyEquiv
  obtain ⟨h1, h2⟩ := IsHomologyFinite.of_cover (Prod.snd ⁻¹' A : Set (X × Y)) (Prod.snd ⁻¹' B)
    hUV (hA.of_homotopyEquiv (sndPreimageHomeomorph X A).toHomotopyEquiv)
    (hB.of_homotopyEquiv (sndPreimageHomeomorph X B).toHomotopyEquiv) (hI.of_homotopyEquiv eI)
  refine ⟨h1, ?_⟩
  rw [h2, eulerCharacteristic_eq_of_homotopyEquiv (sndPreimageHomeomorph X A).toHomotopyEquiv,
    eulerCharacteristic_eq_of_homotopyEquiv (sndPreimageHomeomorph X B).toHomotopyEquiv,
    eulerCharacteristic_eq_of_homotopyEquiv eI]

/-- A product with a contractible space has the homology and the Euler characteristic of the
other factor. -/
theorem IsHomologyFinite.prod_of_contractibleSpace [ContractibleSpace Y] {N : ℕ}
    (h : IsHomologyFinite X N) :
    IsHomologyFinite (X × Y) N ∧ eulerCharacteristic (X × Y) = eulerCharacteristic X := by
  have e : ContinuousMap.HomotopyEquiv (X × Y) X :=
    ((ContinuousMap.HomotopyEquiv.refl X).prodCongr
      (ContractibleSpace.hequiv_unit Y).some).trans (Homeomorph.prodPUnit X).toHomotopyEquiv
  exact ⟨h.of_homotopyEquiv e, eulerCharacteristic_eq_of_homotopyEquiv e⟩

open Metric in
/-- **Multiplicativity of the Euler characteristic for a product with a sphere.**  If the
homology of `X` is of finite type, then so is that of `X × S^d`, and
`χ(X × S^d) = χ(X) · (1 + (-1)^d)`. -/
theorem IsHomologyFinite.prod_sphere {N : ℕ} (h : IsHomologyFinite X N) (d : ℕ) :
    IsHomologyFinite (X × sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (N + d + 1) ∧
      eulerCharacteristic (X × sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
        eulerCharacteristic X * (1 + (-1) ^ d) := by
  induction d with
  | zero =>
    let v : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have := contractibleSpace_sphere_compl_singleton v
    have := contractibleSpace_sphere_compl_singleton (-v)
    have hempty : IsEmpty ↥(({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) ∩
        {-v}ᶜ) := ⟨fun x => by
      rcases eq_or_eq_neg_of_finrank_eq_one finrank_euclideanSpace_fin v x.1 with hx | hx
      · exact x.2.1 hx
      · exact x.2.2 hx⟩
    obtain ⟨hA1, hA2⟩ := h.prod_of_contractibleSpace
      (Y := ↥({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)))
    obtain ⟨hB1, hB2⟩ := h.prod_of_contractibleSpace
      (Y := ↥({-v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)))
    obtain ⟨h1, h2⟩ := IsHomologyFinite.prod_of_cover _ _
      (interior_compl_singleton_union_interior_compl_neg_sphere v) hA1 hB1
      (isHomologyFinite_of_isEmpty.mono (Nat.zero_le N))
    have h0 : eulerCharacteristic
        (X × ↥(({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) ∩ {-v}ᶜ)) = 0 :=
      eulerCharacteristic_of_isEmpty
    refine ⟨h1, ?_⟩
    rw [h2, hA2, hB2, h0]
    ring
  | succ d ih =>
    obtain ⟨ih1, ih2⟩ := ih
    let v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have := contractibleSpace_sphere_compl_singleton v
    have := contractibleSpace_sphere_compl_singleton (-v)
    obtain ⟨e⟩ := EuclideanSpace.nonempty_homotopyEquiv_sphere_compl_pair d v
    have e' : ContinuousMap.HomotopyEquiv
        (X × ↥(({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)) ∩ {-v}ᶜ))
        (X × sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
      (ContinuousMap.HomotopyEquiv.refl X).prodCongr e
    obtain ⟨hA1, hA2⟩ := h.prod_of_contractibleSpace
      (Y := ↥({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)))
    obtain ⟨hB1, hB2⟩ := h.prod_of_contractibleSpace
      (Y := ↥({-v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)))
    obtain ⟨h1, h2⟩ := IsHomologyFinite.prod_of_cover _ _
      (interior_compl_singleton_union_interior_compl_neg_sphere v)
      (hA1.mono (by omega : N ≤ N + d + 1)) (hB1.mono (by omega : N ≤ N + d + 1))
      (ih1.of_homotopyEquiv e')
    refine ⟨h1, ?_⟩
    rw [h2, hA2, hB2, eulerCharacteristic_eq_of_homotopyEquiv e', ih2]
    ring

open Metric in
/-- The homology of the sphere `S^d` is of finite type. -/
theorem isHomologyFinite_sphere (d : ℕ) :
    IsHomologyFinite (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (1 + d + 1) :=
  ((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere d).1.of_homotopyEquiv
    (Homeomorph.punitProd _).symm.toHomotopyEquiv

/-- The homology of a finite CW complex is of finite type. -/
theorem exists_isHomologyFinite_of_cwComplex {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) [Topology.CWComplex C] [Topology.RelCWComplex.Finite C] :
    ∃ N, IsHomologyFinite C N := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Topology.RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅))
  exact ⟨N, fun k => Topology.CWComplex.finite_homology ℤ C k, fun k hk =>
    Topology.CWComplex.subsingleton_homology_of_isEmpty_cell ℤ C k fun j hj =>
      hN j (hk.trans hj)⟩

end Product

end AlgebraicTopology
