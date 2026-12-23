import Canon.Models.MayerVietorisExact
import Canon.AlgebraicTopology.CellularHomology.Comparison

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MayerVietorisExact Set

namespace PuncturedEuclidean

variable (R : Type u) [CommRing R]

section Homotopy

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps `f ≃ g : X → Y` induce the same map `H_k(X; R) → H_k(Y; R)`. -/
theorem map_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (k : ℕ) :
    (FR R k).map (TopCat.ofHom f) = (FR R k).map (TopCat.ofHom g) :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (C := ModuleCat.{u} R)
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) h.some (ModuleCat.of R R) k

/-- Any two maps into a contractible space are homotopic. -/
theorem homotopic_of_contractible [ContractibleSpace Y] (f g : C(X, Y)) : f.Homotopic g := by
  obtain ⟨p, hp⟩ := id_nullhomotopic Y
  have h : ∀ f : C(X, Y), f.Homotopic (ContinuousMap.const X p) := fun f =>
    hp.comp (ContinuousMap.Homotopic.refl f)
  exact (h f).trans (h g).symm

/-- Let `f : X → Y` have a homotopy inverse `s : Y → X` (`f ∘ s ≃ id` and `s ∘ f ≃ id`). Then
`f` induces a bijection `H_k(X; R) → H_k(Y; R)`. -/
theorem bijective_of_section (f : C(X, Y)) (s : C(Y, X))
    (hfs : (f.comp s).Homotopic (ContinuousMap.id Y))
    (hsf : (s.comp f).Homotopic (ContinuousMap.id X)) (k : ℕ) :
    Function.Bijective ((FR R k).map (TopCat.ofHom f)).hom := by
  have h1 : (FR R k).map (TopCat.ofHom s) ≫ (FR R k).map (TopCat.ofHom f) = 𝟙 _ := by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp, map_eq_of_homotopic R hfs, TopCat.ofHom_id,
      CategoryTheory.Functor.map_id]
  have h2 : (FR R k).map (TopCat.ofHom f) ≫ (FR R k).map (TopCat.ofHom s) = 𝟙 _ := by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp, map_eq_of_homotopic R hsf, TopCat.ofHom_id,
      CategoryTheory.Functor.map_id]
  refine ⟨fun a b hab => ?_, fun b => ⟨((FR R k).map (TopCat.ofHom s)).hom b, ?_⟩⟩
  · have := congrArg ((FR R k).map (TopCat.ofHom s)).hom hab
    rwa [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, h2, ModuleCat.id_apply,
      ModuleCat.id_apply] at this
  · rw [← ModuleCat.comp_apply, h1, ModuleCat.id_apply]

/-- Every map between contractible spaces induces a bijection on `H_k(-; R)`. -/
theorem bijective_of_contractible [ContractibleSpace X] [ContractibleSpace Y] (f : C(X, Y))
    (k : ℕ) : Function.Bijective ((FR R k).map (TopCat.ofHom f)).hom := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact bijective_of_section R f (ContinuousMap.const Y x) (homotopic_of_contractible _ _)
    (homotopic_of_contractible _ _) k

/-- A contractible space has `H_k(X; R) = 0` for every `k ≠ 0`. -/
theorem subsingleton_of_contractible [ContractibleSpace X] {k : ℕ} (hk : k ≠ 0) :
    Subsingleton (H R k X) := by
  obtain ⟨x, hx⟩ := id_nullhomotopic X
  have hP : IsZero (H R k PUnit.{u + 1}) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} R) k
      (ModuleCat.of R R) (TopCat.of PUnit.{u + 1}) hk
  have hc : TopCat.ofHom (ContinuousMap.const X x) =
      TopCat.ofHom (ContinuousMap.const X PUnit.unit) ≫
        TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x) := rfl
  have h := map_eq_of_homotopic R hx k
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id, hc, Functor.map_comp,
    hP.eq_of_src ((FR R k).map _) 0, comp_zero] at h
  exact ModuleCat.isZero_iff_subsingleton.1 ((IsZero.iff_id_eq_zero _).2 h)

/-- The empty space has `H_k(X; R) = 0` in every degree. -/
theorem subsingleton_of_isEmpty [IsEmpty X] (k : ℕ) : Subsingleton (H R k X) := by
  have : TotallyDisconnectedSpace X := ⟨fun s _ _ => Set.subsingleton_of_subsingleton⟩
  rcases k with _ | k
  · refine ModuleCat.isZero_iff_subsingleton.1 ?_
    refine IsZero.of_iso ?_ (TopCat.singularHomology₀Iso (TopCat.of X) (ModuleCat.of R R))
    have : IsEmpty (ZerothHomotopy (TopCat.of X)) := ⟨fun z => z.rec fun x => isEmptyElim x⟩
    exact (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun j => isEmptyElim j)
  · exact ModuleCat.isZero_iff_subsingleton.1
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} R) (k + 1)
        (ModuleCat.of R R) (TopCat.of X) k.succ_ne_zero)

end Homotopy

section Algebra

variable {R} {M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M']
  [AddCommGroup N'] [Module R M] [Module R N] [Module R M'] [Module R N']

/-- Kernels across a commutative square: if `b ∘ e = g ∘ a` with `e` a linear equivalence and `g`
injective, then `e` restricts to a linear equivalence `ker a ≃ ker b`. -/
def kerEquivOfSquare (a : M →ₗ[R] N) (b : M' →ₗ[R] N') (e : M ≃ₗ[R] M') (g : N →ₗ[R] N')
    (hg : Function.Injective g) (h : b ∘ₗ e.toLinearMap = g ∘ₗ a) :
    LinearMap.ker a ≃ₗ[R] LinearMap.ker b :=
  LinearEquiv.ofSubmodules e _ _ <| by
    ext y
    refine ⟨?_, fun hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have := LinearMap.congr_fun h x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero] at this
      exact LinearMap.mem_ker.2 this
    · have := LinearMap.congr_fun h (e.symm y)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        e.apply_symm_apply, LinearMap.mem_ker.1 hy] at this
      exact LinearMap.mem_ker.2 (hg (this.symm.trans (map_zero g).symm))

end Algebra

section Pair

open HomologicalComplex

/-- The short exact sequence `0 → C(A) → C(X) → C(X, A) → 0` of singular chain complexes of a
pair, with coefficients `R`. Its connecting map is `TopPair.singularHomologyδ`. -/
theorem pair_shortExact (P : TopPair.{u}) : (ShortComplex.mk _ _
    (cokernel.condition ((TopCat.singularChainComplex R).map P.map))).ShortExact :=
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    inferInstance inferInstance

/-- `TopPair.singularHomologyδ` is the connecting map of `pair_shortExact`. -/
theorem singularHomologyδ_eq (P : TopPair.{u}) (k : ℕ) :
    TopPair.singularHomologyδ R P k = (pair_shortExact R P).δ (k + 1) k rfl := rfl

/-- Exactness of `H_k(A) → H_k(X) → H_k(X, A)` for a pair `(X, A)`. -/
theorem pair_exact_mid (P : TopPair.{u}) (k : ℕ) :
    Function.Exact (homologyMap ((TopCat.singularChainComplex R).map P.map) k).hom
      (homologyMap (cokernel.π ((TopCat.singularChainComplex R).map P.map)) k).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((pair_shortExact R P).homology_exact₂ k)

/-- Exactness of `H_{k+1}(X) → H_{k+1}(X, A) →∂ H_k(A)` for a pair `(X, A)`. -/
theorem pair_exact_rel (P : TopPair.{u}) (k : ℕ) :
    Function.Exact
      (homologyMap (cokernel.π ((TopCat.singularChainComplex R).map P.map)) (k + 1)).hom
      (TopPair.singularHomologyδ R P k).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((pair_shortExact R P).homology_exact₃ (k + 1) k rfl)

/-- Exactness of `H_{k+1}(X, A) →∂ H_k(A) → H_k(X)` for a pair `(X, A)`. -/
theorem pair_exact_δ (P : TopPair.{u}) (k : ℕ) :
    Function.Exact (TopPair.singularHomologyδ R P k).hom
      (homologyMap ((TopCat.singularChainComplex R).map P.map) k).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((pair_shortExact R P).homology_exact₁ (k + 1) k rfl)

/-- `H_0(X) → H_0(X, A)` is surjective for a pair `(X, A)`. -/
theorem pair_surjective_zero (P : TopPair.{u}) :
    Function.Surjective
      (homologyMap (cokernel.π ((TopCat.singularChainComplex R).map P.map)) 0).hom :=
  (ModuleCat.epi_iff_surjective _).1 (epi_homologyMap_zero (pair_shortExact R P))

variable {X : Type u} [TopologicalSpace X] (S : Set X)

/-- The pair `(X, S)` of a subset `S ⊆ X`. -/
abbrev pair : TopPair.{u} := TopPair.ofSubset (X := TopCat.of X) S

/-- `K_k(S ⊆ X) = ker(H_k(S; R) → H_k(X; R))`. -/
abbrev K (k : ℕ) : Submodule R (H R k S) := LinearMap.ker (toSpace R k S).hom

/-- For a contractible `X` and `S ⊆ X`, the connecting map is a linear equivalence
`H_{k+1}(X, S; R) ≃ ker(H_k(S; R) → H_k(X; R))`. -/
def relEquivKer [ContractibleSpace X] (k : ℕ) :
    TopPair.singularHomology R (pair S) (k + 1) ≃ₗ[R] K R S k := by
  have hX := subsingleton_of_contractible R (X := X) k.succ_ne_zero
  have hinj : Function.Injective (TopPair.singularHomologyδ R (pair S) k).hom := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨b, rfl⟩ := ((pair_exact_rel R (pair S) k) a).1 ha
    exact (congrArg _ (@Subsingleton.elim _ hX b 0)).trans (map_zero _)
  refine (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ ?_)
  exact (LinearMap.exact_iff.1 (pair_exact_δ R (pair S) k)).symm

/-- For a contractible `X` and `S ⊆ X`, `H_{k+1}(X, S; R) = 0` as soon as
`ker(H_k(S; R) → H_k(X; R)) = 0`. -/
theorem subsingleton_rel_succ [ContractibleSpace X] (k : ℕ) (h : Subsingleton (K R S k)) :
    Subsingleton (TopPair.singularHomology R (pair S) (k + 1)) :=
  (relEquivKer R S k).toEquiv.subsingleton

/-- If `H_0(S; R) → H_0(X; R)` is surjective, then `H_0(X, S; R) = 0`. -/
theorem subsingleton_rel_zero (h : Function.Surjective (toSpace R 0 S).hom) :
    Subsingleton (TopPair.singularHomology R (pair S) 0) := by
  refine ⟨fun a b => ?_⟩
  suffices ∀ c : TopPair.singularHomology R (pair S) 0, c = 0 by rw [this a, this b]
  intro c
  obtain ⟨x, rfl⟩ := pair_surjective_zero R (pair S) c
  obtain ⟨y, rfl⟩ := h x
  exact ((pair_exact_mid R (pair S) 0) _).2 ⟨y, rfl⟩

/-- For `S = ∅`, `H_0(X; R) → H_0(X, S; R)` is a linear equivalence. -/
def relZeroEquivOfEmpty (hS : S = ∅) :
    H R 0 X ≃ₗ[R] TopPair.singularHomology R (pair S) 0 := by
  have : IsEmpty S := by rw [hS]; infer_instance
  have h0 := subsingleton_of_isEmpty R (X := S) 0
  refine LinearEquiv.ofBijective
    (homologyMap (cokernel.π ((TopCat.singularChainComplex R).map (pair S).map)) 0).hom
    ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, pair_surjective_zero R (pair S)⟩
  obtain ⟨b, rfl⟩ := ((pair_exact_mid R (pair S) 0) a).1 ha
  exact (congrArg _ (@Subsingleton.elim _ h0 b 0)).trans (map_zero _)

end Pair

section Points

variable {X : Type u} [TopologicalSpace X]

/-- A point `x` of a subspace `T ⊆ X`, followed by `T ⊆ X`, is the point `x` of `X`, on
`H_k(-; R)`. -/
theorem point_toSpace {T : Set X} (x : T) (k : ℕ) :
    (FR R k).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x)) ≫ toSpace R k T =
      (FR R k).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x.1)) := by
  rw [← Functor.map_comp]
  rfl

/-- `point_toSpace`, applied to a class `c`. -/
theorem point_toSpace_apply {T : Set X} (x : T) (k : ℕ) (c : H R k PUnit.{u + 1}) :
    (toSpace R k T).hom
        (((FR R k).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x))).hom c) =
      ((FR R k).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x.1))).hom c :=
  congrArg (fun φ => ModuleCat.Hom.hom φ c) (point_toSpace R x k)

/-- `H_0` of a point is `R`, through the augmentation. -/
def pointEquiv : H R 0 PUnit.{u + 1} ≃ₗ[R] R :=
  (asIso (TopCat.singularHomology₀ε (TopCat.of PUnit.{u + 1}) (ModuleCat.of R R))).toLinearEquiv

end Points

end PuncturedEuclidean
