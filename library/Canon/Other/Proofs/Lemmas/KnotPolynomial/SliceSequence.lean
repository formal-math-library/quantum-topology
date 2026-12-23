import Canon.Other.Proofs.Lemmas.KnotPolynomial.NormPolynomial
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.CoefficientCharpoly
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.PairAnnihilator
import Mathlib.RingTheory.Localization.Submodule

/-!
# The sequence of the pair of a slice disc complement

For a path-connected space with a cocycle twist and a path-connected subset with a loop of value
one, on whose twisted homology `T - 1` is surjective: one palindromic polynomial `G` kills the
groups, so they are finite-dimensional over `ℚ`. If duality holds between pair and space with
coefficients in `ℚ[X]/G`, the long exact sequence has six terms and the polynomial of the first
homology of the subset is a norm.
-/

noncomputable section

open scoped LaurentPolynomial
open Polynomial Module Set

namespace Canon

/-- The characteristic polynomial, as a Laurent polynomial, of a scalar acting on a module. -/
def actCharpoly (R : Type*) [CommRing R] [Algebra ℚ R] (M : Type*) [AddCommGroup M] [Module R M]
    [Module ℚ M] [IsScalarTower ℚ R M] [Module.Finite ℚ M] (r : R) : ℚ[T;T⁻¹] :=
  toLaurent (Algebra.lsmul ℚ ℚ M r).charpoly

section

variable {R : Type*} [CommRing R] [Algebra ℚ R] {M N : Type*} [AddCommGroup M] [Module R M]
  [Module ℚ M] [IsScalarTower ℚ R M] [AddCommGroup N] [Module R N] [Module ℚ N]
  [IsScalarTower ℚ R N] [Module.Finite ℚ M] [Module.Finite ℚ N]

/-- Isomorphic modules give the same polynomial. -/
lemma actCharpoly_congr (e : M ≃ₗ[R] N) (r : R) : actCharpoly R M r = actCharpoly R N r := by
  rw [actCharpoly, actCharpoly, ← LinearEquiv.charpoly_conj (e.restrictScalars ℚ)]
  congr 2
  refine LinearMap.ext fun y ↦ ?_
  show e (r • e.symm y) = r • y
  rw [map_smul, e.apply_symm_apply]

/-- The polynomial is not zero. -/
lemma actCharpoly_ne_zero (r : R) : actCharpoly R M r ≠ 0 :=
  toLaurent_ne_zero.2 (LinearMap.charpoly_monic _).ne_zero

/-- A trivial module gives `1`. -/
lemma actCharpoly_subsingleton [Subsingleton M] (r : R) : actCharpoly R M r = 1 := by
  rw [actCharpoly, charpoly_eq_one_of_subsingleton, map_one]

end

/-- The value at `1` of a polynomial as a Laurent polynomial. -/
lemma evalOne_toLaurent (p : ℚ[X]) : evalOne (toLaurent p) = p.eval 1 := by
  rw [evalOne, LaurentPolynomial.eval₂_toLaurent, Units.val_one]
  rfl

/-- The kernel of multiplication by `g` on a module killed by it is everything. -/
def torsionByEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {g : R}
    (h : ∀ m : M, g • m = 0) : Submodule.torsionBy R M g ≃ₗ[R] M :=
  (LinearEquiv.ofEq _ ⊤ (eq_top_iff.2 fun m _ ↦ (Submodule.mem_torsionBy_iff g m).2 (h m))).trans
    Submodule.topEquiv

namespace EdgeTwist

/-- The additive group of twisted homology, found at once. -/
local instance (priority := 10000) addCommGroupPairHomology {X R : Type} [TopologicalSpace X]
    [CommRing R] (θ : EdgeTwist X R) (A B : Set X) (k : ℕ) :
    AddCommGroup (θ.PairHomology A B k) :=
  Submodule.Quotient.addCommGroup _

/-- The module structure of twisted homology, found at once. -/
local instance (priority := 10000) modulePairHomology {X R : Type} [TopologicalSpace X]
    [CommRing R] (θ : EdgeTwist X R) (A B : Set X) (k : ℕ) :
    Module R (θ.PairHomology A B k) :=
  Submodule.Quotient.module _

variable {X : Type} [TopologicalSpace X] {φ : SingularSimplex X 1 → ℤ}
  (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0) {A B C : Set X} {G : ℚ[X]} {k : ℕ}

omit hφ in
/-- Reading Laurent polynomials in `ℚ[X]/G` respects the rationals. -/
lemma ofLaurent_algebraMap (h0 : G.coeff 0 ≠ 0) (c : ℚ) :
    LaurentQuotient.ofLaurent h0 (algebraMap ℚ ℚ[T;T⁻¹] c) = algebraMap ℚ (AdjoinRoot G) c :=
  LaurentPolynomial.eval₂_C _ _ _

/-- With `G` killing the degree `k + 1`, the polynomial over `ℚ[X]/G` in that degree is the
product of those of the degree and of the classes of degree `k` killed by `G`. -/
theorem exists_actCharpoly_mapRing (hG : G.Monic) (h0 : G.coeff 0 ≠ 0) (hBC : B ⊆ C)
    [Module.Finite ℚ ((laurentTwist hφ).PairHomology C B (k + 1))]
    [Module.Finite ℚ (Submodule.torsionBy ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology C B k)
      (toLaurent G))]
    (hkill : ∀ z : (laurentTwist hφ).PairHomology C B (k + 1), toLaurent G • z = 0) :
    ∃ _ : Module.Finite ℚ
        (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).PairHomology C B (k + 1)),
      actCharpoly (AdjoinRoot G)
          (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).PairHomology C B (k + 1))
          (LaurentQuotient.ofLaurent h0 (LaurentPolynomial.T 1)) =
        actCharpoly ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology C B (k + 1)) (LaurentPolynomial.T 1) *
          actCharpoly ℚ[T;T⁻¹] (Submodule.torsionBy ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology C B k)
            (toLaurent G)) (LaurentPolynomial.T 1) := by
  obtain ⟨h, hchar⟩ := (laurentTwist hφ).finite_and_charpoly_changeRing (F := ℚ)
    (LaurentQuotient.ofLaurent_surjective h0) (LaurentQuotient.ker_ofLaurent h0)
    (toLaurent_ne_zero.2 hG.ne_zero) (ofLaurent_algebraMap h0) hBC (LaurentPolynomial.T 1) hkill
  exact ⟨h, by rw [actCharpoly, hchar, map_mul]; rfl⟩

/-- A vanishing group over `ℚ[X]/G` forces the classes killed by `G` one degree below to vanish. -/
theorem eq_zero_of_subsingleton_mapRing (hG : G.Monic) (h0 : G.coeff 0 ≠ 0) (hBC : B ⊆ C)
    (h : Subsingleton
      (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).PairHomology C B (k + 1)))
    {z : (laurentTwist hφ).PairHomology C B k} (hz : toLaurent G • z = 0) : z = 0 := by
  obtain ⟨-, δ, -, -, hδ⟩ := (laurentTwist hφ).exists_coefficient_connecting
    (LaurentQuotient.ofLaurent_surjective h0) (LaurentQuotient.ker_ofLaurent h0)
    (toLaurent_ne_zero.2 hG.ne_zero) hBC k
  obtain ⟨y, rfl⟩ := (hδ z).1 hz
  rw [Subsingleton.elim y 0, map_zero]

/-- Some palindromic polynomial with no zero at `0` or `1` kills the homology of the space in
degrees `1, 2, 3` and of the subset and the pair in degrees `1, 2`. -/
theorem exists_slicePair_annihilator [PathConnectedSpace X] (hA : IsPathConnected A) {x₀ : X}
    {γ : SingularSimplex X 1} (hγ : Set.range γ ⊆ A) (hs : γ (simplexVertex 0) = x₀)
    (ht : γ (simplexVertex 1) = x₀) (hφγ : φ γ = 1)
    (hfinW : ∀ i, Module.Finite ℚ[T;T⁻¹] ((laurentTwist hφ).Homology (univ : Set X) i))
    (hfinA : ∀ i, Module.Finite ℚ[T;T⁻¹] ((laurentTwist hφ).Homology A i))
    (hW : ∀ i ∈ ({1, 2, 3} : Finset ℕ), Function.Surjective
      fun z : (laurentTwist hφ).Homology (univ : Set X) i ↦
        (LaurentPolynomial.T 1 - 1 : ℚ[T;T⁻¹]) • z)
    (hA12 : ∀ i ∈ ({1, 2} : Finset ℕ), Function.Surjective
      fun z : (laurentTwist hφ).Homology A i ↦ (LaurentPolynomial.T 1 - 1 : ℚ[T;T⁻¹]) • z) :
    ∃ G : ℚ[X], G.Monic ∧ G.reverse = G ∧ G.coeff 0 ≠ 0 ∧ G.eval 1 ≠ 0 ∧
      (∀ i ∈ ({1, 2, 3} : Finset ℕ), ∀ z : (laurentTwist hφ).PairHomology univ ∅ i,
        toLaurent G • z = 0) ∧
      (∀ i ∈ ({1, 2} : Finset ℕ), ∀ z : (laurentTwist hφ).PairHomology A ∅ i,
        toLaurent G • z = 0) ∧
      ∀ i ∈ ({1, 2} : Finset ℕ), ∀ z : (laurentTwist hφ).PairHomology univ A i,
        toLaurent G • z = 0 := by
  set θ := laurentTwist hφ with hθ
  set t : ℚ[T;T⁻¹] := LaurentPolynomial.T 1 with ht'
  have : IsNoetherianRing ℚ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : ℚ[X])) _ inferInstance
  -- the groups: finitely generated, with `T - 1` surjective
  have hW' : ∀ i ∈ ({1, 2, 3} : Finset ℕ), Function.Surjective
      fun z : θ.PairHomology univ ∅ i ↦ (t - 1) • z := fun i hi y ↦ by
    obtain ⟨z, hz⟩ := hW i hi ((θ.homologyEquivEmpty univ i).symm y)
    exact ⟨θ.homologyEquivEmpty univ i z, (θ.homologyEquivEmpty univ i).symm.injective
      (by simpa using hz)⟩
  have hA' : ∀ i ∈ ({1, 2} : Finset ℕ), Function.Surjective
      fun z : θ.PairHomology A ∅ i ↦ (t - 1) • z := fun i hi y ↦ by
    obtain ⟨z, hz⟩ := hA12 i hi ((θ.homologyEquivEmpty A i).symm y)
    exact ⟨θ.homologyEquivEmpty A i z, (θ.homologyEquivEmpty A i).symm.injective
      (by simpa using hz)⟩
  have hfP := θ.finite_pairHomology (subset_univ A) hfinW hfinA
  have hfW : ∀ i, Module.Finite ℚ[T;T⁻¹] (θ.PairHomology univ ∅ i) := fun i ↦
    have := hfinW i; Module.Finite.equiv (θ.homologyEquivEmpty univ i)
  have hfA : ∀ i, Module.Finite ℚ[T;T⁻¹] (θ.PairHomology A ∅ i) := fun i ↦
    have := hfinA i; Module.Finite.equiv (θ.homologyEquivEmpty A i)
  have hP1 : Function.Surjective fun z : θ.PairHomology univ A 1 ↦ (t - 1) • z :=
    surjective_T_sub_one_smul_pair_one hφ hA hγ hs ht hφγ (hW 1 (by simp))
  have hP2 : Function.Surjective fun z : θ.PairHomology univ A 2 ↦ (t - 1) • z :=
    have := hfinW 1
    surjective_T_sub_one_smul_pair hφ (hW 2 (by simp)) (hA12 1 (by simp)) (hW 1 (by simp))
  -- one palindromic polynomial kills them
  have hsurjprod : Function.Surjective fun z : (θ.PairHomology univ ∅ 1 × θ.PairHomology univ ∅ 2 ×
      θ.PairHomology univ ∅ 3) × (θ.PairHomology A ∅ 1 × θ.PairHomology A ∅ 2) ×
      (θ.PairHomology univ A 1 × θ.PairHomology univ A 2) ↦ (t - 1) • z :=
    (((hW' 1 (by simp)).prodMap ((hW' 2 (by simp)).prodMap (hW' 3 (by simp)))).prodMap
      (((hA' 1 (by simp)).prodMap (hA' 2 (by simp))).prodMap (hP1.prodMap hP2)))
  have := hfW 1; have := hfW 2; have := hfW 3; have := hfA 1; have := hfA 2
  have := hfP 1; have := hfP 2
  obtain ⟨G, hG, hrev, h0, hG1, hkill⟩ :=
    LaurentTorsion.exists_palindromic_smul_eq_zero hsurjprod
  have kW1 : ∀ z : θ.PairHomology univ ∅ 1, toLaurent G • z = 0 := fun z ↦ by
    simpa using congrArg (fun p ↦ p.1.1) (hkill ((z, 0, 0), (0, 0), 0, 0))
  have kW2 : ∀ z : θ.PairHomology univ ∅ 2, toLaurent G • z = 0 := fun z ↦ by
    simpa using congrArg (fun p ↦ p.1.2.1) (hkill ((0, z, 0), (0, 0), 0, 0))
  have kW3 : ∀ z : θ.PairHomology univ ∅ 3, toLaurent G • z = 0 := fun z ↦ by
    simpa using congrArg (fun p ↦ p.1.2.2) (hkill ((0, 0, z), (0, 0), 0, 0))
  have kA1 : ∀ z : θ.PairHomology A ∅ 1, toLaurent G • z = 0 := fun z ↦ by
    simpa using congrArg (fun p ↦ p.2.1.1) (hkill ((0, 0, 0), (z, 0), 0, 0))
  have kA2 : ∀ z : θ.PairHomology A ∅ 2, toLaurent G • z = 0 := fun z ↦ by
    simpa using congrArg (fun p ↦ p.2.1.2) (hkill ((0, 0, 0), (0, z), 0, 0))
  have kP1 : ∀ z : θ.PairHomology univ A 1, toLaurent G • z = 0 := fun z ↦ by
    simpa using congrArg (fun p ↦ p.2.2.1) (hkill ((0, 0, 0), (0, 0), z, 0))
  have kP2 : ∀ z : θ.PairHomology univ A 2, toLaurent G • z = 0 := fun z ↦ by
    simpa using congrArg (fun p ↦ p.2.2.2) (hkill ((0, 0, 0), (0, 0), 0, z))
  clear hkill hsurjprod
  refine ⟨G, hG, hrev, h0, hG1, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · exact kW1
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact kW2
    · rw [Finset.mem_singleton] at hi; subst hi; exact kW3
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · exact kA1
    · rw [Finset.mem_singleton] at hi; subst hi; exact kA2
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · exact kP1
    · rw [Finset.mem_singleton] at hi; subst hi; exact kP2

omit hφ in
/-- The polynomials along the six-term sequence of the pair, when the subset has no homology in
degree two and maps injectively in degree zero. -/
theorem actCharpoly_pair_exact (θ : EdgeTwist X ℚ[T;T⁻¹])
    [Module.Finite ℚ (θ.PairHomology univ ∅ 1)] [Module.Finite ℚ (θ.PairHomology univ ∅ 2)]
    [Module.Finite ℚ (θ.PairHomology A ∅ 1)] [Module.Finite ℚ (θ.PairHomology univ A 1)]
    [Module.Finite ℚ (θ.PairHomology univ A 2)]
    (hN2 : ∀ z : θ.PairHomology A ∅ 2, z = 0)
    (hinj₀ : Function.Injective (relInclusion (d := θ.boundary)
      (S := twistedWithin ℚ[T;T⁻¹] (∅ : Set X)) (T := twistedWithin ℚ[T;T⁻¹] A)
      (T₂ := twistedWithin ℚ[T;T⁻¹] (univ : Set X)) (fun _ ↦ twistedWithin_mono (subset_univ A))
      (fun _ ↦ le_rfl) 0)) (t : ℚ[T;T⁻¹]) :
    actCharpoly ℚ[T;T⁻¹] (θ.PairHomology univ ∅ 2) t *
        actCharpoly ℚ[T;T⁻¹] (θ.PairHomology A ∅ 1) t *
        actCharpoly ℚ[T;T⁻¹] (θ.PairHomology univ A 1) t =
      actCharpoly ℚ[T;T⁻¹] (θ.PairHomology univ A 2) t *
        actCharpoly ℚ[T;T⁻¹] (θ.PairHomology univ ∅ 1) t := by
  have hd := fun m z ↦ θ.boundary_boundary (n := m) z
  have hS : ∀ m, twistedWithin ℚ[T;T⁻¹] (∅ : Set X) m ≤ twistedWithin ℚ[T;T⁻¹] A m :=
    fun _ ↦ twistedWithin_mono (empty_subset A)
  have hT : ∀ m, twistedWithin ℚ[T;T⁻¹] A m ≤ twistedWithin ℚ[T;T⁻¹] (univ : Set X) m :=
    fun _ ↦ twistedWithin_mono (subset_univ A)
  let f : θ.PairHomology univ ∅ 2 →ₗ[ℚ] θ.PairHomology univ A 2 :=
    (relInclusion (d := θ.boundary) (fun _ ↦ le_rfl) hS 2).restrictScalars ℚ
  let g : θ.PairHomology univ A 2 →ₗ[ℚ] θ.PairHomology A ∅ 1 :=
    (relConnecting hd _ _ _ 1).restrictScalars ℚ
  let u : θ.PairHomology A ∅ 1 →ₗ[ℚ] θ.PairHomology univ ∅ 1 :=
    (relInclusion (d := θ.boundary) hT (fun _ ↦ le_rfl) 1).restrictScalars ℚ
  let v : θ.PairHomology univ ∅ 1 →ₗ[ℚ] θ.PairHomology univ A 1 :=
    (relInclusion (d := θ.boundary) (fun _ ↦ le_rfl) hS 1).restrictScalars ℚ
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z hz ↦ by
    obtain ⟨w, rfl⟩ := (exact_inclusion_projection hd hS hT 2 z).1 hz
    rw [hN2 w, map_zero]
  have hsurj : Function.Surjective v := fun y ↦
    (exact_projection_connecting hd hS hT 0 y).1 <| hinj₀ <|
      ((exact_connecting_inclusion hd hS hT 0).apply_apply_eq_zero y).trans (map_zero _).symm
  have hf : ∀ z, f (Algebra.lsmul ℚ ℚ (θ.PairHomology univ ∅ 2) t z) =
      Algebra.lsmul ℚ ℚ (θ.PairHomology univ A 2) t (f z) := fun z ↦
    map_smul (relInclusion (d := θ.boundary) (fun _ ↦ le_rfl) hS 2) t z
  have hg : ∀ z, g (Algebra.lsmul ℚ ℚ (θ.PairHomology univ A 2) t z) =
      Algebra.lsmul ℚ ℚ (θ.PairHomology A ∅ 1) t (g z) := fun z ↦
    map_smul (relConnecting hd _ _ _ 1) t z
  have hu : ∀ z, u (Algebra.lsmul ℚ ℚ (θ.PairHomology A ∅ 1) t z) =
      Algebra.lsmul ℚ ℚ (θ.PairHomology univ ∅ 1) t (u z) := fun z ↦
    map_smul (relInclusion (d := θ.boundary) hT (fun _ ↦ le_rfl) 1) t z
  have hv : ∀ z, v (Algebra.lsmul ℚ ℚ (θ.PairHomology univ ∅ 1) t z) =
      Algebra.lsmul ℚ ℚ (θ.PairHomology univ A 1) t (v z) := fun z ↦
    map_smul (relInclusion (d := θ.boundary) (fun _ ↦ le_rfl) hS 1) t z
  have hexact := charpoly_mul_of_exact hf hg hu hv hinj
    (exact_projection_connecting hd hS hT 1) (exact_connecting_inclusion hd hS hT 1)
    (exact_inclusion_projection hd hS hT 1) hsurj
  simp only [actCharpoly, ← map_mul]
  exact congrArg _ hexact

/-- The subset maps injectively to the space in degree zero, as pairs with the empty set. -/
theorem injective_pairInclusion_zero (hA : IsPathConnected A) {x₀ : X}
    {γ : SingularSimplex X 1} (hγ : Set.range γ ⊆ A) (hs : γ (simplexVertex 0) = x₀)
    (ht : γ (simplexVertex 1) = x₀) (hφγ : φ γ = 1) :
    Function.Injective (relInclusion (d := (laurentTwist hφ).boundary)
      (S := twistedWithin ℚ[T;T⁻¹] (∅ : Set X)) (T := twistedWithin ℚ[T;T⁻¹] A)
      (T₂ := twistedWithin ℚ[T;T⁻¹] (univ : Set X)) (fun _ ↦ twistedWithin_mono (subset_univ A))
      (fun _ ↦ le_rfl) 0) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  obtain ⟨w, rfl⟩ := ((laurentTwist hφ).homologyEquivEmpty A 0).surjective w
  rw [LinearEquiv.map_eq_zero_iff]
  refine injective_relInclusion_zero hφ hA hγ hs ht hφγ ?_
  rw [map_zero]
  refine ((laurentTwist hφ).homologyEquivEmpty univ 0).injective ?_
  rw [map_zero, ← hw]
  obtain ⟨c, rfl⟩ := relClass_surjective w
  rfl

/-- Duality in degrees one and three, when the space has nothing in degree three. -/
theorem associated_pair_one (hG : G.Monic) (h0 : G.coeff 0 ≠ 0)
    [Module.Finite ℚ ((laurentTwist hφ).PairHomology univ A 1)]
    [Module.Finite ℚ ((laurentTwist hφ).PairHomology univ ∅ 2)]
    [Subsingleton ((laurentTwist hφ).PairHomology univ A 0)]
    [Subsingleton ((laurentTwist hφ).PairHomology univ ∅ (2 + 1))]
    (kP1 : ∀ z : (laurentTwist hφ).PairHomology univ A 1, toLaurent G • z = 0)
    (kW2 : ∀ z : (laurentTwist hφ).PairHomology univ ∅ 2, toLaurent G • z = 0)
    (hdual : ∀ [Module.Finite ℚ (((laurentTwist hφ).mapRing
          (LaurentQuotient.ofLaurent h0)).PairHomology univ A 1)]
        [Module.Finite ℚ (((laurentTwist hφ).mapRing
          (LaurentQuotient.ofLaurent h0)).Homology (univ : Set X) 3)],
      Associated
        (actCharpoly (AdjoinRoot G)
          (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).PairHomology univ A 1)
          (LaurentQuotient.ofLaurent h0 (LaurentPolynomial.T 1)))
        (LaurentPolynomial.invert (actCharpoly (AdjoinRoot G)
          (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).Homology (univ : Set X) 3)
          (LaurentQuotient.ofLaurent h0 (LaurentPolynomial.T 1))))) :
    Associated
      (actCharpoly ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology univ A 1) (LaurentPolynomial.T 1))
      (LaurentPolynomial.invert (actCharpoly ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology univ ∅ 2)
        (LaurentPolynomial.T 1))) := by
  have : Module.Finite ℚ (Submodule.torsionBy ℚ[T;T⁻¹]
      ((laurentTwist hφ).PairHomology univ A 0) (toLaurent G)) := Module.Finite.of_finite
  have := Module.Finite.equiv ((torsionByEquiv kW2).restrictScalars ℚ).symm
  have : Module.Finite ℚ ((laurentTwist hφ).PairHomology univ ∅ (2 + 1)) := Module.Finite.of_finite
  obtain ⟨fp, ep⟩ := exists_actCharpoly_mapRing hφ hG h0 (subset_univ A) (k := 0) kP1
  obtain ⟨fw, ew⟩ := exists_actCharpoly_mapRing hφ hG h0 (empty_subset univ) (k := 2)
    (fun z ↦ Subsingleton.elim _ _)
  let E := ((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).homologyEquivEmpty univ 3
  have := Module.Finite.equiv (E.restrictScalars ℚ).symm
  have d := @hdual _ _
  rw [actCharpoly_congr E, ep, ew,
    actCharpoly_subsingleton (M := Submodule.torsionBy ℚ[T;T⁻¹]
      ((laurentTwist hφ).PairHomology univ A 0) (toLaurent G)), mul_one,
    actCharpoly_subsingleton (M := (laurentTwist hφ).PairHomology univ ∅ (2 + 1)), one_mul,
    actCharpoly_congr (torsionByEquiv kW2)] at d
  exact d

/-- Duality in degree two. -/
theorem associated_pair_two (hG : G.Monic) (h0 : G.coeff 0 ≠ 0)
    [Module.Finite ℚ ((laurentTwist hφ).PairHomology univ A 1)]
    [Module.Finite ℚ ((laurentTwist hφ).PairHomology univ A 2)]
    [Module.Finite ℚ ((laurentTwist hφ).PairHomology univ ∅ 1)]
    [Module.Finite ℚ ((laurentTwist hφ).PairHomology univ ∅ 2)]
    (kP1 : ∀ z : (laurentTwist hφ).PairHomology univ A 1, toLaurent G • z = 0)
    (kP2 : ∀ z : (laurentTwist hφ).PairHomology univ A 2, toLaurent G • z = 0)
    (kW1 : ∀ z : (laurentTwist hφ).PairHomology univ ∅ 1, toLaurent G • z = 0)
    (kW2 : ∀ z : (laurentTwist hφ).PairHomology univ ∅ 2, toLaurent G • z = 0)
    (hdual : ∀ [Module.Finite ℚ (((laurentTwist hφ).mapRing
          (LaurentQuotient.ofLaurent h0)).PairHomology univ A 2)]
        [Module.Finite ℚ (((laurentTwist hφ).mapRing
          (LaurentQuotient.ofLaurent h0)).Homology (univ : Set X) 2)],
      Associated
        (actCharpoly (AdjoinRoot G)
          (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).PairHomology univ A 2)
          (LaurentQuotient.ofLaurent h0 (LaurentPolynomial.T 1)))
        (LaurentPolynomial.invert (actCharpoly (AdjoinRoot G)
          (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).Homology (univ : Set X) 2)
          (LaurentQuotient.ofLaurent h0 (LaurentPolynomial.T 1))))) :
    Associated
      (actCharpoly ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology univ A 2) (LaurentPolynomial.T 1) *
        actCharpoly ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology univ A 1) (LaurentPolynomial.T 1))
      (LaurentPolynomial.invert
        (actCharpoly ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology univ ∅ 2) (LaurentPolynomial.T 1) *
          actCharpoly ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology univ ∅ 1)
            (LaurentPolynomial.T 1))) := by
  have := Module.Finite.equiv ((torsionByEquiv kP1).restrictScalars ℚ).symm
  have := Module.Finite.equiv ((torsionByEquiv kW1).restrictScalars ℚ).symm
  obtain ⟨fp, ep⟩ := exists_actCharpoly_mapRing hφ hG h0 (subset_univ A) (k := 1) kP2
  obtain ⟨fw, ew⟩ := exists_actCharpoly_mapRing hφ hG h0 (empty_subset univ) (k := 1) kW2
  let E := ((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).homologyEquivEmpty univ 2
  have := Module.Finite.equiv (E.restrictScalars ℚ).symm
  have d := @hdual _ _
  rw [actCharpoly_congr E, ep, ew, actCharpoly_congr (torsionByEquiv kP1),
    actCharpoly_congr (torsionByEquiv kW1)] at d
  exact d

/-- The norm relation from the sequence of the pair and duality over `ℚ[X]/G`.

The hypothesis `hdual` says that the pair in degree `j` and the space in degree `i`, with
`i + j = 4`, have mutually inverted polynomials over `ℚ[X]/G`; `hdual₀` that the space has no
homology in degree four when the pair has none in degree zero. -/
theorem exists_eq_norm_of_slicePair [PathConnectedSpace X] (hA : IsPathConnected A) {x₀ : X}
    {γ : SingularSimplex X 1} (hγ : Set.range γ ⊆ A) (hs : γ (simplexVertex 0) = x₀)
    (ht : γ (simplexVertex 1) = x₀) (hφγ : φ γ = 1)
    (hfinW : ∀ i, Module.Finite ℚ[T;T⁻¹] ((laurentTwist hφ).Homology (univ : Set X) i))
    (hfinA : ∀ i, Module.Finite ℚ[T;T⁻¹] ((laurentTwist hφ).Homology A i))
    (hW : ∀ i ∈ ({1, 2, 3} : Finset ℕ), Function.Surjective
      fun z : (laurentTwist hφ).Homology (univ : Set X) i ↦
        (LaurentPolynomial.T 1 - 1 : ℚ[T;T⁻¹]) • z)
    (hA12 : ∀ i ∈ ({1, 2} : Finset ℕ), Function.Surjective
      fun z : (laurentTwist hφ).Homology A i ↦ (LaurentPolynomial.T 1 - 1 : ℚ[T;T⁻¹]) • z)
    (hdual : ∀ (G : ℚ[X]) (h0 : G.coeff 0 ≠ 0), G.Monic → G.reverse = G → G.eval 1 ≠ 0 →
      ∀ i j, i + j = 4 → 0 < j →
      ∀ [Module.Finite ℚ (((laurentTwist hφ).mapRing
          (LaurentQuotient.ofLaurent h0)).PairHomology univ A j)]
        [Module.Finite ℚ (((laurentTwist hφ).mapRing
          (LaurentQuotient.ofLaurent h0)).Homology (univ : Set X) i)],
      Associated
        (actCharpoly (AdjoinRoot G)
          (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).PairHomology univ A j)
          (LaurentQuotient.ofLaurent h0 (LaurentPolynomial.T 1)))
        (LaurentPolynomial.invert (actCharpoly (AdjoinRoot G)
          (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).Homology (univ : Set X) i)
          (LaurentQuotient.ofLaurent h0 (LaurentPolynomial.T 1)))))
    (hdual₀ : ∀ (G : ℚ[X]) (h0 : G.coeff 0 ≠ 0), G.Monic → G.reverse = G → G.eval 1 ≠ 0 →
      Subsingleton (((laurentTwist hφ).mapRing
        (LaurentQuotient.ofLaurent h0)).PairHomology univ A 0) →
      Subsingleton (((laurentTwist hφ).mapRing
        (LaurentQuotient.ofLaurent h0)).Homology (univ : Set X) 4))
    (hA3 : ∀ (G : ℚ[X]) (h0 : G.coeff 0 ≠ 0), G.Monic → G.reverse = G → G.eval 1 ≠ 0 →
      Subsingleton (((laurentTwist hφ).mapRing (LaurentQuotient.ofLaurent h0)).Homology A 3))
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsUnit (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ))
    (hc : ∀ [Module.Finite ℚ ((laurentTwist hφ).PairHomology A ∅ 1)],
      Associated (laurentIntToRat Δ)
        (actCharpoly ℚ[T;T⁻¹] ((laurentTwist hφ).PairHomology A ∅ 1) (LaurentPolynomial.T 1))) :
    ∃ (ε : ℤˣ) (k : ℤ) (f : ℤ[T;T⁻¹]),
      IsUnit (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) f) ∧
        Δ = LaurentPolynomial.C (ε : ℤ) * LaurentPolynomial.T k *
          (f * LaurentPolynomial.invert f) := by
  set θ := laurentTwist hφ with hθ
  set t : ℚ[T;T⁻¹] := LaurentPolynomial.T 1 with ht'
  have hd := fun m z ↦ θ.boundary_boundary (n := m) z
  obtain ⟨G, hG, hrev, h0, hG1, kW, kA, kP⟩ :=
    exists_slicePair_annihilator hφ hA hγ hs ht hφγ hfinW hfinA hW hA12
  have kW1 := kW 1 (by simp); have kW2 := kW 2 (by simp); have kW3 := kW 3 (by simp)
  have kA1 := kA 1 (by simp); have kA2 := kA 2 (by simp)
  have kP1 := kP 1 (by simp); have kP2 := kP 2 (by simp)
  have : IsNoetherianRing ℚ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : ℚ[X])) _ inferInstance
  have hfP := θ.finite_pairHomology (subset_univ A) hfinW hfinA
  have fP1 := @LaurentTorsion.finite_rat _ _ _ _ _ (hfP 1) _ hG h0 kP1
  have fP2 := @LaurentTorsion.finite_rat _ _ _ _ _ (hfP 2) _ hG h0 kP2
  have fW1 := @LaurentTorsion.finite_rat _ _ _ _ _
    (@Module.Finite.equiv _ _ _ _ _ _ _ _ (hfinW 1) (θ.homologyEquivEmpty univ 1)) _ hG h0 kW1
  have fW2 := @LaurentTorsion.finite_rat _ _ _ _ _
    (@Module.Finite.equiv _ _ _ _ _ _ _ _ (hfinW 2) (θ.homologyEquivEmpty univ 2)) _ hG h0 kW2
  have fA1 := @LaurentTorsion.finite_rat _ _ _ _ _
    (@Module.Finite.equiv _ _ _ _ _ _ _ _ (hfinA 1) (θ.homologyEquivEmpty A 1)) _ hG h0 kA1
  -- degree zero
  have hP0 : Subsingleton (θ.PairHomology univ A 0) := subsingleton_pairHomology_zero hφ hA
  -- nothing in the top degrees
  have hN2 : ∀ z : θ.PairHomology A ∅ 2, z = 0 := fun z ↦
    eq_zero_of_subsingleton_mapRing hφ hG h0 (empty_subset A)
      ((homologyEquivEmpty _ A 3).symm.toEquiv.subsingleton_congr.2 (hA3 G h0 hG hrev hG1))
      (kA2 z)
  have hPG0 : Subsingleton ((θ.mapRing (LaurentQuotient.ofLaurent h0)).PairHomology univ A 0) :=
    (θ.changeRing_surjective_zero (A := univ) (B := A)
      (LaurentQuotient.ofLaurent_surjective h0)).subsingleton
  have hT3 : ∀ z : θ.PairHomology univ ∅ 3, z = 0 := fun z ↦
    eq_zero_of_subsingleton_mapRing hφ hG h0 (empty_subset univ)
      ((homologyEquivEmpty _ univ 4).symm.toEquiv.subsingleton_congr.2
        (hdual₀ G h0 hG hrev hG1 hPG0)) (kW3 z)
  have : Subsingleton (θ.PairHomology univ ∅ (2 + 1)) := ⟨fun a b ↦ (hT3 a).trans (hT3 b).symm⟩
  exact NormPolynomial.exists_eq_norm_of_exact hΔ
    (actCharpoly_ne_zero (M := θ.PairHomology univ ∅ 1) t)
    (actCharpoly_ne_zero (M := θ.PairHomology univ ∅ 2) t) hc
    (associated_pair_one hφ hG h0 kP1 kW2 (hdual G h0 hG hrev hG1 3 1 rfl Nat.one_pos))
    (associated_pair_two hφ hG h0 kP1 kP2 kW1 kW2 (hdual G h0 hG hrev hG1 2 2 rfl Nat.two_pos))
    (actCharpoly_pair_exact θ hN2 (injective_pairInclusion_zero hφ hA hγ hs ht hφγ) t)

end EdgeTwist

end Canon

end
