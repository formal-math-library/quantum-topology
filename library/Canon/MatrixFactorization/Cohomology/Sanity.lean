import Canon.MatrixFactorization.Cohomology
import Canon.MatrixFactorization.CohomologyFunctor
import Canon.MatrixFactorization.Operations
import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Tensor
import Canon.MatrixFactorization.Basic.Sanity
import Canon.Lemmas.MatrixFactorization.Computations

/-!
# Tests for the cohomology of graded factorizations

The cohomology of a factorization whose differential has no constant terms has the basis elements
for a basis, each in its parity and degree: the graded vector space with basis `1, X, …, Xⁿ⁻¹` in
odd parity and degrees `1 - n, 3 - n, …, n - 1` is the example. A contractible factorization has
no cohomology, homotopy equivalent factorizations have isomorphic cohomology, and multiplication
by a variable induces the zero map. Over `ℚ[x]`, the factorization with maps `1` and `xⁿ⁺¹` has a
unit entry and no cohomology, as has every rank one factorization `{1, b}`, and the one with
maps `x` and `xⁿ` has cohomology of total dimension two. On tensor products of factorizations
with zero differential the graded dimension is multiplicative.
-/

namespace MatrixFactorization

section

open CategoryTheory

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- Property. When no matrix entry of the differential has a constant term, the cohomology in a
given parity and degree has for dimension the number of basis elements of that parity and
degree. -/
theorem GradedFactorization.finrank_cohomology_of_constantCoeff_eq_zero
    (M : GradedFactorization ι n w) [Finite M.Gen]
    (h : ∀ g h, MvPolynomial.constantCoeff (M.basis.repr (M.d (M.basis g)) h) = 0) (ε : ZMod 2)
    (j : ℤ) :
    Module.finrank ℚ (M.cohomology ε j) = Nat.card {g // M.parity g = ε ∧ M.deg g = j} :=
  M.finrank_cohomology_of_dBar_eq_zero (M.dBar_eq_zero h) ε j

/-- Property. When no two basis elements of opposite parities have degrees that differ by
`n + 1`, the differential has no constant terms for degree reasons, and the cohomology in a given
parity and degree has for dimension the number of basis elements of that parity and degree. -/
theorem GradedFactorization.finrank_cohomology_of_deg_ne (M : GradedFactorization ι n w)
    [Finite M.Gen] (h : ∀ g h, M.parity h = M.parity g + 1 → M.deg h ≠ M.deg g + (n + 1))
    (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ (M.cohomology ε j) = Nat.card {g // M.parity g = ε ∧ M.deg g = j} := by
  refine M.finrank_cohomology_of_constantCoeff_eq_zero (fun g g' => ?_) ε j
  by_cases hp : M.parity g' = M.parity g + 1
  · refine constantCoeff_eq_zero_of_hasDegree (M.d_graded g g').2 ?_
    have := h g g' hp
    intro e
    exact this (by linarith)
  · rw [(M.d_graded g g').1 hp, map_zero]

/-- Value. The cohomology of a factorization with zero differential, in a given parity and
degree, has the dimension given by the number of basis elements of that parity and degree. -/
theorem finrank_cohomology_zeroDifferential (ι : Type) (n : ℕ) (G : Type) [Finite G]
    (p : G → ZMod 2) (d : G → ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((GradedFactorization.zeroDifferential ι n G p d).cohomology ε j)
      = Nat.card {g // p g = ε ∧ d g = j} := by
  have h0 : (GradedFactorization.zeroDifferential ι n G p d).dBar = 0 := by
    refine GradedFactorization.dBar_eq_zero _ ?_
    intro g h
    change G at g h
    show MvPolynomial.constantCoeff ((Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)).repr
      ((0 : (G →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (G →₀ MvPolynomial ι ℚ))
        (Finsupp.basisSingleOne g)) h) = 0
    rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply, map_zero]
  have hfin : Finite (GradedFactorization.zeroDifferential ι n G p d).Gen :=
    inferInstanceAs (Finite G)
  exact GradedFactorization.finrank_cohomology_of_dBar_eq_zero _ h0 ε j

/-- Example. The graded vector space with basis `1, X, …, Xⁿ⁻¹`, the element `Xⁱ` in odd parity
and degree `2 i + 1 - n`, as a factorization of `0` with zero differential: its odd cohomology is
of dimension `1` in each of the degrees `2 i + 1 - n` with `i < n`, and its even cohomology
vanishes. -/
theorem finrank_cohomology_zeroDifferential_fin (n : ℕ) :
    (∀ i : Fin n, Module.finrank ℚ ((GradedFactorization.zeroDifferential Empty n (Fin n)
        (fun _ => 1) (fun i => 2 * (i : ℤ) + 1 - n)).cohomology 1 (2 * (i : ℤ) + 1 - n)) = 1)
      ∧ ∀ j : ℤ, Module.finrank ℚ ((GradedFactorization.zeroDifferential Empty n (Fin n)
        (fun _ => 1) (fun i => 2 * (i : ℤ) + 1 - n)).cohomology 0 j) = 0 := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [finrank_cohomology_zeroDifferential, Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨i, rfl, rfl⟩⟩⟩
    rintro ⟨a, -, ha⟩ ⟨b, -, hb⟩
    refine Subtype.ext (Fin.ext ?_)
    have ha' : 2 * ((a : ℕ) : ℤ) + 1 - n = 2 * ((i : ℕ) : ℤ) + 1 - n := ha
    have hb' : 2 * ((b : ℕ) : ℤ) + 1 - n = 2 * ((i : ℕ) : ℤ) + 1 - n := hb
    show (a : ℕ) = (b : ℕ)
    omega
  · rw [finrank_cohomology_zeroDifferential]
    have he : IsEmpty {g : Fin n // (1 : ZMod 2) = 0 ∧ 2 * (g : ℤ) + 1 - n = j} :=
      ⟨fun x => absurd x.2.1 (by decide)⟩
    exact Nat.card_of_isEmpty

/-- The potential of a nonzero graded factorization is homogeneous of the positive degree
`2 (n + 1)`, so that it has no constant term: the differential induced on `M / 𝔪M` squares to
zero. -/
theorem GradedFactorization.dBar_comp_dBar (M : GradedFactorization ι n w) :
    M.dBar ∘ₗ M.dBar = 0 := by
  rw [GradedFactorization.dBar, ← reduce_comp]
  refine Finsupp.lhom_ext fun g r => ?_
  have e : M.basis.repr ((M.d ∘ₗ M.d) (M.basis g)) = Finsupp.single g w := by
    rw [LinearMap.comp_apply, M.d_sq, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  have h := ((M.d_graded.comp M.d_graded) g g).2
  rw [e, Finsupp.single_eq_same] at h
  have hw : MvPolynomial.constantCoeff w = 0 :=
    constantCoeff_eq_zero_of_hasDegree h (by omega)
  rw [reduce, Finsupp.linearCombination_single, e, Finsupp.mapRange_single, hw,
    Finsupp.single_zero, smul_zero, LinearMap.zero_apply]

/-- Property. The differential induced on `M / 𝔪M` squares to zero, whatever the potential: the
image of an element of parity `ε + 1` and degree `j - (n + 1)` is a cocycle of parity `ε` and
degree `j`, and its class in the cohomology is zero. -/
theorem GradedFactorization.cohomologyClass_dBar (M : GradedFactorization ι n w) (ε : ZMod 2)
    (j : ℤ) (y : M.Gen →₀ ℚ) (hy : y ∈ M.homogeneousPart (ε + 1) (j - (n + 1))) :
    ∃ x : ↥(LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j),
      (x : M.Gen →₀ ℚ) = M.dBar y ∧ M.cohomologyClass ε j x = 0 := by
  have h1 : M.dBar y ∈ LinearMap.ker M.dBar :=
    LinearMap.mem_ker.mpr (LinearMap.congr_fun M.dBar_comp_dBar y)
  have h2 : M.dBar y ∈ M.homogeneousPart ε j := by
    have h := reduce_mem_supported M.d_graded (ε + 1) (j - (n + 1)) y hy
    have e1 : ε + 1 + 1 = ε := by
      rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
    have e2 : j - ((n : ℤ) + 1) + (n + 1) = j := by ring
    rw [e1, e2] at h
    exact h
  refine ⟨⟨M.dBar y, h1, h2⟩, rfl, ?_⟩
  rw [GradedFactorization.cohomologyClass_eq_zero_iff]
  exact ⟨y, rfl⟩

/-- Property. The cohomology vanishes in a parity and degree in which there is no basis
element. -/
theorem GradedFactorization.subsingleton_cohomology_of_forall_ne (M : GradedFactorization ι n w)
    (ε : ZMod 2) (j : ℤ) (h : ∀ g, ¬ (M.parity g = ε ∧ M.deg g = j)) :
    Subsingleton (M.cohomology ε j) := by
  have hz : ∀ z : ↥(LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j), z = 0 := by
    intro z
    have hz2 : (z : M.Gen →₀ ℚ) ∈ Finsupp.supported ℚ ℚ {g | M.parity g = ε ∧ M.deg g = j} :=
      z.2.2
    have he : {g | M.parity g = ε ∧ M.deg g = j} = (∅ : Set M.Gen) :=
      Set.eq_empty_of_forall_notMem h
    rw [he, Finsupp.supported_empty] at hz2
    exact Subtype.ext ((Submodule.mem_bot ℚ).mp hz2)
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := M.cohomologyClass_surjective ε j x
  obtain ⟨y, rfl⟩ := M.cohomologyClass_surjective ε j y
  rw [hz x, hz y]

/-- Property. A contractible factorization, one whose identity is homotopic to zero, has no
cohomology. -/
theorem GradedFactorization.subsingleton_cohomology_of_homotopic_id_zero
    (M : GradedFactorization ι n w) (h : GradedFactorization.Homotopic (𝟙 M) 0) (ε : ZMod 2)
    (j : ℤ) : Subsingleton (M.cohomology ε j) := by
  have e := GradedFactorization.cohomologyMap_eq_of_homotopic h ε j
  rw [GradedFactorization.cohomologyMap_id] at e
  have h0 : GradedFactorization.cohomologyMap (0 : M ⟶ M) ε j = 0 := by
    have h1 := GradedFactorization.cohomologyMap_add (0 : M ⟶ M) 0 ε j
    rw [add_zero] at h1
    exact left_eq_add.mp h1
  rw [h0] at e
  have hz : ∀ x : M.cohomology ε j, x = 0 := fun x => LinearMap.congr_fun e x
  exact ⟨fun x y => by rw [hz x, hz y]⟩

/-- Property. Factorizations that are isomorphic in the homotopy category have isomorphic
cohomology in every parity and degree. -/
theorem nonempty_cohomology_linearEquiv_of_iso {M N : hmfAll ι n w} (e : M ≅ N) (ε : ZMod 2)
    (j : ℤ) : Nonempty (M.as.cohomology ε j ≃ₗ[ℚ] N.as.cohomology ε j) :=
  ⟨((cohomologyFunctor ε j).mapIso e).toLinearEquiv⟩

/-- Property. Multiplication by a variable, a homomorphism from `M{2}` to `M`, induces the zero
map on cohomology. -/
theorem GradedFactorization.cohomologyMap_eq_zero_of_eq_X_smul (M : GradedFactorization ι n w)
    (i : ι) (f : M.gradingShift 2 ⟶ M)
    (hf : ∀ x : M.carrier, f.1 x = (MvPolynomial.X i : MvPolynomial ι ℚ) • x) (ε : ZMod 2)
    (j : ℤ) : GradedFactorization.cohomologyMap f ε j = 0 := by
  have hr : reduce (M.gradingShift 2).basis M.basis f.1 = 0 := by
    refine Finsupp.lhom_ext fun g r => ?_
    ext h
    have e : Finsupp.single g r = r • Finsupp.single g (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have e2 : M.basis.repr (f.1 (M.basis g)) h = MvPolynomial.X i * M.basis.repr (M.basis g) h := by
      rw [hf (M.basis g), map_smul, Finsupp.smul_apply, smul_eq_mul]
    have e3 : reduce (M.gradingShift 2).basis M.basis f.1 (Finsupp.single g 1) h
        = MvPolynomial.constantCoeff (M.basis.repr (f.1 (M.basis g)) h) :=
      reduce_single (M.gradingShift 2).basis M.basis f.1 g h
    rw [e, map_smul, Finsupp.smul_apply, e3, e2, map_mul, MvPolynomial.constantCoeff_X,
      zero_mul, smul_zero]
    rfl
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (M.gradingShift 2).cohomologyClass_surjective ε j y
  rw [GradedFactorization.cohomologyMap_cohomologyClass, LinearMap.zero_apply,
    GradedFactorization.cohomologyClass_eq_zero_iff]
  show reduce (M.gradingShift 2).basis M.basis f.1 (x : (M.gradingShift 2).Gen →₀ ℚ)
    ∈ LinearMap.range M.dBar
  rw [hr, LinearMap.zero_apply]
  exact zero_mem _

/-- Example. The factorization `ℚ[x] → ℚ[x] → ℚ[x]` with maps `1` and `xⁿ⁺¹`, whose differential
has a unit entry, has no cohomology: the unit entry survives modulo `x` and pairs off the two
basis elements. -/
theorem subsingleton_cohomology_unitFactorization (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    Subsingleton ((unitFactorization n).cohomology ε j) :=
  GradedFactorization.subsingleton_cohomology_of_homotopic_id_zero _
    (GradedFactorization.homotopic_id_zero_unitFactorization n) ε j

/-- Example. For `n ≥ 1` the factorization `ℚ[x] → ℚ[x]{n - 1} → ℚ[x]` with maps `x` and `xⁿ`
has a differential that vanishes modulo `x`: its cohomology is of dimension `1` in parity `0` and
degree `0`, of dimension `1` in parity `1` and degree `n - 1`, and zero otherwise. -/
theorem finrank_cohomology_xFactorization (n : ℕ) (hn : 1 ≤ n) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((xFactorization n).cohomology ε j)
      = (if ε = 0 ∧ j = 0 then 1 else 0) + (if ε = 1 ∧ j = n - 1 then 1 else 0) := by
  have h0 : (xFactorization n).d ((xFactorization n).basis (0 : Fin 2))
      = (MvPolynomial.X () : MvPolynomial Unit ℚ) • (xFactorization n).basis (1 : Fin 2) := by
    show Matrix.toLin' !![0, MvPolynomial.X () ^ n; MvPolynomial.X (), 0]
        (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0)
      = (MvPolynomial.X () : MvPolynomial Unit ℚ) • Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 1
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have h1 : (xFactorization n).d ((xFactorization n).basis (1 : Fin 2))
      = (MvPolynomial.X () ^ n : MvPolynomial Unit ℚ) • (xFactorization n).basis (0 : Fin 2) := by
    show Matrix.toLin' !![0, MvPolynomial.X () ^ n; MvPolynomial.X (), 0]
        (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 1)
      = (MvPolynomial.X () ^ n : MvPolynomial Unit ℚ) • Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hall : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  have hb : MvPolynomial.constantCoeff (MvPolynomial.X () ^ n : MvPolynomial Unit ℚ) = 0 := by
    rw [map_pow, MvPolynomial.constantCoeff_X, zero_pow (by omega)]
  have h := GradedFactorization.finrank_cohomology_of_two (xFactorization n) (0 : Fin 2)
    (1 : Fin 2) hne hall _ _ h0 h1 (MvPolynomial.constantCoeff_X (R := ℚ) ()) hb ε j
  rw [h]
  have hp0 : (xFactorization n).parity (0 : Fin 2) = 0 := rfl
  have hp1 : (xFactorization n).parity (1 : Fin 2) = 1 := rfl
  have hd0 : (xFactorization n).deg (0 : Fin 2) = 0 := rfl
  have hd1 : (xFactorization n).deg (1 : Fin 2) = n + 1 - 2 := rfl
  rw [hp0, hp1, hd0, hd1]
  have e1 : ((0 : ZMod 2) = ε) = (ε = 0) := propext eq_comm
  have e2 : ((1 : ZMod 2) = ε) = (ε = 1) := propext eq_comm
  have e3 : ((0 : ℤ) = j) = (j = 0) := propext eq_comm
  have e4 : ((n : ℤ) + 1 - 2 = j) = (j = n - 1) :=
    propext ⟨fun e => by omega, fun e => by omega⟩
  simp only [e1, e2, e3, e4]

/-- Example. For `n = 0` the factorization with maps `x` and `xⁿ = 1` has a unit entry, and its
cohomology vanishes. -/
theorem subsingleton_cohomology_xFactorization_zero (ε : ZMod 2) (j : ℤ) :
    Subsingleton ((xFactorization 0).cohomology ε j) := by
  have h1 : (xFactorization 0).d ((xFactorization 0).basis (1 : Fin 2))
      = (MvPolynomial.X () ^ 0 : MvPolynomial Unit ℚ) • (xFactorization 0).basis (0 : Fin 2) := by
    show Matrix.toLin' !![0, MvPolynomial.X () ^ 0; MvPolynomial.X (), 0]
        (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 1)
      = (MvPolynomial.X () ^ 0 : MvPolynomial Unit ℚ) • Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hall : ∀ g : Fin 2, g = 1 ∨ g = 0 := by decide
  exact GradedFactorization.subsingleton_cohomology_of_two (xFactorization 0) (1 : Fin 2)
    (0 : Fin 2) hne hall _ h1 (by simp) ε j

/-- Example. The rank one factorization `{1, b}` has a unit entry, whatever `b` is: the entry
survives modulo the variables and pairs off the two basis elements, and the cohomology vanishes
in every parity and degree, although the induced differential has a cokernel. -/
theorem subsingleton_cohomology_koszul_one (n : ℕ) (b : MvPolynomial ι ℚ)
    (hb : HasDegree b (2 * (n + 1) - 0)) (ε : ZMod 2) (j : ℤ) :
    Subsingleton ((koszul n 1 b 0 HasDegree.one hb).cohomology ε j) := by
  have h0 : (koszul n 1 b 0 HasDegree.one hb).d
        ((koszul n 1 b 0 HasDegree.one hb).basis (0 : Fin 2))
      = (1 : MvPolynomial ι ℚ) • (koszul n 1 b 0 HasDegree.one hb).basis (1 : Fin 2) := by
    show Matrix.toLin' !![0, b; 1, 0] (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 0)
      = (1 : MvPolynomial ι ℚ) • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 1
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hall : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  exact GradedFactorization.subsingleton_cohomology_of_two (koszul n 1 b 0 HasDegree.one hb)
    (0 : Fin 2) (1 : Fin 2) hne hall 1 h0 (by simp) ε j

/-- Example. When neither `a` nor `b` has a constant term, the even basis element of the rank one
factorization `{a, b}` is a cocycle that is not a coboundary: the cohomology in parity `0` and
degree `0` is not zero. -/
theorem nontrivial_cohomology_koszul (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ)
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k))
    (ha0 : MvPolynomial.constantCoeff a = 0) (hb0 : MvPolynomial.constantCoeff b = 0) :
    Nontrivial ((koszul n a b k ha hb).cohomology 0 0) := by
  have h0 : (koszul n a b k ha hb).d ((koszul n a b k ha hb).basis (0 : Fin 2))
      = a • (koszul n a b k ha hb).basis (1 : Fin 2) := by
    show Matrix.toLin' !![0, b; a, 0] (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 0)
      = a • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 1
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have h1 : (koszul n a b k ha hb).d ((koszul n a b k ha hb).basis (1 : Fin 2))
      = b • (koszul n a b k ha hb).basis (0 : Fin 2) := by
    show Matrix.toLin' !![0, b; a, 0] (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 1)
      = b • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 0
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hall : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  have h := GradedFactorization.finrank_cohomology_of_two (koszul n a b k ha hb) (0 : Fin 2)
    (1 : Fin 2) hne hall a b h0 h1 ha0 hb0 0 0
  have hp0 : (koszul n a b k ha hb).parity (0 : Fin 2) = 0 := rfl
  have hd0 : (koszul n a b k ha hb).deg (0 : Fin 2) = 0 := rfl
  rw [hp0, hd0, if_pos ⟨rfl, rfl⟩] at h
  exact Module.nontrivial_of_finrank_pos (by rw [h]; exact Nat.lt_add_right _ Nat.one_pos)

/-- Property. The graded dimension is multiplicative, `gdim (M ⊗ N) = gdim M · gdim N`, on
factorizations with zero differential: the cohomology of the tensor product of two of them, in a
given parity and degree, has for dimension the number of pairs of basis elements whose parities
and degrees add up to that parity and degree. -/
theorem finrank_cohomology_tensor_zeroDifferential (ι : Type) (n : ℕ) (G H : Type) [Finite G]
    [Finite H] (p : G → ZMod 2) (d : G → ℤ) (q : H → ZMod 2) (e : H → ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ (((GradedFactorization.zeroDifferential ι n G p d).tensor
        (GradedFactorization.zeroDifferential ι n H q e)).cohomology ε j)
      = Nat.card {x : G × H // p x.1 + q x.2 = ε ∧ d x.1 + e x.2 = j} := by
  have key : ∀ {w₁ w₂ : MvPolynomial ι ℚ} (M : GradedFactorization ι n w₁)
      (N : GradedFactorization ι n w₂), (∀ x, M.d x = 0) → (∀ y, N.d y = 0) →
      (M.tensor N).dBar = 0 := by
    intro w₁ w₂ M N hM hN
    refine GradedFactorization.dBar_eq_zero _ fun g h => ?_
    obtain ⟨g₁, g₂⟩ := g
    have hz : M.d (M.basis g₁) ⊗ₜ[MvPolynomial ι ℚ] N.basis g₂
        + paritySign (M.parity g₁) • (M.basis g₁ ⊗ₜ[MvPolynomial ι ℚ] N.d (N.basis g₂)) = 0 := by
      rw [hM, hN, TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero]
    have hz' : (M.tensor N).d ((M.tensor N).basis (g₁, g₂)) = 0 :=
      (GradedFactorization.tensor_d_basis M N g₁ g₂).trans hz
    rw [hz', map_zero, Finsupp.zero_apply, map_zero]
  have h0 := key (GradedFactorization.zeroDifferential ι n G p d)
    (GradedFactorization.zeroDifferential ι n H q e) (fun _ => rfl) fun _ => rfl
  have hfin : Finite ((GradedFactorization.zeroDifferential ι n G p d).tensor
      (GradedFactorization.zeroDifferential ι n H q e)).Gen :=
    inferInstanceAs (Finite (G × H))
  exact GradedFactorization.finrank_cohomology_of_dBar_eq_zero _ h0 ε j

/-- Example. For `n = 2` the graded vector space with basis `1, X` in odd parity and degrees
`-1, 1`, tensored with itself: the cohomology is even, of dimensions `1, 2, 1` in the degrees
`-2, 0, 2`, as `gdim (M ⊗ N) = gdim M · gdim N` with `s² = 1` says:
`(s q⁻¹ + s q)² = q⁻² + 2 + q²`. -/
theorem finrank_cohomology_tensor_zeroDifferential_fin_two :
    let A := GradedFactorization.zeroDifferential Empty 2 (Fin 2) (fun _ => 1)
      (fun i => 2 * (i : ℤ) + 1 - 2)
    Module.finrank ℚ ((A.tensor A).cohomology 0 (-2)) = 1
      ∧ Module.finrank ℚ ((A.tensor A).cohomology 0 0) = 2
      ∧ Module.finrank ℚ ((A.tensor A).cohomology 0 2) = 1
      ∧ ∀ j : ℤ, Module.finrank ℚ ((A.tensor A).cohomology 1 j) = 0 := by
  intro A
  have key : ∀ (ε : ZMod 2) (j : ℤ), Module.finrank ℚ ((A.tensor A).cohomology ε j)
      = Nat.card {x : Fin 2 × Fin 2 // (1 : ZMod 2) + 1 = ε
        ∧ 2 * ((x.1 : ℕ) : ℤ) + 1 - 2 + (2 * ((x.2 : ℕ) : ℤ) + 1 - 2) = j} := fun ε j =>
    finrank_cohomology_tensor_zeroDifferential Empty 2 (Fin 2) (Fin 2) _ _ _ _ ε j
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · rw [key, Nat.card_eq_fintype_card]
    decide
  · rw [key, Nat.card_eq_fintype_card]
    decide
  · rw [key, Nat.card_eq_fintype_card]
    decide
  · rw [key]
    have he : IsEmpty {x : Fin 2 × Fin 2 // (1 : ZMod 2) + 1 = 1
        ∧ 2 * ((x.1 : ℕ) : ℤ) + 1 - 2 + (2 * ((x.2 : ℕ) : ℤ) + 1 - 2) = j} :=
      ⟨fun x => absurd x.2.1 (by decide)⟩
    exact Nat.card_of_isEmpty

end

end MatrixFactorization
