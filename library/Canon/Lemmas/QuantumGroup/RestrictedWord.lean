/-
The product formula for the R-matrix of the restricted quantum group does not depend on the
reduced word, on lattice modules and on all their base changes.
-/
import Canon.Lemmas.QuantumGroup.RestrictedBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The R-matrix of the restricted quantum group and the reduced word

The universal R-matrix `QuantumGroup.RestrictedUq.rMatrix C s ρ σ w` of two modules of the
restricted quantum group at `q = s ^ D` is written along a reduced word `w` of the longest
element of the Weyl group, by the product formula `rMatrixAlong`.  This file proves that the
word does not matter on the modules of the source, in every finite type:

* `rMatrixAlong_eq_of_isLongestWord_of_isDomain`: let `B₀` be a domain in which `2 ≠ 0` and
  `s₀` a unit such that `q₀ = s₀ ^ D` is not a root of unity (for instance `ℤ[s, s⁻¹]`).  For
  two modules of type 1 on free `B₀`-modules of finite rank, the product formulas along any
  two reduced words of the longest element are equal.
* `rMatrixAlong_eq_of_isLongestWord_of_baseChange`,
  `rMatrixAlong_eq_of_isLongestWord_of_generators`: the same for all base changes of such
  modules along a ring homomorphism `φ : B₀ →+* B`, at the image `s` of `s₀`; here `q = s ^ D`
  may be a root of unity.  Every such module has base changes along every `φ`
  (`rMatrixAlong_baseChangeRep_eq_of_isLongestWord`).
* `rMatrix_eq_of_isLongestWord_of_generators`, `braiding_eq_of_isLongestWord_of_generators`,
  `twist_eq_of_isLongestWord_of_generators`: hence the R-matrix, the braiding and the twist of
  these modules are the same along all reduced words of the longest element.

The proof passes to the algebraic closure of the field of fractions of `B₀`, where the modules
are sums of highest weight modules and the braiding is determined by its values on highest
weight vectors (`QuantumGroup.braiding_eq_of_isLongestWord`), and comes back through the
matrices, which the product formula respects (`mapMatrixTensor_rMatrixAlong`).
-/

namespace QuantumGroup

namespace RestrictedUq

open TensorProduct Module

section Domain

variable (B₀ : Type*) [CommRing B₀] [IsDomain B₀]

/-- The embedding of a domain into the algebraic closure of its field of fractions. -/
noncomputable def toAlgClosure : B₀ →+* AlgebraicClosure (FractionRing B₀) :=
  (algebraMap (FractionRing B₀) (AlgebraicClosure (FractionRing B₀))).comp
    (algebraMap B₀ (FractionRing B₀))

/-- The map of a domain into the algebraic closure of its field of fractions is injective. -/
theorem toAlgClosure_injective : Function.Injective (toAlgClosure B₀) :=
  (algebraMap (FractionRing B₀) (AlgebraicClosure (FractionRing B₀))).injective.comp
    (IsFractionRing.injective B₀ (FractionRing B₀))

variable {B₀} {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {s₀ : B₀ˣ}
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V₀ W₀ : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup W₀] [Module B₀ W₀]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ V₀}
  {σ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ W₀}

/-- If `q = s₀ ^ D` is not a root of unity in a domain, its image in the algebraic closure of
the field of fractions is not a root of unity. -/
theorem map_toAlgClosure_pow_ne_one (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (n : ℕ)
    (hn : n ≠ 0) :
    (Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀ ^ C.index) ^ n ≠
      1 := by
  intro h
  refine hq n hn (Units.map_injective (toAlgClosure_injective B₀) ?_)
  rw [map_pow, map_zpow, map_one]
  exact h

/-- On a module of type 1 with a finite basis over a domain, at a parameter `q = s₀ ^ D` that
is not a root of unity, the divided powers `E_i^(t)` and `F_i^(t)` vanish for all large `t`,
with a bound that does not depend on `i`. -/
theorem exists_forall_E_F_eq_zero_of_isDomain (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (b₀ : Basis ι B₀ V₀) :
    ∃ N : ℕ, ∀ (i : I) (t : ℕ), N ≤ t →
      ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i t) = 0 ∧
        ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i t) = 0 := by
  have hζ : Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀))
      (s₀ ^ C.index) =
      Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀ ^ C.index :=
    map_zpow _ _ _
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀
  obtain ⟨N, hN⟩ := exists_forall_E_F_eq_zero_of_field (map_toAlgClosure_pow_ne_one hq)
    (isTypeOne_of_baseChange hζ hb hρ₀) (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι)
  refine ⟨N, fun i t ht => ⟨?_, ?_⟩⟩
  · exact eq_zero_of_baseChange_eq_zero (toAlgClosure_injective B₀) hb
      (u := ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, t, rfl⟩))⟩) (hN i t ht).1
  · exact eq_zero_of_baseChange_eq_zero (toAlgClosure_injective B₀) hb
      (u := ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, t, rfl⟩))⟩) (hN i t ht).2

/-- A module of type 1 with a finite basis over a domain has finitely many weights: only
finitely many weight projections are not zero. -/
theorem finite_support_weightProj_of_isDomain (hρ₀ : IsTypeOne ρ₀) (b₀ : Basis ι B₀ V₀) :
    (Function.support (weightProj ρ₀)).Finite := by
  have hζ : Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀))
      (s₀ ^ C.index) =
      Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀ ^ C.index :=
    map_zpow _ _ _
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀
  exact (finite_support_weightProj
    (ρ := baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀)).subset
    (support_weightProj_subset_of_baseChange (toAlgClosure_injective B₀) hζ hb hρ₀)

/-- **The product formula for the R-matrix of two lattice modules does not depend on the
reduced word.**  Let `B₀` be a domain in which `2 ≠ 0`, let `s₀` be a unit of `B₀` such that
`q = s₀ ^ D` is not a root of unity, and let `ρ₀` and `σ₀` be modules of type 1 of the
restricted quantum group at `q` on free `B₀`-modules with finite bases.  The product formulas
along any two reduced words of the longest element of the Weyl group are equal. -/
theorem rMatrixAlong_eq_of_isLongestWord_of_isDomain (h2 : (2 : B₀) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀)
    (b₀ : Basis ι B₀ V₀) (c₀ : Basis ι' B₀ W₀) {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') : rMatrixAlong C s₀ ρ₀ σ₀ w = rMatrixAlong C s₀ ρ₀ σ₀ w' := by
  have hζ : Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀))
      (s₀ ^ C.index) =
      Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀ ^ C.index :=
    map_zpow _ _ _
  have hbρ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀
  have hbσ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ σ₀ c₀
  have h2L : (2 : AlgebraicClosure (FractionRing B₀)) ≠ 0 := by
    intro h
    refine h2 (toAlgClosure_injective B₀ ?_)
    rw [map_ofNat, map_zero, h]
  obtain ⟨N₁, hN₁⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hρ₀ b₀
  obtain ⟨N₂, hN₂⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hσ₀ c₀
  have key := fun u : List I => mapMatrixTensor_rMatrixAlong (φ := toAlgClosure B₀) rfl hbρ hbσ
    hρ₀ hσ₀ (max N₁ N₂) (fun i t ht => hN₁ i t ((le_max_left _ _).trans ht))
    (fun i t ht => hN₂ i t ((le_max_right _ _).trans ht))
    (finite_support_weightProj_of_isDomain hρ₀ b₀)
    (finite_support_weightProj_of_isDomain hσ₀ c₀) u
  have hL := rMatrixAlong_eq_of_isLongestWord_of_field h2L (map_toAlgClosure_pow_ne_one hq)
    (isTypeOne_of_baseChange hζ hbρ hρ₀) (isTypeOne_of_baseChange hζ hbσ hσ₀)
    (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι)
    (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι') hw hw'
  refine (Algebra.TensorProduct.congr (LinearMap.toMatrixAlgEquiv b₀)
    (LinearMap.toMatrixAlgEquiv c₀)).injective
    (mapMatrixTensor_injective (toAlgClosure B₀) (toAlgClosure_injective B₀) ?_)
  rw [key w, key w', hL]

/-- **The product formula for the R-matrix does not depend on the reduced word, on base changes
of lattice modules.**  Let `B₀` be a domain in which `2 ≠ 0`, let `s₀` be a unit of `B₀` such
that `q₀ = s₀ ^ D` is not a root of unity, and let `ρ₀` and `σ₀` be modules of type 1 of the
restricted quantum group at `q₀` on free `B₀`-modules with finite bases `b₀` and `c₀`.  Let
`φ : B₀ →+* B` be a homomorphism to a commutative ring, `s` the image of `s₀`, and let `ρ` and
`σ` be modules of the restricted quantum group at `q = s ^ D` over `B`, with bases `b` and `c`,
that are base changes of `ρ₀` and `σ₀`: the matrix of `1 ⊗ u` is the image under `φ` of the
matrix of `1 ⊗ u`, for all `u` in the integral form.  Then the product formulas of `ρ` and `σ`
along any two reduced words of the longest element of the Weyl group are equal.  Here `q` may
be a root of unity. -/
theorem rMatrixAlong_eq_of_isLongestWord_of_baseChange (h2 : (2 : B₀) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀)
    (b₀ : Basis ι B₀ V₀) (c₀ : Basis ι' B₀ W₀) {B : Type*} [CommRing B] (φ : B₀ →+* B) {s : Bˣ}
    (hs : Units.map (φ : B₀ →* B) s₀ = s) {V W : Type*} [AddCommGroup V] [Module B V]
    [AddCommGroup W] [Module B W]
    {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
    {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}
    (b : Basis ι B V) (c : Basis ι' B W)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrixAlong C s ρ σ w = rMatrixAlong C s ρ σ w' := by
  obtain ⟨N₁, hN₁⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hρ₀ b₀
  obtain ⟨N₂, hN₂⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hσ₀ c₀
  have key := fun u : List I => mapMatrixTensor_rMatrixAlong hs hρ hσ
    hρ₀ hσ₀ (max N₁ N₂) (fun i t ht => hN₁ i t ((le_max_left _ _).trans ht))
    (fun i t ht => hN₂ i t ((le_max_right _ _).trans ht))
    (finite_support_weightProj_of_isDomain hρ₀ b₀)
    (finite_support_weightProj_of_isDomain hσ₀ c₀) u
  refine (Algebra.TensorProduct.congr (LinearMap.toMatrixAlgEquiv b)
    (LinearMap.toMatrixAlgEquiv c)).injective ?_
  rw [← key w, ← key w', rMatrixAlong_eq_of_isLongestWord_of_isDomain h2 hq hρ₀ hσ₀ b₀ c₀ hw hw']

/-- **The product formula for the R-matrix does not depend on the reduced word, on base changes
of lattice modules**, with the base change checked on generators.  Let `B₀` be a domain in which
`2 ≠ 0`, `s₀` a unit of `B₀` such that `q₀ = s₀ ^ D` is not a root of unity, and `ρ₀`, `σ₀`
modules of type 1 of the restricted quantum group at `q₀` on free `B₀`-modules with finite bases
`b₀`, `c₀`.  Let `φ : B₀ →+* B` be a ring homomorphism, `s` the image of `s₀`, and `ρ`, `σ`
modules of the restricted quantum group at `q = s ^ D` over `B` with bases `b`, `c`, in which
the matrices of the divided powers `E_i^(n)`, `F_i^(n)` and of the `K_μ` are the images under
`φ` of their matrices on `ρ₀`, `σ₀`.  Then the product formulas of `ρ` and `σ` along any two
reduced words of the longest element of the Weyl group are equal. -/
theorem rMatrixAlong_eq_of_isLongestWord_of_generators (h2 : (2 : B₀) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀)
    (b₀ : Basis ι B₀ V₀) (c₀ : Basis ι' B₀ W₀) {B : Type*} [CommRing B] (φ : B₀ →+* B) {s : Bˣ}
    (hs : Units.map (φ : B₀ →* B) s₀ = s) {V W : Type*} [AddCommGroup V] [Module B V]
    [AddCommGroup W] [Module B W]
    {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
    {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}
    (b : Basis ι B V) (c : Basis ι' B W)
    (hρE : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (E _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (E _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hρF : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (F _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (F _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hρK : ∀ μ, LinearMap.toMatrixAlgEquiv b (ρ (K _ B (s ^ C.index) μ)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (K _ B₀ (s₀ ^ C.index) μ))).map φ)
    (hσE : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (E _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (E _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hσF : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (F _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (F _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hσK : ∀ μ, LinearMap.toMatrixAlgEquiv c (σ (K _ B (s ^ C.index) μ)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (K _ B₀ (s₀ ^ C.index) μ))).map φ)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrixAlong C s ρ σ w = rMatrixAlong C s ρ σ w' := by
  have hζ : Units.map (φ : B₀ →* B) (s₀ ^ C.index) = s ^ C.index := by rw [map_zpow, hs]
  exact rMatrixAlong_eq_of_isLongestWord_of_baseChange h2 hq hρ₀ hσ₀ b₀ c₀ φ hs b c
    (toMatrixAlgEquiv_ofLusztigForm_of_generators _ φ hζ hρE hρF hρK)
    (toMatrixAlgEquiv_ofLusztigForm_of_generators _ φ hζ hσE hσF hσK) hw hw'

/-- Every pair of lattice modules has base changes along every ring homomorphism
`φ : B₀ →+* B`, the modules `baseChangeRep` on coordinate vectors, and on them the product
formula for the R-matrix does not depend on the reduced word of the longest element. -/
theorem rMatrixAlong_baseChangeRep_eq_of_isLongestWord (h2 : (2 : B₀) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀)
    (b₀ : Basis ι B₀ V₀) (c₀ : Basis ι' B₀ W₀) {B : Type*} [CommRing B] (φ : B₀ →+* B)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrixAlong C (Units.map (φ : B₀ →* B) s₀)
        (baseChangeRep (RootDatum.rootLattice C) φ (map_zpow _ _ _) ρ₀ b₀)
        (baseChangeRep (RootDatum.rootLattice C) φ (map_zpow _ _ _) σ₀ c₀) w =
      rMatrixAlong C (Units.map (φ : B₀ →* B) s₀)
        (baseChangeRep (RootDatum.rootLattice C) φ (map_zpow _ _ _) ρ₀ b₀)
        (baseChangeRep (RootDatum.rootLattice C) φ (map_zpow _ _ _) σ₀ c₀) w' :=
  rMatrixAlong_eq_of_isLongestWord_of_baseChange h2 hq hρ₀ hσ₀ b₀ c₀ φ rfl
    (Pi.basisFun B ι) (Pi.basisFun B ι')
    (toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) φ (map_zpow _ _ _) ρ₀ b₀)
    (toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) φ (map_zpow _ _ _) σ₀ c₀) hw hw'

/-- On base changes of lattice modules the universal R-matrix is the same along all reduced
words of the longest element of the Weyl group.  The hypotheses are those of
`rMatrixAlong_eq_of_isLongestWord_of_generators`. -/
theorem rMatrix_eq_of_isLongestWord_of_generators (h2 : (2 : B₀) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀)
    (b₀ : Basis ι B₀ V₀) (c₀ : Basis ι' B₀ W₀) {B : Type*} [CommRing B] (φ : B₀ →+* B) {s : Bˣ}
    (hs : Units.map (φ : B₀ →* B) s₀ = s) {V W : Type*} [AddCommGroup V] [Module B V]
    [AddCommGroup W] [Module B W]
    {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
    {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}
    (b : Basis ι B V) (c : Basis ι' B W)
    (hρE : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (E _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (E _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hρF : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (F _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (F _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hρK : ∀ μ, LinearMap.toMatrixAlgEquiv b (ρ (K _ B (s ^ C.index) μ)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (K _ B₀ (s₀ ^ C.index) μ))).map φ)
    (hσE : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (E _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (E _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hσF : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (F _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (F _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hσK : ∀ μ, LinearMap.toMatrixAlgEquiv c (σ (K _ B (s ^ C.index) μ)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (K _ B₀ (s₀ ^ C.index) μ))).map φ)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrix C s ρ σ w = rMatrix C s ρ σ w' := by
  rw [rMatrix_eq_rMatrixAlong s ρ σ hw, rMatrix_eq_rMatrixAlong s ρ σ hw',
    rMatrixAlong_eq_of_isLongestWord_of_generators h2 hq hρ₀ hσ₀ b₀ c₀ φ hs b c hρE hρF hρK
      hσE hσF hσK hw hw']

/-- On base changes of lattice modules the braiding is the same along all reduced words of the
longest element of the Weyl group.  The hypotheses are those of
`rMatrixAlong_eq_of_isLongestWord_of_generators`. -/
theorem braiding_eq_of_isLongestWord_of_generators (h2 : (2 : B₀) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀)
    (b₀ : Basis ι B₀ V₀) (c₀ : Basis ι' B₀ W₀) {B : Type*} [CommRing B] (φ : B₀ →+* B) {s : Bˣ}
    (hs : Units.map (φ : B₀ →* B) s₀ = s) {V W : Type*} [AddCommGroup V] [Module B V]
    [AddCommGroup W] [Module B W]
    {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
    {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}
    (b : Basis ι B V) (c : Basis ι' B W)
    (hρE : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (E _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (E _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hρF : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (F _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (F _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hρK : ∀ μ, LinearMap.toMatrixAlgEquiv b (ρ (K _ B (s ^ C.index) μ)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (K _ B₀ (s₀ ^ C.index) μ))).map φ)
    (hσE : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (E _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (E _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hσF : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (F _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (F _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hσK : ∀ μ, LinearMap.toMatrixAlgEquiv c (σ (K _ B (s ^ C.index) μ)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (K _ B₀ (s₀ ^ C.index) μ))).map φ)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    braiding C s ρ σ w = braiding C s ρ σ w' := by
  rw [braiding, braiding, rMatrix_eq_of_isLongestWord_of_generators h2 hq hρ₀ hσ₀ b₀ c₀ φ hs b c
    hρE hρF hρK hσE hσF hσK hw hw']

/-- On a base change of a lattice module the twist is the same along all reduced words of the
longest element of the Weyl group. -/
theorem twist_eq_of_isLongestWord_of_generators (h2 : (2 : B₀) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀)
    (b₀ : Basis ι B₀ V₀) {B : Type*} [CommRing B] (φ : B₀ →+* B) {s : Bˣ}
    (hs : Units.map (φ : B₀ →* B) s₀ = s) {V : Type*} [AddCommGroup V] [Module B V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
    (b : Basis ι B V)
    (hρE : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (E _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (E _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hρF : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (F _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (F _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hρK : ∀ μ, LinearMap.toMatrixAlgEquiv b (ρ (K _ B (s ^ C.index) μ)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (K _ B₀ (s₀ ^ C.index) μ))).map φ)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    twist C s ρ w = twist C s ρ w' := by
  rw [twist, twist, rMatrix_eq_of_isLongestWord_of_generators h2 hq hρ₀ hρ₀ b₀ b₀ φ hs b b
    hρE hρF hρK hρE hρF hρK hw hw']

end Domain

end RestrictedUq

end QuantumGroup
