/-
The braiding of the restricted quantum group is a homomorphism of modules on base changes of
lattice modules.
-/
import Canon.Lemmas.QuantumGroup.RestrictedBraidingField
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedHexagon
import Canon.Lemmas.Tilting.Ribbon.LatticeClass

/-!
# The braiding is a homomorphism of modules on base changes of lattice modules

Let `k` be a field of characteristic zero, `s` a unit of `k` and `C` a Cartan datum of finite
type.  On modules of the restricted quantum group at `q = s ^ D` that are base changes of
lattice modules (`QuantumGroup.RestrictedUq.IsLatticeBaseChange`), the braiding of the R-matrix
along a reduced word of the longest element of the Weyl group is a homomorphism of modules
(`QuantumGroup.RestrictedUq.IsLatticeBaseChange.isRepHom_braiding`).

Here `q` may be a root of unity.  Over a domain `B₀` in which `q₀` is not a root of unity the
braiding commutes with the elements of the integral form, because it does so over an algebraic
closure of the field of fractions
(`QuantumGroup.RestrictedUq.braiding_comp_tensorRep_ofLusztigForm_of_isDomain`); the matrices
of the two sides are carried to any base change
(`QuantumGroup.RestrictedUq.isRepHom_braiding_of_baseChange`).
-/

namespace QuantumGroup.RestrictedUq

open TensorProduct Module

section BaseChange

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {B₀ : Type*} [CommRing B₀] [IsDomain B₀] [Algebra ℚ B₀] {B : Type*} [CommRing B] [Algebra ℚ B]
  {φ : B₀ →+* B} {s₀ : B₀ˣ} {s : Bˣ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι']
  {V₀ W₀ V W : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup W₀] [Module B₀ W₀]
  [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ V₀}
  {σ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ W₀}
  {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
  {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}
  {b₀ : Basis ι B₀ V₀} {c₀ : Basis ι' B₀ W₀} {b : Basis ι B V} {c : Basis ι' B W}

/-- **On lattice modules over a domain the braiding commutes with the integral form.**  Let
`B₀` be a domain over `ℚ`, `q₀ = s₀ ^ D` not a root of unity, and `ρ₀`, `σ₀` modules of type 1
of the restricted quantum group at `q₀` on free `B₀`-modules with finite bases.  Along a
reduced word of the longest element of the Weyl group, the braiding of `ρ₀` and `σ₀` carries
the action of an element of the integral form on `ρ₀ ⊗ σ₀` to its action on `σ₀ ⊗ ρ₀`. -/
theorem braiding_comp_tensorRep_ofLusztigForm_of_isDomain
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀)
    (b₀ : Basis ι B₀ V₀) (c₀ : Basis ι' B₀ W₀) {w : List I} (hw : C.IsLongestWord w)
    (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    braiding C s₀ ρ₀ σ₀ w ∘ₗ
        Hopf.tensorRep ρ₀ σ₀ (ofLusztigForm (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) u) =
      Hopf.tensorRep σ₀ ρ₀ (ofLusztigForm (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) u) ∘ₗ
        braiding C s₀ ρ₀ σ₀ w := by
  let : Algebra ℚ (AlgebraicClosure (FractionRing B₀)) :=
    ((toAlgClosure B₀).comp (algebraMap ℚ B₀)).toAlgebra
  have hζ : Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀))
      (s₀ ^ C.index) =
      Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀ ^ C.index :=
    map_zpow _ _ _
  have hbρ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀
  have hbσ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ σ₀ c₀
  have hL := isRepHom_braiding_of_field (map_toAlgClosure_pow_ne_one hq)
    (isTypeOne_of_baseChange hζ hbρ hρ₀) (isTypeOne_of_baseChange hζ hbσ hσ₀)
    (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι)
    (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι') hw
  have h1 := isBaseChangeAlong_braiding (φ := toAlgClosure B₀) hq hρ₀ hσ₀ rfl hbρ hbσ w
  have h2 : LinearMap.IsBaseChangeAlong (toAlgClosure B₀) (b₀.tensorProduct c₀)
      (b₀.tensorProduct c₀) _ _ _ _ :=
    toMatrixAlgEquiv_tensorRep_of_baseChange (RootDatum.rootLattice C) (toAlgClosure B₀) hζ
      hbρ hbσ u
  have h3 : LinearMap.IsBaseChangeAlong (toAlgClosure B₀) (c₀.tensorProduct b₀)
      (c₀.tensorProduct b₀) _ _ _ _ :=
    toMatrixAlgEquiv_tensorRep_of_baseChange (RootDatum.rootLattice C) (toAlgClosure B₀) hζ
      hbσ hbρ u
  have h4 := h1.comp h2
  rw [hL _] at h4
  exact h4.eq_of_injective (toAlgClosure_injective B₀) (h3.comp h1)

/-- **The braiding of base changes of lattice modules is a homomorphism of modules.**  Let
`B₀` be a domain over `ℚ`, `q₀ = s₀ ^ D` not a root of unity, and `ρ₀`, `σ₀` modules of type 1
of the restricted quantum group at `q₀` on free `B₀`-modules with finite bases.  For base
changes `ρ`, `σ` of them along `φ : B₀ →+* B`, the braiding of `ρ` and `σ` along a reduced word
of the longest element of the Weyl group is a homomorphism of modules from `ρ ⊗ σ` to
`σ ⊗ ρ`. -/
theorem isRepHom_braiding_of_baseChange (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (hs : Units.map (φ : B₀ →* B) s₀ = s)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    {w : List I} (hw : C.IsLongestWord w) :
    Hopf.IsRepHom (Hopf.tensorRep ρ σ) (Hopf.tensorRep σ ρ) (braiding C s ρ σ w) := by
  have hζ : Units.map (φ : B₀ →* B) (s₀ ^ C.index) = s ^ C.index := by rw [map_zpow, hs]
  have h1 := isBaseChangeAlong_braiding hq hρ₀ hσ₀ hs hρ hσ w
  have key : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      braiding C s ρ σ w ∘ₗ
          Hopf.tensorRep ρ σ (ofLusztigForm (RootDatum.rootLattice C) B (s ^ C.index) u) =
        Hopf.tensorRep σ ρ (ofLusztigForm (RootDatum.rootLattice C) B (s ^ C.index) u) ∘ₗ
          braiding C s ρ σ w := by
    intro u
    have h2 : LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct c₀) (b₀.tensorProduct c₀)
        (b.tensorProduct c) (b.tensorProduct c) _ _ :=
      toMatrixAlgEquiv_tensorRep_of_baseChange (RootDatum.rootLattice C) φ hζ hρ hσ u
    have h3 : LinearMap.IsBaseChangeAlong φ (c₀.tensorProduct b₀) (c₀.tensorProduct b₀)
        (c.tensorProduct b) (c.tensorProduct b) _ _ :=
      toMatrixAlgEquiv_tensorRep_of_baseChange (RootDatum.rootLattice C) φ hζ hσ hρ u
    have h4 := h1.comp h2
    rw [braiding_comp_tensorRep_ofLusztigForm_of_isDomain hq hρ₀ hσ₀ b₀ c₀ hw u] at h4
    exact h4.eq (h3.comp h1)
  refine Hopf.isRepHom_of_adjoin_eq_top
    (adjoin_generators (RootDatum.rootLattice C) B (s ^ C.index)) ?_
  rintro x ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
  · exact key ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  · exact key ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  · exact key ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩

end BaseChange

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  [Algebra ℚ k] {s : kˣ} {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}

/-- **The braiding of base changes of lattice modules is a homomorphism of modules.**  For a
Cartan datum of finite type and base changes `ρ`, `σ` of lattice modules at `q = s ^ D`, the
braiding of `ρ` and `σ` along a reduced word of the longest element of the Weyl group is a
homomorphism of modules from `ρ ⊗ σ` to `σ ⊗ ρ`. -/
theorem IsLatticeBaseChange.isRepHom_braiding (hC : C.IsFiniteType)
    (hρ : IsLatticeBaseChange C s ρ) (hσ : IsLatticeBaseChange C s σ) {w : List I}
    (hw : C.IsLongestWord w) :
    Hopf.IsRepHom (Hopf.tensorRep ρ σ) (Hopf.tensorRep σ ρ) (braiding C s ρ σ w) := by
  obtain ⟨n₁, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨n₂, σ₀, c, hσ₀, hc⟩ := hσ
  exact isRepHom_braiding_of_baseChange (B₀ := LaurentPolynomial ℚ)
    (b₀ := Pi.basisFun (LaurentPolynomial ℚ) (Fin n₁))
    (c₀ := Pi.basisFun (LaurentPolynomial ℚ) (Fin n₂)) (φ := laurentEvalAt s)
    (laurentT_index_pow_ne_one C hC) hρ₀ hσ₀ (map_laurentT s) hb hc hw

end QuantumGroup.RestrictedUq
