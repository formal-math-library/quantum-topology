/-
Base change of an isomorphism between the h-adic quantum group and the formal series over an
enveloping algebra.
-/
import Canon.Lemmas.Lie.Hopf.Antipode
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChange
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalIso

/-!
# Base change of an isomorphism `U_h(𝔤) ≅ U(𝔤)[[h]]`

Let `f : k₀ → k` be a homomorphism of commutative `ℚ`-algebras, `a` a unit of `k` and `σ` the
homomorphism of scalars `k₀⟦X⟧ → k⟦X⟧` of `QuantumGroup.UhB.scalarHom`.  Let `𝔤₀` be a Lie
algebra over `k₀` and `𝔤` a Lie algebra over `k`, with a semilinear map `j : 𝔤₀ → 𝔤` that
preserves brackets and carries a basis of `𝔤₀` to a basis of `𝔤`, so that `𝔤` is `𝔤₀` with its
scalars extended to `k`.  An isomorphism `ψ₀ : U_h(𝔤) → U(𝔤₀)[[h]]` over `k₀⟦X⟧` at the
parameter `t₀` then gives an isomorphism `ψ : U_h(𝔤) → U(𝔤)[[h]]` over `k⟦X⟧` at the parameter
`a σ(t₀)`, along every `σ`-semilinear ring homomorphism `U(𝔤₀)[[h]] → U(𝔤)[[h]]` that extends
`j`.  The inverse of `ψ` is built by universal properties: that of `U_h(𝔤)` gives `ψ`, those of
`U(𝔤)` and of the series give a homomorphism back.

## Main statements

* `LieAlgebra.exists_lieHom_of_semilinear`: a semilinear map from `𝔤₀` to an associative
  algebra over `k` that carries brackets to commutators extends to `𝔤`.
* `Hadic.FormalSeries.exists_algHom_of_algHom`: a homomorphism of `k`-algebras from `S` to a
  complete `k⟦X⟧`-algebra extends to `S[[h]]`.
* `QuantumGroup.UhB.exists_algEquiv_formalSeries_of_semilinear`: base change of the isomorphism.
-/

open PowerSeries

attribute [local instance] LieRing.ofAssociativeRing

namespace LieAlgebra

variable {k₀ k : Type*} [CommRing k₀] [CommRing k] {f : k₀ →+* k}
  {g₀ : Type*} [LieRing g₀] [LieAlgebra k₀ g₀] {g : Type*} [LieRing g] [LieAlgebra k g]
  (j : g₀ →ₛₗ[f] g) (hj : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆)
  {ι' : Type*} (v : Module.Basis ι' k₀ g₀) (v' : Module.Basis ι' k g) (hv : ∀ i, j (v i) = v' i)
  {A : Type*} [Ring A] [Algebra k A]

include hj hv in
/-- Let `j : 𝔤₀ → 𝔤` be a semilinear map that preserves brackets and carries a basis of `𝔤₀`
to a basis of `𝔤`.  A semilinear map from `𝔤₀` to an associative algebra `A` over `k` that
carries brackets to commutators is the composite of `j` and a homomorphism of Lie algebras
from `𝔤` to `A`. -/
theorem exists_lieHom_of_semilinear (lam₀ : g₀ →ₛₗ[f] A)
    (hlam : ∀ x y, lam₀ ⁅x, y⁆ = lam₀ x * lam₀ y - lam₀ y * lam₀ x) :
    ∃ L : g →ₗ⁅k⁆ A, ∀ x, L (j x) = lam₀ x := by
  obtain ⟨lam, hlamdef⟩ : ∃ lam : g →ₗ[k] A, lam = v'.constr k fun i => lam₀ (v i) := ⟨_, rfl⟩
  have hcomp : ∀ x, lam (j x) = lam₀ x := by
    have h : lam.comp j = lam₀ := v.ext fun i => by
      rw [LinearMap.comp_apply, hv, hlamdef, Module.Basis.constr_basis]
    exact fun x => LinearMap.congr_fun h x
  have hbr : ∀ x y, lam ⁅x, y⁆ = lam x * lam y - lam y * lam x := by
    have h2 : (LinearMap.mk₂ k (fun x y => lam ⁅x, y⁆)
        (fun x x' y => by rw [add_lie, map_add]) (fun c x y => by rw [smul_lie, map_smul])
        (fun x y y' => by rw [lie_add, map_add]) (fun c x y => by rw [lie_smul, map_smul]) :
        g →ₗ[k] g →ₗ[k] A) =
        LinearMap.mk₂ k (fun x y => lam x * lam y - lam y * lam x)
          (fun x x' y => by rw [map_add, add_mul, mul_add]; abel)
          (fun c x y => by rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
          (fun x y y' => by rw [map_add, add_mul, mul_add]; abel)
          (fun c x y => by rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub]) :=
      v'.ext fun i => v'.ext fun l => by
        rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, ← hv i, ← hv l, ← hj, hcomp, hcomp, hcomp,
          hlam]
    intro x y
    have h3 := LinearMap.congr_fun₂ h2 x y
    rwa [LinearMap.mk₂_apply, LinearMap.mk₂_apply] at h3
  exact ⟨{ lam with
    map_lie' := fun {x y} => by
      change lam ⁅x, y⁆ = ⁅lam x, lam y⁆
      rw [hbr, Ring.lie_def] }, hcomp⟩

end LieAlgebra

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {S : Type*} [Ring S] [Algebra k S] {A : Type*} [Ring A]
  [Algebra k A] [Algebra k⟦X⟧ A] [IsScalarTower k k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- A homomorphism of `k`-algebras from `S` to a complete algebra `A` over `k⟦X⟧` extends to a
homomorphism of `k⟦X⟧`-algebras from the algebra `S[[h]]` of formal series: it sends
`∑ sₙ hⁿ` to `∑ Xⁿ χ₀(sₙ)`. -/
theorem exists_algHom_of_algHom (χ₀ : S →ₐ[k] A) :
    ∃ χ : FormalSeries S →ₐ[k⟦X⟧] A, ∀ s : S, χ (toPowerSeries.symm (C s)) = χ₀ s := by
  refine ⟨{ toRingHom := (seriesEval (X : k⟦X⟧) χ₀.toRingHom).comp
              (toPowerSeries (S := S)).toRingHom
            commutes' := fun r => by
              refine seriesEval_map_algebraMap χ₀.toRingHom (fun c => ?_) r
              change χ₀ (algebraMap k S c) = _
              rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k k⟦X⟧ A]
              rfl }, fun s => ?_⟩
  change seriesEval (X : k⟦X⟧) χ₀.toRingHom (toPowerSeries (toPowerSeries.symm (C s))) = _
  rw [RingEquiv.apply_symm_apply, seriesEval_C]
  rfl

end FormalSeries

end Hadic

namespace QuantumGroup

namespace UhB

open UniversalEnvelopingAlgebra Hadic

variable {I : Type*} {k₀ k : Type*} [CommRing k₀] [CommRing k] [Algebra ℚ k₀] [Algebra ℚ k]
  (f : k₀ →+* k) {a : k} (ha : IsUnit a) (C : CartanDatum I) (t₀ : k₀⟦X⟧) {t : k⟦X⟧}
  (ht : PowerSeries.C a * scalarHom f a t₀ = t)
  {g₀ : Type*} [LieRing g₀] [LieAlgebra k₀ g₀] {g : Type*} [LieRing g] [LieAlgebra k g]
  (j : g₀ →ₛₗ[f] g) (hj : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆)
  {ι' : Type*} (v : Module.Basis ι' k₀ g₀) (v' : Module.Basis ι' k g) (hv : ∀ i, j (v i) = v' i)

include ha ht hj hv in
/-- **Base change of an isomorphism `U_h(𝔤) ≅ U(𝔤)[[h]]`.**  Let `j : 𝔤₀ → 𝔤` be a semilinear
map of Lie algebras over `f : k₀ → k` that preserves brackets and carries a basis of `𝔤₀` to a
basis of `𝔤`, and let `Ψ : U(𝔤₀)[[h]] → U(𝔤)[[h]]` be a ring homomorphism, semilinear over the
homomorphism of scalars `σ`, that sends the constant series of `x` in `𝔤₀` to the constant
series of `j x`.  For every isomorphism `ψ₀ : U_h(𝔤) → U(𝔤₀)[[h]]` of `k₀⟦X⟧`-algebras at the
parameter `t₀` there is an isomorphism `ψ : U_h(𝔤) → U(𝔤)[[h]]` of `k⟦X⟧`-algebras at the
parameter `t = a σ(t₀)` with `ψ ∘ Θ = Ψ ∘ ψ₀` for every `σ`-semilinear ring homomorphism `Θ`
of the quantum groups that preserves the generators. -/
theorem exists_algEquiv_formalSeries_of_semilinear
    (ψ₀ : UhB k₀ C t₀ ≃ₐ[k₀⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k₀ g₀))
    (Ψ : FormalSeries (UniversalEnvelopingAlgebra k₀ g₀) →+*
      FormalSeries (UniversalEnvelopingAlgebra k g))
    (hΨ : ∀ (r : k₀⟦X⟧) (x : FormalSeries (UniversalEnvelopingAlgebra k₀ g₀)),
      Ψ (r • x) = scalarHom f a r • Ψ x)
    (hΨι : ∀ x : g₀, Ψ (FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k₀ x))) =
      FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k (j x)))) :
    ∃ ψ : UhB k C t ≃ₐ[k⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k g),
      ∀ Θ : UhB k₀ C t₀ →+* UhB k C t,
        (∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Θ (r • u) = scalarHom f a r • Θ u) →
        (∀ i, Θ (E k₀ C t₀ i) = E k C t i) → (∀ i, Θ (F k₀ C t₀ i) = F k C t i) →
        (∀ i, Θ (H k₀ C t₀ i) = H k C t i) → ∀ u, ψ (Θ u) = Ψ (ψ₀ u) := by
  subst ht
  -- the homomorphism from the quantum group over `k`
  obtain ⟨φ, hφE, hφF, hφH⟩ := exists_algHom_of_semilinear f ha C t₀
    (ψ₀ : UhB k₀ C t₀ →ₐ[k₀⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k₀ g₀)) Ψ hΨ
  -- the semilinear homomorphism of the quantum groups
  obtain ⟨Θ, hΘ, hΘE, hΘF, hΘH⟩ := exists_ringHom_semilinear f ha C t₀
    (AlgHom.id k⟦X⟧ (UhB k C (PowerSeries.C a * scalarHom f a t₀)))
  have hφΘ : ∀ Θ' : UhB k₀ C t₀ →+* UhB k C (PowerSeries.C a * scalarHom f a t₀),
      (∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Θ' (r • u) = scalarHom f a r • Θ' u) →
      (∀ i, Θ' (E k₀ C t₀ i) = E k C (PowerSeries.C a * scalarHom f a t₀) i) →
      (∀ i, Θ' (F k₀ C t₀ i) = F k C (PowerSeries.C a * scalarHom f a t₀) i) →
      (∀ i, Θ' (H k₀ C t₀ i) = H k C (PowerSeries.C a * scalarHom f a t₀) i) →
      ∀ u, φ (Θ' u) = Ψ (ψ₀ u) := by
    intro Θ' h1 h2 h3 h4 u
    have s1 : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), (φ.toRingHom.comp Θ') (r • u) =
        scalarHom f a r • (φ.toRingHom.comp Θ') u := by
      intro r u
      change φ (Θ' (r • u)) = scalarHom f a r • φ (Θ' u)
      rw [h1, map_smul]
    have s2 : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), (Ψ.comp ψ₀.toRingEquiv.toRingHom) (r • u) =
        scalarHom f a r • (Ψ.comp ψ₀.toRingEquiv.toRingHom) u := by
      intro r u
      change Ψ (ψ₀ (r • u)) = scalarHom f a r • Ψ (ψ₀ u)
      rw [map_smul, hΨ]
    have key := ringHom_ext_of_semilinear f ha C t₀ s1 s2
      (fun i => by
        change φ (Θ' (E k₀ C t₀ i)) = Ψ (ψ₀ (E k₀ C t₀ i))
        rw [h2, hφE]
        rfl)
      (fun i => by
        change φ (Θ' (F k₀ C t₀ i)) = Ψ (ψ₀ (F k₀ C t₀ i))
        rw [h3, hφF]
        rfl)
      (fun i => by
        change φ (Θ' (H k₀ C t₀ i)) = Ψ (ψ₀ (H k₀ C t₀ i))
        rw [h4, hφH]
        rfl)
    exact DFunLike.congr_fun key u
  -- the semilinear map from `𝔤₀` to the quantum group over `k`, and its extension to `𝔤`
  have hconst : ∀ c : k₀, FormalSeries.toPowerSeries.symm
      (PowerSeries.C (algebraMap k₀ (UniversalEnvelopingAlgebra k₀ g₀) c)) =
        (PowerSeries.C c : k₀⟦X⟧) • (1 : FormalSeries (UniversalEnvelopingAlgebra k₀ g₀)) := by
    intro c
    rw [FormalSeries.toPowerSeries_symm_C_algebraMap, Algebra.algebraMap_eq_smul_one]
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : g₀ →ₛₗ[f] UhB k C (PowerSeries.C a * scalarHom f a t₀),
      ∀ x, lam₀ x = Θ (ψ₀.symm (FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k₀ x)))) := by
    refine ⟨{ toFun := fun x =>
                Θ (ψ₀.symm (FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k₀ x))))
              map_add' := fun x y => by simp only [map_add]
              map_smul' := fun c x => ?_ }, fun x => rfl⟩
    rw [map_smul, Algebra.smul_def, map_mul, map_mul, hconst, smul_mul_assoc, one_mul, map_smul,
      hΘ, scalarHom_C]
    rfl
  have hlam : ∀ x y, lam₀ ⁅x, y⁆ = lam₀ x * lam₀ y - lam₀ y * lam₀ x := by
    intro x y
    rw [hlam₀, hlam₀, hlam₀, LieHom.map_lie, Ring.lie_def]
    simp only [map_sub, map_mul]
  obtain ⟨L, hL⟩ := LieAlgebra.exists_lieHom_of_semilinear j hj v v' hv lam₀ hlam
  -- the homomorphism from the series over the enveloping algebra
  obtain ⟨χ, hχ⟩ := FormalSeries.exists_algHom_of_algHom (UniversalEnvelopingAlgebra.lift k L)
  have hχι : ∀ x : g, χ (FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x))) = L x :=
    fun x => by rw [hχ, lift_ι_apply]
  -- the homomorphism back undoes `Ψ`
  have hχΨC : ∀ s : UniversalEnvelopingAlgebra k₀ g₀,
      χ (Ψ (FormalSeries.toPowerSeries.symm (PowerSeries.C s))) =
        Θ (ψ₀.symm (FormalSeries.toPowerSeries.symm (PowerSeries.C s))) := by
    intro s
    induction s using UniversalEnvelopingAlgebra.induction_on with
    | algebraMap c =>
      rw [hconst, hΨ, map_one, map_smul, map_one, map_smul, map_one, hΘ, map_one]
    | ι x => rw [hΨι, hχι, hL, hlam₀]
    | mul s s' hs hs' => simp only [map_mul, hs, hs']
    | add s s' hs hs' => simp only [map_add, hs, hs']
  have hχΨ : ∀ y : FormalSeries (UniversalEnvelopingAlgebra k₀ g₀), χ (Ψ y) = Θ (ψ₀.symm y) := by
    have key : χ.toRingHom.comp Ψ = Θ.comp ψ₀.symm.toRingEquiv.toRingHom := by
      refine FormalSeries.ringHom_ext_of_semilinear (scalarHom f a) (scalarHom_X f a)
        (fun r x => ?_) (fun r x => ?_) hχΨC
      · change χ (Ψ (r • x)) = scalarHom f a r • χ (Ψ x)
        rw [hΨ, map_smul]
      · change Θ (ψ₀.symm (r • x)) = scalarHom f a r • Θ (ψ₀.symm x)
        rw [map_smul, hΘ]
    exact fun y => DFunLike.congr_fun key y
  have h1 : χ.comp φ = AlgHom.id k⟦X⟧ (UhB k C (PowerSeries.C a * scalarHom f a t₀)) := by
    refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
    · rw [AlgHom.comp_apply, hφE, AlgHom.id_apply]
      change χ (Ψ (ψ₀ (E k₀ C t₀ i))) = _
      rw [hχΨ, AlgEquiv.symm_apply_apply, hΘE, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, hφF, AlgHom.id_apply]
      change χ (Ψ (ψ₀ (F k₀ C t₀ i))) = _
      rw [hχΨ, AlgEquiv.symm_apply_apply, hΘF, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, hφH, AlgHom.id_apply]
      change χ (Ψ (ψ₀ (H k₀ C t₀ i))) = _
      rw [hχΨ, AlgEquiv.symm_apply_apply, hΘH, AlgHom.id_apply]
  -- the other composite is the identity on constant series, hence everywhere
  have hφχC : ∀ s : UniversalEnvelopingAlgebra k g,
      φ (χ (FormalSeries.toPowerSeries.symm (PowerSeries.C s))) =
        FormalSeries.toPowerSeries.symm (PowerSeries.C s) := by
    have halg : ∀ c : k, φ (χ (FormalSeries.toPowerSeries.symm
        (PowerSeries.C (algebraMap k (UniversalEnvelopingAlgebra k g) c)))) =
          FormalSeries.toPowerSeries.symm
            (PowerSeries.C (algebraMap k (UniversalEnvelopingAlgebra k g) c)) := by
      intro c
      rw [FormalSeries.toPowerSeries_symm_C_algebraMap, AlgHom.commutes, AlgHom.commutes]
    have hι : ∀ x : g, φ (χ (FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x)))) =
        FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x)) := by
      intro x
      have hx : x ∈ Submodule.span k (Set.range v') := by
        rw [v'.span_eq]
        exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rw [hχι, ← hv, hL, hlam₀, hφΘ Θ hΘ hΘE hΘF hΘH, AlgEquiv.apply_symm_apply, hΨι]
      | zero => simp only [map_zero]
      | add x y _ _ hx hy => simp only [map_add, hx, hy]
      | smul c x _ hx =>
        rw [map_smul, Algebra.smul_def]
        simp only [map_mul, halg, hx]
    intro s
    induction s using UniversalEnvelopingAlgebra.induction_on with
    | algebraMap c => exact halg c
    | ι x => exact hι x
    | mul s s' hs hs' => simp only [map_mul, hs, hs']
    | add s s' hs hs' => simp only [map_add, hs, hs']
  have h2 : φ.comp χ = AlgHom.id k⟦X⟧ (FormalSeries (UniversalEnvelopingAlgebra k g)) := by
    have key : φ.toRingHom.comp χ.toRingHom =
        RingHom.id (FormalSeries (UniversalEnvelopingAlgebra k g)) := by
      refine FormalSeries.ringHom_ext_of_semilinear (RingHom.id k⟦X⟧) (c := 1)
        (by rw [RingHom.id_apply, one_mul]) (fun r x => ?_) (fun r x => rfl) hφχC
      change φ (χ (r • x)) = r • φ (χ x)
      rw [map_smul, map_smul]
    exact AlgHom.ext fun x => DFunLike.congr_fun key x
  exact ⟨AlgEquiv.ofAlgHom φ χ h2 h1, fun Θ' h1' h2' h3' h4' u => hφΘ Θ' h1' h2' h3' h4' u⟩

end UhB

end QuantumGroup
