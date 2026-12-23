/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Surface.SimpleElement
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.KernelCovering

/-!
# A finite covering whose homology is not spanned by lifts of simple closed curves

Let `K` be a normal subgroup of finite index of the fundamental group of a surface and `θ` a
nontrivial homomorphism of `K` to a commutative group that kills every power in `K` of a simple
element. In the covering of `K` every closed curve over a simple closed curve `c` is carried to a
power of a simple element, so the linear form on the first homology given by `θ` is nonzero and
vanishes on all such curves, in particular on the lifts of `c`.

## Main results

* `Surface.FiniteOrderSimple.exists_covering_monoidHom`: the statement on fundamental groups.
* `Surface.FiniteOrderSimple.exists_covering_homology`: the statement on first homology.
-/

noncomputable section

open Topology FundamentalGroup

namespace Surface.FiniteOrderSimple

/-- An element representing a closed curve `c ∘ δ` is the power, by the degree of `δ`, of an
element representing `c`. -/
theorem exists_eq_zpow_of_representsLoop_comp {X : Type*} [TopologicalSpace X] {x : X}
    {g : FundamentalGroup X x} (c : C(Circle, X)) (δ : C(Circle, Circle))
    (hg : RepresentsLoop g (c.comp δ)) :
    ∃ y : FundamentalGroup X x, RepresentsLoop y c ∧ g = y ^ Circle.degree δ := by
  obtain ⟨q, hq⟩ := hg
  set u := (Circle.fundamentalGroupEquiv (δ 1)).symm (Multiplicative.ofAdd 1) with hu
  have hrep : RepresentsLoop u (ContinuousMap.id Circle) := by
    rw [Circle.representsLoop_iff, hu, MulEquiv.apply_symm_apply, Circle.degree_id]
  have hδ : circleClass δ = u ^ Circle.degree δ := by
    refine (Circle.fundamentalGroupEquiv (δ 1)).injective ?_
    rw [Circle.fundamentalGroupEquiv_circleClass, map_zpow, hu, MulEquiv.apply_symm_apply,
      ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine ⟨(fundamentalGroupMulEquivOfPath q).symm (FundamentalGroup.map c (δ 1) u),
    (representsLoop_mulEquivOfPath_iff q).1 ?_, (fundamentalGroupMulEquivOfPath q).injective ?_⟩
  · rw [MulEquiv.apply_symm_apply]
    exact hrep.map c
  · refine Eq.trans (b := FundamentalGroup.map c (δ 1) (circleClass δ)) hq ?_
    rw [hδ, map_zpow, map_zpow, MulEquiv.apply_symm_apply]

/-- A closed curve that runs inside an embedded circle factors through it. -/
theorem exists_comp_eq_of_range_subset {X : Type*} [TopologicalSpace X] {c f : C(Circle, X)}
    (hc : IsEmbedding c) (hf : ∀ z, f z ∈ Set.range c) : ∃ δ : C(Circle, Circle), c.comp δ = f := by
  choose δ hδ using hf
  refine ⟨⟨δ, hc.continuous_iff.2 ?_⟩, ContinuousMap.ext hδ⟩
  rw [show (c : Circle → X) ∘ δ = f from funext hδ]
  exact f.continuous

variable {S : Type} [TopologicalSpace S] {g n p : ℕ}

/-- **The covering of a character killing simple powers.** The covering of `K` carries a
nontrivial homomorphism of its fundamental group that kills every closed curve lying over an
essential embedded circle. -/
theorem exists_covering_monoidHom (hS : IsOfType S g n p) (x : S)
    (K : Subgroup (FundamentalGroup S x)) [K.Normal] [K.FiniteIndex] {A : Type*} [AddCommGroup A]
    (θ : K →* Multiplicative A) (hθ : θ ≠ 1)
    (hs : ∀ y, IsSimpleElement y → ∀ (m : ℤ) (hm : y ^ m ∈ K), θ ⟨y ^ m, hm⟩ = 1) :
    ∃ (E : Type) (_ : TopologicalSpace E) (Q : Type) (_ : Group Q) (_ : Finite Q)
      (_ : MulAction Q E) (q : E → S), IsQuotientCoveringMap q Q ∧ PathConnectedSpace E ∧
      ∃ (e : E) (Θ : FundamentalGroup E e →* Multiplicative A), Θ ≠ 1 ∧
        ∀ c : C(Circle, S), IsEmbedding c → ¬ c.Nullhomotopic → ∀ γ : C(Circle, E),
          (∀ z, q (γ z) ∈ Set.range c) → ∀ d, RepresentsLoop d γ → Θ d = 1 := by
  obtain ⟨E, tE, aE, q, hq, ⟨e, he⟩, hx, φ, hE, hφ⟩ := hS.exists_covering_mulEquiv_ker x
    (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
  let ι : FundamentalGroup E e →* K :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).toMonoidHom.comp φ.toMonoidHom
  refine ⟨E, tE, _, inferInstance, inferInstance, aE, q, hq, hE, e, θ.comp ι, ?_, ?_⟩
  · intro h
    refine hθ (MonoidHom.ext fun k => ?_)
    obtain ⟨d, hd⟩ : ∃ d, ι d = k :=
      ⟨φ.symm ((MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).symm k), by simp [ι]⟩
    rw [← hd]
    exact DFunLike.congr_fun h d
  · intro c hc hn γ hγ d hd
    obtain ⟨δ, hδ⟩ := exists_comp_eq_of_range_subset (f := ContinuousMap.comp ⟨q, hq.continuous⟩ γ)
      hc hγ
    have hrep : RepresentsLoop ((ι d : FundamentalGroup S x)) (c.comp δ) := by
      rw [hδ]
      show RepresentsLoop ((φ d : FundamentalGroup S x)) _
      rw [hφ d]
      have key : ∀ (f : C(E, S)) {y : S} (h : f e = y),
          RepresentsLoop (mapOfEq f h d) (f.comp γ) := by
        intro f y h
        subst h
        rw [Hurewicz.mapOfEq_rfl]
        exact hd.map f
      exact key _ hx
    obtain ⟨y, hy, hyd⟩ := exists_eq_zpow_of_representsLoop_comp c δ hrep
    obtain ⟨l, ℓ, h1, h2, h3⟩ := representsLoop_iff_exists_homotopic.1 hy
    have hsimple : IsSimpleElement y :=
      ⟨fun h => hn (hy.eq_one_iff_nullhomotopic.1 h), l, ℓ, c, h1, h2, h3, hc⟩
    show θ (ι d) = 1
    rw [show ι d = ⟨y ^ Circle.degree δ, hyd ▸ (ι d).2⟩ from Subtype.ext hyd]
    exact hs y hsimple _ _

/-- **Lifts of simple closed curves do not span the homology.** The covering of `K` carries a
nonzero homomorphism on first integral homology that vanishes on the class of every closed curve
lying over an essential embedded circle. -/
theorem exists_covering_homology (hS : IsOfType S g n p) (x : S)
    (K : Subgroup (FundamentalGroup S x)) [K.Normal] [K.FiniteIndex] {A : Type} [AddCommGroup A]
    (θ : K →* Multiplicative A) (hθ : θ ≠ 1)
    (hs : ∀ y, IsSimpleElement y → ∀ (m : ℤ) (hm : y ^ m ∈ K), θ ⟨y ^ m, hm⟩ = 1) :
    ∃ (E : Type) (_ : TopologicalSpace E) (Q : Type) (_ : Group Q) (_ : Finite Q)
      (_ : MulAction Q E) (q : E → S), IsQuotientCoveringMap q Q ∧ PathConnectedSpace E ∧
      ∃ Θ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of E) →+ A, Θ ≠ 0 ∧
        ∀ c : C(Circle, S), IsEmbedding c → ¬ c.Nullhomotopic → ∀ γ : C(Circle, E),
          (∀ z, q (γ z) ∈ Set.range c) →
            Θ (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) (γ 1)
              (Additive.ofMul (circleClass γ))) = 0 := by
  obtain ⟨E, tE, Q, _, _, _, q, hq, hE, e, Θ, hΘ, hkill⟩ := exists_covering_monoidHom hS x K θ hθ hs
  let H := Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) e
  let L := (MonoidHom.toAdditiveLeft (Abelianization.lift Θ)).comp H.symm.toAddMonoidHom
  have happ : ∀ d, L (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) e
      (Additive.ofMul d)) = Multiplicative.toAdd (Θ d) := by
    intro d
    rw [← Hurewicz.hurewiczAddEquiv_apply]
    simp [L, H]
  refine ⟨E, tE, Q, inferInstance, inferInstance, inferInstance, q, hq, hE, L, ?_, ?_⟩
  · intro h
    refine hΘ (MonoidHom.ext fun d => Multiplicative.toAdd.injective ?_)
    rw [← happ, h]
    rfl
  · intro c hc hn γ hγ
    obtain ⟨σ⟩ : Joined e (γ 1) := PathConnectedSpace.joined e (γ 1)
    have hd : RepresentsLoop ((fundamentalGroupMulEquivOfPath σ).symm (circleClass γ)) γ :=
      ⟨σ, MulEquiv.apply_symm_apply _ _⟩
    have h := Hurewicz.loopClass_fundamentalGroupMulEquivOfPath
      (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) σ
      (Additive.ofMul ((fundamentalGroupMulEquivOfPath σ).symm (circleClass γ)))
    rw [toMul_ofMul, MulEquiv.apply_symm_apply] at h
    rw [h, happ, hkill c hc hn γ hγ _ hd, toAdd_one]

end Surface.FiniteOrderSimple
