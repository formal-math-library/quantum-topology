/-
A homeomorphism of a compact curve is isotopic to a diffeomorphism.
-/
import Canon.Lemmas.Topology.CircleIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleIndex
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnorientedCircles

/-!
# Homeomorphisms of compact curves are isotopic to diffeomorphisms

A compact smooth curve without boundary is a disjoint union of finitely many circles.  A
homeomorphism permutes the circles and is, on each of them, isotopic to the identity or to the
inversion, so it is isotopic to a local diffeomorphism.

## Main result

* `Manifold.exists_isotopy_diffeomorph_curve`
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Manifold

variable {C : Type} [TopologicalSpace C] [T2Space C] [CompactSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C]

/-- A compact curve without boundary is parametrised by finitely many circles: a homeomorphism
from `Fin n × Circle` that is a local diffeomorphism on every circle. -/
theorem exists_homeomorph_fin_prod_circle :
    ∃ (n : ℕ) (P : Fin n × Circle ≃ₜ C),
      ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z => P (i, z) := by
  obtain ⟨n, ⟨φ⟩⟩ := Canon.TQFT.exists_circlePower_diffeomorph_unoriented
    ({ carrier := C } : Canon.ClosedManifold 1)
  let φ' : (Canon.TQFT.circlePower n).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ C := φ
  have hl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞
      (φ' ∘ Canon.TQFT.circlePowerIncl n i) := fun i =>
    φ'.isLocalDiffeomorph.comp (Canon.TQFT.isLocalDiffeomorph_circlePowerIncl n i)
  have hp : Bijective fun q : Fin n × Circle => φ' (Canon.TQFT.circlePowerIncl n q.1 q.2) :=
    φ'.toEquiv.bijective.comp ⟨Canon.TQFT.circlePowerIncl_injective n, fun x => by
      obtain ⟨i, z, hz⟩ := Canon.TQFT.exists_circlePowerIncl x
      exact ⟨(i, z), hz⟩⟩
  exact ⟨n, (show Continuous (Equiv.ofBijective _ hp) from continuous_prod_of_discrete_left.2
    fun i => (hl i).contMDiff.continuous).homeoOfEquivCompactToT2, hl⟩

/-- **A homeomorphism of a compact curve is isotopic to a diffeomorphism.** -/
theorem exists_isotopy_diffeomorph_curve (b : C ≃ₜ C) :
    ∃ G : C(I × C, C), (∀ s, Bijective fun z => G (s, z)) ∧ (∀ z, G (0, z) = b z) ∧
      IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z => G (1, z) := by
  obtain ⟨n, P, hP⟩ := exists_homeomorph_fin_prod_circle (C := C)
  let Q : Fin n × Circle ≃ₜ Fin n × Circle := (P.trans b).trans P.symm
  have hconst : ∀ (R : Fin n × Circle ≃ₜ Fin n × Circle) i z, (R (i, z)).1 = (R (i, 1)).1 :=
    fun R i z => PreconnectedSpace.constant inferInstance
      (f := fun z => (R (i, z)).1) (by fun_prop)
  let μ : Fin n → Fin n := fun i => (Q (i, 1)).1
  have hμb : Bijective μ := by
    have hsurj : Surjective μ := fun j => ⟨(Q.symm (j, 1)).1, by
      rw [show μ (Q.symm (j, 1)).1 = (Q (Q.symm (j, 1))).1 from
        (hconst Q _ (Q.symm (j, 1)).2).symm, Q.apply_symm_apply]⟩
    exact ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  let θ : Fin n → Circle → Circle := fun i z => (Q (i, z)).2
  have hQ : ∀ i z, Q (i, z) = (μ i, θ i z) := fun i z => Prod.ext (hconst Q i z) rfl
  have hθc : ∀ i, Continuous (θ i) := fun i => by fun_prop
  have hθb : ∀ i, Bijective (θ i) := fun i => by
    refine ⟨fun z w h => (Prod.ext_iff.1 (Q.injective (a₁ := (i, z)) (a₂ := (i, w))
      (by rw [hQ, hQ, h]))).2, fun w => ?_⟩
    obtain ⟨⟨j, z⟩, hj⟩ := Q.surjective (μ i, w)
    rw [hQ] at hj
    obtain ⟨hji, hz⟩ := Prod.mk.inj hj
    obtain rfl : j = i := hμb.1 hji
    exact ⟨z, hz⟩
  choose ε hε G hGc hGb hG0 hG1 using fun i => Circle.exists_isotopy_zpow
    ((show Continuous (Equiv.ofBijective _ (hθb i)) from hθc i).homeoOfEquivCompactToT2)
  have hall : Continuous fun q : Fin n × I × Circle => G q.1 q.2.1 q.2.2 :=
    continuous_prod_of_discrete_left.2 hGc
  let F : I × C → C := fun q => P (μ (P.symm q.2).1, G (P.symm q.2).1 q.1 (P.symm q.2).2)
  have hF : Continuous F := by fun_prop
  refine ⟨⟨F, hF⟩, fun s => ?_, fun x => ?_, fun x => ?_⟩
  · suffices h : Bijective fun p : Fin n × Circle => (μ p.1, G p.1 s p.2) from
      (P.bijective.comp h).comp P.symm.bijective
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨i, z⟩ := p
      obtain ⟨j, w⟩ := q
      obtain ⟨hij, hzw⟩ := Prod.mk.inj h
      obtain rfl : i = j := hμb.1 hij
      exact Prod.ext rfl ((hGb i s).1 hzw)
    · obtain ⟨i, hi⟩ := hμb.2 p.1
      obtain ⟨z, hz⟩ := (hGb i s).2 p.2
      exact ⟨(i, z), Prod.ext hi hz⟩
  · obtain ⟨⟨i, z⟩, rfl⟩ := P.surjective x
    have h := congrArg P (hQ i z)
    simp only [Q, Homeomorph.trans_apply, P.apply_symm_apply] at h
    refine Eq.trans ?_ h.symm
    show P (μ (P.symm (P (i, z))).1, G (P.symm (P (i, z))).1 0 (P.symm (P (i, z))).2) = _
    rw [P.symm_apply_apply, hG0]
    rfl
  · obtain ⟨⟨i, z⟩, rfl⟩ := P.surjective x
    refine (hP i z).of_comp_right ?_
    have hpow : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z : Circle => z ^ ε i := by
      rcases hε i with h | h <;> rw [h]
      · rw [show (fun z : Circle => z ^ (1 : ℤ)) = id from funext zpow_one]
        exact (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
      · let inv : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
          { toEquiv := Equiv.inv Circle
            contMDiff_toFun := contMDiff_id.inv
            contMDiff_invFun := contMDiff_id.inv }
        rw [show (fun z : Circle => z ^ (-1 : ℤ)) = ⇑inv from funext zpow_neg_one]
        exact inv.isLocalDiffeomorph
    refine ((hpow z).comp (K := 𝓡 1) (P := C) (hP (μ i) _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)
    simp [F, hG1]

end Manifold
