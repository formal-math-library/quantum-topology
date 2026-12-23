import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianLoop
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AbelianHom
import Canon.Other.Proofs.Lemmas.Manifold.Link.MeridianClasses
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery

/-!
# Classes on the complement of a link in space

A homomorphism on the first homology of the complement of a link in space is the combination of
the linking numbers with the components whose coefficients are its values on the meridians.

## Main results

* `Canon.Link.map_loopHomologyClass_eq_sum_linkingNumber`
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace Canon.Link

variable {A : Type*} [AddCommGroup A]

/-- A homomorphism on the first homology of the complement of a link in space is a combination of
the linking numbers with the components. -/
theorem exists_eq_sum_linkingNumber_smul (L : Link)
    (χ : singularHomology 1 ↥L.complement →+ A) :
    ∃ k : Fin L.numComponents → A, ∀ (c : C(Circle, ↥L.complement))
      (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ i, AreDisjointLoops γ (L.curve i)),
      (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = γ t) →
        χ (loopHomologyClass c) = ∑ i, Canon.linkingNumber (hγ i) • k i := by
  have := isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥L.complement)
  let φ : FundamentalGroup ↥L.complement x →* Multiplicative A :=
    { toFun := fun g => Multiplicative.ofAdd (χ (hurewiczHom x (abelianizedClass g)))
      map_one' := by
        rw [show abelianizedClass (1 : FundamentalGroup ↥L.complement x) = 0 from
          congrArg Additive.ofMul (map_one _), map_zero, map_zero]
        rfl
      map_mul' := fun a b => by
        rw [Hurewicz.abelianizedClass_mul, map_add, map_add]
        rfl }
  obtain ⟨k, hk⟩ := L.exists_eq_prod_zpow_angleHom x φ
  refine ⟨fun i => (k i).toAdd, fun c γ hγ hc => ?_⟩
  let l : Path (c 1) (c 1) := circlePath.map c.continuous
  let a := PathConnectedSpace.somePath x (c 1)
  let g : FundamentalGroup ↥L.complement x :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((a.trans l).trans a.symm))
  have h1 : φ g = Multiplicative.ofAdd (χ (loopHomologyClass c)) := by
    show Multiplicative.ofAdd (χ (hurewiczHom x (abelianizedClass g))) = _
    rw [hurewiczHom_conj a l]
    rfl
  have h2 : L.angleHom (L.complementMap x) (FundamentalGroup.map L.complementMap x g) =
      L.angleHom (L.complementMap (c 1)) (FundamentalGroup.map L.complementMap (c 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) := by
    refine Eq.trans ?_ (angleHom_trans_conj L (a.map L.complementMap.continuous)
      (l.map L.complementMap.continuous))
    refine congrArg _ (congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      ?_)
    show ((a.trans l).trans a.symm).map L.complementMap.continuous = _
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
  have h3 := L.isLinkingHom_angleHom (c 1) γ hγ l fun t => hc t
  have hsum : χ (loopHomologyClass c) = (∏ i, k i ^ (L.angleHom (L.complementMap x)
      (FundamentalGroup.map L.complementMap x g)).toAdd i).toAdd := by
    rw [← hk g, h1, toAdd_ofAdd]
  rw [hsum, h2, toAdd_prod]
  exact Finset.sum_congr rfl fun i _ => by rw [toAdd_zpow, h3 i]

/-- A meridian of a component, read as a periodic curve, is a loop disjoint from every
component. -/
theorem areDisjointLoops_of_isMeridianLoop (L : Link) {j : Fin L.numComponents}
    {μ : C(Circle, ↥L.imageᶜ)}
    (hμ : IsMeridianLoop (standardOrientation 3) L.image (L.curve j) univ μ)
    (i : Fin L.numComponents) :
    AreDisjointLoops (fun t : ℝ => (μ (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)))
      (L.curve i) := by
  obtain ⟨f, h1, -, -, -, -, h6⟩ := hμ
  refine ⟨?_, (L.smooth i).of_le (by simp), fun t => ?_, L.periodic i, fun s t e => ?_⟩
  · rw [show (fun t : ℝ => (μ (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3))) =
      fun t => f !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0] from funext fun t =>
        (h6 _).trans (by
          rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im])]
    exact ((contMDiff_iff_contDiff.1 fun y => (h1 y).contMDiffAt).of_le (by simp)).comp
      (contDiff_piLp' 2 fun m => by fin_cases m <;> simp <;> fun_prop)
  · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  · exact (μ (Circle.exp (2 * π * s))).2 (mem_iUnion.2 ⟨i, t, e.symm⟩)

/-- The coefficients are the values on positive meridians. -/
theorem map_loopHomologyClass_eq_sum_linkingNumber (L : Link)
    (χ : singularHomology 1 ↥L.complement →+ A) {μ : Fin L.numComponents → C(Circle, ↥L.complement)}
    (hμ : ∀ j, IsMeridianLoop (standardOrientation 3) L.image (L.curve j) univ (μ j))
    (c : C(Circle, ↥L.complement)) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ i, AreDisjointLoops γ (L.curve i))
    (hc : ∀ t : ℝ, (c (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = γ t) :
    χ (loopHomologyClass c) =
      ∑ i, Canon.linkingNumber (hγ i) • χ (loopHomologyClass (μ i)) := by
  classical
  obtain ⟨k, hk⟩ := L.exists_eq_sum_linkingNumber_smul χ
  rw [hk c γ hγ hc]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have hd := L.areDisjointLoops_of_isMeridianLoop (hμ j)
  rw [hk (μ j) _ hd fun _ => rfl, Finset.sum_eq_single j]
  · rw [linkingNumber_isMeridianLoop (hμ j) j (hd j), if_pos rfl, one_smul]
  · intro i _ hij
    rw [linkingNumber_isMeridianLoop (hμ j) i (hd i), if_neg hij, zero_smul]
  · simp

end Canon.Link

end
