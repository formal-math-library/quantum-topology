import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AbelianHom
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class

/-!
# Null-homologous curves in the complement of a link

The linking numbers with the components detect the abelianised group of a link: a closed curve
off the link is null-homologous in the complement, in space or in the three-sphere, exactly when
it links no component.

## Main results

* `Canon.Link.isNullHomologousCurve_iff_linkingNumber`
* `Canon.Link.isNullHomologousCurve_complementMap_iff_linkingNumber`
-/

noncomputable section

open Real

namespace Canon.Link

variable (L : Link) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
  (hγ : ∀ i, AreDisjointLoops γ (L.curve i)) (q : C(Circle, ↥L.complement))
  (hq : ∀ t : ℝ, (q (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = γ t)

include hq in
/-- The linking homomorphism takes the linking numbers on the class of a curve. -/
theorem angleHom_curveClass (i : Fin L.numComponents) :
    (L.angleHom (L.complementMap (q 1))
      (FundamentalGroup.map L.complementMap (q 1) (curveClass q))).toAdd i =
        Canon.linkingNumber (hγ i) :=
  L.isLinkingHom_angleHom (q 1) γ hγ (circlePath.map q.continuous) (fun t => hq t) i

include hq in
/-- A closed curve that is null-homologous in the complement of a link in the three-sphere links
none of its components. -/
theorem linkingNumber_eq_zero_of_isNullHomologousCurve
    (h : IsNullHomologousCurve (L.complementMap.comp q)) (i : Fin L.numComponents) :
    Canon.linkingNumber (hγ i) = 0 := by
  have h' : Abelianization.lift (L.angleHom (L.complementMap (q 1)))
      (Abelianization.of (curveClass (L.complementMap.comp q))) = 1 := by
    rw [show Abelianization.of (curveClass (L.complementMap.comp q)) = 1 from h, map_one]
  rw [Abelianization.lift_apply_of] at h'
  rw [← L.angleHom_curveClass hγ q hq i]
  exact congrFun (congrArg Multiplicative.toAdd h') i

include hq in
/-- A closed curve off a link in space is null-homologous in the complement exactly when it links
no component. -/
theorem isNullHomologousCurve_iff_linkingNumber :
    IsNullHomologousCurve q ↔ ∀ i, Canon.linkingNumber (hγ i) = 0 := by
  refine ⟨fun h => L.linkingNumber_eq_zero_of_isNullHomologousCurve hγ q hq (h.comp _), fun h => ?_⟩
  obtain ⟨k, hk⟩ := L.exists_eq_prod_zpow_angleHom (q 1) Abelianization.of
  show Additive.ofMul (Abelianization.of (curveClass q)) = 0
  rw [hk, Finset.prod_eq_one fun i _ => ?_]
  · rfl
  · rw [L.angleHom_curveClass hγ q hq i, h i, zpow_zero]

include hq in
/-- A closed curve off a link in space is null-homologous in the complement in the three-sphere
exactly when it links no component. -/
theorem isNullHomologousCurve_complementMap_iff_linkingNumber :
    IsNullHomologousCurve (L.complementMap.comp q) ↔ ∀ i, Canon.linkingNumber (hγ i) = 0 :=
  ⟨L.linkingNumber_eq_zero_of_isNullHomologousCurve hγ q hq,
    fun h => ((L.isNullHomologousCurve_iff_linkingNumber hγ q hq).2 h).comp _⟩

end Canon.Link
