import Canon.Other.Proofs.Lemmas.Manifold.Link.MeridianClasses
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AbelianHom

/-!
# Linking numbers as classes on the complement of a link in the sphere

The linking number with one component is a homomorphism on the first homology of the complement
of the link in the three-sphere.

## Main results

* `Canon.Link.exists_hom_linkingNumber`
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace Canon.Link

/-- The linking number with a component extends to the first homology of the complement of the
link in the sphere. -/
theorem exists_hom_linkingNumber (L : Link) (i : Fin L.numComponents) :
    ∃ χ : singularHomology 1 ↥(L.sphereImage)ᶜ →+ ℤ,
      ∀ (c : C(Circle, ↥L.complement)) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
        (hγ : AreDisjointLoops γ (L.curve i)),
        (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = γ t) →
          χ (loopHomologyClass (L.complementMap.comp c)) = Canon.linkingNumber hγ := by
  have := L.pathConnectedSpace_compl_sphereImage
  obtain ⟨w₀⟩ := (inferInstance : Nonempty ↥(L.sphereImage)ᶜ)
  let φ : Additive (Abelianization (FundamentalGroup ↥(L.sphereImage)ᶜ w₀)) →+
      (Fin L.numComponents → ℤ) :=
    AddMonoidHom.mk' (fun a => (Abelianization.lift (L.angleHom w₀) a.toMul).toAdd) fun a b => by
      rw [toMul_add, map_mul, toAdd_mul]
  let H := AddEquiv.ofBijective (hurewiczHom w₀) (EulerSpider.bijective_hurewiczHom (x := w₀))
  refine ⟨(Pi.evalAddMonoidHom (fun _ => ℤ) i).comp (φ.comp H.symm.toAddMonoidHom),
    fun c γ hγ hc => ?_⟩
  have hdis : ∀ j, AreDisjointLoops γ (L.curve j) := fun j =>
    ⟨hγ.contDiff_left, (L.smooth j).of_le (by simp), hγ.periodic_left, L.periodic j,
      fun s t e => (c (Circle.exp (2 * π * s))).2 (mem_iUnion.2 ⟨j, t, e.symm.trans (hc s).symm⟩)⟩
  let l : Path (c 1) (c 1) := circlePath.map c.continuous
  let lS := l.map L.complementMap.continuous
  let a := PathConnectedSpace.somePath w₀ (L.complementMap (c 1))
  let g : FundamentalGroup ↥(L.sphereImage)ᶜ w₀ :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((a.trans lS).trans a.symm))
  have h1 : H.symm (loopHomologyClass (L.complementMap.comp c)) = abelianizedClass g := by
    refine H.symm_apply_eq.2 ?_
    show _ = hurewiczHom w₀ (abelianizedClass g)
    rw [hurewiczHom_conj]
    rfl
  show φ (H.symm (loopHomologyClass (L.complementMap.comp c))) i = _
  rw [h1]
  show (L.angleHom w₀ g).toAdd i = _
  rw [angleHom_trans_conj]
  exact L.isLinkingHom_angleHom (c 1) γ hdis l (fun t => hc t) i

end Canon.Link

end
