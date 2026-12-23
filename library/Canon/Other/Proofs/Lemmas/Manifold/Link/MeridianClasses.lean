import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider

/-!
# The meridians of a link generate the homology of its complement in the sphere

A homomorphism on the first homology of the complement of a link in the three-sphere is known
from its values on the meridians of the components.

## Main results

* `Canon.Link.IsOpenTubeFamily.hom_ext_meridians`
-/

noncomputable section

open Set
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- A based loop `c l c⁻¹` has the class of the loop `l` based at its own point. -/
theorem hurewiczHom_conj {x y : X} (c : Path x y) (l : Path y y) :
    hurewiczHom x (abelianizedClass (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm)))) =
      hurewiczHom y (abelianizedClass (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk l))) := by
  refine EulerChain.homologyClassHom_injective ?_
  rw [EulerSpider.homologyClassHom_hurewiczHom, EulerSpider.homologyClassHom_hurewiczHom,
    Hurewicz.toOpcycles_abelianizedClass, Hurewicz.toOpcycles_abelianizedClass,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  show Hurewicz.quotientClass _ = Hurewicz.quotientClass (Path.Homotopic.Quotient.mk l)
  rw [Hurewicz.quotientClass_trans, Hurewicz.quotientClass_trans, Hurewicz.quotientClass_symm]
  abel

namespace Link.IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- Two homomorphisms on the homology of the complement of a link in the sphere that agree on the
meridians of all components are equal. -/
theorem hom_ext_meridians (hτ : L.IsOpenTubeFamily τ) {A : Type*} [AddCommGroup A]
    {ω₁ ω₂ : singularHomology 1 ↥(L.sphereImage)ᶜ →+ A}
    (h : ∀ i (γ : C(Circle, ↥(L.sphereImage)ᶜ)),
      IsMeridianLoop (ManifoldOrientation.sphere 3) L.sphereImage
          (fun t => toSphereThree (L.curve i t)) univ γ →
        ω₁ (loopHomologyClass γ) = ω₂ (loopHomologyClass γ)) : ω₁ = ω₂ := by
  have := L.pathConnectedSpace_compl_sphereImage
  obtain ⟨w₀⟩ := (inferInstance : Nonempty ↥(L.sphereImage)ᶜ)
  obtain ⟨μ, hμ, hgen⟩ := hτ.exists_meridianLoops w₀
  let d : FundamentalGroup ↥(L.sphereImage)ᶜ w₀ →* Multiplicative A :=
    { toFun := fun g => Multiplicative.ofAdd ((ω₁ - ω₂) (hurewiczHom w₀ (abelianizedClass g)))
      map_one' := by
        rw [show abelianizedClass (1 : FundamentalGroup ↥(L.sphereImage)ᶜ w₀) = 0 from
          congrArg Additive.ofMul (map_one _), map_zero, map_zero]
        rfl
      map_mul' := fun a b => by
        rw [Hurewicz.abelianizedClass_mul, map_add, map_add]
        rfl }
  have hd : d = 1 := hgen _ d fun k => by
    obtain ⟨ε, γ, hε, ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩, hγ⟩ :=
      hτ.exists_isMeridianLoop_tube k
    -- the same circle in the sphere is a meridian there
    have hmem : ∀ w, toSphereThree (γ w).1 ∈ (L.sphereImage)ᶜ := fun w => by
      rintro ⟨q, hq, e⟩
      exact (γ w).2 (toSphereThree_injective e ▸ hq)
    let γS : C(Circle, ↥(L.sphereImage)ᶜ) :=
      ⟨fun w => ⟨toSphereThree (γ w).1, hmem w⟩,
        (continuous_toSphereThree.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk hmem⟩
    have hγS : IsMeridianLoop (ManifoldOrientation.sphere 3) L.sphereImage
        (fun t => toSphereThree (L.curve k t)) univ γS := by
      refine ⟨toSphereThree ∘ φ, fun x => ?_, toSphereThree_injective.comp hinj, ?_, fun x => ?_,
        ⟨s, hs, hsc, fun z => ⟨mem_univ _, congrArg toSphereThree (hsa z).2⟩⟩,
        fun w => congrArg toSphereThree (hw w)⟩
      · exact IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := SphereThree) (hloc x)
          (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
      · exact IsOrientationPreserving.comp preservesOrientationAt_toSphereThree hor
          (fun y => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree y).mdifferentiableAt
            (by simp))
          fun y => (hloc y).mdifferentiableAt (by simp)
      · exact (toSphereThree_injective.mem_set_image).trans (hK x)
    obtain ⟨y, c, l, hl, hμk⟩ := hμ k
    let ζ : C(Circle, ↥(L.sphereImage)ᶜ) :=
      if ε = 1 then γS else γS.comp ⟨fun w => w⁻¹, continuous_inv⟩
    have hζ : ∀ t : I, ζ (Circle.exp (2 * Real.pi * t)) = l t := fun t => by
      refine Subtype.ext ?_
      rw [hl t]
      rcases hε with rfl | rfl
      · simp only [ζ, if_pos]
        show toSphereThree (γ _).1 = _
        rw [hγ]
        simp [unitPoint, Circle.coe_exp]
      · simp only [ζ, show ¬((-1 : ℝ) = 1) by norm_num, if_false]
        show toSphereThree (γ (Circle.exp (2 * Real.pi * t))⁻¹).1 = _
        rw [hγ, Circle.coe_inv_eq_conj]
        simp [unitPoint, Circle.coe_exp]
    have hzero : (ω₁ - ω₂) (loopHomologyClass ζ) = 0 := by
      have h0 : (ω₁ - ω₂) (loopHomologyClass γS) = 0 := by
        rw [AddMonoidHom.sub_apply, h k γS hγS, sub_self]
      simp only [ζ]
      split_ifs
      · exact h0
      · rw [loopHomologyClass_inv, map_neg, h0, neg_zero]
    have hclass : hurewiczHom w₀ (abelianizedClass (μ k)) = loopHomologyClass ζ := by
      rw [hμk, hurewiczHom_conj]
      obtain rfl : ζ 1 = y := by simpa using (hζ 0).trans l.source
      refine congrArg (fun g => hurewiczHom (ζ 1) (abelianizedClass g)) ?_
      refine congrArg (Quotient.mk _) (Path.ext (funext fun t => ?_))
      exact (hζ t).symm
    show Multiplicative.ofAdd _ = 1
    rw [hclass, hzero]
    rfl
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨a, rfl⟩ := (EulerSpider.bijective_hurewiczHom (x := w₀)).2 z
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  have := congrArg Multiplicative.toAdd (DFunLike.congr_fun hd g)
  exact sub_eq_zero.1 this

end Link.IsOpenTubeFamily

end Canon

end
