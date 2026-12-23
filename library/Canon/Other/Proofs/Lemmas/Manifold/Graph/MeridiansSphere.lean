import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.SmoothLoop
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians

/-!
# The meridians of a graph of space generate in the three-sphere

A loop in the complement of the image in the sphere of a closed graph of space moves off infinity,
so the meridians of the strands that lie in space generate the first homology of that complement
too.

## Main results

* `Canon.surjective_singularHomologyMap_toSphereThree`
* `Canon.EmbeddedRibbonGraph.hom_ext_meridians_sphere`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The complement of a compact set in space as part of the complement of its image in the
sphere. -/
def complToSphereThree (K : Set E3) : C(↥Kᶜ, ↥(toSphereThree '' K)ᶜ) :=
  ⟨fun x => ⟨toSphereThree x.1, fun h => x.2 (toSphereThree_injective.mem_set_image.1 h)⟩,
    (continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _⟩

/-- The first homology of the complement in the sphere of a compact set of space comes from the
complement in space. -/
theorem surjective_singularHomologyMap_toSphereThree {K : Set E3} (hK : IsCompact K)
    (hc : IsPathConnected Kᶜ) : Surjective (singularHomologyMap 1 (complToSphereThree K)) := by
  have := pathConnectedSpace_compl_image_toSphereThree hK hc
  obtain ⟨x, hx⟩ := hc.nonempty
  intro z
  obtain ⟨a, rfl⟩ := (EulerSpider.bijective_hurewiczHom
    (x := complToSphereThree K ⟨x, hx⟩)).2 z
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  obtain ⟨p₀, rfl⟩ : ∃ p₀, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p₀) = g :=
    Quotient.inductionOn g fun p => ⟨p, rfl⟩
  obtain ⟨γ, hγ, hγp, hγU, q, hq, hpq⟩ := exists_contDiff_loop
    (hK.image continuous_toSphereThree).isClosed.isOpen_compl
    (x := complToSphereThree K ⟨x, hx⟩) (toSphereThree_ne_northPole _) p₀
  have hγK : ∀ t, γ t ∈ Kᶜ := fun t h => hγU t (mem_image_of_mem _ h)
  have hγ0 : γ 0 = x := toSphereThree_injective ((hq 0).symm.trans
    (congrArg Subtype.val q.source))
  let p : Path (⟨x, hx⟩ : ↥Kᶜ) ⟨x, hx⟩ :=
    { toFun := fun t => ⟨γ t, hγK t⟩
      continuous_toFun := (hγ.continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext hγ0
      target' := Subtype.ext (by simpa [hγ0] using hγp 0) }
  refine ⟨hurewiczHom _ (abelianizedClass (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk p))), ?_⟩
  rw [singularHomologyMap_hurewiczHom_loop, Path.Homotopic.Quotient.eq.2 hpq]
  refine congrArg (fun l => hurewiczHom _ (abelianizedClass (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk l)))) (Path.ext (funext fun t => Subtype.ext ?_))
  exact (hq t).symm

namespace EmbeddedRibbonGraph

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) E3)

/-- Two homomorphisms on the first homology of the complement in the sphere of the image of a
closed graph of space that agree on the meridians in space of its strands are equal. -/
theorem hom_ext_meridians_sphere (hT : T.numEnds = 0) {A : Type*} [AddCommGroup A]
    {χ χ' : singularHomology 1 ↥(toSphereThree '' T.image)ᶜ →+ A}
    (h : ∀ e (γ : C(Circle, ↥T.imageᶜ)),
      IsMeridianLoop (standardOrientation 3) T.image (T.curve e) (T.domain e) γ →
        χ (loopHomologyClass ((complToSphereThree T.image).comp γ)) =
          χ' (loopHomologyClass ((complToSphereThree T.image).comp γ))) : χ = χ' := by
  have key : χ.comp (singularHomologyMap 1 (complToSphereThree T.image)) =
      χ'.comp (singularHomologyMap 1 (complToSphereThree T.image)) :=
    T.hom_ext_meridians hT fun e γ hγ => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass]
      exact h e γ hγ
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨w, rfl⟩ := surjective_singularHomologyMap_toSphereThree T.isCompact_image
    T.isPathConnected_compl_image z
  exact DFunLike.congr_fun key w

end EmbeddedRibbonGraph

end Canon

end
