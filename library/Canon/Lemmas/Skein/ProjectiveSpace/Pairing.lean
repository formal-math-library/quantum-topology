/-
Products of the skein algebra of the torus inside real projective three-space: the lower factor
only matters through its class in the open solid torus.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.TubeChart
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Products of the torus algebra in projective space

The torus chart `Skein.RP3.torusChart` sends the negative levels of the thickened torus into the
open solid torus `|w| < |z|` and the positive levels outside it.  In a product `x * y` of the
skein algebra of the torus the factor `y` lies at negative levels, so its image in projective
space lies in the open solid torus, while the image of `x` lies outside.  Hence the image of
`x * y` in the skein module of projective space depends on `y` only through the image of `y` in
the skein module of the open solid torus.

## Main definitions and results

* `Skein.RP3.lower`: the thickened torus pushed to the negative levels, as a map into the open
  solid torus; `Skein.RP3.contMDiff_lower`, `Skein.RP3.injective_lower`,
  `Skein.RP3.preserves_lower`.
* `Skein.RP3.exists_pairing`: the image of a product `x * y` in projective space is a bilinear
  function of `x` and of the image of `y` in the open solid torus.
* `Skein.RP3.map_torusChart_mul_eq_zero`: if `y` vanishes in the open solid torus, every product
  `x * y` vanishes in projective space.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-- The thickened torus pushed to the negative levels, as a map into the open solid torus:
`(x, t) ↦ torusChart (x, -e^{-t})`. -/
def lower (p : (Circle × Circle) × ℝ) : openSolidA :=
  ⟨torusChart (p.1, Height.down p.2),
    (torusChart_mem_openSolidA_iff p.1 _).2 (Height.down_neg p.2)⟩

/-- The lower half of the torus chart is smooth. -/
theorem contMDiff_lower : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ lower :=
  (ContMDiff.subtypeVal_comp_iff openSolidA lower).1
    (contMDiff_torusChart.comp (Height.contMDiff_prodMap_id Height.contDiff_down))

/-- The lower half of the torus chart is injective. -/
theorem injective_lower : Injective lower := by
  intro p q h
  have h' := Prod.ext_iff.1 (injective_torusChart (congrArg Subtype.val h))
  exact Prod.ext h'.1 (Height.injective_down h'.2)

/-- The lower half of the torus chart preserves orientation, for the orientation of the open
solid torus restricted from projective space. -/
theorem preserves_lower : (thickenedOrientation Surface.torusOrientation).Preserves
    (modelOrientation.restrictOpens openSolidA) lower := by
  intro x
  refine preservesAt_restrictOpens_of_comp (contMDiff_lower.mdifferentiableAt (by simp)) ?_
  exact (preserves_torusChart _).comp
    (thickenedOrientation_preserves_prodMap_id _ Height.differentiable_down
      Height.deriv_down_pos x)
    (contMDiff_torusChart.mdifferentiableAt (by simp))
    ((Height.contMDiff_prodMap_id Height.contDiff_down).mdifferentiableAt (by simp))

/-- The image in projective space of a product `x * y` of the skein algebra of the torus is a
bilinear function of `x` and of the image of `y` in the skein module of the open solid torus
`|w| < |z|`. -/
theorem exists_pairing (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ B : SkeinModule (thickenedOrientation Surface.torusOrientation) R A →ₗ[R]
        SkeinModule (modelOrientation.restrictOpens openSolidA) R A →ₗ[R]
          SkeinModule modelOrientation R A,
      ∀ x y, SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
          torusChart (x * y) =
        B x (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (modelOrientation.restrictOpens openSolidA) R A lower y) := by
  -- the upper half of the torus chart
  have hup : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (torusChart ∘ Prod.map id Height.up) :=
    contMDiff_torusChart.comp (Height.contMDiff_prodMap_id Height.contDiff_up)
  have hupinj : Injective (torusChart ∘ Prod.map id Height.up) :=
    injective_torusChart.comp (injective_id.prodMap Height.injective_up)
  have hupo : (thickenedOrientation Surface.torusOrientation).Preserves modelOrientation
      (torusChart ∘ Prod.map id Height.up) := fun x =>
    (preserves_torusChart _).comp
      (thickenedOrientation_preserves_prodMap_id _ Height.differentiable_up
        Height.deriv_up_pos x)
      (contMDiff_torusChart.mdifferentiableAt (by simp))
      ((Height.contMDiff_prodMap_id Height.contDiff_up).mdifferentiableAt (by simp))
  -- the upper half misses the open solid torus
  have hdisj : Disjoint (range (torusChart ∘ Prod.map id Height.up))
      (range (Subtype.val : openSolidA → Space)) := by
    rw [Subtype.range_coe_subtype]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ hp
    exact absurd ((torusChart_mem_openSolidA_iff p.1 _).1 hp) (not_lt.2 (Height.up_pos p.2).le)
  obtain ⟨B, hB⟩ := SkeinModule.exists_bilinear_union (R := R) (A := A) hup hupinj hupo
    (contMDiff_subtype_val (n := ∞) (U := openSolidA)) Subtype.val_injective
    (modelOrientation.restrictOpens_preserves openSolidA) hdisj
  refine ⟨B, ?_⟩
  -- both sides are bilinear: compare them on framed links
  have key : (SkeinAlgebra.mul Surface.torusOrientation R A).compr₂
      (SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
        torusChart) =
      B.compl₂ (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (modelOrientation.restrictOpens openSolidA) R A lower) := by
    refine SkeinModule.hom_ext _ R A fun L₁ => SkeinModule.hom_ext _ R A fun L₂ => ?_
    rw [LinearMap.compr₂_apply, LinearMap.compl₂_apply, SkeinAlgebra.mul_apply,
      SkeinAlgebra.mk_mul_mk,
      SkeinModule.map_mk contMDiff_torusChart injective_torusChart preserves_torusChart,
      SkeinModule.map_mk contMDiff_lower injective_lower preserves_lower]
    refine (hB L₁ _ _ ?_).symm
    rw [FramedLink.coe_map contMDiff_torusChart injective_torusChart preserves_torusChart,
      FramedLink.coe_map contMDiff_lower injective_lower preserves_lower,
      FramedLink.coe_stack, image_union, image_image, image_image, image_image]
    rfl
  intro x y
  exact LinearMap.congr_fun₂ key x y

/-- If an element `y` of the skein algebra of the torus vanishes in the skein module of the open
solid torus `|w| < |z|`, then every product `x * y` vanishes in the skein module of projective
space. -/
theorem map_torusChart_mul_eq_zero {R : Type*} [CommRing R] {A : Rˣ}
    {y : SkeinModule (thickenedOrientation Surface.torusOrientation) R A}
    (hy : SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (modelOrientation.restrictOpens openSolidA) R A lower y = 0)
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
      torusChart (x * y) = 0 := by
  obtain ⟨B, hB⟩ := exists_pairing R A
  rw [hB, hy, map_zero]

end Skein.RP3
