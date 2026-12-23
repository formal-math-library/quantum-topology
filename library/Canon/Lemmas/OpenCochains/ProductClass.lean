/-
The Thom class and the Euler class of a sum of two line bundles.
-/
import Canon.Lemmas.OpenCochains.QuadAtlas
import Canon.Lemmas.OpenCochains.ZeroSection

/-!
# The Euler class of a sum of two line bundles

Let a plane bundle `W → B` map to two line bundles so that on every fibre, in suitable linear
coordinates, the two maps are non-zero multiples of the two coordinates.  Then its Thom class is
the product of the pull-backs of the two Thom classes, and its Euler class is the cup product of
the two Euler classes.

## Main results

* `OpenCochains.triadCupProduct_eq_thomClass`, `OpenCochains.eulerClass_eq_cup`.
-/

open AlgebraicTopology Set

namespace OpenCochains

variable {R : Type} [CommRing R] {B W W₀ W₁ B₀ B₁ : Type} [TopologicalSpace B]
  [TopologicalSpace W] [TopologicalSpace W₀] [TopologicalSpace W₁] [TopologicalSpace B₀]
  [TopologicalSpace B₁] {q : C(W, B)} {q₀ : C(W₀, B₀)} {q₁ : C(W₁, B₁)} {D : Set W} {D₀ : Set W₀}
  {D₁ : Set W₁} (A : QuadAtlas q D) (A₀ : LineAtlas q₀ D₀) (A₁ : LineAtlas q₁ D₁)

/-- Two maps to line bundles split the plane bundle. -/
def IsSplit (P₀ : C(W, W₀)) (P₁ : C(W, W₁)) : Prop :=
  ∀ (i : ℕ) (x : ↥(A.U i)), ∃ L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), Function.Injective L ∧
    (∃ (j : ℕ) (y : ↥(A₀.U j)) (g : ℂ), g ≠ 0 ∧
      ∀ z, P₀ (A.fibre i x (L z)) = A₀.fibre j y (g * z.1)) ∧
    ∃ (j : ℕ) (y : ↥(A₁.U j)) (g : ℂ), g ≠ 0 ∧
      ∀ z, P₁ (A.fibre i x (L z)) = A₁.fibre j y (g * z.2)

variable {A A₀ A₁} {P₀ : C(W, W₀)} {P₁ : C(W, W₁)}

/-- The pull-back of a Thom class along a fibre in split coordinates. -/
theorem map_coordinate_thomClass {j : ℕ} {y : ↥(A₀.U j)} {g : ℂ} (hg : g ≠ 0) {F : C(ℂ × ℂ, W₀)}
    {π : C(ℂ × ℂ, ℂ)} (hF : ∀ z, F z = A₀.fibre j y (g * π z)) {S : Set (ℂ × ℂ)}
    (hπ : MapsTo π S ({0}ᶜ : Set ℂ)) (hS : MapsTo F S D₀) :
    relativeCohomology.map R R 2 F hS (A₀.thomClass R) =
      relativeCohomology.map R R 2 π hπ (complexClass R) := by
  have hm : MapsTo ((A₀.fibre j y).comp (scalarMap g)) ({0}ᶜ : Set ℂ) D₀ :=
    (A₀.mapsTo_fibre j y).comp (mapsTo_scalarMap hg)
  have hm' : MapsTo (((A₀.fibre j y).comp (scalarMap g)).comp π) S D₀ := fun _ hz => hm (hπ hz)
  rw [relativeCohomology.map_congr R R 2 hS hm' (ContinuousMap.ext hF),
    ← relativeCohomology.map_map R R 2 _ _ hm hπ,
    ← relativeCohomology.map_map R R 2 _ _ (A₀.mapsTo_fibre j y) (mapsTo_scalarMap hg),
    A₀.map_fibre_thomClass, map_mul_complexClass R hg]

variable (hsplit : IsSplit A A₀ A₁ P₀ P₁)
  (h₀ : IsOpen (Subtype.val ⁻¹' (P₀ ⁻¹' D₀) : Set ↥(P₀ ⁻¹' D₀ ∪ P₁ ⁻¹' D₁)))
  (h₁ : IsOpen (Subtype.val ⁻¹' (P₁ ⁻¹' D₁) : Set ↥(P₀ ⁻¹' D₀ ∪ P₁ ⁻¹' D₁)))
  (hD : MapsTo (ContinuousMap.id W) D (P₀ ⁻¹' D₀ ∪ P₁ ⁻¹' D₁))

include hsplit

/-- **The Thom class of a sum is the product of the Thom classes.** -/
theorem triadCupProduct_eq_thomClass :
    relativeCohomology.map R R (2 + 2) (ContinuousMap.id W) hD
        (triadCupProduct (LinearMap.mul R R) h₀ h₁
          (relativeCohomology.map R R 2 P₀ (mapsTo_preimage P₀ D₀) (A₀.thomClass R))
          (relativeCohomology.map R R 2 P₁ (mapsTo_preimage P₁ D₁) (A₁.thomClass R))) =
      A.thomClass R := by
  refine A.eq_thomClass fun i x => ?_
  obtain ⟨L, hL, ⟨j₀, y₀, g₀, hg₀, e₀⟩, ⟨j₁, y₁, g₁, hg₁, e₁⟩⟩ := hsplit i x
  obtain ⟨M, hM⟩ : ∃ M : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), ∀ z, L (M z) = z := by
    let Le := LinearEquiv.ofBijective L.toLinearMap
      ⟨hL, LinearMap.injective_iff_surjective.1 hL⟩
    exact ⟨LinearMap.toContinuousLinearMap Le.symm.toLinearMap, fun z => Le.apply_symm_apply z⟩
  have hMi : Function.Injective M := Function.LeftInverse.injective hM
  have hF : MapsTo ((A.fibre i x).comp (L : C(ℂ × ℂ, ℂ × ℂ))) offQuad D := fun _ hz =>
    A.mapsTo_fibre i x (mapsTo_linear_offQuad hL hz)
  have e : (A.fibre i x) = ((A.fibre i x).comp (L : C(ℂ × ℂ, ℂ × ℂ))).comp
      (M : C(ℂ × ℂ, ℂ × ℂ)) := ContinuousMap.ext fun z => congrArg _ (hM z).symm
  have hF' : MapsTo (((A.fibre i x).comp (L : C(ℂ × ℂ, ℂ × ℂ))).comp
      (M : C(ℂ × ℂ, ℂ × ℂ))) offQuad D := fun _ hz => hF (mapsTo_linear_offQuad hMi hz)
  rw [relativeCohomology.map_congr R R 4 (A.mapsTo_fibre i x) hF' e,
    ← relativeCohomology.map_map R R 4 _ _ hF (mapsTo_linear_offQuad hMi)]
  refine Eq.trans ?_ (map_linear_quadClass R hMi (mapsTo_linear_offQuad hMi))
  refine congrArg _ ?_
  have hS : ∀ z : ℂ × ℂ, z.1 ≠ 0 → (A.fibre i x).comp (L : C(ℂ × ℂ, ℂ × ℂ)) z ∈ P₀ ⁻¹' D₀ :=
    fun z hz => by
      change P₀ (A.fibre i x (L z)) ∈ D₀
      rw [e₀]
      exact A₀.mapsTo_fibre j₀ y₀ (mul_ne_zero hg₀ hz)
  have hT : ∀ z : ℂ × ℂ, z.2 ≠ 0 → (A.fibre i x).comp (L : C(ℂ × ℂ, ℂ × ℂ)) z ∈ P₁ ⁻¹' D₁ :=
    fun z hz => by
      change P₁ (A.fibre i x (L z)) ∈ D₁
      rw [e₁]
      exact A₁.mapsTo_fibre j₁ y₁ (mul_ne_zero hg₁ hz)
  have hfst := isOpen_preimage_fst_of_isOpen (Y := ℂ) (isOpen_compl_singleton (x := (0 : ℂ)))
    ({0}ᶜ : Set ℂ)
  have hsnd := isOpen_preimage_snd_of_isOpen (X := ℂ) ({0}ᶜ : Set ℂ)
    (isOpen_compl_singleton (x := (0 : ℂ)))
  let F := (ContinuousMap.id W).comp ((A.fibre i x).comp (L : C(ℂ × ℂ, ℂ × ℂ)))
  have hc : MapsTo F offQuad (P₀ ⁻¹' D₀ ∪ P₁ ⁻¹' D₁) := fun _ hz => hD (hF hz)
  have hfS : MapsTo F (Prod.fst ⁻¹' ({0}ᶜ : Set ℂ)) (P₀ ⁻¹' D₀) := hS
  have hfT : MapsTo F (Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) (P₁ ⁻¹' D₁) := hT
  have c₀ : relativeCohomology.map R R 2 F hfS
      (relativeCohomology.map R R 2 P₀ (mapsTo_preimage P₀ D₀) (A₀.thomClass R)) =
      relativeCohomology.map R R 2 (⟨Prod.fst, continuous_fst⟩ : C(ℂ × ℂ, ℂ))
        (mapsTo_preimage Prod.fst ({0}ᶜ : Set ℂ)) (complexClass R) :=
    (relativeCohomology.map_map R R 2 P₀ F _ hfS _ hfS).trans
      (map_coordinate_thomClass hg₀ e₀ _ _)
  have c₁ : relativeCohomology.map R R 2 F hfT
      (relativeCohomology.map R R 2 P₁ (mapsTo_preimage P₁ D₁) (A₁.thomClass R)) =
      relativeCohomology.map R R 2 (⟨Prod.snd, continuous_snd⟩ : C(ℂ × ℂ, ℂ))
        (mapsTo_preimage Prod.snd ({0}ᶜ : Set ℂ)) (complexClass R) :=
    (relativeCohomology.map_map R R 2 P₁ F _ hfT _ hfT).trans
      (map_coordinate_thomClass hg₁ e₁ _ _)
  refine (relativeCohomology.map_map R R (2 + 2) (ContinuousMap.id W) _ hD hF _ hc).trans ?_
  have hn := map_triadCupProduct (LinearMap.mul R R) h₀ h₁ hfst hsnd F hfS hfT
    (relativeCohomology.map R R 2 P₀ (mapsTo_preimage P₀ D₀) (A₀.thomClass R))
    (relativeCohomology.map R R 2 P₁ (mapsTo_preimage P₁ D₁) (A₁.thomClass R))
  rw [c₀, c₁] at hn
  exact hn.trans (relativeCohomology.crossProduct_apply R hfst hsnd _ _).symm

include h₀ h₁ hD

/-- **The Euler class of a sum is the product of the Euler classes.** -/
theorem eulerClass_eq_cup (η : relativeCocycles R W R D 4)
    (hη : (Submodule.Quotient.mk η : relativeCohomology R W R D 4) = A.thomClass R) (z : C(B, W))
    {f₀ : C(B, B₀)} {f₁ : C(B, B₁)} (hz₀ : P₀.comp z = A₀.zeroSection.comp f₀)
    (hz₁ : P₁.comp z = A₁.zeroSection.comp f₁) :
    eulerClass z η = cupProductB (LinearMap.mul R R)
      (singularCohomologyB.map R R 2 f₀ (A₀.euler R))
      (singularCohomologyB.map R R 2 f₁ (A₁.euler R)) := by
  obtain ⟨η₀, hη₀⟩ := Submodule.Quotient.mk_surjective _ (A₀.thomClass R)
  obtain ⟨η₁, hη₁⟩ := Submodule.Quotient.mk_surjective _ (A₁.thomClass R)
  have hu := triadCupProduct_eq_thomClass (R := R) hsplit h₀ h₁ hD
  rw [← hη, ← hη₀, ← hη₁] at hu
  have key : absoluteClass η = cupProductB (LinearMap.mul R R)
      (singularCohomologyB.map R R 2 P₀ (absoluteClass η₀))
      (singularCohomologyB.map R R 2 P₁ (absoluteClass η₁)) := by
    refine (congrArg (relativeCohomology.forget R W R D 4) hu.symm).trans ?_
    obtain ⟨χ, hχ⟩ := Submodule.Quotient.mk_surjective _ (triadCupProduct (LinearMap.mul R R) h₀ h₁
      (relativeCohomology.map R R 2 P₀ (mapsTo_preimage P₀ D₀) (Submodule.Quotient.mk η₀))
      (relativeCohomology.map R R 2 P₁ (mapsTo_preimage P₁ D₁) (Submodule.Quotient.mk η₁)))
    rw [← hχ]
    refine Eq.trans ?_ ((congrArg (relativeCohomology.forget R W R _ (2 + 2)) hχ).trans
      (forget_triadCupProduct (LinearMap.mul R R) h₀ h₁ _ _))
    rfl
  rw [← A₀.eulerClass_zeroSection η₀ hη₀, ← A₁.eulerClass_zeroSection η₁ hη₁, eulerClass,
    eulerClass, eulerClass, key]
  refine (singularCohomologyB.map_cupProductB (p := 2) (q := 2) z _ _).trans ?_
  rw [singularCohomologyB.map_map, singularCohomologyB.map_map, hz₀, hz₁,
    ← singularCohomologyB.map_map, ← singularCohomologyB.map_map]

end OpenCochains
