/-
Classes across the seam from cocycles that agree on small simplices of the band.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Pairing
import Canon.Lemmas.TopologicalTheories.Rank.Base.SeamCorrection
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseClasses

/-!
# Forms of classes given on small simplices of the band

The classes across the seam need cocycles of the sphere that restrict on the band to those of the
solid torus times the circle.  Agreement on small simplices is enough, and the intersection numbers
are the products of the uncorrected cochains.

## Main results

* `FarTopology.Rank.Base.exists_seamForms`: the classes and their intersection numbers.
-/

open CategoryTheory Simplicial Opposite Set Topology AlgebraicTopology GroupRing SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank
open Knot.SliceBoundary (arcPoint)
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

open Knot.CappedTube (Sphere₃)
open Surface (StandardCut.carrier)

/-- The cocycle of the collapse is trivial on the open seam. -/
theorem pullCochain_solidCocycle_seamInterior :
    pullCochain ((bandSolid 1).restrict (seamInterior 1)) solidCocycle =
      fun _ => (1 : Multiplicative ℤ) := by
  funext σ
  refine pullCochain_collapseCochain_eq_one _ fun t => ?_
  rw [toMap_toSSet_map]
  exact collapse_arcPoint (abs_lt.2 (toMap σ t).2.2).le

variable {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L}
  {β : C(StandardCut.carrier 1 × ℝ, T.exterior)} {W : Type} [TopologicalSpace W] [T2Space W]
  [CompactSpace W] {j : C(Ball₄, W)} {j₂ : C(SolidCircle, W)}
  {a : singularCochain W (Multiplicative ℤ) 1}

/-- **The forms from small agreement.** -/
theorem exists_seamForms (h : IsSeamGlued β j j₂) (ha : IsGroupCocycle a)
    (haj : pullCochain j a = fun _ => 1) (ha₂ : pullCochain j₂ a = solidCocycle)
    {z : singularChain W 4} (hz : IsRelativeFundamentalCycle z)
    {O : singularChain Sphere₃ 3 → Sphere₃ → Prop} (hO : IsOrientation O) {κ : Type} [Finite κ]
    {Z : κ → Set SolidCircle} (hZ : ∀ k, IsAdmissible (Z k))
    {x : κ → singularCochain SolidCircle (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hx : ∀ k, equivariantCoboundary solidCocycle (x k) = 0)
    (hxZ : ∀ k, IsVanishingOn (x k) (Z k)ᶜ)
    {ℓ : κ → singularCochain Sphere₃ (MonoidAlgebra ℂ (Multiplicative ℤ)) 1}
    {V : κ → singularCochain Sphere₃ (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hℓV : ∀ k, equivariantCoboundary (fun _ => (1 : Multiplicative ℤ)) (ℓ k) = V k)
    (hVZ : ∀ k, IsVanishingOn (V k) (seamImage β (Z k))ᶜ)
    (hsmall : ∀ k, ∃ 𝒰 : Set (Set (seamInterior 1)), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ ∧
      ∀ σ : (TopCat.toSSet.obj (TopCat.of (seamInterior 1))) _⦋2⦌,
        (∃ U ∈ 𝒰, ∀ t, toMap σ t ∈ U) →
          pullCochain ((bandSolid 1).restrict (seamInterior 1)) (x k) σ =
            pullCochain ((bandSphere β).restrict (seamInterior 1)) (V k) σ) :
    ∃ (s : ℤ) (c : singularChain Sphere₃ 3)
      (φ : κ → singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 2),
      IsUnit s ∧ IsOrientedFundamentalChain O univ c ∧
      (∀ k k', Disjoint (Z k) (Z k') → c ∈ singularChainsIn Sphere₃ (seamImage β (Z k))ᶜ 3 ⊔
        singularChainsIn Sphere₃ (seamImage β (Z k'))ᶜ 3) ∧
      (∀ k, φ k ∈ equivariantCocycles a (boundary 4 W)) ∧
      (∀ k k', Disjoint (Z k) (Z k') → equivariantPairing a z (φ k) (φ k') =
        s • cupValue (fun _ => (1 : Multiplicative ℤ)) 1 2 3 c (ℓ k) (V k')) ∧
      ∀ k k' (Z'' : Set SolidCircle)
        (η : singularCochain SolidCircle (MonoidAlgebra ℂ (Multiplicative ℤ)) 1),
        IsAdmissible Z'' → IsVanishingOn η Z''ᶜ →
        equivariantCoboundary solidCocycle η = x k' - x k →
          ∃ θ ∈ vanishingCochains (boundary 4 W) 1,
            equivariantCoboundary a θ = φ k' - φ k := by
  have h1 : IsGroupCocycle (fun _ => (1 : Multiplicative ℤ) :
      singularCochain Sphere₃ (Multiplicative ℤ) 1) := fun _ => one_mul 1
  have hb : IsEmbedding ((bandSphere β).restrict (seamInterior 1)) :=
    (isEmbedding_bandSphere h.isOpenEmbedding_band).comp IsEmbedding.subtypeVal
  have hV : ∀ k, V k ∈ vanishingCochains (seamImage β (Z k))ᶜ 2 := fun k =>
    mem_relativeCochains_iff_forall.2 (hVZ k)
  choose 𝒰 h𝒰 h𝒰' heq using hsmall
  choose θ hθ hθb using fun k => exists_bandCorrection h1 hb
    (S := seamImage β (Z k)) (W := V k)
    (by rw [← hℓV k]; exact twistedCoboundary_twistedCoboundary h1 (ℓ k)) (hV k)
    (ψ := pullCochain ((bandSolid 1).restrict (seamInterior 1)) (x k))
    (by
      rw [show pullCochain ((bandSphere β).restrict (seamInterior 1))
          (fun _ => (1 : Multiplicative ℤ)) =
        pullCochain ((bandSolid 1).restrict (seamInterior 1)) solidCocycle from
        pullCochain_solidCocycle_seamInterior.symm, equivariantCoboundary_pullCochain, hx k]
      rfl)
    (mem_relativeCochains_iff_forall.2 fun σ hσ => hxZ k _ fun t ht => by
      rw [toMap_toSSet_map] at ht
      exact hσ t ⟨_, ⟨(toMap σ t).2, ht⟩, rfl⟩)
    (h𝒰 k) (h𝒰' k) (heq k)
  obtain ⟨s, c, φ, hs, hc, hcZ, hφ, hpair, hinv⟩ := h.exists_seamClasses ha haj hz hO hZ
    (x := x) (fun k => by rw [ha₂]; exact hx k)
    (fun k => mem_relativeCochains_iff_forall.2 (hxZ k))
    (l := fun k => ℓ k + θ k)
    (w := fun k => V k + equivariantCoboundary (fun _ => (1 : Multiplicative ℤ)) (θ k))
    (fun k => by
      rw [← hℓV k, ← twistedCoboundary_apply, ← twistedCoboundary_apply, ← twistedCoboundary_apply,
        map_add])
    (fun k => (relativeCochains ℤ Sphere₃ _ _ 2).add_mem (hV k)
      (coboundary_mem_vanishing (hθ k)))
    hθb
  refine ⟨s, c, φ, hs, hc, hcZ, hφ, fun k k' hkk => ?_, fun k k' Z'' η hZ'' hη hd =>
    hinv k k' Z'' η hZ'' (mem_relativeCochains_iff_forall.2 hη) (by rw [ha₂]; exact hd)⟩
  rw [hpair k k' hkk, cupValue_add_correction h1 (singularChainBoundary_eq_zero_of_univ hc)
    (hcZ k k' hkk) (by rw [hℓV k]; exact hV k) (hθ k) (hV k') (hθ k')]

end FarTopology.Rank.Base

end
