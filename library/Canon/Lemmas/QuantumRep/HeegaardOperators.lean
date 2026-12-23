/-
The skeins in the radical of the skein algebra of a Heegaard surface act by zero on the space of
the Heegaard splitting.
-/
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.WRT.CollarKernel
import Canon.Lemmas.WRT.SkeinOperator

/-!
# The radical acts by zero on the space of a Heegaard splitting

Let `s` be a Heegaard splitting of the 3-sphere along a surface `F`.  The skeins of the
thickened surface `F × ℝ` act on the space `WRT.BHMVSpace s ℂ A` of the splitting by the
operators `WRT.skeinOperator s ℂ A x`.  This file compares the kernel of this action with
`QuantumRep.radical`, the skeins that vanish in every embedding of the thickened surface into
`ℝ³` with any framed link in the complement.

## Main results

* `WRT.HeegaardSplitting.skeinOperator_eq_zero_of_mem_radical`: a skein of the thickened surface
  in the radical acts by zero on the space of the splitting.
* `WRT.HeegaardSplitting.exists_linearMap_operatorSpace`: so the operators factor through the
  operator space `QuantumRep.OperatorSpace` of the surface without marked points: there is a
  linear map from the operator space to the endomorphisms of the space of the splitting that
  sends the class of a framed link to the operator of that link.
-/

open Set Function
open scoped Manifold ContDiff
open Skein

noncomputable section

namespace WRT

namespace HeegaardSplitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) (A : ℂˣ)

/-- **The radical acts by zero.**  A skein of the thickened Heegaard surface that vanishes in
every embedding into `ℝ³`, whatever framed link is put in the complement, acts by zero on the
space of the Heegaard splitting: its action on a skein of the first handlebody pairs to zero
with every skein of the second. -/
theorem skeinOperator_eq_zero_of_mem_radical {x : SkeinAlgebra oF ℂ A}
    (hx : x ∈ QuantumRep.radical (thickenedOrientation oF) A) : skeinOperator s ℂ A x = 0 := by
  have hc := compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph s.injective
    s.image_zero
  have := hc.1
  have := hc.2.1.toNonempty
  refine LinearMap.ext fun q => ?_
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A) q
  refine (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_ker.2 (LinearMap.ext fun v => ?_))
  exact s.isSplittingCollar.pairing_action_eq_zero s.preserves_lower s.preserves_upper
    s.coe_collar (s.isCollarAction_collarAction ℂ A) (s.isUnionPairing_hopfPairing ℂ A)
    (QuantumRep.mem_radical_iff.1 hx) u v

/-- **The operators of the splitting factor through the operator space.**  For a Heegaard
splitting of the 3-sphere along a surface `F` without boundary there is a linear map from the
operator space of `F` without marked points to the endomorphisms of the space of the splitting,
sending the class of a framed link `L` of the thickened surface to the operator of `L`.  Here
`L` is a framed link of the thickened punctured surface, with no punctures, and its operator is
that of any framed link `L'` of `F × ℝ` with the same set of points. -/
theorem exists_linearMap_operatorSpace [T2Space F] [IsEmpty (J.boundary F)]
    (c : ConnectedComponents (J.boundary F) → ℕ) (d : F → ℕ) :
    ∃ Φ : QuantumRep.OperatorSpace oF ∅ A c d →ₗ[ℂ] Module.End ℂ (BHMVSpace s ℂ A),
      ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (∅ : Set F) × ℝ))
        (L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (L' : Set (F × ℝ)) = QuantumRep.shadow L →
        Φ (QuantumRep.OperatorSpace.mk oF ∅ A c d L) =
          skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') := by
  -- the inclusion of the thickened punctured surface
  have hι : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : QuantumRep.punctured (∅ : Set F) → F) (id : ℝ → ℝ)) :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hιi : Injective (Prod.map (Subtype.val : QuantumRep.punctured (∅ : Set F) → F)
      (id : ℝ → ℝ)) :=
    Subtype.val_injective.prodMap injective_id
  have hιo : (thickenedOrientation (oF.restrictOpens (QuantumRep.punctured (∅ : Set F)))).Preserves
      (thickenedOrientation oF)
      (Prod.map (Subtype.val : QuantumRep.punctured (∅ : Set F) → F) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap
      (oF.restrictOpens_preserves (QuantumRep.punctured (∅ : Set F)))
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  let ψ : SkeinModule (thickenedOrientation (oF.restrictOpens (QuantumRep.punctured (∅ : Set F))))
      ℂ A →ₗ[ℂ] Module.End ℂ (BHMVSpace s ℂ A) :=
    ρ.toLinearMap.comp (SkeinModule.map _ (thickenedOrientation oF) ℂ A
      (Prod.map (Subtype.val : QuantumRep.punctured (∅ : Set F) → F) (id : ℝ → ℝ)))
  have hψ : QuantumRep.relations
      (thickenedOrientation (oF.restrictOpens (QuantumRep.punctured (∅ : Set F)))) A c d ≤
      LinearMap.ker ψ := by
    rw [QuantumRep.relations_eq_radical]
    intro x hx
    refine LinearMap.mem_ker.2 ((hρ _).trans (s.skeinOperator_eq_zero_of_mem_radical A ?_))
    exact QuantumRep.mem_radical_iff.2
      (SkeinModule.unionRight_map_eq_zero hι hιi hιo (QuantumRep.mem_radical_iff.1 hx))
  refine ⟨Submodule.liftQ _ ψ hψ, fun L L' hL => ?_⟩
  refine (Submodule.liftQ_apply _ ψ _).trans ((hρ _).trans (congrArg (skeinOperator s ℂ A) ?_))
  exact SkeinModule.map_mk_of_coe_eq hι hιi hιo hL

end HeegaardSplitting

end WRT
