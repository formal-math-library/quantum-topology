/-
Finite braid group images for the metaplectic anyons of `SO(m)₂`, `m` odd: proof.
-/
import Canon.Lemmas.Metaplectic.SOTwo
import Canon.Lemmas.RepresentationTheory.FiniteImage
import Canon.Metaplectic.Anyons.Statements

/-!
# Braiding the metaplectic anyons is not universal: proof

The proof of `Metaplectic.finite_braidGroup_image_metaplecticAnyons`.  The work is in

* `Canon.Lemmas.Metaplectic.SOTwo`: the weights of the Weyl alcove of type `B_r` at
  `q = exp(πi/(2m))`, their quantum dimensions, duals and classes modulo the root lattice;
* `Canon.Lemmas.Metaplectic.QuantumGroup`, `Canon.Lemmas.Metaplectic.DimensionCriterion`: these
  data give the fusion rules on which property F rests, and property F;
* `Canon.Lemmas.RepresentationTheory.FiniteImage`: a representation with finite image is unitary
  in some basis and its image is not dense in the special unitary group.
-/

open CategoryTheory MonoidalCategory

namespace Metaplectic

open QuantumGroup Tilting TensorCat

/-- The metaplectic anyons of `SO(m)₂` have finite braid group images.

Route: Gustafson, Rowell and Ruan quote the finiteness for `SO(m)₂` from Rowell and Wenzl, who
analyse the representations of the quantum group.  Departures: here it follows from the fusion
rules, as for metaplectic categories.  The simple objects, their dimensions and their duals are
computed from the alcove of type `B_r` (`exists_isLevelTwoWeights_of_cartan_eq`,
`exists_simples_quantumGroupCategory_of_weights`). These give the fusion properties needed
(`fusion_of_dimensions`), and these give property F
(`hasPropertyF_quantumGroupCategory_of_weights`), for every braiding. Neither unitarity nor
modularity of the category is used; the unitary basis of a subrepresentation comes from averaging
over the finite image (`Representation.exists_basis_toMatrix_mem_unitaryGroup`). -/
theorem finite_braidGroup_image_metaplecticAnyons_proved (r : ℕ) (hr : 1 ≤ r)
    (C : CartanDatum (Fin r))
    (hC : C.cartan = (CartanMatrix.B r).transpose)
    (hd : ∀ i, C.d i = if i.val + 1 = r then 1 else 2) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * (2 * r + 1) * C.index))) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))),
      quantumGroupCategory.IsRMatrixRibbon C s θ ∧
      ∃ L : Label (2 * r + 1) (odd_two_mul_add_one r) → quantumGroupCategory C (s ^ C.index),
        (∀ a, Simple (L a)) ∧
        (∀ a b, Nonempty (L a ≅ L b) → a = b) ∧
        (∀ S : quantumGroupCategory C (s ^ C.index), Simple S → ∃ a, Nonempty (S ≅ L a)) ∧
        Nonempty (L .one ≅ 𝟙_ (quantumGroupCategory C (s ^ C.index))) ∧
        Nonempty (L .Z ⊗ L .Z ≅ 𝟙_ (quantumGroupCategory C (s ^ C.index))) ∧
        (∀ a, a ≠ .one → a ≠ .Z → (∀ x : Fin 2, a ≠ .X x) → FPdim (L a) = 2) ∧
        (∀ x : Fin 2, FPdim (L (.X x)) = Real.sqrt (2 * r + 1)) ∧
        ∀ (x : Fin 2) (n : ℕ), 1 ≤ n → ∀ A : quantumGroupCategory C (s ^ C.index), Simple A →
          (Set.range (BraidRep.homRep ℂ A (L (.X x)) n)).Finite ∧
          ∀ V : Subrepresentation (BraidRep.homRep ℂ A (L (.X x)) n),
            V.toRepresentation.IsIrreducible → ∀ d : ℕ, 2 ≤ d →
              Module.finrank ℂ V.toSubmodule = d →
              (∃ b : Module.Basis (Fin d) ℂ V.toSubmodule, ∀ β,
                LinearMap.toMatrix b b (V.toRepresentation β) ∈
                  Matrix.unitaryGroup (Fin d) ℂ) ∧
              ∀ b : Module.Basis (Fin d) ℂ V.toSubmodule,
                (∀ β, LinearMap.toMatrix b b (V.toRepresentation β) ∈
                  Matrix.unitaryGroup (Fin d) ℂ) →
                (closure (Set.range fun β =>
                    LinearMap.toMatrix b b (V.toRepresentation β))).Finite ∧
                  ¬ (↑(Matrix.specialUnitaryGroup (Fin d) ℂ) : Set (Matrix (Fin d) (Fin d) ℂ)) ⊆
                    closure (Set.range fun β =>
                      LinearMap.toMatrix b b (V.toRepresentation β)) := by
  obtain ⟨κ, hN, wt, w, hwt, hS, hκ, hℓ⟩ :=
    exists_isLevelTwoWeights_of_cartan_eq r hr C hC hd
  have hs' : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)) := by
    have h : (C.lacingNumber : ℂ) * κ = 2 * (2 * r + 1) := by exact_mod_cast hℓ
    rw [h]
    exact hs
  obtain ⟨_, -, θ, hθ, -⟩ := quantumGroupCategory.exists_isRMatrixRibbon_isRibbon C hS.1 s
  have : IsFusion ℂ (quantumGroupCategory C (s ^ C.index)) :=
    (quantumGroupCategory.isFusion_of_eq_exp C hS hκ hs').1
  obtain ⟨T, -, ⟨u⟩, hsimple, hinj, hall, hdim, hdual⟩ :=
    exists_simples_quantumGroupCategory_of_weights hwt hS hκ hs'
  have hF : PropertyF.HasPropertyF ℂ (quantumGroupCategory C (s ^ C.index)) :=
    hasPropertyF_quantumGroupCategory_of_weights hwt hS hκ hs' (by omega)
  refine ⟨inferInstance, θ, hθ, fun a => (quantumGroupCategory.functor C (s ^ C.index)).obj (T a),
    hsimple, hinj, hall, ⟨u⟩, ?_, fun a h1 hZ hX => ?_,
    fun x => (hdim _).trans (by simp [labelDim]),
    fun x n _ A hA => ⟨hF.2 _ n A hA, fun V _ d hd' hVd => ?_⟩⟩
  · obtain ⟨p⟩ := hdual .Z
    obtain ⟨Y, q, -, hη⟩ :=
      (FrobeniusPerron.isInvertible_iff_FPdim_eq_one ℂ _).2 ((hdim .Z).trans rfl)
    exact ⟨whiskerLeftIso _ (rightDualIso p q) ≪≫ (@asIso _ _ _ _ _ hη).symm⟩
  · rw [hdim]
    cases a with
    | one => exact absurd rfl h1
    | Z => exact absurd rfl hZ
    | Y i hi => rfl
    | X x => exact absurd rfl (hX x)
  · have := IsLocallyFinite.finite_hom (k := ℂ) A
      (BraidRep.tensorPow ((quantumGroupCategory.functor C (s ^ C.index)).obj (T (.X x))) n)
    have hfin := V.finite_range_toRepresentation (hF.2 _ n A hA)
    subst hVd
    exact ⟨Representation.exists_basis_toMatrix_mem_unitaryGroup hfin,
      fun b _ => Representation.finite_closure_range_toMatrix hfin hd' b⟩

end Metaplectic
