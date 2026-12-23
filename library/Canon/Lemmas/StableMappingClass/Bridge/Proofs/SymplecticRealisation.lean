/-
Isometries of the symplectic lattice are realised by diffeomorphisms of the bordered surface.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.BoundaryCircle
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryMarking
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Realisation
import Canon.Lemmas.StableMappingClass.Torelli.NormalGeneration
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Realisation of the symplectic group

On a surface of genus `g ≥ 1` with one boundary circle a marking at a boundary point identifies
the abelianised fundamental group with the lattice `ℤ ^ 2g`, and every isometry of the standard
symplectic form of the lattice is induced by a diffeomorphism that fixes the boundary point.

Route: the isometries are induced by the stabiliser of the surface relator
(`StableMappingClass.Torelli.exists_wordAction_eq`), and that stabiliser is realised by
diffeomorphisms (`StableMappingClass.exists_nearFixing_markedAction_eq`).

## Main results

* `StableMappingClass.exists_coordinates_realising_isometries`: the coordinates and the
  diffeomorphisms.
-/

open Set Function
open scoped Manifold ContDiff
open Surface.Johnson (Homology form expo wordStabilizer)
open StableMappingClass.Unimodular (isometries)

noncomputable section

namespace StableMappingClass

/-- A marking gives coordinates on the abelianisation. -/
theorem exists_coordinates {G : Type*} [Group G] {g : ℕ}
    (μ : G ≃* FreeGroup (Fin g ⊕ Fin g)) :
    ∃ Θ : Additive (Abelianization G) ≃ₗ[ℤ] Homology g,
      ∀ a : G, Θ (Additive.ofMul (Abelianization.of a)) = expo (μ a) := by
  let h : G →* Multiplicative (Homology g) :=
    (FreeGroup.exponentVector (Fin g ⊕ Fin g)).comp μ.toMonoidHom
  let f : Additive (Abelianization G) →ₗ[ℤ] Homology g :=
    ((Abelianization.lift h).toAdditiveLeft).toIntLinearMap
  let k : Homology g →ₗ[ℤ] Additive (Abelianization G) :=
    Finsupp.linearCombination ℤ fun p => Additive.ofMul (Abelianization.of (μ.symm (.of p)))
  have hf : ∀ a : G, f (Additive.ofMul (Abelianization.of a)) = expo (μ a) := fun a => rfl
  have hfk : ∀ v, f (k v) = v := LinearMap.congr_fun (f := f.comp k) (g := LinearMap.id) <|
    Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| by
      show f (k (Finsupp.single p 1)) = Finsupp.single p 1
      simp only [k, Finsupp.linearCombination_single, one_smul, hf, μ.apply_symm_apply,
        Surface.Johnson.expo_of]
  have hkf : ∀ m, k (f m) = m := by
    intro m
    obtain ⟨a, rfl⟩ : ∃ a : G, Additive.ofMul (Abelianization.of a) = m :=
      (QuotientGroup.mk_surjective (Additive.toMul m)).imp fun a ha => ha
    obtain ⟨w, rfl⟩ := μ.symm.surjective a
    rw [hf, μ.apply_symm_apply]
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of p =>
      show k (expo (FreeGroup.of p)) = _
      simp only [k, Surface.Johnson.expo_of, Finsupp.linearCombination_single, one_smul]
    | inv_of p ih =>
      rw [Surface.Johnson.expo_inv, map_neg, ih, map_inv, map_inv, ofMul_inv]
    | mul u v hu hv =>
      rw [Surface.Johnson.expo_mul, map_add, hu, hv, map_mul, map_mul, ofMul_mul]
  exact ⟨{ f with invFun := k, left_inv := hkf, right_inv := hfk }, hf⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- **Realisation of the symplectic group.**  A surface of genus `g ≥ 1` with one boundary circle
has a boundary point `x₁` and coordinates `Θ` on its abelianised fundamental group there, in
which every isometry of the standard symplectic form is the action of a diffeomorphism fixing
`x₁`. -/
theorem exists_coordinates_realising_isometries (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g) :
    ∃ (x₁ : S) (Θ : Additive (Abelianization (FundamentalGroup S x₁)) ≃ₗ[ℤ] Homology g),
      ∀ A ∈ isometries (form (g := g)), ∃ (f : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (hf : f x₁ = x₁),
        ∀ a : FundamentalGroup S x₁,
          Θ (Additive.ofMul (Abelianization.of
              (FundamentalGroup.mapOfEq (⟨f, f.continuous⟩ : C(S, S)) hf a))) =
            A (Θ (Additive.ofMul (Abelianization.of a))) := by
  obtain ⟨c, hci, hcr⟩ := Assembly.exists_boundaryCircle_of_isOfType o hS
  have hx₁ : c 1 ∈ (𝓡∂ 2).boundary S := hcr ▸ mem_range_self 1
  obtain ⟨μ, hμ⟩ := exists_marking_circleClass hS c hci fun z => hcr ▸ mem_range_self z
  obtain ⟨Θ, hΘ⟩ := exists_coordinates μ
  refine ⟨c 1, Θ, fun A hA => ?_⟩
  obtain ⟨φ, hφ⟩ := Torelli.exists_wordAction_eq hA
  obtain ⟨f, hf⟩ := exists_nearFixing_markedAction_eq (o := o) hS hg hx₁ μ c rfl hci hcr
    (ε := 1) (by rw [Units.val_one, zpow_one]; exact hμ) φ.2
  have hfd := Surface.contMDiff_of_mem_diffeoGroup f.2.1
  have hfs := Surface.contMDiff_symm_of_mem_diffeoGroup f.2.1
  let F : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S :=
    { toEquiv := (f : S ≃ₜ S).toEquiv, contMDiff_toFun := hfd, contMDiff_invFun := hfs }
  have hfix : F (c 1) = c 1 := (nearFixing_le f.2).1.2 _ hx₁
  refine ⟨F, hfix, fun a => ?_⟩
  have key := markedAction_mk_apply (o := o) hx₁ μ ⟨f, nearFixing_le f.2⟩ a
  rw [hf] at key
  rw [hΘ, hΘ, ← hφ, Torelli.wordAction_apply, Johnson.homAction_expo]
  exact congrArg expo key.symm

end StableMappingClass
