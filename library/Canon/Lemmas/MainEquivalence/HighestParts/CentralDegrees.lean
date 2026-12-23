import Canon.Lemmas.Comodule.GradingTwist
import Canon.Lemmas.LanglandsSatake.Semisimple.SemisimpleQuotient
import Canon.Lemmas.MainEquivalence.HighestParts.FixedSimples
import Canon.Lemmas.SatakeTheory.Unique.CentralCharacters

/-!
# Degrees of representations under the centre

The centre of an affine group acts on each irreducible representation by a character, its degree.
Degrees add in tensor products and are kept by maps.  The same holds for a monoid whose group of
units is the group, and each irreducible representation `V` of the monoid has a complement: an
irreducible representation `Z` such that the degrees of `V` and `Z` add up to a multiple of the
degree of the character that cuts out the group.

## Main results

* `MainEquivalence.CentralDegree.exists_weightSpace_eq_top`: irreducible representations have one
  degree.
* `MainEquivalence.CentralDegree.exists_simple_add_eq_nsmul`: complements.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra FDComod
open LanglandsStatement (IsCentreInclusion)
open SatakeTheory.MainEquivalence
open scoped TensorProduct

namespace MainEquivalence.CentralDegree

section Weights

variable {k A X : Type*} [Field k] [CommRing A] [Bialgebra k A] [AddCommGroup X]
  {ψ : A →ₐc[k] AddMonoidAlgebra k X} {V W : FDComod k A} {v w : X}

/-- Weights add in tensor products. -/
theorem weightSpace_tensorObj_eq_top (hV : weightSpace ψ V v = ⊤) (hW : weightSpace ψ W w = ⊤) :
    weightSpace ψ (V ⊗ W) (v + w) = ⊤ :=
  Submodule.eq_top_iff'.2 fun (z : V ⊗[k] W) => by
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul x y =>
      have hx : x ∈ weightSpace ψ V v := hV ▸ Submodule.mem_top
      have hy : y ∈ weightSpace ψ W w := hW ▸ Submodule.mem_top
      exact tmul_mem_weightSpace_tensorObj ψ hx hy

/-- Nonzero maps keep the weight. -/
theorem weight_eq_of_hom_ne_zero (hV : weightSpace ψ V v = ⊤) (hW : weightSpace ψ W w = ⊤)
    {f : V ⟶ W} (hf : f ≠ 0) : v = w := by
  by_contra h
  refine hf (hom_ext (LinearMap.ext fun x => ?_))
  have h₁ : Hom.toLinearMap f x ∈ weightSpace ψ W v :=
    map_mem_weightSpace ψ f (hV ▸ Submodule.mem_top)
  exact Submodule.disjoint_def.1 ((iSupIndep_weightSpace ψ W).pairwiseDisjoint h) _ h₁
    (hW ▸ Submodule.mem_top)

/-- Isomorphic representations have the same weight. -/
theorem weightSpace_eq_top_of_iso (e : V ≅ W) (hV : weightSpace ψ V v = ⊤) :
    weightSpace ψ W v = ⊤ :=
  Submodule.eq_top_iff'.2 fun x => (congrArg (· ∈ weightSpace ψ W v) (LinearMap.congr_fun
    (congrArg Hom.toLinearMap e.inv_hom_id) x)).mp
      (map_mem_weightSpace ψ e.hom (hV ▸ Submodule.mem_top))

end Weights

section Centre

variable {k A H : Type u} {Γ : Type} [Field k] [IsAlgClosed k] [CommRing A] [Bialgebra k A]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup Γ] {i : A →ₐc[k] H}
  {φ : H →ₐc[k] AddMonoidAlgebra k Γ} (hφ : IsCentreInclusion φ) (hi : Function.Injective i)

include hφ hi

/-- **Irreducible representations have one degree.** -/
theorem exists_weightSpace_eq_top (V : FDComod k A) [Simple V] :
    ∃ v, weightSpace (φ.comp i) V v = ⊤ := by
  have : Simple (corestrictObj i.toCoalgHom V) :=
    LanglandsSatake.simple_corestrictObj_of_injective i.toCoalgHom hi V
  have := SatakeTheory.nontrivial_of_simple (corestrictObj i.toCoalgHom V)
  obtain ⟨g, hg⟩ := SatakeTheory.exists_actsByCharacter hφ (corestrictObj i.toCoalgHom V)
  obtain ⟨v, rfl⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1 hg.isGroupLikeElem
  refine ⟨v, ?_⟩
  rw [← LanglandsSatake.weightSpace_corestrictObj_comp]
  exact Submodule.eq_top_iff'.2 fun x => mem_weightSpace.2 (hg x)

/-- **Complements**: an irreducible part of the dual, twisted by a power of the character. -/
theorem exists_simple_add_eq_nsmul [TensorCat.IsSemisimple (FDComod k H)] {g : A} {l : Γ}
    (hg : IsGroupLikeElem k g) (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n)
    (hgl : φ (i g) = AddMonoidAlgebra.single l 1) {V : FDComod k A} [Simple V] {v : Γ}
    (hV : weightSpace (φ.comp i) V v = ⊤) :
    ∃ (Z : FDComod k A) (_ : Simple Z) (z : Γ), weightSpace (φ.comp i) Z z = ⊤ ∧
      ∃ n : ℕ, z + v = n • l := by
  let W := corestrictObj i.toCoalgHom V
  have : Simple W := LanglandsSatake.simple_corestrictObj_of_injective i.toCoalgHom hi V
  have hW : weightSpace φ W v = ⊤ := by
    rw [LanglandsSatake.weightSpace_corestrictObj_comp, hV]
  let _ : HasRightDual W := (nonempty_hasRightDual W).some
  -- an irreducible part of the dual
  obtain ⟨S, hS, T, hT, s, t, hst⟩ : ∃ (S : FDComod k H) (_ : Simple S) (T : FDComod k H)
      (_ : Simple T) (s : S ⟶ Wᘁ) (t : T ⟶ W), (s ⊗ₘ t) ≫ ε_ W Wᘁ ≠ 0 := by
    by_contra! h
    have h₁ : ε_ W Wᘁ = 0 := SatakeTheory.tensor_hom_ext_simple fun S T _ _ s t =>
      (h S inferInstance T inferInstance s t).trans Limits.comp_zero.symm
    have h₂ := ExactPairing.evaluation_coevaluation W Wᘁ
    rw [h₁, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero] at h₂
    refine id_nonzero W ?_
    rw [← (λ_ W).inv_hom_id, ← Category.comp_id (λ_ W).hom, ← (ρ_ W).inv_hom_id,
      ← Category.assoc (λ_ W).hom, ← h₂, Limits.zero_comp, Limits.comp_zero]
  obtain ⟨s', hs'⟩ := exists_weightSpace_eq_top (i := BialgHom.id k H) hφ (fun _ _ h => h) S
  obtain ⟨t', ht'⟩ := exists_weightSpace_eq_top (i := BialgHom.id k H) hφ (fun _ _ h => h) T
  obtain rfl := weight_eq_of_hom_ne_zero ht' hW fun h : t = 0 => hst (by
    rw [h, tensorHom_def', MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp,
      Limits.zero_comp])
  have h₀ : weightSpace φ (𝟙_ (FDComod k H)) 0 = ⊤ :=
    Submodule.eq_top_iff'.2 fun c => mem_weightSpace_unitObj φ c
  have h₁ : s' + t' = 0 :=
    weight_eq_of_hom_ne_zero (weightSpace_tensorObj_eq_top hs' ht') h₀ hst
  -- its twist by a power of the character
  let b := Module.finBasis k S
  obtain ⟨n, c, hc⟩ := exists_forall_map_eq hloc fun p : Fin _ × Fin _ => coeff S b p.1 p.2
  have hx : IsGroupLikeElem k (i (g ^ n)) := hg.pow.map i
  obtain ⟨N, ⟨e⟩⟩ := exists_corestrictObj_iso hi (corestrictObj (mulCharacter hx) S) b
    (fun p q => c (p, q)) fun p q => (hc (p, q)).trans
      (coeff_corestrictObj (mulCharacter hx) S b p q).symm
  have : Simple (corestrictObj (mulCharacter hx) S) :=
    LanglandsSatake.simple_corestrictObj_of_injective _ hx.isUnit.mul_left_injective S
  have : Simple (corestrictObj i.toCoalgHom N) := Simple.of_iso e
  have hN := LanglandsSatake.simple_of_simple_corestrictObj i.toCoalgHom N
  refine ⟨N, hN, s' + n • l, ?_, n, by rw [add_right_comm, h₁, zero_add]⟩
  rw [← LanglandsSatake.weightSpace_corestrictObj_comp]
  refine weightSpace_eq_top_of_iso e.symm (Submodule.eq_top_iff'.2 fun x => mem_weightSpace.2 ?_)
  have h₂ : (φ : H →ₗ[k] AddMonoidAlgebra k Γ) ∘ₗ LinearMap.mulRight k (i (g ^ n)) =
      LinearMap.mulRight k (AddMonoidAlgebra.single (n • l) 1) ∘ₗ (φ : H →ₗ[k] _) :=
    LinearMap.ext fun h => by simp [hgl, AddMonoidAlgebra.single_pow]
  have h₃ : (φ : H →ₗ[k] AddMonoidAlgebra k Γ).lTensor S (S.coact x) = x ⊗ₜ[k] .single s' 1 :=
    mem_weightSpace.1 (hs' ▸ Submodule.mem_top : x ∈ weightSpace _ S s')
  change (φ : H →ₗ[k] AddMonoidAlgebra k Γ).lTensor S
    ((LinearMap.mulRight k (i (g ^ n))).lTensor S (S.coact x)) = _
  rw [← LinearMap.lTensor_comp_apply, h₂, LinearMap.lTensor_comp_apply, h₃, LinearMap.lTensor_tmul]
  simp [AddMonoidAlgebra.single_mul_single]

end Centre

end MainEquivalence.CentralDegree

end
