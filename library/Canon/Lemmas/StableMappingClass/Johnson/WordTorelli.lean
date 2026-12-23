/-
The action of automorphisms of a free group that fix the surface word on its abelianisation.
-/
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms
import Canon.Lemmas.GroupTheory.CommutatorWedge
import Canon.Lemmas.LinearAlgebra.ExteriorContraction

/-!
# The word Torelli group and symplecticity

An automorphism of the free group on `a i`, `b i` acts on the exponent vectors; when it fixes the
product of the commutators `⁅a i, b i⁆` the action preserves the standard symplectic form.

## Main definitions and results

* `StableMappingClass.Johnson.homAction`: the action on exponent vectors.
* `StableMappingClass.Torelli.wordAction`: the same on the stabiliser of the word.
* `StableMappingClass.Johnson.wordTorelli`: automorphisms fixing the word and every exponent
  vector.
* `StableMappingClass.Johnson.form_linMap`: an endomorphism fixing the word preserves the form.
-/

open scoped commutatorElement
open Surface (surfaceRelator)
open Surface.Johnson (Homology wordStabilizer form expo expo_map form_single J_entries)

noncomputable section

namespace StableMappingClass.Johnson

variable {g : ℕ}

/-- The linear map of a composite is the composite of the linear maps. -/
theorem linMap_comp (φ ψ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)) :
    FreeGroup.linMap (φ.comp ψ) = (FreeGroup.linMap φ).comp (FreeGroup.linMap ψ) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  have h (θ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)) :
      FreeGroup.linMap θ (Finsupp.single x 1) = expo (θ (FreeGroup.of x)) := by
    simp [FreeGroup.linMap]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, h]
  exact expo_map φ _

/-- The identity induces the identity on exponent vectors. -/
theorem linMap_id :
    FreeGroup.linMap (MonoidHom.id (FreeGroup (Fin g ⊕ Fin g))) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp [FreeGroup.linMap, FreeGroup.exponentVector]

variable (g) in
/-- The action of the automorphisms of the free group on the exponent vectors. -/
def homAction : MulAut (FreeGroup (Fin g ⊕ Fin g)) →* (Homology g ≃ₗ[ℤ] Homology g) where
  toFun α := LinearEquiv.ofLinearMap (FreeGroup.linMap α.toMonoidHom)
    (FreeGroup.linMap α.symm.toMonoidHom)
    (by
      rw [← linMap_comp, ← linMap_id]
      exact congrArg FreeGroup.linMap (MonoidHom.ext fun x => α.apply_symm_apply x))
    (by
      rw [← linMap_comp, ← linMap_id]
      exact congrArg FreeGroup.linMap (MonoidHom.ext fun x => α.symm_apply_apply x))
  map_one' := LinearEquiv.toLinearMap_injective linMap_id
  map_mul' α β := LinearEquiv.toLinearMap_injective (linMap_comp α.toMonoidHom β.toMonoidHom)

/-- The action moves exponent vectors as the automorphism moves elements. -/
@[simp] theorem homAction_expo (α : MulAut (FreeGroup (Fin g ⊕ Fin g)))
    (f : FreeGroup (Fin g ⊕ Fin g)) : homAction g α (expo f) = expo (α f) :=
  (expo_map α.toMonoidHom f).symm

variable (g) in
/-- The Torelli subgroup of the stabiliser of the surface word. -/
def wordTorelli : Subgroup (MulAut (FreeGroup (Fin g ⊕ Fin g))) :=
  wordStabilizer g ⊓ (homAction g).ker

/-- The word Torelli group lies in the stabiliser of the word. -/
theorem wordTorelli_le_wordStabilizer : wordTorelli g ≤ wordStabilizer g :=
  inf_le_left

/-- Membership in the word Torelli group. -/
theorem mem_wordTorelli_iff {α : MulAut (FreeGroup (Fin g ⊕ Fin g))} :
    α ∈ wordTorelli g ↔ α (surfaceRelator g) = surfaceRelator g ∧
      ∀ f, expo (α f) = expo f := by
  refine and_congr Iff.rfl ⟨fun h f => ?_, fun h => ?_⟩
  · rw [← homAction_expo, MonoidHom.mem_ker.1 h]
    rfl
  · refine LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_)
    have e := homAction_expo α (FreeGroup.of x)
    rw [h, Surface.Johnson.expo_of] at e
    exact e

/-- Conjugation by a stabiliser of the word preserves the word Torelli group. -/
theorem conj_mem_wordTorelli {α β : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hβ : β ∈ wordStabilizer g) (hα : α ∈ wordTorelli g) : β * α * β⁻¹ ∈ wordTorelli g := by
  refine ⟨(wordStabilizer g).mul_mem ((wordStabilizer g).mul_mem hβ hα.1)
    ((wordStabilizer g).inv_mem hβ), ?_⟩
  change homAction g (β * α * β⁻¹) = 1
  rw [map_mul, map_mul, MonoidHom.mem_ker.1 hα.2, mul_one, map_inv, mul_inv_cancel]

/-- **Symplecticity.** An endomorphism that fixes the surface word preserves the form on exponent
vectors: the word has class `∑ aᵢ ∧ bᵢ`, dual to the form. -/
theorem form_linMap (φ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g))
    (hφ : φ (surfaceRelator g) = surfaceRelator g) (u v : Homology g) :
    form (FreeGroup.linMap φ u) (FreeGroup.linMap φ v) = form u v := by
  classical
  let c : Module.Basis (Fin g ⊕ Fin g) ℤ (Homology g) := Finsupp.basisSingleOne
  obtain ⟨w, hw₁, hw₂, -⟩ :=
    FreeGroup.exists_commutatorWedge c (FreeGroup.exponentVector (Fin g ⊕ Fin g))
  let D : Fin g ⊕ Fin g → Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) → ℤ := fun p q a =>
    ExteriorAlgebra.algebraMapInv (CliffordAlgebra.contractLeft (c.coord q)
      (CliffordAlgebra.contractLeft (c.coord p) (w a)))
  have hD : ∀ p q a b, D p q ⁅a, b⁆ = expo a p * expo b q - expo a q * expo b p := by
    intro p q a b
    simp only [D, hw₂, ExteriorAlgebra.algebraMapInv_contractLeft_contractLeft]
    simp only [c, Module.Basis.coord_apply, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply]
    ring
  have hsum : ∀ p q, ∀ {n : ℕ} (y z : Fin n → FreeGroup (Fin g ⊕ Fin g)),
      D p q (List.ofFn fun i => ⁅y i, z i⁆).prod = ∑ i, D p q ⁅y i, z i⁆ := by
    intro p q n y z
    induction n with
    | zero =>
      have h : w 1 = 0 := by
        have := hw₁ 1 (one_mem _) 1
        rwa [one_mul, left_eq_add] at this
      simp [D, h]
    | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, ← ih]
      simp only [D, hw₁ _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
        (Subgroup.mem_top _)), map_add]
  let A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
    fun p x => FreeGroup.linMap φ (Finsupp.single x 1) p
  have hA : A * Matrix.J (Fin g) ℤ * A.transpose = Matrix.J (Fin g) ℤ := by
    ext p q
    have hrel : surfaceRelator g = (List.ofFn fun i : Fin g =>
        ⁅(FreeGroup.of (.inl i) : FreeGroup (Fin g ⊕ Fin g)), FreeGroup.of (.inr i)⁆).prod := by
      simp [surfaceRelator, commutatorElement_def]
    have hzeta : D p q (surfaceRelator g) = -Matrix.J (Fin g) ℤ p q := by
      rw [hrel, hsum]
      simp only [hD, Surface.Johnson.expo_of]
      rcases p with p | p <;> rcases q with q | q <;>
        (simp [J_entries, Finsupp.single_apply, eq_comm]; try aesop)
    have himage : D p q (surfaceRelator g) =
        ∑ i, (A p (.inl i) * A q (.inr i) - A q (.inl i) * A p (.inr i)) := by
      conv_lhs => rw [← hφ, hrel, map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, map_commutatorElement, hsum, hD]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [A, FreeGroup.linMap, Finsupp.linearCombination_single, one_smul]
    rw [hzeta] at himage
    rw [← neg_inj, himage]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, J_entries, Finset.sum_ite_eq',
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hA' := SymplecticGroup.mem_iff'.1 (SymplecticGroup.mem_iff.2 hA)
  suffices h : form.compl₁₂ (FreeGroup.linMap φ) (FreeGroup.linMap φ) = form from
    LinearMap.congr_fun₂ h u v
  refine LinearMap.ext_basis c c fun x y => ?_
  have hexp : ∀ x, FreeGroup.linMap φ (Finsupp.single x 1) =
      ∑ p, A p x • Finsupp.single p (1 : ℤ) := fun x => by
    ext r
    simp [A]
  have h := congrFun (congrFun hA' x) y
  simp only [c, Finsupp.basisSingleOne, Module.Basis.coe_ofRepr, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, LinearMap.compl₁₂_apply, form_single, hexp, map_sum, map_zsmul,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← h, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

end StableMappingClass.Johnson

namespace StableMappingClass.Torelli

open StableMappingClass.Johnson (homAction)

/-- The action of the stabiliser of the word on exponents. -/
abbrev wordAction (g : ℕ) : wordStabilizer g →* (Homology g ≃ₗ[ℤ] Homology g) :=
  (homAction g).comp (wordStabilizer g).subtype

/-- The action is that of the automorphism. -/
theorem wordAction_apply {g : ℕ} (φ : wordStabilizer g) :
    wordAction g φ = homAction g (φ : MulAut (FreeGroup (Fin g ⊕ Fin g))) := rfl

end StableMappingClass.Torelli
