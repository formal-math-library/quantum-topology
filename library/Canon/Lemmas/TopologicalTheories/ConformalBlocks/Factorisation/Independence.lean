/-
The vacua of labelled curves do not depend on the modules chosen for the labels.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.SlModule
import Canon.Lemmas.ConformalBlock.Propagation.Loops

/-!
# The choice of the modules is harmless

Isomorphisms of modules at the points of a curve carry the relations of the conformal blocks onto
each other.  So the vacua computed with any integrable modules of the labels are those of
`CFT.slVacua`, by a map that is unique up to a non-zero scalar.

## Main results

* `FarTopology.ConformalBlocks.mem_conformalBlocks_congr`.
* `FarTopology.ConformalBlocks.exists_slVacua_equiv_conformalBlocks`.
* `FarTopology.ConformalBlocks.exists_eq_smul_comp_congr`: uniqueness up to a scalar.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Congr

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {H' : ι → Type*} [∀ i, AddCommGroup (H' i)] [∀ i, Module ℂ (H' i)]
  (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i))
  (ρ' : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H' i))
  (e : ∀ i, H i ≃ₗ[ℂ] H' i)
  (he : ∀ i u x, e i ((ρ i).toLieHom u x) = (ρ' i).toLieHom u (e i x))

include he

omit [Fintype ι] in
/-- Intertwiners commute with a loop acting in one factor. -/
theorem congr_map_update (i : ι) (u : AffineLaurent κ hκ hκs) (t : ⨂[ℂ] j, H j) :
    PiTensorProduct.congr e
        (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i ((ρ i).toLieHom u)) t) =
      PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i ((ρ' i).toLieHom u))
        (PiTensorProduct.congr e t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.congr_tprod]
    congr 2
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [he]
    · simp [Function.update_of_ne hj]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Intertwiners carry the relations of the conformal blocks onto each other. -/
theorem map_congr_conformalRelations (P : InsertionData X ι) :
    (conformalRelations P ρ).map (PiTensorProduct.congr e).toLinearMap =
      conformalRelations P ρ' := by
  rw [conformalRelations, conformalRelations, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, f, c, v, hf, hc, rfl⟩, rfl⟩
    refine ⟨x, f, c, PiTensorProduct.congr e v, hf, hc, ?_⟩
    simp only [LinearEquiv.coe_coe, map_sum, congr_map_update ρ ρ' e he]
  · rintro ⟨x, f, c, v, hf, hc, rfl⟩
    refine ⟨_, ⟨x, f, c, (PiTensorProduct.congr e).symm v, hf, hc, rfl⟩, ?_⟩
    simp only [LinearEquiv.coe_coe, map_sum, congr_map_update ρ ρ' e he,
      LinearEquiv.apply_symm_apply]

/-- A form is a block for the second modules exactly when its pull back is one for the first. -/
theorem mem_conformalBlocks_congr [CompactSpace X] [ConnectedSpace X] [Nonempty ι]
    (P : InsertionData X ι) (ψ : Module.Dual ℂ (⨂[ℂ] i, H' i)) :
    ψ ∈ conformalBlocks P ρ' ↔
      ψ ∘ₗ (PiTensorProduct.congr e).toLinearMap ∈ conformalBlocks P ρ := by
  simp only [conformalBlocks, ← map_congr_conformalRelations ρ ρ' e he P,
    Submodule.mem_dualAnnihilator, Submodule.mem_map]
  exact ⟨fun h w hw => h _ ⟨w, hw, rfl⟩, fun h _ ⟨w, hw, hz⟩ => hz ▸ h w hw⟩

end Congr

variable {n K : ℕ} (hN : 2 ≤ n + 2)
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (P : InsertionData X ι)
  (lab : ι → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  {ρ : ∀ i, AffineLaurent.LevelModule (slTraceForm_lieInvariant (n + 2))
    (slTraceForm_isSymm (n + 2)) (K : ℂ) (M i)}

/-- **The vacua do not depend on the chosen modules.**  For any integrable highest weight modules
of the labels the blocks are the vacua, pulled back along isomorphisms with the chosen modules
that keep the highest vectors. -/
theorem exists_slVacua_equiv_conformalBlocks {v : ∀ i, M i}
    (h : ∀ i, IsIntegrableHighestWeight (n + 2) K (lab i) (ρ i) (v i)) :
    ∃ e : ∀ i, slModule hN (lab i) ≃ₗ[ℂ] M i,
      (∀ i u x, e i ((slRep hN (lab i)).toLieHom u x) = (ρ i).toLieHom u (e i x)) ∧
      (∀ i, e i (slHighestVector hN (lab i)) = v i) ∧
      ∃ Φ : conformalBlocks P ρ ≃ₗ[ℂ] slVacua hN P lab,
        ∀ φ, (Φ φ).1 = φ.1 ∘ₗ (PiTensorProduct.congr e).toLinearMap := by
  choose e he hv using fun i => exists_equiv_slModule hN (lab i) (h i)
  have hmem := mem_conformalBlocks_congr (fun i => slRep hN (lab i)) ρ e he P
  refine ⟨e, he, hv, LinearEquiv.ofSubmodules (PiTensorProduct.congr e).dualMap _ _ ?_,
    fun φ => rfl⟩
  ext ψ
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (hmem φ).1 hφ
  · intro hψ
    have hback : ((PiTensorProduct.congr e).symm.dualMap ψ) ∘ₗ
        (PiTensorProduct.congr e).toLinearMap = ψ :=
      LinearMap.ext fun w => by simp [LinearEquiv.dualMap_apply]
    exact ⟨(PiTensorProduct.congr e).symm.dualMap ψ, (hmem _).2 (hback.symm ▸ hψ), hback⟩

omit [DecidableEq ι] [Nonempty ι] in
/-- **The identification is unique up to a scalar.**  Two families of isomorphisms with the
chosen modules give proportional maps of the tensor products. -/
theorem exists_eq_smul_comp_congr (e e' : ∀ i, slModule hN (lab i) ≃ₗ[ℂ] M i)
    (he : ∀ i u x, e i ((slRep hN (lab i)).toLieHom u x) = (ρ i).toLieHom u (e i x))
    (he' : ∀ i u x, e' i ((slRep hN (lab i)).toLieHom u x) = (ρ i).toLieHom u (e' i x)) :
    ∃ c : ℂ, c ≠ 0 ∧ (PiTensorProduct.congr e').toLinearMap =
      c • (PiTensorProduct.congr e).toLinearMap := by
  choose c hc using fun i =>
    exists_eq_smul_of_intertwines hN (lab i) (e' i).toLinearMap (e i) (he' i) (he i)
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.2 fun i _ h0 => ?_,
    PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)⟩
  · have h1 := LinearMap.congr_fun (hc i) (slHighestVector hN (lab i))
    rw [h0, zero_smul, LinearMap.zero_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff] at h1
    exact (isIntegrableHighestWeight_slRep hN (lab i)).2.1 h1
  · simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
      PiTensorProduct.congr_tprod, LinearMap.smul_apply]
    rw [← MultilinearMap.map_smul_univ]
    exact congrArg _ (funext fun i => LinearMap.congr_fun (hc i) (x i))

end FarTopology.ConformalBlocks
