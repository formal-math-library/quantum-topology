/-
Limits of the conjugates of a representation with a closed orbit.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.CharacterVariety
import Canon.Lemmas.StatementNotions.CommutingPairs.PointMatrix

/-!
# Limits in a closed orbit

The functions that vanish on the orbit of a representation vanish at the limits of its conjugates.
So if the orbit is closed, these limits are conjugates.

## Main results

* `StatementNotions.GenusOne.exists_conj_of_tendsto`
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety Filter ShortProofs.GoodLocus
  StatementNotions.CommutingPairs Topology

namespace StatementNotions.GenusOne

variable {N g : ℕ} {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {c : Fin N → Fin N → H}

/-- **Limits in a closed orbit**: if conjugates of a representation with a closed orbit converge,
their limit is a conjugate. -/
theorem exists_conj_of_tendsto
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)
    {ρ : Representation H g} (hρ : IsClosedOrbit isAlgebraCoaction_repComodule ρ.eval)
    {u : ℕ → Points ℂ H ℂ}
    (h : ∀ i, ∃ L, Tendsto (fun n ↦ pointMatrix c (u n * ρ.1 i * (u n)⁻¹)) atTop (𝓝 L)) :
    ∃ v : Points ℂ H ℂ, ∀ i, Tendsto (fun n ↦ pointMatrix c (u n * ρ.1 i * (u n)⁻¹)) atTop
      (𝓝 (pointMatrix c (v * ρ.1 i * v⁻¹))) := by
  have h1 (i) (f : H) : ∃ z, Tendsto (fun n ↦ (u n * ρ.1 i * (u n)⁻¹).hom f) atTop (𝓝 z) := by
    have hf : f ∈ Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) := hgen ▸ trivial
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨⟨⟨j, k⟩, rfl⟩, L, hL⟩ := hf, h i
      exact ⟨L j k, ((continuous_id.matrix_elem j k).tendsto _).comp hL⟩
    | algebraMap z => exact ⟨z, tendsto_const_nhds.congr fun n ↦ (AlgHom.commutes _ z).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨x, hx⟩, y, hy⟩ := ha, hb
      exact ⟨_, (hx.add hy).congr fun n ↦ (map_add _ a b).symm⟩
    | mul a b _ _ ha hb =>
      obtain ⟨⟨x, hx⟩, y, hy⟩ := ha, hb
      exact ⟨_, (hx.mul hy).congr fun n ↦ (map_mul _ a b).symm⟩
  have h2 (F : RepRing H g) :
      ∃ z, Tendsto (fun n ↦ (Representation.conj (u n) ρ).eval F) atTop (𝓝 z) := by
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective F
    induction F using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      choose z hz using h1
      refine ⟨r • ∏ i, z i (f i), ((tendsto_finsetProd _ fun i _ ↦ hz i (f i)).const_smul r).congr
        fun n ↦ ?_⟩
      change _ = framedLift (Representation.conj (u n) ρ).1 (r • PiTensorProduct.tprod ℂ f)
      rw [map_smul, framedLift, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod]
      rfl
    | add a b ha hb =>
      obtain ⟨⟨x, hx⟩, y, hy⟩ := ha, hb
      exact ⟨_, (hx.add hy).congr fun n ↦ (map_add (framedLift _) a b).symm⟩
  choose χ hχ using h2
  let χ' : RepRing H g →ₐ[ℂ] ℂ :=
    { toFun := χ
      map_one' := tendsto_nhds_unique (hχ 1) (by simp)
      map_mul' := fun a b ↦ tendsto_nhds_unique (hχ _) (by simpa using (hχ a).mul (hχ b))
      map_zero' := tendsto_nhds_unique (hχ 0) (by simp)
      map_add' := fun a b ↦ tendsto_nhds_unique (hχ _) (by simpa using (hχ a).add (hχ b))
      commutes' := fun z ↦ tendsto_nhds_unique (hχ _) (by simp) }
  obtain ⟨v, hv⟩ := hρ χ' fun F hF ↦ tendsto_nhds_unique (hχ F) (tendsto_const_nhds.congr fun n ↦ by
    rw [← inv_inv (u n), ← eval_comp_point, AlgHom.comp_apply, ← apply_orbitMap, hF, map_zero])
  rw [eval_comp_point] at hv
  refine ⟨v⁻¹, fun i ↦ tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 fun k ↦ ?_⟩
  have h3 (σ : Representation H g) : σ.eval ((repPoint H g i).hom (c j k)) = (σ.1 i).hom (c j k) :=
    congrArg (fun p ↦ p.hom (c j k)) (map_framedLift_universalPoint σ.1 i)
  have h4 := hχ ((repPoint H g i).hom (c j k))
  rw [show χ _ = _ from DFunLike.congr_fun hv _, h3] at h4
  simpa only [h3] using! h4

end StatementNotions.GenusOne

end
