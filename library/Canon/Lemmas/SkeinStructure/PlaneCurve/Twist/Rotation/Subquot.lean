/-
Products over the Jordan blocks of an operator on a subquotient.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.BlockProd

/-!
# Jordan types of subquotients

For two subspaces `B ≤ C` invariant under an operator, the product over the Jordan blocks of the
operator on `C / B`.  It is unchanged by a linear map that intertwines the operators on `C` and
has its kernel on `C` inside `B`.

## Main definitions

* `SkeinStructure.PlaneCurve.subquotProd`.

## Main results

* `SkeinStructure.PlaneCurve.subquotProd_map`: invariance.
* `SkeinStructure.PlaneCurve.subquotProd_bot`, `SkeinStructure.PlaneCurve.subquotProd_top`: the
  subspace and the quotient.
-/

open Module

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {A : Type*} [CommMonoid A] {V V' : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V']

open scoped Classical in
/-- The product of `g` over the blocks of `Y` on `C / B`. -/
def subquotProd (g : ℕ → A) (Y : End ℂ V) (B C : Submodule ℂ V) : A :=
  if h : C ≤ C.comap Y ∧ B ≤ B.comap Y then
    blockProd g ((B.comap C.subtype).mapQ _ (Y.restrict h.1) fun _ hv => h.2 hv)
  else 1

/-- A map intertwining the operators, with kernel inside `B`, keeps the blocks of the
subquotient. -/
theorem subquotProd_map (g : ℕ → A) {Y : End ℂ V} {Y' : End ℂ V'} (φ : V →ₗ[ℂ] V')
    {B C : Submodule ℂ V} (hC : C ≤ C.comap Y) (hB : B ≤ B.comap Y) (hBC : B ≤ C)
    (hφ : ∀ v ∈ C, φ (Y v) = Y' (φ v)) (hker : C ⊓ LinearMap.ker φ ≤ B) :
    subquotProd g Y' (B.map φ) (C.map φ) = subquotProd g Y B C := by
  have hC' : C.map φ ≤ (C.map φ).comap Y' := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨Y v, hC hv, hφ v hv⟩
  have hB' : B.map φ ≤ (B.map φ).comap Y' := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨Y v, hB hv, hφ v (hBC hv)⟩
  rw [subquotProd, subquotProd, dif_pos ⟨hC', hB'⟩, dif_pos ⟨hC, hB⟩]
  set r : C →ₗ[ℂ] C.map φ := φ.submoduleMap C with hr
  set ψ := ((B.map φ).comap (C.map φ).subtype).mkQ ∘ₗ r with hψ
  have hsurj : Function.Surjective ψ :=
    (Submodule.mkQ_surjective _).comp (φ.submoduleMap_surjective C)
  have hkerψ : LinearMap.ker ψ = B.comap C.subtype := by
    ext ⟨v, hv⟩
    simp only [hψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
    refine ⟨?_, fun h => ⟨v, h, rfl⟩⟩
    rintro ⟨u, hu, huv⟩
    have h0 : v - u ∈ B := hker ⟨C.sub_mem hv (hBC hu), show φ (v - u) = 0 by
      rw [map_sub, huv]
      exact sub_self _⟩
    simpa using B.add_mem h0 hu
  refine blockProd_of_linearEquiv g ((Submodule.quotEquivOfEq _ _ hkerψ.symm).trans
    (ψ.quotKerEquivOfSurjective hsurj)) fun q => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  show Submodule.Quotient.mk (r ⟨Y v, hC v.2⟩) = Submodule.Quotient.mk _
  congr 1
  exact Subtype.ext (hφ v v.2)

/-- On a subspace it is the product over the blocks of the restriction. -/
theorem subquotProd_bot (g : ℕ → A) {Y : End ℂ V} {C : Submodule ℂ V} (hC : C ≤ C.comap Y) :
    subquotProd g Y ⊥ C = blockProd g (Y.restrict hC) := by
  rw [subquotProd, dif_pos ⟨hC, bot_le⟩]
  refine (blockProd_of_linearEquiv g (Submodule.quotEquivOfEqBot _ (by simp)).symm
    fun v => ?_)
  rfl

/-- Above a subspace it is the product over the blocks of the induced map. -/
theorem subquotProd_top (g : ℕ → A) {Y : End ℂ V} {B : Submodule ℂ V} (hB : B ≤ B.comap Y) :
    subquotProd g Y B ⊤ = blockProd g (B.mapQ B Y hB) := by
  rw [subquotProd, dif_pos ⟨le_top, hB⟩]
  refine (blockProd_of_linearEquiv g (Submodule.Quotient.equiv _ _ Submodule.topEquiv ?_).symm
    fun q => ?_)
  · ext v
    simp [Submodule.topEquiv]
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rfl

end SkeinStructure.PlaneCurve

end
