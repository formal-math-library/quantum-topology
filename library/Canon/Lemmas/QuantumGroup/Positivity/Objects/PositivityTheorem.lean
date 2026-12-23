/-
The positive canonical basis of a symmetric datum.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.LayerFrame
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerSign
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.LayerRelation
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.NodeRelationsExact
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.WordSpace
import Canon.Lemmas.QuantumGroup.Positivity.Objects.FromFullFlags

/-!
# The positive canonical basis

A nested configuration with nested arrows, no groups and full flags is realised by the bundle of
its line layer over the atlas of its flags, so it has the mixed Hodge–Riemann property.  Hence
every symmetric datum has a canonical basis up to signs with structure constants in `ℕ[q, q⁻¹]`.

* `HodgeRiemann.Configuration.IsValidWith.isMixedHR_of_hasFullFlags`: the mixed property.
* `QuantumGroup.PositivityRoute.exists_positive_basis`: the positive basis.
-/

open scoped RatFunc

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}
  {arr : Fin k → c.Arrow}

/-- The mixed Hodge–Riemann property of a configuration with full flags. -/
theorem IsValidWith.isMixedHR_of_hasFullFlags (h : c.IsValidWith arr) (hn : c.IsNested)
    (ha : ∀ a, (arr a).IsNested) [IsEmpty (Fin c.numGroups)] [Nonempty c.FlagPoint]
    (hfull : c.HasFullFlags) :
    IsMixedHR h.lefschetz (c.ampleCone arr) 1 h.lefschetz.dim :=
  have : Nonempty c.PickIndex := let ⟨p⟩ := ‹Nonempty c.FlagPoint›; ⟨⟨p.1.2, p.2.2.1⟩⟩
  h.isMixedHR_of_layer hn
    (fun _ _ _ _ _ _ _ hz hd hg hgr hcl hJ hex =>
      hz.integral_mul_self_nonneg hd hg hgr hcl hJ hex)
    rfl (h.layerFrame hn ha) (h.valid.classMap_nodeRelation_mem_exactIdeal hn hfull)
    (h.classMap_layerRelation_mem_exactIdeal hn ha)

end HodgeRiemann.Configuration

namespace QuantumGroup.PositivityRoute

open HodgeRiemann

/-- Every symmetric datum has a canonical basis up to signs that contains `1` and the divided
powers and has structure constants in `ℕ[q, q⁻¹]` for the product and for `r`. -/
theorem exists_positive_basis
    {I : Type*} [Finite I] (C : CartanDatum I) (hC : ∀ i, C.pairing i i = 2) :
    ∃ B : Set (LusztigAlgebraB C), LusztigAlgebraB.IsCanonicalBasisUpToSign C B ∧
      ((1 : LusztigAlgebraB C) ∈ B ∧ ∀ (i : I) (n : ℕ),
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) n ∈ B) ∧
      (∀ b ∈ B, ∀ b' ∈ B, ∃ c : B →₀ RatFunc ℚ,
        (b * b' = c.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) ∧
          ∀ c' : B →₀ RatFunc ℚ,
            b * b' = c'.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) → c' = c) ∧
        ∀ b'', c b'' ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) ∧
      (∀ b ∈ B, ∃ d : B × B →₀ RatFunc ℚ,
        (LusztigAlgebraB.comul C b = d.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
              (p.2 : LusztigAlgebraB C)) ∧
          ∀ d' : B × B →₀ RatFunc ℚ, LusztigAlgebraB.comul C b = d'.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
              (p.2 : LusztigAlgebraB C)) →
            d' = d) ∧
        ∀ p, d p ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) :=
  exists_positive_basis_of_fullFlags
    (fun _ _ _ h hn ha _ _ hf => h.isMixedHR_of_hasFullFlags hn ha hf) C hC

end QuantumGroup.PositivityRoute
