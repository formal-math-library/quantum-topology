/-
The torus character of the finite-dimensional small quantum group.
-/
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants
import Canon.Lemmas.StatementNotions.SmallHopf.HomogeneousBasis
import Canon.Lemmas.StatementNotions.SmallHopf.TorusArithmetic

/-!
# The character of the torus on the small quantum group

Let `ℓ` be the order of `q`.  A character `c` of the weights acts on the small quantum group by
conjugation.  Its trace is a power of `ℓ` times the product of the sums of `ℓ` powers of `c β` and
`c (-β)` over the positive roots `β`.  So it divides a power of `ℓ` if the order of `c` is prime to
`ℓ`.

## Main results

* `StatementNotions.SmallHopf.trace_torusHom`: the trace.
* `StatementNotions.SmallHopf.exists_trace_mul_eq`: it divides a power of `ℓ`.
-/

open QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

/-- The trace of a map that is diagonal in a basis. -/
private theorem trace_eq_sum {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]
    (B : Module.Basis ι k V) {f : V →ₗ[k] V} {d : ι → k} (h : ∀ i, f (B i) = d i • B i) :
    LinearMap.trace k V f = ∑ i, d i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k B, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h, map_smul, B.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The trace of the torus.** -/
theorem trace_torusHom {w : List I} (hw : G.cartan.IsLongestWord w) (c : Multiplicative Λ →* ℂˣ)
    {φ : SmallHopf G q →ₐ[ℂ] SmallHopf G q}
    (hφ : ∀ (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q),
      rep V (φ h) * V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) =
        V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) * rep V h) :
    LinearMap.trace ℂ (SmallHopf G q) φ.toLinearMap =
      (orderOf q : ℂ) ^ Module.finrank ℤ Λ * ∏ r : Fin w.length,
        ((∑ j ∈ Finset.range (orderOf q),
          (c (.ofAdd (Finsupp.linearCombination ℤ G.root (G.cartan.wordRoot w r))) : ℂ)⁻¹ ^ j) *
        ∑ j ∈ Finset.range (orderOf q),
          (c (.ofAdd (Finsupp.linearCombination ℤ G.root (G.cartan.wordRoot w r))) : ℂ) ^ j) := by
  obtain ⟨B, hB⟩ := exists_basis (q := q) hw
  let β (r : Fin w.length) : Λ := Finsupp.linearCombination ℤ G.root (G.cartan.wordRoot w r)
  let ν (a : Fin w.length → Fin (orderOf q)) : Λ :=
    Finsupp.linearCombination ℤ G.root (∑ r, (a r : ℕ) • G.cartan.wordRoot w r)
  have hν (a) : c (.ofAdd (ν a)) = ∏ r, c (.ofAdd (β r)) ^ (a r : ℕ) := by
    simp only [ν, β, map_sum, map_nsmul, ofAdd_sum, ofAdd_nsmul, map_prod, map_pow]
  have h (i) : φ (B i) = ((c (.ofAdd (ν i.1)) : ℂ)⁻¹ * c (.ofAdd (ν i.2.1))) • B i :=
    ext_weight fun V z v hv ↦ by
      have h1 := LinearMap.congr_fun (hφ V (B i)) v
      rw [Module.End.mul_apply, Module.End.mul_apply, V.obj.degreeScale_of_mem _ hv,
        V.obj.degreeScale_of_mem _ (hB i.1 i.2.1 i.2.2 V z v hv), map_smul, ofAdd_sub, ofAdd_add,
        map_div, map_mul, mul_div_assoc, Units.val_mul, mul_smul] at h1
      rw [smul_right_injective _ (c (.ofAdd z)).ne_zero h1, map_smul, LinearMap.smul_apply,
        div_eq_inv_mul, Units.val_mul, Units.val_inv_eq_inv_val]
  have hsum (z : Fin w.length → ℂ) : ∑ a : Fin w.length → Fin (orderOf q), ∏ r, z r ^ (a r : ℕ) =
      ∏ r, ∑ j ∈ Finset.range (orderOf q), z r ^ j :=
    (Fintype.prod_sum fun r (j : Fin (orderOf q)) ↦ z r ^ (j : ℕ)).symm.trans
      (Finset.prod_congr rfl fun r _ ↦ Fin.sum_univ_eq_sum_range (z r ^ ·) _)
  rw [trace_eq_sum B (f := φ.toLinearMap) h, Finset.prod_mul_distrib, ← hsum, ← hsum,
    Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type, hν, Finset.sum_const, Finset.mul_sum, Units.coe_prod,
    Units.val_pow_eq_pow_val, inv_pow, Finset.prod_inv_distrib]
  simp [β]

/-- **The trace of the torus divides a power of the order of `q`**, if the order of the character is
prime to it. -/
theorem exists_trace_mul_eq (G : ReductiveDatum I Λ) (q : ℂˣ) [hq : Fact (G.IsFrobeniusOrder q)] :
    ∃ n : ℕ, ∀ (c : Multiplicative Λ →* ℂˣ) (m : ℕ), 0 < m → m.Coprime (orderOf q) → c ^ m = 1 →
      ∀ φ : SmallHopf G q →ₐ[ℂ] SmallHopf G q,
        (∀ (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q),
          rep V (φ h) * V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) =
            V.obj.degreeScale (fun x ↦ (c (.ofAdd x) : ℂ)) * rep V h) →
        ∃ b : ℂ, IsIntegral ℤ b ∧
          LinearMap.trace ℂ (SmallHopf G q) φ.toLinearMap * b = (orderOf q : ℂ) ^ n := by
  obtain ⟨w, hw⟩ := G.cartan.exists_isLongestWord_iff.2 G.isFiniteType
  refine ⟨Module.finrank ℤ Λ + 2 * w.length, fun c m hm hmq hc φ hφ ↦ ?_⟩
  have hz (x : Multiplicative Λ) : (c x : ℂ) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hc, MonoidHom.one_apply, Units.val_one]
  choose b hb hbq using fun x ↦ exists_sum_pow_mul_eq hm (hz x) hmq
  choose b' hb' hbq' using fun x ↦ exists_sum_pow_mul_eq hm
    (by rw [inv_pow, hz, inv_one] : (c x : ℂ)⁻¹ ^ m = 1) hmq
  let β (r : Fin w.length) : Multiplicative Λ :=
    .ofAdd (Finsupp.linearCombination ℤ G.root (G.cartan.wordRoot w r))
  refine ⟨∏ r, b' (β r) * b (β r), IsIntegral.prod _ fun r _ ↦ (hb' _).mul (hb _), ?_⟩
  rw [trace_torusHom hw c hφ, mul_assoc, ← Finset.prod_mul_distrib, pow_add, pow_mul]
  congr 1
  refine (Finset.prod_congr rfl fun r _ ↦ (mul_mul_mul_comm _ _ _ _).trans
    (congrArg₂ _ (hbq' (β r)) (hbq (β r)))).trans ?_
  simp [← pow_two]

end StatementNotions.SmallHopf

end
