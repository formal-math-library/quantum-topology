/-
The coroots that an invariant form gives to the h-adic quantum group.
-/
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lie.StandardRMatrix
import Canon.QuantumGroup.HadicWeightRep

/-!
# The coroots of an invariant form

The weight representations of an h-adic quantum group read the simple coroots off the bilinear form
on the weights.  If the form is a multiple of the one that an invariant form of a Lie algebra
induces, these are the coroots of the Lie algebra.  If the simple roots span the weights, the values
of the form on the simple roots determine it, and with it the coroots.

## Main results

* `LieSubalgebra.IsChevalleyGenerators.two_mul_dualForm_root`: the coroots of the induced form.
* `QuantumGroup.IsCartanForm.coroot_iff_eq_lie`: the coroot that the form carries is the bracket
  of Chevalley generators.
* `QuantumGroup.HadicWeightRep.K_root_apply_of_lieInvariant`: the element `K_i` acts by the coroots
  of the Lie algebra.
* `QuantumGroup.IsCartanForm.eq_of_span_eq_top`: the form is determined by its values on the simple
  roots if these span the weights.
-/

open PowerSeries QuantumGroup

noncomputable section

/-- In the form that an invariant symmetric form induces on the linear forms on `H` the coroot of
the simple root `α i` is the bracket `⁅e i, f i⁆` of Chevalley generators. -/
theorem LieSubalgebra.IsChevalleyGenerators.two_mul_dualForm_root {K L ι : Type*} [Field K]
    [CharZero K] [LieRing L] [LieAlgebra K L] [Fintype ι] {H : LieSubalgebra K L}
    {α : ι → Module.Dual K H} {e f : ι → L} (h : H.IsChevalleyGenerators α e f)
    {κ : LinearMap.BilinForm K L} (hsymm : κ.IsSymm) (hinv : κ.lieInvariant L) (i : ι)
    (l : Module.Dual K H) :
    2 * H.dualForm κ (α i) l = H.dualForm κ (α i) (α i) * l ⟨⁅e i, f i⁆, (h.2.1 i).1⟩ := by
  obtain ⟨hmem, ht, hroot⟩ := h.2.1 i
  by_cases hB : Function.Bijective (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))
  · have h0 : ∀ x : H, κ ⁅e i, f i⁆ x = κ (f i) (e i) * α i x := fun x => by
      rw [hinv, ← lie_skew, (hroot x).1, map_neg, map_smul, neg_neg, smul_eq_mul, mul_comm]
    have hα : α i ⟨⁅e i, f i⁆, hmem⟩ = 2 := by
      have h1 := (hroot ⟨_, hmem⟩).1
      rw [ht.lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul K] at h1
      exact (smul_left_injective K ht.e_ne_zero h1).symm
    have hc : κ (f i) (e i) ≠ 0 := fun hc => by
      have h1 : (⟨⁅e i, f i⁆, hmem⟩ : H) = 0 := hB.1 <| LinearMap.ext fun x => by
        rw [map_zero]
        exact (h0 x).trans (by rw [hc, zero_mul, LinearMap.zero_apply])
      rw [h1, map_zero] at hα
      exact two_ne_zero hα.symm
    have hx : ∀ x : H, κ ((κ (f i) (e i))⁻¹ • (⟨⁅e i, f i⁆, hmem⟩ : H) : H) x = α i x := fun x => by
      change κ ((κ (f i) (e i))⁻¹ • ⁅e i, f i⁆) x = _
      rw [map_smul, LinearMap.smul_apply, h0, smul_eq_mul, inv_mul_cancel_left₀ hc]
    obtain ⟨y, hy⟩ := hB.2 l
    have hy' : ∀ z : H, κ y z = l z := fun z => LinearMap.congr_fun hy z
    have key : ∀ (m : Module.Dual K H) (y : H), (∀ z : H, κ y z = m z) →
        H.dualForm κ (α i) m = (κ (f i) (e i))⁻¹ * m ⟨⁅e i, f i⁆, hmem⟩ := fun m y hy => by
      rw [H.dualForm_eq_apply_of_forall_apply_eq hB hx hy, ← hy]
      change κ ((κ (f i) (e i))⁻¹ • ⁅e i, f i⁆) y = _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact congrArg _ (hsymm.eq _ _)
    rw [key l y hy', key (α i) _ hx, hα]
    ring
  · have h1 : H.dualForm κ = 0 := dif_neg hB
    rw [h1]
    simp

namespace QuantumGroup

variable {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype ι] {H : LieSubalgebra ℂ L}
  {κ : LinearMap.BilinForm ℂ L} {c : ℂ} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ H)}
  {α : ι → Module.Dual ℂ H} {e f : ι → L}

/-- **For an invariant form the coroots are those of the Lie algebra.** Let `κ` be a symmetric
invariant form on the Lie algebra `L`, let `B` be a multiple of the form that `κ` induces on the
linear forms on `H`, and let `e`, `f` be Chevalley generators of `L` for the simple roots `α`.  Then
the coroot of `α i` for the form `B` is the simple coroot `⁅e i, f i⁆` of `L`. -/
theorem IsCartanForm.coroot_iff_eq_lie [IsCartanForm B α] (hsymm : κ.IsSymm)
    (hinv : κ.lieInvariant L) (hB : B = c • H.dualForm κ) (h : H.IsChevalleyGenerators α e f)
    (i : ι) (x : H) :
    (∀ l : Module.Dual ℂ H, B (α i) l = B (α i) (α i) / 2 * l x) ↔ (x : L) = ⁅e i, f i⁆ := by
  have key : ∀ l : Module.Dual ℂ H,
      B (α i) l = B (α i) (α i) / 2 * l ⟨⁅e i, f i⁆, (h.2.1 i).1⟩ := fun l => by
    have h1 := h.two_mul_dualForm_root hsymm hinv i l
    rw [hB]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linear_combination c / 2 * h1
  have h0 : B (α i) (α i) / 2 ≠ 0 := div_ne_zero (IsCartanForm.root_self_ne_zero i) two_ne_zero
  have h1 : (x : L) = ⁅e i, f i⁆ ↔ x = ⟨⁅e i, f i⁆, (h.2.1 i).1⟩ :=
    ⟨fun hx => Subtype.ext hx, congrArg Subtype.val⟩
  rw [h1, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  exact forall_congr' fun l => by rw [key, map_sub, sub_eq_zero, mul_right_inj' h0, eq_comm]

/-- **For an invariant form the quantum group is that of the Lie algebra.** Let `κ` be a symmetric
invariant form on the Lie algebra `L`, let `B` be a multiple of the form that `κ` induces on the
linear forms on `H`, and let `e`, `f` be Chevalley generators of `L` for the simple roots `α`.  Then
the element `K_i` of the quantum group multiplies the vectors of weight `l` by `q_i ^ l (h_i)`,
where `h_i = ⁅e_i, f_i⁆` is the simple coroot of `L` and `q_i = q ^ ((α_i, α_i) / 2)`. -/
theorem HadicWeightRep.K_root_apply_of_lieInvariant [DecidableEq ι] [IsCartanForm B α]
    {Λ : AddSubgroup (Module.Dual ℂ H)} [Fact (∀ i, α i ∈ Λ)] (M : HadicWeightRep Λ B α)
    (hsymm : κ.IsSymm) (hinv : κ.lieInvariant L) (hB : B = c • H.dualForm κ)
    (h : H.IsChevalleyGenerators α e f) (i : ι) (l : Module.Dual ℂ H) {v : M.M}
    (hv : v ∈ weightSpace M.H l) :
    M.K (α i) v =
      (hadicPow (B (α i) (α i) / 2 * l ⟨⁅e i, f i⁆, (h.2.1 i).1⟩) : ℂ⟦X⟧) • v := by
  have key := (IsCartanForm.coroot_iff_eq_lie hsymm hinv hB h i ⟨_, (h.2.1 i).1⟩).2 rfl l
  rw [M.K_apply _ _ v hv, pairing, ← (IsCartanForm.isSymm (B := B) (α := α)).eq (α i) l, key,
    add_self_div_two]

/-- **The values on the simple roots determine a form** if the simple roots span the linear forms on
`𝔥`, as they do for a semisimple group. -/
theorem IsCartanForm.eq_of_span_eq_top {𝔥 ι : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]
    {B B' : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥}
    (hα : Submodule.span ℂ (Set.range α) = ⊤) (h : ∀ i j, B (α i) (α j) = B' (α i) (α j)) :
    B = B' :=
  LinearMap.ext_on_range hα fun i => LinearMap.ext_on_range hα fun j => h i j

end QuantumGroup

end
