/-
Coordinates of the baby Verma modules of the specialised De Concini-Kac form.
-/
import Canon.Lemmas.QuantumGroup.DCK.KoszulInstance
import Canon.Lemmas.QuantumGroup.DCK.VermaReduction

/-!
# The coordinates of a baby Verma module

Let `ζ` be a primitive `l`-th root of unity, `l > 1` odd and prime to every `d_i`, and `χ` a
character of the torus part.

* `Uq.exists_vermaCoordinates`: a linear map on `U_ζ` that vanishes on the left ideal
  `Uq.vermaIdeal` and sends the monomials in the `F_β` with exponents below `l` to unit vectors.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace Uq

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I} {ζ : kˣ}
  {l : ℕ} {w : List I} (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)

/-- **Coordinates of the baby Verma module**: a linear map that vanishes on its left ideal and
separates the monomials in the `F_β` with exponents below `l`. -/
theorem exists_vermaCoordinates (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w) {χ : (I →₀ ℤ) → k} (h0 : χ 0 = 1)
    (hχ : ∀ μ ν, χ (μ + ν) = χ μ * χ ν) :
    ∃ Φ : deConciniKacSpecialization k C ζ →ₗ[k] (Fin w.length → ℕ) →₀ k,
      (∀ x ∈ vermaIdeal C ζ w l χ, Φ x = 0) ∧
      ∀ a, (∀ r, a r < l) → Φ (specMonomial hC hg hw (a, 0, 0)) = single a 1 := by
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hg hw
  have : NeZero l := ⟨by omega⟩
  have hlat := isCentralLattice_specMonomial hC hl hodd hd hζ hg hw b hb
  let Φ := b.constr k fun p => if p.2.2 = 0 ∧ ∀ r, p.1 r < l then single p.1 (χ p.2.1) else 0
  have hΦ : ∀ p, Φ (b p) = if p.2.2 = 0 ∧ ∀ r, p.1 r < l then single p.1 (χ p.2.1) else 0 :=
    b.constr_basis k _
  have hspan := SetLike.ext_iff.mp (adjoin_E_eq_span_specMonomial (k := k) hC hg hw)
  -- a product of a monomial without `E_β` and an element of the subalgebra of the `E_i`
  have hE : ∀ a μ, ∀ z ∈ Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ)),
      Φ (b (a, μ, 0) * z) = counitSpec k C ζ z • Φ (b (a, μ, 0)) := fun a μ z hz => by
    refine LinearMap.eqOn_span' (f := Φ ∘ₗ LinearMap.mulLeft k (b (a, μ, 0)))
      (g := (counitSpec k C ζ).toLinearMap.smulRight (Φ (b (a, μ, 0)))) ?_ ((hspan z).mp hz)
    rintro _ ⟨c, rfl⟩
    show Φ (b (a, μ, 0) * specMonomial hC hg hw (0, 0, c)) =
      counitSpec k C ζ (specMonomial hC hg hw (0, 0, c)) • Φ (b (a, μ, 0))
    by_cases hc : c = 0
    · rw [hc, ← hb, show b (0, 0, 0) = 1 from hlat.basis_zero, map_one, mul_one, one_smul]
    · rw [counitSpec_specMonomial hC hg hw hc, zero_smul, hb, specMonomial_mul_pos, ← hb, hΦ,
        if_neg fun h => hc h.1]
  refine ⟨Φ, fun x hx => ?_, fun a ha => by rw [← hb, hΦ, if_pos ⟨rfl, ha⟩, h0]⟩
  suffices H : ∀ y, Φ (y * x) = 0 from one_mul x ▸ H 1
  refine Submodule.span_induction (p := fun x _ => ∀ y, Φ (y * x) = 0) (fun s hs => ?_)
    (fun y => by rw [mul_zero, map_zero])
    (fun a b _ _ ha hb y => by rw [mul_add, map_add, ha, hb, add_zero])
    (fun a b _ hb y => by rw [smul_eq_mul, ← mul_assoc, hb]) hx
  suffices H : ∀ p, Φ (b p * s) = 0 from LinearMap.congr_fun
    (b.ext (f₁ := Φ ∘ₗ LinearMap.mulRight k s) (f₂ := 0) H)
  rintro ⟨a, μ, c⟩
  obtain (⟨i, rfl⟩ | ⟨ν, rfl⟩) | ⟨r, rfl⟩ := hs
  · rw [hb, ← specMonomial_mul_pos, mul_assoc, ← hb, hE _ _ _ (mul_mem ((hspan _).mpr
      (hb ▸ Submodule.subset_span ⟨c, rfl⟩)) (Algebra.subset_adjoin ⟨i, rfl⟩)), map_mul,
      counitSpec_E, mul_zero, zero_smul]
  · rw [mul_sub, map_sub, ← Algebra.commutes, ← Algebra.smul_def, map_smul, hb, specMonomial_mul_K,
      map_smul, ← hb, hΦ, hΦ]
    by_cases hc : c = 0
    · rw [hc, map_zero, map_zero, AddMonoidHom.zero_apply, neg_zero, zpow_zero, Units.val_one,
        one_smul, smul_ite, smul_zero, smul_single, smul_eq_mul, hχ, mul_comm, sub_self]
    · rw [if_neg fun h => hc h.1, if_neg fun h => hc h.1, smul_zero, smul_zero, sub_zero]
  · obtain ⟨t, -, e⟩ := exists_negRootVector_eq_smul hC hg w r
    have hr : (Pi.single r l, 0, 0) =
        l • ((Pi.single r 1, 0, 0) : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) := by
      rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, ← Pi.single_smul, smul_eq_mul,
        mul_one]
    show Φ (_ * deConciniKacSpecialization.negRootVector k C ζ w r ^ l) = 0
    rw [e, smul_pow, ← specMonomial_single_neg hC hg hw, mul_smul_comm, map_smul, ← hb, hr,
      hlat.mul_nsmul, hΦ, if_neg fun h => ?_, smul_zero]
    have := h.2 r
    simp at this

end Uq

end QuantumGroup

end
