import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CycleFamilyTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentChar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TransferConstant
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The real constant of faces cut along a family of closed sets

Weights `exp (2 u ⬝ Σ χ_l n_l)`, each exponent `χ_l` supported on the pairs that one closed set
separates, deformed by powers of a variable along a cocycle with non-zero sum round the cycle of
every set, make every set acyclic. So their torsion is, up to the gauge and a sign, one real
constant wherever the whole is acyclic.

## Main results

* `Canon.BasedChainComplex.exists_real_torsion_twist_of_cuts`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon.BasedChainComplex

/-- The value at a combination is the product of the powers of the values. -/
theorem prod_exponentChar_zpow {N : ℕ} {ι : Type*} [Fintype ι] (u : Fin N → ℂ)
    (n : ι → Fin N → ℤ) (b : ι → ℤ) :
    ∏ l, exponentChar u (n l) ^ b l = exponentChar u (∑ l, b l • n l) := by
  simp only [← AddChar.map_zsmul_eq_zpow]
  exact (map_prod (exponentChar u).toMonoidHom _ _).symm

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {d : σ → σ → ℤ}

/-- Weights `exp (2 u ⬝ Σ χ_l n_l)` cut along closed sets, which are twisted further by powers of
one more parameter along a cocycle `ψ`: if each set is acyclic, over any field, where its product
of the parameters is not one, and the exponent `a k` of the further one there is non-zero, the
torsion is, wherever the whole is acyclic, up to sign one real constant times the alternating
product of a change of bases. -/
theorem exists_real_torsion_twist_of_cuts (hd : IsSquareZero deg d) {N : ℕ} {ι : Type*} [Fintype ι]
    {χ : ι → σ → σ → ℤ}
    (hχ : ∀ l r t t' s, d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      χ l r t + χ l t s = χ l r t' + χ l t' s)
    {p : ι → σ → Prop} [∀ l, DecidablePred (p l)] (hp : ∀ l r s, p l s → d r s ≠ 0 → p l r)
    (hoff : ∀ l r s, d r s ≠ 0 → (p l r ↔ p l s) → χ l r s = 0)
    {ψ : σ → σ → ℤ} (hψ : ∀ r t t' s, d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      ψ r t + ψ t s = ψ r t' + ψ t' s)
    {m : ι → ι → ℤ} {a : ι → ℤ} (ha : ∀ k, a k ≠ 0)
    (hcut : ∀ (F : Type) [Field F] (k : ι) (t : Fˣ) (z : ι → Fˣ),
      t ^ a k * ∏ l, z l ^ m k l ≠ 1 →
      ∀ h : IsSquareZero (fun s : Subtype (p k) => deg s)
        (fun r s => twist d (fun r s => t ^ ψ r s * ∏ l, z l ^ χ l r s) r.1 s.1 :
          Subtype (p k) → Subtype (p k) → F), (ofFaces _ _ h).IsAcyclic)
    (n : ι → Fin N → ℤ) (U : Set (Fin N → ℂ))
    (hU : ∀ u ∈ U, ∀ h : IsSquareZero deg
      (twist d fun r s => exponentChar u (∑ l, χ l r s • n l) : σ → σ → ℂ),
      (ofFaces deg _ h).IsAcyclic)
    {u₀ : Fin N → ℂ} (hu₀ : u₀ ∈ U) (hreal : ∀ i, (u₀ i).im = 0) :
    ∃ K : ℝ, ∀ u ∈ U, ∀ (c : σ → ℂˣ) (b : σ → σ → ℂ) (hb : IsSquareZero deg b),
      (∀ r s, deg s = deg r + 1 → b r s * c s =
        c r * twist d (fun r s => exponentChar u (∑ l, χ l r s • n l)) r s) →
      ∃ (h : (ofFaces deg b hb).IsAcyclic) (ε : ℤˣ), h.torsion =
        ((ε : ℤ) : ℂ) * (∏ s, (c s : ℂ) ^ ((-1 : ℤ) ^ (deg s + 1))) * (K : ℂ) := by
  let L := LaurentPolynomial ℂ
  let K := FractionRing L
  let t : ℤ → Lˣ := fun j => (isUnit_T j).unit
  let e : ℂˣ →* Lˣ := Units.map (LaurentPolynomial.C : ℂ →+* L).toMonoidHom
  let f : L →+* ℂ := eval₂ (RingHom.id ℂ) 1
  let g : L →+* K := algebraMap L K
  let v : σ → σ → Lˣ := fun r s => t (ψ r s)
  have htT : ∀ j, ((t j : Lˣ) : L) = T j := fun j => rfl
  have htadd : ∀ i j, t (i + j) = t i * t j := fun i j => Units.ext (T_add i j)
  have ht0 : t 0 = 1 := Units.ext T_zero
  have htz : ∀ i b : ℤ, t i ^ b = t (i * b) := fun i b => by
    induction b using Int.induction_on with
    | zero => simp [ht0]
    | succ j hj => rw [zpow_add_one, hj, ← htadd, mul_add, mul_one]
    | pred j hj =>
      rw [zpow_sub_one, hj, mul_inv_eq_iff_eq_mul, ← htadd, mul_sub, mul_one, sub_add_cancel]
  have hv : IsCocycle d v := fun r s s' q h₁ h₂ h₃ h₄ => by
    simp only [v, ← htadd, hψ r s s' q h₁ h₂ h₃ h₄]
  have hv₁ : ∀ r s, f (v r s) = 1 := fun r s => by
    simp only [v, htT, f]
    rw [eval₂_T, one_zpow, Units.val_one]
  have he : ∀ z : ℂˣ, f (e z) = z := fun z => eval₂_C (RingHom.id ℂ) 1 (z : ℂ)
  have hfam : ∀ u, familyWeight χ (fun l => exponentChar u (n l)) =
      fun r s => exponentChar u (∑ l, χ l r s • n l) := fun u => funext₂ fun r s => by
    simp [familyWeight, prod_exponentChar_zpow]
  obtain ⟨K₀, -, hK₀⟩ := exists_torsion_ofFaces_eq_of_cycles hd χ hχ p hp hoff f g
    (IsFractionRing.injective L K) e he v hv hv₁ (fun k x h => by
      let z : ι → Kˣ := fun l => Units.map (g : L →* K) (e (x l))
      have hz : ∀ (c : ℤ) (b : ι → ℤ), Units.map (g : L →* K) (t 1) ^ c * ∏ l, z l ^ b l =
          Units.map (g : L →* K) (t c * e (∏ l, x l ^ b l)) := fun c b => by
        simp only [z, map_mul, map_prod, map_zpow]
        rw [← map_zpow, htz, one_mul]
      have hne : Units.map (g : L →* K) (t 1) ^ a k * ∏ l, z l ^ m k l ≠ 1 := fun h1 => by
        rw [hz, Units.ext_iff, Units.coe_map, Units.val_one] at h1
        have h2 : (T (a k) : L) * LaurentPolynomial.C (↑(∏ l, x l ^ m k l) : ℂ) = 1 := by
          rw [← htT]
          exact IsFractionRing.injective L K (h1.trans (map_one g).symm)
        rw [mul_comm, ← single_eq_C_mul_T, ← T_zero] at h2
        rcases AddMonoidAlgebra.single_inj.1 h2 with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact ha k h3
        · exact Units.ne_zero _ h3
      have hw : (fun r s => Units.map (g : L →* K) (v r s * e (familyWeight χ x r s))) =
          fun r s => Units.map (g : L →* K) (t 1) ^ ψ r s * ∏ l, z l ^ χ l r s :=
        funext₂ fun r s => (hz (ψ r s) fun l => χ l r s).symm
      revert h
      rw [hw]
      exact hcut K k _ z hne)
    ((fun u l => exponentChar u (n l)) '' U) (by
      rintro _ ⟨u, hu, rfl⟩
      rw [hfam]
      exact hU u hu)
  have hd₀ := hd.twist (isCocycle_familyWeight hχ fun l => exponentChar u₀ (n l))
  obtain ⟨h₀, ε₀, hε₀⟩ := hK₀ _ ⟨u₀, hu₀, rfl⟩ 1 _ hd₀ fun r s _ => by simp
  obtain ⟨K₁, hK₁⟩ := exists_torsion_ofFaces_eq_ofReal hd₀ (fun r s => by
    rw [twist, hfam, coe_exponentChar]
    have : ∀ i, u₀ i = ((u₀ i).re : ℂ) := fun i => Complex.ext rfl (hreal i)
    rw [sum_congr rfl fun i _ => by rw [this i]]
    simp only [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_exp, Complex.ofReal_im]) h₀
  refine ⟨K₁, fun u hu c b hb hg => ?_⟩
  obtain ⟨h, ε, hε⟩ := hK₀ _ ⟨u, hu, rfl⟩ c b hb fun r s hrs => (hg r s hrs).trans (by rw [hfam])
  refine ⟨h, ε * ε₀, ?_⟩
  have hK : K₀ = ((ε₀ : ℤ) : ℂ) * K₁ := by
    rw [← hK₁, hε₀]
    rcases Int.units_eq_one_or ε₀ with rfl | rfl <;> simp
  rw [hε, hK, Units.val_mul, Int.cast_mul]
  ring

end Canon.BasedChainComplex
