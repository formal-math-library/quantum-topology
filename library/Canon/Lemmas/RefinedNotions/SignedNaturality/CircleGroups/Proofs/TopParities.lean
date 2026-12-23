/-
The parity of the hat tops of a pair of families of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.HatSettings
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.Tops

/-!
# Parities of hat tops

The sign change of the odd points multiplies the class of a hat top by one sign, which does not
depend on the hat top.  The number of sign changes in a product adds up.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.HasParity σ m P θ n`: the chain `θ` has the parity `n`.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsHatTop.exists_hasParity`,
  `RefinedNotions.SignedNaturality.SignRule.IsHatTop.neg_one_pow_eq`: hat tops have one parity.
* `RefinedNotions.SignedNaturality.SignRule.HasParity.product`: products.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.SignRule

variable {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k} {i j l : Fin N}
  {hij : i ≠ j} {θ θ' : torsionGenerators D m i j →₀ ℤ} {n n' : ℕ}

/-- Sign changes whose numbers differ by an even number are equal. -/
theorem involution_pow_eq {S : Set (D.Generator i j)} (h : (-1 : ℤˣ) ^ n = (-1) ^ n') :
    σ.involution S ^ n = σ.involution S ^ n' := by
  have he : Even (n + n') := (neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide)).1 (by
    rw [pow_add, h, Int.units_mul_self])
  have hz : (n : ZMod 2) = n' := CharTwo.add_eq_zero.1 (by
    exact_mod_cast ZMod.natCast_eq_zero_iff_even.2 he)
  exact Finsupp.lhom_ext fun x r => by rw [involution_pow_single, involution_pow_single, hz]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {J : Fin N → Fin N → D.PathOn}
  {K : D.FamilyOn}

/-- Sign changes of boundaries are boundaries. -/
theorem IsLawful.involution_pow_mem_range (hσ : σ.IsLawful m)
    (hP : Δ.IsRegularPath 3 i j hij (J i j)) {S : Set (D.Generator i j)} {s : S →₀ ℤ}
    (hs : s ∈ LinearMap.range (σ.differential m (J i j) S)) (n : ℕ) :
    (σ.involution S ^ n) s ∈ LinearMap.range (σ.differential m (J i j) S) := by
  obtain ⟨b, rfl⟩ := hs
  refine ⟨(-1 : ℤ) ^ n • (σ.involution _ ^ n) b, ?_⟩
  rw [map_smul, hσ.differential_involution_pow hP, smul_smul, ← mul_pow]
  simp

/-- **The sign change of a hat top** is a hat top. -/
theorem IsHatTop.involution_pow (hσ : σ.IsLawful m) (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (h : σ.IsHatTop m (J i j) θ) (n : ℕ) : σ.IsHatTop m (J i j) ((σ.involution _ ^ n) θ) := by
  obtain ⟨hone, M, e, hM, ht⟩ := h
  have hd := fun s => hσ.differential_involution_pow hP n (S₁ := torsionGenerators D m i j) s
  refine ⟨hone, M, e, hM, add_zero e ▸ ht.map_of_bijective (fun x => ?_)
    (shiftsDegree_differential hM hij) (shiftsDegree_differential hM hij) (fun s hs => ?_)
    (fun s _ => ⟨fun h => ?_, fun h => hσ.involution_pow_mem_range hP h n⟩)
    fun v hv => ⟨(σ.involution _ ^ n) v, ?_, ?_⟩⟩
  · rw [involution_pow_single, add_zero]
    exact Finsupp.single_mem_supported ℤ _ rfl
  · rw [hd, hs, map_zero, smul_zero]
  · simpa only [involution_pow_involution_pow] using hσ.involution_pow_mem_range hP h n
  · rw [hd, hv, map_zero, smul_zero]
  · rw [involution_pow_involution_pow, sub_self]
    exact zero_mem _

/-- The chain `θ` of torsion generators has the *parity* `n`: up to boundaries, the sign change of
the odd points multiplies it by `(-1) ^ n`. -/
def HasParity (σ : SignRule D.Surface D.d) (m : Fin D.k) (P : D.PathOn)
    (θ : torsionGenerators D m i j →₀ ℤ) (n : ℕ) : Prop :=
  σ.involution _ θ - (-1 : ℤˣ) ^ n • θ ∈
    LinearMap.range (σ.differential m P (torsionGenerators D m i j))

/-- **Hat tops** have a parity. -/
theorem IsHatTop.exists_hasParity (hσ : σ.IsLawful m) (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (h : σ.IsHatTop m (J i j) θ) : ∃ n, σ.HasParity m (J i j) θ n := by
  obtain ⟨u, hu⟩ := (h.involution_pow hσ hP 1).exists_unit h
  rw [pow_one] at hu
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨0, hu⟩
  · exact ⟨1, by rwa [HasParity, pow_one]⟩

/-- **Any two hat tops** have the same parity. -/
theorem IsHatTop.neg_one_pow_eq (hσ : σ.IsLawful m) (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (h : σ.IsHatTop m (J i j) θ) (hn : σ.HasParity m (J i j) θ n) (h' : σ.IsHatTop m (J i j) θ')
    (hn' : σ.HasParity m (J i j) θ' n') : (-1 : ℤˣ) ^ n = (-1) ^ n' := by
  obtain ⟨v, hv⟩ := h.exists_unit h'
  obtain ⟨-, M, e, -, ht⟩ := h
  have hι := hσ.involution_pow_mem_range hP hv 1
  rw [pow_one, map_sub, Units.smul_def v, map_smul] at hι
  rw [HasParity, Units.smul_def] at hn hn'
  rw [Units.smul_def] at hv
  refine Units.ext (sub_eq_zero.1 (ht.isFreeTop.eq_zero_of_smul_mem_range _ ?_))
  have h1 := add_mem (sub_mem hι hn) (Submodule.smul_mem _ (v : ℤ) hn')
  have h2 := sub_mem h1 (Submodule.smul_mem _ (((-1 : ℤˣ) ^ n' : ℤˣ) : ℤ) hv)
  convert h2 using 1
  module

/-- Sign changes keep parities. -/
theorem HasParity.involution_pow (hσ : σ.IsLawful m) (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (h : σ.HasParity m (J i j) θ n) (q : ℕ) :
    σ.HasParity m (J i j) ((σ.involution _ ^ q) θ) n := by
  have := hσ.involution_pow_mem_range hP h q
  rwa [map_sub, Units.smul_def, map_smul, ← Module.End.mul_apply, ← pow_succ, pow_succ',
    Module.End.mul_apply] at this

/-- **The parity of a product** of cycles. -/
theorem HasParity.product (hσ : σ.IsLawful m) {f₁ f₂ f₃ : Flavour}
    (H : IsProductSetting D m f₁ f₂ f₃ (torsionGenerators D m i j) (torsionGenerators D m j l)
      (torsionGenerators D m i l))
    (h₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (h₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (hθ : σ.differential m (J i j) _ θ = 0) (hn : σ.HasParity m (J i j) θ n)
    {u : torsionGenerators D m j l →₀ ℤ} (hu : σ.differential m (J j l) _ u = 0)
    (hn' : σ.HasParity m (J j l) u n') :
    σ.HasParity m (J i l) (σ.product m K _ _ _ θ u) (D.d + (n + n')) := by
  obtain ⟨b, hb⟩ := hn
  obtain ⟨c, hc⟩ := hn'
  refine ⟨(-1 : ℤˣ) ^ D.d • (σ.product m K _ _ _ b (σ.involution _ u) + (-1 : ℤˣ) ^ n •
    σ.product m K _ _ _ (σ.involution _ θ) c), ?_⟩
  rw [hσ.involution_product H.ne.1 H.ne.2.1 H.ne.2.2 hK]
  simp only [Units.smul_def, map_smul, map_add, map_sub, hσ.differential_product H h₁ h₂ h₃ hK,
    hσ.differential_involution h₁, hσ.differential_involution h₂, hθ, hu, hb, hc,
    involution_involution, map_zero, neg_zero, add_zero, zero_add, LinearMap.zero_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, pow_add, Units.val_mul]
  module

end RefinedNotions.SignedNaturality.SignRule
