import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.BoxBound
import Canon.Lemmas.SmallIndexSubfactors.FixedPoints.Index
import Canon.Lemmas.Subfactor.Intermediate.Projection
import Canon.Lemmas.Subfactor.JonesTowerStructure

/-!
# Automorphisms fixing an irreducible subfactor of index below three

An automorphism `θ` of `M` that fixes `N` pointwise gives, through a dual basis, an element of
`N' ∩ M₁`. For an irreducible inclusion of index below three this box is spanned by `1` and `e₁`,
so `θ x = a x + (1 - a) E x`, which is multiplicative only for `a = 1` or for `a = -1` with `N` the
fixed points of an outer action of the group of order two. So for an index below three other than
`2` the automorphism is trivial.

## Main result

* `FarTopology.Subfactor.eq_self_of_fixes_bottom`
-/

open Subfactor Subfactor.Tower SmallIndexSubfactors
open VonNeumannAlgebra (jonesIndex)

universe u

namespace FarTopology.Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- An automorphism of `T 1` fixing `T 0` is a combination of the identity and the expectation
when the box is spanned by `1` and `e₁`. -/
theorem exists_eq_smul_add_smul_cexp (h : IsAlgebraicJonesTower T e tr)
    (hirr : ∀ x ∈ T 1, (∀ n ∈ T 0, n * x = x * n) → ∃ c : ℂ, x = c • (1 : B))
    (hτ : 1 < 3 * (tr (e 1)).re) (hτ1 : (tr (e 1)).re < 1) (θ : T 1 ≃⋆ₐ[ℂ] T 1)
    (hθ : ∀ x : T 1, (x : B) ∈ T 0 → θ x = x) :
    ∃ a : ℂ, ∀ x : T 1, (θ x : B) = a • (x : B) + (1 - a) • cexp T tr 0 x := by
  obtain ⟨n, u, v, huv⟩ := exists_isBasisPair h
  let u' : Fin n → T 1 := fun i => ⟨u i, huv.1 i⟩
  let U : B := ∑ i, (θ (u' i) : B) * e 1 * v i
  have hmul : ∀ x : T 1, U * x * e 1 = (θ x : B) * e 1 := fun x => by
    let c : Fin n → T 1 := fun i => ⟨cexp T tr 0 (v i * x), h.mono 0 (cexp_mem T tr 0 _)⟩
    have hx : x = ∑ i, u' i * c i := Subtype.ext (by
      simpa only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, u', c] using
        (IsBasisPair.sum_mul_cexp h huv x.2).symm)
    calc U * x * e 1 = ∑ i, (θ (u' i) : B) * (e 1 * (v i * x) * e 1) := by
          simp only [U, Finset.sum_mul, mul_assoc]
      _ = ∑ i, (θ (u' i) : B) * cexp T tr 0 (v i * x) * e 1 :=
          Finset.sum_congr rfl fun i _ => by
            rw [e_mul_mul_e_eq_cexp h (mul_mem (huv.2.1 i) x.2), mul_assoc]
      _ = (θ x : B) * e 1 := by
          rw [← Finset.sum_mul]
          congr 1
          conv_rhs => rw [hx]
          simp only [map_sum, map_mul, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [hθ (c i) (cexp_mem T tr 0 _)]
  have hU : U ∈ T 2 := sum_mem fun i _ =>
    mul_mem (mul_mem (h.mono 1 (θ (u' i)).2) (h.e_mem 0)) (h.mono 1 (huv.2.1 i))
  have hcomm : ∀ m ∈ T 0, m * U = U * m := fun m hm => by
    refine sub_eq_zero.1 (Intermediate.eq_zero_of_forall_mul_e h 0 fun x hx => ?_)
    have hm1 : m ∈ T 1 := h.mono 0 hm
    have e1 := hmul (⟨m, hm1⟩ * ⟨x, hx⟩)
    rw [map_mul, hθ ⟨m, hm1⟩ hm] at e1
    simp only [MulMemClass.coe_mul] at e1
    rw [sub_mul, sub_mul, sub_eq_zero]
    calc m * U * x * e 1 = m * (U * x * e 1) := by simp only [mul_assoc]
      _ = m * ((θ ⟨x, hx⟩ : B) * e 1) := by rw [hmul ⟨x, hx⟩]
      _ = U * m * x * e 1 := by rw [← mul_assoc, ← e1]; simp only [mul_assoc]
  obtain ⟨a, b, hab⟩ := exists_eq_smul_one_add_smul_e h hirr hτ hτ1 hU hcomm
  have hx : ∀ x : T 1, (θ x : B) = a • (x : B) + b • cexp T tr 0 x := fun x => by
    refine sub_eq_zero.1 (h.eq_zero_of_mul_e 0
      (sub_mem (θ x).2 (add_mem ((T 1).smul_mem x.2 a)
        ((T 1).smul_mem (h.mono 0 (cexp_mem T tr 0 _)) b))) ?_)
    rw [sub_mul, sub_eq_zero, ← hmul x, hab]
    simp only [add_mul, smul_mul_assoc, one_mul]
    rw [e_mul_mul_e_eq_cexp h x.2]
  have h1 := hx 1
  rw [map_one, OneMemClass.coe_one, cexp_of_mem h (one_mem (T 0)), ← add_smul] at h1
  have hab1 : a + b = 1 := by
    have h2 := congrArg tr h1
    rw [map_smul, h.tr_one, smul_eq_mul, mul_one] at h2
    exact h2.symm
  refine ⟨a, fun x => ?_⟩
  rw [hx x, show b = 1 - a from eq_sub_of_add_eq' hab1]

/-- The multiplicative maps of this form are the identity and the reflection in `T 0`. -/
theorem eq_one_or_eq_neg_one (h : IsAlgebraicJonesTower T e tr) (θ : T 1 ≃⋆ₐ[ℂ] T 1) {a : ℂ}
    (hθ : ∀ x : T 1, (θ x : B) = a • (x : B) + (1 - a) • cexp T tr 0 x) (hne : T 0 ≠ T 1) :
    a = 1 ∨ a = -1 := by
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ T 1, y ∉ T 0 := by
    by_contra hc
    push Not at hc
    exact hne (le_antisymm (h.mono 0) hc)
  let x : T 1 := ⟨y, hy⟩ - ⟨cexp T tr 0 y, h.mono 0 (cexp_mem T tr 0 y)⟩
  have hxE : cexp T tr 0 (x : B) = 0 := by
    show cexp T tr 0 (y - cexp T tr 0 y) = 0
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (cexp T tr 0 y),
      cexp_add h hy ((T 1).smul_mem (h.mono 0 (cexp_mem T tr 0 y)) _),
      cexp_smul h _ (h.mono 0 (cexp_mem T tr 0 y)), cexp_of_mem h (cexp_mem T tr 0 y),
      neg_one_smul, add_neg_cancel]
  have hx0 : (x : B) ≠ 0 := fun hx => hy0 (by
    rw [show y = cexp T tr 0 y from sub_eq_zero.1 hx]
    exact cexp_mem T tr 0 y)
  have hxs : cexp T tr 0 (star (x : B)) = 0 := by rw [cexp_star h x.2, hxE, star_zero]
  have hmul : (θ (x * star x) : B) = θ x * θ (star x) := by rw [map_mul, MulMemClass.coe_mul]
  rw [hθ, hθ, hθ, StarMemClass.coe_star, MulMemClass.coe_mul, StarMemClass.coe_star, hxE, hxs,
    smul_zero, add_zero, add_zero, smul_mul_smul_comm] at hmul
  set w : B := (x : B) * star (x : B) with hw
  have hw1 : w ∈ T 1 := mul_mem x.2 (star_mem x.2)
  by_contra hc
  push Not at hc
  have h1 : (1 - a) • (cexp T tr 0 w + a • w) = 0 := by
    rw [smul_add, smul_smul, sub_mul, one_mul, sub_smul a, ← sub_eq_zero.2 hmul]
    abel
  have h2 : cexp T tr 0 w + a • w = 0 :=
    (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm hc.1))
  have h3 := congrArg tr h2
  rw [map_add, tr_cexp h hw1, map_smul, smul_eq_mul, map_zero] at h3
  obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos 1 (star (x : B)) (star_mem x.2)
    (star_ne_zero.2 hx0)
  rw [star_star, ← hw] at hr'
  rw [hr', ← one_add_mul, mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · exact hc.2 (eq_neg_of_add_eq_zero_right h3)
  · exact hr.ne' (Complex.ofReal_eq_zero.1 h3)

/-- **No symmetries below index three.** An automorphism of `M` fixing pointwise an irreducible
subfactor `N` of index less than `3` and different from `2` is the identity. -/
theorem eq_self_of_fixes_bottom {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hirr : IsIrreducible N M) {r : ℝ} (hr : 1 < r) (hr3 : r < 3) (hr2 : r ≠ 2)
    (hidx : jonesIndex N M = ENNReal.ofReal r)
    (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (hθ : ∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N → θ x = x) (x : M.toStarSubalgebra) :
    θ x = x := by
  classical
  obtain ⟨B, _, _, _, _, T, e, tr, hJ⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hN hM hirr.1 (by rw [hidx]; simp)
  have h := hJ.isAlgebraic
  obtain ⟨t, ht, ht'⟩ := h.exists_tau_pos
  have hrt : r = t⁻¹ := by
    have e1 := hJ.jonesIndex_eq
    rw [hidx, ht', Complex.ofReal_re,
      ENNReal.ofReal_eq_ofReal_iff (by linarith) (inv_pos.2 ht).le] at e1
    exact e1
  have ht1 : t < 1 := by
    have := (inv_lt_one_iff₀ (a := r)).2 (Or.inr hr)
    rwa [hrt, inv_inv] at this
  have ht3 : 1 < 3 * t := by
    have h3 : t⁻¹ < 3 := hrt ▸ hr3
    rw [inv_lt_iff_one_lt_mul₀ ht] at h3
    linarith
  obtain ⟨ι, hι, -⟩ := hJ.exists_equiv
  have hirr' : ∀ z ∈ T 1, (∀ n ∈ T 0, n * z = z * n) → ∃ c : ℂ, z = c • (1 : B) := by
    intro z hz hzc
    obtain ⟨c, hc⟩ := hirr.2 _ (ι.symm ⟨z, hz⟩).2
      (VonNeumannAlgebra.mem_commutant_iff.2 fun m hm => by
        refine congrArg Subtype.val (?_ : (⟨m, hirr.1 hm⟩ : M.toStarSubalgebra) * ι.symm ⟨z, hz⟩ =
          ι.symm ⟨z, hz⟩ * ⟨m, hirr.1 hm⟩)
        refine EquivLike.injective ι (Subtype.ext ?_)
        simpa only [map_mul, ι.apply_symm_apply, MulMemClass.coe_mul] using
          hzc _ ((hι ⟨m, hirr.1 hm⟩).2 hm))
    refine ⟨c, ?_⟩
    have e1 := congrArg ι (show ι.symm ⟨z, hz⟩ = c • 1 from Subtype.ext hc)
    rw [ι.apply_symm_apply, map_smul, map_one] at e1
    exact congrArg Subtype.val e1
  let θ' : T 1 ≃⋆ₐ[ℂ] T 1 := (ι.symm.trans θ).trans ι
  have hθ'0 : ∀ y : T 1, (y : B) ∈ T 0 → θ' y = y := fun y hy => by
    show ι (θ (ι.symm y)) = y
    rw [hθ _ ((hι _).1 (by rwa [ι.apply_symm_apply])), ι.apply_symm_apply]
  obtain ⟨a, ha⟩ := exists_eq_smul_add_smul_cexp h hirr' (by rwa [ht', Complex.ofReal_re])
    (by rwa [ht', Complex.ofReal_re]) θ' hθ'0
  have hne : T 0 ≠ T 1 := fun he => by
    have e1 := h.e_eq_one_of_eq 0 he
    rw [zero_add] at e1
    rw [e1, h.tr_one] at ht'
    exact ht1.ne (Complex.ofReal_eq_one.1 ht'.symm)
  have hθ' : ∀ y, ι (θ y) = θ' (ι y) := fun y => by
    show _ = ι (θ (ι.symm (ι y)))
    rw [ι.symm_apply_apply]
  rcases eq_one_or_eq_neg_one h θ' ha hne with rfl | rfl
  · refine EquivLike.injective ι (Subtype.ext ?_)
    rw [hθ', ha, one_smul, sub_self, zero_smul, add_zero]
  exfalso
  -- a reflection makes `N` the fixed points of an outer action of the group of order two
  have hsq : ∀ y, θ (θ y) = y := fun y => by
    refine EquivLike.injective ι (Subtype.ext ?_)
    have hy := (ι y).2
    have hEy := h.mono 0 (cexp_mem T tr 0 (ι y : B))
    rw [hθ', hθ', ha, ha, cexp_add h ((T 1).smul_mem hy _) ((T 1).smul_mem hEy _),
      cexp_smul h _ hy, cexp_smul h _ hEy, cexp_of_mem h (cexp_mem T tr 0 _)]
    module
  have hfix : ∀ y : M.toStarSubalgebra, θ y = y → (y : H →L[ℂ] H) ∈ N := fun y hy => by
    refine (hι y).1 ?_
    have e1 := congrArg (fun w => (ι w : B)) hy
    simp only [hθ', ha] at e1
    have e2 : (2 : ℂ) • cexp T tr 0 (ι y : B) = (2 : ℂ) • (ι y : B) := by
      rw [show (2 : ℂ) • cexp T tr 0 (ι y : B) =
        ((-1 : ℂ) • (ι y : B) + (1 - -1 : ℂ) • cexp T tr 0 (ι y : B)) + (ι y : B) by module, e1]
      module
    rw [← smul_right_injective B (two_ne_zero (α := ℂ)) e2]
    exact cexp_mem T tr 0 _
  let α : ℤˣ →* (M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra) :=
    { toFun := fun g => if g = 1 then 1 else θ
      map_one' := if_pos rfl
      map_mul' := fun g k => by
        rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or k with rfl | rfl
        · simp
        · simp
        · simp
        · refine StarAlgEquiv.ext fun y => ?_
          simp [hsq] }
  have hα1 : α (-1) = θ := by simp [α]
  have hmem : ∀ y : M.toStarSubalgebra,
      (y : H →L[ℂ] H) ∈ N ↔ ∀ g ∈ (Set.univ : Set ℤˣ), α g y = y := fun y =>
    ⟨fun hy g _ => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [map_one]; rfl
      · rw [hα1, hθ y hy],
    fun hy => hfix y (by rw [← hα1]; exact hy _ trivial)⟩
  have hout : IsOuterAction M α := by
    rintro g hg ⟨w, hw, hw', hwx⟩
    obtain rfl : g = -1 := (Int.units_eq_one_or g).resolve_left hg
    rw [hα1] at hwx
    obtain ⟨c, hc⟩ := hirr.2 _ w.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun m hm => by
      have e1 := hwx ⟨m, hirr.1 hm⟩
      rw [hθ _ hm] at e1
      have e2 : (⟨m, hirr.1 hm⟩ : M.toStarSubalgebra) * w = w * ⟨m, hirr.1 hm⟩ := by
        conv_lhs => rw [e1]
        rw [mul_assoc, hw, mul_one]
      exact congrArg Subtype.val e2)
    refine hne (le_antisymm (h.mono 0) fun y hy => ?_)
    obtain ⟨y', hy'⟩ : ∃ y', ι y' = ⟨y, hy⟩ := ⟨ι.symm ⟨y, hy⟩, ι.apply_symm_apply _⟩
    have hid : θ y' = y' := by
      rw [hwx, show w = c • 1 from Subtype.ext hc, smul_mul_assoc, one_mul, smul_mul_assoc,
        star_smul, star_one, mul_smul_comm, mul_one, smul_smul]
      have hc1 := hw'
      rw [show w = c • 1 from Subtype.ext hc, star_smul, star_one, smul_mul_smul_comm, one_mul]
        at hc1
      conv_rhs => rw [← one_mul y', ← hc1, smul_mul_assoc, one_mul]
    have := (hι y').2 (hfix y' hid)
    rwa [hy'] at this
  have hidx2 := jonesIndex_eq_subgroup_index hout hM (P := N) (Q := M) (S := ⊥) ⟨hirr.1, hmem⟩
    ⟨le_rfl, fun y => ⟨fun _ g hg => by
      obtain rfl : g = 1 := hg
      exact action_one_apply y, fun _ => y.2⟩⟩
  rw [hidx, Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_units_int, Nat.cast_ofNat,
    ENNReal.ofReal_eq_ofNat] at hidx2
  exact hr2 hidx2

end FarTopology.Subfactor
