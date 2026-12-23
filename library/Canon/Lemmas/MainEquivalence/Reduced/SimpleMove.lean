import Canon.Lemmas.MainEquivalence.Reduced.Poles
import Canon.MainEquivalence.BorelForm
import Canon.MainEquivalence.RationalPoint

/-!
# Moves by a simple reflection

A family of points of a Borel subgroup at the places of a curve may be changed by a point of the
group over the field of functions and by points over the rings of the places. A product of a root
point and the representative of a simple reflection raises the degree of the simple root, if this
degree is less than minus twice the genus.

## Main definition

* `HopfAlgebra.CellDatum.BorelForm.Joined`: families that differ by such changes.

## Main result

* `HopfAlgebra.CellDatum.BorelForm.exists_degree_eq_add`
-/

noncomputable section

universe u

open AlgebraicSet CurveField
open Multiplicative (ofAdd)

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)
  [Finite ι] [P.IsReduced]

/-- A coweight on the wall of a simple root that is positive on the other positive roots. -/
theorem exists_isPos_iff_eq_or_root'_pos {i : ι} (hi : i ∈ b.support) : ∃ v : N,
    P.root' i v = 0 ∧ ∀ l, b.IsPos l ↔ l = i ∨ 0 < P.root' l v := by
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  have h (l : ι) : P.root' l (P.coreflection i r) = P.root' (P.reflectionPerm i l) r := by
    simp [RootPairing.root', RootPairing.coreflection_apply, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply, mul_comm]
  have h0 : P.root' i (r + P.coreflection i r) = 0 := by
    rw [map_add, h]
    simp [RootPairing.root', RootPairing.root_reflectionPerm]
  have h1 {l : ι} (hl : b.IsPos l) (hli : l ≠ i) : 0 < P.root' l (r + P.coreflection i r) := by
    rw [map_add, h]
    exact add_pos (hr l hl) (hr _ (hl.reflectionPerm hi hli))
  refine ⟨_, h0, fun l ↦ ⟨fun hl ↦ or_iff_not_imp_left.2 (h1 hl), ?_⟩⟩
  rintro (rfl | hl)
  · exact isPos_of_mem_support hi
  · by_contra hn
    let := P.indexNeg
    have h2 := (IsPos.neg_iff_not b l).2 hn
    have h3 (v : N) : P.root' (-l) v = -P.root' l v := by
      simp [RootPairing.root', RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm]
    rcases eq_or_ne (-l) i with h4 | h4
    · have := h3 (r + P.coreflection i r)
      rw [h4, h0] at this
      omega
    · have := h1 h2 h4
      rw [h3] at this
      omega

end RootPairing.Base

namespace HopfAlgebra.CellDatum

variable {k H F : Type u} {ι X Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [AddCommGroup Y] [Field F] [Algebra k F] (D : CellDatum k H ι X Y)

section Integral

variable {x : Place k F}

/-- A root point is integral at a place if its parameter is. -/
theorem x_mem_integralPoints (i : ι) {r : F} (hr : r ∈ x.ring) : D.x i r ∈ integralPoints k H x :=
  ⟨D.x i (⟨r, hr⟩ : x.ring), D.map_x _ i _⟩

/-- The Weyl representatives are integral. -/
theorem w_mem_integralPoints (i : ι) : D.w i ∈ integralPoints k H x :=
  ⟨D.w i, D.map_w _ i⟩

end Integral

section Move

variable [Infinite k] [D.P.IsReduced]

/-- The Weyl representative of a root normalises the subgroup of the roots on which a coweight
vanishing at the root is positive. -/
theorem w_conj_mem_rootSubgroup {v : Y} {i : ι} (hi : D.P.root' i v = 0) {g : Points k H F}
    (hg : g ∈ D.rootSubgroup {l | 0 < D.P.root' l v}) :
    D.w i * g * (D.w i)⁻¹ ∈ D.rootSubgroup {l | 0 < D.P.root' l v} := by
  have hi' : D.P.root' (D.opp i) v = 0 := by rw [D.root'_opp_apply, hi, neg_zero]
  have h := D.conj_mem_rootSubgroup hi 1 (D.conj_mem_rootSubgroup hi' (-1)
    (D.conj_mem_rootSubgroup hi 1 hg))
  rw [w]
  convert h using 1
  group

/-- A simple root splits off on the right, trivially from the unit. -/
theorem exists_eq_mul_x {v : Y} {i : ι} (hi : D.P.root' i v = 0) {g : Points k H F}
    (hg : g ∈ D.rootSubgroup (insert i {l | 0 < D.P.root' l v})) :
    ∃ u ∈ D.rootSubgroup {l | 0 < D.P.root' l v}, ∃ r : F, g = u * D.x i r ∧
      (g = 1 → u = 1 ∧ r = 0) := by
  by_cases h : g = 1
  · exact ⟨1, one_mem _, 0, by rw [h, x_zero, one_mul], fun _ ↦ ⟨rfl, rfl⟩⟩
  · obtain ⟨u, hu, r, hr⟩ := D.exists_mul_x_of_mem_rootSubgroup hi hg
    exact ⟨u, hu, r, hr, fun h' ↦ absurd h' h⟩

omit [Infinite k] [D.P.IsReduced] in
/-- The order of a torus point along a character is additive. -/
theorem ord_apply_sub_zsmul (x : Place k F) (t : Multiplicative X →* F) (χ α : X) (n : ℤ) :
    ord x (t (ofAdd (χ - n • α))) = ord x (t (ofAdd χ)) - n * ord x (t (ofAdd α)) := by
  have h0 (χ : X) : t (ofAdd χ) ≠ 0 := (t.toHomUnits (ofAdd χ)).ne_zero
  have h : t (ofAdd (χ - n • α)) = t (ofAdd χ) * (t (ofAdd α) ^ n)⁻¹ := by
    change ((t.toHomUnits (ofAdd (χ - n • α)) : Fˣ) : F) = t.toHomUnits (ofAdd χ) *
      ((t.toHomUnits (ofAdd α) : F) ^ n)⁻¹
    rw [ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, Units.val_div_eq_div_val,
      Units.val_zpow_eq_zpow_val, div_eq_mul_inv]
  rw [h, ord_mul x (h0 _) (inv_ne_zero (zpow_ne_zero _ (h0 _))), ord_inv, ord_zpow, sub_eq_add_neg]

/-- **A move by a simple reflection** at one place. -/
theorem exists_simpleMove {v : Y} {i : ι} (hi : D.P.root' i v = 0) (x : Place k F)
    {u : Points k H F} (hu : u ∈ D.rootSubgroup {l | 0 < D.P.root' l v}) (a f : F)
    (t : Multiplicative X →* F) {m : ℤ}
    (hm : ((f + a) / t (ofAdd (D.P.root i)) ∈ x.ring → m = ord x (t (ofAdd (D.P.root i)))) ∧
      ((f + a) / t (ofAdd (D.P.root i)) ∉ x.ring → m = ord x (f + a))) :
    ∃ u' ∈ D.rootSubgroup (insert i {l | 0 < D.P.root' l v}), ∃ t' : Multiplicative X →* F,
      (u' * D.tor t')⁻¹ * (D.w i * D.x i f) * (u * D.x i a * D.tor t) ∈ integralPoints k H x ∧
      (∀ χ, ord x (t' (ofAdd χ)) = ord x (t (ofAdd χ)) - D.P.coroot' i χ * m) ∧
      (u = 1 → a = 0 → t = 1 → f ∈ x.ring → u' = 1 ∧ t' = 1) := by
  have h0 (χ : X) : t (ofAdd χ) ≠ 0 := (t.toHomUnits (ofAdd χ)).ne_zero
  set c := f + a with hc
  set τ := t (ofAdd (D.P.root i)) with hτ
  have h1 := D.w_conj_mem_rootSubgroup hi (D.conj_mem_rootSubgroup hi f hu)
  set u₁ := D.w i * (D.x i f * u * (D.x i f)⁻¹) * (D.w i)⁻¹ with hu₁
  have h2 : D.w i * D.x i f * (u * D.x i a * D.tor t) = u₁ * (D.w i * D.x i c * D.tor t) := by
    rw [hu₁, hc, x_add]
    group
  by_cases hcx : c / τ ∈ x.ring
  · refine ⟨u₁, D.rootSubgroup_mono (Set.subset_insert _ _) h1, D.reflect i t, ?_, fun χ ↦ ?_,
      ?_⟩
    · have h3 : D.x i c * D.tor t = D.tor t * D.x i (c / τ) := by
        have h4 := D.tor_x t i (c / τ)
        rw [← hτ, mul_div_cancel₀ _ (h0 _)] at h4
        rw [← h4, inv_mul_cancel_right]
      rw [mul_assoc, h2, mul_assoc (D.w i), h3, ← mul_assoc (D.w i), w_tor]
      convert mul_mem (D.w_mem_integralPoints i) (D.x_mem_integralPoints i hcx) using 1
      group
    · rw [hm.1 hcx, hτ, ← ord_apply_sub_zsmul]
      simp [reflect, RootPairing.reflection_apply]
    · rintro rfl - rfl -
      refine ⟨by simp [hu₁], MonoidHom.ext fun _ ↦ rfl⟩
  · have hc0 : c ≠ 0 := fun h ↦ hcx (by rw [h, zero_div]; exact zero_mem _)
    let e : Fˣ := -(Units.mk0 c hc0)
    refine ⟨u₁ * D.x i (-c⁻¹), mul_mem (D.rootSubgroup_mono (Set.subset_insert _ _) h1)
      (D.x_mem_rootSubgroup (Set.mem_insert _ _) _), cocharacterPoint (D.P.coroot' i) e⁻¹ * t,
      ?_, fun χ ↦ ?_, ?_⟩
    · have h3 : D.x (D.opp i) c⁻¹ * D.tor t = D.tor t * D.x (D.opp i) (τ / c) := by
        have h4 := D.tor_x t (D.opp i) (τ / c)
        have h5 : t (ofAdd (D.P.root (D.opp i))) * τ = 1 := by
          rw [hτ, ← map_mul, ← ofAdd_add]
          simp [opp, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        rw [mul_div_assoc', h5, one_div] at h4
        rw [← h4, inv_mul_cancel_right]
      have h6 : D.w i * D.x i c = (D.cotor i e)⁻¹ * D.x i (-c) * D.x (D.opp i) c⁻¹ := by
        have h7 := D.x_neg_eq i (Units.mk0 c hc0)⁻¹
        simp only [inv_inv, Units.val_inv_eq_inv_val, Units.val_mk0] at h7
        rw [h7, ← x_inv]
        simp only [e, mul_assoc, inv_mul_cancel_left]
      have h7 : D.cotor i e * D.x i (-c⁻¹) = D.x i (-c) * D.cotor i e := by
        have h8 := D.cotor_x i e (-c⁻¹)
        have h9 : (e : F) ^ 2 * -c⁻¹ = -c := by
          simp only [e, Units.val_neg, Units.val_mk0]
          field_simp
        rw [← h9, ← h8, inv_mul_cancel_right]
      have h8 : D.tor (cocharacterPoint (D.P.coroot' i) e⁻¹ * t) = (D.cotor i e)⁻¹ * D.tor t := by
        have h9 : D.cotor i e * D.cotor i e⁻¹ = 1 := by
          rw [← mul_eq_left (a := D.cotor i e), ← mul_assoc, ← cotor_mul, ← cotor_mul,
            mul_inv_cancel_right]
        rw [inv_eq_of_mul_eq_one_right h9]
        exact torusPoint_mul D.torus _ _
      have h9 : D.x (D.opp i) (τ / c) ∈ integralPoints k H x := D.x_mem_integralPoints _ (by
        rw [← inv_div]
        exact (x.ring.mem_or_inv_mem _).resolve_left hcx)
      rw [mul_assoc, h2, h6, h8]
      have h10 : (D.cotor i e)⁻¹ * D.x i (-c) = D.x i (-c⁻¹) * (D.cotor i e)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h7, mul_inv_cancel_right]
      rw [h10, mul_assoc _ (D.x (D.opp i) c⁻¹), h3]
      convert h9 using 1
      group
    · rw [hm.2 hcx, ← ord_neg x c]
      have h3 : (cocharacterPoint (D.P.coroot' i) e⁻¹ * t) (ofAdd χ) =
          (-c) ^ (-D.P.coroot' i χ) * t (ofAdd χ) := by
        change ((e⁻¹ ^ D.P.coroot' i χ : Fˣ) : F) * _ = _
        rw [inv_zpow', Units.val_zpow_eq_zpow_val]
        rfl
      rw [h3, ord_mul x (zpow_ne_zero _ (neg_ne_zero.2 hc0)) (h0 _), ord_zpow]
      ring
    · rintro - rfl rfl hf
      exact absurd (by simpa [hc, hτ] using hf) hcx

end Move

namespace BorelForm

variable {D} {b : D.P.Base}

/-- Two families of points of a Borel subgroup are *joined* by a point over the field of functions
if this point carries the first to the second up to integral points. -/
def Joined (β β' : D.BorelForm F b) : Prop :=
  ∃ p : Points k H F, ∀ x, (β'.point x)⁻¹ * p * β.point x ∈ integralPoints k H x

variable [Finite ι] [D.P.IsReduced] [IsAlgClosed k] [IsCurveField k F]

/-- **A simple reflection raises a small degree.** -/
theorem exists_degree_eq_add (β : D.BorelForm F b) {i : ι} (hi : i ∈ b.support)
    (h : β.degree (D.P.root i) < -(2 * genus k F)) : ∃ (β' : D.BorelForm F b) (m : ℤ), 0 < m ∧
      β.Joined β' ∧ ∀ χ, β'.degree χ = β.degree χ + D.P.coroot' i χ * m := by
  obtain ⟨v, hv, hpos⟩ := b.exists_isPos_iff_eq_or_root'_pos hi
  have hset : {l | b.IsPos l} = insert i {l | 0 < D.P.root' l v} := Set.ext hpos
  choose u hu a hua hu1 using fun x ↦ D.exists_eq_mul_x hv (hset ▸ β.unipotent_mem x)
  obtain ⟨f, m, hm, hf⟩ := exists_degree_pos_of_lt_degree (k := k)
    (t := fun x ↦ β.torus x (ofAdd (D.P.root i))) (a := a)
    (fun x ↦ ((β.torus x).toHomUnits (ofAdd (D.P.root i))).ne_zero)
    (β.finite_torus.subset fun x hx h ↦ hx (by rw [h, MonoidHom.one_apply]))
    (β.finite_unipotent.subset fun x hx h ↦ hx (hu1 x h).2) (by
      change -∑ᶠ x, _ < _ at h
      omega)
  choose u' hu' t' ht' hord hone using fun x ↦
    D.exists_simpleMove hv x (hu x) (a x) f (β.torus x) (hf x)
  have hfin : {x | ¬ (u' x = 1 ∧ t' x = 1)}.Finite := by
    refine ((β.finite_unipotent.union β.finite_torus).union
      (finite_setOf_notMem (k := k) f)).subset fun x hx ↦ ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hx (hone x (hu1 x hn.1.1).1 (hu1 x hn.1.1).2 hn.1.2 hn.2)
  refine ⟨⟨u', t', fun x ↦ hset ▸ hu' x, hfin.subset fun x hx h ↦ hx h.1,
    hfin.subset fun x hx h ↦ hx h.2⟩, CurveField.degree m, hm, ⟨D.w i * D.x i f, fun x ↦ ?_⟩,
    fun χ ↦ ?_⟩
  · have := ht' x
    rwa [← hua] at this
  · have hβ : (Function.support fun x ↦ ord x (β.torus x (ofAdd χ))).Finite :=
      β.finite_torus.subset fun x hx h ↦ hx (by simp [h])
    change -∑ᶠ x, ord x (t' x (ofAdd χ)) = -∑ᶠ x, ord x (β.torus x (ofAdd χ)) + _
    rw [finsum_congr fun x ↦ hord x χ, finsum_sub_distrib hβ (m.hasFiniteSupport.subset fun x ↦ by
      simp), ← mul_finsum, degree_eq_finsum]
    ring

end BorelForm

end HopfAlgebra.CellDatum

end
