/-
A normal subgroup of finite index whose translates cross no axis of the conjugates of given
elements.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.CrossingInvariance
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Translates that do not cross

Let a normal subgroup `S` of a residually finite group `K` act properly and coboundedly on the
plane.  Up to powers of `β`, finitely many translates of the axis of `β` cross it, and for each
of them `β` does not commute with the conjugate.  A normal subgroup of finite index of `K` that
avoids these commutators translates no axis of a conjugate of `β` to a crossing line.

## Main results

* `LowDimensionalTopology.Lerf.exists_finiteIndex_uncrossed`
-/

open Set Real
open scoped MatrixGroups UpperHalfPlane commutatorElement

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- Two lines of the plane through two points coincide. -/
theorem range_eq_range_of_two_mem {γ η : ℝ → ℍ} (hγ : ∀ s t, dist (γ s) (γ t) = |s - t|)
    (hη : ∀ s t, dist (η s) (η t) = |s - t|) {a b : ℝ} (hab : a ≠ b) (ha : η a ∈ range γ)
    (hb : η b ∈ range γ) : range η = range γ := by
  obtain ⟨P, hP⟩ := exists_axisCoord_re_eq_zero_iff hγ
  obtain ⟨A, B, τ, hτ, hval⟩ := exists_axisCoord_re_eq_exp (η := fun t => P • η t)
    fun s t => by rw [dist_smul, hη]
  rw [← hP, hval] at ha hb
  have hA : A = 0 := by
    by_contra hA
    have h2 : ∀ t, A * exp (τ * t) + B * exp (-(τ * t)) = 0 → exp (2 * (τ * t)) = -B / A :=
      fun t ht => by
        rw [eq_div_iff hA]
        have := congrArg (· * exp (τ * t)) ht
        simp only [add_mul, zero_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero] at this
        rw [← two_mul] at this
        linarith
    have h3 := exp_injective ((h2 a ha).trans (h2 b hb).symm)
    have h4 : τ ≠ 0 := fun h => by simp [h] at hτ
    exact hab (mul_left_cancel₀ h4 (by linarith))
  subst hA
  have hB : B = 0 := by simpa using ha
  refine range_eq_range_of_subset hγ hη ?_
  rintro _ ⟨t, rfl⟩
  rw [← hP, hval, hB]
  simp

variable {K : Type*} [Group K] {S : Subgroup K}

/-- An element does not commute with a conjugate whose axis crosses its own. -/
theorem not_commute_of_crosses (ρ : S →* (ℍ ≃ᵢ ℍ)) {b h : S} {γ η : ℝ → ℍ} {ℓ m : ℝ}
    (hγ : IsAxis (ρ b) γ ℓ) (hη : IsAxis (ρ h) η m) (hc : Crosses γ η) : ¬Commute b h := by
  intro hcomm
  obtain ⟨hne, _, ⟨u, rfl⟩, v, hv⟩ := hc
  have hη' : IsAxis (ρ h) (fun t => ρ b (η t)) m :=
    { dist_eq := fun s t => by rw [IsometryEquiv.dist_eq, hη.dist_eq]
      pos := hη.pos
      apply_eq := fun t => by
        rw [← IsometryEquiv.mul_apply, ← map_mul, ← hcomm.eq, map_mul, IsometryEquiv.mul_apply,
          hη.apply_eq] }
  refine hne (range_eq_range_of_two_mem hη.dist_eq hγ.dist_eq
    (show u ≠ u + ℓ by linarith [hγ.pos]) ⟨v, hv⟩ ?_)
  rw [hη.range_eq_range hη']
  exact ⟨v, show ρ b (η v) = γ (u + ℓ) by rw [hv, hγ.apply_eq]⟩

variable [S.Normal]

/-- **No crossing translates.**  There is a normal subgroup of finite index no element of which
translates an axis of a conjugate of one of finitely many given elements to a crossing line. -/
theorem exists_finiteIndex_uncrossed [Group.ResiduallyFinite K] (ρ : S →* (ℍ ≃ᵢ ℍ)) {p : ℍ}
    {D : ℝ} (hD : ∀ x : ℍ, ∃ g : S, dist x (ρ g p) ≤ D)
    (hfin : ∀ r : ℝ, {g : S | dist p (ρ g p) ≤ r}.Finite)
    (hax : ∀ s : S, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ) (F : Finset S) :
    ∃ N : Subgroup K, N.Normal ∧ N.FiniteIndex ∧ ∀ β ∈ F, ∀ k γ ℓ,
      IsAxis (ρ (MulAut.conjNormal k β)) γ ℓ → ∀ s : S, (s : K) ∈ N →
        ¬Crosses γ (fun t => ρ s (γ t)) := by
  classical
  -- finitely many translates of each axis cross it
  have hone : ∀ β : S, ∃ (γ₀ : ℝ → ℍ) (ℓ₀ : ℝ) (G : Finset S), β ≠ 1 →
      IsAxis (ρ β) γ₀ ℓ₀ ∧ (∀ g ∈ G, ⁅β, g * β * g⁻¹⁆ ≠ 1) ∧
        ∀ g u v, u ∈ Icc 0 ℓ₀ → v ∈ Icc 0 ℓ₀ → ρ g (γ₀ v) = γ₀ u →
          Crosses γ₀ (fun t => ρ g (γ₀ t)) → g ∈ G := fun β => by
    rcases eq_or_ne β 1 with rfl | hβ
    · exact ⟨fun _ => p, 0, ∅, fun h => absurd rfl h⟩
    obtain ⟨γ₀, ℓ₀, h₀⟩ := hax β hβ
    refine ⟨γ₀, ℓ₀, (hfin (2 * (dist p (γ₀ 0) + ℓ₀))).toFinset.filter
      (fun g => Crosses γ₀ (fun t => ρ g (γ₀ t))), fun _ => ⟨h₀, fun g hg he => ?_,
        fun g u v hu hv he hc => ?_⟩⟩
    · refine not_commute_of_crosses ρ (h := g * β * g⁻¹) (m := ℓ₀) h₀ ?_ (Finset.mem_filter.1 hg).2
        (commutatorElement_eq_one_iff_commute.1 he)
      exact
        { dist_eq := fun s t => by rw [IsometryEquiv.dist_eq, h₀.dist_eq]
          pos := h₀.pos
          apply_eq := fun t => by simp [IsometryEquiv.mul_apply, h₀.apply_eq] }
    · refine Finset.mem_filter.2 ⟨(hfin _).mem_toFinset.2 ?_, hc⟩
      have h1 : ∀ w ∈ Icc 0 ℓ₀, dist p (γ₀ w) ≤ dist p (γ₀ 0) + ℓ₀ := fun w hw => by
        have := dist_triangle p (γ₀ 0) (γ₀ w)
        rw [h₀.dist_eq, zero_sub, abs_neg, abs_of_nonneg hw.1] at this
        linarith [hw.2]
      calc dist p (ρ g p) ≤ dist p (γ₀ u) + dist (γ₀ u) (ρ g p) := dist_triangle _ _ _
        _ = dist p (γ₀ u) + dist (γ₀ v) p := by rw [← he, IsometryEquiv.dist_eq]
        _ ≤ 2 * (dist p (γ₀ 0) + ℓ₀) := by linarith [h1 u hu, h1 v hv, dist_comm p (γ₀ v)]
  choose γ₀ ℓ₀ G hG using hone
  choose M hMn hM using fun a : {a : K // a ≠ 1} =>
    show ∃ M : Subgroup K, (M.Normal ∧ M.FiniteIndex) ∧ a.1 ∉ M from
      let ⟨M, hM⟩ := Group.exists_finiteIndexNormalSubgroup_notMem a.1 a.2
      ⟨M.toSubgroup, ⟨M.isNormal', M.isFiniteIndex'⟩, hM⟩
  set bad : Finset {a : K // a ≠ 1} :=
    ((F.filter (· ≠ 1)).biUnion fun β => (G β).image fun g =>
      ((⁅β, g * β * g⁻¹⁆ : S) : K)).subtype (· ≠ 1)
  refine ⟨⨅ a : bad, M a, Subgroup.normal_iInf_normal fun a => (hMn a).1,
    Subgroup.finiteIndex_iInf fun a => (hMn a).2, fun β hβ k γ ℓ hγ s hs hc => ?_⟩
  set N := ⨅ a : bad, M a
  have hN : N.Normal := Subgroup.normal_iInf_normal fun a => (hMn a).1
  have hβ1 : β ≠ 1 := by
    rintro rfl
    have := hγ.apply_eq 0
    rw [map_one, map_one, IsometryEquiv.coe_one, id_eq] at this
    have h2 := hγ.dist_eq 0 (0 + ℓ)
    rw [← this, dist_self] at h2
    simp only [zero_sub, zero_add, abs_neg, abs_of_pos hγ.pos] at h2
    exact hγ.pos.ne h2
  obtain ⟨h₀, hGc, hGm⟩ := hG β hβ1
  -- the crossing moves to the axis of `β`
  set s' : S := MulAut.conjNormal k⁻¹ s with hs'
  have hs'N : (s' : K) ∈ N := by simpa [hs'] using hN.conj_mem _ hs k⁻¹
  have hconj : ∀ {x : S} {α : ℝ → ℍ} {n : ℝ}, IsAxis (ρ x) α n → ∀ y : S,
      IsAxis (ρ (y * x * y⁻¹)) (fun t => ρ y (α t)) n := fun hα y =>
    { dist_eq := fun a b => by rw [IsometryEquiv.dist_eq, hα.dist_eq]
      pos := hα.pos
      apply_eq := fun t => by simp [IsometryEquiv.mul_apply, hα.apply_eq] }
  obtain ⟨hne, _, ⟨u, rfl⟩, v, hv⟩ := hc.map hD hfin (MulAut.conjNormal k⁻¹ : S ≃* S) hγ
    (hconj hγ s) (γ' := γ₀ β) (η' := fun t => ρ s' (γ₀ β t))
    (by simpa using h₀) (by simpa [hs'] using hconj h₀ s')
  -- shifted to one period
  set i : ℤ := -⌊u / ℓ₀ β⌋ with hi
  set j : ℤ := -⌊v / ℓ₀ β⌋ with hj
  have hper : ∀ w : ℝ, w + (-⌊w / ℓ₀ β⌋ : ℤ) * ℓ₀ β ∈ Icc 0 (ℓ₀ β) := fun w => by
    have h1 := Int.floor_le (w / ℓ₀ β)
    have h2 := Int.lt_floor_add_one (w / ℓ₀ β)
    rw [le_div_iff₀ h₀.pos] at h1
    rw [div_lt_iff₀ h₀.pos] at h2
    push_cast
    constructor <;> linarith
  set g : S := β ^ i * s' * (β ^ j)⁻¹ with hg
  have hjy : ∀ w, ρ (β ^ j)⁻¹ (γ₀ β (w + j * ℓ₀ β)) = γ₀ β w := fun w => by
    rw [map_inv, map_zpow, ← h₀.zpow_apply j w, IsometryEquiv.inv_apply_self]
  have hgy : ∀ w, ρ g (γ₀ β (w + j * ℓ₀ β)) = (ρ β ^ i) (ρ s' (γ₀ β w)) := fun w => by
    rw [hg, map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hjy, map_zpow]
  have hgu : ρ g (γ₀ β (v + j * ℓ₀ β)) = γ₀ β (u + i * ℓ₀ β) := by
    rw [hgy, show ρ s' (γ₀ β v) = γ₀ β u from hv, h₀.zpow_apply]
  have hcg : Crosses (γ₀ β) (fun t => ρ g (γ₀ β t)) := by
    refine ⟨fun he => hne ?_, _, mem_range_self (u + i * ℓ₀ β), v + j * ℓ₀ β, hgu⟩
    have hmem : ∀ w, γ₀ β (w + i * ℓ₀ β) ∈ range fun t => ρ g (γ₀ β t) := fun w =>
      he ▸ mem_range_self _
    refine range_eq_range_of_subset (fun a b => ?_) h₀.dist_eq fun z ⟨w, hw⟩ => ?_
    · rw [IsometryEquiv.dist_eq, h₀.dist_eq]
    obtain ⟨t, ht⟩ := hmem w
    refine ⟨t - j * ℓ₀ β, (ρ β ^ i).injective ?_⟩
    rw [← hgy, sub_add_cancel, ← hw]
    exact ht.trans (h₀.zpow_apply i w).symm
  have hgG : g ∈ G β := hGm g _ _ (hper u) (hper v) hgu hcg
  have hnot : ((⁅β, g * β * g⁻¹⁆ : S) : K) ∉ N := fun h => by
    have hne1 : ((⁅β, g * β * g⁻¹⁆ : S) : K) ≠ 1 := fun h1 => hGc g hgG (Subtype.ext h1)
    exact hM ⟨_, hne1⟩ (Subgroup.mem_iInf.1 h ⟨⟨_, hne1⟩, Finset.mem_subtype.2
      (Finset.mem_biUnion.2 ⟨β, Finset.mem_filter.2 ⟨hβ, hβ1⟩, Finset.mem_image_of_mem _ hgG⟩)⟩)
  -- modulo `N` the element `g` is a power of `β`
  let q : S →* K ⧸ N := (QuotientGroup.mk' N).comp S.subtype
  have hqs : q s' = 1 := (QuotientGroup.eq_one_iff _).2 hs'N
  refine hnot ((QuotientGroup.eq_one_iff _).1 (show q ⁅β, g * β * g⁻¹⁆ = 1 from ?_))
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute, hg]
  simp only [map_mul, map_inv, map_zpow, hqs, mul_one]
  group
  exact Commute.refl _

end LowDimensionalTopology.Lerf
