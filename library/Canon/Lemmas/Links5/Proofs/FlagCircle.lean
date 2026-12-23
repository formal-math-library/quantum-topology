/-
Closed curves of flags are circles.
-/
import Canon.Lemmas.Combinatorics.InvolutionColouring
import Canon.Lemmas.Links5.Proofs.FlagSpace
import Canon.Lemmas.StateCircles.ThreeTransitions
import Canon.Lemmas.Surface.ArcChainCircle
import Canon.Lemmas.Surface.PermChain

/-!
# Circles made of flags

A closed curve cut into edges has two flags for each edge, one for each of its ends. If the curve is
connected, its space is a circle, run through in one direction from half edge to half edge.

## Main definitions

* `Links5.halfEdge`: the half of an edge at the end of a flag, with a direction.
* `Links5.nextHalf`: the half edge after a half edge.

## Main results

* `Links5.nonempty_circle_homeomorph`.
-/

open Set Function StateCircles

namespace Links5

variable {Φ : Type*} {a b : Equiv.Perm Φ}

/-- The half of the edge of a flag at its end, run through from there where `c` holds and towards it
elsewhere. -/
noncomputable def halfEdge (a b : Equiv.Perm Φ) (c : Φ → Bool) (x : Φ) :
    C(unitInterval, FlagSpace ![a, b]) where
  toFun t := .point _ x (stdSimplexHomeomorphUnitInterval.symm
    (if c x then t else unitInterval.symm t))
  continuous_toFun := by
    refine (FlagSpace.continuous_point x).comp
      (stdSimplexHomeomorphUnitInterval.symm.continuous.comp ?_)
    split_ifs
    exacts [continuous_id, unitInterval.continuous_symm]

/-- The next half of an edge in the direction given by `c`. -/
def nextHalf (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) {c : Φ → Bool}
    (hca : ∀ x, c (a x) = !c x) (hcb : ∀ x, c (b x) = !c x) : Equiv.Perm Φ where
  toFun x := if c x then a x else b x
  invFun x := if c x then b x else a x
  left_inv x := by cases h : c x <;> simp [h, ha, hb, hca, hcb]
  right_inv x := by cases h : c x <;> simp [h, ha, hb, hca, hcb]

/-- Points of two halves that agree are their common ends. -/
theorem eq_or_eq_of_halfEdge_eq (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) {c : Φ → Bool}
    {x y : Φ} (hxy : x ≠ y) {s t : unitInterval} (e : halfEdge a b c x s = halfEdge a b c y t) :
    y = a x ∧ s = (if c x then 1 else 0) ∧ t = (if c y then 1 else 0) ∨
      y = b x ∧ s = (if c x then 0 else 1) ∧ t = (if c y then 0 else 1) := by
  obtain ⟨e, h⟩ := FlagSpace.point_eq_point_iff.1 e
  have e := stdSimplexHomeomorphUnitInterval.symm.injective e
  have hu : ∀ (p : Bool) (s : unitInterval),
      ((if p then s else unitInterval.symm s) = 1 ↔ s = if p then 1 else 0) ∧
        ((if p then s else unitInterval.symm s) = 0 ↔ s = if p then 0 else 1) := by
    rintro (_ | _) s <;> simp [unitInterval.symm_involutive.eq_iff]
  rw [← (hu _ s).1, ← (hu _ t).1, ← (hu _ s).2, ← (hu _ t).2, ← e, and_self, and_self]
  generalize (if c x then s else unitInterval.symm s) = u at h
  have h0 : (stdSimplexHomeomorphUnitInterval.symm u).1 0 = 0 ↔ u = 1 := by
    rw [show (stdSimplexHomeomorphUnitInterval.symm u).1 0 = 1 - u from rfl, sub_eq_zero, eq_comm,
      Subtype.ext_iff]
    rfl
  have h1 : (stdSimplexHomeomorphUnitInterval.symm u).1 1 = 0 ↔ u = 0 := by
    rw [Subtype.ext_iff]
    rfl
  by_cases hu0 : u = 0
  · refine .inr ⟨(h.eq_or_eq_of_forall_ne (i := 1) hb fun j hj => ?_).resolve_left hxy.symm, hu0⟩
    fin_cases j
    exacts [by simp [hu0], absurd rfl hj]
  · by_cases hu1 : u = 1
    · refine .inl ⟨(h.eq_or_eq_of_forall_ne (i := 0) ha fun j hj => ?_).resolve_left hxy.symm, hu1⟩
      fin_cases j
      exacts [absurd rfl hj, mt h1.1 hu0]
    · refine absurd (h.eq_of_forall_ne fun j => ?_) hxy
      fin_cases j
      exacts [mt h0.1 hu1, mt h1.1 hu0]

/-- **A connected closed curve is a circle.** -/
theorem nonempty_circle_homeomorph [Finite Φ] [Nonempty Φ] (ha : ∀ x, a (a x) = x)
    (ha' : ∀ x, a x ≠ x) (hb : ∀ x, b (b x) = x) (hb' : ∀ x, b x ≠ x)
    (hone : ∀ x y, circleSetoid a b x y) : Nonempty (Circle ≃ₜ FlagSpace ![a, b]) := by
  obtain ⟨x₀⟩ := ‹Nonempty Φ›
  obtain ⟨c, hca, hcb⟩ := exists_colouring_two_involutions a b ha ha' hb hb'
  let ν := nextHalf ha hb hca hcb
  have hν : ∀ x, ν x = if c x then a x else b x := fun _ => rfl
  have hνc : ∀ x, c (ν x) = !c x := fun x => by rw [hν]; split_ifs <;> simp [hca, hcb]
  -- all halves lie on one cycle
  have hstep : ∀ x, ν.SameCycle x (a x) ∧ ν.SameCycle x (b x) := fun x => by
    cases h : c x
    · exact ⟨.symm ⟨1, by simp [hν, h, hca, ha]⟩, 1, by simp [hν, h]⟩
    · exact ⟨⟨1, by simp [hν, h]⟩, .symm ⟨1, by simp [hν, h, hcb, hb]⟩⟩
  have hcyc : ∀ x, ν.SameCycle x₀ x := fun x =>
    circleSetoid_le (r := Equiv.Perm.SameCycle.setoid ν) (fun x => (hstep x).1)
      (fun x => (hstep x).2) (hone x₀ x)
  have hper : x₀ ∈ periodicPts ν := by
    obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite ν)
    exact ⟨n, hn, by rw [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow, hn', Equiv.Perm.one_apply]⟩
  have hm0 := minimalPeriod_pos_of_mem_periodicPts hper
  have hm : 2 ≤ minimalPeriod ν x₀ := by
    by_contra h
    have h1 : IsPeriodicPt ν 1 x₀ :=
      (show minimalPeriod ν x₀ = 1 by omega) ▸ isPeriodicPt_minimalPeriod ν x₀
    have := hνc x₀
    rw [show ν x₀ = x₀ from h1] at this
    cases h : c x₀ <;> simp [h] at this
  -- they form a closed chain
  have hinj : ∀ x, True → Injective (halfEdge a b c x) := fun x _ s t e => by
    have e := stdSimplexHomeomorphUnitInterval.symm.injective (FlagSpace.point_eq_point_iff.1 e).1
    split_ifs at e
    exacts [e, unitInterval.symm_bijective.injective e]
  have hnext : ∀ x, True → halfEdge a b c x 1 = halfEdge a b c (ν x) 0 := fun x _ => by
    simp only [halfEdge, ContinuousMap.coe_mk, hνc]
    cases h : c x
    · simpa [hν, h] using (FlagSpace.point_step (s := ![a, b]) (i := 1)
        (z := stdSimplexHomeomorphUnitInterval.symm 0) rfl x).symm
    · simpa [hν, h] using (FlagSpace.point_step (s := ![a, b]) (i := 0)
        (z := stdSimplexHomeomorphUnitInterval.symm 1) (sub_self 1) x).symm
  have hsep : ∀ (x y : Φ) (s t : unitInterval), True → True → x ≠ y →
      halfEdge a b c x s = halfEdge a b c y t →
        y = ν x ∧ s = 1 ∧ t = 0 ∨ x = ν y ∧ s = 0 ∧ t = 1 := fun x y s t _ _ hxy e => by
    rcases eq_or_eq_of_halfEdge_eq ha hb hxy e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      cases h : c x <;> simp [hν, h, hca, hcb, ha, hb]
  obtain ⟨γ, hγ, hinj, hr, -⟩ := (Surface.isClosedChain_ofFn_pow ν (halfEdge a b c)
    (fun _ => True) (fun _ _ => trivial) hinj hnext hsep x₀ trivial hm
    ((Equiv.Perm.coe_pow _ _).symm ▸ isPeriodicPt_minimalPeriod ν x₀) fun k hk hkm e =>
      not_isPeriodicPt_of_pos_of_lt_minimalPeriod hk.ne' hkm
        (show ν^[k] x₀ = x₀ from Equiv.Perm.coe_pow ν k ▸ e)).exists_circle
  refine ⟨(hγ.isClosedEmbedding hinj).isEmbedding.toHomeomorphOfSurjective fun p => ?_⟩
  rw [← mem_range, hr]
  obtain ⟨x, z, rfl⟩ := FlagSpace.exists_point p
  obtain ⟨n, hn⟩ := (hcyc x).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow, ← iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow] at hn
  refine mem_iUnion₂.2 ⟨_, List.mem_ofFn.2 ⟨⟨n % _, Nat.mod_lt _ hm0⟩, rfl⟩, ?_⟩
  obtain ⟨t, rfl⟩ := stdSimplexHomeomorphUnitInterval.symm.surjective z
  refine ⟨if c x then t else unitInterval.symm t, ?_⟩
  simp only [hn, halfEdge, ContinuousMap.coe_mk]
  split_ifs <;> simp

end Links5
