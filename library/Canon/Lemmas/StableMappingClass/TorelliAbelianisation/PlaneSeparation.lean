/-
Quadratic refinements separate the values of an additive function of symplectic planes.
-/
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.PlaneReduction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Separation by quadratic refinements

For each quadratic refinement `q` of the form modulo two let a homomorphism take the value
`q a * q b` at the plane of `a`, `b`, as the Birman–Craggs homomorphism of `q` does at a separating
twist of genus one.  An element of the span of all values that all these homomorphisms kill is
zero: the values `planeTerm` of the Boolean monomials of degree at most two in a basis span, and
the refinements, which are given freely on the basis, take independent values on them.

## Main results

* `StableMappingClass.TorelliAbelianisation.PlaneLaw.eq_zero_of_forall_quadratic`
-/

noncomputable section

namespace StableMappingClass.TorelliAbelianisation

variable {ι H V : Type*} [AddCommGroup H] [Module ℤ H] [AddCommGroup V]
  {ω : LinearMap.BilinForm ℤ H} {X : H → H → V} {e f : ι → H}

/-- The quadratic refinement with prescribed values on the members of a symplectic family. -/
def familyQuadratic [Fintype ι] (ω : LinearMap.BilinForm ℤ H) (e f : ι → H)
    (s : ι ⊕ ι → ZMod 2) (x : H) : ZMod 2 :=
  ∑ i, ((ω x (f i) : ZMod 2) * (ω x (e i) : ZMod 2) + (ω x (f i) : ZMod 2) * s (.inl i) +
    (ω x (e i) : ZMod 2) * s (.inr i))

/-- The pairing in the coordinates of a symplectic family. -/
theorem IsSymplecticFamily.apply_eq_sum [Fintype ι] (h : IsSymplecticFamily ω e f) (hω : ω.IsAlt)
    (x y : H) : ω x y = ∑ i, (ω y (f i) * ω x (e i) - ω y (e i) * ω x (f i)) := by
  obtain ⟨hs, hfe⟩ := h.right_left hω
  have hy : y = ∑ i, (ω y (f i) • e i - ω y (e i) • f i) := by
    refine sub_eq_zero.1 (h.complete _ fun k => ⟨?_, ?_⟩)
    · rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
        Finset.sum_eq_single k (fun i _ hi => by simp [h.left_left, hfe i k hi])
          (fun hk => absurd (Finset.mem_univ k) hk)]
      simp [hs, hω.self_eq_zero]
    · rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
        Finset.sum_eq_single k (fun i _ hi => by simp [h.right_right, h.left_right i k hi])
          (fun hk => absurd (Finset.mem_univ k) hk)]
      simp [h.self, hω.self_eq_zero]
  conv_lhs => rw [hy]
  simp

/-- `familyQuadratic` is a quadratic refinement of the form modulo two. -/
theorem familyQuadratic_add [Fintype ι] (h : IsSymplecticFamily ω e f) (hω : ω.IsAlt)
    (s : ι ⊕ ι → ZMod 2) (x y : H) : familyQuadratic ω e f s (x + y) =
      familyQuadratic ω e f s x + familyQuadratic ω e f s y + (ω x y : ZMod 2) := by
  rw [h.apply_eq_sum hω x y, familyQuadratic, familyQuadratic, familyQuadratic, Int.cast_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, LinearMap.add_apply, Int.cast_add, Int.cast_sub, Int.cast_mul,
    CharTwo.sub_eq_add]
  ring

/-- `familyQuadratic` has the prescribed values on the family. -/
theorem familyQuadratic_apply [Fintype ι] (h : IsSymplecticFamily ω e f) (hω : ω.IsAlt)
    (s : ι ⊕ ι → ZMod 2) (x : ι ⊕ ι) :
    familyQuadratic ω e f s (Sum.elim e f x) = s x := by
  obtain ⟨hs, hfe⟩ := h.right_left hω
  rcases x with i | i
  · rw [familyQuadratic, Finset.sum_eq_single i
      (fun k _ hk => by simp [h.left_left, h.left_right i k hk.symm])
      (fun hi => absurd (Finset.mem_univ i) hi)]
    simp [h.left_left, h.self]
  · rw [familyQuadratic, Finset.sum_eq_single i
      (fun k _ hk => by simp [h.right_right, hfe i k hk.symm])
      (fun hi => absurd (Finset.mem_univ i) hi)]
    simp [h.right_right, hs]

/-- The combination of values that belongs to the product of two members of the family. -/
def pairTerm [DecidableEq ι] (ω : LinearMap.BilinForm ℤ H) (X : H → H → V) (e f : ι → H)
    (x y : ι ⊕ ι) : V :=
  if Sum.elim id id x = Sum.elim id id y then X (e (Sum.elim id id x)) (f (Sum.elim id id x))
  else pairValue ω X (Sum.elim e f x) (Sum.elim e f y)

/-- The combination of values that belongs to a Boolean monomial of degree at most two in the
family: one, a member, or a product of two, `r` putting the members in order. -/
def planeTerm [DecidableEq ι] {n : ℕ} (ω : LinearMap.BilinForm ℤ H) (X : H → H → V)
    (e f : ι → H) (nxt : ι → ι) (i₀ : ι) (r : ι ⊕ ι → Fin n) :
    Option ((ι ⊕ ι) ⊕ {p : (ι ⊕ ι) × (ι ⊕ ι) // r p.1 < r p.2}) → V
  | none => constValue ω X (e i₀) (f i₀) (e (nxt i₀)) (f (nxt i₀))
  | some (.inl x) => linearValue ω X (Sum.elim e f x) (e (nxt (Sum.elim id id x)))
      (f (nxt (Sum.elim id id x)))
  | some (.inr p) => pairTerm ω X e f p.1.1 p.1.2

omit [AddCommGroup H] [Module ℤ H] in
/-- The value at `x : ι ⊕ ι` is a member of its pair. -/
theorem elim_mem_pair (e f : ι → H) (x : ι ⊕ ι) :
    Sum.elim e f x = e (Sum.elim id id x) ∨ Sum.elim e f x = f (Sum.elim id id x) := by
  rcases x with i | i <;> simp

/-- Among three or more indices there is one apart from any two. -/
theorem exists_ne_ne_of_card [Fintype ι] (h : 3 ≤ Fintype.card ι) (i j : ι) :
    ∃ k, i ≠ k ∧ j ≠ k := by
  classical
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i, j} : Finset ι)) (t := Finset.univ) (lt_of_le_of_lt Finset.card_le_two h)
  exact ⟨k, fun e => hk (by simp [e]), fun e => hk (by simp [e])⟩

namespace PlaneLaw

variable [Fintype ι] (hX : PlaneLaw ω X) (hth : ∀ i j : ι, ∃ k, i ≠ k ∧ j ≠ k)

include hX hth

omit [Fintype ι] in
/-- The values of the monomials span the planes. -/
theorem spansPlanes_planeTerm [DecidableEq ι] (hf : IsSymplecticFamily ω e f) {nxt : ι → ι}
    (hnxt : ∀ i, i ≠ nxt i) (i₀ : ι) {n : ℕ} {r : ι ⊕ ι → Fin n} (hr : r.Injective) :
    SpansPlanes (AddSubgroup.closure (Set.range (planeTerm ω X e f nxt i₀ r))) ω X e f := by
  set M := AddSubgroup.closure (Set.range (planeTerm ω X e f nxt i₀ r))
  have hmem : ∀ k, planeTerm ω X e f nxt i₀ r k ∈ M := fun k =>
    AddSubgroup.subset_closure ⟨k, rfl⟩
  refine hX.spansPlanes_of_core hth hf (fun i => ?_) (fun i j hij u v hu hv => ?_)
    (fun i u hu => ?_) ⟨i₀, nxt i₀, hnxt i₀, hmem none⟩
  · rcases lt_or_gt_of_ne (hr.ne (show (Sum.inl i : ι ⊕ ι) ≠ .inr i by simp)) with h | h
    · simpa [planeTerm, pairTerm] using hmem (some (.inr ⟨(.inl i, .inr i), h⟩))
    · simpa [planeTerm, pairTerm] using hmem (some (.inr ⟨(.inr i, .inl i), h⟩))
  · obtain ⟨k, hik, hjk⟩ := hth i j
    obtain ⟨u', v', F⟩ := hf.exists_sixFrame₂ hX.isAlt hu hv hij hik hjk
    obtain ⟨x, hxi, rfl⟩ : ∃ x : ι ⊕ ι, Sum.elim id id x = i ∧ Sum.elim e f x = u := by
      rcases hu with rfl | rfl
      exacts [⟨.inl i, rfl, rfl⟩, ⟨.inr i, rfl, rfl⟩]
    obtain ⟨y, hyj, rfl⟩ : ∃ y : ι ⊕ ι, Sum.elim id id y = j ∧ Sum.elim e f y = v := by
      rcases hv with rfl | rfl
      exacts [⟨.inl j, rfl, rfl⟩, ⟨.inr j, rfl, rfl⟩]
    have hxy : x ≠ y := fun h => hij (by rw [← hxi, h, hyj])
    rcases lt_or_gt_of_ne (hr.ne hxy) with h | h
    · simpa [planeTerm, pairTerm, hxi, hyj, hij] using hmem (some (.inr ⟨(x, y), h⟩))
    · rw [hX.pairValue_comm F.framePair]
      simpa [planeTerm, pairTerm, hxi, hyj, hij.symm] using hmem (some (.inr ⟨(y, x), h⟩))
  · refine ⟨nxt i, hnxt i, ?_⟩
    rcases hu with rfl | rfl
    · exact hmem (some (.inl (.inl i)))
    · exact hmem (some (.inl (.inr i)))

omit hth [Fintype ι] in
/-- The value at `pairValue` of a homomorphism given on planes by a quadratic refinement. -/
theorem map_pairValue {q : H → ZMod 2} (hq : ∀ x y, q (x + y) = q x + q y + (ω x y : ZMod 2))
    (β : V →+ ZMod 2) (hβ : ∀ a b, ω a b = 1 → β (X a b) = q a * q b) {a b c d p r : H}
    (F : SixFrame ω a b c d p r) : β (pairValue ω X a c) = q a * q c := by
  rw [hX.pairValue_eq F.framePair F.ab F.bc, map_add, hβ _ _ (by simp [F.ab, F.ac]),
    hβ _ _ F.ab, hq, F.bc, Int.cast_zero, add_zero, mul_add, add_right_comm,
      CharTwo.add_self_eq_zero,
    zero_add]

omit hth [Fintype ι] in
/-- The value at `linearValue` of such a homomorphism. -/
theorem map_linearValue {q : H → ZMod 2} (hq : ∀ x y, q (x + y) = q x + q y + (ω x y : ZMod 2))
    (β : V →+ ZMod 2) (hβ : ∀ a b, ω a b = 1 → β (X a b) = q a * q b) {a b c d p r : H}
    (F : SixFrame ω a b c d p r) : β (linearValue ω X a c d) = q a := by
  have v := F.values hX.isAlt
  have F1 : SixFrame ω a b d (-c) p r := by constructor <;> simp [v]
  have F2 : SixFrame ω a b (c + d) d p r := by constructor <;> simp [v]
  rw [linearValue, map_add, map_add, hX.map_pairValue hq β hβ F,
    hX.map_pairValue hq β hβ F1, hX.map_pairValue hq β hβ F2, hq, F.cd, Int.cast_one]
  have h : ∀ u w z : ZMod 2, u * (w + z + 1) + u * w + u * z = u := by decide
  exact h _ _ _

omit hth [Fintype ι] in
/-- The value at `constValue` of such a homomorphism. -/
theorem map_constValue {q : H → ZMod 2} (hq : ∀ x y, q (x + y) = q x + q y + (ω x y : ZMod 2))
    (β : V →+ ZMod 2) (hβ : ∀ a b, ω a b = 1 → β (X a b) = q a * q b) {a b c d p r : H}
    (F : SixFrame ω a b c d p r) : β (constValue ω X a b c d) = 1 := by
  have v := F.values hX.isAlt
  have F1 : SixFrame ω (a + b) b c d p r := by constructor <;> simp [v]
  rw [constValue, map_add, map_add, hX.map_linearValue hq β hβ F,
    hX.map_linearValue hq β hβ (F.turn hX.isAlt), hX.map_linearValue hq β hβ F1, hq, F.ab,
    Int.cast_one]
  have h : ∀ u w : ZMod 2, u + w + 1 + u + w = 1 := by decide
  exact h _ _

omit [Fintype ι] in
/-- The value at `pairTerm` of such a homomorphism. -/
theorem map_pairTerm [DecidableEq ι] (hf : IsSymplecticFamily ω e f) {q : H → ZMod 2}
    (hq : ∀ x y, q (x + y) = q x + q y + (ω x y : ZMod 2)) (β : V →+ ZMod 2)
    (hβ : ∀ a b, ω a b = 1 → β (X a b) = q a * q b) {x y : ι ⊕ ι} (hxy : x ≠ y) :
    β (pairTerm ω X e f x y) = q (Sum.elim e f x) * q (Sum.elim e f y) := by
  by_cases h : Sum.elim id id x = Sum.elim id id y
  · rw [pairTerm, if_pos h, hβ _ _ (hf.self _)]
    rcases x with i | i <;> rcases y with j | j <;>
      simp_all [mul_comm]
  · obtain ⟨k, hik, hjk⟩ := hth (Sum.elim id id x) (Sum.elim id id y)
    obtain ⟨x', y', F⟩ :=
      hf.exists_sixFrame₂ hX.isAlt (elim_mem_pair e f x) (elim_mem_pair e f y) h hik hjk
    rw [pairTerm, if_neg h, hX.map_pairValue hq β hβ F]

/-- An element of the span of the values of all planes that is killed, for every quadratic
refinement `q`, by a homomorphism with value `q a * q b` at the plane of `a`, `b`, is zero. -/
theorem eq_zero_of_forall_quadratic (hf : IsSymplecticFamily ω e f) {z : V}
    (hz : z ∈ AddSubgroup.closure {v | ∃ a b, ω a b = 1 ∧ X a b = v})
    (hsep : ∀ q : H → ZMod 2, (∀ x y, q (x + y) = q x + q y + (ω x y : ZMod 2)) →
      ∃ β : V →+ ZMod 2, (∀ a b, ω a b = 1 → β (X a b) = q a * q b) ∧ β z = 0) : z = 0 := by
  classical
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · refine (AddSubgroup.closure_le (K := (⊥ : AddSubgroup V))).2 ?_ hz
    rintro v ⟨a, b, hab, -⟩
    simp [hf.complete a fun i => isEmptyElim i] at hab
  choose nxt hnxt hnxt' using fun i => hth i i
  let r : ι ⊕ ι → Fin (Fintype.card (ι ⊕ ι)) := Fintype.equivFin _
  have hr : r.Injective := (Fintype.equivFin _).injective
  have hM := hX.spansPlanes_planeTerm hth hf hnxt i₀ hr
  have hle : AddSubgroup.closure {v | ∃ a b, ω a b = 1 ∧ X a b = v} ≤
      AddSubgroup.closure (Set.range (planeTerm ω X e f nxt i₀ r)) := by
    rw [AddSubgroup.closure_le]
    rintro v ⟨a, b, hab, rfl⟩
    exact hX.mem_of_spansPlanes hth hf hM hab
  have hz' : z ∈ Submodule.span ℤ (Set.range (planeTerm ω X e f nxt i₀ r)) := by
    rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure]
    exact hle hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.1 hz'
  have hval : ∀ s : ι ⊕ ι → ZMod 2, (c none : ZMod 2) + ∑ x, (c (some (.inl x)) : ZMod 2) * s x +
      ∑ p : {p : (ι ⊕ ι) × (ι ⊕ ι) // r p.1 < r p.2},
        (c (some (.inr p)) : ZMod 2) * (s p.1.1 * s p.1.2) = 0 := by
    intro s
    have hq := familyQuadratic_add hf hX.isAlt s
    obtain ⟨β, hβ, h0⟩ := hsep _ hq
    rw [map_sum] at h0
    rw [Fintype.sum_option, Fintype.sum_sum_type, ← add_assoc] at h0
    rw [← h0]
    obtain ⟨k, hk0, hk1⟩ := hth i₀ (nxt i₀)
    simp only [planeTerm, map_zsmul, zsmul_eq_mul,
      hX.map_constValue hq β hβ (hf.sixFrame hX.isAlt (hnxt i₀) hk0 hk1), mul_one]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      obtain ⟨k, hk, hk'⟩ := hth (Sum.elim id id x) (nxt (Sum.elim id id x))
      obtain ⟨x', F⟩ := hf.exists_sixFrame hX.isAlt (elim_mem_pair e f x) (hnxt _) hk hk'
      rw [hX.map_linearValue hq β hβ F, familyQuadratic_apply hf hX.isAlt]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hX.map_pairTerm hth hf hq β hβ (fun h => (h ▸ p.2).false),
        familyQuadratic_apply hf hX.isAlt, familyQuadratic_apply hf hX.isAlt]
  have h0 : (c none : ZMod 2) = 0 := by simpa using hval 0
  have h1 : ∀ x, (c (some (.inl x)) : ZMod 2) = 0 := by
    intro x
    have h := hval (Pi.single x 1)
    have hp : ∀ p : {p : (ι ⊕ ι) × (ι ⊕ ι) // r p.1 < r p.2},
        (Pi.single x 1 : ι ⊕ ι → ZMod 2) p.1.1 * (Pi.single x 1 : ι ⊕ ι → ZMod 2) p.1.2 = 0 := by
      intro p
      by_cases h1 : p.1.1 = x
      · rw [Pi.single_eq_of_ne (fun h2 => (lt_irrefl _ (h2 ▸ h1 ▸ p.2)) : p.1.2 ≠ x), mul_zero]
      · rw [Pi.single_eq_of_ne h1, zero_mul]
    simp only [h0, hp, mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy])
      (fun hx => absurd (Finset.mem_univ x) hx), Pi.single_eq_same, mul_one] at h
    exact h
  have h2 : ∀ p, (c (some (.inr p)) : ZMod 2) = 0 := by
    intro p
    have h := hval (fun y => if y = p.1.1 ∨ y = p.1.2 then 1 else 0)
    simp only [h0, h1, zero_mul, Finset.sum_const_zero, zero_add] at h
    rw [Finset.sum_eq_single p ?_ (fun hp => absurd (Finset.mem_univ p) hp)] at h
    · simpa using h
    · intro p' _ hp'
      by_cases ha : (p'.1.1 = p.1.1 ∨ p'.1.1 = p.1.2) ∧ (p'.1.2 = p.1.1 ∨ p'.1.2 = p.1.2)
      · exfalso
        have hlt := p'.2
        have hlt' := p.2
        rcases ha with ⟨ha | ha, hb | hb⟩ <;> rw [ha, hb] at hlt
        · exact lt_irrefl _ hlt
        · exact hp' (Subtype.ext (Prod.ext ha hb))
        · exact lt_asymm hlt hlt'
        · exact lt_irrefl _ hlt
      · rcases not_and_or.1 ha with ha | ha <;> simp [ha]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hev : (c k : ZMod 2) = 0 := by
    rcases k with _ | x | p
    exacts [h0, h1 x, h2 p]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hev
  rw [hm, show ((2 : ℕ) : ℤ) * m = m + m by push_cast; ring, add_zsmul, hX.add_self]

end PlaneLaw

end StableMappingClass.TorelliAbelianisation
