/-
Crossings of paths with the translates of the loops `a i`.
-/
import Canon.Lemmas.StableMappingClass.Boundaries.Groups
import Canon.Lemmas.StableMappingClass.FreeModel.RibbonInvariance

/-!
# Crossings with the protected loops

For a generator `a i` and an element `u`, the linking numbers of the chords `h, h a i` with the
chord `1, u` form an element of the group ring.  As a function of `u` it is a derivation, and it
commutes with every automorphism that fixes the relator and `a i`, because these preserve the
ribbon order.

## Main definitions

* `StableMappingClass.Boundaries.cut i u`: the crossings.
* `StableMappingClass.Boundaries.cosetAction H`: left translations on the chains of cosets of `H`.

## Main results

* `StableMappingClass.Boundaries.cut_mul`, `StableMappingClass.Boundaries.cut_map`.
* `StableMappingClass.Boundaries.cut_genA_self`, `StableMappingClass.Boundaries.cut_genB_self`,
  `StableMappingClass.Boundaries.cut_of_lt`: values on the generators.
-/

namespace StableMappingClass.Boundaries

open FreeModel Surface.Johnson MonoidAlgebra

noncomputable section

variable {g : ℕ}

/-- Only finitely many translates of a chord are linked with a given chord from `1`. -/
theorem finite_cut (a u : FreeGroup (Fin g ⊕ Fin g)) :
    {h | linking h (h * a) 1 u ≠ 0}.Finite := by
  refine ((finite_linking a u).preimage inv_injective.injOn).subset fun h hh => ?_
  have := linking_mul_left h⁻¹ h (h * a) 1 u
  rw [inv_mul_cancel, inv_mul_cancel_left, mul_one] at this
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, this] at hh ⊢
  exact hh

/-- The crossings of the chord from `1` to `u` with the translates of the loop `a i`. -/
def cut (i : Fin g) (u : FreeGroup (Fin g ⊕ Fin g)) :
    MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g)) :=
  MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun h => linking h (h * genA i) 1 u)
    (finite_cut _ u))

/-- The coefficients are linking numbers. -/
@[simp]
theorem coeff_cut (i : Fin g) (u h : FreeGroup (Fin g ⊕ Fin g)) :
    (cut i u).coeff h = linking h (h * genA i) 1 u := rfl

/-- The crossings form a derivation. -/
theorem cut_mul (i : Fin g) (u v : FreeGroup (Fin g ⊕ Fin g)) :
    cut i (u * v) = cut i u + single u 1 * cut i v := by
  ext h
  have := linking_mul_left u (u⁻¹ * h) (u⁻¹ * h * genA i) 1 v
  rw [mul_inv_cancel_left, ← mul_assoc, mul_inv_cancel_left, mul_one] at this
  simp [← linking_add_right h (h * genA i) 1 u (u * v), this]

/-- The trivial chord crosses nothing. -/
@[simp]
theorem cut_one (i : Fin g) : cut i (1 : FreeGroup (Fin g ⊕ Fin g)) = 0 := by
  ext h; simp [linking]

/-- The crossings of an inverse. -/
theorem cut_inv (i : Fin g) (u : FreeGroup (Fin g ⊕ Fin g)) :
    cut i u⁻¹ = -(single u⁻¹ 1 * cut i u) := by
  have := cut_mul i u⁻¹ u
  rw [inv_mul_cancel, cut_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm

/-- An automorphism that fixes the relator and `a i` carries the crossings along. -/
theorem cut_map {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hθ : θ ∈ wordStabilizer g) {i : Fin g}
    (ha : θ (genA i) = genA i) (u : FreeGroup (Fin g ⊕ Fin g)) :
    cut i (θ u) = MonoidAlgebra.mapDomainRingHom ℤ θ.toMonoidHom (cut i u) := by
  ext h
  obtain ⟨h, rfl⟩ := θ.surjective h
  have := linking_map hθ h (h * genA i) 1 u
  rw [map_mul, ha, map_one] at this
  simp [Finsupp.mapDomain_apply θ.injective, this]

/-! ### Values on the generators -/

/-- A point other than `1` compared with `1`. -/
theorem keyLe_one_left {u : FreeGroup (Fin g ⊕ Fin g)} (hu : u ≠ 1) : keyLe 1 u = 0 :=
  if_neg (not_le.2 (ribbonKey_lt_one hu))

/-- Every point comes no later than `1`. -/
theorem keyLe_one_right (u : FreeGroup (Fin g ⊕ Fin g)) : keyLe u 1 = 1 := by
  rcases eq_or_ne u 1 with rfl | hu
  · exact if_pos le_rfl
  · exact if_pos (ribbonKey_lt_one hu).le

/-- The crossings at one translate through the keys. -/
theorem coeff_cut_eq_keyLe (i : Fin g) (u h : FreeGroup (Fin g ⊕ Fin g)) :
    (cut i u).coeff h = keyLe (h * genA i) u - keyLe h u := by
  rw [coeff_cut, linking, keyLe_one_right, keyLe_one_right]
  ring

/-- The key of two letters that do not cancel. -/
theorem ribbonKey_mk_pair {s t : (Fin g ⊕ Fin g) × Bool} (h : t ≠ (s.1, !s.2)) :
    ribbonKey (FreeGroup.mk [s, t]) =
      [letterRank s, turn g (letterRank (s.1, !s.2)) (letterRank t), 4 * g] := by
  have hred : FreeGroup.IsReduced [s, t] := by
    refine FreeGroup.isReduced_cons_cons.2 ⟨fun h₁ => ?_, FreeGroup.IsReduced.singleton⟩
    by_contra h₂
    exact h (Prod.ext h₁.symm (Bool.eq_not.2 (Ne.symm h₂)))
  rw [ribbonKey, FreeGroup.toWord_mk, hred.reduce_eq]
  simp [wordKey]

/-- The crossings of one edge with a loop vanish away from their common ends. -/
theorem coeff_cut_of_eq_zero (i : Fin g) (x : Fin g ⊕ Fin g) {h : FreeGroup (Fin g ⊕ Fin g)}
    (h₁ : h ≠ 1) (h₂ : h ≠ (genA i)⁻¹) (h₃ : h ≠ FreeGroup.of x)
    (h₄ : h ≠ FreeGroup.of x * (genA i)⁻¹) : (cut i (FreeGroup.of x)).coeff h = 0 := by
  have hi : (FreeGroup.mk [(Sum.inl i, true)] : FreeGroup (Fin g ⊕ Fin g)) = genA i := rfl
  have hx : (FreeGroup.mk [(x, true)] : FreeGroup (Fin g ⊕ Fin g)) = FreeGroup.of x := rfl
  have e₁ : h⁻¹ ≠ 1 := inv_ne_one.2 h₁
  have e₂ : h⁻¹ ≠ genA i := fun e => h₂ (by rw [← e, inv_inv])
  have e₃ : h⁻¹ * FreeGroup.of x ≠ 1 := fun e => h₃ (inv_mul_eq_one.1 e)
  have e₄ : h⁻¹ * FreeGroup.of x ≠ genA i := fun e => h₄ (by rw [← e]; group)
  have := ribbonBtw_edge_iff 1 (Sum.inl i, true) (x, true) (r := h⁻¹) e₁
    (by rwa [one_mul, hi]) (by rwa [hx]) (by rwa [one_mul, hi, hx])
  rw [one_mul, hi, hx] at this
  have h' := linking_mul_left h⁻¹ h (h * genA i) 1 (FreeGroup.of x)
  rw [inv_mul_cancel, inv_mul_cancel_left, mul_one] at h'
  rw [coeff_cut, ← h', linking_eq_arcIndicator, arcIndicator, arcIndicator, sub_eq_zero]
  congr 1
  simp [e₁, e₃, this]

/-- Comparing two keys that agree in the first turn. -/
theorem keyLe_eq_of_keys {u v : FreeGroup (Fin g ⊕ Fin g)} {p q : List ℕ} (hu : ribbonKey u = p)
    (hv : ribbonKey v = q) : keyLe u v = if p ≤ q then 1 else 0 := by
  rw [keyLe, hu, hv]

/-- Keys of single letters compare by their first turns. -/
theorem key_le_key {a b m : ℕ} : ([a, m] : List ℕ) ≤ [b, m] ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    exact not_lt.2 h (List.cons_lt_cons_iff.2 (Or.inl (not_le.1 hlt)))
  · intro h
    rcases h.lt_or_eq with h | rfl
    exacts [(List.cons_lt_cons_iff.2 (Or.inl h)).le, le_rfl]

/-- The key of two letters compared with that of the first letter alone. -/
theorem key_cons_le_key {a t m n : ℕ} : ([a, t, m] : List ℕ) ≤ [a, n] ↔ t < n := by
  rcases lt_trichotomy t n with h | rfl | h
  · exact iff_of_true
      (List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, List.cons_lt_cons_iff.2 (Or.inl h)⟩)).le h
  · exact iff_of_false (not_le.2 (List.cons_lt_cons_iff.2
      (Or.inr ⟨rfl, List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, List.nil_lt_cons _ _⟩)⟩))) (lt_irrefl _)
  · exact iff_of_false (not_le.2 (List.cons_lt_cons_iff.2
      (Or.inr ⟨rfl, List.cons_lt_cons_iff.2 (Or.inl h)⟩))) h.asymm

open scoped Classical in
/-- The coefficients of a monomial. -/
theorem coeff_monomial (u h : FreeGroup (Fin g ⊕ Fin g)) :
    (single u (1 : ℤ)).coeff h = if h = u then 1 else 0 := by
  simp [Finsupp.single_apply, eq_comm]

open scoped Classical in
/-- The coefficients of the unit. -/
theorem coeff_unit (h : FreeGroup (Fin g ⊕ Fin g)) :
    (1 : MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g))).coeff h = if h = 1 then 1 else 0 := by
  rw [MonoidAlgebra.one_def, coeff_monomial]

/-- The crossings of the loop with its own translates. -/
theorem cut_genA_self (i : Fin g) : cut i (genA i) = 1 - single (genA i) 1 := by
  classical
  have hi := i.isLt
  have hne : genA i ≠ (1 : FreeGroup (Fin g ⊕ Fin g)) := FreeGroup.of_ne_one _
  have ka : ribbonKey (genA i) = [4 * (i : ℕ), 4 * g] := ribbonKey_mk_singleton (Sum.inl i, true)
  have ka' : ribbonKey (genA i)⁻¹ = [4 * (i : ℕ) + 2, 4 * g] :=
    ribbonKey_mk_singleton (Sum.inl i, false)
  have kaa : ribbonKey (genA i * genA i) =
      [4 * (i : ℕ), turn g (4 * (i : ℕ) + 2) (4 * (i : ℕ)), 4 * g] :=
    ribbonKey_mk_pair (s := (Sum.inl i, true)) (t := (Sum.inl i, true)) (by simp)
  ext h
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_unit, coeff_monomial]
  rcases eq_or_ne h 1 with rfl | h₁
  · rw [coeff_cut_eq_keyLe, one_mul, keyLe_one_left hne, keyLe_eq_of_keys ka ka,
      if_pos le_rfl, if_pos rfl, if_neg hne.symm]
  rcases eq_or_ne h (genA i) with rfl | h₃
  · rw [coeff_cut_eq_keyLe, keyLe_eq_of_keys kaa ka, keyLe_eq_of_keys ka ka, if_pos le_rfl,
      if_pos rfl, if_neg hne, if_neg]
    simp [turn, key_cons_le_key]; omega
  rcases eq_or_ne h (genA i)⁻¹ with rfl | h₂
  · rw [coeff_cut_eq_keyLe, inv_mul_cancel, keyLe_one_left hne, keyLe_eq_of_keys ka' ka,
      if_neg h₁, if_neg h₃, if_neg]
    simp [key_le_key]
  rw [coeff_cut_of_eq_zero i _ h₁ h₂ h₃ (by simpa using h₁), if_neg h₁, if_neg h₃, sub_zero]

open scoped Classical in
/-- The crossings of an edge other than `a i` with the translates of the loop `a i`, through the
positions of the half-edges. -/
theorem cut_of_ne (i : Fin g) {x : Fin g ⊕ Fin g} (hx : x ≠ Sum.inl i) :
    cut i (FreeGroup.of x) =
      (if 4 * (i : ℕ) ≤ letterRank (x, true) then 1 else 0) -
        (if 4 * (i : ℕ) + 2 ≤ letterRank (x, true) then single (genA i)⁻¹ 1 else 0) -
        (if 4 * (i : ℕ) < letterRank (x, false) then single (FreeGroup.of x) 1 else 0) +
        (if 4 * (i : ℕ) + 2 < letterRank (x, false) then
          single (FreeGroup.of x * (genA i)⁻¹) 1 else 0) := by
  have hg := i.isLt
  have hτ := letterRank_lt (x, true)
  have hσ := letterRank_lt (x, false)
  have n₁ : FreeGroup.of x ≠ (1 : FreeGroup (Fin g ⊕ Fin g)) := FreeGroup.of_ne_one _
  have n₂ : (genA i)⁻¹ ≠ (1 : FreeGroup (Fin g ⊕ Fin g)) :=
    inv_ne_one.2 (FreeGroup.of_ne_one _)
  have n₃ : FreeGroup.of x * (genA i)⁻¹ ≠ 1 := fun e =>
    hx (FreeGroup.of_injective (mul_inv_eq_one.1 e))
  have n₄ : FreeGroup.of x ≠ (genA i)⁻¹ := fun e => by
    have := congrArg FreeGroup.toWord e
    simp [FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have n₅ : FreeGroup.of x * (genA i)⁻¹ ≠ (genA i)⁻¹ := fun e => n₁ (mul_eq_right.1 e)
  have n₆ : FreeGroup.of x * (genA i)⁻¹ ≠ FreeGroup.of x := fun e => n₂ (mul_eq_left.1 e)
  have r₁ : letterRank (x, false) ≠ 4 * (i : ℕ) + 2 := fun e =>
    hx (Prod.ext_iff.1 (letterRank_injective (a₂ := (Sum.inl i, false)) e)).1
  have r₂ : letterRank (x, false) ≠ 4 * (i : ℕ) := fun e => by
    simpa using (Prod.ext_iff.1 (letterRank_injective (a₂ := (Sum.inl i, true)) e)).2
  have ka : ribbonKey (genA i) = [4 * (i : ℕ), 4 * g] := ribbonKey_mk_singleton (Sum.inl i, true)
  have ka' : ribbonKey (genA i)⁻¹ = [4 * (i : ℕ) + 2, 4 * g] :=
    ribbonKey_mk_singleton (Sum.inl i, false)
  have kx : ribbonKey (FreeGroup.of x) = [letterRank (x, true), 4 * g] :=
    ribbonKey_mk_singleton (x, true)
  have kxa : ribbonKey (FreeGroup.of x * genA i) =
      [letterRank (x, true), turn g (letterRank (x, false)) (4 * (i : ℕ)), 4 * g] :=
    ribbonKey_mk_pair (s := (x, true)) (t := (Sum.inl i, true)) (by simp)
  have kxa' : ribbonKey (FreeGroup.of x * (genA i)⁻¹) =
      [letterRank (x, true), turn g (letterRank (x, false)) (4 * (i : ℕ) + 2), 4 * g] :=
    ribbonKey_mk_pair (s := (x, true)) (t := (Sum.inl i, false)) (by simp [Ne.symm hx])
  have v₁ : keyLe (genA i) (FreeGroup.of x) =
      if 4 * (i : ℕ) ≤ letterRank (x, true) then 1 else 0 := by
    rw [keyLe_eq_of_keys ka kx]
    exact if_congr (by simp [key_le_key]) rfl rfl
  have v₂ : keyLe (genA i)⁻¹ (FreeGroup.of x) =
      if 4 * (i : ℕ) + 2 ≤ letterRank (x, true) then 1 else 0 := by
    rw [keyLe_eq_of_keys ka' kx]
    exact if_congr (by simp [key_le_key]) rfl rfl
  have v₃ : keyLe (FreeGroup.of x * genA i) (FreeGroup.of x) =
      if 4 * (i : ℕ) < letterRank (x, false) then 0 else 1 := by
    rw [keyLe_eq_of_keys kxa kx]
    by_cases hlt : 4 * (i : ℕ) < letterRank (x, false)
    · simp [key_cons_le_key, turn, hlt]
      omega
    · simp [key_cons_le_key, turn, hlt]
  have v₄ : keyLe (FreeGroup.of x * (genA i)⁻¹) (FreeGroup.of x) =
      if 4 * (i : ℕ) + 2 < letterRank (x, false) then 0 else 1 := by
    rw [keyLe_eq_of_keys kxa' kx]
    by_cases hlt : 4 * (i : ℕ) + 2 < letterRank (x, false) <;>
      simp [key_cons_le_key, turn, hlt] <;> omega
  have v₅ : keyLe (FreeGroup.of x) (FreeGroup.of x) = 1 := if_pos le_rfl
  ext h
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, apply_ite MonoidAlgebra.coeff, apply_ite DFunLike.coe, ite_apply,
    MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_unit, coeff_monomial]
  rcases eq_or_ne h 1 with rfl | h₁
  · rw [coeff_cut_eq_keyLe, one_mul, keyLe_one_left n₁, v₁]
    simp only [Ne.symm n₁, Ne.symm n₂, Ne.symm n₃, if_false, if_true, ite_self, sub_zero, add_zero]
  rcases eq_or_ne h (genA i)⁻¹ with rfl | h₂
  · rw [coeff_cut_eq_keyLe, inv_mul_cancel, keyLe_one_left n₁, v₂]
    simp only [n₂, Ne.symm n₄, Ne.symm n₅, if_false, if_true, ite_self, sub_zero, add_zero]
  rcases eq_or_ne h (FreeGroup.of x) with rfl | h₃
  · rw [coeff_cut_eq_keyLe, v₃, v₅]
    simp only [n₁, n₄, Ne.symm n₆, if_false, if_true, ite_self, sub_zero, add_zero]
    split_ifs <;> simp
  rcases eq_or_ne h (FreeGroup.of x * (genA i)⁻¹) with rfl | h₄
  · rw [coeff_cut_eq_keyLe, inv_mul_cancel_right, v₄, v₅]
    simp only [n₃, n₅, n₆, if_false, if_true, ite_self, sub_zero, zero_add]
    split_ifs <;> simp
  rw [coeff_cut_of_eq_zero i _ h₁ h₂ h₃ h₄]
  simp only [h₁, h₂, h₃, h₄, if_false, ite_self, sub_zero, add_zero]

/-- A loop does not meet the handles before it. -/
theorem cut_of_lt {i j : Fin g} (h : j < i) :
    cut i (genA j) = 0 ∧ cut i (genB j) = 0 := by
  have : (j : ℕ) < i := h
  constructor <;>
    rw [cut_of_ne i (by simp [h.ne]), if_neg (by simp [letterRank]; omega),
      if_neg (by simp [letterRank]; omega), if_neg (by simp [letterRank]; omega),
      if_neg (by simp [letterRank]; omega)] <;> simp

/-- The crossings of the partner `b i`. -/
theorem cut_genB_self (i : Fin g) :
    cut i (genB i) = 1 - single (genA i)⁻¹ 1 - single (genB i) 1 := by
  rw [cut_of_ne i (by simp)]
  rw [if_pos (by simp [letterRank]), if_pos (by simp [letterRank]),
    if_pos (by simp [letterRank]), if_neg (by simp [letterRank]), add_zero]

/-- A product of monomials. -/
theorem monomial_mul (u v : FreeGroup (Fin g ⊕ Fin g)) :
    single u (1 : ℤ) * single v 1 = single (u * v) 1 := by
  rw [single_mul_single, one_mul]

/-- Left translations of the cosets of a subgroup, as a monoid of endomorphisms of the free
abelian group on them. -/
def cosetAction (H : Subgroup (FreeGroup (Fin g ⊕ Fin g))) :
    FreeGroup (Fin g ⊕ Fin g) →* Module.End ℤ (FreeGroup (Fin g ⊕ Fin g) ⧸ H →₀ ℤ) where
  toFun h := Finsupp.lmapDomain ℤ ℤ (h • ·)
  map_one' := by
    rw [Module.End.one_eq_id, ← Finsupp.lmapDomain_id (M := ℤ) (R := ℤ)]
    congr 1
    funext q
    exact one_smul _ q
  map_mul' u v := by
    rw [Module.End.mul_eq_comp, ← Finsupp.lmapDomain_comp]
    congr 1
    funext q
    exact mul_smul u v q

end

end StableMappingClass.Boundaries
