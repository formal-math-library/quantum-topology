/-
Isomorphisms of bordered Seifert groups that keep the boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Group
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreOrder
import Canon.Lemmas.NormalSurfaces.SeifertClass.InvariantsUpToSign
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldFacts

/-!
# Marked isomorphisms of bordered Seifert groups

Let an isomorphism of two bordered Seifert groups send the fibre to its power `s` and every
boundary circle to a conjugate of a circle times a power of the fibre.  Filling all boundary
circles with the multiplicity `7` gives an isomorphism of closed Seifert groups, so the base, the
cones up to one sign `d` and the twists along the boundary are determined.

## Main results

* `LowDimensionalTopology.SeifertBordered.IsMarked.exists_filledEquiv`: the isomorphism of the fillings.
* `LowDimensionalTopology.SeifertBordered.IsMarked.exists_invariants`: the invariants.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass Finset

namespace LowDimensionalTopology.SeifertBordered

variable {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ}

/-- Conjugation acts on the fibre by the orientation character. -/
theorem conj_fibre_bordered (x : BorderedGroup ε g n α β) :
    x * fibre * x⁻¹ = fibre ^ ((sign x : ℤˣ) : ℤ) := by
  have hx : x ∈ Subgroup.closure
      (Set.range (PresentedGroup.of (rels := borderedRels ε g n α β))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_ | a, rfl⟩ := hx
    · rw [show sign (PresentedGroup.of none : BorderedGroup ε g n α β) = 1 from sign_fibre]
      simp [fibre]
    · have h1 : PresentedGroup.mk (borderedRels ε g n α β) (FreeGroup.of (some a) * fibreGen *
          (FreeGroup.of (some a))⁻¹ * fibreGen ^ (-(baseSign a : ℤ))) = 1 :=
        PresentedGroup.one_of_mem (Or.inl ⟨a, rfl⟩)
      rw [sign_of, ← mul_inv_eq_one, ← zpow_neg]
      simp only [map_mul, map_inv, map_zpow] at h1
      exact h1
  | one => simp
  | mul x y _ _ hx hy =>
    rw [show x * y * fibre * (x * y)⁻¹ = x * (y * fibre * y⁻¹) * x⁻¹ by group, hy, ← conj_zpow, hx,
      ← zpow_mul, map_mul, Units.val_mul]
  | inv x _ hx =>
    have key : x⁻¹ * (x * fibre * x⁻¹) * x⁻¹⁻¹ = fibre := by group
    rw [hx] at key
    rcases Int.units_eq_one_or (sign x) with e | e <;>
      simp only [map_inv, Int.units_inv_eq_self, e, Units.val_one, Units.val_neg, zpow_one,
        zpow_neg] at key ⊢
    · exact key
    · calc x⁻¹ * fibre * x⁻¹⁻¹ = (x⁻¹ * fibre⁻¹ * x⁻¹⁻¹)⁻¹ := by group
        _ = fibre⁻¹ := by rw [key]

/-- The boundary circles commute with the fibre. -/
theorem commute_periph_fibre (j : Fin n) :
    Commute (periph j : BorderedGroup ε g n α β) fibre := by
  have h := conj_fibre_bordered (periph j : BorderedGroup ε g n α β)
  rw [sign_periph, Units.val_one, zpow_one] at h
  exact mul_inv_eq_iff_eq_mul.1 h

/-- An isomorphism that sends the fibre to its power `s` and the boundary circle `j` to the
conjugate by `y j` of the circle `σ j` to the sign `a j` times the fibre to the power `k j`. -/
structure IsMarked (φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β')
    (σ : Fin n ≃ Fin n') (a : Fin n → ℤˣ) (k : Fin n → ℤ)
    (y : Fin n → BorderedGroup ε' g' n' α' β') (s : ℤˣ) : Prop where
  /-- The fibre goes to the fibre up to direction. -/
  map_fibre : φ fibre = fibre ^ (s : ℤ)
  /-- The boundary circles go to boundary circles with twists. -/
  map_periph : ∀ j, φ (periph j) = y j * (periph (σ j) ^ (a j : ℤ) * fibre ^ k j) * (y j)⁻¹

/-- The bordered fibration is neither that of the solid torus or of a thickened torus, nor one
of the twisted interval bundle over the Klein bottle. -/
structure IsLarge (ε : Bool) (g n : ℕ) {r : ℕ} (α : Fin r → ℕ) : Prop where
  /-- The boundary is not empty. -/
  bordered : 0 < n
  /-- The cones are singular. -/
  two_le : ∀ i, 2 ≤ α i
  /-- A non-orientable base has crosscaps. -/
  crosscap : ε = false → 0 < g
  /-- The base is no Moebius band without cones. -/
  projective : ε = false → g = 1 → 2 ≤ r + n
  /-- The base is no disc with at most one cone and no annulus without cones. -/
  sphere : ε = true → g = 0 → 3 ≤ r + n
  /-- The base is no disc with two cones of order two. -/
  notTwoTwo : ε = true → g = 0 → n = 1 → r = 2 → ∃ i, 3 ≤ α i

/-- The orders of the cones of the filling of a large bordered group. -/
theorem IsLarge.orderOf_cone (h : IsLarge ε g n α) {P : ℕ} (hP : 2 ≤ P) (i : Fin (r + n)) :
    orderOf (PresentedGroup.of (cone i) : OrbifoldGroup ε g (fillOrders α n P)) =
      fillOrders α n P i :=
  orderOf_orbifold_cone (two_le_fillOrders h.two_le hP)
    (fun e => Nat.pos_iff_ne_zero.1 (h.crosscap e)) h.sphere i

/-- The filling of a large bordered group has an infinite orbifold group. -/
theorem IsLarge.infinite_fill (h : IsLarge ε g n α) {P : ℕ} (hP : 7 ≤ P) :
    Infinite (OrbifoldGroup ε g (fillOrders α n P)) := by
  refine infinite_orbifoldGroup (two_le_fillOrders h.two_le (by omega))
    (fun e => Nat.pos_iff_ne_zero.1 (h.crosscap e)) h.projective fun he hg => ?_
  rcases (h.sphere he hg).lt_or_eq with h4 | h3
  · exact Or.inl h4
  refine Or.inr ⟨h3.symm, ?_⟩
  have hn := h.bordered
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · obtain rfl : n = 3 := by omega
    simp [fillOrders, Fin.append, Fin.addCases]
    nlinarith
  · obtain rfl : n = 2 := by omega
    have := h.two_le 0
    simp [fillOrders, Fin.append, Fin.addCases]
    nlinarith [Nat.mul_le_mul this hP, Nat.mul_le_mul hP hP]
  · obtain rfl : n = 1 := by omega
    obtain ⟨i, hi⟩ := h.notTwoTwo he hg rfl rfl
    have h0 := h.two_le 0
    have h1 := h.two_le 1
    simp [fillOrders, Fin.append, Fin.addCases]
    have key : α 0 + α 1 + 1 ≤ α 0 * α 1 := by
      fin_cases i <;> simp at hi <;> nlinarith
    have key' : 7 * α 0 + 7 * α 1 ≤ 6 * (α 0 * α 1) := by
      fin_cases i <;> simp at hi <;> nlinarith
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le key
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hP
    rw [ht] at key' ⊢
    nlinarith [Nat.zero_le (t * u)]

namespace IsMarked

variable {φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β'} {σ : Fin n ≃ Fin n'}
  {a : Fin n → ℤˣ} {k : Fin n → ℤ} {y : Fin n → BorderedGroup ε' g' n' α' β'} {s : ℤˣ}

/-- The twists that a marked isomorphism puts on the fillings of the target. -/
def twist (σ : Fin n ≃ Fin n') (a : Fin n → ℤˣ) (k : Fin n → ℤ) (P : ℕ) (j : Fin n') : ℤ :=
  (a (σ.symm j) : ℤ) * k (σ.symm j) * P

/-- A marked isomorphism sends a power of a boundary circle to a conjugate of the relator of
the filling, to a sign. -/
theorem map_periph_pow (h : IsMarked φ σ a k y s) (P : ℕ) (j : Fin n) :
    φ (periph j ^ P) = y j *
      (periph (σ j) ^ P * fibre ^ twist σ a k P (σ j)) ^ (a j : ℤ) * (y j)⁻¹ := by
  have hc : Commute (periph (σ j) : BorderedGroup ε' g' n' α' β') fibre :=
    commute_periph_fibre _
  have e : (a j : ℤ) * a j = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have e₁ : ((periph (σ j) : BorderedGroup ε' g' n' α' β') ^ (a j : ℤ)) ^ P =
      (periph (σ j) ^ P) ^ (a j : ℤ) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have e₂ : ((fibre : BorderedGroup ε' g' n' α' β') ^ k j) ^ P =
      (fibre ^ ((a j : ℤ) * k j * P)) ^ (a j : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul,
      show (a j : ℤ) * k j * P * a j = k j * P by linear_combination (k j * (P : ℤ)) * e]
  rw [map_pow, h.map_periph, conj_pow, (hc.zpow_zpow _ _).mul_pow,
    ((hc.pow_left P).zpow_right _).mul_zpow, twist, Equiv.symm_apply_apply, e₁, e₂]

/-- **The isomorphism of the fillings.** -/
theorem exists_filledEquiv (h : IsMarked φ σ a k y s) (P : ℕ) :
    ∃ Φ : SeifertGroup ε g (fillOrders α n P) (Fin.append β fun _ => 0) 0 ≃*
        SeifertGroup ε' g' (fillOrders α' n' P) (Fin.append β' (twist σ a k P)) 0,
      ∀ x, Φ (fill P (fun _ => 0) x) = fill P (twist σ a k P) (φ x) := by
  set p := fill (ε := ε) (g := g) (α := α) (β := β) (n := n) P (fun _ => 0) with hp
  set p' := fill (ε := ε') (g := g') (α := α') (β := β') P (twist σ a k P) with hp'
  obtain ⟨F, hF⟩ := exists_fill_factor (P := P) (B := fun _ : Fin n => (0 : ℤ))
    (p'.comp φ.toMonoidHom) fun j => by
      simp only [zpow_zero, mul_one, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        h.map_periph_pow, map_mul, map_zpow, map_inv]
      rw [← map_zpow, ← map_mul, hp', fill_periph_relator, one_zpow, mul_one, mul_inv_cancel]
  obtain ⟨G, hG⟩ := exists_fill_factor (P := P) (B := twist σ a k P)
    (p.comp φ.symm.toMonoidHom) fun j => by
      obtain ⟨j, rfl⟩ := σ.surjective j
      set R := (periph (σ j) : BorderedGroup ε' g' n' α' β') ^ P *
        fibre ^ twist σ a k P (σ j)
      have e : R ^ (a j : ℤ) = (y j)⁻¹ * φ (periph j ^ P) * y j := by
        rw [h.map_periph_pow]
        simp only [R]
        group
      have e1 : (p.comp φ.symm.toMonoidHom) (R ^ (a j : ℤ)) = 1 := by
        have h0 : p (periph j ^ P) = 1 := by
          simpa using fill_periph_relator (ε := ε) (g := g) (α := α) (β := β)
            (P := P) (B := fun _ : Fin n => (0 : ℤ)) j
        rw [e, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        simp only [map_mul, map_inv, MulEquiv.symm_apply_apply, h0, mul_one, inv_mul_cancel]
      rcases Int.units_eq_one_or (a j) with ha | ha <;> simpa [ha] using e1
  refine ⟨MonoidHom.toMulEquiv F G (PresentedGroup.ext fun x => ?_)
    (PresentedGroup.ext fun x => ?_), fun x => DFunLike.congr_fun hF x⟩
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply,
      ← fill_of (α := α) (β := β) (P := P) (B := fun _ : Fin n => (0 : ℤ)) x,
      show F (p (PresentedGroup.of x)) = p' (φ (PresentedGroup.of x)) from DFunLike.congr_fun hF _,
      show G (p' (φ (PresentedGroup.of x))) = p (φ.symm (φ (PresentedGroup.of x))) from
        DFunLike.congr_fun hG _, φ.symm_apply_apply]
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply,
      ← fill_of (α := α') (β := β') (P := P) (B := twist σ a k P) x,
      show G (p' (PresentedGroup.of x)) = p (φ.symm (PresentedGroup.of x)) from
        DFunLike.congr_fun hG _,
      show F (p (φ.symm (PresentedGroup.of x))) = p' (φ (φ.symm (PresentedGroup.of x))) from
        DFunLike.congr_fun hF _, φ.apply_symm_apply]

end IsMarked

/-- An isomorphism of Seifert groups that keeps the fibre up to direction descends to the
orbifold groups. -/
theorem exists_orbifoldEquiv {m m' : ℕ} {A : Fin m → ℕ} {A' : Fin m' → ℕ} {D : Fin m → ℤ}
    {D' : Fin m' → ℤ} {b b' : ℤ} (Φ : SeifertGroup ε g A D b ≃* SeifertGroup ε' g' A' D' b')
    (s : ℤˣ) (hs : Φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ)) :
    ∃ eQ : OrbifoldGroup ε g A ≃* OrbifoldGroup ε' g' A',
      ∀ x, eQ (toOrbifold ε g A D b x) = toOrbifold ε' g' A' D' b' (Φ x) := by
  set f := toOrbifold ε g A D b
  set f' := toOrbifold ε' g' A' D' b'
  have hsurj : Function.Surjective (f'.comp Φ.toMonoidHom) :=
    (toOrbifold_surjective (ε := ε')).comp Φ.surjective
  have hker : (f'.comp Φ.toMonoidHom).ker = f.ker := by
    have e : ∀ x, Φ x ∈ Subgroup.zpowers (PresentedGroup.of none : SeifertGroup ε' g' A' D' b') ↔
        x ∈ Subgroup.zpowers (PresentedGroup.of none : SeifertGroup ε g A D b) := fun x => by
      simp only [Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨(s : ℤ) * m, Φ.injective ?_⟩
        rw [map_zpow, hs, ← zpow_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
          Units.val_one, one_mul, hm]
      · rintro ⟨m, rfl⟩
        exact ⟨(s : ℤ) * m, by rw [map_zpow, hs, zpow_mul]⟩
    ext x
    rw [ker_toOrbifold, ← e, ← ker_toOrbifold, MonoidHom.mem_ker, MonoidHom.mem_ker]
    rfl
  refine ⟨(QuotientGroup.quotientKerEquivOfSurjective f toOrbifold_surjective).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ hsurj)), fun x => ?_⟩
  have hx : (QuotientGroup.quotientKerEquivOfSurjective f toOrbifold_surjective).symm (f x) =
      QuotientGroup.mk x := MulEquiv.symm_apply_eq _ |>.2 rfl
  simp only [MulEquiv.trans_apply, hx]
  rfl

variable {φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β'} {σ : Fin n ≃ Fin n'}
  {a : Fin n → ℤˣ} {k : Fin n → ℤ} {y : Fin n → BorderedGroup ε' g' n' α' β'} {s : ℤˣ}

/-- **Invariants of bordered Seifert groups.** A marked isomorphism of large bordered groups
keeps the base; with one sign `d` it fixes the directions on the boundary and the congruences of
the cones; and the Euler numbers differ by the twists. -/
theorem IsMarked.exists_invariants (h : IsMarked φ σ a k y s) (hL : IsLarge ε g n α)
    (hL' : IsLarge ε' g' n' α') :
    ε = ε' ∧ g = g' ∧ ∃ d : ℤˣ, (∀ j, a j * sign (y j) = d) ∧
      (∃ τ : Fin r ≃ Fin r', ∀ i, α' (τ i) = α i ∧
        (α i : ℤ) ∣ (d : ℤ) * β' (τ i) - (s : ℤ) * β i) ∧
      ((s : ℤ) : ℚ) * (∑ i, (β i : ℚ) / α i) = ((d : ℤ) : ℚ) * (∑ i, (β' i : ℚ) / α' i) +
        ∑ j, ((((sign (y j) : ℤˣ) : ℤ) * k j : ℤ) : ℚ) := by
  let A := fillOrders α n 7
  let A' := fillOrders α' n' 7
  let D := Fin.append β fun _ : Fin n => (0 : ℤ)
  let D' := Fin.append β' (IsMarked.twist σ a k 7)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : SeifertGroup ε g A D 0 ≃* SeifertGroup ε' g' A' D' 0,
      ∀ x, Φ (fill 7 (fun _ => 0) x) = fill 7 (IsMarked.twist σ a k 7) (φ x) :=
    h.exists_filledEquiv 7
  have := hL.infinite_fill (P := 7) le_rfl
  have := hL'.infinite_fill (P := 7) le_rfl
  have h7 : (2 : ℕ) ≤ 7 := by omega
  have hA := two_le_fillOrders (n := n) hL.two_le h7
  have hA' := two_le_fillOrders (n := n') hL'.two_le h7
  have hT := isConeTorsion_orbifoldGroup hA (hL.orderOf_cone h7)
  have hT' := isConeTorsion_orbifoldGroup hA' (hL'.orderOf_cone h7)
  have hh : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε g A D 0) :=
    not_isOfFinOrder_fibre (fun i => ne_of_gt (zero_lt_two.trans_le (hA i))) (hL.orderOf_cone h7)
  have hh' : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε' g' A' D' 0) :=
    not_isOfFinOrder_fibre (fun i => ne_of_gt (zero_lt_two.trans_le (hA' i))) (hL'.orderOf_cone h7)
  have hs : Φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ) := by
    rw [← fill_fibre (ε := ε) (g := g) (n := n) (α := α) (β := β) (P := 7)
      (B := fun _ => (0 : ℤ)), hΦ, h.map_fibre, map_zpow, fill_fibre]
  obtain ⟨eQ, heQ⟩ := exists_orbifoldEquiv Φ s hs
  obtain ⟨e, he⟩ := exists_isBaseGroup hL.crosscap hT
  obtain ⟨e', he'⟩ := exists_isBaseGroup hL'.crosscap hT'
  obtain ⟨hε, hg⟩ := he.eq_of_mulEquiv he' eQ
  refine ⟨hε, hg, ?_⟩
  obtain ⟨χ₁, hχ₁, he₀⟩ :=
    exists_isEquivariant_orbifold (α := A) (fun i => ne_of_gt (zero_lt_two.trans_le (hA i)))
      hT.orderOf_eq
  obtain ⟨τ, z, m, z', m', hτα, hτ, hτ'⟩ := hT.exists_coneEquiv hT' eQ
  -- the boundary circles
  let Y : Fin n → OrbifoldGroup ε' g' A' := fun j =>
    toOrbifold ε' g' A' D' 0 (fill 7 (IsMarked.twist σ a k 7) (y j))
  have hY : ∀ j, eQ (PresentedGroup.of (cone (Fin.natAdd r j))) =
      Y j * PresentedGroup.of (cone (Fin.natAdd r' (σ j))) ^ (a j : ℤ) * (Y j)⁻¹ := fun j => by
    have h1 : toOrbifold ε g A D 0 (fill 7 (fun _ => 0) (periph j)) =
        PresentedGroup.of (cone (Fin.natAdd r j)) := by
      rw [periph, fill_of]
      exact PresentedGroup.toGroup.of _
    have h2 : toOrbifold ε' g' A' D' 0 (fill 7 (IsMarked.twist σ a k 7) (periph (σ j))) =
        PresentedGroup.of (cone (Fin.natAdd r' (σ j))) := by
      rw [periph, fill_of]
      exact PresentedGroup.toGroup.of _
    have h3 : toOrbifold ε' g' A' D' 0 (PresentedGroup.of none) = 1 := PresentedGroup.toGroup.of _
    rw [← h1, heQ, hΦ, h.map_periph]
    simp only [map_mul, map_zpow, map_inv, fill_fibre, h2, h3, one_zpow, mul_one, Y]
  have hne : ∀ j, (PresentedGroup.of (cone (Fin.natAdd r' (σ j))) : OrbifoldGroup ε' g' A') ^
      (a j : ℤ) ≠ 1 := fun j hj => by
    apply hT'.ne_one (Fin.natAdd r' (σ j))
    rcases Int.units_eq_one_or (a j) with ha | ha <;> simpa [ha] using hj
  have hτn : ∀ j, τ (Fin.natAdd r j) = Fin.natAdd r' (σ j) := fun j => by
    refine hT'.eq_of_conj _ _ ((Y j)⁻¹ * z (Fin.natAdd r j)) (m (Fin.natAdd r j)) (a j) ?_ (hne j)
    have := (hτ (Fin.natAdd r j)).symm.trans (hY j)
    calc (Y j)⁻¹ * z (Fin.natAdd r j) * _ * ((Y j)⁻¹ * z (Fin.natAdd r j))⁻¹
        = (Y j)⁻¹ * (z (Fin.natAdd r j) *
          PresentedGroup.of (cone (τ (Fin.natAdd r j))) ^ m (Fin.natAdd r j) *
            (z (Fin.natAdd r j))⁻¹) * Y j := by group
      _ = _ := by rw [this]; group
  let z₂ : Fin (r + n) → OrbifoldGroup ε' g' A' :=
    Fin.addCases (fun i => z (Fin.castAdd n i)) Y
  let m₂ : Fin (r + n) → ℤ := Fin.addCases (fun i => m (Fin.castAdd n i)) fun j => (a j : ℤ)
  have hτ₂ : ∀ i, eQ (PresentedGroup.of (cone i)) =
      z₂ i * PresentedGroup.of (cone (τ i)) ^ m₂ i * (z₂ i)⁻¹ := fun i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa [z₂, m₂] using hτ (Fin.castAdd n i)
    · simpa [z₂, m₂, hτn] using hY j
  have hsign := orbifoldSign_baseEquiv heQ hs hh'
  obtain ⟨Φ₀, U, hΦ₀, hU, hΦ₀c⟩ := exists_coneLift eQ.toMonoidHom τ z₂ m₂ hτ₂
  obtain ⟨Ψ, U', hΨ, -, hΨc⟩ := exists_coneLift eQ.symm.toMonoidHom τ.symm z' m' hτ'
  simp only [MulEquiv.coe_toMonoidHom] at hΦ₀ hΨ
  have hD := isConeData_relators (r := r + n) (α := A) ε g fun i => (zero_lt_two).trans_le (hA i)
  have hD' := isConeData_relators (r := r' + n') (α := A') ε' g' fun i =>
    (zero_lt_two).trans_le (hA' i)
  obtain ⟨d₀, hd₀, hmod, heul⟩ := hD.exists_sign hD' τ hτα Φ₀ Ψ
    (fun u => by rw [← orbifoldSign_mk (α := A'), hΦ₀, hsign, orbifoldSign_mk])
    (fun u => by rw [← orbifoldSign_mk (α := A), hΨ, ← hsign, eQ.apply_symm_apply, orbifoldSign_mk])
    (fun u hu => by rw [mem_relators_iff, hΦ₀, mem_relators_iff.1 hu, map_one])
    (fun u hu => by rw [mem_relators_iff, hΨ, mem_relators_iff.1 hu, map_one])
    (fun u => by rw [mem_relators_iff, map_mul, hΨ, hΦ₀, eQ.symm_apply_apply, map_inv,
      mul_inv_cancel])
    U m₂ hΦ₀c U' m' hΨc ⟨χ₁, hχ₁, by rw [he₀]; exact one_ne_zero⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℤˣ, (d : ℤ) = d₀ := by
    rcases hd₀ with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
  have hmod' : ∀ i, (A i : ℤ) ∣ ((orbifoldSign ε' g' A' (z₂ i) : ℤˣ) : ℤ) * m₂ i - d :=
    fun i => by
    have := hmod i
    rwa [← orbifoldSign_mk (α := A'), hU] at this
  have had : ∀ j, a j * sign (y j) = d := fun j => by
    have hj := hmod' (Fin.natAdd r j)
    simp only [z₂, m₂, Fin.addCases_right, A, fillOrders, Fin.append_right, Y] at hj
    replace hj : (7 : ℤ) ∣ ((sign (y j) : ℤˣ) : ℤ) * (a j : ℤ) - (d : ℤ) := by
      rw [← orbifoldSign_fill (P := 7) (B := IsMarked.twist σ a k 7) (y j)]
      exact_mod_cast hj
    rcases Int.units_eq_one_or (a j) with h1 | h1 <;>
      rcases Int.units_eq_one_or (sign (y j)) with h2 | h2 <;>
      rcases Int.units_eq_one_or d with h3 | h3 <;> simp_all
  refine ⟨d, had, ?_, ?_⟩
  · -- the cones
    have hc : ∀ i, ∃ i', τ (Fin.castAdd n i) = Fin.castAdd n' i' := fun i => by
      induction hi : τ (Fin.castAdd n i) using Fin.addCases with
      | left i' => exact ⟨i', rfl⟩
      | right j =>
        exfalso
        have := τ.injective (hi.trans (by rw [hτn, σ.apply_symm_apply] :
          Fin.natAdd r' j = τ (Fin.natAdd r (σ.symm j))))
        have := congrArg Fin.val this
        simp at this
        omega
    choose t ht using hc
    have tinj : Function.Injective t := fun i i' e => Fin.castAdd_injective r n
      (τ.injective (by rw [ht, ht, e]))
    have tsurj : Function.Surjective t := fun i' => by
      induction hi : τ.symm (Fin.castAdd n' i') using Fin.addCases with
      | left i => exact ⟨i, Fin.castAdd_injective r' n' (by rw [← ht, ← hi, τ.apply_symm_apply])⟩
      | right j =>
        exfalso
        have := congrArg Fin.val
          ((τ.symm_apply_eq.1 hi).trans (hτn j))
        simp at this
        omega
    refine ⟨Equiv.ofBijective t ⟨tinj, tsurj⟩, fun i => ?_⟩
    have hα := hτα (Fin.castAdd n i)
    rw [ht] at hα
    simp only [fillOrders, Fin.append_left] at hα
    refine ⟨hα, ?_⟩
    have hi := hτ (Fin.castAdd n i)
    obtain ⟨q₁, hq₁⟩ := dvd_sub_of_conj heQ hs hh' (Fin.castAdd n i) (Fin.castAdd n' (t i))
      (by simp [A, A', fillOrders, hα]) _ _ (ht i ▸ hi)
    have hm := hmod' (Fin.castAdd n i)
    simp only [z₂, m₂, Fin.addCases_left] at hm
    obtain ⟨q₂, hq₂⟩ := hm
    simp only [A, fillOrders, D, D', Fin.append_left] at hq₁ hq₂
    refine ⟨q₁ - β' (t i) * q₂, ?_⟩
    show (d : ℤ) * β' (t i) - _ = _
    linear_combination hq₁ - β' (t i) * hq₂
  · -- the Euler numbers
    obtain ⟨χ', hχ', hval', he₁⟩ := exists_isEquivariant_fibre hh'
    have h1 := heul χ' hχ'
    rw [eulerNumber_fibre_comp (fun i => (zero_lt_two).trans_le (hA i)) heQ hs hh hh' hΦ₀ hval',
      he₁, Fin.sum_univ_add, Fin.sum_univ_add] at h1
    simp only [A', D, D', fillOrders, Fin.append_left, Fin.append_right, Int.cast_zero,
      zero_div, sum_const_zero, add_zero, zero_add] at h1
    rw [h1, mul_add]
    congr 1
    rw [← σ.sum_comp, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [IsMarked.twist, Equiv.symm_apply_apply]
    push_cast
    rw [mul_div_cancel_right₀ _ (by norm_num : (7 : ℚ) ≠ 0)]
    have e := congrArg (fun u : ℤˣ => ((u : ℤ) : ℚ)) (had j)
    simp only [Units.val_mul, Int.cast_mul] at e
    have e2 : (((a j : ℤˣ) : ℤ) : ℚ) * ((a j : ℤ) : ℚ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      norm_num
    linear_combination (-(k j : ℚ) * ((a j : ℤ) : ℚ)) * e +
      (((sign (y j) : ℤˣ) : ℤ) : ℚ) * (k j : ℚ) * e2

end LowDimensionalTopology.SeifertBordered
