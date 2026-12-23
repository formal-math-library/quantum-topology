/-
The flat Seifert groups over bases with lattices.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Descent

/-!
# Flat groups over bases with lattices

The flat group over the torus is commutative and the others are not; the one over the projective
plane with two cones has no homomorphism to the integers but the trivial one, and those over the
pillow and the Klein bottle are isomorphic.

## Main results

* `LowDimensionalTopology.ClosedFibred.IsFlat.euler_eq_zero`: the Euler number vanishes.
* `LowDimensionalTopology.ClosedFibred.exists_noncommuting`: when the group is not commutative.
* `LowDimensionalTopology.ClosedFibred.hom_eq_one_projective`, `exists_hom_pillow`, `exists_hom_klein`.
* `LowDimensionalTopology.ClosedFibred.nonempty_equiv_klein_pillow`: the isomorphism.
-/

open NormalSurfaces.SeifertClass Finset

namespace LowDimensionalTopology.ClosedFibred

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- **A flat group over a lattice base has Euler number zero.** -/
theorem IsFlat.euler_eq_zero (h : IsAdmissible ε g α β) (hF : IsFlat ε g α β b) :
    (b : ℚ) + ∑ i, (β i : ℚ) / α i = 0 := by
  obtain ⟨⟨h2, hshape⟩, A, B, L⟩ := hF
  have h1 : ∀ i, β i = 1 := fun i => by
    have := h.range i
    have := h2 i
    omega
  have key : ∀ A' B' N, IsFibreLattice (toOrbifold ε g α β b) (PresentedGroup.of none) A' B' N →
      N = 0 := fun A' B' N L' => by
    by_contra hN
    exact (L'.isEmpty_mulEquiv_flat h.not_isOfFinOrder hN L toOrbifold_surjective
      ker_toOrbifold).false (MulEquiv.refl _)
  rcases hshape with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨A', B', L'⟩ := exists_fibreLattice_torus (α := α) (β := β) b
    simp [key _ _ _ L']
  · obtain ⟨A', B', L'⟩ := exists_fibreLattice_klein (α := α) (β := β) b
    have := key _ _ _ L'
    simp [show b = 0 by omega]
  · obtain ⟨A', B', L'⟩ := exists_fibreLattice_pillow (α := α) b h2 h1
    have := key _ _ _ L'
    simp [show b = -2 by omega, h1, h2]
    norm_num
  · obtain ⟨A', B', L'⟩ := exists_fibreLattice_projective (α := α) b h2 h1
    have := key _ _ _ L'
    simp [show b = -1 by omega, h1, h2]

/-- **Only over an orientable base with a handle may the group be commutative.** -/
theorem exists_noncommuting (h : IsAdmissible ε g α β) (hs : ε = false ∨ g = 0) :
    ∃ x y : SeifertGroup ε g α β b, x * y ≠ y * x := by
  by_contra! hcomm
  obtain rfl | rfl := hs
  · have hg := h.crosscap rfl
    have h1 := (isSeifertFamily_of (ε := false) (g := g) (α := α) (β := β) (b := b)).conj
      (Sum.inr (⟨0, by omega⟩, ()))
    rw [hcomm, inv_mul_cancel_left] at h1
    simp only [baseSign, cond_false, Units.val_neg, Units.val_one, zpow_neg, zpow_one] at h1
    refine h.not_isOfFinOrder (b := b) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩)
    rw [pow_two]
    exact eq_inv_iff_mul_eq_one.1 h1
  obtain ⟨q, hq⟩ := h.exists_not_isOfFinOrder
  refine hq ?_
  clear hq
  have hc : ∀ u v : OrbifoldGroup ε 0 α, Commute u v := fun u v => by
    obtain ⟨x, rfl⟩ := toOrbifold_surjective (β := β) (b := b) u
    obtain ⟨y, rfl⟩ := toOrbifold_surjective (β := β) (b := b) v
    have e := congrArg (toOrbifold ε 0 α β b) (hcomm x y)
    rw [map_mul, map_mul] at e
    exact e
  have hmem : q ∈ Subgroup.closure
      (Set.range (PresentedGroup.of (rels := orbifoldRels ε 0 α))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i | ⟨j, -⟩, rfl⟩ := hx
    · exact isOfFinOrder_cone h.two_le i
    · exact j.elim0
  | one => exact IsOfFinOrder.one
  | mul x y _ _ hx hy => exact (hc x y).isOfFinOrder_mul hx hy
  | inv x _ hx => exact hx.inv

/-- **Over the projective plane with two cones and `b = -1` every homomorphism to the integers is
trivial.** -/
theorem hom_eq_one_projective {α : Fin 2 → ℕ} {β : Fin 2 → ℤ} (h2 : ∀ i, α i = 2)
    (h1 : ∀ i, β i = 1) (f : SeifertGroup false 1 α β (-1) →* Multiplicative ℤ)
    (x : SeifertGroup false 1 α β (-1)) : f x = 1 := by
  have F := isSeifertFamily_of (ε := false) (g := 1) (α := α) (β := β) (b := -1)
  have hh : f (PresentedGroup.of none) = 1 := by
    have e := congrArg (fun z => Multiplicative.toAdd (f z)) (F.conj (Sum.inr (0, ())))
    simp [baseSign] at e
    exact Multiplicative.toAdd.injective (by simp only [toAdd_one]; omega)
  have hc : ∀ i, f (PresentedGroup.of (some (cone i))) = 1 := fun i => by
    have e := congrArg (fun z => Multiplicative.toAdd (f z)) (F.powers i)
    simpa [h2, h1, hh] using e
  have ha : f (PresentedGroup.of (some (Sum.inr (0, ())))) = 1 := by
    have e := congrArg (fun z => Multiplicative.toAdd (f z)) F.base
    simpa [surfaceWord, List.finRange_succ, List.ofFn_succ, pow_two, hh, hc] using e
  have : f = 1 := PresentedGroup.ext fun a => by
    rcases a with _ | i | ⟨j, ⟨⟩⟩
    · exact hh
    · exact hc i
    · rw [Subsingleton.elim j 0]
      exact ha
  rw [this, MonoidHom.one_apply]

/-- The flat group over the Klein bottle maps onto the integers. -/
theorem exists_hom_klein {α : Fin 0 → ℕ} {β : Fin 0 → ℤ} :
    ∃ (f : SeifertGroup false 2 α β 0 →* Multiplicative ℤ) (x : SeifertGroup false 2 α β 0),
      f x ≠ 1 := by
  let v : Option (Gen false 2 0) → Multiplicative ℤ := fun a => match a with
    | some (Sum.inr (j, _)) => Multiplicative.ofAdd (if j = 0 then 1 else -1)
    | _ => 1
  have hv : IsSeifertFamily α β 0 v := by
    refine ⟨fun a => ?_, ?_, fun i => i.elim0⟩
    · rcases a with i | p
      · exact i.elim0
      · simp [v]
    · simp [surfaceWord, List.finRange_succ, v, pow_two, Function.comp_def]
  refine ⟨hv.hom, PresentedGroup.of (some (Sum.inr (0, ()))), ?_⟩
  rw [hv.hom_of]
  simp [v]

/-- The flat group over the pillow maps to the integers. -/
theorem exists_hom_pillow {α : Fin 4 → ℕ} {β : Fin 4 → ℤ} (h2 : ∀ i, α i = 2)
    (h1 : ∀ i, β i = 1) :
    ∃ (f : SeifertGroup true 0 α β (-2) →* Multiplicative ℤ) (x : SeifertGroup true 0 α β (-2)),
      f x ≠ 1 := by
  let v : Option (Gen true 0 4) → Multiplicative ℤ := fun a => match a with
    | none => Multiplicative.ofAdd 2
    | some (Sum.inl _) => Multiplicative.ofAdd (-1)
    | some (Sum.inr (j, _)) => j.elim0
  have hv : IsSeifertFamily α β (-2) v := by
    refine ⟨fun a => ?_, ?_, fun i => ?_⟩
    · rcases a with i | ⟨j, -⟩
      · simp [v, baseSign]
      · exact j.elim0
    · simp [surfaceWord, List.ofFn_succ, v]
      decide
    · simp [h1, h2, v]
      decide
  refine ⟨hv.hom, PresentedGroup.of none, ?_⟩
  rw [hv.hom_of]
  simp [v]

/-- **The flat groups over the Klein bottle and the pillow are isomorphic.** -/
theorem nonempty_equiv_klein_pillow {α : Fin 0 → ℕ} {β : Fin 0 → ℤ} {α' : Fin 4 → ℕ}
    {β' : Fin 4 → ℤ} (h2 : ∀ i, α' i = 2) (h1 : ∀ i, β' i = 1) :
    Nonempty (SeifertGroup false 2 α β 0 ≃* SeifertGroup true 0 α' β' (-2)) := by
  let a : Fin 2 → SeifertGroup false 2 α β 0 := fun j => PresentedGroup.of (some (Sum.inr (j, ())))
  let k : SeifertGroup false 2 α β 0 := PresentedGroup.of none
  let c : Fin 4 → SeifertGroup true 0 α' β' (-2) := fun i => PresentedGroup.of (some (cone i))
  let h : SeifertGroup true 0 α' β' (-2) := PresentedGroup.of none
  have F := isSeifertFamily_of (ε := false) (g := 2) (α := α) (β := β) (b := 0)
  have F' := isSeifertFamily_of (ε := true) (g := 0) (α := α') (β := β') (b := -2)
  have hk : ∀ j, a j * k * (a j)⁻¹ = k⁻¹ := fun j => by
    simpa [baseSign] using F.conj (Sum.inr (j, ()))
  have hk' : ∀ j, a j * k⁻¹ * (a j)⁻¹ = k := fun j => by
    rw [← conj_inv, hk, inv_inv]
  have hka : ∀ j, k * a j * k = a j := fun j => by
    have := hk' j
    rw [mul_inv_eq_iff_eq_mul] at this
    rw [← this, inv_mul_cancel_right]
  have hsq : a 0 * a 0 * (a 1 * a 1) = 1 := by
    simpa [surfaceWord, List.finRange_succ, pow_two, a] using F.base
  have hc : ∀ i, Commute (c i) h := fun i => commute_cone_fibre i
  have hcc : ∀ i, c i * c i = h⁻¹ := fun i => by
    have := F'.powers i
    rw [h2, h1, pow_two, zpow_one, mul_eq_one_iff_eq_inv] at this
    exact this
  have hci : ∀ i, (c i)⁻¹ = c i * h := fun i => by
    rw [inv_eq_iff_mul_eq_one, ← mul_assoc, hcc, inv_mul_cancel]
  have hprod : c 0 * c 1 * c 2 * c 3 = h ^ (-2 : ℤ) := by
    simpa [surfaceWord, List.ofFn_succ, mul_assoc] using F'.base
  have hsix : c 0 * c 1 * c 2 * (c 0 * c 1 * c 2) = h ^ (-3 : ℤ) := by
    have e := hcc 3
    have h₁₂₃ : Commute (c 0 * c 1 * c 2) h := ((hc 0).mul_left (hc 1)).mul_left (hc 2)
    rw [eq_inv_mul_iff_mul_eq.2 hprod,
      show ∀ x y : SeifertGroup true 0 α' β' (-2), x⁻¹ * y * (x⁻¹ * y) = x⁻¹ * (y * x⁻¹) * y from
        fun x y => by group, ← ((h₁₂₃.zpow_right (-2)).inv_left).eq] at e
    have e' : (c 0 * c 1 * c 2)⁻¹ * (c 0 * c 1 * c 2)⁻¹ =
        h⁻¹ * h ^ (2 : ℤ) * h ^ (2 : ℤ) := by
      rw [← e]
      group
    rw [← mul_inv_rev] at e'
    rw [← inv_inv (c 0 * c 1 * c 2 * (c 0 * c 1 * c 2)), e']
    group
  -- the Klein generators in the pillow
  let f : Option (Gen false 2 0) → SeifertGroup true 0 α' β' (-2) := fun x => match x with
    | none => c 1 * (c 2)⁻¹
    | some (Sum.inl i) => i.elim0
    | some (Sum.inr (j, _)) => if j = 0 then c 0 else (c 1)⁻¹
  have hf : IsSeifertFamily α β 0 f := by
    refine ⟨fun x => ?_, ?_, fun i => i.elim0⟩
    · rcases x with i | ⟨j, ⟨⟩⟩
      · exact i.elim0
      fin_cases j
      · show c 0 * (c 1 * (c 2)⁻¹) * (c 0)⁻¹ = (c 1 * (c 2)⁻¹) ^ (((-1 : ℤˣ)) : ℤ)
        rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one, ← mul_eq_one_iff_eq_inv]
        have e : c 0 * (c 1 * (c 2)⁻¹) * (c 0)⁻¹ * (c 1 * (c 2)⁻¹) =
            c 0 * c 1 * c 2 * (c 0 * c 1 * c 2) * (h * h * h) := by
          rw [hci 2, hci 0]
          simp only [mul_assoc]
          simp only [← mul_assoc, fun i => (hc i).symm.eq]
          have e₀ : ∀ i x, x * h * c i = x * c i * h := fun i x => by
            rw [mul_assoc, ← (hc i).eq, ← mul_assoc]
          simp only [e₀]
        rw [e, hsix]
        group
      · show (c 1)⁻¹ * (c 1 * (c 2)⁻¹) * (c 1)⁻¹⁻¹ = (c 1 * (c 2)⁻¹) ^ (((-1 : ℤˣ)) : ℤ)
        rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one, inv_inv, inv_mul_cancel_left,
          mul_inv_rev, inv_inv]
        have e₁ : (c 1)⁻¹ = c 1 * h := hci 1
        rw [hci 2, e₁, mul_assoc (c 2), ← (hc 1).eq]
    · simp [surfaceWord, List.finRange_succ, f, pow_two, Function.comp_def]
      rw [hcc 0, ← mul_inv_rev, hcc 1, inv_inv, inv_mul_cancel]
  -- the pillow generators in the Klein bottle
  let w : Fin 4 → SeifertGroup false 2 α β 0 :=
    ![a 0, (a 1)⁻¹, k⁻¹ * (a 1)⁻¹, (a 0 * (a 1)⁻¹ * (k⁻¹ * (a 1)⁻¹))⁻¹ * (a 0 * a 0 * (a 0 * a 0))]
  let u : Option (Gen true 0 4) → SeifertGroup false 2 α β 0 := fun x => match x with
    | none => (a 0 * a 0)⁻¹
    | some (Sum.inl i) => w i
    | some (Sum.inr (j, _)) => j.elim0
  have hA : a 1 * a 1 = (a 0 * a 0)⁻¹ := eq_inv_of_mul_eq_one_right hsq
  have hA1 : Commute (a 1) (a 0 * a 0) := by
    have : Commute (a 1) (a 1 * a 1) := (Commute.refl (a 1)).mul_right (Commute.refl (a 1))
    rw [hA] at this
    simpa using this.inv_right
  have hA0 : Commute (a 0) (a 0 * a 0) := (Commute.refl _).mul_right (Commute.refl _)
  have hkA : Commute k (a 0 * a 0) := by
    rw [commute_iff_eq]
    calc k * (a 0 * a 0) = k * a 0 * k * k⁻¹ * a 0 := by group
      _ = a 0 * (k⁻¹ * a 0) := by rw [hka, mul_assoc]
      _ = a 0 * (a 0 * k) := by
        rw [show k⁻¹ * a 0 = a 0 * k by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc]; exact (hka 0).symm]
      _ = a 0 * a 0 * k := (mul_assoc _ _ _).symm
  have hw : ∀ i, Commute (w i) (a 0 * a 0) := fun i => by
    fin_cases i
    · exact hA0
    · exact hA1.inv_left
    · exact hkA.inv_left.mul_left hA1.inv_left
    · exact ((hA0.mul_left hA1.inv_left).mul_left
        (hkA.inv_left.mul_left hA1.inv_left)).inv_left.mul_left
        ((Commute.refl _).mul_left (Commute.refl _))
  have hw3 : a 0 * (a 1)⁻¹ * (k⁻¹ * (a 1)⁻¹) = a 0 * k * (a 0 * a 0) := by
    have e : (a 1)⁻¹ * k⁻¹ = k * (a 1)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul]
      rw [show k⁻¹ * a 1 * k⁻¹ = (k * (a 1)⁻¹ * k)⁻¹ by group]
      have := hka 1
      rw [show k * (a 1)⁻¹ * k = (k⁻¹ * a 1 * k⁻¹)⁻¹ by group, inv_inv]
      conv_lhs => rw [← this]
      group
    rw [show a 0 * (a 1)⁻¹ * (k⁻¹ * (a 1)⁻¹) = a 0 * ((a 1)⁻¹ * k⁻¹) * (a 1)⁻¹ by group, e,
      show a 0 * (k * (a 1)⁻¹) * (a 1)⁻¹ = a 0 * k * (a 1 * a 1)⁻¹ by group, hA, inv_inv]
  have hu : IsSeifertFamily α' β' (-2) u := by
    refine ⟨fun x => ?_, ?_, fun i => ?_⟩
    · rcases x with i | ⟨j, -⟩
      · simp only [u, baseSign, Units.val_one, zpow_one]
        exact mul_inv_eq_of_eq_mul (hw i).inv_right.eq
      · exact j.elim0
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        surfaceWord, List.finRange_zero, List.map_nil, map_one, u]
      show a 0 * ((a 1)⁻¹ * (k⁻¹ * (a 1)⁻¹ *
        ((a 0 * (a 1)⁻¹ * (k⁻¹ * (a 1)⁻¹))⁻¹ * (a 0 * a 0 * (a 0 * a 0))))) =
          (a 0 * a 0)⁻¹ ^ (-2 : ℤ)
      group
      simp [pow_succ, mul_assoc]
    · show w i ^ α' i * ((a 0 * a 0)⁻¹) ^ β' i = 1
      rw [h2, h1, zpow_one, pow_two, mul_inv_eq_one]
      fin_cases i
      · rfl
      · show (a 1)⁻¹ * (a 1)⁻¹ = _
        rw [← mul_inv_rev, hA, inv_inv]
      · show k⁻¹ * (a 1)⁻¹ * (k⁻¹ * (a 1)⁻¹) = _
        rw [← mul_inv_rev, ← mul_inv_rev, show a 1 * k * (a 1 * k) = a 1 * (k * a 1 * k) by group,
          hka, hA, inv_inv]
      · show (a 0 * (a 1)⁻¹ * (k⁻¹ * (a 1)⁻¹))⁻¹ * (a 0 * a 0 * (a 0 * a 0)) *
          ((a 0 * (a 1)⁻¹ * (k⁻¹ * (a 1)⁻¹))⁻¹ * (a 0 * a 0 * (a 0 * a 0))) = a 0 * a 0
        rw [hw3]
        set A := a 0 * a 0 with hAdef
        have hX : a 0 * k * (a 0 * k) = A := by
          rw [show a 0 * k * (a 0 * k) = a 0 * (k * a 0 * k) by group, hka]
        have hXA : Commute (a 0 * k) A := hA0.mul_left hkA
        have hAA : Commute A A := Commute.refl A
        rw [← pow_two, (((hXA.mul_left hAA).mul_right (hXA.mul_left hAA)).inv_left).mul_pow,
          inv_pow, (hXA).mul_pow, pow_two (a 0 * k), hX]
        group
        rw [zpow_two]
        group
  refine (exists_seifertEquiv hf hu (fun x => ?_) fun x => ?_).elim fun φ _ => ⟨φ⟩
  · rcases x with _ | (i | ⟨j, ⟨⟩⟩)
    · show hu.hom (c 1 * (c 2)⁻¹) = k
      rw [map_mul, map_inv, hu.hom_of, hu.hom_of]
      show (a 1)⁻¹ * (k⁻¹ * (a 1)⁻¹)⁻¹ = k
      group
    · exact i.elim0
    · fin_cases j
      · exact hu.hom_of _
      · show hu.hom (c 1)⁻¹ = a 1
        rw [map_inv, hu.hom_of]
        exact inv_inv (a 1)
  · have hfa : hf.hom (a 0) = c 0 ∧ hf.hom (a 1) = (c 1)⁻¹ ∧ hf.hom k = c 1 * (c 2)⁻¹ :=
      ⟨hf.hom_of _, hf.hom_of _, hf.hom_of _⟩
    rcases x with _ | (i | ⟨j, -⟩)
    · show hf.hom (a 0 * a 0)⁻¹ = h
      rw [map_inv, map_mul, hfa.1, hcc, inv_inv]
    · show hf.hom (w i) = c i
      fin_cases i
      · exact hfa.1
      · show hf.hom (a 1)⁻¹ = c 1
        rw [map_inv, hfa.2.1, inv_inv]
      · show hf.hom (k⁻¹ * (a 1)⁻¹) = c 2
        rw [map_mul, map_inv, map_inv, hfa.2.1, hfa.2.2]
        group
      · show hf.hom ((a 0 * (a 1)⁻¹ * (k⁻¹ * (a 1)⁻¹))⁻¹ * (a 0 * a 0 * (a 0 * a 0))) = c 3
        simp only [map_mul, map_inv, hfa.1, hfa.2.1, hfa.2.2]
        rw [eq_inv_mul_iff_mul_eq.2 hprod, hcc 0]
        group
    · exact j.elim0

end LowDimensionalTopology.ClosedFibred
