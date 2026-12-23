/-
Surfaces with boundary cut into quadrilaterals: points of low valence.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent

/-!
# Light points of quadrilateral surfaces

On a surface with boundary cut into quadrilaterals a point whose flags number `d`, of which `e` lie
in the boundary, has the weight `8 - d - 2 * e`, and the weights add up to eight times the Euler
characteristic.  So on a disc some point outside a set of at most three points of the boundary has
positive weight.  And if a weighting of the flags has sum less than four times the Euler
characteristic, this holds on one component too.

## Main results

* `LowDimensionalTopology.Movie.exists_light_of_quads`.
* `LowDimensionalTopology.Movie.exists_component_lt`.
-/

open Finset Equiv StateCircles FlagSurface NormalSurfaces.Knottedness NormalSurfaces.FlagMove

namespace LowDimensionalTopology.Movie

variable {Φ : Type*} [Fintype Φ] {r₀ r₁ r₂ : Perm Φ}

/-- On a surface cut into polygons with eight flags, eight Euler characteristics and the flags,
those of the boundary twice, make eight times the points. -/
theorem eight_mul_eulerChar_add (h : IsBorderedSurface r₀ r₁ r₂)
    (hq : ∀ φ, Nat.card {ψ // circleSetoid r₀ r₁ φ ψ} = 8) :
    8 * FlagSurface.eulerChar r₀ r₁ r₂ + Nat.card Φ + 2 * Nat.card {x // r₂ x = x} =
      8 * numCircles r₁ r₂ := by
  classical
  have hF : Nat.card Φ = 8 * numCircles r₀ r₁ := by
    have hfib : ∀ q : Quotient (circleSetoid r₀ r₁),
        (univ.filter fun φ => Quotient.mk (circleSetoid r₀ r₁) φ = q).card = 8 := by
      intro q
      induction q using Quotient.inductionOn with
      | _ φ =>
        rw [← hq φ, Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1
        ext ψ
        simp only [mem_filter, mem_univ, true_and, Quotient.eq]
        exact ⟨Setoid.symm' _, Setoid.symm' _⟩
    rw [numCircles, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← card_univ (α := Φ), card_eq_sum_card_fiberwise (f := Quotient.mk (circleSetoid r₀ r₁))
        (t := univ) fun _ _ => mem_univ _, sum_congr rfl fun q _ => hfib q, sum_const, smul_eq_mul,
      card_univ, mul_comm]
  have hE := h.isFlagSurface_double.card_eq_four_mul
  have hE' := numCircles_double_add (a := r₀) h.invol₂ h.invol₀ h.ne₀
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hE
  unfold FlagSurface.eulerChar
  omega

/-- **A light point outside a few points of the boundary.** -/
theorem exists_light_of_quads (h : IsBorderedSurface r₀ r₁ r₂)
    (hq : ∀ φ, Nat.card {ψ // circleSetoid r₀ r₁ φ ψ} = 8)
    (hχ : 1 ≤ FlagSurface.eulerChar r₀ r₁ r₂) (P : Finset (Quotient (circleSetoid r₁ r₂)))
    (hP : P.card ≤ 3) (hPb : ∀ u ∈ P, ∃ x, r₂ x = x ∧ Quotient.mk _ x = u) :
    ∃ φ, Quotient.mk (circleSetoid r₁ r₂) φ ∉ P ∧
      Nat.card {ψ // circleSetoid r₁ r₂ φ ψ} +
        2 * Nat.card {ψ // circleSetoid r₁ r₂ φ ψ ∧ r₂ ψ = ψ} < 8 := by
  classical
  set d : Quotient (circleSetoid r₁ r₂) → ℕ :=
    fun u => (univ.filter fun φ => Quotient.mk (circleSetoid r₁ r₂) φ = u).card with hd
  set e : Quotient (circleSetoid r₁ r₂) → ℕ :=
    fun u => ((univ.filter fun φ => r₂ φ = φ).filter fun φ =>
      Quotient.mk (circleSetoid r₁ r₂) φ = u).card with he
  have hsumd : ∑ u, d u = Nat.card Φ := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    exact (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
  have hsume : ∑ u, e u = Nat.card {x // r₂ x = x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
  by_contra hno
  push Not at hno
  have hbig : ∀ u ∉ P, (8 : ℤ) ≤ d u + 2 * e u := fun u hu => by
    induction u using Quotient.inductionOn with
    | _ φ =>
      have := hno φ hu
      have h₁ : Nat.card {ψ // circleSetoid r₁ r₂ φ ψ} = d ⟦φ⟧ := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine congrArg card (filter_congr fun ψ _ => ?_)
        rw [Quotient.eq]
        exact ⟨Setoid.symm' _, Setoid.symm' _⟩
      have h₂ : Nat.card {ψ // circleSetoid r₁ r₂ φ ψ ∧ r₂ ψ = ψ} = e ⟦φ⟧ := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        simp only [he, filter_filter]
        refine congrArg card (filter_congr fun ψ _ => ?_)
        rw [Quotient.eq]
        exact ⟨fun g => ⟨g.2, Setoid.symm' _ g.1⟩, fun g => ⟨Setoid.symm' _ g.2, g.1⟩⟩
      omega
  have hsmall : ∀ u ∈ P, (6 : ℤ) ≤ d u + 2 * e u := fun u hu => by
    obtain ⟨x, hx, rfl⟩ := hPb u hu
    obtain ⟨y, ⟨hyx, hy, hxy⟩, -⟩ := existsUnique_other_fixed h.invol₁ h.ne₁ h.invol₂ hx
    have h₂ : 2 ≤ e ⟦x⟧ := one_lt_card.2 ⟨x, by simp [hx], y,
      mem_filter.2 ⟨by simp [hy], Quotient.sound (Setoid.symm' _ hxy)⟩, hyx.symm⟩
    have h₃ : e ⟦x⟧ ≤ d ⟦x⟧ := card_le_card fun φ hφ =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hφ).2⟩
    omega
  have htot : ∑ u, ((8 : ℤ) - if u ∈ P then 2 else 0) ≤ ∑ u, ((d u : ℤ) + 2 * e u) :=
    sum_le_sum fun u _ => by
      by_cases hu : u ∈ P
      · simpa [hu] using hsmall u hu
      · simpa [hu] using hbig u hu
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, hsumd, hsume,
    sum_const, card_univ, sum_ite_mem, univ_inter, sum_const] at htot
  have hV : numCircles r₁ r₂ = Fintype.card (Quotient (circleSetoid r₁ r₂)) :=
    Nat.card_eq_fintype_card
  have heq := eight_mul_eulerChar_add h hq
  simp only [nsmul_eq_mul] at htot
  omega

omit [Fintype Φ] in
/-- The circles on a component are those of the whole that lie in it. -/
theorem numCircles_subtypePerm_component {a b : Perm Φ} (hle : circleSetoid a b ≤
      flagSetoid r₀ r₁ r₂) (φ₀ : Φ)
    (ha : ∀ x, a x ∈ Component r₀ r₁ r₂ φ₀ ↔ x ∈ Component r₀ r₁ r₂ φ₀)
    (hb : ∀ x, b x ∈ Component r₀ r₁ r₂ φ₀ ↔ x ∈ Component r₀ r₁ r₂ φ₀) :
    numCircles (a.subtypePerm ha) (b.subtypePerm hb) = Nat.card {u : Quotient (circleSetoid a b) //
      Quotient.map' id (fun _ _ e => hle e) u = Quotient.mk (flagSetoid r₀ r₁ r₂) φ₀} := by
  rw [numCircles, circleSetoid_subtypePerm]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift (fun x => ⟨Quotient.mk _ x.1,
    Quotient.sound (Setoid.symm' _ x.2)⟩) fun x y e => Subtype.ext (Quotient.sound e)) ⟨?_, ?_⟩)
  · intro p q
    induction p using Quotient.inductionOn with
    | _ x =>
      induction q using Quotient.inductionOn with
      | _ y => exact fun e =>
          Quotient.sound (Quotient.exact (s := circleSetoid a b) (congrArg Subtype.val e))
  · rintro ⟨u, hu⟩
    induction u using Quotient.inductionOn with
    | _ x => exact ⟨Quotient.mk _ ⟨x, Setoid.symm' _ (Quotient.exact hu)⟩, Subtype.ext rfl⟩

/-- **One component bears the excess.** If a weighting of the flags has a sum less than four times
the Euler characteristic, so has it on some component. -/
theorem exists_component_lt (c : Φ → ℕ)
    (hc : (∑ φ, (c φ : ℤ)) < 4 * FlagSurface.eulerChar r₀ r₁ r₂) :
    ∃ φ₀, (∑ᶠ x : Component r₀ r₁ r₂ φ₀, (c x.1 : ℤ)) <
      4 * FlagSurface.eulerChar (componentPerm₀ r₀ r₁ r₂ φ₀) (componentPerm₁ r₀ r₁ r₂ φ₀)
        (componentPerm₂ r₀ r₁ r₂ φ₀) := by
  classical
  set S := flagSetoid r₀ r₁ r₂ with hS
  by_contra hno
  push Not at hno
  have h₁₂ : circleSetoid r₁ r₂ ≤ S := le_sup_right
  have h₀₁ : circleSetoid r₀ r₁ ≤ S := le_sup_left
  have h₀₂ : circleSetoid r₀ r₂ ≤ S :=
    circleSetoid_le (flagSetoid_apply₀ r₀ r₁ r₂) (flagSetoid_apply₂ r₀ r₁ r₂)
  have hsum : ∀ (a b : Perm Φ) (hle : circleSetoid a b ≤ S), (numCircles a b : ℤ) =
      ∑ q : Quotient S, (Nat.card {u : Quotient (circleSetoid a b) //
        Quotient.map' id (fun _ _ e => hle e) u = q} : ℤ) := fun a b hle => by
    rw [numCircles, ← Nat.cast_sum, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _)]
  have hcsum : ∑ φ, (c φ : ℤ) =
      ∑ q : Quotient S, ∑ φ with Quotient.mk S φ = q, (c φ : ℤ) :=
    (sum_fiberwise univ _ _).symm
  rw [hcsum, FlagSurface.eulerChar, hsum _ _ h₁₂, hsum _ _ h₀₂, hsum _ _ h₀₁, ← sum_sub_distrib,
    ← sum_add_distrib, mul_sum] at hc
  refine hc.not_ge (sum_le_sum fun q _ => ?_)
  induction q using Quotient.inductionOn with
  | _ φ₀ =>
    have hq := hno φ₀
    unfold FlagSurface.eulerChar componentPerm₀ componentPerm₁ componentPerm₂ at hq
    rw [numCircles_subtypePerm_component h₁₂, numCircles_subtypePerm_component h₀₂,
      numCircles_subtypePerm_component h₀₁, finsum_eq_sum_of_fintype] at hq
    refine hq.trans (le_of_eq ?_)
    refine (sum_subtype (univ.filter fun φ => Quotient.mk S φ = Quotient.mk S φ₀)
      (p := fun φ => φ ∈ Component r₀ r₁ r₂ φ₀) (fun φ => ?_) fun φ => (c φ : ℤ)).symm
    simp only [mem_filter, mem_univ, true_and, Quotient.eq]
    exact ⟨fun e => Setoid.symm' S e, fun e => Setoid.symm' S e⟩

end LowDimensionalTopology.Movie
