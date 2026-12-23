/-
The number of the blocks over a regular point of a torus, and of those that a twist fixes.
-/
import Canon.Lemmas.StatementNotions.GenusOne.RootCount

/-!
# Blocks over a regular point of a torus

The blocks over a point `s` of a torus belong to the orbits of its stabiliser on the points with
`l`-th power `s`.  If the stabiliser is trivial, there are `l ^ r` of them.  An automorphism of a
sublattice of finite index prime to `l` fixes at most `l ^ r'`, where `r'` is the rank of the fixed
vectors.

## Main results

* `StatementNotions.GenusOne.card_block`: the number of the blocks.
* `StatementNotions.GenusOne.card_fixed_block_le`: the number of the fixed blocks.
-/

open Module Multiplicative

namespace StatementNotions.GenusOne

variable {k M ι : Type*} [Field k] [AddCommGroup M] {W : Subgroup (M ≃ₗ[ℤ] M)}
  {s : Multiplicative M →* kˣ} {l : ℕ} {c : ι → Multiplicative M →* kˣ}

/-- Over a regular point the blocks belong to the roots of the point. -/
theorem bijective_block (hs : pointStabiliser W s = ⊥) (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d) :
    Function.Bijective fun i => (⟨c i, hc i⟩ : {d : Multiplicative M →* kˣ // d ^ l = s}) := by
  refine ⟨fun i j h => hinj i j 1 W.one_mem (congrArg Subtype.val h), fun ⟨d, hd⟩ => ?_⟩
  obtain ⟨i, w, hw, h⟩ := hsurj d hd
  have h1 : w ∈ pointStabiliser W s := ⟨hw, by
    nth_rw 1 [← hc i]
    rw [movePoint_pow, h, hd]⟩
  rw [hs, Subgroup.mem_bot] at h1
  rw [h1, movePoint_one] at h
  exact ⟨i, Subtype.ext h⟩

variable [IsAlgClosed k] [CharZero k]

/-- The number of the blocks over a regular point. -/
theorem card_block [Free ℤ M] [Module.Finite ℤ M] (hl : l ≠ 0)
    (hs : pointStabiliser W s = ⊥) (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d) :
    Nat.card ι = l ^ finrank ℤ M := by
  rw [Nat.card_congr (.ofBijective _ (bijective_block hs hc hinj hsurj)), card_root hl]

/-- **The number of the blocks over a regular point that a twist fixes.** -/
theorem card_fixed_block_le {Λ : Type*} [AddCommGroup Λ] [Free ℤ Λ] [Module.Finite ℤ Λ]
    (hl : l ≠ 0) (hs : pointStabiliser W s = ⊥) (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j) {f : Λ →+ M} {N : ℕ}
    (hN : N.Coprime l) (hf : ∀ x, ∃ y, f y = N • x) {v : M ≃ₗ[ℤ] M} {v₀ : Λ ≃ₗ[ℤ] Λ}
    (hv : ∀ x, v (f x) = f (v₀ x)) {n : ℕ} (hn : n.Coprime l) (hvn : v₀ ^ n = 1) {π : ι → ι}
    (hπ : ∀ i, ∃ u ∈ pointStabiliser W s,
      ∀ x, movePoint (v * u) (c i) (.ofAdd (f x)) = c (π i) (.ofAdd (f x))) :
    Nat.card {i // π i = i} ≤ l ^ finrank ℤ (LinearMap.ker ((v₀ : Λ →ₗ[ℤ] Λ) - .id)) := by
  let res (d : Multiplicative M →* kˣ) : Multiplicative Λ →* kˣ := d.comp f.toMultiplicative
  let g (i : {i // π i = i}) :
      {d : Multiplicative Λ →* kˣ // d ^ l = res s ∧ movePoint v₀ d = d} := by
    refine ⟨res (c i), ?_, MonoidHom.ext fun x => ?_⟩
    · rw [← hc i]
      rfl
    · obtain ⟨u, hu, h⟩ := hπ i
      rw [hs, Subgroup.mem_bot] at hu
      have h1 := h x.toAdd
      rw [i.2, hu, mul_one, movePoint_apply] at h1
      refine Eq.trans ?_ h1
      change c i (.ofAdd (f (v₀.symm x.toAdd))) = c i (.ofAdd (v.symm (f x.toAdd)))
      congr 2
      rw [LinearEquiv.eq_symm_apply, hv, LinearEquiv.apply_symm_apply]
  have hg : Function.Injective g := fun i j h => by
    have h1 (x : Λ) : c i (.ofAdd (f x)) = c j (.ofAdd (f x)) :=
      DFunLike.congr_fun (congrArg Subtype.val h) (ofAdd x)
    refine Subtype.ext (hinj i j 1 W.one_mem (MonoidHom.ext fun x => div_eq_one.1 ?_))
    obtain ⟨y, hy⟩ := hf x.toAdd
    have h2 : (c i x / c j x) ^ N = 1 := by
      rw [div_pow, ← map_pow, ← map_pow, div_eq_one]
      exact (congrArg (fun z => c i (.ofAdd z)) hy).symm.trans
        ((h1 y).trans (congrArg (fun z => c j (.ofAdd z)) hy))
    have h3 : (c i x / c j x) ^ l = 1 := by
      rw [div_pow, div_eq_one]
      exact DFunLike.congr_fun ((hc i).trans (hc j).symm) x
    have h4 := pow_gcd_eq_one.2 ⟨h2, h3⟩
    rwa [hN.gcd_eq_one, pow_one] at h4
  have : Finite {d : Multiplicative Λ →* kˣ // d ^ l = res s} :=
    Nat.finite_of_card_ne_zero (by rw [card_root hl]; exact pow_ne_zero _ hl)
  have : Finite {d : Multiplicative Λ →* kˣ // d ^ l = res s ∧ movePoint v₀ d = d} :=
    .of_injective (fun d => (⟨d.1, d.2.1⟩ : {d : Multiplicative Λ →* kˣ // d ^ l = res s}))
      fun d d' h => Subtype.ext (congrArg (fun x => x.1) h)
  exact (Nat.card_le_card_of_injective g hg).trans (card_fixed_root_le hl _ hn hvn)

end StatementNotions.GenusOne
