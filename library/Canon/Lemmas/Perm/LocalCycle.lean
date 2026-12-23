import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.Perm.CycleEmbedding
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Permutations that differ on a few points

Let `φ` be a permutation of a finite type `H` and `e : T ↪ H` an injection. For a permutation `κ`
of `T`, let `κ.viaEmbedding e` act on the image of `e` as `κ` and fix all other points. Whether
`κ.viaEmbedding e * φ` has all points of `H` on one cycle can be read off from `T`: there are a
permutation `R` of `T` (the map of first return of `φ` to the image of `e`) and a condition
that does not depend on `κ` (every cycle of `φ` meets the image) such that

`(∀ x y, (κ.viaEmbedding e * φ).SameCycle x y) ↔ ok ∧ ∀ x y, (κ * R).SameCycle x y`

for every `κ`. Moreover `R t = t'` whenever `φ (e t) = e t'`.

So an identity between the numbers of those `κ`, in a finite family, for which
`κ.viaEmbedding e * φ` is one cycle follows from the same identity for the permutations
`κ * R` of `T`, for all `R`: a finite check when `T` is a fixed small type.

## Main results

* `Equiv.Perm.exists_perm_forall_sameCycle_viaEmbedding_iff`
* `Equiv.Perm.sum_ite_forall_sameCycle_viaEmbedding_eq_zero`
-/

namespace Equiv.Perm

variable {H T : Type*}

/-- A permutation that fixes every point outside the image of an injection `e` is given on the
image by a permutation of the source. -/
theorem exists_perm_of_forall_notMem_range (e : T ↪ H) (φ : Perm H)
    (hφ : ∀ x, x ∉ Set.range e → φ x = x) : ∃ R : Perm T, ∀ t, φ (e t) = e (R t) := by
  have key : ∀ ψ : Perm H, (∀ x, x ∉ Set.range e → ψ x = x) → ∀ t, ∃ t', e t' = ψ (e t) := by
    intro ψ hψ t
    by_contra hne
    have h1 : ψ (e t) ∉ Set.range e := fun ⟨t', ht'⟩ => hne ⟨t', ht'⟩
    have h2 := hψ _ h1
    exact h1 ⟨t, (ψ.injective h2).symm⟩
  have hinv : ∀ x, x ∉ Set.range e → φ⁻¹ x = x := fun x hx => by
    rw [Perm.inv_eq_iff_eq, hφ x hx]
  refine ⟨⟨fun t => (key φ hφ t).choose, fun t => (key φ⁻¹ hinv t).choose, fun t => ?_,
    fun t => ?_⟩, fun t => ((key φ hφ t).choose_spec).symm⟩
  · apply e.injective
    rw [(key φ⁻¹ hinv _).choose_spec, (key φ hφ t).choose_spec, Perm.inv_def, Equiv.symm_apply_apply]
  · apply e.injective
    rw [(key φ hφ _).choose_spec, (key φ⁻¹ hinv t).choose_spec, Perm.inv_def, Equiv.apply_symm_apply]

/-- The permutation `κ.viaEmbedding e * φ`, for `φ` given on the image of `e` by `R` and fixing
the other points, is `(κ * R).viaEmbedding e`. -/
theorem viaEmbedding_mul_of_forall_apply (e : T ↪ H) (φ : Perm H) (R κ : Perm T)
    (hR : ∀ t, φ (e t) = e (R t)) (hφ : ∀ x, x ∉ Set.range e → φ x = x) :
    κ.viaEmbedding e * φ = (κ * R).viaEmbedding e := by
  ext x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨t, rfl⟩ := hx
    rw [Perm.mul_apply, hR, viaEmbedding_apply, viaEmbedding_apply, Perm.mul_apply]
  · rw [Perm.mul_apply, hφ x hx, viaEmbedding_apply_of_notMem _ _ _ hx,
      viaEmbedding_apply_of_notMem _ _ _ hx]

/-- Two points of the source lie on one cycle of `κ` exactly when their images lie on one cycle
of `κ.viaEmbedding e`. -/
theorem sameCycle_viaEmbedding (e : T ↪ H) (κ : Perm T) (x y : T) :
    (κ.viaEmbedding e).SameCycle (e x) (e y) ↔ κ.SameCycle x y :=
  sameCycle_iff_of_embedding (fun t => viaEmbedding_apply κ e t) e.injective x y

open CombinatorialMapB in
/-- The reduction with a set `B` of points outside the image of `e` that `φ` may move. -/
theorem exists_perm_forall_sameCycle_iff_aux [DecidableEq H] [Nonempty T] (e : T ↪ H)
    (B : Finset H) : (∀ x ∈ B, x ∉ Set.range e) →
    ∀ φ : Perm H, (∀ x, x ∉ Set.range e → x ∉ B → φ x = x) →
    ∃ (R : Perm T) (ok : Prop), (∀ t t', φ (e t) = e t' → R t = t') ∧
      ∀ κ : Perm T,
        (∀ a b, (a ∈ Set.range e ∨ a ∈ B) → (b ∈ Set.range e ∨ b ∈ B) →
          (κ.viaEmbedding e * φ).SameCycle a b) ↔ ok ∧ ∀ x y, (κ * R).SameCycle x y := by
  induction B using Finset.induction_on with
  | empty =>
    intro _ φ hφ
    have hφ' : ∀ x, x ∉ Set.range e → φ x = x := fun x hx => hφ x hx (Finset.notMem_empty x)
    obtain ⟨R, hR⟩ := exists_perm_of_forall_notMem_range e φ hφ'
    refine ⟨R, True, fun t t' h => e.injective ((hR t).symm.trans h), fun κ => ?_⟩
    rw [viaEmbedding_mul_of_forall_apply e φ R κ hR hφ', true_and]
    constructor
    · intro h x y
      exact (sameCycle_viaEmbedding e (κ * R) x y).mp
        (h _ _ (Or.inl ⟨x, rfl⟩) (Or.inl ⟨y, rfl⟩))
    · rintro h a b (⟨x, rfl⟩ | ha) (⟨y, rfl⟩ | hb)
      · exact (sameCycle_viaEmbedding e (κ * R) x y).mpr (h x y)
      · exact absurd hb (Finset.notMem_empty _)
      · exact absurd ha (Finset.notMem_empty _)
      · exact absurd ha (Finset.notMem_empty _)
  | insert x B hxB ih =>
    intro hB φ hφ
    have hx : x ∉ Set.range e := hB x (Finset.mem_insert_self x B)
    have hB' : ∀ y ∈ B, y ∉ Set.range e := fun y hy => hB y (Finset.mem_insert_of_mem hy)
    obtain ⟨t₀⟩ := ‹Nonempty T›
    by_cases hfix : φ x = x
    · have hφ' : ∀ y, y ∉ Set.range e → y ∉ B → φ y = y := by
        intro y hy hyB
        by_cases hyx : y = x
        · rw [hyx, hfix]
        · exact hφ y hy (fun h => (Finset.mem_insert.mp h).elim hyx hyB)
      obtain ⟨R, -, hR, -⟩ := ih hB' φ hφ'
      refine ⟨R, False, hR, fun κ => ?_⟩
      rw [false_and, iff_false]
      intro h
      have h1 := h x (e t₀) (Or.inr (Finset.mem_insert_self x B)) (Or.inl ⟨t₀, rfl⟩)
      have h2 : Function.IsFixedPt (κ.viaEmbedding e * φ) x := by
        change (κ.viaEmbedding e * φ) x = x
        rw [Perm.mul_apply, hfix, viaEmbedding_apply_of_notMem _ _ _ hx]
      exact hx ⟨t₀, (h1.eq_of_left h2).symm⟩
    · set φ' : Perm H := φ * swap (φ⁻¹ x) x with hφ'def
      have hφ'x : φ' x = x := mul_swap_inv_apply_self φ x
      have hφ'ne : ∀ y, y ≠ x → φ y ≠ x → φ' y = φ y := by
        intro y hyx hy
        have : y ≠ φ⁻¹ x := fun h => hy (by rw [h, Perm.inv_def, Equiv.apply_symm_apply])
        rw [hφ'def, Perm.mul_apply, swap_apply_of_ne_of_ne this hyx]
      have hφ' : ∀ y, y ∉ Set.range e → y ∉ B → φ' y = y := by
        intro y hy hyB
        by_cases hyx : y = x
        · rw [hyx, hφ'x]
        · have h1 : φ y = y := hφ y hy (fun h => (Finset.mem_insert.mp h).elim hyx hyB)
          rw [hφ'ne y hyx (by rw [h1]; exact hyx), h1]
      obtain ⟨R, ok, hR, hκ⟩ := ih hB' φ' hφ'
      refine ⟨R, ok, fun t t' h => hR t t' ?_, fun κ => ?_⟩
      · have h1 : e t ≠ x := fun h' => hx ⟨t, h'⟩
        have h2 : φ (e t) ≠ x := fun h' => hx ⟨t', by rw [← h', h]⟩
        rw [hφ'ne _ h1 h2, h]
      · rw [← hκ κ]
        set ψ : Perm H := κ.viaEmbedding e * φ with hψdef
        have hκx : κ.viaEmbedding e x = x := viaEmbedding_apply_of_notMem _ _ _ hx
        have hψinv : ψ⁻¹ x = φ⁻¹ x := by
          rw [Perm.inv_eq_iff_eq, hψdef, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply, hκx]
        have hψ' : κ.viaEmbedding e * φ' = ψ * swap (ψ⁻¹ x) x := by
          rw [hψinv, hψdef, hφ'def, mul_assoc]
        rw [hψ']
        have hxact : ¬ (x ∈ Set.range e ∨ x ∈ B) := fun h => h.elim hx hxB
        constructor
        · intro h a b ha hb
          have hax : a ≠ x := fun h' => hxact (h' ▸ ha)
          have hbx : b ≠ x := fun h' => hxact (h' ▸ hb)
          exact sameCycle_mul_swap_inv
            (h a b (ha.imp_right Finset.mem_insert_of_mem) (hb.imp_right Finset.mem_insert_of_mem))
            hax hbx
        · intro h
          have hψx : ψ x ≠ x := by
            intro h'
            apply hfix
            have : φ x = (κ.viaEmbedding e)⁻¹ x := by
              rw [Perm.eq_inv_iff_eq]; exact h'
            rw [this, Perm.inv_eq_iff_eq, hκx]
          have hact : ∀ y, y ∉ Set.range e → y ∉ insert x B → ψ y = y := by
            intro y hy hyB
            rw [hψdef, Perm.mul_apply, hφ y hy hyB, viaEmbedding_apply_of_notMem _ _ _ hy]
          have hψxact : ψ x ∈ Set.range e ∨ ψ x ∈ B := by
            by_contra hcon
            rw [not_or] at hcon
            have h1 : ψ x ∉ insert x B := fun h' =>
              (Finset.mem_insert.mp h').elim hψx hcon.2
            exact hψx (ψ.injective (hact _ hcon.1 h1))
          have key : ∀ a, (a ∈ Set.range e ∨ a ∈ insert x B) → ψ.SameCycle a (e t₀) := by
            intro a ha
            have hbase : ∀ a, (a ∈ Set.range e ∨ a ∈ B) → ψ.SameCycle a (e t₀) := fun a ha =>
              sameCycle_of_mul_swap_inv (h a (e t₀) ha (Or.inl ⟨t₀, rfl⟩))
            rcases ha with ha | ha
            · exact hbase a (Or.inl ha)
            · rcases Finset.mem_insert.mp ha with rfl | ha
              · exact sameCycle_apply_left.mp (hbase _ hψxact)
              · exact hbase a (Or.inr ha)
          intro a b ha hb
          exact (key a ha).trans (key b hb).symm

/-- **Reduction to a return map.** Let `e : T ↪ H` be an injection into a finite type and `φ` a
permutation of `H`. There are a permutation `R` of `T`, with `R t = t'` whenever
`φ (e t) = e t'`, and a condition `ok` such that for every permutation `κ` of `T` all points of
`H` lie on one cycle of `κ.viaEmbedding e * φ` if and only if `ok` holds and all points of `T`
lie on one cycle of `κ * R`. -/
theorem exists_perm_forall_sameCycle_viaEmbedding_iff [Finite H] [Nonempty T] (e : T ↪ H)
    (φ : Perm H) :
    ∃ (R : Perm T) (ok : Prop), (∀ t t', φ (e t) = e t' → R t = t') ∧
      ∀ κ : Perm T, (∀ a b, (κ.viaEmbedding e * φ).SameCycle a b) ↔
        ok ∧ ∀ x y, (κ * R).SameCycle x y := by
  classical
  have := Fintype.ofFinite H
  obtain ⟨R, ok, hR, hκ⟩ := exists_perm_forall_sameCycle_iff_aux e
    (Finset.univ.filter fun x => x ∉ Set.range e) (fun x hx => (Finset.mem_filter.mp hx).2) φ
    (fun x hx hxB => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩) hxB)
  refine ⟨R, ok, hR, fun κ => ?_⟩
  rw [← hκ κ]
  constructor
  · intro h a b _ _
    exact h a b
  · intro h a b
    have hmem : ∀ c : H, c ∈ Set.range e ∨ c ∈ Finset.univ.filter fun x => x ∉ Set.range e :=
      fun c => (em (c ∈ Set.range e)).imp_right fun hc =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
    exact h a b (hmem a) (hmem b)

/-- **Identities between counts of one-cycle permutations.** If a linear relation between the
indicators of "all points lie on one cycle" holds for the permutations `κ j * R` of `T`, for
every permutation `R` of `T` with prescribed values, then it holds for the permutations
`(κ j).viaEmbedding e * φ` of `H`, for every permutation `φ` of `H` that has the prescribed
values on the image of `e`. -/
theorem sum_ite_forall_sameCycle_viaEmbedding_eq_zero {J M : Type*} [Fintype J]
    [AddCommMonoid M] [Finite H] [Nonempty T] (e : T ↪ H) (c : J → M) (κ : J → Perm T)
    (pins : List (T × T)) [∀ ψ : Perm T, Decidable (∀ x y, ψ.SameCycle x y)]
    [∀ ψ : Perm H, Decidable (∀ x y, ψ.SameCycle x y)]
    (hfin : ∀ R : Perm T, (∀ p ∈ pins, R p.1 = p.2) →
      ∑ j, (if ∀ x y, (κ j * R).SameCycle x y then c j else 0) = 0)
    (φ : Perm H) (hφ : ∀ p ∈ pins, φ (e p.1) = e p.2) :
    ∑ j, (if ∀ x y, ((κ j).viaEmbedding e * φ).SameCycle x y then c j else 0) = 0 := by
  obtain ⟨R, ok, hR, hκ⟩ := exists_perm_forall_sameCycle_viaEmbedding_iff e φ
  by_cases hok : ok
  · refine Eq.trans ?_ (hfin R fun p hp => hR _ _ (hφ p hp))
    exact Finset.sum_congr rfl fun j _ => if_congr ((hκ (κ j)).trans (and_iff_right hok)) rfl rfl
  · exact Finset.sum_eq_zero fun j _ => if_neg fun h => hok ((hκ (κ j)).mp h).1

/-- The extension of a product is the product of the extensions. -/
theorem viaEmbedding_mul (e : T ↪ H) (κ κ' : Perm T) :
    (κ * κ').viaEmbedding e = κ.viaEmbedding e * κ'.viaEmbedding e :=
  (viaEmbeddingHom e).map_mul κ κ'

/-- The extension of a transposition is the transposition of the images. -/
theorem viaEmbedding_swap [DecidableEq T] [DecidableEq H] (e : T ↪ H) (a b : T) :
    (swap a b).viaEmbedding e = swap (e a) (e b) := by
  ext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    rw [viaEmbedding_apply, e.injective.swap_apply]
  · rw [viaEmbedding_apply_of_notMem _ _ _ hy, swap_apply_of_ne_of_ne]
    · exact fun h => hy ⟨a, h.symm⟩
    · exact fun h => hy ⟨b, h.symm⟩

/-- Conjugate permutations have all points on one cycle together. -/
theorem forall_sameCycle_conj {α : Type*} (g f : Perm α) :
    (∀ x y, (g * f * g⁻¹).SameCycle x y) ↔ ∀ x y, f.SameCycle x y := by
  constructor
  · intro h x y
    have := h (g x) (g y)
    rwa [sameCycle_conj, Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  · intro h x y
    rw [sameCycle_conj]
    exact h _ _

end Equiv.Perm
