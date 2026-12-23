/-
Doubling an even unimodular lattice inside hyperbolic planes.
-/
import Canon.Lemmas.SimplyConnectedFour.Isometry.System

/-!
# Doubling an even lattice

An even unimodular lattice `L` and equally many planes as its rank hold a copy of the negative of
`L` in the planes, and the sum of `L` with it is a sum of hyperbolic planes.

## Main results

* `IntegralForm.exists_doubling`: the new system of pairs.
-/

namespace IntegralForm

variable {V : Type*} [AddCommGroup V] {B : LinearMap.BilinForm ℤ V} {L M : Submodule ℤ V}

/-- A triangle of coefficients whose symmetrisation is a given symmetric even matrix. -/
private theorem exists_triangle {r : ℕ} {A : Fin r → Fin r → ℤ} (hA : ∀ i j, A i j = A j i)
    (hev : ∀ i, Even (A i i)) : ∃ C : Fin r → Fin r → ℤ, ∀ i j, C i j + C j i = A i j := by
  choose d hd using hev
  refine ⟨fun i j => if i < j then A i j else if i = j then d i else 0, fun i j => ?_⟩
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt, h.ne']
  · subst h
    simp [hd]
  · simp [h, h.not_gt, h.ne', hA i j]

variable [Module.Free ℤ V] [Module.Finite ℤ V]

/-- **Doubling.**  Planes orthogonal to an even unimodular submodule `L`, as many as its rank,
give with it a system of as many pairs, whose orthogonal is orthogonal to `L`. -/
theorem exists_doubling (hB : B.IsSymm) (hL : IsUnimodularSub B L)
    (heven : ∀ x ∈ L, Even (B x x)) (hLM : L ≤ M) {a b : Fin (Module.finrank ℤ L) → V}
    (hs : IsSystem B M a b) (hperp : L ≤ perp B (Set.range a ∪ Set.range b)) :
    ∃ p q : Fin (Module.finrank ℤ L) → V, IsSystem B M p q ∧
      (∀ z ∈ perp B (Set.range p ∪ Set.range q), z ∈ perp B (L : Set V)) ∧
      ∀ z ∈ perp B (L : Set V), z ∈ perp B (Set.range a ∪ Set.range b) →
        z ∈ perp B (Set.range p ∪ Set.range q) := by
  classical
  obtain ⟨u, c, hu, hc, hcu, hspan⟩ := hL.exists_dualBasis
  obtain ⟨C, hC⟩ := exists_triangle (A := fun i j => B (u i) (u j)) (fun i j => hB.eq _ _)
    fun i => heven _ (hu i)
  obtain ⟨D, hD⟩ := exists_triangle (A := fun i j => B (c i) (c j)) (fun i j => hB.eq _ _)
    fun i => heven _ (hc i)
  -- the copy of `-L`
  set y : Fin (Module.finrank ℤ L) → V := fun i => a i - ∑ j, C i j • b j with hy
  have hya : ∀ x ∈ L, ∀ i, B x (y i) = 0 := fun x hx i => by
    simp [hy, map_sum, mem_perp_system.1 (hperp hx)]
  have hyy : ∀ i j, B (y i) (y j) = -B (u i) (u j) := fun i j => by
    have hab : ∀ i j, B (a i) (b j) = if i = j then 1 else 0 := fun i j => by
      rcases eq_or_ne i j with rfl | h
      · simp [(hs.pair i).pairing]
      · simp [h, hs.orth i j h]
    have haa : ∀ i j, B (a i) (a j) = 0 ∧ B (b i) (b j) = 0 := fun i j => by
      rcases eq_or_ne i j with rfl | h
      · exact ⟨(hs.pair i).left, (hs.pair i).right⟩
      · exact ⟨(hs.orth i j h).1, (hs.orth i j h).2.2.2⟩
    have hba : ∀ i j, B (b i) (a j) = if j = i then 1 else 0 := fun i j =>
      (hB.eq _ _).trans (hab j i)
    rw [← hC i j]
    simp [hy, map_sum, LinearMap.sum_apply, hab, hba, haa]
    ring
  set p : Fin (Module.finrank ℤ L) → V := fun i => u i + y i with hp
  set q : Fin (Module.finrank ℤ L) → V := fun i => c i - ∑ j, D i j • p j with hq
  have hpp : ∀ i j, B (p i) (p j) = 0 := fun i j => by
    simp [hp, hyy, hya _ (hu i) j, (hB.eq (y i) (u j)).trans (hya _ (hu j) i)]
  have hcp : ∀ i j, B (c i) (p j) = if i = j then 1 else 0 := fun i j => by
    simp [hp, hcu, hya _ (hc i) j]
  have hqp : ∀ i j, B (q i) (p j) = if i = j then 1 else 0 := fun i j => by
    simp [hq, map_sum, LinearMap.sum_apply, hcp, hpp]
  have hqq : ∀ i j, B (q i) (q j) = 0 := fun i j => by
    have h : ∀ i j, B (p i) (c j) = if j = i then 1 else 0 := fun i j =>
      (hB.eq _ _).trans (hcp j i)
    simp [hq, map_sum, LinearMap.sum_apply, hcp, hpp, h, ← hD i j]
  have hmem : ∀ i, p i ∈ M ∧ q i ∈ M := by
    have hpM : ∀ i, p i ∈ M := fun i => M.add_mem (hLM (hu i))
      (M.sub_mem (hs.mem i).1 (M.sum_mem fun j _ => M.smul_mem _ (hs.mem j).2))
    exact fun i => ⟨hpM i,
      M.sub_mem (hLM (hc i)) (M.sum_mem fun j _ => M.smul_mem _ (hpM j))⟩
  refine ⟨p, q, ⟨fun i => ⟨hpp i i, hqq i i, (hB.eq _ _).trans (by simp [hqp])⟩, hmem,
    fun i j hij => ⟨hpp i j, (hB.eq _ _).trans (by simp [hqp, Ne.symm hij]), by simp [hqp, hij],
      hqq i j⟩⟩, fun z hz => ?_, fun z hz hzab => ?_⟩
  · have hz' := mem_perp_system.1 hz
    intro x hx
    refine (hB.eq _ _).trans (hspan z (fun i => ?_) x hx)
    have e : c i = q i + ∑ j, D i j • p j := by simp [hq]
    rw [hB.eq]
    simp [e, map_sum, hz']
  · refine mem_perp_system.2 fun i => ?_
    have hzp : ∀ i, B z (p i) = 0 := fun i => by
      simp [hp, hy, map_sum, hz _ (hu i), mem_perp_system.1 hzab]
    exact ⟨hzp i, by simp [hq, map_sum, hz _ (hc i), hzp]⟩

end IntegralForm
