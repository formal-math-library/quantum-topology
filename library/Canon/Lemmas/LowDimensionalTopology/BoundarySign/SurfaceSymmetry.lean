/-
The pairing under a reversal of a surface group and on restrictions from a nonorientable one.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.CupPairing
import Canon.Lemmas.GroupTheory.SurfaceCommuting
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Standard
import Mathlib.GroupTheory.IndexNormal

/-!
# Symmetries of the pairing of a surface group

A cochain of the free group with the coboundary of a cup product that vanishes at the relator
descends to a primitive.  So an automorphism that inverts the relator of an orientable surface
negates the pairing, and cocycles of all signed tetrahedra pair to zero on their boundary.

## Main results

* `LowDimensionalTopology.BoundarySign.exists_reversal`: every orientable surface group has a reversal.
* `LowDimensionalTopology.BoundarySign.cupPairing_comp_reversal`: it negates the pairing.
* `LowDimensionalTopology.BoundarySign.exists_transfer_of_index_two`: the transfer.
* `LowDimensionalTopology.BoundarySign.eq_neg_one_of_index_two`: the deck automorphism has sign `-1`.
* `LowDimensionalTopology.BoundarySign.pairing_eq_zero_of_cocycle`: global cocycles.

This file contains lemmas and auxiliary definitions only.
-/

open Subgroup Port.SurfaceWord LowDimensionalTopology.ListedGroup
open scoped commutatorElement

namespace LowDimensionalTopology.BoundarySign

/-- **A cochain that vanishes at the relator descends.** -/
theorem exists_isPrimitive_of_relator {X C : Type*} [Group C] {π : FreeGroup X →* C}
    (hπ : Function.Surjective π) {r : FreeGroup X} (hker : π.ker = normalClosure {r})
    {w : C → C → ℚ} (hl : ∀ a, w 1 a = 0) (hr : ∀ a, w a 1 = 0)
    {k : FreeGroup X → ℚ}
    (hk : ∀ u v, k (u * v) = k u + k v + w (π u) (π v)) (hkr : k r = 0) :
    ∃ φ, IsPrimitive w φ := by
  have h1 : k 1 = 0 := by
    have h := hk 1 1
    rw [map_one, hl, one_mul] at h
    linarith
  have hπ1 : ∀ u ∈ π.ker, π u = 1 := fun u hu => hu
  let N : Subgroup (FreeGroup X) :=
    { carrier := {u | π u = 1 ∧ k u = 0}
      one_mem' := ⟨map_one π, h1⟩
      mul_mem' := fun {u v} hu hv => ⟨by rw [map_mul, hu.1, hv.1, one_mul],
        by rw [hk, hu.2, hv.2, hu.1, hl]; ring⟩
      inv_mem' := fun {u} hu => ⟨by rw [map_inv, hu.1, inv_one], by
        have h := hk u u⁻¹
        rw [mul_inv_cancel, h1, hu.2, hu.1, hl] at h
        linarith⟩ }
  have : N.Normal := ⟨fun u hu p => ⟨by rw [map_mul, map_mul, hu.1, mul_one, ← map_mul,
    mul_inv_cancel, map_one], by
      have h := hk p p⁻¹
      rw [mul_inv_cancel, h1] at h
      rw [hk, hk, hu.2, hu.1, hr, map_mul, hu.1, mul_one]
      linarith⟩⟩
  have hN : π.ker ≤ N := hker ▸ normalClosure_le_normal (Set.singleton_subset_iff.2
    ⟨hπ1 r (hker ▸ subset_normalClosure rfl), hkr⟩)
  choose σ hσ using hπ
  refine ⟨fun a => k (σ a), fun a b => ?_⟩
  have hu : (σ a * σ b)⁻¹ * σ (a * b) ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hσ, hσ, hσ, inv_mul_cancel]
  have h := hk (σ a * σ b) ((σ a * σ b)⁻¹ * σ (a * b))
  rw [mul_inv_cancel_left, (hN hu).2, hπ1 _ hu, hr, hk, hσ, hσ] at h
  simp only
  linarith

section Reversal

variable {g : ℕ}

/-- The handles backwards, each with its generators exchanged. -/
def reversalMap (g : ℕ) : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2) :=
  FreeGroup.map fun p => (p.1.rev, p.2.rev)

/-- It is an involution. -/
theorem reversalMap_reversalMap (u : FreeGroup (Fin g × Fin 2)) :
    reversalMap g (reversalMap g u) = u := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp [reversalMap]
  | inv_of x _ => simp [reversalMap]
  | mul u v hu hv => rw [map_mul, map_mul, hu, hv]

/-- It inverts the relator. -/
theorem reversalMap_orientableWord : reversalMap g (orientableWord g) = (orientableWord g)⁻¹ := by
  rw [orientableWord, map_list_prod, List.map_ofFn, List.prod_inv_reverse, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₁
  simp only [List.getElem_ofFn, List.getElem_reverse, Function.comp_apply, List.length_ofFn]
  rw [map_commutatorElement, commutatorElement_inv]
  simp only [reversalMap, FreeGroup.map.of, Fin.rev]
  congr 3 <;> (refine Fin.ext ?_; simp; omega)

variable {C : Type*} [Group C] {π : FreeGroup (Fin g × Fin 2) →* C} (hπ : Function.Surjective π)
  (hker : π.ker = normalClosure {orientableWord g})

include hπ hker in
/-- **An orientable surface group has a reversal.** -/
theorem exists_reversal : ∃ α : C ≃* C, ∀ u, α (π u) = π (reversalMap g u) := by
  have hle : π.ker ≤ (π.comp (reversalMap g)).ker := by
    conv_lhs => rw [hker]
    refine normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, reversalMap_orientableWord,
      map_inv, MonoidHom.mem_ker.1 (hker ▸ subset_normalClosure rfl), inv_one]
  let f : C →* C := π.liftOfSurjective hπ ⟨_, hle⟩
  have hf : ∀ u, f (π u) = π (reversalMap g u) := fun u =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_, hle⟩ _
  refine ⟨f.toMulEquiv f ?_ ?_, hf⟩ <;>
    · refine MonoidHom.ext fun a => ?_
      obtain ⟨u, rfl⟩ := hπ a
      rw [MonoidHom.comp_apply, hf, hf, reversalMap_reversalMap, MonoidHom.id_apply]

/-- The two coordinates of homomorphisms to the integers on free generators. -/
theorem exists_heisenberg_cup {X : Type*} {C : Type*} [Group C] (π : FreeGroup X →* C)
    (c e : C →* Multiplicative ℤ) :
    ∃ k : FreeGroup X → ℤ, ∀ u v, k (u * v) = k u + k v + cup c e (π u) (π v) := by
  obtain ⟨k, hk⟩ := SurfaceDegree.exists_heisenberg (MonoidHom.mk'
    (fun u => Multiplicative.ofAdd ((c (π u)).toAdd, (e (π u)).toAdd))
    fun u w => by simp [← ofAdd_add])
  exact ⟨k, hk⟩

variable {T U : List (List ℕ)} {s : List Bool} {l : ℕ → ℕ → C} (hb : boundsTest T s U = true)
  (hl : IsLabelling U l)

include hπ hker hb hl in
/-- **A reversal negates the pairing.** -/
theorem cupPairing_comp_reversal {α : C →* C} (hα : ∀ u, α (π u) = π (reversalMap g u))
    (c e : C →* Multiplicative ℤ) :
    cupPairing T s U l (c.comp α) (e.comp α) = -cupPairing T s U l c e := by
  obtain ⟨k, hk⟩ := exists_heisenberg_cup π c e
  have hr : π (orientableWord g) = 1 :=
    MonoidHom.mem_ker.1 (by rw [hker]; exact subset_normalClosure rfl)
  have hk1 : k 1 = 0 := by
    have h := hk 1 1
    simp [cup] at h
    omega
  have hneg : k (orientableWord g)⁻¹ = -k (orientableWord g) := by
    have h := hk (orientableWord g) (orientableWord g)⁻¹
    rw [mul_inv_cancel, hk1, hr] at h
    simp [cup] at h
    omega
  obtain ⟨φ, hφ⟩ := exists_isPrimitive_of_relator hπ hker
    (w := fun a b => ((cup (c.comp α) (e.comp α) a b + cup c e a b : ℤ) : ℚ))
    (k := fun u => ((k (reversalMap g u) + k u : ℤ) : ℚ))
    (fun a => by simp [cup]) (fun a => by simp [cup])
    (fun u v => by
      rw [map_mul, hk, hk, ← hα, ← hα]
      simp only [cup, MonoidHom.comp_apply]
      push_cast
      ring)
    (by rw [reversalMap_orientableWord, hneg]; simp)
  have h := chainValue_eq_of_primitive (w := fun a b => -cup c e a b)
    (w' := cup (c.comp α) (e.comp α)) (φ := φ) hb hl fun a b => by
      rw [hφ a b]
      push_cast
      ring
  rw [cupPairing, h, cupPairing, chainValue, chainValue]
  induction signedFaces T s with
  | nil => simp [chainEval]
  | cons q C ih =>
    simp only [chainEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases U.any fun v => decide (v = q.1)
    · simp
    · simp; ring

end Reversal

/-- **The transfer of a homomorphism from a subgroup of index two**: on the subgroup it is the sum
over the two conjugates. -/
theorem exists_transfer_of_index_two {S A : Type*} [Group S] [CommGroup A] {F : Subgroup S}
    (hF : F.index = 2) {a : S} (ha : a ∉ F) {τ : F →* F}
    (hτ : ∀ f : F, (τ f : S) = a * f * a⁻¹) (e : F →* A) :
    ∃ E : S →* A, ∀ f : F, E f = e f * e (τ f) := by
  classical
  have hmem : ∀ x, x ∈ F ∨ x * a⁻¹ ∈ F := fun x => by
    by_cases hx : x ∈ F
    · exact Or.inl hx
    · exact Or.inr ((Subgroup.mul_mem_iff_of_index_two hF).2
        (iff_of_false hx fun h => ha (by simpa using F.inv_mem h)))
  have : F.Normal := Subgroup.normal_of_index_eq_two hF
  have hsq : a * a ∈ F := (Subgroup.mul_mem_iff_of_index_two hF).2 Iff.rfl
  let q : F := ⟨a * a, hsq⟩
  have hq : τ q = q := Subtype.ext (by rw [hτ]; simp [q]; group)
  have hττ : ∀ f : F, e (τ (τ f)) = e f := fun f => by
    rw [show τ (τ f) = q * f * q⁻¹ from Subtype.ext (by rw [hτ, hτ]; simp [q]; group),
      map_mul, map_mul, map_inv, mul_comm (e q), mul_inv_cancel_right]
  -- the transfer of `e`
  let E : S → A := fun x =>
    if hx : x ∈ F then e ⟨x, hx⟩ * e (τ ⟨x, hx⟩)
    else if hx' : x * a⁻¹ ∈ F then e ⟨_, hx'⟩ * e (τ ⟨_, hx'⟩) * e q else 1
  have hin : ∀ f : F, E f = e f * e (τ f) := fun f => by simp [E, f.2]
  have hout : ∀ f : F, E (f * a) = e f * e (τ f) * e q := fun f => by
    have h' : (f : S) * a ∉ F := fun h => ha (by simpa using F.mul_mem (F.inv_mem f.2) h)
    simp [E, h', f.2]
  have hcoset : ∀ x : S, (∃ f : F, x = f) ∨ ∃ f : F, x = f * a := fun x =>
    (hmem x).imp (fun h => ⟨⟨x, h⟩, rfl⟩) fun h => ⟨⟨_, h⟩, by simp⟩
  let e' : S →* A := MonoidHom.mk' E fun x y => by
    rcases hcoset x with ⟨f, rfl⟩ | ⟨f, rfl⟩ <;> rcases hcoset y with ⟨f', rfl⟩ | ⟨f', rfl⟩
    · rw [← Subgroup.coe_mul, hin, hin, hin, map_mul, map_mul, map_mul]
      exact mul_mul_mul_comm _ _ _ _
    · rw [← mul_assoc, ← Subgroup.coe_mul, hout, hin, hout, map_mul, map_mul, map_mul,
        mul_mul_mul_comm (e f), mul_assoc (e f * _)]
    · have : (f : S) * a * f' = ((f * τ f' : F) : S) * a := by
        rw [Subgroup.coe_mul, hτ]; group
      rw [this, hout, hin, hout, map_mul, map_mul, map_mul, hττ]
      simp only [mul_comm, mul_left_comm]
    · have : (f : S) * a * (f' * a) = ((f * τ f' * q : F) : S) := by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, hτ]; simp [q]; group
      rw [this, hin, hout, hout, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hττ, hq]
      simp only [mul_comm, mul_left_comm]
  exact ⟨e', fun f => hin f⟩

/-- **The deck automorphism of an index two subgroup has sign `-1`**, when restrictions pair to
zero, one of them being nondegenerate. -/
theorem eq_neg_one_of_index_two {S : Type*} [Group S] {F : Subgroup S} (hF : F.index = 2)
    {a : S} (ha : a ∉ F)
    (ω : (F →* Multiplicative ℤ) → (F →* Multiplicative ℤ) → ℤ)
    (hadd : ∀ c e e', ω c (e * e') = ω c e + ω c e')
    (hzero : ∀ c e : S →* Multiplicative ℤ, ω (c.comp F.subtype) (e.comp F.subtype) = 0)
    {τ : F →* F} (hτ : ∀ f : F, (τ f : S) = a * f * a⁻¹) {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hτω : ∀ c e, ω (c.comp τ) (e.comp τ) = d * ω c e)
    (hne : ∃ (c : S →* Multiplicative ℤ) (e : F →* Multiplicative ℤ),
      ω (c.comp F.subtype) e ≠ 0) : d = -1 := by
  obtain ⟨c, e, hce⟩ := hne
  refine hd.resolve_left fun h1 => hce ?_
  obtain ⟨e', he'⟩ := exists_transfer_of_index_two hF ha hτ e
  have hres : e'.comp F.subtype = e * e.comp τ := MonoidHom.ext fun f => he' f
  have hc : (c.comp F.subtype).comp τ = c.comp F.subtype := MonoidHom.ext fun f => by
    simp [hτ, mul_comm (c a)]
  have h2 := hzero c e'
  rw [hres, hadd] at h2
  have h3 := hτω (c.comp F.subtype) e
  rw [hc, h1, one_mul] at h3
  omega

/-- **Cocycles of all signed tetrahedra pair to zero.** -/
theorem pairing_eq_zero_of_cocycle {T U : List (List ℕ)} {s : List Bool}
    (hb : boundsTest T s U = true) {c e : ℕ → ℕ → ℤ}
    (hc : ∀ q ∈ signedFaces T s, coboundary c q.1 = 0)
    (he : ∀ q ∈ signedFaces T s, coboundary e q.1 = 0) : pairing T s U c e = 0 := by
  rw [pairing, chainEval_restrict hb, signedFaces]
  have key : ∀ i ∈ List.range T.length,
      chainEval (tetraFaces (T.getD i []) (s.getD i false)) (cupValue c e) = 0 := fun i hi => by
    have hmem : ∀ q ∈ tetraFaces (T.getD i []) (s.getD i false), q ∈ signedFaces T s :=
      fun q hq => List.mem_flatMap.2 ⟨i, hi, hq⟩
    simp only [tetraFaces, List.forall_mem_cons] at hmem
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hmem
    have a₁ := hc _ h₁
    have a₄ := hc _ h₄
    have b₁ := he _ h₁
    have b₄ := he _ h₄
    simp only [coboundary, List.getD_cons_zero, List.getD_cons_succ] at a₁ a₄ b₁ b₄
    cases s.getD i false <;>
      simp only [chainEval, tetraFaces, cupValue, signOf, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, cond_true, cond_false, Bool.not_true, Bool.not_false,
        List.getD_cons_zero, List.getD_cons_succ]
    · linear_combination -(e ((T.getD i []).getD 2 0) ((T.getD i []).getD 3 0)) * a₄ +
        c ((T.getD i []).getD 0 0) ((T.getD i []).getD 1 0) * b₁
    · linear_combination e ((T.getD i []).getD 2 0) ((T.getD i []).getD 3 0) * a₄ -
        c ((T.getD i []).getD 0 0) ((T.getD i []).getD 1 0) * b₁
  generalize List.range T.length = L at key ⊢
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.flatMap_cons, chainEval_append, key i List.mem_cons_self, zero_add]
    exact ih fun j hj => key j (List.mem_cons_of_mem i hj)

end LowDimensionalTopology.BoundarySign
