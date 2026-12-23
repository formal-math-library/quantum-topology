import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StellarSymbols
import Canon.Published3.StateSum.PachnerIdentities
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

/-!
# Weights with the identities of the Pachner moves, twice

`Canon.RobertsDouble.IsMoveSystem w h t K` says that the weights `w`, `h`, `t` of edges, triangles
and tetrahedra satisfy the identities of the two Pachner moves for all colours, where the sum over a
new vertex in a tetrahedron is `K` times the weight of the tetrahedron.  Officially,
`Published3.StateSumWeights.IsMoveInvariant` has a factor `κ` for a vertex: the weight of a
tetrahedron is `κ` times the sum over a new vertex.  It asks for the identities only when no
triangle on the boundary has the weight zero.

The weights `w`, `h`, `t` of the proofs are three functions, and their symmetries are part of the
condition.  Officially the symmetries belong to the weights, `Published3.StateSumWeights`.

The two conditions differ in two points and in nothing else.

* The official one does not restrict the weight of a tetrahedron that has a face of weight zero, as
  such a tetrahedron never contributes to a state sum.  In the proofs this weight is zero.
* The factors `κ` and `K` are inverse to each other on the weights of the tetrahedra.  Every `K`
  that is not a zero divisor has an inverse in the ring of fractions.  A zero divisor may have none,
  and then no official factor exists.

## Main results

* `Published3.Links.MoveSystem.exists_weights`: functions with the condition of the proofs are
  official weights.
* `Published3.Links.MoveSystem.isMoveSystem_iff`: for all weights and every `K` that is not a zero
  divisor, the condition of the proofs is the official one with the factor `1 / K`, together with
  the weight zero for tetrahedra that have a face of weight zero.
* `Published3.Links.MoveSystem.isMoveSystem_inv_iff`: the same for a unit `K`, without fractions.
* `Published3.Links.MoveSystem.isMoveInvariant_iff_of_isMoveSystem`: for weights with the condition
  of the proofs and any `K`, the official factors are the inverses of `K` on the tetrahedra.
* `Published3.Links.MoveSystem.isMoveInvariant_iff`: conversely, the official condition for all
  weights and all factors in terms of the condition of the proofs.
* `Published3.Links.MoveSystem.exists_isMoveInvariant_not_isMoveSystem`,
  `Published3.Links.MoveSystem.exists_isMoveSystem_not_isMoveInvariant`: examples for the two
  differences.
-/

open Canon.RobertsDouble (IsMoveSystem)

namespace Published3.Links.MoveSystem

variable {R J : Type*} [CommRing R] [Fintype J] {W : StateSumWeights R J} {κ K : R}

/-- Functions with the condition of the proofs are the weights of edges, triangles and tetrahedra in
the official sense. -/
theorem exists_weights {w : J → R} {h : J → J → J → R} {t : J → J → J → J → J → J → R}
    (H : IsMoveSystem w h t K) :
    ∃ W : StateSumWeights R J, W.edge = w ∧ W.triangle = h ∧ W.tetrahedron = t :=
  ⟨⟨w, h, t, fun _ _ _ => (H.h_swap ..).symm, fun _ _ _ => (H.h_swap12 ..).symm,
    fun _ _ _ _ _ _ => (H.t_swap12 ..).symm, fun _ _ _ _ _ _ => (H.t_swap01 ..).symm,
    fun i j k l m n => by rw [H.t_swap23 i j, H.t_swap01 i n]⟩, rfl, rfl, rfl⟩

section Proofs

variable (H : IsMoveSystem W.edge W.triangle W.tetrahedron K)
include H

/-- The sum over a new vertex in a tetrahedron, in the form of the official identity. -/
theorem newVertex_sum (i j k l m n : J) :
    ∑ a, ∑ b, ∑ c, ∑ d, W.edge a * W.edge b * W.edge c * W.edge d *
        (W.triangle i a b * W.triangle j a c * W.triangle k b c *
          W.triangle l c d * W.triangle m b d * W.triangle n a d) *
        (W.tetrahedron i j k c b a * W.tetrahedron i n m d b a *
          W.tetrahedron j n l d c a * W.tetrahedron k m l d c b) =
      K * W.tetrahedron i j k l m n := by
  rw [← H.tetrahedronVertex i j n k m l]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- The sum over a new vertex in a tetrahedron contains the weight of each face, by the identity of
the 2–3 move for the tetrahedron and a new one at the face.  So `K` annihilates the weight of a
tetrahedron that has a face of weight zero. -/
theorem mul_tetrahedron_eq_zero {i j k : J} (h : W.triangle i j k = 0) (l m n : J) :
    K * W.tetrahedron i j k l m n = 0 := by
  rw [← newVertex_sum H]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => ?_
  calc _ = W.edge a * W.edge b * W.edge c * (W.tetrahedron i j k c b a *
        (W.triangle i a b * W.triangle j a c * W.triangle k b c)) * ∑ d, W.edge d *
          (W.tetrahedron i n m d b a * W.tetrahedron j n l d c a * W.tetrahedron k m l d c b *
            (W.triangle n a d * W.triangle m b d * W.triangle l c d)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = 0 := by rw [H.pentagon i j n a k m b l c, h, mul_zero, mul_zero]

end Proofs

section Official

variable (h0 : ∀ i j k l m n, W.triangle i j k = 0 → W.tetrahedron i j k l m n = 0)
include h0

omit [Fintype J] in
/-- If a tetrahedron has the weight zero whenever the triangle of its first three edges has it, then
also whenever another face has it. -/
theorem tetrahedron_eq_zero {i j k l m n : J} (h : W.triangle i j k = 0 ∨ W.triangle i m n = 0 ∨
    W.triangle j l n = 0 ∨ W.triangle k l m = 0) : W.tetrahedron i j k l m n = 0 := by
  rcases h with h | h | h | h
  · exact h0 _ _ _ _ _ _ h
  · rw [← W.tetrahedron_flip]
    exact h0 _ _ _ _ _ _ h
  · rw [← W.tetrahedron_swap, ← W.tetrahedron_flip]
    exact h0 _ _ _ _ _ _ h
  · rw [← W.tetrahedron_swap', ← W.tetrahedron_swap, ← W.tetrahedron_flip]
    exact h0 _ _ _ _ _ _ h

/-- Then the official identity of the 1–4 move holds for all colours. -/
theorem tetrahedron_eq (H : W.IsMoveInvariant κ) (i j k l m n : J) : W.tetrahedron i j k l m n =
    κ * ∑ a, ∑ b, ∑ c, ∑ d, W.edge a * W.edge b * W.edge c * W.edge d *
        (W.triangle i a b * W.triangle j a c * W.triangle k b c *
          W.triangle l c d * W.triangle m b d * W.triangle n a d) *
        (W.tetrahedron i j k c b a * W.tetrahedron i n m d b a *
          W.tetrahedron j n l d c a * W.tetrahedron k m l d c b) := by
  have hs := W.triangle_swap'
  have hz {i j k l m n} := tetrahedron_eq_zero h0 (i := i) (j := j) (k := k) (l := l) (m := m)
    (n := n)
  by_cases h : W.triangle i j k = 0 ∨ W.triangle i m n = 0 ∨ W.triangle j l n = 0 ∨
    W.triangle k l m = 0
  · rw [hz h]
    refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => mul_eq_zero_of_right _ ?_)).symm
    rcases h with h | h | h | h
    · rw [hz (.inl h), zero_mul, zero_mul, zero_mul]
    · rw [hz (i := i) (j := n) (.inl ((hs _ _ _).trans h)), mul_zero, zero_mul, zero_mul]
    · rw [hz (i := j) (j := n) (k := l) (.inl ((hs _ _ _).trans h)), mul_zero, zero_mul]
    · rw [hz (i := k) (j := m) (.inl ((hs _ _ _).trans h)), mul_zero]
  · simp only [not_or] at h
    exact H.isOneFour i j k l m n h.1 h.2.1 h.2.2.1 h.2.2.2

end Official

/-- The two conditions agree for all factors `κ` and `K` that are inverse to each other on the
weights of the tetrahedra. -/
theorem isMoveSystem_iff_of_mul_eq
    (hK : ∀ i j k l m n, κ * (K * W.tetrahedron i j k l m n) = W.tetrahedron i j k l m n) :
    IsMoveSystem W.edge W.triangle W.tetrahedron K ↔ W.IsMoveInvariant κ ∧
      ∀ i j k l m n, W.triangle i j k = 0 → W.tetrahedron i j k l m n = 0 := by
  constructor
  · intro H
    refine ⟨⟨fun i j k l m n l' m' n' _ _ _ _ _ _ => ?_, fun i j k l m n _ _ _ _ => ?_⟩,
      fun i j k l m n h => ?_⟩
    · rw [mul_comm, ← H.pentagon i j n n' k m m' l l']
      exact Finset.sum_congr rfl fun s _ => by ring
    · rw [newVertex_sum H, hK]
    · rw [← hK, mul_tetrahedron_eq_zero H h, mul_zero]
  · rintro ⟨H, h0⟩
    have hs := W.triangle_swap'
    have hz {i j k l m n} := tetrahedron_eq_zero h0 (i := i) (j := j) (k := k) (l := l) (m := m)
      (n := n)
    refine ⟨fun a b c => by rw [← W.triangle_swap a, hs], fun a b c => (W.triangle_swap a b c).symm,
      fun a b c d e f => (W.tetrahedron_swap' a b c d e f).symm,
      fun a b c d e f => (W.tetrahedron_swap a b c d e f).symm,
      fun a b c d e f => by rw [← W.tetrahedron_flip a b, W.tetrahedron_swap'],
      fun e01 e02 e03 e04 e12 e13 e14 e23 e24 => ?_, fun e01 e02 e03 e12 e13 e23 => ?_⟩
    · by_cases h : W.triangle e01 e13 e03 ≠ 0 ∧ W.triangle e02 e23 e03 ≠ 0 ∧
        W.triangle e12 e23 e13 ≠ 0 ∧ W.triangle e01 e14 e04 ≠ 0 ∧ W.triangle e02 e24 e04 ≠ 0 ∧
        W.triangle e12 e24 e14 ≠ 0
      · rw [mul_comm, H.isTwoThree e01 e02 e12 e23 e13 e03 e24 e14 e04 h.1 h.2.1 h.2.2.1 h.2.2.2.1
          h.2.2.2.2.1 h.2.2.2.2.2]
        exact Finset.sum_congr rfl fun x _ => by ring
      · simp only [not_and_or, not_not] at h
        rcases h with h | h | h | h | h | h <;>
          simp [hz (.inl ((hs _ _ _).trans h)), hz (.inr (.inl h)), hz (.inr (.inr (.inl h))),
            hz (.inr (.inr (.inr h)))]
    · rw [tetrahedron_eq h0 H e01 e02 e12 e23 e13 e03]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      nth_rw 1 [← hK e01 e02 e12 c b a]
      ring

/-- **The two conditions agree for an invertible factor**, up to the weights of the tetrahedra that
have a face of weight zero. -/
theorem isMoveSystem_inv_iff {κ : Rˣ} :
    IsMoveSystem W.edge W.triangle W.tetrahedron (κ⁻¹ : Rˣ) ↔ W.IsMoveInvariant κ ∧
      ∀ i j k l m n, W.triangle i j k = 0 → W.tetrahedron i j k l m n = 0 :=
  isMoveSystem_iff_of_mul_eq fun _ _ _ _ _ _ => κ.mul_inv_cancel_left _

/-- The weights `W` as elements of another ring. -/
def mapWeights {S J : Type*} [CommRing S] (f : R →+* S) (W : StateSumWeights R J) :
    StateSumWeights S J where
  edge i := f (W.edge i)
  triangle i j k := f (W.triangle i j k)
  tetrahedron i j k l m n := f (W.tetrahedron i j k l m n)
  triangle_swap _ _ _ := congrArg f (W.triangle_swap ..)
  triangle_swap' _ _ _ := congrArg f (W.triangle_swap' ..)
  tetrahedron_swap _ _ _ _ _ _ := congrArg f (W.tetrahedron_swap ..)
  tetrahedron_swap' _ _ _ _ _ _ := congrArg f (W.tetrahedron_swap' ..)
  tetrahedron_flip _ _ _ _ _ _ := congrArg f (W.tetrahedron_flip ..)

/-- The condition of the proofs may be checked in a larger ring. -/
theorem isMoveSystem_mapWeights_iff {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) :
    IsMoveSystem (mapWeights f W).edge (mapWeights f W).triangle (mapWeights f W).tetrahedron
      (f K) ↔ IsMoveSystem W.edge W.triangle W.tetrahedron K := by
  refine ⟨fun H => ⟨fun _ _ _ => hf (H.h_rotate ..), fun _ _ _ => hf (H.h_swap ..),
    fun _ _ _ _ _ _ => hf (H.t_swap01 ..), fun _ _ _ _ _ _ => hf (H.t_swap12 ..),
    fun _ _ _ _ _ _ => hf (H.t_swap23 ..),
    fun e01 e02 e03 e04 e12 e13 e14 e23 e24 => hf ?_, fun e01 e02 e03 e12 e13 e23 => hf ?_⟩,
    fun H => ⟨fun _ _ _ => congrArg f (H.h_rotate ..), fun _ _ _ => congrArg f (H.h_swap ..),
    fun _ _ _ _ _ _ => congrArg f (H.t_swap01 ..), fun _ _ _ _ _ _ => congrArg f (H.t_swap12 ..),
    fun _ _ _ _ _ _ => congrArg f (H.t_swap23 ..),
    fun e01 e02 e03 e04 e12 e13 e14 e23 e24 => ?_, fun e01 e02 e03 e12 e13 e23 => ?_⟩⟩
  · simpa [mapWeights] using H.pentagon e01 e02 e03 e04 e12 e13 e14 e23 e24
  · simpa [mapWeights] using H.tetrahedronVertex e01 e02 e03 e12 e13 e23
  · simpa [mapWeights] using congrArg f (H.pentagon e01 e02 e03 e04 e12 e13 e14 e23 e24)
  · simpa [mapWeights] using congrArg f (H.tetrahedronVertex e01 e02 e03 e12 e13 e23)

/-- **The two conditions agree.**  For all weights and every factor `K` that is not a zero divisor,
the condition of the proofs holds exactly if the official condition holds with the factor `1 / K` in
the ring of fractions and every tetrahedron that has a face of weight zero has the weight zero. -/
theorem isMoveSystem_iff (K : nonZeroDivisors R) :
    IsMoveSystem W.edge W.triangle W.tetrahedron (K : R) ↔
      (mapWeights (algebraMap R (FractionRing R)) W).IsMoveInvariant
        (IsLocalization.mk' (FractionRing R) 1 K) ∧
      ∀ i j k l m n, W.triangle i j k = 0 → W.tetrahedron i j k l m n = 0 := by
  have hf := IsFractionRing.injective R (FractionRing R)
  rw [← isMoveSystem_mapWeights_iff hf, isMoveSystem_iff_of_mul_eq
    (κ := IsLocalization.mk' (FractionRing R) 1 K)]
  · simp only [mapWeights, map_eq_zero_iff _ hf]
  · intro i j k l m n
    rw [← mul_assoc, IsLocalization.mk'_spec, map_one, one_mul]

/-- For weights with the condition of the proofs, with any factor `K`, the official condition holds
with the factor `κ` exactly if `κ` is inverse to `K` on the weights of the tetrahedra. -/
theorem isMoveInvariant_iff_of_isMoveSystem
    (H : IsMoveSystem W.edge W.triangle W.tetrahedron K) : (W.IsMoveInvariant κ ∧
        ∀ i j k l m n, W.triangle i j k = 0 → W.tetrahedron i j k l m n = 0) ↔
      ∀ i j k l m n, κ * (K * W.tetrahedron i j k l m n) = W.tetrahedron i j k l m n :=
  ⟨fun h i j k l m n => by rw [← newVertex_sum H, ← tetrahedron_eq h.2 h.1],
    fun h => (isMoveSystem_iff_of_mul_eq h).1 H⟩

/-- If the official condition holds with the factor `κ`, then `κ` has an inverse on the weights of
the tetrahedra, by Nakayama's lemma. -/
theorem exists_mul_eq (H : W.IsMoveInvariant κ)
    (h0 : ∀ i j k l m n, W.triangle i j k = 0 → W.tetrahedron i j k l m n = 0) :
    ∃ K : R, ∀ i j k l m n, κ * (K * W.tetrahedron i j k l m n) = W.tetrahedron i j k l m n := by
  let t : J × J × J × J × J × J → R := fun ⟨i, j, k, l, m, n⟩ => W.tetrahedron i j k l m n
  have ht (i j k l m n : J) : W.tetrahedron i j k l m n ∈ Ideal.span (Set.range t) :=
    Ideal.subset_span ⟨(i, j, k, l, m, n), rfl⟩
  obtain ⟨r, hr, h⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {κ}) (Ideal.span (Set.range t)) (Submodule.fg_span (Set.finite_range t)) <| by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨⟨i, j, k, l, m, n⟩, rfl⟩
      change W.tetrahedron i j k l m n ∈ _
      rw [tetrahedron_eq h0 H]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self κ) <| sum_mem fun a _ =>
        sum_mem fun b _ => sum_mem fun c _ => sum_mem fun d _ =>
          Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (ht _ _ _ _ _ _))
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hr
  refine ⟨-a, fun i j k l m n => ?_⟩
  have := h _ (ht i j k l m n)
  rw [smul_eq_mul, ← sub_add_cancel r 1, ← ha] at this
  linear_combination -this

/-- The official condition does not restrict the weights of the tetrahedra that have a face of
weight zero. -/
theorem isMoveInvariant_congr {V : StateSumWeights R J} (he : V.edge = W.edge)
    (hf : V.triangle = W.triangle)
    (ht : ∀ i j k l m n, W.triangle i j k ≠ 0 → W.triangle i m n ≠ 0 → W.triangle j l n ≠ 0 →
      W.triangle k l m ≠ 0 → V.tetrahedron i j k l m n = W.tetrahedron i j k l m n)
    (H : W.IsMoveInvariant κ) : V.IsMoveInvariant κ := by
  have hs := W.triangle_swap'
  have hc {c x y : R} (h : c ≠ 0 → x = y) : c * x = c * y := by
    by_cases h0 : c = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [h h0]
  constructor <;> (try unfold StateSumWeights.IsOneFour) <;> rw [he, hf]
  · intro i j k l m n l' m' n' a₁ a₂ a₃ a₄ a₅ a₆
    refine (hc fun h => ?_).trans <| (H.isTwoThree i j k l m n l' m' n' a₁ a₂ a₃ a₄ a₅ a₆).trans <|
      Finset.sum_congr rfl fun s _ => hc fun h => ?_
    · exact congrArg₂ _ (ht _ _ _ _ _ _ h a₁ a₂ a₃) (ht _ _ _ _ _ _ h a₄ a₅ a₆)
    · have b := right_ne_zero_of_mul h
      have b₁ := left_ne_zero_of_mul (left_ne_zero_of_mul b)
      have b₂ := right_ne_zero_of_mul (left_ne_zero_of_mul b)
      have b₃ := right_ne_zero_of_mul b
      rw [← hs] at a₁ a₂ a₃ b₁ b₂ b₃
      exact (congrArg₂ _ (congrArg₂ _ (ht _ _ _ _ _ _ a₁ a₄ b₃ b₂) (ht _ _ _ _ _ _ a₂ a₅ b₃ b₁))
        (ht _ _ _ _ _ _ a₃ a₆ b₂ b₁)).symm
  · intro i j k l m n a₁ a₂ a₃ a₄
    refine (ht _ _ _ _ _ _ a₁ a₂ a₃ a₄).trans <| (H.isOneFour i j k l m n a₁ a₂ a₃ a₄).trans <|
      congrArg _ <| Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hc fun h => ?_
    have b₆ := right_ne_zero_of_mul (right_ne_zero_of_mul h)
    have h := left_ne_zero_of_mul (right_ne_zero_of_mul h)
    have b₅ := right_ne_zero_of_mul h
    have b₄ := right_ne_zero_of_mul (left_ne_zero_of_mul h)
    have h := left_ne_zero_of_mul (left_ne_zero_of_mul h)
    have b₃ := right_ne_zero_of_mul h
    have b₂ := right_ne_zero_of_mul (left_ne_zero_of_mul h)
    have b₁ := left_ne_zero_of_mul (left_ne_zero_of_mul h)
    rw [← hs] at a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅ b₆
    exact (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (ht _ _ _ _ _ _ a₁ b₁ b₂ b₃)
      (ht _ _ _ _ _ _ a₂ b₁ b₆ b₅)) (ht _ _ _ _ _ _ a₃ b₂ b₆ b₄)) (ht _ _ _ _ _ _ a₄ b₃ b₅ b₄)).symm

open Classical in
/-- The weights `W`, with the weight zero for every tetrahedron that has a face of weight zero. -/
noncomputable def properWeights {J : Type*} (W : StateSumWeights R J) : StateSumWeights R J :=
  { W with
    tetrahedron := fun i j k l m n =>
      if W.triangle i j k = 0 ∨ W.triangle i m n = 0 ∨ W.triangle j l n = 0 ∨ W.triangle k l m = 0
      then 0 else W.tetrahedron i j k l m n
    tetrahedron_swap := fun i j k l m n => if_congr (by
      rw [W.triangle_swap i j k, W.triangle_swap' k l m]
      tauto) rfl (W.tetrahedron_swap ..)
    tetrahedron_swap' := fun i j k l m n => if_congr (by
      rw [W.triangle_swap' i j k, W.triangle_swap' i m n]
      tauto) rfl (W.tetrahedron_swap' ..)
    tetrahedron_flip := fun i j k l m n => if_congr (by
      rw [W.triangle_swap l m k, W.triangle_swap' l k m, W.triangle_swap k l m,
        W.triangle_swap l n j, W.triangle_swap' l j n, W.triangle_swap j l n]
      tauto) rfl (W.tetrahedron_flip ..) }

/-- **The official condition in terms of that of the proofs.**  For all weights and every `κ` the
official condition holds exactly if the condition of the proofs holds, for the weights in which
every tetrahedron with a face of weight zero has the weight zero, with a factor `K` that is inverse
to `κ` on the weights of the tetrahedra. -/
theorem isMoveInvariant_iff : W.IsMoveInvariant κ ↔
    ∃ K, IsMoveSystem W.edge W.triangle (properWeights W).tetrahedron K ∧
      ∀ i j k l m n, κ * (K * (properWeights W).tetrahedron i j k l m n) =
        (properWeights W).tetrahedron i j k l m n := by
  have key (i j k l m n : J) (a₁ : W.triangle i j k ≠ 0) (a₂ : W.triangle i m n ≠ 0)
      (a₃ : W.triangle j l n ≠ 0) (a₄ : W.triangle k l m ≠ 0) :
      (properWeights W).tetrahedron i j k l m n = W.tetrahedron i j k l m n :=
    if_neg (by simp [a₁, a₂, a₃, a₄])
  constructor
  · intro H
    have H' : (properWeights W).IsMoveInvariant κ := isMoveInvariant_congr (W := W) rfl rfl key H
    have h0 (i j k l m n : J) (h : W.triangle i j k = 0) :
        (properWeights W).tetrahedron i j k l m n = 0 := if_pos (.inl h)
    obtain ⟨K, hK⟩ := exists_mul_eq H' h0
    exact ⟨K, (isMoveSystem_iff_of_mul_eq (W := properWeights W) hK).2 ⟨H', h0⟩, hK⟩
  · rintro ⟨K, H, hK⟩
    exact isMoveInvariant_congr (W := properWeights W) rfl rfl
      (fun i j k l m n a₁ a₂ a₃ a₄ => (key i j k l m n a₁ a₂ a₃ a₄).symm)
      ((isMoveSystem_iff_of_mul_eq (W := properWeights W) hK).1 H).1

/-- The official condition does not make the weight of a tetrahedron zero if its faces have the
weight zero: one colour, whose triangles have the weight zero and whose tetrahedra do not. -/
theorem exists_isMoveInvariant_not_isMoveSystem : ∃ W : StateSumWeights ℚ Unit,
    W.IsMoveInvariant 1 ∧ ¬ IsMoveSystem W.edge W.triangle W.tetrahedron 1 := by
  refine ⟨⟨fun _ => 1, fun _ _ _ => 0, fun _ _ _ _ _ _ => 1, by simp, by simp, by simp, by simp,
    by simp⟩, ?_, fun H => ?_⟩
  · constructor <;> intros <;> simp_all [StateSumWeights.IsOneFour]
  · simpa using H.tetrahedronVertex () () () () () ()

/-- The condition of the proofs may hold with a factor `K` that has no inverse on the weights of the
tetrahedra: in characteristic two the weights of gauge theory with the group of two elements satisfy
it with `K = 2 = 0`, and the official condition holds with no factor at all. -/
theorem exists_isMoveSystem_not_isMoveInvariant : ∃ W : StateSumWeights (ZMod 2) (ZMod 2),
    IsMoveSystem W.edge W.triangle W.tetrahedron 0 ∧ ∀ κ, ¬ W.IsMoveInvariant κ := by
  refine ⟨⟨fun _ => 1, fun i j k => if i + j + k = 0 then 1 else 0, fun i j k l m n =>
    if i + j + k = 0 ∧ i + m + n = 0 ∧ j + l + n = 0 then 1 else 0, by decide, by decide, by decide,
    by decide, by decide⟩, ?_, fun κ H => ?_⟩
  · constructor <;> decide +kernel
  · have := H.isOneFour 0 0 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
    clear H
    revert κ
    decide +kernel

end Published3.Links.MoveSystem
