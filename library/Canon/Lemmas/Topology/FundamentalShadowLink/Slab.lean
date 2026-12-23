/-
The slabs at the corners of truncated tetrahedra.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Squeeze

/-!
# Slabs at the corners of a block

The slab at the corner `0` of a block is moved to the other corners by permutations of the
coordinates.

## Main results

* `FundamentalShadowLink.exists_permBlock_slab_eq`: the slab at a corner.
* `FundamentalShadowLink.squeeze_permBlock_slab`: squeezing moves the triangle at a corner to the
  other end of the slab.
-/

noncomputable section

open scoped unitInterval

namespace FundamentalShadowLink

variable {π : Equiv.Perm (Fin 4)}

/-- Permuting the coordinates twice. -/
theorem permBlock_mul (s t : Equiv.Perm (Fin 4)) (q : Block) :
    permBlock (s * t) q = permBlock s (permBlock t q) := rfl

/-- A permuted coordinate. -/
theorem permBlock_apply (s : Equiv.Perm (Fin 4)) (q : Block) (k : Fin 4) :
    (permBlock s q).1 (s k) = q.1 k :=
  congrArg q.1 (s.symm_apply_apply k)

/-- Permuting the coordinates is continuous. -/
theorem continuous_permBlock (s : Equiv.Perm (Fin 4)) : Continuous (permBlock s) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  exact (continuous_apply (s.symm k)).comp continuous_subtype_val

/-- Permuting the coordinates is injective. -/
theorem injective_permBlock (s : Equiv.Perm (Fin 4)) : Function.Injective (permBlock s) :=
  fun p q h => Subtype.ext (funext fun k => by rw [← permBlock_apply s p, h, permBlock_apply])

/-- The large coordinate in a slab. -/
theorem permBlock_slab_zero (π : Equiv.Perm (Fin 4)) (t : I) (w : stdSimplex ℝ (Fin 3)) :
    (permBlock π (slab t w)).1 (π 0) = (7 + t) / 12 :=
  permBlock_apply π _ 0

/-- The others. -/
theorem permBlock_slab_succ (π : Equiv.Perm (Fin 4)) (t : I) (w : stdSimplex ℝ (Fin 3))
    (k : Fin 3) : (permBlock π (slab t w)).1 (π k.succ) = (5 - t) / 12 * w.1 k :=
  permBlock_apply π _ k.succ

/-- A point of a slab lies on a face exactly over the boundary of the triangle. -/
theorem exists_permBlock_slab_eq_zero_iff {t : I} {w : stdSimplex ℝ (Fin 3)} :
    (∃ k, (permBlock π (slab t w)).1 k = 0) ↔ ∃ k, w.1 k = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨k, rfl⟩ := π.surjective k
    revert hk
    refine Fin.cases (fun hk => ?_) (fun k hk => ⟨k, ?_⟩) k
    · rw [permBlock_slab_zero] at hk
      linarith [t.2.1]
    · rw [permBlock_slab_succ] at hk
      exact (mul_eq_zero.1 hk).resolve_left (by linarith [t.2.2])
  · rintro ⟨k, hk⟩
    exact ⟨π k.succ, by rw [permBlock_slab_succ, hk, mul_zero]⟩

/-- Only one coordinate is large. -/
theorem eq_of_permBlock_slab {t : I} {w : stdSimplex ℝ (Fin 3)} {i : Fin 4}
    (h : 7 / 12 ≤ (permBlock π (slab t w)).1 i) : i = π 0 := by
  by_contra hi
  have h1 := apply_le_of_ne (permBlock π (slab t w)) hi
  rw [permBlock_slab_zero] at h1
  linarith [t.2.1]

/-- The slab at a corner. -/
theorem exists_permBlock_slab_eq {p : Block} (h : 7 / 12 ≤ p.1 (π 0)) :
    ∃ t w, permBlock π (slab t w) = p := by
  obtain ⟨t, w, h1⟩ := exists_slab_eq (p := permBlock π⁻¹ p) h
  exact ⟨t, w, h1 ▸ Subtype.ext (funext fun k => congrArg p.1 (π.apply_symm_apply k))⟩

/-- The triangle at a corner. -/
theorem exists_permBlock_slab_one_eq {p : Block} (h : p.1 (π 0) = 2 / 3) :
    ∃ w, permBlock π (slab 1 w) = p := by
  obtain ⟨t, w, rfl⟩ := exists_permBlock_slab_eq (π := π) (p := p) (by rw [h]; norm_num)
  rw [permBlock_slab_zero] at h
  obtain rfl : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith)
  exact ⟨w, rfl⟩

/-- Squeezing moves the triangle at a corner to the other end of the slab. -/
theorem squeeze_permBlock_slab {S : Set (Fin 4)} (h : π 0 ∈ S) (w : stdSimplex ℝ (Fin 3)) :
    squeeze S (permBlock π (slab 1 w)) = permBlock π (slab 0 w) := by
  have h1 : (permBlock π (slab 1 w)).1 (π 0) = 2 / 3 := by
    rw [permBlock_slab_zero]
    norm_num
  have h2 : 1 / 2 ≤ (permBlock π (slab 1 w)).1 (π 0) := by
    rw [h1]
    norm_num
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨k, rfl⟩ := π.surjective k
  refine Fin.cases ?_ (fun k => ?_) k
  · refine (squeezeFun_same _ h h2).trans ?_
    rw [h1, permBlock_slab_zero]
    norm_num
  · refine (squeezeFun_of_ne _ h h2 (π.injective.ne (Fin.succ_ne_zero k))).trans ?_
    rw [h1, permBlock_slab_succ, permBlock_slab_succ]
    norm_num
    ring

/-- The edges of the tetrahedron. -/
def blockEdges : Set Block := {p | ∃ i j, i ≠ j ∧ p.1 i = 0 ∧ p.1 j = 0}

/-- Squeezing keeps the edges. -/
theorem squeeze_mem_blockEdges_iff {S : Set (Fin 4)} {p : Block} :
    squeeze S p ∈ blockEdges ↔ p ∈ blockEdges := by
  show (∃ i j, _) ↔ ∃ i j, _
  simp only [squeeze_eq_zero_iff]

/-- In a slab the edges lie over the corners of the triangle. -/
theorem permBlock_slab_mem_blockEdges_iff {t : I} {w : stdSimplex ℝ (Fin 3)} :
    permBlock π (slab t w) ∈ blockEdges ↔ ∃ c, stdSimplex.vertex c = w := by
  have h0 : ∀ i, (permBlock π (slab t w)).1 i = 0 → ∃ a : Fin 3, i = π a.succ ∧ w.1 a = 0 := by
    intro i hi
    obtain ⟨i, rfl⟩ := π.surjective i
    revert hi
    refine Fin.cases (fun hi => ?_) (fun a hi => ⟨a, rfl, ?_⟩) i
    · rw [permBlock_slab_zero] at hi
      linarith [t.2.1]
    · rw [permBlock_slab_succ] at hi
      exact (mul_eq_zero.1 hi).resolve_left (by linarith [t.2.2])
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    obtain ⟨a, rfl, ha⟩ := h0 i hi
    obtain ⟨b, rfl, hb⟩ := h0 j hj
    have hab : a ≠ b := fun h => hij (h ▸ rfl)
    obtain ⟨c, hc⟩ :=
      (by decide : ∀ a b : Fin 3, a ≠ b → ∃ c, ∀ d, d ≠ c → d = a ∨ d = b) a b hab
    have hw : ∀ d, d ≠ c → w.1 d = 0 := fun d hd => by
      rcases hc d hd with rfl | rfl <;> assumption
    refine ⟨c, Subtype.ext (funext fun d => ?_)⟩
    show (Pi.single c (1 : ℝ) : Fin 3 → ℝ) d = w.1 d
    rw [Pi.single_apply]
    split_ifs with h
    · have h1 := w.2.2
      rw [Finset.sum_eq_single c (fun d _ => hw d) (by simp)] at h1
      rw [h, h1]
    · exact (hw d h).symm
  · rintro ⟨c, rfl⟩
    have h : ∀ a, a ≠ c → (permBlock π (slab t (stdSimplex.vertex c))).1 (π a.succ) = 0 := by
      intro a ha
      rw [permBlock_slab_succ]
      show _ * (Pi.single c (1 : ℝ) : Fin 3 → ℝ) a = 0
      rw [Pi.single_eq_of_ne ha, mul_zero]
    obtain ⟨h1, h2, h3⟩ :=
      (by decide : ∀ c : Fin 3, c + 1 ≠ c ∧ c + 2 ≠ c ∧ (c + 1).succ ≠ (c + 2).succ) c
    exact ⟨_, _, π.injective.ne h3, h _ h1, h _ h2⟩

end FundamentalShadowLink
