/-
The fusion data of the cyclic type and of the Klein type are data of modular extensions of
super vector spaces.
-/
import Canon.Lemmas.ModularExtension.Sixteen.CyclicData
import Canon.Lemmas.ModularExtension.Sixteen.KleinData
import Canon.Lemmas.ModularExtension.Sixteen.Model

/-!
# Pointed extension data

The pointed fusion data `TensorCat.Sixteen.groupF ω`, `TensorCat.Sixteen.groupR c` of a
normalised abelian 3-cocycle `(ω, c)` of absolute value one on a finite abelian group, with a
fermion `p`, satisfy `TensorCat.Sixteen.IsExtensionData` as soon as the double braiding
`c(s, t) c(t, s)` is non-degenerate and `p` is centralized by `0` and `p` only
(`TensorCat.Sixteen.groupExtensionData`).  The duals are the opposite elements: for a
normalised 3-cocycle the zigzag scalars `ω(s, -s, s)` and `ω(-s, s, -s)` are inverse to each
other (`TensorCat.Sixteen.cocycle_zigzag`).

This applies to the data of the cyclic type for `κ ^ 4 = -1`
(`TensorCat.Sixteen.cyclicExtensionData`) and of the Klein type for `κ ^ 4 = 1`
(`TensorCat.Sixteen.kleinExtensionData`), whose matrix models are therefore modular extensions
of super vector spaces of these types (`TensorCat.Sixteen.std` builds them).
-/

namespace TensorCat.Sixteen

open FSymbol

section Group

variable {G : Type} [AddCommGroup G] [DecidableEq G]

omit [DecidableEq G] in
/-- A normalised 3-cocycle without zeros on an abelian group is `1` when its first argument is
`0`. -/
theorem cocycle_zero_left {ω : G → G → G → ℂ}
    (h : ∀ s t u w, ω (s + t) u w * ω s t (u + w) = ω s t u * ω s (t + u) w * ω t u w)
    (h0 : ∀ s t u, ω s t u ≠ 0) (h1 : ∀ s t, ω s 0 t = 1) (u w : G) : ω 0 u w = 1 := by
  have h2 := h 0 0 u w
  rw [add_zero, zero_add, h1, h1, one_mul, mul_one] at h2
  exact mul_left_cancel₀ (h0 0 u w) (by rw [mul_one]; exact h2.symm)

omit [DecidableEq G] in
/-- A normalised 3-cocycle without zeros on an abelian group is `1` when its last argument is
`0`. -/
theorem cocycle_zero_right {ω : G → G → G → ℂ}
    (h : ∀ s t u w, ω (s + t) u w * ω s t (u + w) = ω s t u * ω s (t + u) w * ω t u w)
    (h0 : ∀ s t u, ω s t u ≠ 0) (h1 : ∀ s t, ω s 0 t = 1) (s t : G) : ω s t 0 = 1 := by
  have h2 := h s t 0 0
  rw [add_zero, add_zero, h1, h1, one_mul, mul_one] at h2
  exact mul_left_cancel₀ (h0 s t 0) (by rw [mul_one]; exact h2.symm)

omit [DecidableEq G] in
/-- For a normalised 3-cocycle without zeros on an abelian group, the zigzag scalars
`ω(s, -s, s)` and `ω(-s, s, -s)` are inverse to each other. -/
theorem cocycle_zigzag {ω : G → G → G → ℂ}
    (h : ∀ s t u w, ω (s + t) u w * ω s t (u + w) = ω s t u * ω s (t + u) w * ω t u w)
    (h0 : ∀ s t u, ω s t u ≠ 0) (h1 : ∀ s t, ω s 0 t = 1) (s : G) :
    ω s (-s) s * ω (-s) s (-s) = 1 := by
  have h2 := h s (-s) s (-s)
  rw [add_neg_cancel, neg_add_cancel, cocycle_zero_left h h0 h1, cocycle_zero_right h h0 h1,
    h1, mul_one, mul_one] at h2
  exact h2.symm

variable [Fintype G]

/-- **Pointed extension data.**  Let `(ω, c)` be a normalised abelian 3-cocycle of absolute
value one on a finite abelian group, with non-degenerate double braiding, and `p` an element
of order two with `c(p, p) = -1` whose double braiding with every element other than `0` and
`p` is not `1`.  Then the pointed fusion data of `(ω, c)` with the fermion label `p` are the
data of a modular extension of super vector spaces. -/
theorem groupExtensionData {ω : G → G → G → ℂ} {c : G → G → ℂ}
    (h : ∀ s t u w, ω (s + t) u w * ω s t (u + w) = ω s t u * ω s (t + u) w * ω t u w)
    (h1 : ∀ s t, ω s 0 t = 1)
    (hhex : ∀ s t u, ω s t u * c s (t + u) * ω t u s = c s t * ω t s u * c s u)
    (hhex' : ∀ s t u,
      ω s t u * (c (t + u) s)⁻¹ * ω t u s = (c t s)⁻¹ * ω t s u * (c u s)⁻¹)
    (hω : ∀ s t u, ‖ω s t u‖ = 1) (hc : ∀ s t, ‖c s t‖ = 1) {p : G} (hp : p ≠ 0)
    (hpp : p + p = 0) (hcp : c p p = -1) (hnd : ∀ s, s ≠ 0 → ∃ t, c s t * c t s ≠ 1)
    (hcen : ∀ s, s ≠ 0 → s ≠ p → c s p * c p s ≠ 1) :
    IsExtensionData (groupFusion G) (groupF ω) (groupFInv ω) 0 (groupR c) (groupRInv c) p := by
  have h0 : ∀ s t u, ω s t u ≠ 0 := fun s t u h0 => by
    have := hω s t u
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hc0 : ∀ s t, c s t ≠ 0 := fun s t h0 => by
    have := hc s t
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  refine
    { coherent := groupF_coherent ω h h0 h1
      symm := groupFusion_symm
      inverse := groupR_isInverseBraiding c hc0
      hexagon := groupR_hexagon ω c hhex
      hexagon_inv := groupRInv_hexagon ω c hhex'
      supported_R := fun s t u hN => if_neg hN
      conj_F := fun s t u v x y => groupFInv_eq_conj ω hω s t u v x y
      conj_R := fun s t u => groupRInv_eq_conj c hc s t u
      rigid := ⟨fun s => -s, fun s => (ω s (-s) s)⁻¹, neg_surjective, fun s => ?_, fun s => ?_⟩
      fermion_ne := hp
      fusion_fermion := fun x => ?_
      braid_fermion := ?_
      nondegenerate := fun s hs => ?_
      centralizer := fun s hs hs' => ⟨s + p, rfl, ?_⟩ }
  · rw [groupF_of_eq ω ⟨add_neg_cancel s, neg_add_cancel s, zero_add s⟩,
      inv_mul_cancel₀ (h0 s (-s) s)]
  · rw [groupFInv_of_eq ω ⟨neg_add_cancel s, add_neg_cancel s, zero_add (-s)⟩, ← mul_inv,
      cocycle_zigzag h h0 h1, inv_one]
  · change p + p = x ↔ x = 0
    rw [hpp]
    exact eq_comm
  · rw [groupR_of_eq c hpp, hcp]
  · obtain ⟨t, ht⟩ := hnd s hs
    exact ⟨t, s + t, rfl, by rwa [groupR_of_eq c rfl, groupR_of_eq c (add_comm t s)]⟩
  · rw [groupR_of_eq c rfl, groupR_of_eq c (add_comm p s)]
    exact hcen s hs hs'

end Group

variable {κ : ℂ}

/-- The fusion data of the cyclic type with parameter `κ`, where `κ ^ 4 = -1`, with the fermion
label `2`, are the data of a modular extension of super vector spaces. -/
theorem cyclicExtensionData (hκ : κ ^ 4 = -1) :
    IsExtensionData (groupFusion (ZMod 4)) cyclicF (groupFInv cyclicAssoc) 0 (cyclicR κ)
      (groupRInv (cyclicBraid κ)) 2 := by
  have h8 := pow_eight_of_pow_four hκ
  refine groupExtensionData cyclicAssoc_cocycle cyclicAssoc_zero_mid (fun s t u => ?_)
    (fun s t u => ?_) norm_cyclicAssoc (norm_cyclicBraid hκ) (by decide) (by decide)
    (cyclicBraid_two_two hκ) (fun s hs => ⟨1, cyclicBraid_nondegenerate hκ s hs⟩)
    (fun s hs hs' => ?_)
  · simp only [cyclicAssoc_eq_rootPow hκ, cyclicBraid_eq_rootPow hκ, ← rootPow_add h8]
    rw [cyclicExp_hexagon]
  · simp only [cyclicAssoc_eq_rootPow hκ, cyclicBraid_eq_rootPow hκ, ← rootPow_neg h8,
      ← rootPow_add h8]
    rw [cyclicExp_hexagon_inv]
  · rw [cyclicBraid_fermion hκ s hs hs']
    norm_num

/-- The fusion data of the Klein type with parameter `κ`, where `κ ^ 4 = 1`, with the fermion
label `(0, 1)`, are the data of a modular extension of super vector spaces. -/
theorem kleinExtensionData (hκ : κ ^ 4 = 1) :
    IsExtensionData (groupFusion (ZMod 2 × ZMod 2)) (kleinF κ) (groupFInv (kleinAssoc κ)) 0
      (kleinR κ) (groupRInv (kleinBraid κ)) (0, 1) := by
  refine groupExtensionData (kleinAssoc_cocycle hκ) (fun s t => kleinAssoc_zero_mid s t)
    (fun s t u => ?_) (fun s t u => ?_) (norm_kleinAssoc hκ) (norm_kleinBraid hκ) (by decide)
    (by decide) kleinBraid_fermion_self (kleinBraid_nondegenerate hκ) (fun s hs hs' => ?_)
  · simp only [kleinAssoc_eq_kleinPow hκ, kleinBraid_eq_kleinPow κ, ← kleinPow_add hκ]
    rw [kleinExp_hexagon]
  · simp only [kleinAssoc_eq_kleinPow hκ, kleinBraid_eq_kleinPow κ, ← kleinPow_neg hκ,
      ← kleinPow_add hκ]
    rw [kleinExp_hexagon_inv]
  · rw [kleinBraid_fermion hκ s hs hs']
    norm_num

end TensorCat.Sixteen
