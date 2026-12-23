import Canon.Lemmas.MainEquivalence.Levi.EulerDerivation

/-!
# The filtration of a torsor by the degrees of a one-parameter group

Let a one-parameter group `l` act on an affine group `P` with limits at `0` in a subgroup `M`. The
functions on a torsor of `P` over an affine scheme have a filtration by the degrees of their
coactions. The Euler derivation of the torsor acts on its quotients by the natural numbers.

## Main definitions

* `SatakeTheory.Parabolic.IsContraction`: the limits at `0` are a retraction of `P` onto `M`.
* `SatakeTheory.Parabolic.degreeFiltration`: the filtration.

## Main results

* `SatakeTheory.Parabolic.IsContraction.sub_smul_mem`: the derivation on the filtration.
-/

noncomputable section

universe u

open TensorProduct Coalgebra HopfAlgebra PositiveGradedBialgebra

namespace SatakeTheory.Parabolic

variable {k K L X B : Type u} [Field k] [CommRing K] [HopfAlgebra k K] [CommRing L]
  [HopfAlgebra k L] [AddCommGroup X] [CommRing B] [Algebra k B] (T : CharacterAction k K X)
  (l : X →+ ℤ)

/-- The one-parameter group `l` contracts a group to the subgroup with the restriction map `i`, and
`r` is the pullback of functions along the limit. -/
structure IsContraction (r : L →ₐc[k] K) (i : K →ₐc[k] L) : Prop where
  eq_zero_of_neg {x : X} (hx : l x < 0) {a : K} (ha : a ∈ T.grading x) : a = 0
  apply_apply_of_eq_zero {x : X} (hx : l x = 0) {a : K} (ha : a ∈ T.grading x) : r (i a) = a
  apply_eq_zero_of_pos {x : X} (hx : 0 < l x) {a : K} (ha : a ∈ T.grading x) : i a = 0
  apply_apply (a : L) : i (r a) = a

/-- The functions on a torsor whose coactions have degree at most `n`. -/
def degreeFiltration (E : AffineTorsor k K B) (n : ℕ) : Submodule k E.A :=
  LinearMap.ker ((part T fun x ↦ (n : ℤ) < l x).lTensor E.A ∘ₗ E.coaction.coact)

/-- The filtration is exhaustive. -/
theorem exists_mem_degreeFiltration (E : AffineTorsor k K B) (a : E.A) :
    ∃ n, a ∈ degreeFiltration T l E n := by
  have hK (b : K) : ∃ n : ℕ, ∀ m : ℕ, n ≤ m → part T (fun x ↦ (m : ℤ) < l x) b = 0 := by
    induction b using induction_grading T with
    | h0 => exact ⟨0, fun m _ ↦ map_zero _⟩
    | hadd b b' h h' =>
      obtain ⟨n, hn⟩ := h
      obtain ⟨n', hn'⟩ := h'
      exact ⟨max n n', fun m hm ↦ by
        rw [map_add, hn m (le_of_max_le_left hm), hn' m (le_of_max_le_right hm), add_zero]⟩
    | h x b hb =>
      exact ⟨(l x).toNat, fun m hm ↦ by rw [part_of_mem T _ hb, if_neg (by omega)]⟩
  have hA (z : E.A ⊗[k] K) : ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      (part T fun x ↦ (m : ℤ) < l x).lTensor E.A z = 0 := by
    induction z with
    | zero => exact ⟨0, fun m _ ↦ map_zero _⟩
    | add z z' h h' =>
      obtain ⟨n, hn⟩ := h
      obtain ⟨n', hn'⟩ := h'
      exact ⟨max n n', fun m hm ↦ by
        rw [map_add, hn m (le_of_max_le_left hm), hn' m (le_of_max_le_right hm), add_zero]⟩
    | tmul u b =>
      obtain ⟨n, hn⟩ := hK b
      exact ⟨n, fun m hm ↦ by rw [LinearMap.lTensor_tmul, hn m hm, tmul_zero]⟩
  obtain ⟨n, hn⟩ := hA (E.coaction.coact a)
  exact ⟨n, hn n le_rfl⟩

namespace IsContraction

variable {T l} {r : L →ₐc[k] K} {i : K →ₐc[k] L} (h : IsContraction T l r i)
include h

/-- A function of degree different from zero vanishes on the fixed points. -/
theorem apply_eq_zero {x : X} (hx : l x ≠ 0) {a : K} (ha : a ∈ T.grading x) : i a = 0 := by
  rcases hx.lt_or_gt with hx | hx
  · rw [h.eq_zero_of_neg hx ha, map_zero]
  · exact h.apply_eq_zero_of_pos hx ha

/-- The pullback along the limit has degree zero. -/
theorem part_apply (n : ℕ) (a : L) : part T (fun x ↦ (n : ℤ) < l x) (r a) = 0 := by
  have key (b : K) : part T (fun x ↦ (n : ℤ) < l x) (r (i b)) = 0 := by
    induction b using induction_grading T with
    | h0 => simp
    | hadd b b' h h' => simp only [map_add, h, h', add_zero]
    | h x b hb =>
    by_cases hx : l x = 0
    · rw [h.apply_apply_of_eq_zero hx hb, part_of_mem T _ hb, if_neg (by omega)]
    · rw [h.apply_eq_zero hx hb, map_zero, map_zero]
  rw [← h.apply_apply a]
  exact key _

/-- The Euler derivation vanishes on the pullbacks along the limit. -/
theorem euler_apply (a : L) : euler T l (r a) = 0 := by
  have key (b : K) : euler T l (r (i b)) = 0 := by
    induction b using induction_grading T with
    | h0 => simp
    | hadd b b' h h' => simp only [map_add, h, h', add_zero]
    | h x b hb =>
    by_cases hx : l x = 0
    · rw [h.apply_apply_of_eq_zero hx hb, euler_of_mem T l hb, hx, Int.cast_zero, zero_smul]
    · rw [h.apply_eq_zero hx hb, map_zero, map_zero]
  rw [← h.apply_apply a]
  exact key _

/-- The Euler derivation vanishes at the fixed points. -/
theorem apply_euler (a : K) : i (euler T l a) = 0 := by
  induction a using induction_grading T with
  | h0 => simp
  | hadd a a' h h' => simp only [map_add, h, h', add_zero]
  | h x a ha =>
  rw [euler_of_mem T l ha, map_smul]
  by_cases hx : l x = 0
  · rw [hx, Int.cast_zero, zero_smul]
  · rw [h.apply_eq_zero hx ha, smul_zero]

/-- The logarithmic derivative vanishes in the degrees that are not positive. -/
theorem eulerForm_eq_zero {x : X} (hx : l x ≤ 0) {a : K} (ha : a ∈ T.grading x) :
    eulerForm T l a = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · rw [h.eq_zero_of_neg hx ha, map_zero]
  rw [← h.apply_apply_of_eq_zero hx ha]
  show LinearMap.mul' k K (TensorProduct.map (antipode k) (euler T l) (comul (r (i a)))) = 0
  rw [← CoalgHomClass.map_comp_comul_apply r]
  induction comul (R := k) (i a) with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz', add_zero]
  | tmul x y =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
    simp [h.euler_apply]

/-- The logarithmic derivative depends on the part of positive degree. -/
theorem eulerForm_comp_part :
    eulerForm T l ∘ₗ part T (fun x ↦ ((0 : ℕ) : ℤ) < l x) = eulerForm T l :=
  linearMap_ext_grading T fun x b hb ↦ by
    rw [LinearMap.comp_apply, part_of_mem T _ hb]
    split_ifs with hx
    · rfl
    · rw [map_zero, h.eulerForm_eq_zero (by simpa using hx) hb]

/-- The logarithmic derivative of the first factor of a comultiplication whose second factor has
degree more than `n` depends on the part of degree more than `n + 1`. -/
theorem map_eulerForm_part_comul (n : ℤ) (a : K) :
    TensorProduct.map (eulerForm T l) (part T fun x ↦ n < l x) (comul (R := k) a) =
      TensorProduct.map (eulerForm T l) (part T fun x ↦ n < l x)
        (comul (R := k) (part T (fun x ↦ n + 1 < l x) a)) := by
  classical
  induction a using induction_grading T with
  | h0 => simp
  | hadd a a' h h' => simp only [map_add, h, h']
  | h x a ha =>
  rw [part_of_mem T _ ha]
  split_ifs with hx
  · rfl
  rw [map_zero, map_zero]
  have hm := T.comul_mem x ha
  generalize comul (R := k) a = z at hm
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, w, rfl, b, hb, c, hc, rfl⟩ := hz
    rw [TensorProduct.map_tmul]
    by_cases hy : l y ≤ 0
    · rw [h.eulerForm_eq_zero hy hb, zero_tmul]
    · rw [part_of_mem T _ hc, if_neg (by rw [map_add] at hx; omega), tmul_zero]
  | zero => simp
  | add z z' _ _ hz hz' => rw [map_add, hz, hz', add_zero]
  | smul c z _ hz => rw [map_smul, hz, smul_zero]

variable {E : AffineTorsor k K B} {e : E.A →ₗ[k] E.A} {φ : K →ₗ[k] E.A}
  (he : e = E.coaction.conv LinearMap.id (φ ∘ₗ eulerForm T l))
include he

/-- The derivation vanishes on the first step of the filtration. -/
theorem eq_zero_of_mem {a : E.A} (ha : a ∈ degreeFiltration T l E 0) : e a = 0 := by
  rw [he, ← h.eulerForm_comp_part, ← LinearMap.comp_assoc, RightComodule.conv, LinearMap.comp_apply,
    LinearMap.comp_apply, ← LinearMap.id_comp LinearMap.id, ← TensorProduct.map_map]
  exact (congrArg _ (congrArg _ (LinearMap.mem_ker.1 ha))).trans (by rw [map_zero, map_zero])

/-- The derivation acts on the quotients of the filtration by the natural numbers. -/
theorem sub_smul_mem (hcoact : ∀ a, E.coaction.coact (e a) = e.rTensor K (E.coaction.coact a) +
      (euler T l).lTensor E.A (E.coaction.coact a)) {n : ℕ} {a : E.A}
    (ha : a ∈ degreeFiltration T l E (n + 1)) :
    e a - (n + 1 : k) • a ∈ degreeFiltration T l E n := by
  let q := part T fun x ↦ (n : ℤ) < l x
  let q' := part T fun x ↦ (n : ℤ) + 1 < l x
  replace ha : q'.lTensor E.A (E.coaction.coact a) = 0 := LinearMap.mem_ker.1 ha
  have h1 : q.lTensor E.A (e.rTensor K (E.coaction.coact a)) = 0 := by
    let G : E.A ⊗[k] (K ⊗[k] K) →ₗ[k] E.A ⊗[k] K := (LinearMap.mul' k E.A).rTensor K ∘ₗ
      (TensorProduct.assoc k E.A E.A K).symm.toLinearMap ∘ₗ (φ.rTensor K).lTensor E.A
    have hG (t : (E.A ⊗[k] K) ⊗[k] K) : TensorProduct.map (LinearMap.mul' k E.A ∘ₗ
        TensorProduct.map LinearMap.id (φ ∘ₗ eulerForm T l)) q t =
        G ((TensorProduct.map (eulerForm T l) q).lTensor E.A
          (TensorProduct.assoc k E.A K K t)) := by
      induction t with
      | zero => simp
      | add t t' h h' => simp only [map_add, h, h']
      | tmul z c =>
      induction z with
      | zero => simp
      | add t t' h h' => simp only [add_tmul, map_add, h, h']
      | tmul a b => simp [G]
    have hq : TensorProduct.map (eulerForm T l) q ∘ₗ comul =
        (TensorProduct.map (eulerForm T l) q ∘ₗ comul) ∘ₗ q' :=
      LinearMap.ext fun b ↦ h.map_eulerForm_part_comul n b
    have hc : TensorProduct.assoc k E.A K K (E.coaction.coact.rTensor K (E.coaction.coact a)) =
        (comul (R := k)).lTensor E.A (E.coaction.coact a) :=
      LinearMap.congr_fun E.coaction.coassoc a
    have h' := hG (E.coaction.coact.rTensor K (E.coaction.coact a))
    rw [hc, ← LinearMap.lTensor_comp_apply, hq, LinearMap.lTensor_comp_apply, ha, map_zero,
      map_zero, LinearMap.rTensor, TensorProduct.map_map, LinearMap.comp_id] at h'
    rw [LinearMap.lTensor, LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_id, he]
    exact h'
  have h2 : q.lTensor E.A ((euler T l).lTensor E.A (E.coaction.coact a)) =
      (n + 1 : k) • q.lTensor E.A (E.coaction.coact a) := by
    have hq : q ∘ₗ euler T l = (n + 1 : k) • q + (euler T l - (n + 1 : k) • LinearMap.id) ∘ₗ q' :=
      linearMap_ext_grading T fun x b hb ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.sub_apply, LinearMap.id_apply, euler_of_mem T l hb, map_smul, q, q',
          part_of_mem T _ hb]
        split_ifs with h₁ h₂ h₂
        · rw [euler_of_mem T l hb]
          abel
        · rw [show l x = n + 1 by omega]
          simp
        · omega
        · simp
    rw [← LinearMap.lTensor_comp_apply, hq, LinearMap.lTensor_add, LinearMap.lTensor_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.lTensor_comp_apply, ha, map_zero,
      add_zero]
  show q.lTensor E.A (E.coaction.coact _) = 0
  rw [map_sub, map_smul, hcoact, map_sub, map_add, map_smul, h1, h2, zero_add, sub_self]

end IsContraction

end SatakeTheory.Parabolic

end
