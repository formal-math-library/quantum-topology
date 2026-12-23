/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PointModel
import Canon.Lemmas.Teichmuller.Penner.SignedLengthExists

/-!
# Signed lengths, horocycles and traces in a model by vectors

In a model of a decorated point by vectors the signed length of an edge is twice the logarithm of
the determinant of the vectors at its ends, the horocycle at a cusp has the length read from a
generator of its stabiliser, and the trace of a matrix moving the vectors is an algebraic function
of them.  The product of two parabolic matrices at the ends of an edge, turning in opposite
senses, has trace `2 + h h' λ²`.

## Main statements

* `Teichmuller.IsVectorModel.signedLength_edgeSet`: the signed lengths of the edges.
* `Teichmuller.IsVectorModel.horocycleLength_eq`: the lengths of the horocycles.
* `Teichmuller.abs_trace_eq`: the trace from two vectors and their images.
* `Teichmuller.abs_trace_mul_inv`: the trace of the product of the two parabolic matrices.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- The trace of a matrix from its action on two vectors. -/
theorem vecDet_mobVec_add (N : SL(2, ℝ)) (v w : ℝ × ℝ) :
    vecDet (mobVec N v) w + vecDet v (mobVec N w) = (N 0 0 + N 1 1) * vecDet v w := by
  simp only [mobVec, vecDet]
  ring

/-- **The trace from two vectors and their images.** -/
theorem abs_trace_eq (N : SL(2, ℝ)) {v₁ v₂ w₁ w₂ : ℝ × ℝ} (h : vecDet v₁ v₂ ≠ 0)
    (h₁ : mobVec N v₁ = w₁ ∨ mobVec N v₁ = -w₁) (h₂ : mobVec N v₂ = w₂ ∨ mobVec N v₂ = -w₂) :
    |N 0 0 + N 1 1| = |vecDet w₁ v₂ + vecDet v₁ v₂ / vecDet w₁ w₂ * vecDet v₁ w₂| /
      |vecDet v₁ v₂| := by
  have hd := vecDet_mobVec N v₁ v₂
  have e := vecDet_mobVec_add N v₁ v₂
  rw [eq_div_iff (abs_ne_zero.2 h), ← abs_mul, ← e]
  have hneg : ∀ a b : ℝ × ℝ, vecDet (-a) b = -vecDet a b ∧ vecDet a (-b) = -vecDet a b :=
    fun a b => by constructor <;> simp only [vecDet, Prod.fst_neg, Prod.snd_neg] <;> ring
  rcases h₁ with e₁ | e₁ <;> rcases h₂ with e₂ | e₂ <;> rw [e₁, e₂] at hd ⊢ <;>
    (try simp only [(hneg _ _).1, (hneg _ _).2, neg_neg] at hd ⊢)
  · rw [hd, div_self h, one_mul]
  · rw [← hd, neg_div_self (fun h0 => h (by rw [← hd, h0, neg_zero]))]
    ring_nf
  · rw [← hd, neg_div_self (fun h0 => h (by rw [← hd, h0, neg_zero])), ← abs_neg]
    ring_nf
  · rw [hd, div_self h, ← abs_neg]
    ring_nf

/-- A matrix that fixes a vector up to sign is, in a basis that begins with it, a translation up
to sign. -/
theorem exists_parabolic (N : SL(2, ℝ)) {v w : ℝ × ℝ} (h : vecDet v w ≠ 0)
    (hv : mobVec N v = v ∨ mobVec N v = -v) :
    ∃ ε k : ℝ, (ε = 1 ∨ ε = -1) ∧ mobVec N v = ε • v ∧ mobVec N w = ε • (w + k • v) := by
  have hd := vecDet_mobVec N v w
  obtain ⟨ε, hε, hεv⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ mobVec N v = ε • v := by
    rcases hv with e | e
    · exact ⟨1, Or.inl rfl, by rw [e, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [e, neg_one_smul]⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨ε, ε * vecDet (mobVec N w) w / vecDet v w, hε, hεv, ?_⟩
  have h2 : vecDet v (mobVec N w) = ε * vecDet v w := by
    rw [hεv] at hd
    simp only [vecDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hd ⊢
    linear_combination ε * hd - (v.1 * (mobVec N w).2 - v.2 * (mobVec N w).1) * hεε
  refine eq_of_vecDet_eq h ?_ ?_
  · rw [h2]
    simp only [vecDet, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  · generalize hX : vecDet (mobVec N w) w = X
    have e : ∀ m : ℝ, vecDet w (ε • (w + m • v)) = -(ε * m * vecDet v w) := fun m => by
      simp only [vecDet, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    rw [e, vecDet_swap (mobVec N w) w, hX, mul_assoc, div_mul_cancel₀ _ h, ← mul_assoc, hεε,
      one_mul]

/-- **Two parabolic matrices turning in opposite senses.**  If `N` fixes `v` and `M` fixes `w` up
to signs and both move the other vector forwards, the trace of `N * M⁻¹` is `2 + h h' λ²`. -/
theorem abs_trace_mul_inv (N M : SL(2, ℝ)) {v w : ℝ × ℝ} (h : vecDet v w ≠ 0)
    (hv : mobVec N v = v ∨ mobVec N v = -v) (hw : mobVec M w = w ∨ mobVec M w = -w)
    (hN : 0 < vecDet3 v w (mobVec N w)) (hM : 0 < vecDet3 w v (mobVec M v)) :
    |(N * M⁻¹) 0 0 + (N * M⁻¹) 1 1| = 2 + |vecDet w (mobVec N w)| / vecDet v w ^ 2 *
      (|vecDet v (mobVec M v)| / vecDet v w ^ 2) * vecDet v w ^ 2 := by
  obtain ⟨ε, k, hε, hNv, hNw⟩ := exists_parabolic N h hv
  obtain ⟨η, l, hη, hMw, hMv⟩ := exists_parabolic M
    (v := w) (w := v) (by rw [vecDet_swap]; exact neg_ne_zero.2 h) hw
  set D := vecDet v w with hD
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hηη : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hk : 0 < k * D := by
    have e : vecDet3 v w (mobVec N w) = k * D * (D * D) := by
      rw [hNw]
      simp only [vecDet3, vecDet, hD, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]
      linear_combination (k * (v.1 * w.2 - v.2 * w.1) * ((v.1 * w.2 - v.2 * w.1) *
        (v.1 * w.2 - v.2 * w.1))) * hεε
    rw [e] at hN
    exact pos_of_mul_pos_left hN (mul_self_nonneg D)
  have hl : l * D < 0 := by
    have e : vecDet3 w v (mobVec M v) = -(l * D) * (D * D) := by
      rw [hMv]
      simp only [vecDet3, vecDet, hD, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]
      linear_combination (-(l * (v.1 * w.2 - v.2 * w.1)) * ((v.1 * w.2 - v.2 * w.1) *
        (v.1 * w.2 - v.2 * w.1))) * hηη
    rw [e] at hM
    have := pos_of_mul_pos_left hM (mul_self_nonneg D)
    linarith
  -- the inverse
  have hinv : ∀ u, mobVec M⁻¹ (mobVec M u) = u := fun u => by
    rw [← mobVec_mul, inv_mul_cancel, mobVec_one]
  have hlin : ∀ (g : SL(2, ℝ)) (a b : ℝ) (x y : ℝ × ℝ),
      mobVec g (a • x + b • y) = a • mobVec g x + b • mobVec g y := fun g a b x y => by
    ext <;> simp [mobVec] <;> ring
  have hMw' : mobVec M⁻¹ w = η • w := by
    have e : mobVec M (η • w + (0 : ℝ) • w) = w := by
      rw [hlin, hMw, smul_smul, hηη, one_smul, zero_smul, add_zero]
    rw [zero_smul, add_zero] at e
    have := hinv (η • w)
    rwa [e] at this
  have hMv' : mobVec M⁻¹ v = η • v + (-(η * l)) • w := by
    have e : mobVec M (η • v + (-(η * l)) • w) = v := by
      rw [hlin, hMv, hMw, smul_smul, smul_smul, hηη, one_smul, neg_mul, mul_right_comm, hηη,
        one_mul, _root_.neg_smul, add_neg_cancel_right]
    have := hinv (η • v + (-(η * l)) • w)
    rwa [e] at this
  have e := vecDet_mobVec_add (N * M⁻¹) v w
  rw [mobVec_mul, mobVec_mul, hMv', hMw',
    show η • w = η • w + (0 : ℝ) • w by simp, hlin, hlin, hNv, hNw] at e
  have e1 : ((N * M⁻¹) 0 0 + (N * M⁻¹) 1 1) * D = ε * η * (2 - k * l) * D := by
    rw [hD, ← e]
    simp only [vecDet, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  rw [mul_right_cancel₀ h e1]
  have hkl : k * l < 0 := by
    have h2 : k * l * (D * D) < 0 := by nlinarith [mul_pos hk (neg_pos.2 hl)]
    exact neg_of_mul_neg_left h2 (mul_self_nonneg D)
  have e2 : |vecDet w (mobVec N w)| = |k| * |D| := by
    rw [hNw, ← abs_mul]
    simp only [hD, vecDet, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    rcases hε with rfl | rfl
    · rw [← abs_neg]
      ring_nf
    · ring_nf
  have e3 : |vecDet v (mobVec M v)| = |l| * |D| := by
    rw [hMv, ← abs_mul]
    simp only [hD, vecDet, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    rcases hη with rfl | rfl
    · ring_nf
    · rw [← abs_neg]
      ring_nf
  rw [e2, e3, abs_mul, abs_mul, (show |ε| = 1 by rcases hε with rfl | rfl <;> simp),
    (show |η| = 1 by rcases hη with rfl | rfl <;> simp), one_mul, one_mul,
    abs_of_pos (by linarith : (0 : ℝ) < 2 - k * l)]
  have hkl' : |k| * |l| = -(k * l) := by rw [← abs_mul, abs_of_neg hkl]
  have hD2 : |D| * |D| = D ^ 2 := by rw [abs_mul_abs_self]; ring
  field_simp
  linear_combination (-(D ^ 2)) * hkl' - |k| * |l| * hD2

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {T : IdealTriangulation G p cusp ι}
  {u : C → ℝ × ℝ} {Φ : E ≃ₜ ℍ} {x : DecoratedSpace j}

/-- **The signed length of an edge in a model.** -/
theorem IsVectorModel.signedLength_edgeSet {g k : ℕ} (hS : Surface.IsPuncturedSurface j g k)
    (hx : IsVectorModel T j u Φ x) (hne : ∀ a b, a ≠ b → vecDet (u a) (u b) ≠ 0) {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π) {a b : C}
    {e : ι} (hab : T.label s(a, b) = some e) :
    DecoratedSpace.HasSignedLength x (T₀.edgeSet e) (2 * Real.log |vecDet (u a) (u b)|) ∧
      DecoratedSpace.signedLength x (T₀.edgeSet e) = 2 * Real.log |vecDet (u a) (u b)| := by
  have : T2Space S := hS.isOfType.t2Space
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  have : LocallyCompactSpace S := hS.2.1.locallyCompactSpace
  have hex : ∀ i : ι, ∃ q : C × C, T.label s(q.1, q.2) = some i := fun i => by
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ c d => exact ⟨(c, d), hs⟩
  choose q hq using hex
  have hpos : ∀ i, 0 < |vecDet (u (q i).1) (u (q i).2)| := fun i => abs_pos.2 (hne _ _ fun h => by
    have := hq i
    rw [T.label_eq_none_of_isDiag _ (Sym2.mk_isDiag_iff.2 h)] at this
    simp at this)
  have h := hx.hasSignedLength_edgeSet hπ hL hpos
    (fun c d i hi => hx.abs_vecDet_eq hi (hq i)) e
  rw [hx.abs_vecDet_eq (hq e) hab] at h
  exact ⟨h, h.signedLength_eq hS⟩

/-- **The horocycle at a cusp of a model.** -/
theorem IsVectorModel.horocycleLength_eq [T2Space Sbar] (hx : IsVectorModel T j u Φ x) {c y : C}
    (hcy : vecDet (u c) (u y) ≠ 0) {a : G} (ha : a ≠ 1)
    (hstab : MulAction.stabilizer G c = Subgroup.zpowers a) {q : Puncture j}
    (hq : Tendsto (fun e => j (p e)) (cusp c) (𝓝 q.1)) :
    (x.horocycleLength q : ℝ) = |vecDet (u y) (u (a • y))| / vecDet (u c) (u y) ^ 2 := by
  obtain ⟨g, t, ht, hgu, -, h1, h2, hlen⟩ := exists_coordinate_developed T Φ hx.map_cusp
    hx.map_smul hx.exists_matrix hcy ha hstab hq
  obtain ⟨q', g', t', hq', ht', hu', ⟨-, h1', h2'⟩, hlen'⟩ := hx.exists_coordinate c
  have := T.cusp_neBot c
  obtain rfl : q' = q := Subtype.ext (tendsto_nhds_unique hq' hq)
  have e : t' = t := eq_of_period (p ∘ Φ.symm) ht' ht (v := u c) hu' (Or.inl hgu) h1' h1 h2' h2
  rw [hlen', e, hlen]

end Teichmuller
