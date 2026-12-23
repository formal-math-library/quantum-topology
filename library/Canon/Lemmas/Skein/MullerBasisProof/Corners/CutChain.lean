/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CrossingWord
import Canon.Lemmas.Skein.MullerBasisProof.UTurn.Strands

/-!
# A part of a cut curve of the closure in the surface is a crossing chain

Let a cut curve of the closure of a glued space `S` of ideal triangles run from one boundary
point of `S` to the next one inside `S`.  Then it does so in its first pieces `0, …, N - 1`, all
in triangles of `S`, and these pieces make the path in `S` a chain of crossings through interior
sides, each piece leaving by a side other than the one by which it enters.

## Main statements

* `Surface.ClosurePattern.exists_isCrossingChain_of_isCutStructure`.
-/

universe u t

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {δ : ℝ → IdealRealization P.side} {m : ℕ} {τ : ℤ → ℝ} {f : ℤ → P.Face} {a b : ℤ → Fin 3}
  {y : ℤ → ℝ → Fin 3 → ℝ} {g : ℝ → IdealRealization side₀} {t₂ : ℝ}

/-- **The pieces of a part in the surface.**  The path `g`, a cut curve of the closure between
the start of its piece `0` and the time `t₂`, meets the boundary at both ends and nowhere in
between; so it is made of the pieces `0, …, N - 1`. -/
theorem exists_isCrossingChain_of_isCutStructure
    (h : (P.triangulation hsurj).IsCutStructure δ m τ f a b y) (ht : τ 0 < t₂)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, P.incl (g s) = δ (τ 0 + s * (t₂ - τ 0)))
    (h1 : g 1 ∈ (𝓡∂ 2).boundary (IdealRealization side₀))
    (hint : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∉ (𝓡∂ 2).boundary (IdealRealization side₀)) :
    ∃ (N : ℕ) (f₀ : ℕ → F) (x : ℕ → ℝ → idealTriangle),
      τ ((N : ℤ) + 1) = t₂ ∧ (∀ j ≤ N, f j = Sum.inl (f₀ j)) ∧
      IsCrossingChain side₀ g N (fun j => (τ j - τ 0) / (t₂ - τ 0)) f₀ (fun j => b j) x ∧
      (∀ j ≤ N, (τ (j : ℤ) - τ 0) / (t₂ - τ 0) < (τ ((j : ℤ) + 1) - τ 0) / (t₂ - τ 0)) ∧
      (∀ j < N, a ((j : ℤ) + 1) = (IdealRealization.partner side₀ (f₀ j) (b j)).2) ∧
      (x 0 0 : Fin 3 → ℝ) (a 0 + 2) = 0 ∧ (x N 1 : Fin 3 → ℝ) (b N + 2) = 0 := by
  have hL : 0 < t₂ - τ 0 := sub_pos.2 ht
  -- the time of a parameter, and back
  have hback : ∀ u, τ 0 + (u - τ 0) / (t₂ - τ 0) * (t₂ - τ 0) = u := fun u => by
    rw [div_mul_cancel₀ _ hL.ne', add_sub_cancel]
  have hmemI : ∀ u ∈ Icc (τ 0) t₂, (u - τ 0) / (t₂ - τ 0) ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨div_nonneg (sub_nonneg.2 hu.1) hL.le, (div_le_one hL).2 (by linarith [hu.2])⟩
  -- the end is one of the cut times
  obtain ⟨M, hM⟩ : t₂ ∈ range τ := by
    refine (h.mem_edgeSet_iff t₂).1 ?_
    have hz := hg 1 (right_mem_Icc.2 zero_le_one)
    rw [one_mul, add_sub_cancel] at hz
    obtain ⟨f₁, X, hX⟩ := exists_rep (g 1)
    rw [← hX, mk_mem_boundary_iff] at h1
    obtain ⟨k, hk, -⟩ := h1
    refine ⟨P.side (Sum.inl f₁) k, ?_⟩
    rw [← hz, ← hX, incl_mk]
    exact (P.triangulation hsurj).faceMap_mem_edgeSet (f := Sum.inl f₁) hk
  have hM0 : 0 < M := h.strictMono.lt_iff_lt.1 (hM ▸ ht)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, M = (N : ℤ) + 1 := ⟨(M - 1).toNat, by omega⟩
  have hlt : ∀ j : ℕ, j ≤ N → τ 0 ≤ τ j ∧ τ j < τ ((j : ℤ) + 1) ∧ τ ((j : ℤ) + 1) ≤ t₂ :=
    fun j hj => ⟨h.strictMono.monotone (by omega), h.strictMono (by omega),
      hM ▸ h.strictMono.monotone (by omega)⟩
  -- the pieces lie in triangles of the surface
  have hface : ∀ j : ℕ, j ≤ N → ∃ f₀, f j = Sum.inl f₀ := by
    intro j hj
    obtain ⟨h₀, hj', h₁⟩ := hlt j hj
    set u := (τ j + τ ((j : ℤ) + 1)) / 2 with hu
    have hu' : u ∈ Ioo (τ (j : ℤ)) (τ ((j : ℤ) + 1)) := ⟨by linarith, by linarith⟩
    rcases hfj : f j with f₀ | e
    · exact ⟨f₀, rfl⟩
    · obtain ⟨hm, hz⟩ := h.lift j u (Ioo_subset_Icc_self hu')
      rw [hfj] at hz
      refine absurd ?_ (mk_inr_ne_incl (P := P) (y := e) (X := ⟨y j u, hm⟩)
        (h.pos_of_mem_Ioo j u hu') (g ((u - τ 0) / (t₂ - τ 0))))
      rw [hg _ (hmemI u ⟨by linarith [hu'.1], by linarith [hu'.2]⟩), hback]
      exact hz
  choose f₀ hf₀ using hface
  let fF : ℕ → F := fun j => if hj : j ≤ N then f₀ j hj else f₀ 0 N.zero_le
  have hfF : ∀ j ≤ N, f j = Sum.inl (fF j) := fun j hj => by
    simpa only [fF, dif_pos hj] using hf₀ j hj
  -- the liftings
  have hle : ∀ j : ℤ, τ j ≤ τ (j + 1) := fun j => (h.strictMono (by omega)).le
  let x : ℕ → ℝ → idealTriangle := fun j s =>
    ⟨y j (projIcc (τ j) (τ ((j : ℤ) + 1)) (hle j) (τ 0 + s * (t₂ - τ 0))),
      (h.lift j _ (projIcc _ _ (hle j) _).2).fst⟩
  have hmk : ∀ j ≤ N, ∀ s ∈ Icc ((τ (j : ℤ) - τ 0) / (t₂ - τ 0))
      ((τ ((j : ℤ) + 1) - τ 0) / (t₂ - τ 0)),
      g s = IdealRealization.mk side₀ (fF j) (x j s) ∧
        (x j s : Fin 3 → ℝ) = y j (τ 0 + s * (t₂ - τ 0)) := by
    intro j hj s hs
    obtain ⟨h₀, -, h₁⟩ := hlt j hj
    rw [mem_Icc, div_le_iff₀ hL, le_div_iff₀ hL] at hs
    have hu : τ 0 + s * (t₂ - τ 0) ∈ Icc (τ (j : ℤ)) (τ ((j : ℤ) + 1)) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      have := hmemI _ ⟨h₀.trans hu.1, hu.2.trans h₁⟩
      rwa [add_sub_cancel_left, mul_div_cancel_right₀ _ hL.ne'] at this
    have hx : (x j s : Fin 3 → ℝ) = y j (τ 0 + s * (t₂ - τ 0)) := by
      simp only [x, projIcc_of_mem _ hu]
    refine ⟨P.incl_injective ?_, hx⟩
    rw [hg s hs', incl_mk]
    obtain ⟨hm, hz⟩ := h.lift j _ hu
    rw [← hz, hfF j hj]
    exact congrArg (IdealRealization.mk P.side (Sum.inl (fF j))) (Subtype.ext hx.symm)
  have hxt : ∀ j : ℕ, ∀ u : ℤ, u = j ∨ u = (j : ℤ) + 1 →
      (x j ((τ u - τ 0) / (t₂ - τ 0)) : Fin 3 → ℝ) = y j (τ u) := by
    intro j u hu
    simp only [x, hback]
    rw [projIcc_of_mem _ (by rcases hu with rfl | rfl <;> simp [hle])]
  -- an end inside the surface is on an interior side
  have hnb : ∀ j < N, ¬ IsBoundarySide side₀ (fF j) (b j) := by
    intro j hj hb
    obtain ⟨h₀, hj', -⟩ := hlt j hj.le
    have h₁ : τ ((j : ℤ) + 1) < t₂ := hM ▸ h.strictMono (by omega)
    set s := (τ ((j : ℤ) + 1) - τ 0) / (t₂ - τ 0) with hs
    refine hint s ⟨div_pos (by linarith) hL, (div_lt_one hL).2 (by linarith)⟩ ?_
    rw [(hmk j hj.le s ⟨div_le_div_of_nonneg_right (by linarith) hL.le, le_rfl⟩).1,
      mk_mem_boundary_iff]
    exact ⟨b j, by rw [hxt j _ (Or.inr rfl)]; exact h.stop j, hb⟩
  -- the next triangle
  have hpart : ∀ j < N,
      IdealRealization.partner side₀ (fF j) (b j) = (fF (j + 1), a ((j : ℤ) + 1)) := by
    intro j hj
    obtain ⟨hne, hse⟩ := partner_spec (hnb j hj)
    have e1 := h.side_eq j
    have e2 := h.side_ne j
    have hc : f ((j : ℤ) + 1) = Sum.inl (fF (j + 1)) := by exact_mod_cast hfF (j + 1) hj
    rw [hfF j hj.le, hc] at e1
    rw [hfF j hj.le, hc] at e2
    have e1' : side₀ (fF j) (b j) = side₀ (fF (j + 1)) (a ((j : ℤ) + 1)) := Label.old.inj e1
    rcases hs₀.out (IdealRealization.partner side₀ (fF j) (b j)) (fF j, b j)
        (fF (j + 1), a ((j : ℤ) + 1))
      hse e1' with e | e | e
    · exact absurd e hne
    · exact absurd (by rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]) e2
    · exact e
  refine ⟨N, fF, x, hM, hfF, ⟨by simp, ?_, fun j hj => ?_, fun j _ => ?_,
    fun j hj s hs => ?_, hnb, fun j hj => (congrArg Prod.fst (hpart j hj)), fun j hj => ?_,
    fun j hj => ?_⟩, fun j hj => ?_, fun j hj => (congrArg Prod.snd (hpart j hj)).symm, ?_, ?_⟩
  · push_cast
    rw [hM, div_self hL.ne']
  · push_cast
    exact div_le_div_of_nonneg_right (by linarith [hle j]) hL.le
  · refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (h.contDiffOn j).continuousOn.comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop)))
      fun s => Subtype.coe_prop _
  · push_cast at hs
    exact (hmk j hj s hs).1
  · push_cast
    rw [hxt j _ (Or.inr rfl)]
    exact h.stop j
  · push_cast
    rw [hpart j hj]
    have := hxt (j + 1) ((j : ℤ) + 1) (Or.inl (by push_cast; rfl))
    rw [this]
    exact_mod_cast h.start ((j : ℤ) + 1)
  · exact div_lt_div_of_pos_right (by linarith [(hlt j hj).2.1]) hL
  · have := hxt 0 0 (Or.inl rfl)
    rw [sub_self, zero_div] at this
    rw [this]
    exact h.start 0
  · have := hxt N ((N : ℤ) + 1) (Or.inr rfl)
    rw [hM, div_self hL.ne'] at this
    rw [this, ← hM]
    exact h.stop N

end Surface.ClosurePattern
