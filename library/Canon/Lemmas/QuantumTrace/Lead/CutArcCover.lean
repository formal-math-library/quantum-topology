/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.CutArcMap
import Canon.Lemmas.Surface.NormalCurve.Strips

/-!
# The arcs of a system of cut curves: what they cover

For closed curves `γ i` with cut structures (`Surface.IdealTriangulation.IsCutStructure`), the
points of the model triangle which the characteristic map of a face `f` sends to the curves are
exactly the points of the arcs `Surface.cutArc` of the pieces of the curves in `f`, one period
of pieces for each curve.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.preimage_iUnion_range`: the preimage of the curves
  under the characteristic map of a face is the union of the arcs of the pieces in this face.
-/

open Set

universe u v w

namespace Surface

namespace IdealTriangulation

namespace IsCutStructure

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type w}
  {lam : IdealTriangulation S F E}

section One

variable {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- A point of a triangle which the characteristic map of a face sends to a point of the curve
is a point of a piece of the curve in this face: at an inner time of a piece the point of the
curve has one preimage in the triangles, at a cut time the two different ones given by the end
of a piece and the start of the next. -/
theorem exists_eq_of_faceMap_eq (hc : lam.IsCutStructure γ m t f a b y) {g : F}
    {x : idealTriangle} {s : ℝ} (h : lam.faceMap g x = γ s) :
    ∃ j, f j = g ∧ ∃ τ ∈ Icc (0 : ℝ) 1,
      (x : Fin 3 → ℝ) = y j (t j + τ * (t (j + 1) - t j)) ∧
        t j + τ * (t (j + 1) - t j) = s := by
  obtain ⟨j, hj⟩ := (existsUnique_mem_Ico_of_add hc.pos hc.strictMono hc.t_add s).exists
  have hlt : t j < t (j + 1) := hc.strictMono (by omega)
  rcases eq_or_lt_of_le hj.1 with h0 | h0
  · -- a cut time: the end of the piece `j - 1` and the start of the piece `j`
    have hlt' : t (j - 1) < t j := hc.strictMono (by omega)
    obtain ⟨h1, e1⟩ := hc.lift j (t j) ⟨le_rfl, hlt.le⟩
    obtain ⟨h2, e2⟩ := hc.lift (j - 1) (t j) ⟨hlt'.le, by rw [sub_add_cancel]⟩
    have hne : (⟨f (j - 1), ⟨_, h2⟩⟩ : (_ : F) × idealTriangle) ≠ ⟨f j, ⟨_, h1⟩⟩ := by
      intro heq
      obtain ⟨hf, hy⟩ := Sigma.mk.inj_iff.1 heq
      have hy' : y (j - 1) (t j) = y j (t j) := congrArg Subtype.val (eq_of_heq hy)
      have hstop := hc.stop (j - 1)
      rw [sub_add_cancel, hy'] at hstop
      have hside := hc.side_ne (j - 1)
      rw [sub_add_cancel] at hside
      exact hside (Prod.ext hf (side_unique h1 hstop (hc.start j)))
    rcases lam.preimage_le_two (p := ⟨f (j - 1), ⟨_, h2⟩⟩) (q := ⟨f j, ⟨_, h1⟩⟩) (r := ⟨g, x⟩)
      (e2.trans e1.symm) (e1.trans (h0 ▸ h.symm)) with h3 | h3 | h3
    · exact absurd h3 hne
    · obtain ⟨hf, hx⟩ := Sigma.mk.inj_iff.1 h3
      refine ⟨j, hf, 0, ⟨le_rfl, zero_le_one⟩, ?_, by rw [zero_mul, add_zero, h0]⟩
      rw [zero_mul, add_zero]
      exact (congrArg Subtype.val (eq_of_heq hx)).symm
    · obtain ⟨hf, hx⟩ := Sigma.mk.inj_iff.1 h3
      refine ⟨j - 1, hf, 1, ⟨zero_le_one, le_rfl⟩, ?_,
        by rw [one_mul, sub_add_cancel, add_sub_cancel, h0]⟩
      rw [one_mul, sub_add_cancel, add_sub_cancel]
      exact (congrArg Subtype.val (eq_of_heq hx)).symm
  · -- an inner time of the piece `j`
    obtain ⟨h1, e1⟩ := hc.lift j s ⟨hj.1, hj.2.le⟩
    obtain ⟨hf, hx⟩ := lam.eq_of_faceMap_eq_of_pos (x := ⟨_, h1⟩)
      (hc.pos_of_mem_Ioo j s ⟨h0, hj.2⟩) (e1.trans h.symm)
    refine ⟨j, hf, (s - t j) / (t (j + 1) - t j),
      ⟨div_nonneg (sub_nonneg.2 hj.1) (sub_pos.2 hlt).le,
        (div_le_one (sub_pos.2 hlt)).2 (by linarith [hj.2])⟩, ?_,
        by rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne', add_sub_cancel]⟩
    rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne', add_sub_cancel]
    exact (congrArg Subtype.val hx).symm

/-- The arcs of the pieces are periodic in the index. -/
private theorem cutArc_add (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    cutArc.{u} t y (j + m) = cutArc.{u} t y j := by
  funext τ
  simp only [cutArc]
  rw [show j + m + 1 = j + 1 + m by ring, hc.t_add, hc.t_add,
    show t j + 1 + τ * (t (j + 1) + 1 - (t j + 1)) = t j + τ * (t (j + 1) - t j) + 1 by ring,
    hc.y_add]

end One

variable {χ : F → ModelTriangle.{u} → S} {n : ℕ} {γ : Fin n → ℝ → S} {m : Fin n → ℕ}
  {t : Fin n → ℤ → ℝ} {fc : Fin n → ℤ → F} {a b : Fin n → ℤ → Fin 3}
  {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}

/-- The points of the model triangle which the characteristic map of the face `f` sends to the
curves of a system with cut structures are the points of the arcs of the pieces in `f`, the
pieces `0 ≤ j < m i` of each curve `i`. -/
theorem preimage_iUnion_range
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hc : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (fc i) (a i) (b i) (y i)) (f : F) :
    χ f ⁻¹' (⋃ i, range (γ i)) =
      ⋃ p : {p : (i : Fin n) × Fin (m i) // fc p.1 (p.2 : ℕ) = f},
        cutArc.{u} (t p.1.1) (y p.1.1) (p.1.2 : ℕ) '' Icc 0 1 := by
  ext d
  simp only [mem_preimage, mem_iUnion, mem_range, mem_image]
  constructor
  · obtain ⟨-, x, rfl⟩ := ModelTriangle.triangulation.{u}.exists_faceMap_eq d
    rintro ⟨i, s, hs⟩
    rw [hχ f x] at hs
    obtain ⟨j, hj, τ, hτ, hx, -⟩ := (hc i).exists_eq_of_faceMap_eq hs.symm
    have hm : (0 : ℤ) < m i := by exact_mod_cast (hc i).pos
    -- the index of the piece in the first period
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j hm.ne')
    have hkm : k < m i := by
      have := Int.emod_lt_of_pos j hm
      omega
    have hjk : j = (k : ℤ) + j / (m i : ℤ) * (m i : ℤ) := by
      have := Int.emod_add_mul_ediv j (m i)
      rw [hk] at this
      linarith [mul_comm (j / (m i : ℤ)) (m i : ℤ)]
    have hfper : Function.Periodic (fc i) (m i : ℤ) := (hc i).f_add
    have haper : Function.Periodic (cutArc.{u} (t i) (y i)) (m i : ℤ) := (hc i).cutArc_add
    refine ⟨⟨⟨i, ⟨k, hkm⟩⟩, ?_⟩, τ, hτ, ?_⟩
    · rw [← hj, hjk]
      exact (hfper.int_mul _ _).symm
    · obtain ⟨h, h1, -⟩ := (hc i).cutArc_eq.{u} j hτ
      have h2 : cutArc.{u} (t i) (y i) (k : ℤ) = cutArc.{u} (t i) (y i) j := by
        rw [hjk]
        exact (haper.int_mul _ _).symm
      show cutArc.{u} (t i) (y i) (k : ℤ) τ = _
      rw [h2, h1]
      exact congrArg _ (Subtype.ext hx.symm)
  · rintro ⟨⟨⟨i, k⟩, hk⟩, τ, hτ, rfl⟩
    dsimp only at hk ⊢
    rw [← hk]
    exact ⟨i, _, ((hc i).map_cutArc hχ _ hτ).symm⟩

end IsCutStructure

end IdealTriangulation

end Surface
