/-
Germs of tangles with one more arc.
-/
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Skein.Wall.Basic

/-!
# One more arc in a germ of a tangle

The conditions of a germ of a tangle with ends (`Skein.KRel.IsTangleGerm`) are conditions on
single components and on pairs of components.  So a germ without its last arc is a germ
(`Skein.Bigon.IsTangleGerm.init_of_snoc`), and, in the strip, a germ and one more arc which is a
germ alone form a germ as soon as the core of the arc meets no core of the germ and its ends
have other heights than the ends of the germ on the same wall
(`Skein.Bigon.IsTangleGerm.snoc`).
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a₀ : Fin m → ℝ × ℝ → S × ℝ} {φ : ℝ × ℝ → S × ℝ}

/-- A germ without its last arc is a germ. -/
theorem IsTangleGerm.init_of_snoc (h : IsTangleGerm I X c (Fin.snoc a₀ φ)) :
    IsTangleGerm I X c a₀ := by
  have e : ∀ j : Fin m, (Fin.snoc a₀ φ : Fin (m + 1) → ℝ × ℝ → S × ℝ) j.castSucc = a₀ j :=
    fun j => Fin.snoc_castSucc (α := fun _ => ℝ × ℝ → S × ℝ) φ a₀ j
  refine ⟨h.closed, fun j => ?_, fun j t ht => ?_, fun j j' t ht t' ht' hEq => ?_,
    fun i s j t ht => ?_, fun j t ht s => ?_, fun j t ht s => ?_, fun j t ht => ?_,
    fun j j' t ht t' ht' hc hEq => ?_⟩
  · have := h.contMDiffOn j.castSucc
    rwa [e] at this
  · have := h.injective_mfderivWithin j.castSucc t ht
    rwa [e] at this
  · have := h.arc_injective j.castSucc j'.castSucc t ht t' ht'
    rw [e, e] at this
    exact ⟨Fin.castSucc_injective _ (this hEq).1, (this hEq).2⟩
  · have := h.closed_ne_arc i s j.castSucc t ht
    rwa [e] at this
  · have := h.mem_boundary_iff j.castSucc t ht s
    rwa [e] at this
  · have := h.end_vertical j.castSucc t ht s
    rwa [e] at this
  · have := h.end_upward j.castSucc t ht
    rwa [e] at this
  · have := h.end_height j.castSucc j'.castSucc t ht t' ht'
    rw [e, e] at this
    exact ⟨Fin.castSucc_injective _ (this hc hEq).1, (this hc hEq).2⟩

end General

section Strip

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **One more arc in a germ of the strip.**  A germ and one more arc, which is a germ alone,
whose core does not meet the cores of the germ and whose ends have other heights than the ends
of the germ on the same wall, form a germ. -/
theorem IsTangleGerm.snoc {a₀ : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a₀)
    (hφ : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)) fun _ : Fin 1 => φ)
    (hcore : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t ∈ Icc (0 : ℝ) 1,
      core c a₀ k s ≠ φ (t, 0))
    (hheight : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      ((a₀ j (t, 0)).1.1 : ℝ) = ((φ (t', 0)).1.1 : ℝ) → (a₀ j (t, 0)).2 ≠ (φ (t', 0)).2) :
    IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (Fin.snoc a₀ φ) := by
  have e : ∀ j : Fin m, (Fin.snoc a₀ φ : Fin (m + 1) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      j.castSucc = a₀ j :=
    fun j => Fin.snoc_castSucc (α := fun _ => ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) φ a₀ j
  have el : (Fin.snoc a₀ φ : Fin (m + 1) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (Fin.last m) = φ :=
    Fin.snoc_last (α := fun _ => ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) φ a₀
  -- an end of the germ and an end of the arc on the same wall have different heights
  have hmixed : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (a₀ j (t, 0)).1 =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (φ (t', 0)).1 → (a₀ j (t, 0)).2 ≠ (φ (t', 0)).2 := fun j t ht t' ht' hc => by
    rw [connectedComponentIn_boundary_strip (h.end_vertical j t ht 0).2,
      connectedComponentIn_boundary_strip (hφ.end_vertical 0 t' ht' 0).2] at hc
    have hmem : (a₀ j (t, 0)).1 ∈ {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((a₀ j (t, 0)).1.1 : ℝ)} :=
      rfl
    rw [hc] at hmem
    exact hheight j t ht t' ht' hmem
  refine ⟨h.closed, fun j => ?_, fun j t ht => ?_, fun j j' t ht t' ht' hEq => ?_,
    fun i s j t ht => ?_, fun j t ht s => ?_, fun j t ht s => ?_, fun j t ht => ?_,
    fun j j' t ht t' ht' hc hEq => ?_⟩
  · induction j using Fin.lastCases with
    | last => rw [el]; exact hφ.contMDiffOn 0
    | cast j => rw [e]; exact h.contMDiffOn j
  · induction j using Fin.lastCases with
    | last => rw [el]; exact hφ.injective_mfderivWithin 0 t ht
    | cast j => rw [e]; exact h.injective_mfderivWithin j t ht
  · induction j using Fin.lastCases with
    | last =>
      induction j' using Fin.lastCases with
      | last =>
        rw [el] at hEq
        exact ⟨rfl, (hφ.arc_injective 0 0 t ht t' ht' hEq).2⟩
      | cast j' =>
        rw [el, e] at hEq
        exact absurd hEq.symm (hcore (Sum.inr j') t' ht' t ht)
    | cast j =>
      induction j' using Fin.lastCases with
      | last =>
        rw [el, e] at hEq
        exact absurd hEq (hcore (Sum.inr j) t ht t' ht')
      | cast j' =>
        rw [e, e] at hEq
        obtain ⟨h1, h2⟩ := h.arc_injective j j' t ht t' ht' hEq
        exact ⟨congrArg Fin.castSucc h1, h2⟩
  · induction j using Fin.lastCases with
    | last => rw [el]; exact hcore (Sum.inl i) s (mem_univ s) t ht
    | cast j => rw [e]; exact h.closed_ne_arc i s j t ht
  · induction j using Fin.lastCases with
    | last => rw [el]; exact hφ.mem_boundary_iff 0 t ht s
    | cast j => rw [e]; exact h.mem_boundary_iff j t ht s
  · induction j using Fin.lastCases with
    | last => rw [el]; exact hφ.end_vertical 0 t ht s
    | cast j => rw [e]; exact h.end_vertical j t ht s
  · induction j using Fin.lastCases with
    | last => rw [el]; exact hφ.end_upward 0 t ht
    | cast j => rw [e]; exact h.end_upward j t ht
  · induction j using Fin.lastCases with
    | last =>
      induction j' using Fin.lastCases with
      | last =>
        rw [el] at hc hEq
        exact ⟨rfl, (hφ.end_height 0 0 t ht t' ht' hc hEq).2⟩
      | cast j' =>
        rw [el, e] at hc hEq
        exact absurd hEq.symm (hmixed j' t' ht' t ht hc.symm)
    | cast j =>
      induction j' using Fin.lastCases with
      | last =>
        rw [el, e] at hc hEq
        exact absurd hEq (hmixed j t ht t' ht' hc)
      | cast j' =>
        rw [e, e] at hc hEq
        obtain ⟨h1, h2⟩ := h.end_height j j' t ht t' ht' hc hEq
        exact ⟨congrArg Fin.castSucc h1, h2⟩

end Strip

end Skein.Bigon
