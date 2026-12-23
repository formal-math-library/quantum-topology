import Canon.Lemmas.Skein.Teichmuller.NormalCurves.EdgeWord

/-!
# The holonomy along a normal path

The holonomy of the cocycle of the edges is constant inside each triangle that a normal path runs
through, and a crossing multiplies it by the letter of the crossing.

## Main statements

* `NormalCurves.holonomy_eq`: the holonomy along the first crossings is the value of their word.
-/

noncomputable section

open Set Topology Filter CombinatorialTriangulation PuncturedSurface

namespace NormalCurves

section Triangle

variable {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
  {T : Δ.IdealRealization X} {γ : ℝ → X} {u : ℝ → FreeGroup Δ.Edge} {a b : ℝ} {f : Δ.Face}
  {δ : ℝ → {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}}

/-- The holonomy is constant inside a triangle. -/
theorem holonomy_const (h : (edgeCocycle T).IsHolonomy γ u)
    (hγ : ∀ s ∈ Icc a b, γ s = T.toFun ⟨f, δ s⟩)
    (hδ : ∀ s ∈ Ioo a b, ∀ j, (δ s).1 ∉ idealTriangleSide j) {s s' : ℝ} (hs : s ∈ Ioo a b)
    (hs' : s' ∈ Ioo a b) : u s = u s' := by
  have : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hl : IsLocallyConstant fun s : Ioo a b => u s := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have := h false s (by
      refine ⟨⟨f, δ s⟩, fun j hj => ?_, (hγ s (Ioo_subset_Icc_self s.2)).symm⟩
      refine hδ s s.2 (j + 1) ⟨(δ s).2, ?_⟩
      rwa [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero])
    filter_upwards [continuous_subtype_val.continuousAt.eventually this] with s' hs'
    simpa [edgeCocycle] using hs'
  exact hl.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨s', hs'⟩

/-- The holonomy inside a triangle and on a side by which the path enters or leaves it. -/
theorem holonomy_side (h : (edgeCocycle T).IsHolonomy γ u) (hab : a < b)
    (hc : ContinuousOn δ (Icc a b)) (hγ : ∀ s ∈ Icc a b, γ s = T.toFun ⟨f, δ s⟩)
    (hδ : ∀ s ∈ Ioo a b, ∀ j, (δ s).1 ∉ idealTriangleSide j) {τ : ℝ} (hτ : τ = a ∨ τ = b)
    {i : Fin 3} (hi : (δ τ).1 ∈ idealTriangleSide i) {s : ℝ} (hs : s ∈ Ioo a b) :
    u s = sideValue (f, i) * u τ := by
  have hτ' : τ ∈ Icc a b := by
    rcases hτ with rfl | rfl
    · exact left_mem_Icc.2 hab.le
    · exact right_mem_Icc.2 hab.le
  have hne : (𝓝[Ioo a b] τ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
    exact hτ'
  have h0 : IsNear (Δ := Δ) ⟨f, δ τ⟩ i := isNear_of_eq_zero hi.2
  have hφ : ContinuousWithinAt (fun s => (⟨f, δ s⟩ : Δ.CutSurface)) (Icc a b) τ :=
    ContinuousAt.comp_continuousWithinAt
      (g := fun x : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => (⟨f, x⟩ : Δ.CutSurface))
      continuous_sigmaMk.continuousAt (hc τ hτ')
  have hn : ∀ᶠ s in 𝓝[Ioo a b] τ, IsNear (Δ := Δ) ⟨f, δ s⟩ i :=
    nhdsWithin_mono _ Ioo_subset_Icc_self (hφ.eventually ((isOpen_isNear i).mem_nhds h0))
  have hh := h true τ ⟨⟨f, δ τ⟩, ⟨i, h0⟩, (hγ τ hτ').symm⟩
  obtain ⟨s₁, ⟨hs₁, hs₁'⟩, hs₁''⟩ :=
    ((hn.and (hh.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have hcol : (⟨f, δ s₁⟩ : Δ.CutSurface) ∈ collar (f, i) := ⟨rfl, hs₁, fun j hj =>
    hδ s₁ hs₁'' (j + 1) ⟨(δ s₁).2, by
      rwa [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]⟩⟩
  simp only [edgeCocycle, if_true, hγ τ hτ', hγ s₁ (Ioo_subset_Icc_self hs₁''),
    edgeValue_of_mem_collar T hcol] at hs₁'
  rw [edgeValue_of_eq_zero (j := i + 2) T hi.2, inv_one, one_mul, inv_mul_eq_iff_eq_mul] at hs₁'
  rw [holonomy_const h hγ hδ hs hs₁'', hs₁']

end Triangle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {Sp : PuncturedSurface 𝓜 F} {T : Sp.IdealTriangulation} {ε : Sp.punctures → ℤˣ}
  {C : Set Sp.carrier} (w : WoundPath T ε C) {u : ℝ → FreeGroup T.1.Edge}

/-- A crossing multiplies the holonomy by its letter. -/
theorem holonomy_crossing (h : (edgeCocycle T.2).IsHolonomy w.curve u) (k : ℤ) {s s' : ℝ}
    (hs : s ∈ Ioo (w.time k) (w.time (k + 1)))
    (hs' : s' ∈ Ioo (w.time (k + 1)) (w.time (k + 1 + 1))) :
    u s = FreeGroup.mk [crossing w k] * u s' := by
  obtain ⟨δ, hc, hγ, -, hi, hδ⟩ := w.normal k
  obtain ⟨δ', hc', hγ', hi', -, hδ'⟩ := w.normal (k + 1)
  have h₁ := holonomy_side h (hs.1.trans hs.2) hc hγ hδ (Or.inr rfl) hi hs
  have h₂ := holonomy_side h (hs'.1.trans hs'.2) hc' hγ' hδ' (Or.inl rfl) hi' hs'
  have hm : FreeGroup.mk [crossing w k] =
      sideValue (exitAt w k) * (sideValue (w.entry (k + 1)))⁻¹ :=
    mk_eq (w.next k).2.symm rfl (side_entry w k)
  rw [h₁, h₂, hm, mul_assoc]
  exact congrArg (sideValue (exitAt w k) * ·) (inv_mul_cancel_left _ _).symm

/-- **The holonomy along the first crossings of a normal path is the value of their word.** -/
theorem holonomy_eq (h : (edgeCocycle T.2).IsHolonomy w.curve u) {s : ℝ}
    (hs : s ∈ Ioo (w.time 0) (w.time 1)) (n : ℕ) {s' : ℝ}
    (hs' : s' ∈ Ioo (w.time n) (w.time (n + 1))) : u s = FreeGroup.mk (word w n) * u s' := by
  induction n generalizing s' with
  | zero =>
    obtain ⟨δ, -, hγ, -, -, hδ⟩ := w.normal 0
    rw [zero_add] at hγ hδ
    rw [Nat.cast_zero, zero_add] at hs'
    rw [holonomy_const h hγ hδ hs hs']
    exact (one_mul _).symm
  | succ n ih =>
    obtain ⟨r, hr⟩ := exists_between (w.strictMono_time (lt_add_one (n : ℤ)))
    rw [ih hr, holonomy_crossing w h n hr (by simpa using hs'), ← mul_assoc, FreeGroup.mul_mk]
    simp [word, List.range_succ]

end NormalCurves
