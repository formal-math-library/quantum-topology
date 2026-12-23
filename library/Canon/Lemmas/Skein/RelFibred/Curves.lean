/-
The curves of a relative band germ: parameters, smoothness, shadows of the ends.
-/
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Skein.RelFibred.Collared

/-!
# The curves of a relative band germ

A relative band germ (`Skein.RelFibred.IsRelBandGerm`) consists of closed band germs `b i` and of
rectangles `a j` with collared ends.  Together they form one system `relGerm b a` of maps of the
strip, with the flags `relPer n m` saying which curves are closed.  This file collects the
elementary facts on this system which the shadow diagram and the half-twist number are built on:
the parameters of a curve at which it is an interior curve, smoothness there, the points named
twice, the period of the closed curves, and the shadows of the collars.

## Main results

* `Skein.RelFibred.window_mem_nhds_iff`: the parameters in the interior of the window of a curve.
* `Skein.RelFibred.IsRelBandGerm.sameParam`: two parameters which name the same point of the
  centre lines are the same parameter point.
* `Skein.RelFibred.IsRelBandGerm.isGermSystem`: a relative band germ is a system of germs
  (`Skein.RelFibred.IsGermSystem`).
* `Skein.RelFibred.IsRelBandGerm.exists_contMDiff_eventuallyEq`: near a parameter in the interior
  of its window every map of the system agrees with a smooth map of the whole plane whose centre
  line lies in the interior of the manifold.
* `Skein.RelFibred.IsStandardEnds.isBoundaryPoint_symm_halfPoint_iff`: the points of the surface
  under the edges of the collars, and no other points under the collars, are boundary points.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram

/-! ### Windows and parameter points -/

section Window

variable {N : ℕ} {per : Fin N → Bool} {x y z : Fin N} {σ σ' σ'' : ℝ}

/-- The window of a closed curve is the whole line. -/
theorem window_eq_univ (h : per x = true) : window per x = univ := by
  simp [window, h]

/-- The window of an arc is the unit interval. -/
theorem window_eq_Icc (h : per x = false) : window per x = Icc 0 1 := by
  simp [window, h]

/-- The unit interval lies in the window of every curve. -/
theorem Icc_subset_window (per : Fin N → Bool) (x : Fin N) : Icc (0 : ℝ) 1 ⊆ window per x := by
  cases h : per x
  · rw [window_eq_Icc h]
  · rw [window_eq_univ h]
    exact subset_univ _

/-- The parameters which are counted once are parameters of the curve in the unit interval. -/
theorem countWindow_subset_Icc (per : Fin N → Bool) (x : Fin N) :
    countWindow per x ⊆ Icc (0 : ℝ) 1 := by
  unfold countWindow
  split_ifs
  · exact Ico_subset_Icc_self
  · exact subset_rfl

/-- A parameter lies in the interior of the window of a curve exactly if the curve is closed or
the parameter lies strictly between `0` and `1`. -/
theorem window_mem_nhds_iff : window per x ∈ 𝓝 σ ↔ per x = true ∨ σ ∈ Ioo (0 : ℝ) 1 := by
  cases h : per x
  · rw [window_eq_Icc h, ← mem_interior_iff_mem_nhds, interior_Icc]
    simp
  · rw [window_eq_univ h]
    simp

/-- A parameter of an arc which does not lie in the interior of its window is an end. -/
theorem eq_zero_or_eq_one_of_window_notMem_nhds (hσ : σ ∈ window per x)
    (h : window per x ∉ 𝓝 σ) : per x = false ∧ (σ = 0 ∨ σ = 1) := by
  rw [window_mem_nhds_iff, not_or] at h
  have hx : per x = false := by simpa using h.1
  rw [window_eq_Icc hx] at hσ
  refine ⟨hx, ?_⟩
  by_contra hne
  rw [not_or] at hne
  exact h.2 ⟨lt_of_le_of_ne hσ.1 (Ne.symm hne.1), lt_of_le_of_ne hσ.2 hne.2⟩

/-- A parameter names the same point as itself. -/
theorem sameParam_self (per : Fin N → Bool) (x : Fin N) (σ : ℝ) : SameParam per x x σ σ :=
  ⟨rfl, Or.inl rfl⟩

/-- Naming the same point is symmetric. -/
theorem SameParam.symm (h : SameParam per x y σ σ') : SameParam per y x σ' σ := by
  obtain ⟨rfl, h | ⟨hx, k, hk⟩⟩ := h
  · exact ⟨rfl, Or.inl h.symm⟩
  · refine ⟨rfl, Or.inr ⟨hx, -k, ?_⟩⟩
    rw [hk]
    push_cast
    ring

/-- Naming the same point is transitive. -/
theorem SameParam.trans (h : SameParam per x y σ σ') (h' : SameParam per y z σ' σ'') :
    SameParam per x z σ σ'' := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, h'⟩ := h'
  refine ⟨rfl, ?_⟩
  rcases h with rfl | ⟨hx, k, rfl⟩
  · exact h'
  · rcases h' with rfl | ⟨-, k', rfl⟩
    · exact Or.inr ⟨hx, k, rfl⟩
    · refine Or.inr ⟨hx, k + k', ?_⟩
      push_cast
      ring

/-- Every parameter of a curve names the same point as a parameter in the unit interval. -/
theorem exists_mem_Icc_sameParam (per : Fin N → Bool) (x : Fin N) (hσ : σ ∈ window per x) :
    ∃ σ₀ ∈ Icc (0 : ℝ) 1, SameParam per x x σ₀ σ := by
  cases h : per x
  · rw [window_eq_Icc h] at hσ
    exact ⟨σ, hσ, sameParam_self _ _ _⟩
  · exact ⟨Int.fract σ, ⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩, rfl,
      Or.inr ⟨h, ⌊σ⌋, (Int.fract_add_floor σ).symm⟩⟩

end Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-! ### The system of a relative band germ -/

omit [TopologicalSpace W] in
/-- The first maps of the system are the closed germs. -/
@[simp]
theorem relGerm_castAdd (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (i : Fin n) :
    relGerm b a (Fin.castAdd m i) = b i :=
  Fin.addCases_left i

omit [TopologicalSpace W] in
/-- The last maps of the system are the rectangles. -/
@[simp]
theorem relGerm_natAdd (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (j : Fin m) :
    relGerm b a (Fin.natAdd n j) = a j :=
  Fin.addCases_right j

/-- The first curves of the system are closed. -/
@[simp]
theorem relPer_castAdd (i : Fin n) : relPer n m (Fin.castAdd m i) = true :=
  Fin.addCases_left i

/-- The last curves of the system are arcs. -/
@[simp]
theorem relPer_natAdd (j : Fin m) : relPer n m (Fin.natAdd n j) = false :=
  Fin.addCases_right j

namespace IsRelBandGerm

variable {x x' : Fin (n + m)} {σ σ' : ℝ}

/-- The closed curves of a relative band germ have period `1`. -/
theorem relGerm_add_one (hba : IsRelBandGerm I s χ δ b a) (hx : relPer n m x = true) (σ t : ℝ) :
    relGerm b a x (σ + 1, t) = relGerm b a x (σ, t) := by
  induction x using Fin.addCases with
  | left i => simpa using hba.isBandGerm.2.1 i σ t
  | right j => simp at hx

/-- Parameters which name the same point give the same points of the system nearby. -/
theorem relGerm_add_of_sameParam (hba : IsRelBandGerm I s χ δ b a)
    (h : SameParam (relPer n m) x x' σ σ') (u t : ℝ) :
    relGerm b a x' (σ' + u, t) = relGerm b a x (σ + u, t) := by
  obtain ⟨rfl, rfl | ⟨hx, k, rfl⟩⟩ := h
  · rfl
  · have hper : Function.Periodic (fun r : ℝ => relGerm b a x (r, t)) 1 := fun r =>
      hba.relGerm_add_one hx r t
    have h1 := hper.int_mul k (σ + u)
    simp only [mul_one] at h1
    rw [← h1]
    congr 2
    ring

/-- Near a parameter in the interior of its window a map of a relative band germ is smooth. -/
theorem eventually_contMDiffAt_relGerm (hba : IsRelBandGerm I s χ δ b a)
    (hσ : window (relPer n m) x ∈ 𝓝 σ) :
    ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (relGerm b a x) q := by
  induction x using Fin.addCases with
  | left i =>
    rw [relGerm_castAdd]
    exact Filter.Eventually.of_forall fun q => (hba.isBandGerm.1 i).contMDiffAt
  | right j =>
    rw [relGerm_natAdd]
    have hσ' : σ ∈ Ioo (0 : ℝ) 1 := by simpa using window_mem_nhds_iff.1 hσ
    have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
    filter_upwards [hopen.mem_nhds (show ((σ, 0) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 from
      ⟨hσ', by norm_num, by norm_num⟩)] with q hq
    exact (hba.contMDiffOn j q ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩).contMDiffAt
      (Filter.mem_of_superset (hopen.mem_nhds hq)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

/-- Near a parameter in the interior of its window a centre line of a relative band germ is
smooth. -/
theorem eventually_contMDiffAt_core (hba : IsRelBandGerm I s χ δ b a)
    (hσ : window (relPer n m) x ∈ 𝓝 σ) :
    ∀ᶠ t in 𝓝 σ, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun t => relGerm b a x (t, 0)) t := by
  have hc : ContinuousAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) σ := by fun_prop
  filter_upwards [hc.eventually (hba.eventually_contMDiffAt_relGerm hσ)] with t ht
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => ((t, 0) : ℝ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  exact ht.comp t h1.contMDiffAt

/-- The points of the centre lines at the parameters in the interior of the windows are interior
points of the manifold. -/
theorem isInteriorPoint_relGerm (hba : IsRelBandGerm I s χ δ b a)
    (hσ : window (relPer n m) x ∈ 𝓝 σ) : I.IsInteriorPoint (relGerm b a x (σ, 0)) := by
  induction x using Fin.addCases with
  | left i => simpa using hba.isBandGerm.2.2.2.2 i σ
  | right j => simpa using hba.isInteriorPoint j σ (by simpa using window_mem_nhds_iff.1 hσ)

/-- Two parameters which name the same point of the centre lines of a relative band germ are the
same parameter point. -/
theorem sameParam (hba : IsRelBandGerm I s χ δ b a) (hσ : σ ∈ window (relPer n m) x)
    (hσ' : σ' ∈ window (relPer n m) x') (h : relGerm b a x (σ, 0) = relGerm b a x' (σ', 0)) :
    SameParam (relPer n m) x x' σ σ' := by
  induction x using Fin.addCases with
  | left i =>
    induction x' using Fin.addCases with
    | left i' =>
      simp only [relGerm_castAdd] at h
      obtain ⟨rfl, k, hk⟩ := hba.isBandGerm.2.2.2.1 i i' σ σ' h
      exact ⟨rfl, Or.inr ⟨relPer_castAdd i, k, hk⟩⟩
    | right j' =>
      simp only [relGerm_castAdd, relGerm_natAdd] at h
      rw [window_eq_Icc (relPer_natAdd j')] at hσ'
      exact absurd h (hba.core_ne i j' σ σ' hσ')
  | right j =>
    rw [window_eq_Icc (relPer_natAdd j)] at hσ
    induction x' using Fin.addCases with
    | left i' =>
      simp only [relGerm_castAdd, relGerm_natAdd] at h
      exact absurd h.symm (hba.core_ne i' j σ' σ hσ)
    | right j' =>
      rw [window_eq_Icc (relPer_natAdd j')] at hσ'
      simp only [relGerm_natAdd] at h
      obtain ⟨rfl, rfl⟩ := hba.core_injective j j' σ hσ σ' hσ' h
      exact sameParam_self _ _ _

/-- **A relative band germ is a system of germs**: its closed germs and its rectangles, as one
system of maps of the strip, have the properties common to closed band germs and relative
ones. -/
theorem isGermSystem (hba : IsRelBandGerm I s χ δ b a) :
    IsGermSystem I (relGerm b a) (relPer n m) where
  periodic _ hx σ t := hba.relGerm_add_one hx σ t
  contMDiffAt _ _ _ h :=
    (hba.eventually_contMDiffAt_relGerm (window_mem_nhds_iff.2 h)).self_of_nhds
  sameParam _ _ _ hσ _ hσ' h := hba.sameParam hσ hσ' h
  isInteriorPoint _ _ _ h := hba.isInteriorPoint_relGerm (window_mem_nhds_iff.2 h)

/-- The ends of an arc of a relative band germ are collar bands. -/
theorem exists_collar (hba : IsRelBandGerm I s χ δ b a) (hx : relPer n m x = false) :
    ∃ i i', ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      relGerm b a x (σ, t) = collarBand s (χ i) (σ, -t) ∧
        relGerm b a x (1 - σ, t) = collarBand s (χ i') (σ, t) := by
  induction x using Fin.addCases with
  | left i => simp at hx
  | right j => simpa using hba.isCollared.2.2 j

/-- **The ends of the arcs.**  A parameter of a curve of a relative band germ which is not in the
interior of its window is an end of an arc: its point is the corner `(0, 0)` of the collar band
of one of the charts, and the centre line of this collar band is part of the arc. -/
theorem exists_collar_of_window_notMem_nhds (hba : IsRelBandGerm I s χ δ b a)
    (hσ : σ ∈ window (relPer n m) x) (hσ' : window (relPer n m) x ∉ 𝓝 σ) :
    ∃ i, relGerm b a x (σ, 0) = collarBand s (χ i) (0, 0) ∧
      ∀ τ ∈ Icc 0 δ, ∃ σ₁ ∈ window (relPer n m) x,
        relGerm b a x (σ₁, 0) = collarBand s (χ i) (τ, 0) := by
  obtain ⟨hx, h01⟩ := eq_zero_or_eq_one_of_window_notMem_nhds hσ hσ'
  obtain ⟨i, i', hcol⟩ := hba.exists_collar hx
  have hδ := hba.isCollared.1
  have hδ' := hba.isCollared.2.1
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [window_eq_Icc hx]
  rcases h01 with rfl | rfl
  · refine ⟨i, ?_, fun τ hτ => ⟨τ, ⟨hτ.1, by linarith [hτ.2]⟩, ?_⟩⟩
    · simpa using (hcol 0 ⟨le_rfl, hδ.le⟩ 0 h0).1
    · simpa using (hcol τ hτ 0 h0).1
  · refine ⟨i', ?_, fun τ hτ => ⟨1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, ?_⟩⟩
    · simpa using (hcol 0 ⟨le_rfl, hδ.le⟩ 0 h0).2
    · exact (hcol τ hτ 0 h0).2

/-- The centre lines of a relative band germ are continuous on their windows. -/
theorem continuousOn_core (hba : IsRelBandGerm I s χ δ b a) (x : Fin (n + m)) :
    ContinuousOn (fun σ => relGerm b a x (σ, 0)) (window (relPer n m) x) := by
  induction x using Fin.addCases with
  | left i =>
    rw [relGerm_castAdd]
    exact ((hba.isBandGerm.1 i).continuous.comp (by fun_prop)).continuousOn
  | right j =>
    rw [relGerm_natAdd, window_eq_Icc (relPer_natAdd j)]
    exact (hba.contMDiffOn j).continuousOn.comp (by fun_prop) fun σ hσ =>
      ⟨hσ, by norm_num, by norm_num⟩

/-- **Smooth representatives.**  Near a parameter in the interior of its window, a map of a
relative band germ agrees with a smooth map of the whole plane whose centre line lies in the
interior of the manifold: a rectangle is composed with smooth clamps of its two parameters. -/
theorem exists_contMDiff_eventuallyEq (hba : IsRelBandGerm I s χ δ b a)
    (hσ : window (relPer n m) x ∈ 𝓝 σ) :
    ∃ g : ℝ × ℝ → W, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧ (∀ r, I.IsInteriorPoint (g (r, 0))) ∧
      g =ᶠ[𝓝 (σ, 0)] relGerm b a x := by
  induction x using Fin.addCases with
  | left i =>
    exact ⟨b i, hba.isBandGerm.1 i, hba.isBandGerm.2.2.2.2 i, by rw [relGerm_castAdd]⟩
  | right j =>
    rw [relGerm_natAdd]
    have hσ' : σ ∈ Ioo (0 : ℝ) 1 := by simpa using window_mem_nhds_iff.1 hσ
    -- a margin `ε` with `ε < σ < 1 - ε`
    set ε : ℝ := min σ (1 - σ) / 2 with hε
    have hmin : 0 < min σ (1 - σ) := lt_min hσ'.1 (by linarith [hσ'.2])
    have hε0 : 0 < ε := half_pos hmin
    have hεσ : ε < σ := (half_lt_self hmin).trans_le (min_le_left _ _)
    have hεσ' : σ < 1 - ε := by
      have := (half_lt_self hmin).trans_le (min_le_right σ (1 - σ))
      linarith
    obtain ⟨c₁, hc₁, -, hc₁id, hc₁b⟩ :=
      SmoothReparam.exists_clamp (a := 1 / 2 - ε) (b := 1 / 2) (by linarith) (by linarith)
    obtain ⟨c₂, hc₂, -, hc₂id, hc₂b⟩ :=
      SmoothReparam.exists_clamp (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    set φ : ℝ × ℝ → ℝ × ℝ := fun q => (1 / 2 + c₁ (q.1 - 1 / 2), c₂ q.2) with hφ
    have hφsm : ContDiff ℝ ∞ φ :=
      (contDiff_const.add (hc₁.comp (contDiff_fst.sub contDiff_const))).prodMk
        (hc₂.comp contDiff_snd)
    have hφmem : ∀ q, φ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun q => by
      have h1 := abs_lt.1 (hc₁b (q.1 - 1 / 2))
      have h2 := abs_lt.1 (hc₂b q.2)
      refine ⟨⟨?_, ?_⟩, h2.1, h2.2⟩
      · change 0 < 1 / 2 + c₁ (q.1 - 1 / 2)
        linarith [h1.1]
      · change 1 / 2 + c₁ (q.1 - 1 / 2) < 1
        linarith [h1.2]
    have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
    have hφ0 : ∀ r : ℝ, (φ (r, 0)).2 = 0 := fun r => by
      simpa [hφ] using hc₂id 0 (by norm_num)
    refine ⟨fun q => a j (φ q), fun q => ?_, fun r => ?_, ?_⟩
    · have hq := hφmem q
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (φ q) :=
        (hba.contMDiffOn j (φ q)
          ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩).contMDiffAt
          (Filter.mem_of_superset (hopen.mem_nhds hq)
            (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      exact h1.comp q hφsm.contMDiff.contMDiffAt
    · have h1 : φ (r, 0) = ((φ (r, 0)).1, 0) := Prod.ext rfl (hφ0 r)
      change I.IsInteriorPoint (a j (φ (r, 0)))
      rw [h1]
      exact hba.isInteriorPoint j _ (hφmem (r, 0)).1
    · have hnhds : Ioo ε (1 - ε) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2) ∈ 𝓝 ((σ, 0) : ℝ × ℝ) :=
        (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hεσ, hεσ'⟩, by norm_num, by norm_num⟩
      filter_upwards [hnhds] with q hq
      have e1 : c₁ (q.1 - 1 / 2) = q.1 - 1 / 2 :=
        hc₁id _ (abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
      have e2 : c₂ q.2 = q.2 := hc₂id _ (abs_le.2 ⟨hq.2.1.le, hq.2.2.le⟩)
      change a j (φ q) = a j q
      congr 1
      refine Prod.ext ?_ e2
      change 1 / 2 + c₁ (q.1 - 1 / 2) = q.1
      rw [e1]
      ring

end IsRelBandGerm

/-! ### Shadows of the collars -/

omit [TopologicalSpace W] in
/-- The shadow of a point of a collar band is the point of the surface with the coordinates of
its parameters. -/
theorem proj_collarBand (hps : ∀ y, p (s y) = y)
    (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (q : ℝ × ℝ) :
    p (collarBand s χ q) = χ.symm (halfPoint q.1 q.2) :=
  hps _

namespace IsStandardEnds

variable [ChartedSpace (EuclideanHalfSpace 2) F]

omit [TopologicalSpace W]

/-- The points of the half-plane with coordinates of absolute value at most `1` lie in the image
of every chart of framed points in standard position. -/
theorem halfPoint_mem_target (hst : IsStandardEnds s ξ χ) (i : Fin k) {σ t : ℝ} (hσ : σ ≤ 1)
    (ht : |t| ≤ 1) : halfPoint σ t ∈ (χ i).target := by
  apply hst.ball_subset i
  change ‖(!₂[max σ 0, t] : EuclideanSpace ℝ (Fin 2))‖ < 2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : (0 : ℝ) ≤ max σ 0 := le_max_right _ _
  have h1 : max σ 0 ≤ 1 := max_le hσ zero_le_one
  have h2 : ‖(max σ 0 : ℝ)‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith
  have h3 : ‖t‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg t]
  calc √(‖(!₂[max σ 0, t] : EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 +
        ‖(!₂[max σ 0, t] : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2) ≤ √2 := by
        apply Real.sqrt_le_sqrt
        have e0 : (!₂[max σ 0, t] : EuclideanSpace ℝ (Fin 2)) 0 = max σ 0 := rfl
        have e1 : (!₂[max σ 0, t] : EuclideanSpace ℝ (Fin 2)) 1 = t := rfl
        rw [e0, e1]
        linarith
    _ < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num

/-- The points of the surface with small coordinates in a chart of framed points in standard
position lie in the domain of the chart. -/
theorem symm_halfPoint_mem_source (hst : IsStandardEnds s ξ χ) (i : Fin k) {σ t : ℝ}
    (hσ : σ ≤ 1) (ht : |t| ≤ 1) : (χ i).symm (halfPoint σ t) ∈ (χ i).source :=
  (χ i).map_target (hst.halfPoint_mem_target i hσ ht)

/-- The point of the surface with the coordinates `(σ, t)` in a chart of framed points in
standard position is a boundary point exactly if `σ ≤ 0`. -/
theorem isBoundaryPoint_symm_halfPoint_iff (hst : IsStandardEnds s ξ χ) (i : Fin k) {σ t : ℝ}
    (hσ : σ ≤ 1) (ht : |t| ≤ 1) :
    (𝓡∂ 2).IsBoundaryPoint ((χ i).symm (halfPoint σ t)) ↔ σ ≤ 0 := by
  rw [Brouwer.isBoundaryPoint_halfSpace_iff (χ i) (hst.symm_halfPoint_mem_source i hσ ht),
    (χ i).right_inv (hst.halfPoint_mem_target i hσ ht)]
  change max σ 0 = 0 ↔ σ ≤ 0
  exact max_eq_right_iff

/-- Two charts of framed points in standard position whose domains meet are the same chart. -/
theorem eq_of_mem_source (hst : IsStandardEnds s ξ χ) {i i' : Fin k} {y : F}
    (hy : y ∈ (χ i).source) (hy' : y ∈ (χ i').source) : i = i' := by
  by_contra hne
  exact Set.disjoint_left.1 (hst.disjoint hne) hy hy'

end IsStandardEnds

end Skein.RelFibred
