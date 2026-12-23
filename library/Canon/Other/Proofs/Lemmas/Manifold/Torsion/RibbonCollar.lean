import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreSecants
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCurve

/-!
# Ribbons near a core

The loops of a ribbon cycle on the core of a shifted tube lie in its punctured collar near the
core, and the closer to it the deeper their logarithmic coordinates.

## Main results

* `Canon.SmoothTriangulation.RibbonCycle.exists_loop_mem`;
* `Canon.SmoothTriangulation.RibbonCycle.exists_loop_mem_collar`;
* `Canon.SmoothTriangulation.RibbonCycle.exists_depth`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.SmoothTriangulation.RibbonCycle

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [Nonempty M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)} {δ : ℝ}
  (R : RibbonCycle F C δ) (S : ShiftedTube M)

/-- The loops close to the core lie in any open set that contains the core points of the cycle. -/
theorem exists_loop_mem {U : Set M} (hU : IsOpen U) (h0 : ∀ t, T'.extend (R.coreWeight t) ∈ U) :
    ∃ l₁ ∈ Ioo (0 : ℝ) 1, ∀ l ∈ Icc 0 l₁, ∀ t, R.loop l t ∈ U := by
  have hc : Continuous fun a : Icc (0 : ℝ) 1 × ℝ => R.loop a.1 a.2 := by
    have e : (fun a : Icc (0 : ℝ) 1 × ℝ => R.loop a.1 a.2) =
        fun a => T'.homeo ⟨R.curve a.1 a.2, R.curve_mem a.1.2 a.2⟩ :=
      funext fun a => T'.toTriangulation.extend_apply ⟨_, R.curve_mem a.1.2 a.2⟩
    rw [e]
    refine T'.homeo.continuous.comp (Continuous.subtype_mk ?_ _)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (R.continuous_coreWeight.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (R.continuous_outerWeight.comp continuous_snd))
  obtain ⟨V, W, hV, -, hV0, hW, hVW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (⟨0, by simp⟩ : Icc (0 : ℝ) 1))) isCompact_Icc (hU.preimage hc)
    (fun a ha => by
      obtain ⟨ha1, -⟩ := ha
      simpa [mem_preimage, show (a.1 : ℝ) = 0 by simp [mem_singleton_iff.1 ha1], loop, curve]
        using h0 a.2 : ({⟨0, by simp⟩} : Set (Icc (0 : ℝ) 1)) ×ˢ Icc (0 : ℝ) 1 ⊆ _)
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV' 0 (hV0 rfl)
  refine ⟨min (ε / 2) (1 / 2), ⟨lt_min (half_pos hε) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun l hl t => ?_⟩
  have hl1 : l ∈ Icc (0 : ℝ) 1 :=
    ⟨hl.1, (hl.2.trans (min_le_right _ _)).trans (by norm_num)⟩
  have hmem : R.loop l (Int.fract t) ∈ U := hVW (a := (⟨l, hl1⟩, Int.fract t)) ⟨hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hl.1]
    linarith [hl.2.trans (min_le_left _ _)]),
    hW ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩
  have hper : Function.Periodic (R.loop l) 1 := fun t => congrArg T'.extend (R.curve_periodic l t)
  rwa [show R.loop l (Int.fract t) = R.loop l t by
    simpa [Int.self_sub_floor] using hper.sub_int_mul_eq ⌊t⌋ (x := t)] at hmem

/-- Near the core the loops of a cycle are in the punctured collar. -/
theorem exists_loop_mem_collar (hcore : ∀ t, T'.extend (R.coreWeight t) ∈ S.core)
    (hzero : ∀ q ∈ S.core, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = 0) :
    ∃ l₁ ∈ Ioo (0 : ℝ) 1, ∀ l ∈ Ioc 0 l₁, ∀ t, R.loop l t ∈ S.collar := by
  obtain ⟨l₁, hl₁, h⟩ := R.exists_loop_mem S.isOpen_fullCollar fun t => by
    obtain ⟨u, hu⟩ := hcore t
    exact hu ▸ S.tube_curve_mem_fullCollar u
  refine ⟨l₁, hl₁, fun l hl t => (S.mem_collar_or_eq (h l ⟨hl.1.le, hl.2⟩ t)).resolve_right ?_⟩
  rintro ⟨u, hu⟩
  have := hzero _ ⟨u, hu.symm⟩
  rw [R.offWeight_loop ⟨hl.1.le, hl.2.trans hl₁.2.le⟩] at this
  exact hl.1.ne' this

/-- The loops closer to the core lie as deep as wished. -/
theorem exists_depth (hcore : ∀ t, T'.extend (R.coreWeight t) ∈ S.core) (L : ℝ) :
    ∃ l₀ > 0, ∀ l ∈ Ioc 0 l₀, ∀ t, ∀ p ∈ ShiftedTube.logDomain,
      S.logTube p = R.loop l t → p.2.2 < L := by
  set m := min (Real.exp L) (1 / 4)
  have hopen : IsOpen (S.tube '' (S.shift '' {x | ‖x.2‖ < m})) :=
    (IsLocalDiffeomorph.isLocalHomeomorph S.tube_localDiffeomorph).isOpenMap _
      (S.shift.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const))
  obtain ⟨l₀, hl₀, h⟩ := R.exists_loop_mem hopen fun t => by
    obtain ⟨u, hu⟩ := hcore t
    refine ⟨_, ⟨(u, 0), ?_, rfl⟩, ?_⟩
    · simp only [mem_ofPred_eq, norm_zero]
      exact lt_min (Real.exp_pos L) (by norm_num)
    · simpa [S.shift_apply, S.family_zero] using hu
  refine ⟨l₀, hl₀.1, fun l hl t p hp e => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := h l ⟨hl.1.le, hl.2⟩ t
  have hx4 : ‖x.2‖ < 1 / 4 := hx.trans_le (min_le_right _ _)
  obtain ⟨hw, k, hk⟩ := S.tube_eq_imp _ _ (S.norm_shift_lt hx4)
    (S.norm_shift_lt (p := ShiftedTube.logPolar p) (by rw [ShiftedTube.norm_logPolar]; exact hp))
    (hxe.trans e.symm)
  set y := ShiftedTube.logPolar p
  simp only [ShiftedTube.shift_apply] at hw hk
  have hf : S.family (‖x.2‖, y.1) = S.family (‖x.2‖, x.1) := by
    rw [hk]
    simpa using (show Function.Periodic (fun s => S.family (‖x.2‖, s)) 1 from
      S.family_periodic _).int_mul k x.1
  have hxy : ((y.1, x.2) : ℝ × ℂ) = y := S.shift.injective (Prod.ext rfl
    (show x.2 + S.family (‖x.2‖, y.1) = y.2 + S.family (‖y.2‖, y.1) by rw [hf, hw]))
  have hn : Real.exp p.2.2 = ‖x.2‖ := by
    rw [← ShiftedTube.norm_logPolar, show x.2 = y.2 from (congrArg Prod.snd hxy :)]
  exact Real.exp_lt_exp.1 (hn.trans_lt (hx.trans_le (min_le_left _ _)))

end Canon.SmoothTriangulation.RibbonCycle

end
