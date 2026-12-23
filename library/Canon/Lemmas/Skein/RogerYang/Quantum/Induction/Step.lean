/-
The step of the induction on the number of arcs.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Crossing
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Loops
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Middle
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.SamePuncture
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.SideLoopStep
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.TwoPunctures
import Canon.Lemmas.Skein.RogerYang.Quantum.Reduction

/-!
# One step of the induction on arcs

Replacing every even class with `N + 1` arcs by the resolution of a highest pair, and every odd
one by `0`, carries the relations among links with at most `N + 1` arcs to the relations among
links with at most `N`: all choices of the pair agree modulo the latter, a crossing and the loops
pass to the resolutions, and a pair lower down agrees with the highest one.

## Main statements

* `Skein.RogerYang.Quantum.IsResolutionChoice.smul_sub_mem`: all top pairs agree.
* `Skein.RogerYang.Quantum.IsResolutionChoice.reduceAt_mem_span`: the step.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R] {s : Rˣ} {u : V → Rˣ}

/-- A top resolution needs two ends at its puncture. -/
theorem IsTopResolution.one_lt_endsIn (hV : V.Finite) {v : V} {L Ll Lr : Link V}
    (h : IsTopResolution o v.1 L Ll Lr) : 1 < endsIn L {v.1} := by
  classical
  obtain ⟨φ, L₀, h₀, ⟨⟨hb, ψ, g, -, hψ, hφe, hiff⟩, hp, hl, -, hdl, -⟩, -⟩ := h
  have hfst : ∀ z : ℝ, |z| ≤ 3 → (φ !₂[0, 0, z]).1 = v.1 := fun z _ => by
    rw [hφe]
    simpa using hψ
  have := endsIn_eq_of_strands hb.1.continuous.continuousOn hb.2.2 hiff hfst
    (singleton_subset_iff.2 v.2) abs_one hp hl hdl
  rw [if_pos (mem_singleton v.1), endsIn_eq_of_mk_eq hV (singleton_subset_iff.2 v.2) h₀] at this
  omega

/-- The relations are step relations. -/
theorem relatorsBelow_subset_stepRelators {N : ℕ} :
    Submodule.span R (relatorsBelow o R s u N) ≤ Submodule.span R (stepRelators o R s u N) :=
  Submodule.span_mono subset_union_left

variable [SigmaCompactSpace Sbar] {r : LinkClass V → LinkClass V →₀ R} {N : ℕ}

/-- **All top pairs agree:** the chosen combination is the resolution of any of them, divided by
the variable of its puncture. -/
theorem IsResolutionChoice.smul_sub_mem (hr : IsResolutionChoice o s u r) (hV : V.Finite) {v : V}
    {L Ll Lr : Link V} (hpar : parity L = 0) (harc : arcCount L = N + 1)
    (h : IsTopResolution o v.1 L Ll Lr) :
    (u v : R) • r (LinkClass.mk L) - resolution s Ll Lr ∈
      Submodule.span R (relatorsBelow o R s u (N + 1)) := by
  obtain ⟨w, Xl, Xr, hX, he⟩ := hr.2 L hpar (by omega)
  have hN : HasArcsBelow (N + 2) L := hasArcsBelow_iff.2 (by omega)
  rw [he, smul_smul]
  rcases eq_or_ne w v with rfl | hne
  · rw [Units.mul_inv, one_smul]
    exact resolution_sub_resolution_mem_of_isTopResolution o R s u hV w hX h hN
  · obtain ⟨Yl, Yr, hY, hc⟩ := exists_isTopResolution_commute (u := u) (s := s) hV hne hX
      (h.one_lt_endsIn hV) hN
    have h1 := Submodule.smul_mem _ (((u w)⁻¹ : Rˣ) : R) hc
    have h2 := resolution_sub_resolution_mem_of_isTopResolution o R s u hV v hY h hN
    rw [smul_sub, smul_smul, smul_smul, Units.inv_mul, one_smul, mul_comm] at h1
    simpa only [sub_add_sub_cancel] using add_mem h1 h2

omit [SigmaCompactSpace Sbar] in
/-- An even link with arcs has a puncture with two ends. -/
theorem IsResolutionChoice.exists_one_lt_endsIn (hr : IsResolutionChoice o s u r) (hV : V.Finite)
    {L : Link V} (hpar : parity L = 0) (harc : arcCount L ≠ 0) :
    ∃ v : V, 1 < endsIn L {v.1} := by
  obtain ⟨v, Ll, Lr, h, -⟩ := hr.2 L hpar harc
  exact ⟨v, h.one_lt_endsIn hV⟩

omit [SigmaCompactSpace Sbar] in
/-- A class of the top degree is replaced. -/
theorem reduceAt_mk {L : Link V} (h : arcCount L = N + 1) :
    reduceAt classArcs r (N + 1) (Finsupp.single (LinkClass.mk L) 1) = r (LinkClass.mk L) :=
  reduceAt_single classArcs r h

omit [SigmaCompactSpace Sbar] in
/-- A class of lower degree is kept. -/
theorem reduceAt_mk_of_lt {L : Link V} (h : arcCount L < N + 1) :
    reduceAt classArcs r (N + 1) (Finsupp.single (LinkClass.mk L) 1) =
      Finsupp.single (LinkClass.mk L) 1 :=
  reduceAt_single_of_ne classArcs r (by rw [classArcs_mk]; omega)

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [SigmaCompactSpace Sbar] in
/-- A unit multiple can be cancelled. -/
theorem mem_of_units_smul_mem {M : Type*} [AddCommGroup M] [Module R M] {W : Submodule R M}
    (c : Rˣ) {x : M} (h : (c : R) • x ∈ W) : x ∈ W := by
  simpa [smul_smul] using W.smul_mem ((c⁻¹ : Rˣ) : R) h

/-- **A crossing passes to the resolutions.** -/
theorem IsResolutionChoice.reduceAt_crossing_mem (hr : IsResolutionChoice o s u r) (hV : V.Finite)
    {x : LinkClass V →₀ R} (hx : x ∈ crossingRelatorsBelow o R s (N + 2)) :
    reduceAt classArcs r (N + 1) x ∈ Submodule.span R (stepRelators o R s u (N + 1)) := by
  obtain ⟨Lp, LA, LB, hT, hN, rfl⟩ := hx
  obtain ⟨⟨hA, hA'⟩, hB, hB'⟩ := parity_eq_of_isCrossingTriple hT
  rw [map_sub, map_sub, map_smul, map_smul]
  rcases (Nat.lt_succ_iff.1 (hasArcsBelow_iff.1 hN)).lt_or_eq with hlt | heq
  · rw [reduceAt_mk_of_lt hlt, reduceAt_mk_of_lt (hA ▸ hlt), reduceAt_mk_of_lt (hB ▸ hlt)]
    exact Submodule.subset_span (Or.inl (crossingRelatorsBelow_subset o R s u _
      ⟨Lp, LA, LB, hT, hasArcsBelow_iff.2 hlt, rfl⟩))
  rw [reduceAt_mk heq, reduceAt_mk (hA.trans heq), reduceAt_mk (hB.trans heq)]
  by_cases hp : parity Lp = 0
  · obtain ⟨v, hv⟩ := hr.exists_one_lt_endsIn hV hp (by omega)
    obtain ⟨Pl, Pr, Al, Ar, Bl, Br, tP, tA, tB, hrel⟩ :=
      exists_crossing_resolutions (s := s) (u := u) hV v hT hv hN
    refine relatorsBelow_subset_stepRelators (mem_of_units_smul_mem (u v) ?_)
    have h := sub_mem (sub_mem (hr.smul_sub_mem hV hp heq tP)
      (Submodule.smul_mem _ ((s ^ 2 : Rˣ) : R)
        (hr.smul_sub_mem hV (hA'.trans hp) (hA.trans heq) tA)))
      (Submodule.smul_mem _ ((s⁻¹ ^ 2 : Rˣ) : R)
        (hr.smul_sub_mem hV (hB'.trans hp) (hB.trans heq) tB))
    convert add_mem h hrel using 1
    module
  · simp [hr.1 _ hp, hr.1 LA (hA' ▸ hp), hr.1 LB (hB' ▸ hp)]

/-- **The step of the induction.** -/
theorem IsResolutionChoice.reduceAt_mem_span (hr : IsResolutionChoice o s u r) (hV : V.Finite)
    {x : LinkClass V →₀ R} (hx : x ∈ stepRelators o R s u (N + 2)) :
    reduceAt classArcs r (N + 1) x ∈ Submodule.span R (stepRelators o R s u (N + 1)) := by
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact hr.reduceAt_crossing_mem hV hx
  · -- two ends anywhere at a puncture
    obtain ⟨v, Lp, Ll, Lr, hT, hN, rfl⟩ := hx
    obtain ⟨⟨hl, hl'⟩, hr', hr''⟩ := resolution_counts_of_isPunctureTriple hT
    have hle := Nat.lt_succ_iff.1 (hasArcsBelow_iff.1 hN)
    rw [map_sub, map_sub, map_smul, map_smul, map_smul, sub_sub,
      reduceAt_mk_of_lt (r := r) (L := Ll) (by omega),
      reduceAt_mk_of_lt (r := r) (L := Lr) (by omega)]
    change _ - resolution s Ll Lr ∈ _
    rcases hle.lt_or_eq with hlt | heq
    · rw [reduceAt_mk_of_lt hlt]
      exact Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨v, Lp, Ll, Lr, hT, hasArcsBelow_iff.2 hlt, by rw [resolution, sub_sub]⟩))))
    rw [reduceAt_mk heq]
    by_cases hp : parity Lp = 0
    · obtain ⟨Xl, Xr, hX, hc⟩ :=
        exists_isTopResolution_of_isPunctureTriple (s := s) (u := u) hV v hT hN
      refine relatorsBelow_subset_stepRelators ?_
      simpa only [sub_sub_sub_cancel_right] using sub_mem (hr.smul_sub_mem hV hp heq hX) hc
    · rw [hr.1 _ hp, smul_zero, zero_sub, neg_mem_iff, resolution]
      exact add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr
          ⟨Ll, hl' ▸ hp, hasArcsBelow_iff.2 (by omega), rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr
          ⟨Lr, hr'' ▸ hp, hasArcsBelow_iff.2 (by omega), rfl⟩)))
  · -- a trivial loop
    obtain ⟨L, L', hU, hN, rfl⟩ := hx
    obtain ⟨ha, hp'⟩ := parity_eq_of_isTrivialLoopUnion hU
    rw [map_add, map_smul]
    rcases (Nat.lt_succ_iff.1 (hasArcsBelow_iff.1 hN)).lt_or_eq with hlt | heq
    · rw [reduceAt_mk_of_lt hlt, reduceAt_mk_of_lt (ha ▸ hlt)]
      exact Submodule.subset_span (Or.inl (Or.inl (Or.inr
        ⟨L, L', hU, hasArcsBelow_iff.2 hlt, rfl⟩)))
    rw [reduceAt_mk heq, reduceAt_mk (ha.trans heq)]
    by_cases hp : parity L = 0
    · obtain ⟨v, hv⟩ := hr.exists_one_lt_endsIn hV hp (by omega)
      obtain ⟨Ll, Lr, Ll', Lr', hT, hT', hUl, hUr⟩ := exists_trivialLoop_resolutions hV v hU hv
      obtain ⟨hNl, hNr⟩ := hT.hasArcsBelow hN
      refine relatorsBelow_subset_stepRelators (mem_of_units_smul_mem (u v) ?_)
      set c := ((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R) with hc
      have h := add_mem (hr.smul_sub_mem hV (hp'.trans hp) (ha.trans heq) hT')
        (Submodule.smul_mem _ c (hr.smul_sub_mem hV hp heq hT))
      have hl := Submodule.smul_mem _ (s : R) (Submodule.subset_span (R := R)
        (show _ ∈ relatorsBelow o R s u (N + 1) from Or.inl (Or.inr ⟨Ll, Ll', hUl, hNl, rfl⟩)))
      have hr₂ := Submodule.smul_mem _ ((s⁻¹ : Rˣ) : R) (Submodule.subset_span (R := R)
        (show _ ∈ relatorsBelow o R s u (N + 1) from Or.inl (Or.inr ⟨Lr, Lr', hUr, hNr, rfl⟩)))
      convert add_mem h (add_mem hl hr₂) using 1
      simp only [resolution, hc]
      module
    · simp [hr.1 _ hp, hr.1 L' (hp' ▸ hp)]
  · -- a loop around a puncture
    obtain ⟨v₀, L, L', hU, hN, rfl⟩ := hx
    obtain ⟨ha, hp'⟩ := parity_eq_of_isPunctureLoopUnion hU
    rcases (Nat.lt_succ_iff.1 (hasArcsBelow_iff.1 hN)).lt_or_eq with hlt | heq
    · rw [map_sub, map_smul, reduceAt_mk_of_lt hlt, reduceAt_mk_of_lt (ha ▸ hlt)]
      exact Submodule.subset_span (Or.inl (Or.inr
        ⟨v₀, L, L', hU, hasArcsBelow_iff.2 hlt, rfl⟩))
    by_cases hv₀ : 0 < endsIn L {v₀.1}
    · exact Submodule.map_span_le (reduceAt classArcs r (N + 1))
        (crossingRelatorsBelow o R s (N + 2)) _ |>.2
          (fun y hy => hr.reduceAt_crossing_mem hV hy)
          (Submodule.mem_map_of_mem (single_punctureLoop_sub_mem hV o R s v₀ hU hv₀ hN))
    rw [map_sub, map_smul, reduceAt_mk heq, reduceAt_mk (ha.trans heq)]
    by_cases hp : parity L = 0
    · obtain ⟨v, hv⟩ := hr.exists_one_lt_endsIn hV hp (by omega)
      have hne : v₀ ≠ v := fun e => hv₀ (e ▸ (zero_lt_one.trans hv))
      obtain ⟨Ll, Lr, Ll', Lr', hT, hT', hUl, hUr⟩ :=
        exists_punctureLoop_resolutions hV hne hU hv
      obtain ⟨hNl, hNr⟩ := hT.hasArcsBelow hN
      refine relatorsBelow_subset_stepRelators (mem_of_units_smul_mem (u v) ?_)
      set c := ((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R) with hc
      have h := sub_mem (hr.smul_sub_mem hV (hp'.trans hp) (ha.trans heq) hT')
        (Submodule.smul_mem _ c (hr.smul_sub_mem hV hp heq hT))
      have hl := Submodule.smul_mem _ (s : R) (Submodule.subset_span (R := R)
        (show _ ∈ relatorsBelow o R s u (N + 1) from Or.inr ⟨v₀, Ll, Ll', hUl, hNl, rfl⟩))
      have hr₂ := Submodule.smul_mem _ ((s⁻¹ : Rˣ) : R) (Submodule.subset_span (R := R)
        (show _ ∈ relatorsBelow o R s u (N + 1) from Or.inr ⟨v₀, Lr, Lr', hUr, hNr, rfl⟩))
      convert add_mem h (add_mem hl hr₂) using 1
      simp only [resolution, hc]
      module
    · simp [hr.1 _ hp, hr.1 L' (hp' ▸ hp)]
  · obtain ⟨L, hp, hN, rfl⟩ := hx
    rcases (Nat.lt_succ_iff.1 (hasArcsBelow_iff.1 hN)).lt_or_eq with hlt | heq
    · rw [reduceAt_mk_of_lt hlt]
      exact Submodule.subset_span (Or.inr ⟨L, hp, hasArcsBelow_iff.2 hlt, rfl⟩)
    · rw [reduceAt_mk heq, hr.1 _ hp]
      exact zero_mem _

end Skein.RogerYang.Quantum
