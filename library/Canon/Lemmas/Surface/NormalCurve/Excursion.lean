/-
Removing a returning excursion of a curve of a curve system of a triangulated surface.
-/
import Canon.Lemmas.Surface.NormalCurve.Excursion.Free
import Canon.Lemmas.Surface.NormalCurve.UTurn.Arc
import Canon.Lemmas.Surface.NormalCurve.UTurn.Smooth
import Canon.Lemmas.Surface.NormalCurve.UTurn.Surgery

/-!
# Removing a returning excursion

Let the closed curves of a curve system of a triangulated surface without boundary cross the
edges transversally, and let one of them, cut by the edges into pieces, have a *returning
excursion*: a piece `j₁` ends on a side of its face, a later piece `j₂` of the same face starts
on the same side, and no point of the curves lies on this side strictly between the two points.
Then the arc of the curve from a time before the end of the piece `j₁` to a time after the
start of the piece `j₂` can be replaced by an arc of this face, which meets no edge and no
other point of the curves: the result is a curve system which crosses the edges transversally.

For a returning piece this is the U-turn move (`Surface.IdealTriangulation.exists_surgery`),
where the old and the new arc are homotopic in the surface.  In general they are not: the
excursion may run around a puncture.  So nothing is said here about homotopy; the statement
names the new arc, for the users who fill the puncture.

## Main statements

* `Surface.IdealTriangulation.isCurveSystem_update_spliceCurve`: splicing an arc into a curve
  system gives a curve system which crosses the edges transversally.
* `Surface.IdealTriangulation.IsCutStructure.exists_excursion_splice`: the arc which removes a
  returning excursion.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **Splicing an arc into a curve system, without a homotopy.**  Let `ν` be a path which is
smooth, regular and injective on `[a, b]`, `b < a + 1`, agrees with the curve `γ i` of a curve
system just before `a` and just after `b`, and meets no curve of the system between `a` and
`b` and no edge on `[a, b]`.  Then the system with `γ i` replaced by the closed curve which is
`ν` on `[a, b]` and `γ i` on `[b, a + 1]` is a curve system, and crosses the edges
transversally if the old one did. -/
theorem isCurveSystem_update_spliceCurve {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (ht : ∀ j, lam.IsEdgeTransverse (γ j)) (i : Fin n) {a b : ℝ} (hab : a < b)
    (hb : b < a + 1) {ν : ℝ → S}
    (hν : ∀ s ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ ν s)
    (hνa : ∀ᶠ s in 𝓝[≤] a, ν s = γ i s) (hνb : ∀ᶠ s in 𝓝[≥] b, ν s = γ i s)
    (hd : ∀ s ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ν s ≠ 0)
    (hint : ∀ s ∈ Icc a b, (𝓡∂ 2).IsInteriorPoint (ν s))
    (hinj : InjOn ν (Icc a b))
    (hdisj : ∀ s ∈ Ioo a b, ν s ∉ ⋃ j, range (γ j))
    (hedge : ∀ s ∈ Icc a b, ∀ e, ν s ∉ lam.edgeSet e) :
    IsCurveSystem (Function.update γ i (spliceCurve a b (γ i) ν)) ∧
      ∀ j, lam.IsEdgeTransverse (Function.update γ i (spliceCurve a b (γ i) ν) j) := by
  have hp := hγ.periodic i
  have hνa' : ν a = γ i a := hνa.self_of_nhdsWithin self_mem_Iic
  have hνb' : ν b = γ i b := hνb.self_of_nhdsWithin self_mem_Ici
  have hr := sub_floor_sub_mem_Ico a
  have hQ := spliceCurve_eq_or_of_ends (κ := γ i) hνa' hνb'
  have hA : ∀ s₀, s₀ - ⌊s₀ - a⌋ ≤ b →
      spliceCurve a b (γ i) ν =ᶠ[𝓝 s₀] fun s => ν (s - ⌊s₀ - a⌋) := fun s₀ h =>
    spliceCurve_eventuallyEq_of_le hp hab hb hνa hνb h
  have hB : ∀ s₀, b < s₀ - ⌊s₀ - a⌋ → spliceCurve a b (γ i) ν =ᶠ[𝓝 s₀] γ i :=
    fun s₀ h => spliceCurve_eventuallyEq_of_lt hp hab h
  -- the spliced curve against the other curves, and against itself
  have hother : ∀ (s : ℝ) (j : Fin n) (t : ℝ), j ≠ i → spliceCurve a b (γ i) ν s ≠ γ j t := by
    intro s j t hj h
    rcases hQ s with ⟨hm, e⟩ | ⟨-, e⟩
    · exact hdisj _ hm (mem_iUnion.2 ⟨j, t, h.symm.trans e⟩)
    · exact hj (hγ.eq_imp _ _ _ _ (e.symm.trans h)).1.symm
  have hself : ∀ s s' : ℝ, spliceCurve a b (γ i) ν s = spliceCurve a b (γ i) ν s' →
      ∃ k : ℤ, s' = s + k := by
    intro s s' h
    have key : s - ⌊s - a⌋ = s' - ⌊s' - a⌋ → ∃ k : ℤ, s' = s + k := by
      intro hk
      refine ⟨⌊s' - a⌋ - ⌊s - a⌋, ?_⟩
      push_cast
      linarith
    rcases hQ s with ⟨hm, e⟩ | ⟨-, e⟩ <;> rcases hQ s' with ⟨hm', e'⟩ | ⟨-, e'⟩
    · exact key (hinj ⟨hm.1.le, hm.2.le⟩ ⟨hm'.1.le, hm'.2.le⟩ (e.symm.trans (h.trans e')))
    · exact (hdisj _ hm (mem_iUnion.2 ⟨i, _, e'.symm.trans (h.symm.trans e)⟩)).elim
    · exact (hdisj _ hm' (mem_iUnion.2 ⟨i, _, e.symm.trans (h.trans e')⟩)).elim
    · obtain ⟨-, k, hk⟩ := hγ.eq_imp i i _ _ (e.symm.trans (h.trans e'))
      have h1 := hr s
      have h2 := hr s'
      have hk0 : k = 0 := by
        have h3 : (k : ℝ) < 1 := by linarith [h1.1, h2.2]
        have h4 : (-1 : ℝ) < k := by linarith [h1.2, h2.1]
        have h3' : k < 1 := by exact_mod_cast h3
        have h4' : -1 < k := by exact_mod_cast h4
        omega
      rw [hk0, Int.cast_zero, add_zero] at hk
      exact key hk.symm
  have hi : Function.update γ i (spliceCurve a b (γ i) ν) i = spliceCurve a b (γ i) ν :=
    Function.update_self _ _ _
  have hne : ∀ j, j ≠ i → Function.update γ i (spliceCurve a b (γ i) ν) j = γ j := fun j hj =>
    Function.update_of_ne hj _ _
  refine ⟨⟨fun j => ?_, fun j => ?_, fun j s => ?_, fun j j' s s' h => ?_, fun j s => ?_⟩,
    fun j => ?_⟩
  · by_cases hj : j = i
    · rw [hj, hi]
      intro s₀
      rcases le_or_gt (s₀ - ⌊s₀ - a⌋) b with h | h
      · have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s => ν (s - ⌊s₀ - a⌋)) s₀ :=
          ContMDiffAt.comp s₀ (hν _ ⟨(hr s₀).1, h⟩)
            (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
        exact h1.congr_of_eventuallyEq (hA s₀ h)
      · exact (hγ.contMDiff i s₀).congr_of_eventuallyEq (hB s₀ h)
    · rw [hne j hj]
      exact hγ.contMDiff j
  · by_cases hj : j = i
    · rw [hj, hi]
      exact spliceCurve_periodic a b (γ i) ν
    · rw [hne j hj]
      exact hγ.periodic j
  · by_cases hj : j = i
    · rw [hj, hi]
      rcases le_or_gt (s - ⌊s - a⌋) b with h | h
      · rw [(hA s h).mfderiv_eq]
        exact mfderiv_comp_sub_ne_zero ((hν _ ⟨(hr s).1, h⟩).mdifferentiableAt (by simp))
          (hd _ ⟨(hr s).1, h⟩)
      · rw [(hB s h).mfderiv_eq]
        exact hγ.mfderiv_ne_zero i s
    · rw [hne j hj]
      exact hγ.mfderiv_ne_zero j s
  · by_cases hj : j = i <;> by_cases hj' : j' = i
    · rw [hj, hj', hi] at h
      exact ⟨hj.trans hj'.symm, hself s s' h⟩
    · rw [hj, hi, hne j' hj'] at h
      exact absurd h (hother s j' s' hj')
    · rw [hj', hi, hne j hj] at h
      exact absurd h.symm (hother s' j s hj)
    · rw [hne j hj, hne j' hj'] at h
      exact hγ.eq_imp _ _ _ _ h
  · by_cases hj : j = i
    · rw [hj, hi]
      rcases hQ s with ⟨hm, e⟩ | ⟨-, e⟩
      · rw [e]
        exact hint _ ⟨hm.1.le, hm.2.le⟩
      · rw [e]
        exact hγ.isInteriorPoint i _
    · rw [hne j hj]
      exact hγ.isInteriorPoint j s
  · by_cases hj : j = i
    · rw [hj, hi]
      intro s e hs
      rcases le_or_gt (s - ⌊s - a⌋) b with h | h
      · refine absurd ?_ (hedge _ ⟨(hr s).1, h⟩ e)
        rwa [spliceCurve_apply, if_pos h] at hs
      · have hev := hB s h
        have e' : spliceCurve a b (γ i) ν s = γ i s := hev.self_of_nhds
        obtain ⟨U, hU, φ, hφ, hWU, d, hd0, hderiv⟩ := ht i s e (by rwa [e'] at hs)
        refine ⟨U, by rwa [e'], φ, hφ, hWU, d, hd0, hderiv.congr_of_eventuallyEq ?_⟩
        filter_upwards [hev] with x hx
        exact congrArg φ hx
    · rw [hne j hj]
      exact ht j

variable {n : ℕ} {γ : Fin n → ℝ → S} {i : Fin n} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
  {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- **Removing a returning excursion.**  Let the curves of a curve system of a smoothly
triangulated surface without boundary cross the edges transversally.  Let the piece `j₁` of a
cut curve `γ i` of the system end on the side on which a later piece `j₂` of the same face
starts, less than a period later, and let no point of the curves lie on this side strictly
between the two points.  Then there are a time `s₂` of the piece `j₁`, a time `s₃` of the piece
`j₂` and a path `N` of the triangle of the face on `[s₂, s₃]`, from the point of the piece
`j₁` at `s₂` to the point of the piece `j₂` at `s₃`, whose image `ν` in the surface meets no
edge, such that the system with `γ i` replaced by the closed curve which is `ν` on `[s₂, s₃]`
and `γ i` on `[s₃, s₂ + 1]` is a curve system which crosses the edges transversally. -/
theorem IsCutStructure.exists_excursion_splice [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) (hγ : IsCurveSystem γ)
    (ht : ∀ j, lam.IsEdgeTransverse (γ j)) (hc : lam.IsCutStructure (γ i) m t f a b y)
    {j₁ j₂ : ℤ} (h12 : j₁ + 1 < j₂) (hm : j₂ ≤ j₁ + m) (hf : f j₂ = f j₁)
    (hab : a j₂ = b j₁)
    (hmid : ∀ x : idealTriangle, (x : Fin 3 → ℝ) (b j₁ + 2) = 0 →
      min (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y j₂ (t j₂) (b j₁ + 1)) < (x : Fin 3 → ℝ) (b j₁ + 1) →
      (x : Fin 3 → ℝ) (b j₁ + 1) < max (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y j₂ (t j₂) (b j₁ + 1)) →
      lam.faceMap (f j₁) x ∉ ⋃ i', range (γ i')) :
    ∃ (s₂ s₃ : ℝ) (N : ℝ → Fin 3 → ℝ) (ν : ℝ → S), t j₁ < s₂ ∧ s₂ < t (j₁ + 1) ∧ t j₂ < s₃ ∧
      s₃ < t (j₂ + 1) ∧ s₃ < s₂ + 1 ∧ ContinuousOn N (Icc s₂ s₃) ∧ N s₂ = y j₁ s₂ ∧
      N s₃ = y j₂ s₃ ∧
      (∀ s ∈ Icc s₂ s₃, ∃ hs : N s ∈ idealTriangle, ν s = lam.faceMap (f j₁) ⟨N s, hs⟩) ∧
      (∀ s ∈ Icc s₂ s₃, ∀ e, ν s ∉ lam.edgeSet e) ∧
      IsCurveSystem (Function.update γ i (spliceCurve s₂ s₃ (γ i) ν)) ∧
      ∀ j, lam.IsEdgeTransverse (Function.update γ i (spliceCurve s₂ s₃ (γ i) ν) j) := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂, hc12, hD⟩ :=
    hc.exists_isUTurnData_of_excursion hγ h12 hm hf hab hmid
  obtain ⟨s₁, s₂, s₃, s₄, N, h1, h12', h2t, ht3, h34, h4, hN, hNP, hNQ, hNinj, hNK⟩ :=
    hD.exists_arc
  have h23 : s₂ < s₃ := h2t.trans (hD.lt.trans ht3)
  -- the new arc on the surface
  let ν : ℝ → S := fun s =>
    if hs : N s ∈ idealTriangle then lam.faceMap (f j₁) ⟨N s, hs⟩ else γ i s
  have hν : ∀ s ∈ Ioo s₁ s₄, ∃ hs : N s ∈ idealTriangle,
      ν s = lam.faceMap (f j₁) ⟨N s, hs⟩ :=
    fun s hs => ⟨(hN s hs).2.1, dif_pos (hN s hs).2.1⟩
  have hsub : Icc s₂ s₃ ⊆ Ioo s₁ s₄ := fun s hs => ⟨h12'.trans_le hs.1, hs.2.trans_lt h34⟩
  have hnhds : ∀ s ∈ Icc s₂ s₃, ∀ᶠ s' in 𝓝 s, ∃ hs : N s' ∈ idealTriangle,
      ν s' = lam.faceMap (f j₁) ⟨N s', hs⟩ := fun s hs => by
    filter_upwards [isOpen_Ioo.mem_nhds (hsub hs)] with s' hs' using hν s' hs'
  -- the new arc follows the old curve before `s₂` and after `s₃`
  have hP : ∀ s ∈ Ioc s₁ s₂, ν s = γ i s := by
    intro s hs
    obtain ⟨hs', hνs⟩ := hν s ⟨hs.1, hs.2.trans_lt (h23.trans h34)⟩
    obtain ⟨hy, hys⟩ := hc.lift j₁ s ⟨(hc₁.trans (h1.trans hs.1)).le, (hs.2.trans_lt h2t).le⟩
    rw [hνs, ← hys]
    exact congrArg _ (Subtype.ext (hNP s hs))
  have hQ : ∀ s ∈ Ico s₃ s₄, ν s = γ i s := by
    intro s hs
    obtain ⟨hs', hνs⟩ := hν s ⟨(h12'.trans h23).trans_le hs.1, hs.2⟩
    obtain ⟨hy, hys⟩ := hc.lift j₂ s ⟨(ht3.trans_le hs.1).le, (hs.2.trans (h4.trans hc₂)).le⟩
    rw [hf] at hys
    rw [hνs, ← hys]
    exact congrArg _ (Subtype.ext (hNQ s hs))
  have hedge : ∀ s ∈ Icc s₂ s₃, ∀ e, ν s ∉ lam.edgeSet e := by
    intro s hs e
    obtain ⟨h1, e1⟩ := hν s (hsub hs)
    rw [e1]
    exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨N s, h1⟩) (hN s (hsub hs)).2.2.1 e
  refine ⟨s₂, s₃, N, ν, hc₁.trans (h1.trans h12'), h2t, ht3, h34.trans (h4.trans hc₂),
    by linarith, fun s hs => (hN s (hsub hs)).1.continuousAt.continuousWithinAt,
    hNP s₂ ⟨h12', le_rfl⟩, hNQ s₃ ⟨le_rfl, h34⟩, fun s hs => hν s (hsub hs), hedge, ?_⟩
  refine isCurveSystem_update_spliceCurve hγ ht i h23 (by linarith) (ν := ν)
    (fun s hs => (h.contMDiffAt_of_eq_faceMap (f j₁) (hN s (hsub hs)).1
      (hN s (hsub hs)).2.2.1 (hnhds s hs)).1)
    (by filter_upwards [Ioc_mem_nhdsLE h12'] with s hs using hP s hs)
    (by filter_upwards [Ico_mem_nhdsGE h34] with s hs using hQ s hs)
    (fun s hs => (h.contMDiffAt_of_eq_faceMap (f j₁) (hN s (hsub hs)).1
      (hN s (hsub hs)).2.2.1 (hnhds s hs)).2 (hN s (hsub hs)).2.2.2)
    (fun s _ => BoundarylessManifold.isInteriorPoint) ?_ ?_ hedge
  · -- the new arc is injective
    intro s hs s' hs' hss'
    obtain ⟨h1, e1⟩ := hν s (hsub hs)
    obtain ⟨h2, e2⟩ := hν s' (hsub hs')
    rw [e1, e2] at hss'
    have := (lam.eq_of_faceMap_eq_of_pos (x := ⟨N s, h1⟩) (hN s (hsub hs)).2.2.1 hss').2
    exact hNinj hs hs' (congrArg Subtype.val this)
  · -- the new arc misses the curves
    intro s hs hmem
    obtain ⟨h1, e1⟩ := hν s (hsub (Ioo_subset_Icc_self hs))
    exact hNK s hs ⟨h1, e1 ▸ hmem⟩

end IdealTriangulation

end Surface
