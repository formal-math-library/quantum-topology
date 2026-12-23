/-
Joining nearly symmetric paths inside a set of structures.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.Supplements.StructureJoinings.Between
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Connected.Clopen

/-!
# Joinings inside a connected open set of structures

Two paths of nearly symmetric structures that lie in a set `U` are joined in `U` when a smooth
family of such paths leads from the one to the other.  This is an equivalence relation.  A path in
`U` is joined to the constant path at its first structure, and two constant paths at nearby
structures are joined through the structures between them.  So any two paths in a connected open
set of nearly symmetric structures are joined there.

## Main definitions and results

* `Supplements.StructureJoinings.IsJoinedIn V g U J J'`: the relation.
* `Supplements.StructureJoinings.IsJoinedIn.trans`: it is transitive.
* `Supplements.StructureJoinings.isJoinedIn_of_isPreconnected`: paths in a connected open set.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis FloerAnalysis.Continuation HeegaardFloer
  HeegaardFloer.PathCoefficients HeegaardFloer.NearlySymmetricContractible

noncomputable section

namespace Supplements.StructureJoinings

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {U : Set (EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d))}
  {J J' J'' : EndomorphismPath 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}

/-- The paths `J` and `J'` are *joined in* `U`: a smooth family of nearly symmetric paths, all of
whose structures lie in `U`, leads from `J` to `J'` in finite time. -/
def IsJoinedIn (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (U : Set (EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)))
    (J J' : EndomorphismPath 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)) : Prop :=
  ∃ (T : ℝ) (K : ℝ → EndomorphismPath 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)),
    0 < T ∧ IsPathJoining K J J' T ∧
      ∀ t, K t ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g U

namespace IsJoinedIn

/-- The set may be enlarged. -/
theorem mono {U' : Set (EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d))}
    (h : IsJoinedIn V g U J J') (hU : U ⊆ U') : IsJoinedIn V g U' J J' := by
  obtain ⟨T, K, hT, hK, hKU⟩ := h
  exact ⟨T, K, hT, hK, fun t => ⟨(hKU t).1, fun s hs => hU ((hKU t).2 s hs)⟩⟩

/-- The relation is symmetric. -/
theorem symm (h : IsJoinedIn V g U J J') : IsJoinedIn V g U J' J := by
  obtain ⟨T, K, hT, hK, hU⟩ := h
  refine ⟨T, fun t => K (-t), hT, ⟨fun t => hK.isPath _, fun t ht => hK.eq_top _ (by linarith),
    fun t ht => hK.eq_bot _ (by linarith), fun x₀ => ?_⟩, fun t => hU _⟩
  exact (hK.contDiffOn x₀).comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn
    fun a ha => ⟨mem_univ _, ha.2⟩

/-- Two joinings, one after the other. -/
theorem trans (h : IsJoinedIn V g U J J') (h' : IsJoinedIn V g U J' J'') :
    IsJoinedIn V g U J J'' := by
  obtain ⟨T, K, hT, hK, hU⟩ := h
  obtain ⟨T', K', hT', hK', hU'⟩ := h'
  set L : ℝ → EndomorphismPath 𝓘(ℝ, Coord d) (SymmetricProductSpace S d) := fun t =>
    if t ≤ 0 then K (t + T + 1) else K' (t - T' - 1) with hL
  have h1 : ∀ t < 1, L t = K (t + T + 1) := fun t ht => by
    by_cases h0 : t ≤ 0
    · simp only [hL, if_pos h0]
    · simp only [hL, if_neg h0]
      rw [hK'.eq_bot _ (by linarith), hK.eq_top _ (by linarith [not_le.1 h0])]
  have h2 : ∀ t > -1, L t = K' (t - T' - 1) := fun t ht => by
    by_cases h0 : t ≤ 0
    · simp only [hL, if_pos h0]
      rw [hK'.eq_bot _ (by linarith), hK.eq_top _ (by linarith)]
    · simp only [hL, if_neg h0]
  have h3 : ∀ t, (∃ r, L t = K r) ∨ ∃ r, L t = K' r := fun t => by
    by_cases h0 : t < 1
    · exact Or.inl ⟨_, h1 t h0⟩
    · exact Or.inr ⟨_, h2 t (by linarith [not_lt.1 h0])⟩
  refine ⟨2 * T + 2 * T' + 1, L, by positivity, ⟨fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    fun x₀ => ?_⟩, fun t => ?_⟩
  · obtain ⟨r, hr⟩ | ⟨r, hr⟩ := h3 t
    exacts [hr ▸ hK.isPath r, hr ▸ hK'.isPath r]
  · rw [h1 t (by linarith), hK.eq_bot _ (by linarith)]
  · rw [h2 t (by linarith), hK'.eq_top _ (by linarith)]
  · have s1 : ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × Coord d) => coefficients (K (a.1 + T + 1)) x₀ a.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Coord d) x₀).target)) :=
      (hK.contDiffOn x₀).comp (((contDiff_fst.add contDiff_const).add contDiff_const).prodMk
        contDiff_snd).contDiffOn fun b hb => ⟨mem_univ _, hb.2⟩
    have s2 : ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × Coord d) => coefficients (K' (a.1 - T' - 1)) x₀ a.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Coord d) x₀).target)) :=
      (hK'.contDiffOn x₀).comp (((contDiff_fst.sub contDiff_const).sub contDiff_const).prodMk
        contDiff_snd).contDiffOn fun b hb => ⟨mem_univ _, hb.2⟩
    intro a ha
    by_cases h0 : a.1 < 1
    · refine (s1 a ha).congr_of_eventuallyEq_of_mem ?_ ha
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds h0)] with b hb
      exact congrArg (fun P => coefficients P x₀ b.2) (h1 b.1 hb)
    · refine (s2 a ha).congr_of_eventuallyEq_of_mem ?_ ha
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_fst).mem_nhds
          (show (-1 : ℝ) < a.1 by linarith [not_lt.1 h0]))] with b hb
      exact congrArg (fun P => coefficients P x₀ b.2) (h2 b.1 hb)
  · obtain ⟨r, hr⟩ | ⟨r, hr⟩ := h3 t
    exacts [hr ▸ hU r, hr ▸ hU' r]

/-- The family may be taken to move in the times between `-1` and `1` alone. -/
theorem exists_isPathJoining_one (h : IsJoinedIn V g U J J') :
    ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Coord d) (SymmetricProductSpace S d),
      IsPathJoining K J J' 1 ∧ ∀ t, K t ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g U := by
  obtain ⟨T, K, hT, hK, hU⟩ := h
  refine ⟨fun t => K (T * t), ⟨fun t => hK.isPath _, fun t ht => hK.eq_bot _ ?_,
    fun t ht => hK.eq_top _ ?_, fun x₀ => ?_⟩, fun t => hU _⟩
  · linarith [mul_le_mul_of_nonneg_left ht hT.le]
  · linarith [mul_le_mul_of_nonneg_left ht hT.le]
  · exact (hK.contDiffOn x₀).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun a ha => ⟨mem_univ _, ha.2⟩

end IsJoinedIn

/-- A path in `U` is joined there to the constant path at its first structure. -/
theorem isJoinedIn_const (hJ : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g U) :
    IsJoinedIn V g U J fun _ => J 0 := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((1 - t) / 2)
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 2)
  have hmem : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, χ t * s ∈ Icc (0 : ℝ) 1 := fun t s hs =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) hs.1,
      mul_le_one₀ (Real.smoothTransition.le_one _) hs.1 hs.2⟩
  have hpath : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      fun s => J (χ t * s) := fun t =>
    ⟨⟨fun s hs => hJ.1.1.1 _ (hmem t s hs), contMDiffOn_path_comp hJ.1.1
        (contDiff_const.mul contDiff_id).contDiffOn fun s hs => hmem t s hs⟩,
      fun s hs => hJ.1.2.1 _ (hmem t s hs), fun s hs => hJ.1.2.2 _ (hmem t s hs)⟩
  refine ⟨1, fun t s => J (χ t * s), one_pos, ⟨fun t => (hpath t).1, fun t ht => ?_,
    fun t ht => ?_, fun x₀ => ?_⟩, fun t => ⟨hpath t, fun s hs => hJ.2 _ (hmem t s hs)⟩⟩
  · exact funext fun s => congrArg J (by
      rw [show χ t = 1 from Real.smoothTransition.one_of_one_le (by linarith), one_mul])
  · exact funext fun s => congrArg J (by
      rw [show χ t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  · exact (contDiffOn_coefficients hJ.1.1.2 x₀).comp
      (((hχs.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn fun a ha => ⟨hmem a.1 _ ha.2.1, ha.2.2⟩

variable (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)

include hV hg

/-- Constant paths are joined through the structures between them, when these lie in `U`. -/
theorem isJoinedIn_between {F G : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hF : F ∈ structures V g) (hG : G ∈ structures V g)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, between t F G ∈ U) :
    IsJoinedIn V g U (fun _ => F) fun _ => G := by
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition ((t + 1) / 2)
  have hρs : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hmem : ∀ t, ρ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hpath := fun t => between_mem hV hg hF hG (hmem t)
  refine ⟨1, fun t _ => between (ρ t) F G, one_pos, ⟨fun t => (hpath t).1, fun t ht => ?_,
    fun t ht => ?_, fun x₀ => ?_⟩, fun t => ⟨hpath t, fun s _ => hU _ (hmem t)⟩⟩
  · exact funext fun _ => (congrArg (fun r => between r F G) (show ρ t = 0 from
      Real.smoothTransition.zero_of_nonpos (by linarith))).trans (between_zero hV hg hF)
  · exact funext fun _ => (congrArg (fun r => between r F G) (show ρ t = 1 from
      Real.smoothTransition.one_of_one_le (by linarith))).trans (between_one hV hg hG)
  · refine (contDiffOn_betweenMap.comp ((hρs.comp contDiff_fst).contDiffOn.prodMk
      (((contDiffOn_coefficients hF.1.2 x₀).comp contDiff_snd.contDiffOn fun a ha => ha.2).prodMk
        ((contDiffOn_coefficients hG.1.2 x₀).comp contDiff_snd.contDiffOn fun a ha => ha.2)))
      fun a ha => (coefficients_between hV hg hF hG (hmem a.1) x₀ ha.2.2).1).congr
      fun a ha => (coefficients_between hV hg hF hG (hmem a.1) x₀ ha.2.2).2

/-- **Paths in a connected open set are joined there.** -/
theorem isJoinedIn_of_isPreconnected
    {W : Set (EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d))} (hW : IsOpen W)
    (hc : IsPreconnected (structures V g ∩ W))
    (hJ : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g (structures V g ∩ W))
    (hJ' : J' ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g (structures V g ∩ W)) :
    IsJoinedIn V g (structures V g ∩ W) J J' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine (isJoinedIn_const hJ).trans (IsJoinedIn.trans ?_ (isJoinedIn_const hJ').symm)
  refine hc.induction₂ (fun F G => IsJoinedIn V g (structures V g ∩ W) (fun _ => F) fun _ => G)
    (fun F hF => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
    (hJ.2 0 h0) (hJ'.2 0 h0)
  have h1 := eventually_between_mem hV hg hF.1 hW hF.2
  rw [nhds_subtype_eq_comap, eventually_comap] at h1
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with G hG hGm
  exact isJoinedIn_between hV hg hF.1 hGm.1 fun t ht =>
    ⟨between_mem hV hg hF.1 hGm.1 ht, hG ⟨G, hGm.1⟩ rfl t ht⟩

end Supplements.StructureJoinings
