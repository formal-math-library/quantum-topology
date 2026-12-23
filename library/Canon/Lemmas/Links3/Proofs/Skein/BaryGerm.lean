import Canon.Lemmas.QuantumTrace.Unique.BaryGermDict
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Lemmas.Skein.Wall.ThinIsotopy
import Canon.Published3.Skein.BoundaryTangle

/-!
# Germs in barycentric coordinates and tangles of a triangle

A surface with triangle coordinates is an ideal triangle, and the arcs of its tangles are described
by maps into the space of barycentric coordinates and heights. Of these maps only the values near
the cores of the arcs matter. The theorems of this file say that they describe the boundary tangles
of the surface and their isotopies. The closed components of the tangles are given and do not move;
their cores, in barycentric coordinates, are the set that the arcs avoid.

## Main results

* `isBaryGerm_iff`: smooth transversals over the triangle with vertical ends form a germ of arcs
  exactly if their thin bands, with those of the closed components, are a boundary tangle.
* `isBaryGermFamily_iff`: the same for families of germs and isotopies of boundary tangles.
* `exists_isBaryGerm`, `exists_isBaryGermFamily`: near their cores, the arcs of every boundary
  tangle, and of every isotopy of boundary tangles whose closed components do not move, are given by
  germs.
-/

open scoped Manifold ContDiff Topology
open Published2.SurfaceTangle (IsPresentation)
open Set Skein Skein.KRel Surface

universe u

namespace Published3.Links.BaryGerm

variable {n m : ℕ}

/-- The parameter of an end of an arc lies in `[0, 1]`. -/
theorem endParam_mem_Icc (b : Bool) : endParam b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endParam]

/-- Let `β` be smooth with transversals over the triangle and vertical ends. If near the cores the
maps `β` are germs of arcs up to a change of width, then they are germs of arcs. -/
theorem isBaryGerm_of_width {Z : Set ((Fin 3 → ℝ) × ℝ)} {β β' : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ}
    {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ) (hβ' : IsBaryGerm Z β') (hβ : ∀ j, ContDiff ℝ ∞ (β j))
    (hmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (β j (t, s)).1 ∈ idealTriangle)
    (hpos : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (∀ i, 0 < (β j (t, s)).1 i) ↔ t ≠ 0 ∧ t ≠ 1)
    (hvert : ∀ j b s, (β j (endParam b, s)).1 = (β j (endParam b, 0)).1)
    (h : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s| < δ → β' j (t, s) = β j (t, w * s)) :
    IsBaryGerm Z β := by
  have h0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, β' j (t, 0) = β j (t, 0) := fun j t ht => by
    rw [h j t ht 0 (by simpa using hδ), mul_zero]
  refine ⟨hβ, hmem, hpos, fun j t ht => ?_, fun j j' t ht t' ht' e => ?_, fun j t ht => ?_, hvert,
    fun j b => ?_, fun j b j' b' k hk hk' e => ?_⟩
  · set D : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hD
    have hp : (t, (0 : ℝ)) ∈ D := ⟨ht, mem_univ _⟩
    have hu : UniqueDiffWithinAt ℝ D (t, 0) :=
      (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ _ hp
    have hφ : HasFDerivAt (fun p : ℝ × ℝ => (p.1, w * p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, 0) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul w)
    have hd : HasFDerivAt (β j) (fderiv ℝ (β j) (t, 0)) (t, w * 0) := by
      rw [mul_zero]
      exact ((hβ j).differentiable (by simp)).differentiableAt.hasFDerivAt
    have h1 := (hd.comp (t, (0 : ℝ)) hφ).hasFDerivWithinAt (s := D)
    have heq : β' j =ᶠ[𝓝[D] (t, 0)] β j ∘ fun p : ℝ × ℝ => (p.1, w * p.2) := by
      have hN : (univ : Set ℝ) ×ˢ Ioo (-δ) δ ∈ 𝓝 ((t, 0) : ℝ × ℝ) :=
        prod_mem_nhds Filter.univ_mem (Ioo_mem_nhds (by linarith) hδ)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with p hp1 hp2
      exact h j p.1 hp1.1 p.2 (abs_lt.2 hp2.2)
    have h2 : HasFDerivWithinAt (β' j) _ D (t, 0) :=
      h1.congr_of_eventuallyEq heq (h j t ht 0 (by simpa using hδ))
    have h3 : HasFDerivWithinAt (β' j) (fderiv ℝ (β' j) (t, 0)) D (t, 0) :=
      ((hβ'.contDiff j).differentiable (by simp)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
    have h4 := hβ'.injective_fderiv j t ht
    rw [hu.eq h3 h2] at h4
    refine Function.Injective.of_comp_right h4 fun v => ⟨(v.1, w⁻¹ * v.2), ?_⟩
    exact Prod.ext rfl (mul_inv_cancel_left₀ hw.ne' v.2)
  · rw [← h0 j t ht, ← h0 j' t' ht'] at e
    exact hβ'.injective j j' t ht t' ht' e
  · rw [← h0 j t ht]
    exact hβ'.notMem j t ht
  · have hb := endParam_mem_Icc b
    have heq : (fun s => (β' j (endParam b, s)).2) =ᶠ[𝓝 0]
        fun s => (β j (endParam b, w * s)).2 := by
      filter_upwards [Ioo_mem_nhds (show -δ < 0 by linarith) hδ] with s hs
      rw [h j _ hb s (abs_lt.2 hs)]
    have h1 := hβ'.end_upward j b
    rw [heq.deriv_eq, deriv_comp_mul_left w (fun s => (β j (endParam b, s)).2) 0, mul_zero,
      smul_eq_mul] at h1
    exact (mul_pos_iff_of_pos_left hw).1 h1
  · rw [← h0 j _ (endParam_mem_Icc b)] at hk e
    rw [← h0 j' _ (endParam_mem_Icc b')] at hk' e
    exact hβ'.end_height j b j' b' k hk hk' e

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {par : EuclideanSpace ℝ (Fin 2) → S} {pl : S → EuclideanSpace ℝ (Fin 2)}
  {c : Fin n → ℝ × ℝ → S × ℝ}

/-- A surface with triangle coordinates is a Hausdorff space. -/
theorem t2Space (hP : IsTrianglePlane par pl) : T2Space S :=
  T2Space.of_injective_continuous (f := pl)
    (fun y y' h => by rw [← hP.coords.par_pl y, h, hP.coords.par_pl])
    hP.coords.contMDiff_pl.continuous

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The thin closed bands have the same cores. -/
theorem baryCores_thinBand (w : ℝ) : baryCores pl (thinBand w c) = baryCores pl c := by
  simp only [baryCores, thinBand_apply, mul_zero]

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- **The thin bands of germs of arcs are an isotopy of boundary tangles.** The time is slowed down
by a smooth step, because the germs lie over the triangle for the times in `[0, 1]` only. -/
theorem exists_isBoundaryTangleIsotopy (hP : IsTrianglePlane par pl)
    (hc : IsBandGerm ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c) {B : ℝ → Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ}
    (hB : IsBaryGermFamily (baryCores pl c) B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      IsBoundaryTangleIsotopy (𝓡∂ 2) (fun _ => thinBand w c)
        fun u => thinBand w fun j => baryUnco par ∘ B (Real.smoothTransition u) j := by
  have := t2Space hP
  have hF := hB.isTangleGermFamily hP hc
  obtain ⟨ε, hε, h⟩ := hF.exists_pos_forall_isTangleParam_thinBand
  refine ⟨ε, hε, fun w hw hwε => ⟨⟨fun i => ?_, fun j => ?_⟩, fun u hu => h u hu w hw hwε⟩⟩
  · exact contMDiff_thinBand_family (C := fun _ => c) (hF.contMDiff i) contDiff_const
  · exact contMDiffOn_thinBand_family
      (A := fun u j => baryUnco par ∘ B (Real.smoothTransition u) j) (hF.contMDiffOn j)
      contDiff_const

/-- **A germ of arcs from a boundary tangle.** -/
theorem isBaryGerm_of_isBoundaryTangle (hP : IsTrianglePlane par pl)
    {β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ} (hβ : ∀ j, ContDiff ℝ ∞ (β j))
    (hmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (β j (t, s)).1 ∈ idealTriangle)
    (hpos : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (∀ i, 0 < (β j (t, s)).1 i) ↔ t ≠ 0 ∧ t ≠ 1)
    (hvert : ∀ j b s, (β j (endParam b, s)).1 = (β j (endParam b, 0)).1) {w : ℝ} (hw : 0 < w)
    (h : IsPresentation (𝓡∂ 2) (thinBand w c) (thinBand w fun j => baryUnco par ∘ β j)) :
    IsBaryGerm (baryCores pl c) β := by
  obtain ⟨β', hβ', e⟩ := (IsTangleParam.isTangleGerm_clampArc h).exists_isBaryGerm hP
  rw [baryCores_thinBand] at hβ'
  refine isBaryGerm_of_width hw one_half_pos hβ' hβ hmem hpos hvert fun j t ht s hs => ?_
  have h1 := congrArg (baryCo pl) (e j t ht s)
  rw [clampArc_of_abs_le _ _ _ hs.le, thinBand_apply, Function.comp_apply,
    baryCo_baryUnco hP (hmem j t ht _), baryCo_baryUnco hP (hβ'.mem j t ht s)] at h1
  exact h1.symm

/-- **Families of germs of arcs agree with isotopies of boundary tangles.** Let closed bands `c i`
and a smooth family of maps `B u j` be given, with transversals over the triangle and vertical ends.
They form a family of germs of arcs off the cores of the `c i` exactly if the thin bands of some
width are an isotopy of boundary tangles of the surface. -/
theorem isBaryGermFamily_iff (hP : IsTrianglePlane par pl)
    (hc : IsBandGerm ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c) {B : ℝ → Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ}
    (hB : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => B q.1 j q.2)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      (B u j (t, s)).1 ∈ idealTriangle)
    (hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      (∀ i, 0 < (B u j (t, s)).1 i) ↔ t ≠ 0 ∧ t ≠ 1)
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j b s,
      (B u j (endParam b, s)).1 = (B u j (endParam b, 0)).1) :
    IsBaryGermFamily (baryCores pl c) B ↔ ∃ w : ℝ, 0 < w ∧
      IsBoundaryTangleIsotopy (𝓡∂ 2) (fun _ => thinBand w c)
        fun u => thinBand w fun j => baryUnco par ∘ B (Real.smoothTransition u) j := by
  constructor
  · intro h
    obtain ⟨ε, hε, hi⟩ := exists_isBoundaryTangleIsotopy hP hc h
    exact ⟨ε, hε, hi ε hε le_rfl⟩
  · rintro ⟨w, hw, h⟩
    refine ⟨hB, fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ : u ∈ Real.smoothTransition '' Icc (0 : ℝ) 1 := by
      refine intermediate_value_Icc zero_le_one Real.smoothTransition.continuous.continuousOn ?_
      rwa [Real.smoothTransition.zero, Real.smoothTransition.one]
    exact isBaryGerm_of_isBoundaryTangle hP
      (fun j => (hB j).comp (contDiff_const.prodMk contDiff_id)) (hmem _ hu) (hpos _ hu)
      (hvert _ hu) hw (h.2 v hv)

/-- **Germs of arcs agree with boundary tangles.** Let closed bands `c i` and smooth maps `β j` be
given, with transversals over the triangle and vertical ends. They form a germ of arcs off the cores
of the `c i` exactly if the thin bands of some width are a boundary tangle of the surface. -/
theorem isBaryGerm_iff (hP : IsTrianglePlane par pl) (hc : IsBandGerm ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c)
    {β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ} (hβ : ∀ j, ContDiff ℝ ∞ (β j))
    (hmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (β j (t, s)).1 ∈ idealTriangle)
    (hpos : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (∀ i, 0 < (β j (t, s)).1 i) ↔ t ≠ 0 ∧ t ≠ 1)
    (hvert : ∀ j b s, (β j (endParam b, s)).1 = (β j (endParam b, 0)).1) :
    IsBaryGerm (baryCores pl c) β ↔ ∃ w : ℝ, 0 < w ∧
      IsPresentation (𝓡∂ 2) (thinBand w c) (thinBand w fun j => baryUnco par ∘ β j) := by
  refine ⟨fun h => ?_, fun ⟨w, hw, h⟩ => isBaryGerm_of_isBoundaryTangle hP hβ hmem hpos hvert hw h⟩
  obtain ⟨ε, hε, hi⟩ := exists_isBoundaryTangleIsotopy hP hc
    (B := fun _ => β) ⟨fun j => (hβ j).comp contDiff_snd, fun _ _ => h⟩
  exact ⟨ε, hε, (hi ε hε le_rfl).2 0 ⟨le_rfl, zero_le_one⟩⟩

/-- **Every isotopy of boundary tangles comes from germs.** Near their cores, the arcs of an isotopy
of boundary tangles whose closed components do not move are given by a family of germs of arcs. -/
theorem exists_isBaryGermFamily (hP : IsTrianglePlane par pl) {a : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsBoundaryTangleIsotopy (𝓡∂ 2) (fun _ => c) a) :
    ∃ B : ℝ → Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ, IsBaryGermFamily (baryCores pl c) B ∧
      ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s| ≤ 1 / 2 →
        a u j (t, s) = baryUnco par (B u j (t, s)) := by
  have hex : ∀ j, ∃ g : ℝ × ℝ × ℝ → (Fin 3 → ℝ) × ℝ, ContDiff ℝ ∞ g ∧
      ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, g (u, t, s) = baryCo pl (clampArc (a u) j (t, s)) := by
    intro j
    have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2, bandClamp q.1.2) :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_bandClamp.comp (contDiff_snd.comp contDiff_fst)))
    have h2 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : (ℝ × ℝ) × ℝ => a q.1.1 j (q.2, bandClamp q.1.2)) (univ ×ˢ Icc (0 : ℝ) 1) :=
      (h.1.2 j).comp h1.contMDiff.contMDiffOn
        fun q hq => ⟨mem_univ _, hq.2, bandClamp_mem_Icc q.1.2⟩
    obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
      (P := ℝ × ℝ) (S := univ) convex_univ (by rw [interior_univ]; exact univ_nonempty)
      isClosed_univ (a := 0) (b := 1) zero_lt_one
      (contMDiffOn_iff_contDiffOn.1 ((contMDiff_baryCo hP).comp_contMDiffOn h2))
    rw [univ_prod_univ, contDiffOn_univ] at hg
    exact ⟨fun q => g ((q.1, q.2.2), q.2.1), hg.comp ((contDiff_fst.prodMk
      (contDiff_snd.comp contDiff_snd)).prodMk (contDiff_fst.comp contDiff_snd)),
      fun u t ht s => hgf (u, s) (mem_univ _) t ht⟩
  choose g hg hgf using hex
  refine ⟨fun u j p => g j (u, p), ⟨hg, fun u hu => ?_⟩, fun u j t ht s hs => ?_⟩
  · obtain ⟨β', hβ', e⟩ := (IsTangleParam.isTangleGerm_clampArc (h.2 u hu)).exists_isBaryGerm hP
    have e' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, g j (u, t, s) = β' j (t, s) := fun j t ht s => by
      rw [hgf j u t ht s, e j t ht s, baryCo_baryUnco hP (hβ'.mem j t ht s)]
    refine isBaryGerm_of_width one_pos one_pos hβ'
      (fun j => (hg j).comp (contDiff_const.prodMk contDiff_id))
      (fun j t ht s => ?_) (fun j t ht s => ?_) (fun j b s => ?_) fun j t ht s _ => ?_
    · beta_reduce
      rw [e' j t ht s]
      exact hβ'.mem j t ht s
    · beta_reduce
      rw [e' j t ht s]
      exact hβ'.pos_iff j t ht s
    · beta_reduce
      rw [e' j _ (endParam_mem_Icc b) s, e' j _ (endParam_mem_Icc b) 0]
      exact hβ'.end_vertical j b s
    · beta_reduce
      rw [one_mul, e' j t ht s]
  · beta_reduce
    rw [hgf j u t ht s, baryUnco_baryCo hP, clampArc_of_abs_le _ _ _ hs]

/-- **Every boundary tangle comes from germs.** Near their cores, the arcs of a boundary tangle are
given by a germ of arcs off the cores of its closed components. -/
theorem exists_isBaryGerm (hP : IsTrianglePlane par pl) {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsPresentation (𝓡∂ 2) c a) :
    ∃ β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ, IsBaryGerm (baryCores pl c) β ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s| ≤ 1 / 2 → a j (t, s) = baryUnco par (β j (t, s)) := by
  obtain ⟨β, hβ, e⟩ := (IsTangleParam.isTangleGerm_clampArc h).exists_isBaryGerm hP
  refine ⟨β, hβ, fun j t ht s hs => ?_⟩
  rw [← e j t ht s, clampArc_of_abs_le _ _ _ hs]

end Published3.Links.BaryGerm
