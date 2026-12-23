/-
Stretching a pushed-in manifold over the whole manifold.
-/
import Canon.Manifold3.Hierarchy.Proofs.Realise.SlabSides

/-!
# The stretch of a collar

A continuous map of the manifold, the identity above the depth of a cut frame, carries the
pushed-in manifold bijectively onto the manifold and keeps the surface and the levels of the slab.

## Main results

* `NormalSurfaces.Haken.exists_collarStretch`.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken

/-- A map of the half-open interval that is linear from a point `ε` to a point `d`, starting at
zero, and the identity from `d` on. -/
theorem exists_stretchProfile {ε d : ℝ} (hε : 0 < ε) (hεd : ε < d) (hd1 : d < 1) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t ∈ Ico (0 : ℝ) 1, g t ∈ Ico (0 : ℝ) 1) ∧
      (∀ t, d ≤ t → g t = t) ∧ (∀ t, t ≤ d → g t ≤ d) ∧ StrictMonoOn g (Ici ε) ∧
      ∀ u ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1, ε ≤ t ∧ g t = u := by
  have hd : 0 < d := hε.trans hεd
  have hde : 0 < d - ε := sub_pos.2 hεd
  let g : ℝ → ℝ := fun t => max 0 (min t (d * (t - ε) / (d - ε)))
  have hmid : ∀ t, ε ≤ t → t ≤ d → g t = d * (t - ε) / (d - ε) := fun t h1 h2 => by
    have : d * (t - ε) / (d - ε) ≤ t := by
      rw [div_le_iff₀ hde]
      nlinarith
    simp only [g]
    rw [min_eq_right this, max_eq_right (div_nonneg (mul_nonneg hd.le (by linarith)) hde.le)]
  have hhigh : ∀ t, d ≤ t → g t = t := fun t ht => by
    have : t ≤ d * (t - ε) / (d - ε) := by
      rw [le_div_iff₀ hde]
      nlinarith
    simp only [g]
    rw [min_eq_left this, max_eq_right (hd.le.trans ht)]
  have hle : ∀ t, t ≤ d → g t ≤ d := fun t ht =>
    max_le hd.le ((min_le_left _ _).trans ht)
  refine ⟨g, by fun_prop, fun t ht => ⟨le_max_left _ _,
    max_lt zero_lt_one ((min_le_left _ _).trans_lt ht.2)⟩, hhigh, hle,
    fun s hs t ht hst => ?_, fun u hu => ?_⟩
  · rcases le_total t d with h | h
    · rw [hmid s hs (hst.le.trans h), hmid t ht h]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hd) hde
    · rw [hhigh t h]
      rcases le_total s d with h' | h'
      · rcases (hle s h').eq_or_lt with e | hlt
        · rw [hmid s hs h', div_eq_iff hde.ne', mul_right_inj' hd.ne'] at e
          linarith [hhigh s (by linarith)]
        · exact hlt.trans_le h
      · rwa [hhigh s h']
  · rcases le_total u d with h | h
    · have h1 : ε ≤ ε + u * (d - ε) / d := by
        have := div_nonneg (mul_nonneg hu.1 hde.le) hd.le
        linarith
      have h2 : ε + u * (d - ε) / d ≤ d := by
        have : u * (d - ε) / d ≤ d - ε := by
          rw [div_le_iff₀ hd]
          nlinarith
        linarith
      refine ⟨_, ⟨hε.le.trans h1, h2.trans_lt hd1⟩, h1, ?_⟩
      rw [hmid _ h1 h2]
      field_simp
      ring
    · exact ⟨u, hu, hεd.le.trans h, hhigh _ h⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M} {D : CutFrame S} {ε : ℝ}

/-- **The pushed-in manifold is stretched over the manifold along the collar.** -/
theorem exists_collarStretch (hε : 0 < ε) (hεd : ε < D.depth) :
    ∃ σ : M → M, Continuous σ ∧ InjOn σ (pushedIn D ε) ∧ σ '' pushedIn D ε = univ ∧
      (∀ (T : Set ℝ) (z : M), σ z ∈ levelSet D T ↔ z ∈ levelSet D T) ∧
      ∀ z, σ z ∈ S ↔ z ∈ S := by
  classical
  obtain ⟨g, hgc, hg', hhigh, hle, hmono, hsurj⟩ := exists_stretchProfile hε hεd D.depth_lt
  have hg : ∀ t : Ico (0 : ℝ) 1, g t ∈ Ico (0 : ℝ) 1 := fun t => hg' _ t.2
  let σ : M → M := fun z =>
    if hz : z ∈ range D.collar then D.collar (hz.choose.1, ⟨_, hg hz.choose.2⟩) else z
  have hco := D.isCollar.isOpenEmbedding
  have hσc : ∀ q, σ (D.collar q) = D.collar (q.1, ⟨g q.2, hg q.2⟩) := fun q => by
    have h : D.collar q ∈ range D.collar := mem_range_self q
    simp only [σ, dif_pos h]
    rw [show h.choose = q from hco.injective h.choose_spec]
  have hσfix : ∀ z, z ∉ collarPart D D.depth → σ z = z := fun z hz => by
    by_cases h : z ∈ range D.collar
    · obtain ⟨q, rfl⟩ := h
      rw [collar_mem_collarPart_iff, not_le] at hz
      rw [hσc]
      exact congrArg D.collar (Prod.ext rfl (Subtype.ext (hhigh _ hz.le)))
    · simp only [σ, dif_neg h]
  have hcont : Continuous σ := continuous_iff_continuousAt.2 fun z => by
    by_cases h : z ∈ range D.collar
    · obtain ⟨q, rfl⟩ := h
      refine hco.continuousAt_iff.1 (Continuous.continuousAt ?_)
      rw [show σ ∘ D.collar = fun q => D.collar (q.1, ⟨g q.2, hg q.2⟩) from funext hσc]
      exact hco.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _))
    · refine continuousAt_id.congr (eventuallyEq_of_mem ((D.isCompact_collar_le
        D.depth_lt).isClosed.isOpen_compl.mem_nhds fun h' => h (image_subset_range _ _ h'))
        fun y hy => (hσfix y hy).symm)
  refine ⟨σ, hcont, fun z hz w hw e => ?_, eq_univ_of_forall fun y => ?_, fun T z => ?_,
    fun z => ?_⟩
  · by_cases hzc : z ∈ range D.collar <;> by_cases hwc : w ∈ range D.collar
    · obtain ⟨a, rfl⟩ := hzc
      obtain ⟨b, rfl⟩ := hwc
      rw [hσc, hσc] at e
      have e' := hco.injective e
      have h2 : (a.2 : ℝ) = b.2 :=
        hmono.injOn (collar_mem_pushedIn_iff.1 hz) (collar_mem_pushedIn_iff.1 hw)
          (congrArg (fun q => (q.2 : ℝ)) e')
      exact congrArg D.collar (Prod.ext (congrArg (fun q => q.1) e') (Subtype.ext h2))
    · obtain ⟨a, rfl⟩ := hzc
      rw [hσc, hσfix w fun h => hwc (image_subset_range _ _ h)] at e
      exact absurd (e ▸ mem_range_self _) hwc
    · obtain ⟨b, rfl⟩ := hwc
      rw [hσc, hσfix z fun h => hzc (image_subset_range _ _ h)] at e
      exact absurd (e.symm ▸ mem_range_self _) hzc
    · rwa [hσfix z fun h => hzc (image_subset_range _ _ h),
        hσfix w fun h => hwc (image_subset_range _ _ h)] at e
  · by_cases hy : y ∈ range D.collar
    · obtain ⟨q, rfl⟩ := hy
      obtain ⟨t, htI, ht, htv⟩ := hsurj _ q.2.2
      refine ⟨D.collar (q.1, ⟨t, htI⟩), collar_mem_pushedIn_iff.2 ht, ?_⟩
      rw [hσc]
      exact congrArg D.collar (Prod.ext rfl (Subtype.ext htv))
    · have hnc : y ∉ collarPart D D.depth := fun h => hy (image_subset_range _ _ h)
      exact ⟨y, fun h => hy (image_subset_range _ _ h), hσfix y hnc⟩
  · by_cases hz : z ∈ collarPart D D.depth
    · obtain ⟨q, hq, rfl⟩ := hz
      rw [hσc, collar_mem_levelSet_iff (hle _ hq), collar_mem_levelSet_iff hq]
    · rw [hσfix z hz]
  · by_cases hz : z ∈ collarPart D D.depth
    · obtain ⟨q, hq, rfl⟩ := hz
      rw [hσc, D.isCollar.mem_iff, D.isCollar.mem_iff]
    · rw [hσfix z hz]

end NormalSurfaces.Haken
