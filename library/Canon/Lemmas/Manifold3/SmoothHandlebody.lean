/-
The standard smooth handlebody and embedded smooth handlebodies.
-/
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.Surface.StandardModel
import Canon.Manifold3.SmoothHandlebody
import Canon.Surface.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Smooth handlebodies: first facts

The standard smooth handlebody is the sublevel set of the regular function
`Surface.StandardModel.defect g`; hence it is compact and path connected and its interior is where
that function is negative.  An embedded smooth handlebody
inherits all of this, a local diffeomorphism being open near the model.

## Main results

* `Manifold3.interior_smoothHandlebody`: the interior of the model is where the defect is negative.
* `Manifold3.smoothHandlebody_zero`: in genus zero the model is the closed unit ball.
* `Manifold3.IsSmoothHandlebody.frontier_eq`: the frontier of an embedded handlebody is the image
  of the standard surface.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

open Surface.StandardModel

/-- The standard smooth handlebody is the sublevel set of the defect. -/
theorem smoothHandlebody_eq (g : ℕ) :
    smoothHandlebody g = {q | defect g q ≤ 0} := by
  ext q
  exact (sub_nonpos (a := q 2 ^ 2) (b := profile g (q 0) (q 1))).symm

/-- The standard smooth handlebody is closed. -/
theorem isClosed_smoothHandlebody (g : ℕ) : IsClosed (smoothHandlebody g) := by
  rw [smoothHandlebody_eq]
  exact isClosed_le (contDiff_defect g).continuous continuous_const

/-- The standard smooth handlebody is bounded. -/
theorem smoothHandlebody_subset_closedBall (g : ℕ) :
    smoothHandlebody g ⊆ closedBall 0 (Real.sqrt (1 + 5 ^ g)) := by
  intro q hq
  have hq' : q 2 ^ 2 ≤ profile g (q 0) (q 1) := hq
  obtain ⟨hu, hholes⟩ := profile_nonneg_iff.1 ((sq_nonneg _).trans hq')
  have hprod : ∏ i : Fin g, hole g i (q 0) (q 1) ≤ 5 ^ g := by
    calc ∏ i : Fin g, hole g i (q 0) (q 1) ≤ ∏ _i : Fin g, (5 : ℝ) :=
          Finset.prod_le_prod (fun i _ => hholes i) (fun i _ => hole_le_five i hu)
      _ = 5 ^ g := by simp
  have h0 : 0 ≤ ∏ i : Fin g, hole g i (q 0) (q 1) := Finset.prod_nonneg fun i _ => hholes i
  rw [profile_eq] at hq'
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

/-- The standard smooth handlebody is compact. -/
theorem isCompact_smoothHandlebody (g : ℕ) : IsCompact (smoothHandlebody g) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_smoothHandlebody g)
    (smoothHandlebody_subset_closedBall g)

/-- The interior of the standard smooth handlebody is where the inequality is strict. -/
theorem interior_smoothHandlebody (g : ℕ) :
    interior (smoothHandlebody g) = {q | defect g q < 0} := by
  refine Subset.antisymm (fun q hq => ?_) (interior_maximal (fun q hq => ?_)
    (isOpen_lt (contDiff_defect g).continuous continuous_const))
  · have hle : defect g q ≤ 0 := by
      have h := interior_subset hq
      rw [smoothHandlebody_eq] at h
      exact h
    refine hle.lt_of_ne fun h0 => fderiv_defect_ne_zero (g := g) (q := q) ?_ ?_
    · rw [carrier_eq_zeroSet]
      exact h0
    · refine IsLocalMax.fderiv_eq_zero ?_
      filter_upwards [mem_interior_iff_mem_nhds.1 hq] with p hp
      rw [smoothHandlebody_eq] at hp
      rw [h0]
      exact hp
  · rw [smoothHandlebody_eq]
    exact le_of_lt (show defect g q < 0 from hq)

/-- In genus zero the standard smooth handlebody is the closed unit ball. -/
theorem smoothHandlebody_zero : smoothHandlebody 0 = closedBall 0 1 := by
  ext q
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg q), EuclideanSpace.real_norm_sq_eq]
  simp only [smoothHandlebody, mem_ofPred_eq, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    Fin.sum_univ_three]
  constructor <;> intro h <;> linarith

/-- The standard smooth handlebody is path connected. -/
theorem isPathConnected_smoothHandlebody (g : ℕ) : IsPathConnected (smoothHandlebody g) := by
  have hcont : Continuous fun w : ℂ => (!₂[w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3)) := by
    fun_prop
  have hflat := (isPathConnected_region g).image hcont
  obtain ⟨x, hx, hjoin⟩ := hflat
  have hsub : (fun w : ℂ => (!₂[w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3))) ''
      {w : ℂ | 0 ≤ profile g w.re w.im} ⊆ smoothHandlebody g := by
    rintro _ ⟨w, hw, rfl⟩
    show _ ≤ profile g _ _
    simpa using hw
  refine ⟨x, hsub hx, fun {q} hq => ?_⟩
  have hq' : q 2 ^ 2 ≤ profile g (q 0) (q 1) := hq
  have hmem : (!₂[q 0, q 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      (fun w : ℂ => (!₂[w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3))) ''
        {w : ℂ | 0 ≤ profile g w.re w.im} :=
    ⟨⟨q 0, q 1⟩, (sq_nonneg _).trans hq', rfl⟩
  refine ((hjoin hmem).mono hsub).trans (JoinedIn.of_segment_subset ?_)
  rintro _ ⟨b, a, hb, ha, hab, rfl⟩
  show _ ≤ profile g _ _
  have e0 : (b • (!₂[q 0, q 1, 0] : EuclideanSpace ℝ (Fin 3)) + a • q) 0 = q 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    linear_combination q 0 * hab
  have e1 : (b • (!₂[q 0, q 1, 0] : EuclideanSpace ℝ (Fin 3)) + a • q) 1 = q 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul]
    linear_combination q 1 * hab
  have e2 : (b • (!₂[q 0, q 1, 0] : EuclideanSpace ℝ (Fin 3)) + a • q) 2 = a * q 2 := by
    simp
  rw [e0, e1, e2]
  refine le_trans ?_ hq'
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

/-- The standard smooth handlebody has interior points. -/
theorem interior_smoothHandlebody_nonempty (g : ℕ) : (interior (smoothHandlebody g)).Nonempty := by
  refine ⟨!₂[0, 9 / 10, 0], ?_⟩
  rw [interior_smoothHandlebody]
  show (0 : ℝ) ^ 2 - profile g 0 (9 / 10) < 0
  have h : 0 < profile g 0 (9 / 10) := by
    refine mul_pos (by norm_num) (Finset.prod_pos fun i _ => ?_)
    have hr := radius_pos i
    have hle : 1 / (3 * (g : ℝ)) ≤ 1 / 3 := by
      have hg : (1 : ℝ) ≤ g := Nat.one_le_cast.2 (Fin.pos i)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith [sq_nonneg ((0 : ℝ) - (-1 + (2 * (i : ℝ) + 1) / g))]
  linarith

namespace IsSmoothHandlebody

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {g : ℕ} {H : Set M}

/-- An embedded handlebody is compact. -/
theorem isCompact (h : IsSmoothHandlebody g H) : IsCompact H := by
  obtain ⟨f, hf, -, rfl⟩ := h
  exact (isCompact_smoothHandlebody g).image_of_continuousOn hf.contMDiffOn.continuousOn

/-- An embedded handlebody is connected. -/
theorem isPathConnected (h : IsSmoothHandlebody g H) : IsPathConnected H := by
  obtain ⟨f, hf, -, rfl⟩ := h
  exact (isPathConnected_smoothHandlebody g).image' hf.contMDiffOn.continuousOn

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A local diffeomorphism at the points of a set carries its interior into the interior of the
image. -/
theorem image_interior_subset {f : EuclideanSpace ℝ (Fin 3) → M}
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f s) :
    f '' interior s ⊆ interior (f '' s) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨Φ, hqΦ, heq⟩ := hf ⟨q, interior_subset hq⟩
  let e := Φ.toOpenPartialHomeomorph
  have hopen : IsOpen (Φ.source ∩ interior s) := Φ.open_source.inter isOpen_interior
  have himg : f '' (Φ.source ∩ interior s) = e '' (Φ.source ∩ interior s) :=
    (heq.mono inter_subset_left).image_eq
  refine mem_interior.2 ⟨f '' (Φ.source ∩ interior s),
    image_mono (inter_subset_right.trans interior_subset), ?_, ⟨q, ⟨hqΦ, hq⟩, rfl⟩⟩
  rw [himg]
  exact e.isOpen_image_of_subset_source hopen inter_subset_left

omit [IsManifold (𝓡 3) ∞ M] in
/-- The frontier of an embedded handlebody is the image of the standard surface. -/
theorem frontier_eq {f : EuclideanSpace ℝ (Fin 3) → M}
    (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g))
    (hinj : InjOn f (smoothHandlebody g)) :
    frontier (f '' smoothHandlebody g) = f '' carrier g := by
  have hcpt := (isCompact_smoothHandlebody g).image_of_continuousOn hf.contMDiffOn.continuousOn
  have hcar : carrier g ⊆ smoothHandlebody g := by
    rw [← frontier_smoothHandlebody]
    exact (isClosed_smoothHandlebody g).frontier_subset
  rw [hcpt.isClosed.frontier_eq]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨q, hq, rfl⟩, hnot⟩
    refine ⟨q, ?_, rfl⟩
    rw [← frontier_smoothHandlebody, (isClosed_smoothHandlebody g).frontier_eq]
    exact ⟨hq, fun hi => hnot (image_interior_subset hf ⟨q, hi, rfl⟩)⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨mem_image_of_mem f (hcar hq), fun hi => ?_⟩
    have hqH := hcar hq
    obtain ⟨Φ, hqΦ, heq⟩ := hf ⟨q, hqH⟩
    have hnhds : ∀ᶠ p in 𝓝 q, f p ∈ f '' smoothHandlebody g := by
      have hc : ContinuousAt f q :=
        ((Φ.contMDiffOn.continuousOn.congr heq).continuousAt (Φ.open_source.mem_nhds hqΦ))
      exact hc.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hi)
    have hcl : q ∈ interior (smoothHandlebody g) := by
      by_contra hn
      -- points outside the model near `q` would have preimages in it close to `q`
      have hout : ∃ᶠ p in 𝓝 q, p ∉ smoothHandlebody g := by
        rw [mem_interior_iff_mem_nhds] at hn
        exact Filter.not_eventually.1 hn
      let K := smoothHandlebody g \ Φ.source
      have hK : IsCompact (f '' K) :=
        ((isCompact_smoothHandlebody g).diff Φ.open_source).image_of_continuousOn
          (hf.contMDiffOn.continuousOn.mono sdiff_subset)
      have hfq : f q ∉ f '' K := by
        rintro ⟨r, ⟨hr, hrs⟩, hrq⟩
        exact hrs (hinj hr hqH hrq ▸ hqΦ)
      have hoff : ∀ᶠ p in 𝓝 q, f p ∉ f '' K :=
        ((Φ.contMDiffOn.continuousOn.congr heq).continuousAt
          (Φ.open_source.mem_nhds hqΦ)).preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hfq)
      obtain ⟨p, hp, ⟨r, hr, hrp⟩, hpoff, hps⟩ :=
        (hout.and_eventually
          (hnhds.and (hoff.and (Φ.open_source.mem_nhds hqΦ)))).exists
      by_cases hrs : r ∈ Φ.source
      · rw [heq hrs, heq hps] at hrp
        exact hp (Φ.toPartialEquiv.injOn hrs hps hrp ▸ hr)
      · exact hpoff ⟨r, ⟨hr, hrs⟩, hrp⟩
    rw [← frontier_smoothHandlebody, frontier] at hq
    exact hq.2 hcl

/-- The frontier of an embedded handlebody is homeomorphic to the standard surface. -/
theorem nonempty_homeomorph_frontier (h : IsSmoothHandlebody g H) :
    Nonempty (↥(frontier H) ≃ₜ Surface.standard g) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  have hcar : carrier g ⊆ smoothHandlebody g := by
    rw [← frontier_smoothHandlebody]
    exact (isClosed_smoothHandlebody g).frontier_subset
  have : CompactSpace (carrier g) := isCompact_iff_compactSpace.1 (isCompact_carrier g)
  have hcont : Continuous fun p : carrier g => f p :=
    (hf.contMDiffOn.continuousOn.mono hcar).domRestrict
  have hi : Function.Injective fun p : carrier g => f p :=
    fun p p' hpp => Subtype.ext (hinj (hcar p.2) (hcar p'.2) hpp)
  exact ⟨((Homeomorph.setCongr ((frontier_eq hf hinj).trans (image_eq_range _ _))).trans
    (hcont.isClosedEmbedding hi).toIsEmbedding.toHomeomorph.symm)⟩

end IsSmoothHandlebody

end Manifold3
