import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressionProfile
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LocalDefining
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Relabel
import Canon.Other.Proofs.Manifold.ThreeManifold.LevelSurface
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Compressing a surface along an interior disc

Along a disc in the interior with a product neighbourhood that meets the surface in the rim times
an interval, the band round the rim is replaced by two parallel discs. The chart of the product
neighbourhood need only be a homeomorphism: the result is a smooth two-sided surface as soon as
some smooth function of regular zero set has the sign of the model function in the chart, which
is so for a smooth chart. Labellings of the surface and of its complement pass on to it: the slab
between the discs takes the label of the outer side.

## Main results

* `Canon.IsCompressionChart.isSmoothTwoSidedSurface`: the compressed surface.
* `Canon.IsCompressionChart.isCompressionFunction_of_smooth`: smooth charts give the function.
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

/-- The disc with product neighbourhood of an interior compression: the surface meets the
neighbourhood in the rim times an interval. -/
structure IsCompressionChart (S : Set M)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M) : Prop where
  source_eq : e.source = ball 0 2 ×ˢ Ioo (-1) 1
  target_subset : e.target ⊆ (𝓡∂ 3).interior M
  mem_iff : ∀ p ∈ e.source, e p ∈ S ↔ ‖p.1‖ = 1

/-- A smooth function on the domain of a chart with the sign, there, of the function that cuts out
the compressed model, and with differential non-zero on its zeros. -/
structure IsCompressionFunction (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M)
    (F : M → ℝ) : Prop where
  smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F e.target
  eq_zero_iff : ∀ p ∈ e.source, F (e p) = 0 ↔ ‖p.1‖ ^ 2 = compressionProfile p.2
  pos_iff : ∀ p ∈ e.source, 0 < F (e p) ↔ compressionProfile p.2 < ‖p.1‖ ^ 2
  regular : ∀ x ∈ e.target, F x = 0 →
    ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x v ≠ (0 : ℝ)

/-- The compressed surface in the model: the squared radius is the profile of the height. -/
def compressionModel : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | ‖p.1‖ ^ 2 = compressionProfile p.2}

/-- The surface compressed along the disc of a compression chart. -/
def compressed (S : Set M) (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M) : Set M :=
  (S \ e.target) ∪ e '' (e.source ∩ compressionModel)

/-- A round shell times a connected set of heights is path connected. -/
theorem isPathConnected_shell {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {J : Set ℝ}
    (hJ : IsPathConnected J) :
    IsPathConnected {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ ∈ Ioo a b ∧ p.2 ∈ J} := by
  have hs : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one
  have himage : {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ ∈ Ioo a b ∧ p.2 ∈ J} =
      (fun q : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) => (q.2.1 • q.1, q.2.2)) ''
        (sphere 0 1 ×ˢ (Ioo a b ×ˢ J)) := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨hx, ht⟩
      have hx0 : ‖x‖ ≠ 0 := (ha.trans_lt hx.1).ne'
      exact ⟨(‖x‖⁻¹ • x, ‖x‖, t), ⟨by simp [norm_smul, hx0], hx, ht⟩, by
        simp [smul_smul, hx0]⟩
    · rintro ⟨⟨u, r, s⟩, ⟨hu, hr, hs'⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨?_, hs'⟩
      have : ‖u‖ = 1 := by simpa using hu
      simpa [norm_smul, this, abs_of_pos (ha.trans_lt hr.1)] using hr
  rw [himage]
  exact (hs.prod (((convex_Ioo a b).isPathConnected (nonempty_Ioo.mpr hab)).prod hJ)).image
    (by fun_prop)

namespace IsCompressionChart

/-- The source of a compression chart holds the cylinder of radius two and height one. -/
theorem mem_source (he : IsCompressionChart S e) {p : EuclideanSpace ℝ (Fin 2) × ℝ} (h1 : ‖p.1‖ < 2)
    (h2 : |p.2| < 1) : p ∈ e.source := by
  rw [he.source_eq]
  exact ⟨by simpa using h1, abs_lt.mp h2⟩

theorem norm_lt_of_mem_source (he : IsCompressionChart S e) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : p ∈ e.source) :
    ‖p.1‖ < 2 ∧ |p.2| < 1 := by
  rw [he.source_eq] at h
  exact ⟨by simpa using h.1, abs_lt.mpr h.2⟩

/-- Near the band round the rim a defining function of the surface may be taken positive outside
and negative inside. -/
theorem exists_signed (he : IsCompressionChart S e) {F : M → ℝ} (hF : IsCompressionFunction e F)
    {U : Set M} {f : M → ℝ} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U) (hSU : S = {x ∈ U | f x = 0})
    (hdf : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ)) :
    ∃ (δ : ℝ) (f' : M → ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f' U ∧
      S = {x ∈ U | f' x = 0} ∧
      (∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' x v ≠ (0 : ℝ)) ∧
      ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
        ‖p.1‖ ∈ Ioo (1 - δ) (1 + δ) → p.2 ∈ Ioo (-(7 / 8)) (7 / 8) →
        e p ∈ U ∧ (‖p.1‖ < 1 → f' (e p) < 0) ∧ (1 < ‖p.1‖ → 0 < f' (e p)) := by
  set O := e.source ∩ e ⁻¹' U
  have hOo : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source hU
  set B : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := sphere 0 1 ×ˢ Icc (-(7 / 8)) (7 / 8)
  have hBO : B ⊆ O := by
    intro p hp
    have h1 : ‖p.1‖ = 1 := by simpa using hp.1
    have hs := he.mem_source (p := p) (by linarith) (by
      have := abs_le.mpr hp.2
      linarith)
    exact ⟨hs, (hSU ▸ (he.mem_iff p hs).mpr h1 : e p ∈ {x ∈ U | f x = 0}).1⟩
  obtain ⟨δ₀, hδ₀, hthick⟩ :=
    ((isCompact_sphere _ _).prod isCompact_Icc).exists_thickening_subset_open hOo hBO
  set δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have hband : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, ‖p.1‖ ∈ Ioo (1 - δ) (1 + δ) →
      p.2 ∈ Ioo (-(7 / 8)) (7 / 8) → p ∈ O := by
    intro p hp hpt
    have hr : 0 < ‖p.1‖ := lt_of_le_of_lt (by linarith) hp.1
    refine hthick (Metric.mem_thickening_iff.mpr ⟨(‖p.1‖⁻¹ • p.1, p.2),
      ⟨by simp [norm_smul, hr.ne'], Ioo_subset_Icc_self hpt⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    calc ‖p.1 - ‖p.1‖⁻¹ • p.1‖ = |‖p.1‖ - 1| := by
          rw [show p.1 - ‖p.1‖⁻¹ • p.1 = (1 - ‖p.1‖⁻¹) • p.1 by rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs, ← abs_norm p.1, ← abs_mul, abs_norm,
            sub_mul, one_mul, inv_mul_cancel₀ hr.ne']
      _ < δ₀ := by
          rw [abs_lt]
          constructor <;> linarith [hp.1, hp.2, min_le_left δ₀ (1 / 2)]
  have hfe : ContinuousOn (fun p => f (e p)) O :=
    hf.continuousOn.comp (e.continuousOn.mono inter_subset_left) fun p hp => hp.2
  have hne : ∀ p ∈ O, ‖p.1‖ ≠ 1 → f (e p) ≠ 0 := fun p hp h1 h0 =>
    h1 ((he.mem_iff p hp.1).mp (hSU ▸ ⟨hp.2, h0⟩))
  have hsign : ∀ a b : ℝ, 1 - δ ≤ a → b ≤ 1 + δ → a < b → (b ≤ 1 ∨ 1 ≤ a) →
      (∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
          ‖p.1‖ ∈ Ioo a b → p.2 ∈ Ioo (-(7 / 8)) (7 / 8) → 0 < f (e p)) ∨
        ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
          ‖p.1‖ ∈ Ioo a b → p.2 ∈ Ioo (-(7 / 8)) (7 / 8) → f (e p) < 0 := by
    intro a b ha hb hab hside
    set A : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      {p | ‖p.1‖ ∈ Ioo a b ∧ p.2 ∈ Ioo (-(7 / 8)) (7 / 8)}
    have hA : IsPreconnected A := (isPathConnected_shell (by linarith) hab
      ((convex_Ioo _ _).isPathConnected
        (nonempty_Ioo.mpr (by norm_num)))).isConnected.isPreconnected
    have hAO : A ⊆ O := fun p hp =>
      hband p ⟨lt_of_le_of_lt ha hp.1.1, hp.1.2.trans_le hb⟩ hp.2
    have hA0 : ∀ p ∈ A, f (e p) ≠ 0 := fun p hp => hne p (hAO hp) (by
      rcases hside with h | h
      · exact (hp.1.2.trans_le h).ne
      · exact (h.trans_lt hp.1.1).ne')
    by_contra! hcon
    obtain ⟨⟨p, hp, hpt, hp'⟩, q, hq, hqt, hq'⟩ := hcon
    obtain ⟨r, hr, hr0⟩ := hA.intermediate_value (show p ∈ A from ⟨hp, hpt⟩)
      (show q ∈ A from ⟨hq, hqt⟩) (hfe.mono hAO) ⟨hp', hq'⟩
    exact hA0 r hr hr0
  -- equal signs on both sides would make the differential vanish at a point of the band
  have hopp : ∀ σ : ℝ, σ ≠ 0 → ¬ ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, ‖p.1‖ ∈ Ioo (1 - δ) (1 + δ) →
      p.2 ∈ Ioo (-(7 / 8)) (7 / 8) → ‖p.1‖ ≠ 1 → 0 < σ * f (e p) := by
    intro σ hσ hall
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    set p₀ : EuclideanSpace ℝ (Fin 2) × ℝ := (u, 25 / 32)
    have h1 : ‖p₀.1‖ ∈ Ioo (1 - δ) (1 + δ) := by simp [p₀, hu, hδ]
    have h2 : p₀.2 ∈ Ioo (3 / 4) (7 / 8) := by norm_num [p₀]
    have hp₀ : p₀ ∈ O := hband p₀ h1 ⟨by linarith [h2.1], h2.2⟩
    have hS₀ : e p₀ ∈ S := (he.mem_iff p₀ hp₀.1).mpr hu
    have h₀ : f (e p₀) = 0 := (hSU ▸ hS₀ : e p₀ ∈ {x ∈ U | f x = 0}).2
    have hx : e p₀ ∈ e.target := e.map_source hp₀.1
    have hF₀ : F (e p₀) = 0 := (hF.eq_zero_iff p₀ hp₀.1).2 (by
      rw [compressionProfile.eq_one (by simpa [p₀] using by norm_num), show ‖p₀.1‖ = 1 from hu,
        one_pow])
    -- near the point the function has the sign of `σ * f` off the surface
    have hnear : ∀ᶠ y in 𝓝 (e p₀), F y ≠ 0 → 0 < σ * f y := by
      have hnhds : {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ ∈ Ioo (1 - δ) (1 + δ) ∧
          p.2 ∈ Ioo (3 / 4) (7 / 8)} ∈ 𝓝 p₀ :=
        ((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))).mem_nhds
          ⟨h1, h2⟩
      filter_upwards [(e.symm.continuousAt hx).tendsto.eventually
        (by rwa [e.left_inv hp₀.1]), e.open_target.mem_nhds hx] with y hy hyt hy0
      obtain ⟨hn, ht⟩ := hy
      have hs := e.map_target hyt
      rw [← e.right_inv hyt] at hy0 ⊢
      refine hall _ hn ⟨by linarith [ht.1], ht.2⟩ fun h => hy0 ((hF.eq_zero_iff _ hs).2 ?_)
      rw [compressionProfile.eq_one (by
        rw [abs_of_pos (lt_trans (by norm_num) ht.1)]; exact ht.1.le), h, one_pow]
    obtain ⟨v, hv⟩ := hF.regular _ hx hF₀
    have hint : e p₀ ∉ (𝓡∂ 3).boundary M := fun hb =>
      disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary (he.target_subset hx) hb
    have hFd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (e p₀) :=
      (hF.smooth.contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (e p₀) :=
      (hf.contMDiffAt (hU.mem_nhds hp₀.2)).mdifferentiableAt (by simp)
    obtain ⟨L, hL, hLe⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (e p₀) L ∧
          ∀ w, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (e p₀) w = L w := ⟨_, hFd.hasMFDerivAt, fun w => rfl⟩
    obtain ⟨K, hK, hKe⟩ : ∃ K : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => σ * f y) (e p₀) (σ • K) ∧
          ∀ w, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (e p₀) w = K w :=
      ⟨_, hfd.hasMFDerivAt.const_smul σ, fun w => rfl⟩
    have hnn : ∀ w, L w ≠ 0 → 0 ≤ σ * K w := fun w hw => by
      rcases hw.lt_or_gt with h | h
      · have := mfderiv_nonneg_of_sign (f := fun y => -F y) (g := fun y => σ * f y) hFd.neg
          hK.mdifferentiableAt (by simp [hF₀]) (by simp [h₀])
          (hnear.mono fun y hy hpos => hy (by linarith [hpos] : F y < 0).ne) (v := w)
          (fun hb => absurd hb hint)
          (lt_of_lt_of_eq (neg_pos.2 h) (DFunLike.congr_fun hL.neg.mfderiv w).symm)
        exact le_of_le_of_eq this (DFunLike.congr_fun hK.mfderiv w)
      · have := mfderiv_nonneg_of_sign (f := F) (g := fun y => σ * f y) hFd
          hK.mdifferentiableAt hF₀ (by simp [h₀]) (hnear.mono fun y hy hpos => hy hpos.ne')
          (v := w) (fun hb => absurd hb hint)
          (lt_of_lt_of_eq h (DFunLike.congr_fun hL.mfderiv w).symm)
        exact le_of_le_of_eq this (DFunLike.congr_fun hK.mfderiv w)
    have hv' : L v ≠ 0 := fun h => hv ((hLe v).trans h)
    have hzero : ∀ w, L w ≠ 0 → K w = 0 := fun w hw => by
      have h1 := hnn w hw
      have h2 := hnn (-w) (by simpa using hw)
      rw [map_neg, mul_neg] at h2
      exact (mul_eq_zero.mp (le_antisymm (by linarith) h1)).resolve_left hσ
    obtain ⟨w, -, hw⟩ := hdf _ hS₀
    refine hw ((hKe w).trans ?_)
    by_cases h : L w = 0
    · have := hzero (w + v) (by simpa [h] using hv')
      rwa [map_add, hzero v hv', add_zero] at this
    · exact hzero w h
  rcases hsign 1 (1 + δ) (by linarith) le_rfl (by linarith) (.inr le_rfl) with hout | hout <;>
    rcases hsign (1 - δ) 1 le_rfl (by linarith) (by linarith) (.inl le_rfl) with hin | hin
  · refine (hopp 1 one_ne_zero fun p hp hpt h1 => ?_).elim
    rw [one_mul]
    rcases h1.lt_or_gt with h | h
    · exact hin p ⟨hp.1, h⟩ hpt
    · exact hout p ⟨h, hp.2⟩ hpt
  · exact ⟨δ, f, hδ, hδ2, hf, hSU, hdf, fun p hp hpt => ⟨(hband p hp hpt).2,
      fun h => hin p ⟨hp.1, h⟩ hpt, fun h => hout p ⟨h, hp.2⟩ hpt⟩⟩
  · refine ⟨δ, -f, hδ, hδ2, contDiff_neg.contMDiff.comp_contMDiffOn hf, by simpa using hSU,
      fun x hx => ?_, fun p hp hpt =>
      ⟨(hband p hp hpt).2, fun h => neg_neg_of_pos (hin p ⟨hp.1, h⟩ hpt),
        fun h => neg_pos.mpr (hout p ⟨h, hp.2⟩ hpt)⟩⟩
    obtain ⟨v, hv0, hv⟩ := hdf x hx
    refine ⟨v, hv0, ?_⟩
    rw [mfderiv_neg]
    exact neg_ne_zero.mpr hv
  · refine (hopp (-1) (by norm_num) fun p hp hpt h1 => ?_).elim
    rw [neg_one_mul, neg_pos]
    rcases h1.lt_or_gt with h | h
    · exact hin p ⟨hp.1, h⟩ hpt
    · exact hout p ⟨h, hp.2⟩ hpt

/-- The compressed surface is closed. -/
theorem isClosed_compressed [T2Space M] (he : IsCompressionChart S e) (hS : IsClosed S) :
    IsClosed (compressed S e) := by
  set V : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := ball 0 (3 / 2) ×ˢ Ioo (-(13 / 16)) (13 / 16)
  set C : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (closedBall 0 1 ×ˢ Icc (-(13 / 16)) (13 / 16)) ∩ compressionModel
  have hVs : V ⊆ e.source := fun p hp => by
    refine he.mem_source ?_ ((abs_lt.mpr hp.2).trans (by norm_num))
    have : ‖p.1‖ < 3 / 2 := by simpa using hp.1
    linarith
  have hCs : C ⊆ e.source := fun p hp => by
    refine he.mem_source ?_ ((abs_le.mpr hp.1.2).trans_lt (by norm_num))
    have : ‖p.1‖ ≤ 1 := by simpa using hp.1.1
    linarith
  have hC : IsCompact C := ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) (compressionProfile.contDiff.continuous.comp continuous_snd))
  have heq : compressed S e = (S \ e '' V) ∪ e '' C := by
    ext x
    constructor
    · rintro (⟨hxS, hxt⟩ | ⟨p, ⟨hps, hp⟩, rfl⟩)
      · exact .inl ⟨hxS, fun ⟨q, hq, hqx⟩ => hxt (hqx ▸ e.map_source (hVs hq))⟩
      · rcases le_or_gt |p.2| (13 / 16) with h | h
        · have hle : ‖p.1‖ ≤ 1 := by
            nlinarith [norm_nonneg p.1, show ‖p.1‖ ^ 2 = compressionProfile p.2 from hp,
              compressionProfile.le_one p.2]
          exact .inr ⟨p, ⟨⟨by simpa using hle, abs_le.mp h⟩, hp⟩, rfl⟩
        · refine .inl ⟨(he.mem_iff p hps).mpr ?_, fun ⟨q, hq, hqx⟩ => ?_⟩
          · have hp' : ‖p.1‖ ^ 2 = compressionProfile p.2 := hp
            rw [compressionProfile.eq_one (by linarith)] at hp'
            nlinarith [norm_nonneg p.1]
          · rw [e.injOn (hVs hq) hps hqx] at hq
            exact absurd (abs_lt.mpr hq.2) (not_lt.mpr h.le)
    · rintro (⟨hxS, hxV⟩ | ⟨p, hp, rfl⟩)
      · by_cases hxt : x ∈ e.target
        · refine .inr ⟨e.symm x, ⟨e.map_target hxt, ?_⟩, e.right_inv hxt⟩
          have h1 := (he.mem_iff _ (e.map_target hxt)).mp (by rwa [e.right_inv hxt])
          show ‖(e.symm x).1‖ ^ 2 = _
          rcases lt_or_ge |(e.symm x).2| (13 / 16) with h | h
          · exact absurd ⟨e.symm x, ⟨by simp [h1]; norm_num, abs_lt.mp h⟩, e.right_inv hxt⟩ hxV
          · rw [h1, compressionProfile.eq_one (by linarith), one_pow]
        · exact .inl ⟨hxS, hxt⟩
      · exact .inr ⟨p, ⟨hCs hp, hp.2⟩, rfl⟩
  rw [heq]
  exact (hS.sdiff (e.isOpen_image_of_subset_source
    (isOpen_ball.prod isOpen_Ioo) hVs)).union (hC.image_of_continuousOn
      (e.continuousOn.mono hCs)).isClosed

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The compressed surface in the coordinates of the chart. -/
theorem mem_compressed_iff {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p ∈ e.source) :
    e p ∈ compressed S e ↔ ‖p.1‖ ^ 2 = compressionProfile p.2 := by
  constructor
  · rintro (⟨-, h⟩ | ⟨q, ⟨hq, hq'⟩, hqp⟩)
    · exact absurd (e.map_source hp) h
    · exact e.injOn hq hp hqp ▸ hq'
  · exact fun h => .inr ⟨p, ⟨hp, h⟩, rfl⟩

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- Off the chart compression changes nothing. -/
theorem mem_compressed_iff_of_notMem {x : M} (hx : x ∉ e.target) :
    x ∈ compressed S e ↔ x ∈ S := by
  refine ⟨?_, fun h => .inl ⟨h, hx⟩⟩
  rintro (⟨h, -⟩ | ⟨q, ⟨hq, -⟩, rfl⟩)
  · exact h
  · exact absurd (e.map_source hq) hx

/-- The compressed surface is a smooth two-sided surface. -/
theorem isSmoothTwoSidedSurface [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (he : IsCompressionChart S e) (hS : IsSmoothTwoSidedSurface S) {F : M → ℝ}
    (hF : IsCompressionFunction e F) : IsSmoothTwoSidedSurface (compressed S e) := by
  obtain ⟨hSc, U, f₀, hU, hf₀, hSU₀, hdf₀⟩ := hS
  obtain ⟨δ, f, hδ, hδ2, hf, hSU, hdf, hband⟩ := he.exists_signed hF hU hf₀ hSU₀ hdf₀
  set K : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    closedBall 0 (1 + δ) ×ˢ Icc (-(13 / 16)) (13 / 16) ∪
      closedBall 0 (1 - δ / 2) ×ˢ Icc (-(7 / 8)) (7 / 8)
  set D : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := ball 0 (1 + δ) ×ˢ Ioo (-(7 / 8)) (7 / 8)
  have hKs : K ⊆ e.source := by
    rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [mem_closedBall_zero_iff] at h1 <;>
      exact he.mem_source (by linarith) ((abs_le.mpr h2).trans_lt (by norm_num))
  have hDs : D ⊆ e.source := fun p hp => by
    have h1 := mem_ball_zero_iff.1 hp.1
    exact he.mem_source (by linarith) ((abs_lt.mpr hp.2).trans (by norm_num))
  have hKc : IsClosed (e '' K) :=
    ((((isCompact_closedBall _ _).prod isCompact_Icc).union
      ((isCompact_closedBall _ _).prod isCompact_Icc)).image_of_continuousOn
        (e.continuousOn.mono hKs)).isClosed
  have hmemU : ∀ x, x ∈ S → x ∈ U ∧ f x = 0 := fun x hx => by rwa [hSU] at hx
  have hfS : ∀ x ∈ U, f x = 0 → x ∈ S := fun x hx h => hSU ▸ ⟨hx, h⟩
  -- off the compact part the compressed surface is the surface
  have hkey : ∀ p ∈ e.source, p ∉ K → (e p ∈ compressed S e ↔ e p ∈ S) := by
    intro p hp hpK
    rw [mem_compressed_iff hp, he.mem_iff p hp]
    rcases le_or_gt |p.2| (13 / 16) with h | h
    · have h1 : 1 + δ < ‖p.1‖ := not_le.1 fun h1 =>
        hpK (.inl ⟨mem_closedBall_zero_iff.2 h1, abs_le.1 h⟩)
      refine iff_of_false (fun h2 => ?_) (by linarith)
      nlinarith [compressionProfile.le_one p.2]
    · rw [compressionProfile.eq_one (by linarith)]
      exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
  refine isSmoothTwoSidedSurface_of_two (he.isClosed_compressed hSc) (U₁ := U \ e '' K)
    (U₂ := e '' D) (f₁ := f) (f₂ := F) (hU.sdiff hKc)
    (e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) hDs) (hf.mono sdiff_subset)
    (hF.smooth.mono (image_subset_iff.2 fun p hp => e.map_source (hDs hp))) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    refine Iff.trans ?_ (⟨fun h => (hmemU x h).2, hfS x hx.1⟩ : x ∈ S ↔ f x = 0)
    by_cases hxt : x ∈ e.target
    · rw [← e.right_inv hxt]
      exact hkey _ (e.map_target hxt) fun h => hx.2 ⟨_, h, e.right_inv hxt⟩
    · exact mem_compressed_iff_of_notMem hxt
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_compressed_iff (hDs hp), hF.eq_zero_iff p (hDs hp)]
  · rintro x ⟨hxS, hxU, hxK⟩
    refine hdf x ?_
    by_cases hxt : x ∈ e.target
    · rw [← e.right_inv hxt] at hxS ⊢
      exact (hkey _ (e.map_target hxt) fun h => hxK ⟨_, h, e.right_inv hxt⟩).1 hxS
    · exact (mem_compressed_iff_of_notMem hxt).1 hxS
  · rintro _ ⟨hxS, p, hp, rfl⟩
    have hps := hDs hp
    obtain ⟨v, hv⟩ := hF.regular _ (e.map_source hps)
      ((hF.eq_zero_iff p hps).2 ((mem_compressed_iff hps).1 hxS))
    exact ⟨v, fun hb => absurd hb fun hb => disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
      (he.target_subset (e.map_source hps)) hb, hv⟩
  · intro x hx
    by_cases hxt : x ∈ e.target
    · set p := e.symm x
      have hp : p ∈ e.source := e.map_target hxt
      rw [← e.right_inv hxt] at hx ⊢
      have hm := (mem_compressed_iff hp).1 hx
      have hle : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, compressionProfile.le_one p.2]
      by_cases h : |p.2| < 7 / 8
      · exact .inr ⟨p, ⟨mem_ball_zero_iff.2 (by linarith), abs_lt.1 h⟩, rfl⟩
      · rw [compressionProfile.eq_one (by linarith), pow_eq_one_iff_of_nonneg (norm_nonneg _)
          two_ne_zero] at hm
        refine .inl ⟨(hmemU _ ((he.mem_iff p hp).2 hm)).1, ?_⟩
        rintro ⟨q, hq, hqp⟩
        obtain rfl := e.injOn (hKs hq) hp hqp
        rcases hq with ⟨-, h2⟩ | ⟨h1, -⟩
        · linarith [abs_le.2 h2]
        · linarith [mem_closedBall_zero_iff.1 h1]
    · have hxS := (mem_compressed_iff_of_notMem hxt).1 hx
      exact .inl ⟨(hmemU x hxS).1, fun ⟨q, hq, hqx⟩ => hxt (hqx ▸ e.map_source (hKs hq))⟩
  · rintro _ ⟨⟨-, hxK⟩, p, hp, rfl⟩
    have hnK : p ∉ K := fun h => hxK ⟨p, h, rfl⟩
    have h1 := mem_ball_zero_iff.1 hp.1
    have ht : 13 / 16 < |p.2| := not_le.1 fun h =>
      hnK (.inl ⟨mem_closedBall_zero_iff.2 h1.le, abs_le.1 h⟩)
    have h0 : 1 - δ / 2 < ‖p.1‖ := not_le.1 fun h =>
      hnK (.inr ⟨mem_closedBall_zero_iff.2 h, Ioo_subset_Icc_self hp.2⟩)
    obtain ⟨hpU, hneg, hpos⟩ := hband p ⟨by linarith, h1⟩ hp.2
    rw [hF.pos_iff p (hDs hp), compressionProfile.eq_one (by linarith)]
    rcases lt_trichotomy ‖p.1‖ 1 with h | h | h
    · exact iff_of_false (hneg h).not_gt (by nlinarith [norm_nonneg p.1])
    · exact iff_of_false (by rw [(hmemU _ ((he.mem_iff p (hDs hp)).2 h)).2]; exact lt_irrefl _)
        (by rw [h, one_pow]; exact lt_irrefl _)
    · exact iff_of_true (hpos h) (by nlinarith)

/-- A smooth chart gives the function. -/
theorem isCompressionFunction_of_smooth [IsManifold (𝓡∂ 3) ∞ M]
    (hsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ e e.source)
    (hsm' : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ e.symm e.target) :
    IsCompressionFunction e fun x => ‖(e.symm x).1‖ ^ 2 - compressionProfile (e.symm x).2 := by
  set g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p => ‖p.1‖ ^ 2 - compressionProfile p.2
  have hg : ContDiff ℝ ∞ g := ((contDiff_norm_sq ℝ).comp contDiff_fst).sub
    (compressionProfile.contDiff.comp contDiff_snd)
  refine ⟨hg.contMDiff.comp_contMDiffOn hsm', fun p hp => ?_, fun p hp => ?_, fun x hx h0 => ?_⟩
  · simp [e.left_inv hp, sub_eq_zero]
  · simp [e.left_inv hp]
  set p := e.symm x
  have hp : p ∈ e.source := e.map_target hx
  have hm : ‖p.1‖ ^ 2 = compressionProfile p.2 := sub_eq_zero.1 h0
  have hD : HasFDerivAt g
      ((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) -
        (deriv compressionProfile p.2 •
          ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) p := by
    refine ((hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst).sub ?_
    exact ((compressionProfile.contDiff.differentiable (by simp)) p.2).hasDerivAt.comp_hasFDerivAt
      p hasFDerivAt_snd
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ g p w ≠ 0 := by
    rw [hD.fderiv]
    rcases eq_or_ne p.1 0 with h | h
    · have ht0 : p.2 ≠ 0 := fun ht => by
        rw [h, ht, compressionProfile.apply_zero] at hm
        simp at hm
      have ht34 : |p.2| < 3 / 4 := by
        by_contra hge
        rw [h, compressionProfile.eq_one (not_lt.mp hge)] at hm
        simp at hm
      exact ⟨(0, 1), by simp [h, compressionProfile.deriv_ne_zero ht34 ht0]⟩
    · exact ⟨(p.1, 0), by simp [inner_self_eq_norm_sq_to_K, h]⟩
  refine ⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) e p w, ?_⟩
  have hed : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) e p :=
    (hsm.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => g (e.symm x)) x :=
    (hg.contMDiff.contMDiffAt.comp x
      (hsm'.contMDiffAt (e.open_target.mem_nhds hx))).mdifferentiableAt (by simp)
  have hev : (fun x => g (e.symm x)) ∘ e =ᶠ[𝓝 p] g := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    simp [e.left_inv hq]
  rw [← hev.fderiv_eq, ← mfderiv_eq_fderiv,
    mfderiv_comp p (by rwa [e.right_inv hx]) hed, e.right_inv hx] at hw
  exact hw

end IsCompressionChart

end Canon

end
