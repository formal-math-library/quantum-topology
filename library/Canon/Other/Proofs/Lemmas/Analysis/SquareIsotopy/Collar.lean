import Canon.Other.Proofs.Lemmas.Analysis.SquareIsotopy.Boundary
import Canon.Other.Proofs.Lemmas.TQFT.Surface.RadialCorrection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Straightening a collar of a change of parameter of the square

A change of parameter that fixes the boundary differs from the identity by at most a multiple of
the distance to the boundary, and its differential there can be interpolated linearly with the
identity. A cut-off in the logarithm of the distance has gradient times distance as small as one
likes, so interpolating with it keeps the differential invertible and makes the map the identity
near the boundary.

## Main results

* `Canon.IsSquareDiffeo.exists_fixing_collar`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

variable {P : Set (ℝ × ℝ)} {σ : ℝ × ℝ → ℝ × ℝ}

theorem convex_paramSquare : Convex ℝ paramSquare := by
  rw [paramSquare, Icc_prod_eq]
  exact (convex_Icc _ _).prod (convex_Icc _ _)

/-- The distance of a point of the square to the boundary. -/
def sideDist (p : ℝ × ℝ) : ℝ := min (min p.1 (1 - p.1)) (min p.2 (1 - p.2))

theorem continuous_sideDist : Continuous sideDist := by unfold sideDist; fun_prop

theorem sideDist_eq_zero_iff {p : ℝ × ℝ} (hp : p ∈ paramSquare) :
    sideDist p ≤ 0 ↔ p ∉ interior paramSquare := by
  obtain ⟨h1, h2⟩ := mem_paramSquare.1 hp
  simp only [interior_paramSquare, mem_prod, mem_Ioo, sideDist, min_le_iff, sub_nonpos, not_and_or,
    not_lt]

/-- The linear map with the given images of the axes has this determinant. -/
def axesDet (L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) : ℝ :=
  (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2

theorem axesDet_ne_zero_iff {L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ} : axesDet L ≠ 0 ↔ Injective L := by
  have e : ∀ v : ℝ × ℝ, L v = (v.1 * (L (1, 0)).1 + v.2 * (L (0, 1)).1,
      v.1 * (L (1, 0)).2 + v.2 * (L (0, 1)).2) := fun v => by
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul]
    rfl
  constructor
  · intro h
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [e v, Prod.mk_eq_zero] at hv
    have h1 : axesDet L * v.1 = 0 := by
      unfold axesDet
      linear_combination (L (0, 1)).2 * hv.1 - (L (0, 1)).1 * hv.2
    have h2 : axesDet L * v.2 = 0 := by
      unfold axesDet
      linear_combination -(L (1, 0)).2 * hv.1 + (L (1, 0)).1 * hv.2
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_left h) ((mul_eq_zero.1 h2).resolve_left h)
  · intro h h0
    unfold axesDet at h0
    have hd : ((L (0, 1)).2, -(L (1, 0)).2) = (0 : ℝ × ℝ) := h (by
      rw [map_zero, e]
      exact Prod.ext (by simp; linarith) (by simp; ring))
    have hb : ((L (0, 1)).1, -(L (1, 0)).1) = (0 : ℝ × ℝ) := h (by
      rw [map_zero, e]
      exact Prod.ext (by simp; ring) (by simp; linarith))
    have : ((0 : ℝ), (1 : ℝ)) = 0 := h (by
      rw [map_zero]
      exact Prod.ext (Prod.mk_eq_zero.1 hb).1 (Prod.mk_eq_zero.1 hd).1)
    simp at this

theorem continuous_axesDet : Continuous axesDet := by unfold axesDet; fun_prop

/-- The smooth cut-off in the logarithm of the distance. -/
def logCut (ε δ t : ℝ) : ℝ :=
  if t ≤ ε / 2 then 1 else 1 - Real.smoothTransition (δ * (Real.log t - Real.log ε))

section LogCut

variable {ε δ t : ℝ}

theorem logCut_of_le (hε : 0 < ε) (hδ : 0 < δ) (ht : t ≤ ε) : logCut ε δ t = 1 := by
  unfold logCut
  split
  · rfl
  · rename_i h
    rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hδ.le
      (sub_nonpos.2 (Real.log_le_log (by linarith [not_le.1 h]) ht))), sub_zero]

theorem logCut_of_ge (hε : 0 < ε) (hδ : 0 < δ) (ht : ε * Real.exp (1 / δ) ≤ t) :
    logCut ε δ t = 0 := by
  have h1 : ε ≤ t := le_trans (le_mul_of_one_le_right hε.le (Real.one_le_exp (by positivity))) ht
  unfold logCut
  rw [if_neg (by linarith), Real.smoothTransition.one_of_one_le, sub_self]
  have h2 := Real.log_le_log (by positivity) ht
  rw [Real.log_mul hε.ne' (Real.exp_ne_zero _), Real.log_exp] at h2
  calc (1 : ℝ) = δ * (1 / δ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hδ.le

theorem logCut_mem (t : ℝ) : logCut ε δ t ∈ Icc (0 : ℝ) 1 := by
  unfold logCut
  split <;> simp [Real.smoothTransition.nonneg, Real.smoothTransition.le_one]

theorem contDiff_logCut (hε : 0 < ε) (hδ : 0 < δ) : ContDiff ℝ ∞ (logCut ε δ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge x ε with hx | hx
  · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hx) fun y hy => logCut_of_le hε hδ (le_of_lt hy))
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem
      (Ioi_mem_nhds (by linarith : ε / 2 < x)) fun y (hy : ε / 2 < y) => if_neg (not_le.2 hy))
    exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp x (contDiffAt_const.mul
      ((Real.contDiffAt_log.2 (by linarith : x ≠ 0)).sub contDiffAt_const)))

theorem abs_mul_deriv_logCut_le {C : ℝ} (hC : ∀ z, |deriv Real.smoothTransition z| ≤ C)
    (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 ≤ t) : t * |deriv (logCut ε δ) t| ≤ δ * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rcases lt_or_ge t ε with hx | hx
  · have he : logCut ε δ =ᶠ[𝓝 t] fun _ => 1 :=
      eventually_of_mem (Iio_mem_nhds hx) fun y hy => logCut_of_le hε hδ (le_of_lt hy)
    rw [he.deriv_eq]
    simp [mul_nonneg hδ.le hC0]
  · have he : logCut ε δ =ᶠ[𝓝 t]
        fun t => 1 - Real.smoothTransition (δ * (Real.log t - Real.log ε)) :=
      eventually_of_mem (Ioi_mem_nhds (by linarith : ε / 2 < t))
        fun y (hy : ε / 2 < y) => if_neg (not_le.2 hy)
    rw [he.deriv_eq]
    have hd : HasDerivAt (fun t => 1 - Real.smoothTransition (δ * (Real.log t - Real.log ε)))
        (-(deriv Real.smoothTransition (δ * (Real.log t - Real.log ε)) * (δ * t⁻¹))) t :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
        (((Real.hasDerivAt_log (by linarith : t ≠ 0)).sub_const _).const_mul δ)).const_sub 1
    rw [hd.deriv, abs_neg, abs_mul, abs_mul, abs_of_pos hδ, abs_inv, abs_of_nonneg ht]
    calc t * (|deriv Real.smoothTransition (δ * (Real.log t - Real.log ε))| * (δ * t⁻¹))
        = δ * |deriv Real.smoothTransition (δ * (Real.log t - Real.log ε))| * (t * t⁻¹) := by ring
      _ ≤ δ * C := by
        rw [mul_inv_cancel₀ (by linarith : t ≠ 0), mul_one]
        exact mul_le_mul_of_nonneg_left (hC _) hδ.le

end LogCut

/-- In a family of maps of the square into itself that are immersive and fix the boundary, with
one of them injective, all are bijections of the square. -/
theorem bijOn_of_family {f : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => f q.1 q.2)
    (hd : ∀ s, ∀ p ∈ paramSquare, Injective (fderiv ℝ (f s) p))
    (hm : ∀ s, MapsTo (f s) paramSquare paramSquare)
    (hfix : ∀ s, EqOn (f s) id (paramSquare \ interior paramSquare))
    {s₀ : ℝ} (h₀ : InjOn (f s₀) paramSquare) (s : ℝ) : BijOn (f s) paramSquare paramSquare := by
  set F : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q => (q.1, f q.1 q.2) with hFdef
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hf
  have hchart : ∀ s, ∀ p ∈ paramSquare, ∃ ψ : OpenPartialHomeomorph (ℝ × (ℝ × ℝ)) (ℝ × (ℝ × ℝ)),
      (s, p) ∈ ψ.source ∧ EqOn ψ F ψ.source := by
    intro s p hp
    have hinj : Injective (fderiv ℝ F (s, p)) := by
      rw [hFdef, (hasFDerivAt_fst.prodMk (hf.differentiable (by simp) _).hasFDerivAt).fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1
        (show (v.1, fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (s, p) v) = 0 from hv)
      have hp' : fderiv ℝ (f s) p v.2 = 0 := by
        have hsp := HasFDerivAt.comp (g := fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) p
          (hf.differentiable (by simp) (s, p)).hasFDerivAt
          ((hasFDerivAt_const s p).prodMk (hasFDerivAt_id p))
        change HasFDerivAt (f s) _ p at hsp
        rw [hsp.fderiv]
        refine Eq.trans ?_ h2
        refine congrArg (fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (s, p)) ?_
        exact Prod.ext h1.symm rfl
      exact Prod.ext h1 ((injective_iff_map_eq_zero _).1 (hd s p hp) _ hp')
    obtain ⟨ψ, hψ, -, he, -, -⟩ := exists_smoothChart isOpen_univ hF.contDiffOn (mem_univ (s, p))
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    exact ⟨ψ, hψ, he⟩
  have hint : ∀ s, MapsTo (f s) (interior paramSquare) (interior paramSquare) := by
    intro s p hp
    obtain ⟨ψ, hψ, heq, -, -⟩ : ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
        p ∈ ψ.source ∧ EqOn ψ (f s) ψ.source ∧ True ∧ True := by
      obtain ⟨ψ, h1, -, h2, -, -⟩ := exists_smoothChart isOpen_univ
        (hf.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (f s)).contDiffOn (mem_univ p)
        ⟨hd s p (interior_subset hp),
          LinearMap.injective_iff_surjective.1 (hd s p (interior_subset hp))⟩
      exact ⟨ψ, h1, h2, trivial, trivial⟩
    refine interior_maximal ?_ (ψ.isOpen_image_source_inter isOpen_interior)
      ⟨p, ⟨hψ, hp⟩, heq hψ⟩
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    rw [heq hq]
    exact hm s (interior_subset hq')
  let A : Set ℝ := {s | InjOn (f s) paramSquare}
  have hAc : IsClosed A := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => ?_)
    obtain ⟨p, hp, q, hq, he, hne⟩ :
        ∃ p ∈ paramSquare, ∃ q ∈ paramSquare, f s p = f s q ∧ p ≠ q := by
      by_contra hne
      simp only [not_exists, not_and, not_not] at hne
      exact hs fun p hp q hq e => hne p hp q hq e
    by_cases hpi : p ∈ interior paramSquare
    · by_cases hqi : q ∈ interior paramSquare
      · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hne
        obtain ⟨ψ, hψ, hψe⟩ := hchart s p hp
        obtain ⟨φ, hφ, hφe⟩ := hchart s q hq
        have n₁ := (ψ.isOpen_image_source_inter
          (isOpen_univ.prod (hU.inter isOpen_interior))).mem_nhds
            ⟨(s, p), ⟨hψ, mem_univ s, hpU, hpi⟩, (hψe hψ : ψ (s, p) = (s, f s p))⟩
        have n₂ := (φ.isOpen_image_source_inter
          (isOpen_univ.prod (hV.inter isOpen_interior))).mem_nhds
            ⟨(s, q), ⟨hφ, mem_univ s, hqV, hqi⟩,
              (hφe hφ : φ (s, q) = (s, f s q))⟩
        rw [show F (s, q) = (s, f s p) from Prod.ext rfl he.symm] at n₂
        obtain ⟨W, hW, hWsub⟩ : ∃ W ∈ 𝓝 s, ∀ r ∈ W,
            (r, f s p) ∈ ψ '' (ψ.source ∩ univ ×ˢ (U ∩ interior paramSquare)) ∩
              φ '' (φ.source ∩ univ ×ˢ (V ∩ interior paramSquare)) :=
          ⟨_, (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
            (inter_mem n₁ n₂), fun r hr => hr⟩
        refine mem_of_superset hW fun r hr hinj => ?_
        obtain ⟨⟨⟨r₁, a⟩, ⟨ha, -, haU, hai⟩, hae⟩, ⟨⟨r₂, b⟩, ⟨hb, -, hbV, hbi⟩, hbe⟩⟩ := hWsub r hr
        rw [hψe ha] at hae
        rw [hφe hb] at hbe
        simp only [hFdef, Prod.mk.injEq] at hae hbe
        obtain ⟨rfl, hae⟩ := hae
        obtain ⟨rfl, hbe⟩ := hbe
        exact disjoint_left.1 hUV haU (hinj (interior_subset hai) (interior_subset hbi)
          (hae.trans hbe.symm) ▸ hbV)
      · have hh := hint s hpi
        rw [he, hfix s ⟨hq, hqi⟩] at hh
        exact absurd hh hqi
    · have e := hfix s ⟨hp, hpi⟩
      by_cases hqi : q ∈ interior paramSquare
      · have hh := hint s hqi
        rw [← he, e] at hh
        exact absurd hh hpi
      · exact absurd (e.symm.trans (he.trans (hfix s ⟨hq, hqi⟩))) hne
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun s hs => by
    obtain ⟨U, hU, hUi⟩ := InjOn.exists_mem_nhdsSet (f := F) (s := {s} ×ˢ paramSquare)
      (by
        rintro ⟨a, p⟩ ⟨rfl : a = s, hp⟩ ⟨b, q⟩ ⟨rfl : b = a, hq⟩ e
        exact Prod.ext rfl (hs hp hq (Prod.mk.inj e).2))
      (isCompact_singleton.prod isCompact_Icc) (fun q _ => hF.continuous.continuousAt)
      fun ⟨a, p⟩ hp => by
        obtain ⟨ψ, hψ, hψe⟩ := hchart a p hp.2
        exact ⟨ψ.source, ψ.open_source.mem_nhds hψ, hψe.injOn_iff.1 ψ.injOn⟩
    obtain ⟨O, hO, hsO, hOU⟩ := mem_nhdsSet_iff_exists.1 hU
    obtain ⟨W, V, hW, hV, hsW, hVs, hWV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hO hsO
    refine mem_of_superset (hW.mem_nhds (hsW rfl)) fun r hr p hp q hq e => ?_
    exact (Prod.mk.inj (hUi (hOU (hWV ⟨hr, hVs hp⟩)) (hOU (hWV ⟨hr, hVs hq⟩))
      (show F (r, p) = F (r, q) from Prod.ext rfl e))).2
  have hs : InjOn (f s) paramSquare :=
    (IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨s₀, h₀⟩ ▸ mem_univ s : s ∈ A)
  refine ⟨hm s, hs, fun z hz => ?_⟩
  by_cases hzi : z ∈ interior paramSquare
  swap
  · exact ⟨z, hz, hfix s ⟨hz, hzi⟩⟩
  have hcs : Continuous (f s) := (hf.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hopen : IsOpen (f s '' interior paramSquare) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨ψ, hψ, -, he, -, -⟩ := exists_smoothChart isOpen_univ
      (hf.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (f s)).contDiffOn (mem_univ p)
      ⟨hd s p (interior_subset hp),
        LinearMap.injective_iff_surjective.1 (hd s p (interior_subset hp))⟩
    refine mem_of_superset ((ψ.isOpen_image_source_inter isOpen_interior).mem_nhds
      ⟨p, ⟨hψ, hp⟩, he hψ⟩) ?_
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    exact ⟨q, hq', (he hq).symm⟩
  have hpre : IsPreconnected (interior paramSquare) :=
    convex_paramSquare.interior.isPreconnected
  have hcl : f s '' interior paramSquare = f s '' paramSquare ∩ interior paramSquare := by
    ext w
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hw
      exact ⟨⟨q, interior_subset hq, rfl⟩, hint s hq⟩
    · obtain ⟨⟨q, hq, hqw⟩, hwi⟩ := hw
      refine ⟨q, by_contra fun hqn => hqn ?_, hqw⟩
      rwa [← hqw, hfix s ⟨hq, hqn⟩] at hwi
  have hsub : interior paramSquare ⊆ f s '' interior paramSquare := by
    refine hpre.subset_left_of_subset_union hopen
      (((isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1)).image hcs).isClosed.isOpen_compl)
      (disjoint_left.2 fun z hz hn => hn (image_mono interior_subset hz)) (fun z hz => ?_) ?_
    · by_cases hzm : z ∈ f s '' paramSquare
      · exact .inl (hcl ▸ ⟨hzm, hz⟩)
      · exact .inr hzm
    · have hc : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ interior paramSquare := by
        rw [interior_paramSquare]; norm_num
      exact ⟨_, hint s hc, _, hc, rfl⟩
  obtain ⟨p, hp, rfl⟩ := hsub hzi
  exact ⟨p, interior_subset hp, rfl⟩

namespace IsSquareDiffeo

variable (h : IsSquareDiffeo P σ)

include h

/-- A change of parameter keeps orientation. -/
theorem axesDet_pos {p : ℝ × ℝ} (hp : p ∈ paramSquare) : 0 < axesDet (fderiv ℝ σ p) := by
  have hc : Continuous fun q => axesDet (fderiv ℝ σ q) :=
    continuous_axesDet.comp (h.smooth.continuous_fderiv (by simp))
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ paramSquare := paramSquareCorners_subset (.inl rfl)
  have hz : 0 < axesDet (fderiv ℝ σ ((0 : ℝ), (0 : ℝ))) := by
    obtain ⟨a, d, e1, e2⟩ := h.deriv_side_pos (.inl rfl) (left_mem_Icc.2 zero_le_one)
    rw [axesDet, e1, e2]
    simpa using mul_pos a d
  by_contra hn
  obtain ⟨q, hq, hq0⟩ := convex_paramSquare.isPreconnected.intermediate_value hp h00
    hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hn, hz.le⟩)
  exact axesDet_ne_zero_iff.2 (h.injective_fderiv q hq) hq0

/-- Where the boundary is fixed pointwise the differential interpolates with the identity. -/
theorem injective_interpolation (hfix : EqOn σ id (paramSquare \ interior paramSquare))
    {p : ℝ × ℝ} (hp : p ∈ paramSquare) (hpi : p ∉ interior paramSquare) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    0 < axesDet ((1 - a) • fderiv ℝ σ p + a • ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  have hdet := h.axesDet_pos hp
  obtain ⟨hx, hy⟩ := mem_paramSquare.1 hp
  have hlin : ∀ (c : ℝ) (u : ℝ), c = 0 ∨ c = 1 → u ∈ Icc (0 : ℝ) 1 →
      fderiv ℝ σ (u, c) (1, 0) = (1, 0) ∧ fderiv ℝ σ (c, u) (0, 1) = (0, 1) := by
    intro c u hc hu
    obtain ⟨-, -, e1, e2⟩ := h.deriv_side_pos hc hu
    have hI := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
    have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp
    have hnot : ∀ v : ℝ, ((v, c) : ℝ × ℝ) ∉ interior paramSquare ∧
        ((c, v) : ℝ × ℝ) ∉ interior paramSquare := fun v => by
      rw [interior_paramSquare]
      rcases hc with rfl | rfl <;> simp
    constructor
    · have hdiff : DifferentiableAt ℝ (fun x => (σ (x, c)).1) u :=
        ((h.smooth.differentiable (by simp)).comp
          (differentiable_id.prodMk (differentiable_const c))).fst u
      rw [e1, ← hdiff.derivWithin (hI u hu),
        derivWithin_congr (f₁ := fun x => (σ (x, c)).1) (f := fun x => x)
          (s := Icc (0 : ℝ) 1) (x := u)
          (fun x hx => congrArg Prod.fst (hfix ⟨mem_paramSquare.2 ⟨hx, hcI⟩, (hnot x).1⟩))
          (congrArg Prod.fst (hfix ⟨mem_paramSquare.2 ⟨hu, hcI⟩, (hnot u).1⟩)),
        derivWithin_id' _ _ (hI u hu)]
    · have hdiff : DifferentiableAt ℝ (fun x => (σ (c, x)).2) u :=
        ((h.smooth.differentiable (by simp)).comp
          ((differentiable_const c).prodMk differentiable_id)).snd u
      rw [e2, ← hdiff.derivWithin (hI u hu),
        derivWithin_congr (f₁ := fun x => (σ (c, x)).2) (f := fun x => x)
          (s := Icc (0 : ℝ) 1) (x := u)
          (fun x hx => congrArg Prod.snd (hfix ⟨mem_paramSquare.2 ⟨hcI, hx⟩, (hnot x).2⟩))
          (congrArg Prod.snd (hfix ⟨mem_paramSquare.2 ⟨hcI, hu⟩, (hnot u).2⟩)),
        derivWithin_id' _ _ (hI u hu)]
  obtain ⟨x, y⟩ := p
  have key : (fderiv ℝ σ (x, y) (1, 0) = (1, 0)) ∨ (fderiv ℝ σ (x, y) (0, 1) = (0, 1)) := by
    rcases boundary_cases hp hpi with e | e | e | e <;> simp only at e <;> subst e
    · exact .inr (hlin _ y (.inl rfl) hy).2
    · exact .inr (hlin _ y (.inr rfl) hy).2
    · exact .inl (hlin _ x (.inl rfl) hx).1
    · exact .inl (hlin _ x (.inr rfl) hx).1
  unfold axesDet at hdet ⊢
  rcases key with e | e
  · rw [e] at hdet
    simp [e] at hdet ⊢
    rcases ha.1.eq_or_lt with e' | e'
    · rw [← e']; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) hdet.le]
  · rw [e] at hdet
    simp [e] at hdet ⊢
    rcases ha.1.eq_or_lt with e' | e'
    · rw [← e']; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) hdet.le]

/-- Near the boundary the interpolated differentials are bounded below. -/
theorem exists_lower_bound (hfix : EqOn σ id (paramSquare \ interior paramSquare)) :
    ∃ η m : ℝ, 0 < η ∧ 0 < m ∧ ∀ p ∈ paramSquare, sideDist p ≤ η → ∀ a ∈ Icc (0 : ℝ) 1, ∀ v,
      m * ‖v‖ ≤ ‖((1 - a) • fderiv ℝ σ p + a • ContinuousLinearMap.id ℝ (ℝ × ℝ)) v‖ := by
  let M : ℝ × ℝ → ℝ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ := fun p a =>
    (1 - a) • fderiv ℝ σ p + a • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hMc : Continuous fun q : (ℝ × ℝ) × ℝ => M q.1 q.2 :=
    ((continuous_const.sub continuous_snd).smul
      ((h.smooth.continuous_fderiv (by simp)).comp continuous_fst)).add
      (continuous_snd.smul continuous_const)
  have hBc : IsCompact (paramSquare \ interior paramSquare) := isCompact_Icc.diff isOpen_interior
  obtain ⟨U, V, hU, hV, hBU, hIV, hUV⟩ := generalized_tube_lemma hBc isCompact_Icc
    (isOpen_lt continuous_const (continuous_axesDet.comp hMc) :
      IsOpen {q : (ℝ × ℝ) × ℝ | 0 < axesDet (M q.1 q.2)})
    (fun q hq => h.injective_interpolation hfix hq.1.1 hq.1.2 hq.2)
  obtain ⟨η, hη, hηU⟩ : ∃ η > 0, ∀ p ∈ paramSquare, sideDist p ≤ η → p ∈ U := by
    rcases (paramSquare \ U).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp _ => by
        by_contra hn
        exact he.subset ⟨hp, hn⟩⟩
    obtain ⟨q, hq, hmin⟩ :=
      (isCompact_Icc.diff hU).exists_isMinOn hne continuous_sideDist.continuousOn
    refine ⟨sideDist q / 2, ?_, fun p hp hle => by_contra fun hn => ?_⟩
    · have : ¬ sideDist q ≤ 0 := fun hle =>
        hq.2 (hBU ⟨hq.1, (sideDist_eq_zero_iff hq.1).1 hle⟩)
      linarith [not_le.1 this]
    · have : ¬ sideDist q ≤ 0 := fun hle =>
        hq.2 (hBU ⟨hq.1, (sideDist_eq_zero_iff hq.1).1 hle⟩)
      linarith [isMinOn_iff.1 hmin p ⟨hp, hn⟩, not_le.1 this]
  let K := (paramSquare ∩ {p | sideDist p ≤ η}) ×ˢ Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℝ × ℝ) 1
  have hK : IsCompact K := (isCompact_Icc.inter_right
    (isClosed_le continuous_sideDist continuous_const)).prod
      (isCompact_Icc.prod (isCompact_sphere _ _))
  have hφ : Continuous fun q : (ℝ × ℝ) × ℝ × (ℝ × ℝ) => ‖M q.1 q.2.1 q.2.2‖ :=
    ((hMc.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply continuous_snd.snd).norm
  have hKne : K.Nonempty :=
    ⟨((0, 0), 0, (1, 0)),
      ⟨paramSquareCorners_subset (.inl rfl), by simp [sideDist, hη.le]⟩, by simp,
      by simp [Prod.norm_def]⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn hKne hφ.continuousOn
  set m := ‖M q₀.1 q₀.2.1 q₀.2.2‖
  have hm : 0 < m := by
    refine norm_pos_iff.2 fun e => ?_
    have := (injective_iff_map_eq_zero _).1 (axesDet_ne_zero_iff.1
      (hUV (Set.mk_mem_prod (hηU q₀.1 hq₀.1.1 hq₀.1.2) (hIV hq₀.2.1)) : _ < _).ne') _ e
    simpa [this] using hq₀.2.2
  have hbound : ∀ p ∈ paramSquare, sideDist p ≤ η → ∀ a ∈ Icc (0 : ℝ) 1, ∀ v,
      m * ‖v‖ ≤ ‖M p a v‖ := by
    intro p hp hd a ha v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hmem : (p, a, ‖v‖⁻¹ • v) ∈ K :=
      ⟨⟨hp, hd⟩, ha, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
    have := isMinOn_iff.1 hmin _ hmem
    simp only [map_smul, norm_smul, norm_inv, norm_norm] at this
    rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hv), mul_comm] at this
  exact ⟨η, m, hη, hm, hbound⟩

end IsSquareDiffeo

/-- The cut-off is `1` near the boundary and `0` far from it, and its gradient times the
displacement of a map fixing the boundary is small. -/
theorem exists_collarCut {σ : ℝ × ℝ → ℝ × ℝ} (hσ : Differentiable ℝ σ)
    (hfix : EqOn σ id (paramSquare \ interior paramSquare)) {B C ε δ η : ℝ}
    (hB : ∀ p ∈ paramSquare, ‖fderiv ℝ (fun q => q - σ q) p‖ ≤ B)
    (hC : ∀ z, |deriv Real.smoothTransition z| ≤ C) (hB0 : 0 ≤ B) (hε : 0 < ε) (hδ : 0 < δ)
    (hεη : ε * Real.exp (1 / δ) = η) :
    ∃ c : ℝ × ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ p, c p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, sideDist p ≤ ε → c p = 1) ∧ (∀ p, η < sideDist p → c =ᶠ[𝓝 p] fun _ => 0) ∧
      ∀ p ∈ paramSquare, ∀ v, |fderiv ℝ c p v| * ‖p - σ p‖ ≤ 4 * (δ * C * B) * ‖v‖ := by
  let e : ℝ → ℝ := logCut ε δ
  have hec : ContDiff ℝ ∞ e := contDiff_logCut hε hδ
  let c : ℝ × ℝ → ℝ := fun p => 1 - (1 - e p.1) * (1 - e (1 - p.1)) * (1 - e p.2) *
    (1 - e (1 - p.2))
  have hcc : ContDiff ℝ ∞ c :=
    contDiff_const.sub ((((contDiff_const.sub (hec.comp contDiff_fst)).mul
      (contDiff_const.sub (hec.comp (contDiff_const.sub contDiff_fst)))).mul
      (contDiff_const.sub (hec.comp contDiff_snd))).mul
      (contDiff_const.sub (hec.comp (contDiff_const.sub contDiff_snd))))
  have hem : ∀ t, 0 ≤ 1 - e t ∧ 1 - e t ≤ 1 := fun t =>
    ⟨sub_nonneg.2 (logCut_mem t).2, sub_le_self _ (logCut_mem t).1⟩
  have hcm : ∀ p, c p ∈ Icc (0 : ℝ) 1 := fun p => by
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg (hem p.1).1 (hem (1 - p.1)).1) (hem p.2).1)
      (hem (1 - p.2)).1
    have h2 :=
      mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hem p.1).2 (hem (1 - p.1)).1 (hem (1 - p.1)).2)
      (hem p.2).1 (hem p.2).2) (hem (1 - p.2)).1 (hem (1 - p.2)).2
    exact ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hc1 : ∀ p, sideDist p ≤ ε → c p = 1 := fun p hp => by
    simp only [sideDist, min_le_iff] at hp
    rcases hp with (hp | hp) | hp | hp <;> simp [c, e, logCut_of_le hε hδ hp]
  have hc0 : ∀ p, η < sideDist p → c =ᶠ[𝓝 p] fun _ => 0 := fun p hp => by
    filter_upwards [(isOpen_lt continuous_const continuous_sideDist).mem_nhds hp] with q hq
    simp only [sideDist, lt_min_iff] at hq
    have he := hεη
    simp [c, e, logCut_of_ge hε hδ (he.trans_le hq.1.1.le),
      logCut_of_ge hε hδ (he.trans_le hq.1.2.le), logCut_of_ge hε hδ (he.trans_le hq.2.1.le),
      logCut_of_ge hε hδ (he.trans_le hq.2.2.le)]
  have hdist : ∀ p ∈ paramSquare, ∀ q ∈ paramSquare \ interior paramSquare,
      ‖p - σ p‖ ≤ B * ‖p - q‖ := fun p hp q hq => by
    have := convex_paramSquare.norm_image_sub_le_of_norm_fderiv_le
      (f := fun q => q - σ q) (fun x _ => (differentiableAt_id.sub
        (hσ x))) hB hq.1 hp
    simpa [hfix hq] using this
  have hgrad : ∀ p ∈ paramSquare, ∀ v, |fderiv ℝ c p v| * ‖p - σ p‖ ≤ 4 * (δ * C * B) * ‖v‖ := by
    intro p hp v
    obtain ⟨hx, hy⟩ := mem_paramSquare.1 hp
    have hpr : ∀ π : (ℝ × ℝ) →L[ℝ] ℝ, (∀ w : ℝ × ℝ, |π w| ≤ ‖w‖) → ∀ α : ℝ, ∀ q : ℝ × ℝ,
        q ∈ paramSquare \ interior paramSquare → 0 ≤ α + π p → ‖p - q‖ ≤ α + π p →
          |fderiv ℝ (fun w => 1 - e (α + π w)) p v| * ‖p - σ p‖ ≤ δ * C * B * ‖v‖ := by
      intro π hπ α q hq h0 hpq
      have hd : HasFDerivAt (fun w => 1 - e (α + π w)) (-(deriv e (α + π p) • π)) p :=
        ((hec.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
          (π.hasFDerivAt.const_add α)).const_sub 1
      rw [hd.fderiv]
      simp only [neg_apply, smul_apply, smul_eq_mul, abs_neg, abs_mul]
      calc |deriv e (α + π p)| * |π v| * ‖p - σ p‖
          ≤ |deriv e (α + π p)| * ‖v‖ * (B * (α + π p)) := by
            gcongr
            · exact hπ v
            · exact (hdist p hp q hq).trans (mul_le_mul_of_nonneg_left hpq hB0)
        _ = (α + π p) * |deriv e (α + π p)| * (B * ‖v‖) := by ring
        _ ≤ δ * C * (B * ‖v‖) :=
            mul_le_mul_of_nonneg_right (abs_mul_deriv_logCut_le hC hε hδ h0) (by positivity)
        _ = δ * C * B * ‖v‖ := by ring
    have h1 := hpr (.fst ℝ ℝ ℝ) (fun w => norm_fst_le w) 0 (0, p.2)
      ⟨mem_paramSquare.2 ⟨by simp, hy⟩, by simp [interior_paramSquare]⟩ (by simpa using hx.1)
      (by simp [Prod.norm_def, abs_of_nonneg hx.1, hx.1])
    have h2 := hpr (-.fst ℝ ℝ ℝ) (fun w => by simpa using norm_fst_le w) 1 (1, p.2)
      ⟨mem_paramSquare.2 ⟨by simp, hy⟩, by simp [interior_paramSquare]⟩ (by simp; linarith [hx.2])
      (by refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;> simp <;> linarith [hx.1, hx.2])
    have h3 := hpr (.snd ℝ ℝ ℝ) (fun w => norm_snd_le w) 0 (p.1, 0)
      ⟨mem_paramSquare.2 ⟨hx, by simp⟩, by simp [interior_paramSquare]⟩ (by simpa using hy.1)
      (by simp [Prod.norm_def, abs_of_nonneg hy.1, hy.1])
    have h4 := hpr (-.snd ℝ ℝ ℝ) (fun w => by simpa using norm_snd_le w) 1 (p.1, 1)
      ⟨mem_paramSquare.2 ⟨hx, by simp⟩, by simp [interior_paramSquare]⟩ (by simp; linarith [hy.2])
      (by refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;> simp <;> linarith [hy.1, hy.2])
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_add,
      neg_apply, ← sub_eq_add_neg] at h1 h2 h3 h4
    set a₁ := fun w : ℝ × ℝ => 1 - e w.1
    set a₂ := fun w : ℝ × ℝ => 1 - e (1 - w.1)
    set a₃ := fun w : ℝ × ℝ => 1 - e w.2
    set a₄ := fun w : ℝ × ℝ => 1 - e (1 - w.2)
    have d1 : HasFDerivAt a₁ (fderiv ℝ a₁ p) p :=
      ((contDiff_const.sub (hec.comp contDiff_fst)).differentiable (by simp) p).hasFDerivAt
    have d2 : HasFDerivAt a₂ (fderiv ℝ a₂ p) p :=
      ((contDiff_const.sub (hec.comp (contDiff_const.sub contDiff_fst))).differentiable
        (by simp) p).hasFDerivAt
    have d3 : HasFDerivAt a₃ (fderiv ℝ a₃ p) p :=
      ((contDiff_const.sub (hec.comp contDiff_snd)).differentiable (by simp) p).hasFDerivAt
    have d4 : HasFDerivAt a₄ (fderiv ℝ a₄ p) p :=
      ((contDiff_const.sub (hec.comp (contDiff_const.sub contDiff_snd))).differentiable
        (by simp) p).hasFDerivAt
    have hc' : c = fun w => 1 - a₁ w * a₂ w * a₃ w * a₄ w := rfl
    rw [hc', ((((d1.fun_mul d2).fun_mul d3).fun_mul d4).const_sub 1).fderiv]
    simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, abs_neg]
    have b1 := hem p.1
    have b2 := hem (1 - p.1)
    have b3 := hem p.2
    have b4 := hem (1 - p.2)
    have hA : ∀ {u w : ℝ}, 0 ≤ u → u ≤ 1 → |u * w| ≤ |w| := fun {u w} h0 h1 => by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg w) h1
    have tri : |a₁ p * a₂ p * a₃ p * fderiv ℝ a₄ p v + a₄ p * (a₁ p * a₂ p * fderiv ℝ a₃ p v +
        a₃ p * (a₁ p * fderiv ℝ a₂ p v + a₂ p * fderiv ℝ a₁ p v))| ≤
        |fderiv ℝ a₄ p v| + (|fderiv ℝ a₃ p v| + (|fderiv ℝ a₂ p v| + |fderiv ℝ a₁ p v|)) := by
      refine (abs_add_le _ _).trans (add_le_add (hA (mul_nonneg (mul_nonneg b1.1 b2.1) b3.1) ?_)
        ((hA b4.1 b4.2).trans
        ((abs_add_le _ _).trans (add_le_add (hA (mul_nonneg b1.1 b2.1) ?_) ((hA b3.1 b3.2).trans
          ((abs_add_le _ _).trans (add_le_add (hA b1.1 b1.2) (hA b2.1 b2.2))))))))
      · exact mul_le_one₀ (mul_le_one₀ b1.2 b2.1 b2.2) b3.1 b3.2
      · exact mul_le_one₀ b1.2 b2.1 b2.2
    refine (mul_le_mul_of_nonneg_right tri (norm_nonneg _)).trans ?_
    nlinarith [h1, h2, h3, h4]
  exact ⟨c, hcc, hcm, hc1, hc0, hgrad⟩

namespace IsSquareDiffeo

variable {σ : ℝ × ℝ → ℝ × ℝ} (h : IsSquareDiffeo P σ)

include h

/-- A change of parameter fixing the boundary is isotopic to one fixing a collar. -/
theorem exists_fixing_collar (hfix : EqOn σ id (paramSquare \ interior paramSquare)) :
    ∃ τ ε, 0 < ε ∧ IsSquareIsotopic P σ τ ∧ IsSquareDiffeo P τ ∧
      ∀ p ∈ paramSquare, sideDist p ≤ ε → τ p = p := by
  obtain ⟨η, m, hη, hm, hbound⟩ := h.exists_lower_bound hfix
  obtain ⟨C, -, hC⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun p => fderiv ℝ (fun q => q - σ q) p)
    ((contDiff_id.sub h.smooth).continuous_fderiv (by simp)).continuousOn
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0 : ℝ × ℝ) (paramSquareCorners_subset (.inl rfl)))
  set δ := m / (8 * C * B + 1) with hδdef
  have hδ : 0 < δ := by positivity
  set ε := η / Real.exp (1 / δ) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨c, hcc, hcm, hc1, hc0, hgrad⟩ := exists_collarCut (h.smooth.differentiable (by simp))
    hfix (fun p hp => hB p hp) hC hB0 hε hδ
    (show ε * Real.exp (1 / δ) = η from div_mul_cancel₀ _ (Real.exp_ne_zero _))
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun s p => σ p + (Real.smoothTransition s * c p) • (p - σ p)
  have hfc : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => f q.1 q.2 :=
    (h.smooth.comp contDiff_snd).add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hcc.comp contDiff_snd)).smul (contDiff_snd.sub (h.smooth.comp contDiff_snd)))
  have hS : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hcoef : ∀ s p, Real.smoothTransition s * c p ∈ Icc (0 : ℝ) 1 := fun s p =>
    ⟨mul_nonneg (hS s).1 (hcm p).1, mul_le_one₀ (hS s).2 (hcm p).1 (hcm p).2⟩
  have hfd : ∀ s p, HasFDerivAt (f s) (fderiv ℝ σ p + ((Real.smoothTransition s * c p) •
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) - fderiv ℝ σ p) +
      (Real.smoothTransition s • fderiv ℝ c p).smulRight (p - σ p))) p := fun s p =>
    ((h.smooth.differentiable (by simp) p).hasFDerivAt).add
      (((hcc.differentiable (by simp) p).hasFDerivAt.const_mul _).smul
        ((hasFDerivAt_id p).sub (h.smooth.differentiable (by simp) p).hasFDerivAt))
  have hinj : ∀ s, ∀ p ∈ paramSquare, Injective (fderiv ℝ (f s) p) := by
    intro s p hp
    rcases lt_or_ge η (sideDist p) with hfar | hnear
    · have he : f s =ᶠ[𝓝 p] σ := by
        filter_upwards [hc0 p hfar] with q hq
        simp [f, hq]
      rw [he.fderiv_eq]
      exact h.injective_fderiv p hp
    rw [(hfd s p).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have he : ((1 - Real.smoothTransition s * c p) • fderiv ℝ σ p +
        (Real.smoothTransition s * c p) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) v =
        -((Real.smoothTransition s * fderiv ℝ c p v) • (p - σ p)) := by
      rw [← add_eq_zero_iff_eq_neg, ← hv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        sub_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      module
    have h1 := hbound p hp hnear _ (hcoef s p) v
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS s).1] at h1
    have h2 : Real.smoothTransition s * |fderiv ℝ c p v| * ‖p - σ p‖ ≤ 4 * (δ * C * B) * ‖v‖ := by
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) (hS s).2).trans (hgrad p hp v)
    have h3 : 4 * (δ * C * B) < m := by
      rw [hδdef, show 4 * (m / (8 * C * B + 1) * C * B) = m * (4 * C * B) / (8 * C * B + 1) by ring,
        div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hC0 hB0]
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
  have hmaps : ∀ s, MapsTo (f s) paramSquare paramSquare := fun s p hp => by
    have := convex_paramSquare (h.bijOn.mapsTo hp) hp
      (sub_nonneg.2 (hcoef s p).2) (hcoef s p).1 (sub_add_cancel _ _)
    convert this using 1
    simp only [f]
    module
  have hfixf : ∀ s, EqOn (f s) id (paramSquare \ interior paramSquare) := fun s p hp => by
    simp [f, hfix hp]
  have hbij := bijOn_of_family hfc hinj hmaps hfixf (s₀ := 0) (by
    intro p hp q hq e
    exact h.bijOn.injOn hp hq (by simpa [f, Real.smoothTransition.zero] using e))
  have hside : ∀ p ∈ P, p ∈ paramSquare ∧ p ∉ interior paramSquare := fun p hp => by
    obtain ⟨h1, h2⟩ := h.mem_side p hp
    rw [mem_paramSquare, interior_paramSquare]
    rcases h2 with e | e <;> simp [e, h1.1.le, h1.2.le]
  have hd : ∀ s, IsSquareDiffeo P (f s) := fun s =>
    { smooth := hfc.comp (contDiff_const.prodMk contDiff_id)
      bijOn := hbij s
      injective_fderiv := hinj s
      fixed := fun p hp => by
        show σ p + _ = p
        rw [h.fixed hp]
        simp
      mem_side := h.mem_side
      axis := fun p hp => by
        obtain ⟨d, hd, e⟩ := h.axis p hp
        obtain ⟨hpm, hpi⟩ := hside p hp
        have hz : c =ᶠ[𝓝 p] fun _ => 1 := by
          filter_upwards [(isOpen_lt continuous_sideDist continuous_const).mem_nhds
            (((sideDist_eq_zero_iff hpm).2 hpi).trans_lt hε)] with q hq
          exact hc1 q (le_of_lt hq)
        refine ⟨(1 - Real.smoothTransition s) * d + Real.smoothTransition s, ?_, ?_⟩
        · rcases (hS s).2.eq_or_lt with es | es
          · rw [es]; norm_num
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 es) hd) (hS s).1
        · rw [(hfd s p).fderiv, hz.fderiv_eq, hz.eq_of_nhds]
          simp [e]
          ring }
  refine ⟨f 1, ε, hε, ?_, hd 1, fun p hp hle => ?_⟩
  · have h0 : f 0 = σ := funext fun p => by simp [f, Real.smoothTransition.zero]
    exact h0 ▸ IsSquareIsotopic.of_family hfc hd
  · simp [f, Real.smoothTransition.one, hc1 p hle]

end IsSquareDiffeo

end Canon

end
