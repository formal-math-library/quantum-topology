/-
Spreading the surface out of the holes.
-/
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.RogerYang.Transfer.Holes
import Canon.Lemmas.Skein.TangleStack
import Canon.Skein.RogerYang.Link
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Families of diffeomorphisms carried to the charts of the holes

A family of diffeomorphisms of the plane supported in the disc of radius `4` and fixing the origin
gives, through the charts of the holes scaled by the radii, a family of diffeomorphisms of the
surface which fixes the punctures.  It moves generalized framed links by isotopies.

## Main definitions

* `Skein.RogerYang.Holes.spread Θ`: the family of maps of the surface.

## Main results

* `Skein.RogerYang.Holes.contMDiff_spread`, `spread_mem_iff`, `injective_mfderiv_spread`.
* `Skein.RogerYang.Holes.isLinkParam_spread`, `Skein.RogerYang.Holes.spread_isotopicB`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Metric

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar}

namespace Holes

variable (H : Holes V) {Θ Θ' : ℝ → ℂ → ℂ}

open Classical in
/-- The maps of the surface which read as `Θ t` in the scaled charts of the holes and as the
identity outside their domains. -/
def spread (Θ : ℝ → ℂ → ℂ) (t : ℝ) (x : Sbar) : Sbar :=
  if h : ∃ v, x ∈ (H.chart v).source then
    (H.chart h.choose).symm
      ((H.radius h.choose : ℂ) * Θ t (H.chart h.choose x / (H.radius h.choose : ℂ)))
  else x

/-- The reading of `Holes.spread` in a chart. -/
theorem spread_of_mem {v : V} {x : Sbar} (hx : x ∈ (H.chart v).source) (t : ℝ) :
    H.spread Θ t x =
      (H.chart v).symm ((H.radius v : ℂ) * Θ t (H.chart v x / (H.radius v : ℂ))) := by
  have h : ∃ w, x ∈ (H.chart w).source := ⟨v, hx⟩
  have e : h.choose = v :=
    not_not.1 fun hne => disjoint_left.1 (H.disjoint hne) h.choose_spec hx
  rw [spread, dif_pos h, e]

theorem spread_of_notMem {x : Sbar} (hx : ∀ v, x ∉ (H.chart v).source) (t : ℝ) :
    H.spread Θ t x = x :=
  dif_neg fun ⟨v, hv⟩ => hx v hv

variable (hΘ : IsSupportedFamily (ball 0 4) Θ)
include hΘ

theorem scale_mem_target {v : V} {x : Sbar} (hx : x ∈ (H.chart v).source) (t : ℝ) :
    (H.radius v : ℂ) * Θ t (H.chart v x / (H.radius v : ℂ)) ∈ (H.chart v).target := by
  have hr : (H.radius v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (H.radius_pos v).ne'
  by_cases hz : H.chart v x / (H.radius v : ℂ) ∈ ball (0 : ℂ) 4
  · refine H.closedBall_subset v ?_
    have h := hΘ.mapsTo t hz
    rw [mem_ball, dist_zero_right] at h
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (H.radius_pos v).le, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left h.le (H.radius_pos v).le
  · rw [hΘ.eq_of_notMem t hz, mul_div_cancel₀ _ hr]
    exact (H.chart v).map_source hx

theorem spread_mem_source {v : V} {x : Sbar} (hx : x ∈ (H.chart v).source) (t : ℝ) :
    H.spread Θ t x ∈ (H.chart v).source ∧
      H.chart v (H.spread Θ t x) = (H.radius v : ℂ) * Θ t (H.chart v x / (H.radius v : ℂ)) := by
  rw [H.spread_of_mem hx]
  exact ⟨(H.chart v).map_target (H.scale_mem_target hΘ hx t),
    (H.chart v).right_inv (H.scale_mem_target hΘ hx t)⟩

/-- The family of a left inverse is a left inverse. -/
theorem spread_spread (h : ∀ t z, Θ' t (Θ t z) = z) (t : ℝ) (x : Sbar) :
    H.spread Θ' t (H.spread Θ t x) = x := by
  by_cases hx : ∃ v, x ∈ (H.chart v).source
  · obtain ⟨v, hv⟩ := hx
    obtain ⟨h1, h2⟩ := H.spread_mem_source hΘ hv t
    have hr : (H.radius v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (H.radius_pos v).ne'
    rw [H.spread_of_mem h1, h2, mul_div_cancel_left₀ _ hr, h, mul_div_cancel₀ _ hr,
      (H.chart v).left_inv hv]
  · rw [not_exists] at hx
    rw [H.spread_of_notMem hx, H.spread_of_notMem hx]

theorem spread_zero (x : Sbar) : H.spread Θ 0 x = x := by
  by_cases hx : ∃ v, x ∈ (H.chart v).source
  · obtain ⟨v, hv⟩ := hx
    rw [H.spread_of_mem hv, hΘ.2.1,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (H.radius_pos v).ne'), (H.chart v).left_inv hv]
  · exact H.spread_of_notMem (not_exists.1 hx) 0

omit hΘ in
/-- The punctures are fixed when the origin is. -/
theorem spread_of_mem_set (h0 : ∀ t, Θ t 0 = 0) {x : Sbar} (hx : x ∈ V) (t : ℝ) :
    H.spread Θ t x = x := by
  have hs := (H.isEndChart ⟨x, hx⟩).mem_source
  rw [H.spread_of_mem hs, (H.isEndChart ⟨x, hx⟩).map_self, zero_div, h0, mul_zero,
    ← (H.isEndChart ⟨x, hx⟩).map_self, (H.chart ⟨x, hx⟩).left_inv hs]

theorem injective_spread (t : ℝ) : Injective (H.spread Θ t) := by
  obtain ⟨Θ', -, h⟩ := hΘ.exists_inverse
  exact LeftInverse.injective (g := H.spread Θ' t) (H.spread_spread hΘ (fun t z => (h t z).1) t)

/-- Only the punctures go to punctures. -/
theorem spread_mem_iff (h0 : ∀ t, Θ t 0 = 0) (t : ℝ) (x : Sbar) :
    H.spread Θ t x ∈ V ↔ x ∈ V := by
  refine ⟨fun hx => ?_, fun hx => by rwa [H.spread_of_mem_set h0 hx]⟩
  have e := H.injective_spread hΘ t (H.spread_of_mem_set h0 hx t)
  rwa [e] at hx

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The family is smooth in the time and the point. -/
theorem contMDiff_spread :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × Sbar => H.spread Θ q.1 q.2 := by
  rintro ⟨t, x⟩
  by_cases hx : ∃ v, x ∈ (H.chart v).source
  · obtain ⟨v, hv⟩ := hx
    set χ := H.chart v
    set r : ℂ := (H.radius v : ℂ)
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × Sbar => χ q.2) (t, x) :=
      ((H.isEndChart v).contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hv)).comp (t, x)
        contMDiffAt_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => r * Θ q.1 (q.2 / r) :=
      contDiff_const.mul (hΘ.1.comp (contDiff_fst.prodMk (contDiff_snd.div_const r)))
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × Sbar => r * Θ q.1 (χ q.2 / r)) (t, x) :=
      h2.contMDiff.contMDiffAt.comp (t, x) (contMDiffAt_fst.prodMk_space h1)
    refine (((H.isEndChart v).contMDiffOn_symm.contMDiffAt (χ.open_target.mem_nhds
      (H.scale_mem_target hΘ hv t))).comp (t, x) h3).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (χ.open_source.mem_nhds hv)] with q hq
    exact H.spread_of_mem hq q.1
  · obtain ⟨-, -, -, C, hC, hCsub, hid⟩ := id hΘ
    have : Finite V := H.finite.to_subtype
    have hsub : ∀ v : V, (fun z => (H.radius v : ℂ) * z) '' C ⊆ (H.chart v).target := fun v => by
      rintro _ ⟨z, hz, rfl⟩
      refine H.closedBall_subset v ?_
      have hz4 := hCsub hz
      rw [mem_ball, dist_zero_right] at hz4
      rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (H.radius_pos v).le, mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left hz4.le (H.radius_pos v).le
    let K : Set Sbar := ⋃ v, (H.chart v).symm '' ((fun z => (H.radius v : ℂ) * z) '' C)
    have hK : IsClosed K := isClosed_iUnion_of_finite fun v =>
      ((hC.image (by fun_prop)).image_of_continuousOn
        ((H.chart v).continuousOn_symm.mono (hsub v))).isClosed
    have hxK : x ∉ K := fun h => by
      obtain ⟨v, z, hz, rfl⟩ := mem_iUnion.1 h
      exact hx ⟨v, (H.chart v).map_target (hsub v hz)⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (hK.isOpen_compl.mem_nhds hxK)] with q hq
    by_cases hq' : ∃ v, q.2 ∈ (H.chart v).source
    · obtain ⟨v, hv⟩ := hq'
      have hr : (H.radius v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (H.radius_pos v).ne'
      rw [H.spread_of_mem hv, hid _ _ fun hz => hq (mem_iUnion.2 ⟨v,
        H.chart v q.2, ⟨_, hz, mul_div_cancel₀ _ hr⟩, (H.chart v).left_inv hv⟩),
        mul_div_cancel₀ _ hr, (H.chart v).left_inv hv]
    · exact H.spread_of_notMem (not_exists.1 hq') q.1

omit [IsManifold (𝓡 2) ∞ Sbar] in
theorem contMDiff_spread_at (t : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (H.spread Θ t) :=
  (H.contMDiff_spread hΘ).comp (contMDiff_const.prodMk contMDiff_id)

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- Every stage has injective differential. -/
theorem injective_mfderiv_spread (t : ℝ) (x : Sbar) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (H.spread Θ t) x) := by
  obtain ⟨Θ', hΘ', h⟩ := hΘ.exists_inverse
  have hcomp := mfderiv_comp x
    ((H.contMDiff_spread_at hΘ' t).mdifferentiable (by simp) (H.spread Θ t x))
    ((H.contMDiff_spread_at hΘ t).mdifferentiable (by simp) x)
  rw [show H.spread Θ' t ∘ H.spread Θ t = id from
    funext (H.spread_spread hΘ (fun t z => (h t z).1) t), mfderiv_id] at hcomp
  refine LeftInverse.injective
    (g := mfderiv (𝓡 2) (𝓡 2) (H.spread Θ' t) (H.spread Θ t x)) fun w => ?_
  exact (congrArg (fun f => f w) hcomp).symm

/-- The family carries links to links. -/
theorem isLinkParam_spread (h0 : ∀ t, Θ t 0 = 0) {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) (t : ℝ) :
    IsLinkParam V (fun i => Prod.map (H.spread Θ t) id ∘ c i)
      (fun j => Prod.map (H.spread Θ t) id ∘ a j) := by
  set g := H.spread Θ t
  obtain ⟨hc, hcV, hsm, hinj, hemb, hmem, hvert, hmono, hdisj⟩ := h
  have hg : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map g (id : ℝ → ℝ)) :=
    (H.contMDiff_spread_at hΘ t).prodMap contMDiff_id
  have hgi : Injective (Prod.map g (id : ℝ → ℝ)) :=
    (H.injective_spread hΘ t).prodMap injective_id
  have hgd : ∀ y, Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map g (id : ℝ → ℝ)) y) :=
    fun y => by
    rw [mfderiv_prodMap ((H.contMDiff_spread_at hΘ t).mdifferentiable (by simp) y.1)
      mdifferentiableAt_id, mfderiv_id]
    exact (H.injective_mfderiv_spread hΘ t y.1).prodMap injective_id
  refine ⟨hc.comp_of_injOn hg hgi.injOn (fun y _ => hgd y)
      fun y _ => BoundarylessManifold.isInteriorPoint, ?_,
    fun j => hg.comp_contMDiffOn (hsm j), fun j p hp => ?_,
    fun j j' p hp p' hp' e => hemb j j' p hp p' hp' (hgi e),
    fun j p hp => (H.spread_mem_iff hΘ h0 t _).trans (hmem j p hp),
    fun j s hs r hr => congrArg g (hvert j s hs r hr), hmono, ?_⟩
  · rw [TangleStack.bandSet_comp]
    rintro _ ⟨y, hy, rfl⟩ hyV
    exact hcV y hy ((H.spread_mem_iff hΘ h0 t _).1 hyV)
  · rw [mfderiv_comp_mfderivWithin p (hg.mdifferentiable (by simp) _)
      ((hsm j p hp).mdifferentiableWithinAt (by simp))
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (hgd _).comp (hinj j p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff hgi).2 hdisj

/-- The family moves a link by an isotopy. -/
theorem spread_isotopicB (h0 : ∀ t, Θ t 0 = 0) {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) {L L' : Link V}
    (hL : L.1 = bandSystemSet c a) (hL' : L'.1 = Prod.map (H.spread Θ 1) id '' bandSystemSet c a) :
    L.IsotopicB L' := by
  have hG : ∀ {f : ℝ × ℝ → Sbar × ℝ} {S : Set (ℝ × ℝ)},
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f S →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ × ℝ => Prod.map (H.spread Θ p.1) id (f p.2)) (univ ×ˢ S) := by
    intro f S hf
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ × ℝ => f p.2) (univ ×ˢ S) :=
      hf.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
    exact ((H.contMDiff_spread hΘ).comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk (contMDiff_fst.comp_contMDiffOn h2))).prodMk
      (contMDiff_snd.comp_contMDiffOn h2)
  refine ⟨n, m, fun u i => Prod.map (H.spread Θ u) id ∘ c i,
    fun u j => Prod.map (H.spread Θ u) id ∘ a j,
    ⟨fun i => contMDiffOn_univ.1 (by simpa using hG (h.1.1 i).contMDiffOn (S := univ)),
      fun j => hG (h.2.2.1 j)⟩, fun u _ => H.isLinkParam_spread hΘ h0 h u, ?_, ?_⟩
  · rw [TangleStack.bandSystemSet_comp, hL,
      show Prod.map (H.spread Θ 0) (id : ℝ → ℝ) = id from
        funext fun y => Prod.ext (H.spread_zero hΘ y.1) rfl, image_id]
  · rw [TangleStack.bandSystemSet_comp, hL']

end Holes

end Skein.RogerYang
