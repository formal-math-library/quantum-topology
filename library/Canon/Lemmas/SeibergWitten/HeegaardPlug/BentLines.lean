/-
The changes of the lines near all circles together.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AnnulusArea

/-!
# The bent lines

The changes near the circles are put together to a change of all lines below the surface.

## Main definitions

* `SeibergWitten.HeegaardPlug.LowerSide.spread`: the change of all lines.

## Main results

* `SeibergWitten.HeegaardPlug.LowerSide.exists_spread`: the change is a chart.
* `SeibergWitten.HeegaardPlug.LowerSide.det_mfderiv_spread`: it preserves the orientation.
* `SeibergWitten.HeegaardPlug.LowerSide.exists_potential`: functions near the circles extend.
-/

open Complex Filter HeegaardFloer Manifold Metric Module Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The determinant of a linear map of the plane times the identity of the line. -/
theorem det_comp_fst_prod_snd (P : ℂ →L[ℝ] ℂ) :
    ((P ∘L .fst ℝ ℂ ℝ).prod (.snd ℝ ℂ ℝ)).det = P.det := by
  have h := LinearMap.det_prodMap (P : ℂ →ₗ[ℝ] ℂ) (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  rw [LinearMap.det_id, mul_one] at h
  exact h

/-- The annulus contains the unit circle. -/
theorem sphere_subset_circleDomain : sphere 0 1 ⊆ circleDomain := fun ζ hζ => by
  have h : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
  exact ⟨by rintro rfl; simp at h, by simp [h]⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {time : M → ℝ} {line : OpenPartialHomeomorph (S × ℝ) M} {a b : Fin g → Circle → S}

namespace LowerSide

variable (L : LowerSide time line a) {e e' : Fin g → ℂ × ℝ → ℂ × ℝ}

/-- The circles are in the annuli. -/
theorem range_subset (i : Fin g) : range (a i) ⊆ (L.annulus i).target := by
  rw [← L.image_annulus i, image_subset_iff]
  exact fun ζ hζ => (L.annulus i).map_source
    ((L.annulus_source i).symm ▸ sphere_subset_circleDomain hζ)

/-- The points of the annulus that are on a lower circle. -/
theorem annulus_mem_range {i j : Fin g} {ζ : ℂ} (hζ : ζ ∈ circleDomain) :
    L.annulus i ζ ∈ range (a j) ↔ i = j ∧ Real.log ‖ζ‖ = 0 := by
  have hs : ∀ i, ζ ∈ (L.annulus i).source := fun i => (L.annulus_source i).symm ▸ hζ
  constructor
  · rw [← L.image_annulus j]
    rintro ⟨ξ, hξ, h⟩
    have h1 : ξ ∈ (L.annulus j).source := (L.annulus_source j).symm ▸ sphere_subset_circleDomain hξ
    have h2 : i = j := by
      by_contra h3
      exact disjoint_left.1 (L.disjoint_annulus h3) ((L.annulus i).map_source (hs i))
        (h ▸ (L.annulus j).map_source h1)
    subst h2
    refine ⟨rfl, ?_⟩
    rw [← (L.annulus i).injOn h1 (hs i) h, mem_sphere_zero_iff_norm.1 hξ, Real.log_one]
  · rintro ⟨rfl, h⟩
    rw [← L.image_annulus i]
    exact ⟨ζ, mem_sphere_zero_iff_norm.2 (Real.eq_one_of_pos_of_log_eq_zero
      (norm_pos_iff.2 hζ.1) h), rfl⟩

variable (hs : line.source = pageDomain a b ∅ (-1) 4)

include hs in
/-- The line of a point near a circle. -/
theorem annulus_mem_source {i : Fin g} {ζ : ℂ} (hζ : ζ ∈ circleDomain) {t : ℝ} (ht : 1 / 2 < t)
    (ht' : t < 2) : (L.annulus i ζ, t) ∈ line.source ↔ (ζ, t) ∈ bandDomain := by
  rw [hs]
  constructor
  · rintro ⟨-, -, h, -⟩
    exact ⟨hζ, ht, fun h1 h2 => h h1 i ((L.annulus_mem_range hζ).2 ⟨rfl, h2⟩)⟩
  · rintro ⟨-, -, h⟩
    exact ⟨notMem_empty _, ⟨by linarith, by linarith⟩, fun h1 j h2 =>
      h h1 ((L.annulus_mem_range hζ).1 h2).2, fun h1 => absurd h1 (not_le.2 ht')⟩

include hs in
/-- The coordinates of a point on a line near a circle. -/
theorem mem_bandDomain {i : Fin g} {q : S × ℝ} (hq : q ∈ line.source) (ht : 1 / 2 < q.2)
    (hi : q.1 ∈ (L.annulus i).target) : ((L.annulus i).symm q.1, q.2) ∈ bandDomain := by
  have h1 : (L.annulus i).symm q.1 ∈ circleDomain :=
    L.annulus_source i ▸ (L.annulus i).map_target hi
  refine ⟨h1, ht, fun h2 h3 => ?_⟩
  rw [hs] at hq
  refine hq.2.2.1 h2 i ?_
  rw [← (L.annulus i).right_inv hi]
  exact (L.annulus_mem_range h1).2 ⟨rfl, h3⟩

open Classical in
/-- The changes near the circles together. -/
def spread (e : Fin g → ℂ × ℝ → ℂ × ℝ) (q : S × ℝ) : S × ℝ :=
  if h : ∃ i, q.1 ∈ (L.annulus i).target then
    (L.annulus h.choose (e h.choose ((L.annulus h.choose).symm q.1, q.2)).1, q.2)
  else q

/-- Away from the circles nothing is changed. -/
theorem spread_of_notMem {q : S × ℝ} (h : ∀ i, q.1 ∉ (L.annulus i).target) : L.spread e q = q :=
  dif_neg (not_exists.2 h)

/-- The time is not changed. -/
theorem spread_snd (q : S × ℝ) : (L.spread e q).2 = q.2 := by
  unfold spread
  split_ifs <;> rfl

/-- The change near a circle in coordinates. -/
theorem spread_of_mem {i : Fin g} {q : S × ℝ} (hq : q.1 ∈ (L.annulus i).target) :
    L.spread e q = (L.annulus i (e i ((L.annulus i).symm q.1, q.2)).1, q.2) := by
  have h : ∃ i', q.1 ∈ (L.annulus i').target := ⟨i, hq⟩
  have h1 : h.choose = i := by
    by_contra h2
    exact disjoint_left.1 (L.disjoint_annulus h2) h.choose_spec hq
  rw [spread, dif_pos h, h1]

include hs in
/-- Away from the circles nothing is changed. -/
theorem spread_eq_self (he : ∀ i, IsShift (e i)) {q : S × ℝ} (hq : q ∈ line.source)
    (ht : 1 / 2 < q.2) (h : (∀ i, ∀ ζ ∈ circleDomain, |Real.log ‖ζ‖| < 1 / 16 →
      L.annulus i ζ ≠ q.1) ∨ 9 / 8 ≤ q.2) : L.spread e q = q := by
  by_cases h1 : ∃ i, q.1 ∈ (L.annulus i).target
  · obtain ⟨i, hi⟩ := h1
    have h2 := L.mem_bandDomain hs hq ht hi
    rw [L.spread_of_mem hi, (he i).eq_self _ h2, (L.annulus i).right_inv hi]
    refine h.imp (fun h3 => ?_) id
    by_contra! h4
    exact h3 i _ h2.1 h4 ((L.annulus i).right_inv hi)
  · exact L.spread_of_notMem (not_exists.1 h1)

include hs in
/-- The change maps the lines to themselves. -/
theorem mapsTo_spread (he : ∀ i, IsShift (e i)) :
    MapsTo (L.spread e) {q ∈ line.source | 1 / 2 < q.2} {q ∈ line.source | 1 / 2 < q.2} := by
  rintro q ⟨hq, ht⟩
  refine ⟨?_, by rwa [L.spread_snd]⟩
  by_cases h1 : 9 / 8 ≤ q.2
  · rwa [L.spread_eq_self hs he hq ht (Or.inr h1)]
  by_cases h2 : ∃ i, q.1 ∈ (L.annulus i).target
  · obtain ⟨i, hi⟩ := h2
    have h3 := (he i).mapsTo (L.mem_bandDomain hs hq ht hi)
    rw [L.spread_of_mem hi, L.annulus_mem_source hs h3.1 ht (by linarith)]
    have h4 := (he i).snd_eq _ (L.mem_bandDomain hs hq ht hi)
    have h5 : ((e i ((L.annulus i).symm q.1, q.2)).1, q.2) = e i ((L.annulus i).symm q.1, q.2) :=
      Prod.ext rfl h4.symm
    rwa [h5]
  · rwa [L.spread_of_notMem (not_exists.1 h2)]

include hs in
/-- Two inverse changes. -/
theorem spread_spread (he : ∀ i, IsShift (e i)) (h : ∀ i, ∀ q ∈ bandDomain, e' i (e i q) = q)
    {q : S × ℝ} (hq : q ∈ line.source) (ht : 1 / 2 < q.2) :
    L.spread e' (L.spread e q) = q := by
  by_cases h2 : ∃ i, q.1 ∈ (L.annulus i).target
  · obtain ⟨i, hi⟩ := h2
    have h3 := L.mem_bandDomain hs hq ht hi
    have h4 : (e i ((L.annulus i).symm q.1, q.2)).1 ∈ (L.annulus i).source :=
      (L.annulus_source i).symm ▸ ((he i).mapsTo h3).1
    rw [L.spread_of_mem hi, L.spread_of_mem ((L.annulus i).map_source h4)]
    simp only
    rw [(L.annulus i).left_inv h4]
    have h5 : ((e i ((L.annulus i).symm q.1, q.2)).1, q.2) = e i ((L.annulus i).symm q.1, q.2) :=
      Prod.ext rfl ((he i).snd_eq _ h3).symm
    rw [h5, h i _ h3, (L.annulus i).right_inv hi]
  · rw [L.spread_of_notMem (not_exists.1 h2), L.spread_of_notMem (not_exists.1 h2)]

/-- The closed annuli of the circles are closed in the surface. -/
theorem isClosed_iUnion_image_annulus [T2Space S] {r : ℝ} (hr : r < 1 / 4) :
    IsClosed (⋃ i, L.annulus i '' {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| ≤ r}) :=
  isClosed_iUnion_of_finite fun i => ((isCompact_annulus r).image_of_continuousOn
    ((L.annulus i).continuousOn.mono fun _ hζ =>
      (L.annulus_source i).symm ▸ ⟨hζ.1, hζ.2.trans_lt hr⟩)).isClosed

/-- Points off the annuli are off the closed annuli. -/
theorem notMem_iUnion_image_annulus {r : ℝ} (hr : r < 1 / 4) {p : S}
    (hp : ∀ i, p ∉ (L.annulus i).target) :
    p ∉ ⋃ i, L.annulus i '' {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| ≤ r} := fun h => by
  obtain ⟨i, ζ, hζ, rfl⟩ := mem_iUnion.1 h
  exact hp i ((L.annulus i).map_source ((L.annulus_source i).symm ▸ ⟨hζ.1, hζ.2.trans_lt hr⟩))

include hs in
/-- Near a point off the annuli nothing is changed. -/
theorem eventually_spread_eq_self [T2Space S] (he : ∀ i, IsShift (e i)) {q : S × ℝ}
    (hq : q ∈ line.source) (ht : 1 / 2 < q.2) (h : ∀ i, q.1 ∉ (L.annulus i).target) :
    L.spread e =ᶠ[𝓝 q] id := by
  have h5 := L.isClosed_iUnion_image_annulus (r := 1 / 16) (by norm_num)
  have h6 := L.notMem_iUnion_image_annulus (r := 1 / 16) (by norm_num) h
  filter_upwards [continuous_fst.continuousAt (h5.isOpen_compl.mem_nhds h6),
    line.open_source.mem_nhds hq, continuous_snd.continuousAt (lt_mem_nhds ht)] with q' h7 h8 h9
  exact L.spread_eq_self hs he h8 h9 (Or.inl fun i ζ hζ h10 h11 =>
    h7 (mem_iUnion.2 ⟨i, ζ, ⟨hζ.1, h10.le⟩, h11⟩))

include hs in
/-- The change is smooth. -/
theorem contMDiffOn_spread [T2Space S] (he : ∀ i, IsShift (e i)) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ (L.spread e)
      {q ∈ line.source | 1 / 2 < q.2} := by
  rintro q ⟨hq, ht⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases h2 : ∃ i, q.1 ∈ (L.annulus i).target
  · obtain ⟨i, hi⟩ := h2
    have h3 := L.mem_bandDomain hs hq ht hi
    have h4 : L.spread e =ᶠ[𝓝 q]
        fun q => (L.annulus i (e i ((L.annulus i).symm q.1, q.2)).1, q.2) := by
      filter_upwards [continuous_fst.continuousAt ((L.annulus i).open_target.mem_nhds hi)]
        with q' hq' using L.spread_of_mem hq'
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h4
    have h5 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞
        (fun q : S × ℝ => ((L.annulus i).symm q.1, q.2)) q :=
      (((L.isSmoothChart_annulus i).contMDiffOn_symm.contMDiffAt ((L.annulus i).open_target.mem_nhds
        hi)).comp q contMDiffAt_fst).prodMk_space contMDiffAt_snd
    have h6 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun q => (e i q).1)
        ((L.annulus i).symm q.1, q.2) :=
      (contDiffAt_fst.comp _ ((he i).contDiffOn.contDiffAt
        (isOpen_bandDomain.mem_nhds h3))).contMDiffAt
    have h7 : (e i ((L.annulus i).symm q.1, q.2)).1 ∈ (L.annulus i).source :=
      (L.annulus_source i).symm ▸ ((he i).mapsTo h3).1
    exact (((L.isSmoothChart_annulus i).contMDiffOn.contMDiffAt
      ((L.annulus i).open_source.mem_nhds h7)).comp q (h6.comp q h5)).prodMk contMDiffAt_snd
  · exact contMDiffAt_id.congr_of_eventuallyEq
      (L.eventually_spread_eq_self hs he hq ht (not_exists.1 h2))

include hs in
/-- **The bend of all lines.** -/
theorem exists_spread [T2Space S] (he : ∀ i, IsShift (e i)) (he' : ∀ i, IsShift (e' i))
    (h : ∀ i, ∀ q ∈ bandDomain, e' i (e i q) = q) (h' : ∀ i, ∀ q ∈ bandDomain, e i (e' i q) = q) :
    ∃ B : OpenPartialHomeomorph (S × ℝ) (S × ℝ),
      IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) B ∧
      B.source = {q ∈ line.source | 1 / 2 < q.2} ∧ B.target = {q ∈ line.source | 1 / 2 < q.2} ∧
      ⇑B = L.spread e ∧ ⇑B.symm = L.spread e' := by
  have ho : IsOpen {q ∈ line.source | 1 / 2 < q.2} :=
    line.open_source.inter (isOpen_lt continuous_const continuous_snd)
  exact ⟨{ toFun := L.spread e
           invFun := L.spread e'
           source := {q ∈ line.source | 1 / 2 < q.2}
           target := {q ∈ line.source | 1 / 2 < q.2}
           map_source' := fun q hq => L.mapsTo_spread hs he hq
           map_target' := fun q hq => L.mapsTo_spread hs he' hq
           left_inv' := fun q hq => L.spread_spread hs he h hq.1 hq.2
           right_inv' := fun q hq => L.spread_spread hs he' h' hq.1 hq.2
           open_source := ho
           open_target := ho
           continuousOn_toFun := (L.contMDiffOn_spread hs he).continuousOn
           continuousOn_invFun := (L.contMDiffOn_spread hs he').continuousOn },
    ⟨L.contMDiffOn_spread hs he, L.contMDiffOn_spread hs he'⟩, rfl, rfl, rfl, rfl⟩

include hs in
/-- The change preserves the orientation. -/
theorem det_mfderiv_spread [T2Space S] (he : ∀ i, IsShift (e i))
    (hd : ∀ i, ∀ q ∈ bandDomain, 0 < (fderiv ℝ (e i) q).det) {q : S × ℝ} (hq : q ∈ line.source)
    (ht : 1 / 2 < q.2) : 0 < (show ℂ × ℝ →L[ℝ] ℂ × ℝ from
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (L.spread e) q).det := by
  by_cases h2 : ∃ i, q.1 ∈ (L.annulus i).target
  · obtain ⟨i, hi⟩ := h2
    have h3 := L.mem_bandDomain hs hq ht hi
    set z : ℂ × ℝ := ((L.annulus i).symm q.1, q.2) with hz
    have hc := L.isSmoothChart_annulus i
    have hz1 : (e i z).1 ∈ (L.annulus i).source := (L.annulus_source i).symm ▸ ((he i).mapsTo h3).1
    have hz0 : z.1 ∈ (L.annulus i).source := (L.annulus_source i).symm ▸ h3.1
    let P : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (L.annulus i) (e i z).1
    let Q : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (L.annulus i).symm q.1
    have h5 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ)
        (fun q : S × ℝ => ((L.annulus i).symm q.1, q.2)) q
        ((Q ∘L .fst ℝ ℂ ℝ).prod (.snd ℝ ℂ ℝ)) := by
      have h6 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (L.annulus i).symm q.1 Q :=
        ((hc.contMDiffOn_symm.contMDiffAt ((L.annulus i).open_target.mem_nhds hi)).mdifferentiableAt
          (by simp)).hasMFDerivAt
      have h7 := h6.comp q (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) q)
      have h8 := hasMFDerivAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) q
      exact ⟨h7.1.prodMk h8.1, h7.2.prodMk h8.2⟩
    have h6 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (e i) z (fderiv ℝ (e i) z) :=
      (((he i).contDiffOn.contDiffAt (isOpen_bandDomain.mem_nhds h3)).differentiableAt
        (by simp)).hasFDerivAt.hasMFDerivAt
    have h7 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
        (fun z : ℂ × ℝ => (L.annulus i z.1, z.2)) (e i z)
        ((P ∘L .fst ℝ ℂ ℝ).prod (.snd ℝ ℂ ℝ)) := by
      have h8 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (L.annulus i) (e i z).1 P :=
        ((hc.contMDiffOn.contMDiffAt ((L.annulus i).open_source.mem_nhds hz1)).mdifferentiableAt
          (by simp)).hasMFDerivAt
      exact (h8.comp (e i z) (hasFDerivAt_fst.hasMFDerivAt)).prodMk (hasFDerivAt_snd.hasMFDerivAt)
    have h8 : L.spread e =ᶠ[𝓝 q] (fun z : ℂ × ℝ => (L.annulus i z.1, z.2)) ∘ e i ∘
        fun q : S × ℝ => ((L.annulus i).symm q.1, q.2) := by
      filter_upwards [continuous_fst.continuousAt ((L.annulus i).open_target.mem_nhds hi),
        h5.continuousAt (isOpen_bandDomain.mem_nhds h3)] with q' hq' h9
      rw [L.spread_of_mem hq']
      exact Prod.ext rfl ((he i).snd_eq _ h9).symm
    have h9 := ((h7.comp q (h6.comp q h5)).congr_of_eventuallyEq h8).mfderiv
    have h10 : ∀ A B : ℂ × ℝ →L[ℝ] ℂ × ℝ, (A ∘L B).det = A.det * B.det :=
      fun A B => LinearMap.det_comp _ _
    have h11 : P.det < 0 := L.det_annulus i _ ((he i).mapsTo h3).1
    have h12 : Q.det < 0 := by
      have h13 := OpenPartialHomeomorph.MDifferentiable.symm_comp_deriv
        ⟨hc.contMDiffOn.mdifferentiableOn (by simp), hc.contMDiffOn_symm.mdifferentiableOn
          (by simp)⟩ hz0
      have h14 : (Q ∘L (show ℂ →L[ℝ] ℂ from
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (L.annulus i) z.1)).det = 1 := by
        have h15 : L.annulus i z.1 = q.1 := (L.annulus i).right_inv hi
        rw [h15] at h13
        exact (congrArg ContinuousLinearMap.det h13).trans (LinearMap.det_id (M := ℂ))
      have h15 := L.det_annulus i _ h3.1
      have h16 := (LinearMap.det_comp (Q : ℂ →ₗ[ℝ] ℂ) _).symm.trans h14
      by_contra! h17
      exact absurd h16 (ne_of_lt ((mul_nonpos_of_nonneg_of_nonpos h17 h15.le).trans_lt one_pos))
    have h13 := hd i z h3
    rw [h9]
    change 0 < ((P ∘L .fst ℝ ℂ ℝ).prod (.snd ℝ ℂ ℝ) ∘L (fderiv ℝ (e i) z ∘L
      (Q ∘L .fst ℝ ℂ ℝ).prod (.snd ℝ ℂ ℝ))).det
    rw [h10, h10, det_comp_fst_prod_snd, det_comp_fst_prod_snd]
    exact mul_pos_of_neg_of_neg h11 (mul_neg_of_pos_of_neg h13 h12)
  · have h3 : L.spread e =ᶠ[𝓝 q] id := L.eventually_spread_eq_self hs he hq ht (not_exists.1 h2)
    rw [h3.mfderiv_eq, mfderiv_id]
    exact one_pos.trans_eq (LinearMap.det_id (M := ℂ × ℝ)).symm

/-- Functions near the circles, cut off. -/
theorem exists_potential [T2Space S] {f : Fin g → ℂ → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) circleDomain) :
    ∃ F : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ p, (∀ i, p ∉ (L.annulus i).target) → ∀ᶠ p' in 𝓝 p, F p' = 0) ∧
      ∀ i, ∀ ζ ∈ circleDomain, |Real.log ‖ζ‖| < 1 / 8 → F (L.annulus i ζ) = f i ζ := by
  classical
  let f' : Fin g → ℂ → ℝ := fun i ζ => fade (9 / 256) (Real.log ‖ζ‖ ^ 2) * f i ζ
  let F : S → ℝ := fun p => if h : ∃ i, p ∈ (L.annulus i).target then
    f' h.choose ((L.annulus h.choose).symm p) else 0
  have hF : ∀ i, ∀ p ∈ (L.annulus i).target, F p = f' i ((L.annulus i).symm p) := by
    intro i p hp
    have h : ∃ i', p ∈ (L.annulus i').target := ⟨i, hp⟩
    have h1 : h.choose = i := by
      by_contra h2
      exact disjoint_left.1 (L.disjoint_annulus h2) h.choose_spec hp
    change (if h : ∃ i, p ∈ (L.annulus i).target then
      f' h.choose ((L.annulus h.choose).symm p) else 0) = _
    rw [dif_pos h, h1]
  have hF0 : ∀ p, (∀ i, p ∉ (L.annulus i).target) → ∀ᶠ p' in 𝓝 p, F p' = 0 := by
    intro p hp
    filter_upwards [(L.isClosed_iUnion_image_annulus (r := 3 / 16)
      (by norm_num)).isOpen_compl.mem_nhds
        (L.notMem_iUnion_image_annulus (r := 3 / 16) (by norm_num) hp)] with p' hp'
    by_cases h : ∃ i, p' ∈ (L.annulus i).target
    · obtain ⟨i, hi⟩ := h
      have h1 : (L.annulus i).symm p' ∈ circleDomain :=
        L.annulus_source i ▸ (L.annulus i).map_target hi
      have h2 : 3 / 16 < |Real.log ‖(L.annulus i).symm p'‖| := by
        by_contra! h3
        exact hp' (mem_iUnion.2 ⟨i, _, ⟨h1.1, h3⟩, (L.annulus i).right_inv hi⟩)
      rw [hF i p' hi]
      change fade _ _ * _ = 0
      rw [fade_eq_zero (by norm_num), zero_mul]
      rw [← sq_abs (Real.log _)]
      nlinarith
    · exact dif_neg h
  refine ⟨F, fun p => ?_, hF0, fun i ζ hζ h => ?_⟩
  · by_cases h : ∃ i, p ∈ (L.annulus i).target
    · obtain ⟨i, hi⟩ := h
      have h1 : (L.annulus i).symm p ∈ circleDomain :=
        L.annulus_source i ▸ (L.annulus i).map_target hi
      have h2 : ContDiffAt ℝ ∞ (f' i) ((L.annulus i).symm p) :=
        ((contDiff_fade _).contDiffAt.comp _ ((hasFDerivAt_log_norm h1.1).1.pow 2)).mul
          ((hf i).contDiffAt (isOpen_circleDomain.mem_nhds h1))
      exact (h2.contMDiffAt.comp p ((L.isSmoothChart_annulus i).contMDiffOn_symm.contMDiffAt
        ((L.annulus i).open_target.mem_nhds hi))).congr_of_eventuallyEq (by
          filter_upwards [(L.annulus i).open_target.mem_nhds hi] with p' hp' using hF i p' hp')
    · exact contMDiffAt_const.congr_of_eventuallyEq (hF0 p (not_exists.1 h))
  · have h1 : ζ ∈ (L.annulus i).source := (L.annulus_source i).symm ▸ hζ
    rw [hF i _ ((L.annulus i).map_source h1), (L.annulus i).left_inv h1]
    change fade _ _ * _ = _
    rw [fade_eq_one (by norm_num), one_mul]
    rw [← sq_abs (Real.log _)]
    nlinarith [abs_nonneg (Real.log ‖ζ‖)]

end LowerSide

end SeibergWitten.HeegaardPlug
