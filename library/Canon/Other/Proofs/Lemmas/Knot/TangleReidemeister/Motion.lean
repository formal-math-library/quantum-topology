import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Openness

/-!
# Motions of tangles

A smooth family of tangles in which the arcs stand still near their ends is realised by an ambient
isotopy that fixes everything outside the slab, so all its members are isotopic.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold NNReal

namespace Canon

namespace Tangle

variable {n m : ℕ}

/-- A smooth family of curves for the components of `T`, each member admitted, with arcs that
stand still near their ends during the unit time interval. -/
structure Motion (T : Tangle n m) where
  /-- The curves, as functions of time and parameter. -/
  curve : T.Component → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  contDiff : ∀ c, ContDiff ℝ ∞ (curve c)
  admits : ∀ u ∈ Icc (0 : ℝ) 1, T.Admits fun c t => curve c (u, t)
  fixed : ∃ δ > (0 : ℝ), ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t →
    curve (.inl i) (u, t) = curve (.inl i) (0, t)

namespace Motion

variable {T : Tangle n m} (H : T.Motion)

/-- The tangle at a time in the unit interval. -/
def member {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Tangle n m := T.withCurves _ (H.admits u hu)

lemma contDiff_apply (c : T.Component) (u : ℝ) : ContDiff ℝ ∞ fun t => H.curve c (u, t) :=
  (H.contDiff c).comp (contDiff_const.prodMk contDiff_id)

/-- Nearby members are carried onto each other by ambient isotopies fixed outside the slab. -/
theorem eventually_exists_isotopy {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ u in 𝓝[Icc 0 1] u₀, ∃ ψ : AmbientIsotopy,
      (∀ τ x, x 2 ∉ Ioo (0 : ℝ) 1 → ψ.toFun τ x = x) ∧
      ∀ c, ∀ t ∈ T.paramSet c, ψ.toFun 1 (H.curve c (u₀, t)) = H.curve c (u, t) := by
  classical
  have hA := H.admits u₀ hu₀
  obtain ⟨δ, hδ, hfix⟩ := H.fixed
  -- the points of the member near the faces stand still
  obtain ⟨d, hd, hlow⟩ : ∃ d > (0 : ℝ), ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      H.curve c (u₀, t) 2 ∉ Icc (3 * d) (1 - 3 * d) →
      ∀ u ∈ Icc (0 : ℝ) 1, H.curve c (u, t) = H.curve c (u₀, t) := by
    let K : T.Component → Set ℝ := Sum.elim (fun _ => Icc δ (1 - δ)) fun _ => Icc 0 1
    have hKI : ∀ c, K c ⊆ Icc (0 : ℝ) 1 := fun c => by
      cases c
      exacts [Icc_subset_Icc hδ.le (by linarith), subset_rfl]
    have hz : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ c, ∀ t ∈ K c,
        H.curve c (u₀, t) 2 ∈ Icc (3 * d) (1 - 3 * d) := by
      refine eventually_all.2 fun c => eventually_forall_of_prod_nhdsWithin
        (show IsCompact (K c) by cases c <;> exact isCompact_Icc) fun t ht => ?_
      have hmem : H.curve c (u₀, t) 2 ∈ Ioo (0 : ℝ) 1 := by
        rcases c with i | i
        · exact hA.arc_mem_slab i t ⟨lt_of_lt_of_le hδ ht.1, by linarith [ht.2]⟩
        · exact hA.circle_mem_slab i t
      have hc : Continuous fun p : ℝ × ℝ => H.curve c (u₀, p.2) 2 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          ((H.contDiff c).continuous.comp (continuous_const.prodMk continuous_snd))
      refine Eventually.filter_mono (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds) ?_
      rw [← nhds_prod_eq]
      have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t), 3 * p.1 < H.curve c (u₀, p.2) 2 :=
        (continuous_const.mul continuous_fst).continuousAt.eventually_lt hc.continuousAt
          (by simpa using hmem.1)
      have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t), H.curve c (u₀, p.2) 2 < 1 - 3 * p.1 :=
        hc.continuousAt.eventually_lt
          (continuous_const.sub (continuous_const.mul continuous_fst)).continuousAt
          (by simpa using hmem.2)
      exact h₁.mp (h₂.mono fun p h₂ h₁ => ⟨h₁.le, h₂.le⟩)
    obtain ⟨d, hd, hd₀⟩ := (hz.and (eventually_mem_nhdsWithin : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioi 0)).exists
    refine ⟨d, hd₀, fun c t ht hn u hu => ?_⟩
    have htK : t ∉ K c := fun h => hn (hd c t h)
    rcases c with i | i
    · have hcases : t < δ ∨ 1 - δ < t := by
        by_contra h
        rw [not_or, not_lt, not_lt] at h
        exact htK h
      rw [hfix i u hu t ht hcases, hfix i u₀ hu₀ t ht hcases]
    · exact absurd ht htK
  have hrep : ∀ (c : T.Component) (t : ℝ), t ∈ T.paramSet c → ∃ k, T.IsPeriod c k ∧
      t + (k : ℤ) ∈ Icc (0 : ℝ) 1 := by
    rintro (i | i) t ht
    · exact ⟨0, isPeriod_zero, by simpa [paramSet] using ht⟩
    · refine ⟨-⌊t⌋, trivial, ?_⟩
      rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
      exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  let Tset : ℝ × EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)) := fun p =>
    {v | (p.1 = u₀ → v = 0) ∧ (p.2 2 ∉ Ioo d (1 - d) → v = 0) ∧
      (p.1 ∈ Icc (0 : ℝ) 1 → ∀ c, ∀ t ∈ T.paramSet c, H.curve c (u₀, t) = p.2 →
        v = H.curve c (p.1, t) - H.curve c (u₀, t))}
  have hT : ∀ p, Convex ℝ (Tset p) := fun p v hv w hw a b _ _ hab =>
    ⟨fun h => by rw [hv.1 h, hw.1 h]; simp, fun h => by rw [hv.2.1 h, hw.2.1 h]; simp,
      fun hu c t ht he => by
        rw [hv.2.2 hu c t ht he, hw.2.2 hu c t ht he, ← add_smul, hab, one_smul]⟩
  have hloc : ∀ p, ∃ U ∈ 𝓝 p, ∃ g : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g U ∧
        ∀ q ∈ U, g q ∈ Tset q := by
    intro p
    have hzc : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    by_cases hp : p.2 2 ∈ Icc (3 * d) (1 - 3 * d)
    swap
    · -- near the faces nothing moves
      refine ⟨Prod.snd ⁻¹' ((fun x : EuclideanSpace ℝ (Fin 3) => x 2) ⁻¹'
          (Icc (3 * d) (1 - 3 * d))ᶜ),
        continuous_snd.continuousAt (hzc.continuousAt (isClosed_Icc.isOpen_compl.mem_nhds hp)),
        fun _ => 0, contMDiffOn_const, fun q hq => ⟨fun _ => rfl, fun _ => rfl,
          fun hu c t ht he => ?_⟩⟩
      obtain ⟨k, hk, hkI⟩ := hrep c t ht
      have e := hA.add_period hk t
      have e' := (H.admits q.1 hu).add_period hk t
      rw [← e, ← e', hlow c _ hkI (by rw [e, he]; exact hq) q.1 hu, sub_self]
    -- the compact set of points of the member away from a given parameter
    let C : T.Component → Set ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun c K =>
      (fun t => H.curve c (u₀, t)) '' (Icc (0 : ℝ) 1 ∩ Kᶜ)
    by_cases hex : ∃ c, ∃ t ∈ Icc (0 : ℝ) 1, H.curve c (u₀, t) = p.2
    swap
    · have hK : IsClosed (⋃ c, C c ∅) := (isCompact_iUnion fun c =>
        (isCompact_Icc.inter_right (by simp)).image (H.contDiff_apply c u₀).continuous).isClosed
      refine ⟨Prod.snd ⁻¹' ((⋃ c, C c ∅)ᶜ ∩ (fun x : EuclideanSpace ℝ (Fin 3) => x 2) ⁻¹'
          Ioo d (1 - d)), continuous_snd.continuousAt (inter_mem (hK.isOpen_compl.mem_nhds
          fun hm => ?_) (hzc.continuousAt (Ioo_mem_nhds (by linarith [hp.1]) (by linarith [hp.2])))),
        fun _ => 0, contMDiffOn_const, fun q hq => ?_⟩
      · obtain ⟨c, t, ht, he⟩ := mem_iUnion.1 hm
        exact hex ⟨c, t, ht.1, he⟩
      · refine ⟨fun _ => rfl, fun _ => rfl, fun _ c t ht he => ?_⟩
        obtain ⟨k, hk, hkI⟩ := hrep c t ht
        exact (hq.1 (mem_iUnion.2 ⟨c, t + k, ⟨hkI, notMem_empty _⟩,
          (hA.add_period hk t).trans he⟩)).elim
    obtain ⟨c₀, t₀, ht₀, he₀⟩ := hex
    obtain ⟨U, hU, τ, hτ, hinv⟩ :=
      exists_local_inverse (H.contDiff_apply c₀ u₀) (hA.deriv_ne_zero c₀ t₀ ht₀)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hinv
    let W : T.Component → Set ℝ := fun c =>
      {t | c = c₀ ∧ ∃ k, T.IsPeriod c k ∧ |t + k - t₀| < ε}
    have hWo : ∀ c, IsOpen (W c) := fun c => by
      have : W c = ⋃ k ∈ {k | c = c₀ ∧ T.IsPeriod c k},
          (fun t : ℝ => |t + k - t₀|) ⁻¹' Iio ε := by
        ext t
        simp [W, and_assoc]
      rw [this]
      exact isOpen_biUnion fun k _ => isOpen_Iio.preimage (by fun_prop)
    have hC : IsClosed (⋃ c, C c (W c)) := (isCompact_iUnion fun c =>
      (isCompact_Icc.inter_right (hWo c).isClosed_compl).image
        (H.contDiff_apply c u₀).continuous).isClosed
    have hnot : p.2 ∉ ⋃ c, C c (W c) := by
      simp only [mem_iUnion]
      rintro ⟨c, t, ⟨ht, htW⟩, he⟩
      obtain ⟨rfl, k, hk, hkt⟩ := hA.eq_imp c c₀ t ht t₀ ht₀ (he.trans he₀.symm)
      exact htW ⟨rfl, k, hk, by rw [hkt]; simpa using hε⟩
    set U' := interior U ∩ (⋃ c, C c (W c))ᶜ ∩
      (fun x : EuclideanSpace ℝ (Fin 3) => x 2) ⁻¹' Ioo d (1 - d)
    refine ⟨Prod.snd ⁻¹' U', continuous_snd.continuousAt (inter_mem (inter_mem
      (interior_mem_nhds.2 (he₀ ▸ hU)) (hC.isOpen_compl.mem_nhds hnot))
        (hzc.continuousAt (Ioo_mem_nhds (by linarith [hp.1]) (by linarith [hp.2])))),
      fun q => H.curve c₀ (q.1, τ q.2) - H.curve c₀ (u₀, τ q.2), ?_,
      fun q hq => ⟨fun h => by simp [h], fun h => absurd hq.2 h, fun hu c t ht he => ?_⟩⟩
    · rw [contMDiffOn_iff_contDiffOn]
      have hτ' : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => τ q.2)
          (Prod.snd ⁻¹' U') :=
        hτ.comp contDiff_snd.contDiffOn fun q hq => interior_subset hq.1.1
      exact ((H.contDiff c₀).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hτ')).sub
        ((H.contDiff c₀).comp_contDiffOn (contDiffOn_const.prodMk hτ'))
    · obtain ⟨k, hk, hkI⟩ := hrep c t ht
      have e := hA.add_period hk t
      have e' := (H.admits q.1 hu).add_period hk t
      obtain ⟨rfl, l, hl, hlt⟩ : t + (k : ℤ) ∈ W c := by
        by_contra hn
        exact hq.1.2 (mem_iUnion.2 ⟨c, t + k, ⟨hkI, hn⟩, e.trans he⟩)
      have el := hA.add_period hl (t + k)
      have el' := (H.admits q.1 hu).add_period hl (t + k)
      have hh := (hball (y := t + k + l) (by rwa [Real.dist_eq])).2
      rw [el, e, he] at hh
      simp only [hh]
      rw [el', el, e', e]
  obtain ⟨X₀, hX₀⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) hT hloc
  have hXs : ContDiff ℝ ∞ X₀ := contMDiff_iff_contDiff.mp X₀.contMDiff
  obtain ⟨R, hR⟩ := (isCompact_iUnion fun c => isCompact_Icc.image
    (H.contDiff_apply c u₀).continuous).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _), by linarith⟩
  set X : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => χ p.2 • X₀ p
    with hX
  have hXd : ContDiff ℝ ∞ X := (χ.contDiff.comp contDiff_snd).smul hXs
  have hout : ∀ p : ℝ × EuclideanSpace ℝ (Fin 3), max R 1 + 1 < ‖p.2‖ → X p = 0 := fun p hp => by
    rw [hX]
    simp [χ.zero_of_le_dist (x := p.2) (by simpa [dist_eq_norm] using hp.le)]
  have hfd : ∀ u x, fderiv ℝ (fun y => X (u, y)) x =
      (fderiv ℝ X (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) :=
    fun u x => ((hXd.differentiable (by simp) (u, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right u x)).fderiv
  have hev : ∀ᶠ u in 𝓝 u₀,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max R 1 + 1),
      ‖fderiv ℝ (fun y => X (u, y)) x‖₊ < 1 / 2 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        ‖fderiv ℝ (fun y => X (p.1, y)) p.2‖₊ := by
      simp_rw [hfd]
      exact (((hXd.continuous_fderiv (by simp))).clm_comp continuous_const).nnnorm
    have h0 : fderiv ℝ (fun y => X (u₀, y)) x = 0 := by
      rw [show (fun y => X (u₀, y)) = fun _ => (0 : EuclideanSpace ℝ (Fin 3)) from
        funext fun y => by simp [hX, (hX₀ (u₀, y)).1 rfl]]
      simp
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp [h0]))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with u hu huI
  have hsmall : ∀ x, ‖fderiv ℝ (fun y => X (u, y)) x‖₊ ≤ 1 / 2 := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max R 1 + 1)
    · exact (hu x hx).le
    · have he : (fun y => X (u, y)) =ᶠ[𝓝 x] fun _ => (0 : EuclideanSpace ℝ (Fin 3)) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        exact hout (u, y) (by simpa using hy)
      simp [he.fderiv_eq]
  obtain ⟨F, G, hF, hG, hGF, hFG, h₀, h₁, hfixed⟩ :=
    exists_isotopy_of_small (hXd.comp (contDiff_const.prodMk contDiff_id)) hsmall
  refine ⟨⟨F, G, hF, hG, hGF, hFG, h₀⟩, fun σ x hx => hfixed σ x ?_, fun c t ht => ?_⟩
  · have hx' : x 2 ∉ Ioo d (1 - d) := fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
    show χ x • X₀ (u, x) = 0
    rw [(hX₀ (u, x)).2.1 hx', smul_zero]
  · obtain ⟨k, hk, hkI⟩ := hrep c t ht
    have hχ : χ (H.curve c (u₀, t)) = 1 := χ.one_of_mem_closedBall
      (Metric.closedBall_subset_closedBall (le_max_left _ _)
        (hR (mem_iUnion.2 ⟨c, t + k, hkI, hA.add_period hk t⟩)))
    show F 1 (H.curve c (u₀, t)) = _
    rw [h₁]
    show H.curve c (u₀, t) + χ (H.curve c (u₀, t)) • X₀ (u, H.curve c (u₀, t)) = _
    rw [hχ, one_smul, (hX₀ (u, H.curve c (u₀, t))).2.2 huI c t ht rfl, add_sub_cancel]

/-- All members of a motion are isotopic. -/
theorem isIsotopic_member {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (H.member ha).IsIsotopic (H.member hb) := by
  let f : Icc (0 : ℝ) 1 → OrientedTangleClass n m := fun u => Quotient.mk _ (H.member u.2)
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun u => ?_
    have hmap : Tendsto (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (𝓝 u) (𝓝[Icc 0 1] (u : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        continuous_subtype_val.continuousAt (Eventually.of_forall fun v => v.2)
    filter_upwards [hmap.eventually (H.eventually_exists_isotopy u.2)] with v ⟨ψ, hfix, hψ⟩
    exact Quotient.sound (IsIsotopic.symm ⟨Equiv.refl _, Equiv.refl _, ψ, fun _ => .id,
      fun _ => .id, hfix, fun i t ht => hψ (.inl i) t ht,
      fun i t => hψ (.inr i) t (mem_univ t)⟩)
  exact Quotient.exact (hf.apply_eq_of_isPreconnected (s := univ)
    (Subtype.preconnectedSpace isPreconnected_Icc).isPreconnected_univ (mem_univ ⟨a, ha⟩)
    (mem_univ ⟨b, hb⟩))

end Motion

end Tangle

end Canon
