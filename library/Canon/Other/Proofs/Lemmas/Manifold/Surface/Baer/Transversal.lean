import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.PinNormal
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Curves moved into position

A closed curve which meets the pinned circles only at vertices, crossing them there, is carried by
an isotopy fixing them to a curve in position: after a standard germ at each pin it is pushed along
a band of itself to a generic parallel, the push being cut off near the pins.

## Main results

* `Canon.Necklace.exists_reaches_isPosition`: the curve in position.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} (N : Necklace F n)

include N in
/-- A surface with a necklace is compact: it is covered by the four closed quarters. -/
theorem compactSpace : CompactSpace F := by
  refine ⟨?_⟩
  have hq : ∀ q, IsCompact (N.closedQuarter q) := fun q => by
    rw [show N.closedQuarter q = N.model q '' Metric.closedBall 0 1 from
      (N.isDiscModel q).image_closedBall.symm]
    exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (N.isDiscModel q).continuousOn
  refine (isCompact_iUnion hq).of_isClosed_subset isClosed_univ fun x _ => mem_iUnion.2 ?_
  have key : ∀ r : ℝ, ∃ a : Bool, 0 ≤ (bif a then 1 else -1) * r := fun r =>
    (le_total 0 r).elim (fun h => ⟨true, by simpa using h⟩) fun h => ⟨false, by simpa using h⟩
  obtain ⟨a, ha⟩ := key (N.height false x)
  obtain ⟨b, hb⟩ := key (N.height true x)
  exact ⟨(a, b), ha, hb⟩

/-- The graph is closed. -/
theorem isClosed_graph : IsClosed N.graph := by
  have h : N.graph = ⋃ b, {x | N.height b x = 0} := by ext x; simp [N.mem_graph_iff]
  rw [h]
  exact isClosed_iUnion_of_finite fun b => isClosed_eq (N.height b).continuous continuous_const

variable [T2Space F]

omit [T2Space F] in
/-- A parallel transverse to a circle crosses it wherever it meets it off the vertices. -/
theorem isCrossing_of_isTransverse {i : ZMod n} {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {y : ℝ} (htr : (he.parallel y).IsTransverse ((N.isAnnularBand i).parallel 0))
    (hv : ∀ s k, e (s, y) ≠ N.vertex k) {u : ℝ → F} {t : ℝ} (hu : ∀ᶠ s in 𝓝 t, u s = e (s, y))
    (ht : u t ∈ N.core i) : N.IsCrossing u t i := by
  have hb := N.isAnnularBand i
  obtain ⟨σ, hσ⟩ := ht
  have hte : e (t, y) = N.band i (σ, 0) := hu.self_of_nhds.symm.trans hσ.symm
  have hl := hb.isLocalDiffeomorph (σ, 0)
  set γ : ℝ → ℝ × ℝ := fun s => hl.localInverse (e (s, y))
  have hγt : γ t = (σ, 0) := by
    show hl.localInverse (e (t, y)) = _
    rw [hte]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hγ : ContDiffAt ℝ ∞ γ t := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp t (g := hl.localInverse) ?_
      (he.parallel y).contMDiff_toFun.contMDiffAt)
    show ContMDiffAt _ _ _ _ (e (t, y))
    rw [hte]
    exact hl.localInverse_contMDiffAt
  have hev : ∀ᶠ s in 𝓝 t, e (s, y) = N.band i (γ s) := by
    have hc : Continuous fun s => e (s, y) := (he.parallel y).contMDiff_toFun.continuous
    filter_upwards [hc.continuousAt.eventually_mem
      (hl.localInverse.open_source.mem_nhds (by rw [hte]; exact hl.localInverse_mem_source))]
      with s hs
    exact (hl.localInverse_right_inv hs).symm
  refine ⟨γ, hγ, ?_, by simp [hγt], ?_, fun h0 => ?_⟩
  · filter_upwards [hu, hev] with s h1 h2
    rw [h1, h2]
    rfl
  · have hheight : (fun s => (γ s).2) =ᶠ[𝓝 t] fun s => bandHeight (N.band i) (e (s, y)) := by
      filter_upwards [hev] with s hs
      rw [hs, hb.bandHeight_apply]
    rw [hheight.deriv_eq]
    exact (hb.isTransverse_parallel_iff (he.parallel y) 0).1 htr.symm t ⟨(σ, 0), hte.symm⟩
      (by show bandHeight (N.band i) (e (t, y)) = 0; rw [hte, hb.bandHeight_apply])
  · rw [hγt] at h0
    obtain ⟨m, hm | hm⟩ := sin_two_pi_mul_eq_zero_iff.1 h0
    · refine hv t (i - 1) (hte.trans ?_)
      rw [show σ = (0 : ℝ) + m by simpa using hm, hb.apply_add_int, N.band_zero]
    · refine hv t i (hte.trans ?_)
      rw [show σ = 1 / 2 + m from hm, hb.apply_add_int, vertex]

/-- **Position.** A closed curve which meets the circles of `S` only at vertices, crossing them
there, is carried by an isotopy fixing these circles to a curve in position to the necklace. -/
theorem exists_reaches_isPosition [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F)
    {S : Set (ZMod n)} {β : SimpleClosedCurve (𝓡 2) F} (hβ : N.HasPins S β) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches (⋃ k ∈ S, N.core k) β γ ∧
      N.IsPosition (⋃ k ∈ S, N.core k) γ := by
  set P := ⋃ k ∈ S, N.core k
  obtain ⟨γ, hγ, hpin⟩ := exists_reaches_pin hβ
  have hcs : CompactSpace F := N.compactSpace
  have : NeZero n := ⟨by have := N.four_le; omega⟩
  have hPc : IsClosed P := (isCompact_biUnion_core S).isClosed
  have hγc : Continuous γ.toFun := γ.contMDiff_toFun.continuous
  have hgc : IsClosed N.graph := N.isClosed_graph
  -- the meetings outside the pins form a closed set
  obtain ⟨φ, hφ0, hφ1, hφI⟩ : ∃ φ : C^∞⟮𝓡 2, F; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ x in 𝓝ˢ (γ.range ∩ P), φ x = 0) ∧
      (∀ᶠ x in 𝓝ˢ (γ.toFun '' ((γ.toFun ⁻¹' N.graph \ γ.toFun ⁻¹' P) ∩ Icc 0 1)), φ x = 1) ∧
      ∀ x, φ x ∈ Icc 0 1 := by
    refine exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2)
      (γ.isCompact_range.isClosed.inter hPc) ?_ (disjoint_left.2 ?_)
    · refine (IsCompact.image ?_ hγc).isClosed
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_right
      refine IsClosed.inter (isClosed_of_closure_subset fun x hx => ?_) isClosed_Icc
      have hxg : x ∈ γ.toFun ⁻¹' N.graph :=
        (hgc.preimage hγc).closure_subset (closure_mono sdiff_subset hx)
      refine ⟨hxg, fun hxP => ?_⟩
      obtain ⟨z, ⟨hzg, hzP⟩, hz⟩ := (mem_closure_iff_frequently.1 hx).and_eventually
        (eventually_nhdsWithin_iff.1 (hpin x hxP)) |>.exists
      exact hz (fun h => hzP (by rw [mem_singleton_iff] at h; rw [h]; exact hxP)) hzg
    · rintro _ ⟨-, hxP⟩ ⟨s, ⟨⟨-, hs⟩, -⟩, rfl⟩
      exact hs hxP
  set χ : ℝ → ℝ := fun s => φ (γ s) with hχ
  have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 (φ.contMDiff.comp γ.contMDiff_toFun)
  have hχp : ∀ s, χ (s + 1) = χ s := fun s => by simp [hχ, γ.periodic s]
  have hχ0 : ∀ s, γ s ∈ P → χ =ᶠ[𝓝 s] fun _ => 0 := fun s hs =>
    hγc.continuousAt.eventually (eventually_nhdsSet_iff_forall.1 hφ0 _ ⟨⟨s, rfl⟩, hs⟩)
  have hχ1 : ∀ s, γ s ∈ N.graph → γ s ∉ P → χ =ᶠ[𝓝 s] fun _ => 1 := fun s hsg hsP => by
    have hf : γ (Int.fract s) = γ s := by
      have h := γ.periodic.sub_int_mul_eq (n := ⌊s⌋) (x := s)
      rwa [mul_one] at h
    refine hγc.continuousAt.eventually (eventually_nhdsSet_iff_forall.1 hφ1 _ ?_)
    exact ⟨Int.fract s, ⟨⟨show γ (Int.fract s) ∈ N.graph by rwa [hf],
      show γ (Int.fract s) ∉ P by rwa [hf]⟩,
      Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hf⟩
  -- a band of the curve with a cut-off that avoids the pinned circles
  obtain ⟨b, hb, hb0⟩ := exists_annularBand o γ
  have hbf : ∀ x y, b (Int.fract x, y) = b (x, y) := hb.apply_fract
  have hχf : ∀ x, χ (Int.fract x) = χ x := fun x => by
    have h : Periodic χ 1 := hχp
    have h' := h.sub_int_mul_eq (n := ⌊x⌋) (x := x)
    rwa [mul_one] at h'
  obtain ⟨r, hr, hrP⟩ : ∃ r > 0, ∀ x y, |y| ≤ r → χ x ≠ 0 → b (x, y) ∉ P := by
    set W : Set (ℝ × ℝ) := b ⁻¹' Pᶜ ∪ Prod.fst ⁻¹' interior (χ ⁻¹' {0})
    have hWp : ∀ x y, (Int.fract x, y) ∈ W → (x, y) ∈ W := fun x y h => by
      rcases h with h | h
      · exact .inl (show b (x, y) ∈ Pᶜ from hbf x y ▸ h)
      · refine .inr (mem_interior_iff_mem_nhds.2 ?_)
        have h' := mem_interior_iff_mem_nhds.1 h
        have hshift : Tendsto (fun z : ℝ => z - ⌊x⌋) (𝓝 x) (𝓝 (Int.fract x)) :=
          (continuous_sub_right (⌊x⌋ : ℝ)).tendsto' _ _ rfl
        filter_upwards [hshift.eventually h'] with z hz
        have hp : Periodic χ 1 := hχp
        have hpz := hp.sub_int_mul_eq (n := ⌊x⌋) (x := z)
        rw [mul_one] at hpz
        exact hpz.symm.trans hz
    have hW0 : ∀ x, (x, (0 : ℝ)) ∈ W := fun x => by
      by_cases hx : γ x ∈ P
      · exact .inr (mem_interior_iff_mem_nhds.2 (hχ0 x hx))
      · exact .inl (by show b (x, 0) ∉ P; rwa [hb0])
    obtain ⟨r, hr, h⟩ := exists_pos_forall_mem_strip (W := W)
      ((hPc.isOpen_compl.preimage hb.contMDiff.continuous).union
        (isOpen_interior.preimage continuous_fst)) hWp hW0
    exact ⟨r, hr, fun x y hy hx hP => (h x y hy).elim (fun h => h hP)
      fun h => hx (interior_subset (s := χ ⁻¹' {0}) h)⟩
  -- heights at which the transition zone stays off the necklace
  set K : Set ℝ := (interior (χ ⁻¹' {0}) ∪ interior (χ ⁻¹' {1}))ᶜ ∩ Icc 0 1
  obtain ⟨ρ, hρ, hρK⟩ : ∃ ρ > 0, ∀ x ∈ K, ∀ y, |y| ≤ ρ → b (x, y) ∉ N.graph := by
    obtain ⟨U, V, -, hV, hKU, hV0, hUV⟩ := generalized_tube_lemma (s := K) (t := ({0} : Set ℝ))
      (isCompact_Icc.inter_left (isOpen_interior.union isOpen_interior).isClosed_compl)
      isCompact_singleton (hgc.isOpen_compl.preimage hb.contMDiff.continuous) (by
        rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩ hg
        rw [hb0] at hg
        by_cases hxP : γ x ∈ P
        · exact hx.1 (.inl (mem_interior_iff_mem_nhds.2 (hχ0 x hxP)))
        · exact hx.1 (.inr (mem_interior_iff_mem_nhds.2 (hχ1 x hg hxP))))
    obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds (hV0 rfl))
    exact ⟨ρ, hρ, fun x hx y hy => hUV ⟨hKU hx, hsub (by
      rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])⟩⟩
  let ψ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨C, hC⟩ := ((ψ.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
    ).bounded_above_of_compact_support ψ.hasCompactSupport.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- a good height
  obtain ⟨ε, ⟨hε0, hεlt⟩, hεv, hεt⟩ := hb.exists_isTransverse_parallel
    (fun i => (N.isAnnularBand i).parallel 0) (lt_min hρ (show 0 < 1 / (C + 1) by positivity))
    ((finite_range N.vertex).image (bandHeight b))
  obtain ⟨hερ, hεC⟩ := lt_min_iff.1 hεlt
  have hv : ∀ s k, b (s, ε) ≠ N.vertex k := fun s k h =>
    hεv ⟨N.vertex k, ⟨k, rfl⟩, by rw [← h, hb.bandHeight_apply]⟩
  set w : ℝ × ℝ → ℝ := fun q => ε * χ q.1 * ψ q.2 with hw
  obtain ⟨g, hge, -, hgP⟩ := hb.exists_isotopy_displace (w := w)
    (((contDiff_const.mul (hχs.comp contDiff_fst))).mul (ψ.contDiff.comp contDiff_snd))
    (fun q => by simp [hw, hχp q.1]) (r := r) (fun q hq => by
      simp [hw, ψ.zero_of_le_dist (x := q.2) (by rwa [Real.dist_eq, sub_zero])]) (0, 1) fun q => by
    have hd : HasFDerivAt w ((ε * χ q.1) • ((ContinuousLinearMap.toSpanSingleton ℝ
        (deriv ψ q.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        ψ q.2 • ((ε • (ContinuousLinearMap.toSpanSingleton ℝ (deriv χ q.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)))) q :=
      ((((hχs.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt.comp q hasFDerivAt_fst).const_mul
        ε).mul ((ψ.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp)
          q.2).hasDerivAt.hasFDerivAt.comp q hasFDerivAt_snd))
    rw [hd.fderiv]
    have hbound : |ε * χ q.1 * deriv ψ q.2| < 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hε0, abs_of_nonneg (hφI _).1]
      calc ε * χ q.1 * |deriv ψ q.2| ≤ 1 / (C + 1) * 1 * C :=
            mul_le_mul (mul_le_mul hεC.le (hφI _).2 (hφI _).1 (by positivity)) (hC _)
              (abs_nonneg _) (by positivity)
        _ < 1 := by rw [mul_one, one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
    simpa using show 0 < 1 + ε * χ q.1 * deriv ψ q.2 by linarith [(abs_lt.1 hbound).1]
  obtain ⟨γ', hγ', hγ'g⟩ := exists_reaches γ (hgP P fun q hqP => by
    by_contra hq
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hq
    refine hrP q.1 q.2 ?_ (right_ne_zero_of_mul h1) hqP
    by_contra h
    exact h2 (ψ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact (not_le.1 h).le)))
  have hval : ∀ s, γ' s = b (s, ε * χ s) := fun s => by
    rw [hγ'g, ← hb0 s, hge]
    congr 1
    ext <;> simp [hw, ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)]
  have hzero : ∀ {s}, χ s = 0 → γ' s = γ s := fun {s} h => by rw [hval, h, mul_zero, hb0]
  have hPiff : ∀ s, γ' s ∈ P ↔ γ s ∈ P := fun s => by
    refine ⟨fun h => ?_, fun h => by rwa [hzero (hχ0 s h).self_of_nhds]⟩
    obtain ⟨k, hk, hkγ⟩ := hγ'
    obtain ⟨G, G', -, -, hG'G, -, hP', -, hg1⟩ := hk
    have h1 : G' (1, γ' s) = γ' s := by
      conv_lhs => rw [← hP' 1 _ h, hG'G]
    rw [hkγ, ← hg1, hG'G] at h1
    rw [h1, hg1, ← hkγ]
    exact h
  refine ⟨γ', hγ.trans hγ', fun s hs hsP => ?_, fun s hs => ?_⟩
  · -- a meeting outside the pins is on the parallel
    have hs0 : χ s ≠ 0 := fun h => hsP ((hPiff s).2 (by
      by_contra hP'
      rw [hzero h] at hs
      have := (hχ1 s hs hP').self_of_nhds
      rw [h] at this
      exact zero_ne_one this))
    have hs1 : interior (χ ⁻¹' {1}) ∈ 𝓝 (Int.fract s) := by
      by_contra hn
      have hn' : Int.fract s ∉ interior (χ ⁻¹' {1}) := fun h =>
        hn (isOpen_interior.mem_nhds h)
      have hK : Int.fract s ∈ K := ⟨fun h => h.elim (fun h => hs0 (by
        rw [← hχf]; exact interior_subset (s := χ ⁻¹' {0}) h)) hn',
        Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
      have hmem := hρK _ hK (ε * χ s) (by
        rw [abs_mul, abs_of_pos hε0, abs_of_nonneg (hφI _).1]
        exact (mul_le_of_le_one_right hε0.le (hφI _).2).trans hερ.le)
      rw [hbf, ← hval] at hmem
      exact hmem hs
    have hev : ∀ᶠ u in 𝓝 s, γ' u = b (u, ε) := by
      have hshift : Tendsto (fun z : ℝ => z - ⌊s⌋) (𝓝 s) (𝓝 (Int.fract s)) :=
        (continuous_sub_right (⌊s⌋ : ℝ)).tendsto' _ _ rfl
      filter_upwards [hshift.eventually hs1] with u hu
      have hp : Periodic χ 1 := hχp
      have hpu := hp.sub_int_mul_eq (n := ⌊s⌋) (x := u)
      rw [mul_one] at hpu
      rw [hval, ← hpu, show χ (u - ⌊s⌋) = 1 from interior_subset (s := χ ⁻¹' {1}) hu, mul_one]
    obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    exact ⟨i, N.isCrossing_of_isTransverse hb (hεt i) hv hev hi⟩
  · rw [hPiff] at hs
    filter_upwards [hpin s hs, (hχ0 s hs).filter_mono nhdsWithin_le_nhds] with u h1 h2
    rwa [hzero h2]

end Canon.Necklace

end
