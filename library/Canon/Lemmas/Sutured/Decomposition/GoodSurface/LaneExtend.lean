/-
A lane is extended along a path in the boundary to the next wall.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.BoundaryMotion
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.LaneJoin

/-!
# Extending a lane to the next wall

Let a lane end just beyond a wall, and let a path of the boundary which avoids the walls and the
earlier part of the lane lead from there to the near side of a box about the next wall.  Dragging
the end of the lane along the last piece of the path leaves everything else of importance fixed,
and brings it into the square of the box from inside, so that it can be joined to the box.

## Main results

* `Sutured.GoodSurface.exists_extend`: the extended lane.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {L B : EuclideanHalfSpace 3 → M} {A T : ℝ}

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem continuous_axisPoint : Continuous fun v : ℝ => point 0 0 v :=
  continuous_point.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem IsLaneOn.continuousOn_axis (hL : IsLaneOn L A T) :
    ContinuousOn (fun v => L (point 0 0 v)) (Icc A T) := fun v hv =>
  ((hL.smooth v hv).self_of_nhds.continuousAt.comp
    (f := fun w : ℝ => point 0 0 w) continuous_axisPoint.continuousAt).continuousWithinAt

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem IsLaneOn.axis_mem_boundary (hL : IsLaneOn L A T) {v : ℝ} (hv : v ∈ Icc A T) :
    L (point 0 0 v) ∈ (𝓡∂ 3).boundary M :=
  (hL.boundary v hv).self_of_nhds (by simp)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A diffeomorphism carries lanes to lanes. -/
theorem IsLaneOn.diffeomorph_comp (hL : IsLaneOn L A T) (Φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) :
    IsLaneOn (Φ ∘ L) A T where
  smooth v hv := (hL.smooth v hv).mono fun x hx => Φ.contMDiff.contMDiffAt.comp x hx
  boundary v hv := (hL.boundary v hv).mono fun x hx h0 => by
    by_contra hb
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((Φ.isLocalDiffeomorph (L x)).isInteriorPoint_iff (by simp)).2
        (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 hb)) (hx h0)
  bijective v hv := by
    rw [mfderiv_comp _ (Φ.contMDiff.mdifferentiable (by simp) _)
      ((hL.smooth v hv).self_of_nhds.mdifferentiableAt (by simp))]
    exact ((Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (hL.bijective v hv)
  injOn := fun v hv w hw h => hL.injOn hv hw (Φ.injective h)

variable [CompactSpace M] [T2Space M]

/-- **The extension.** -/
theorem exists_extend {p₀ e ρ : ℝ} {K : Set M} (hL : IsLaneOn L A (p₀ + e)) (hB : IsBox B)
    (hA : A ≤ p₀) (he : 0 < e) (hρ : 0 < ρ) (hK : IsClosed K)
    (hQ : ∀ᶠ q : ℝ × ℝ in 𝓝 0, B (point 0 q.1 q.2) ∈ K ↔ q.2 = 0)
    (hseg : ∀ v ∈ Icc A (p₀ + e), L (point 0 0 v) ∈ K → v ≤ p₀)
    (hne : ∀ v ∈ Icc A (p₀ + e), L (point 0 0 v) ≠ B (point 0 0 0))
    (hpath : ∀ᶠ v in 𝓝[>] p₀, ∀ᶠ b in 𝓝[<] (0 : ℝ),
      JoinedIn ((𝓡∂ 3).boundary M \ (K ∪ (fun w => L (point 0 0 w)) '' Icc A p₀))
        (L (point 0 0 v)) (B (point 0 0 b))) :
    ∃ (L' : EuclideanHalfSpace 3 → M) (p₁ η θ s : ℝ), p₀ < p₁ ∧ 0 < η ∧ η ≤ ρ ∧ |θ| < η ∧
      s ≠ 0 ∧ IsLaneOn L' A (p₁ + η) ∧ (∀ v ∈ Icc A p₀, L' =ᶠ[𝓝 (point 0 0 v)] L) ∧
      (∀ᶠ x in 𝓝 (point 0 0 p₁), L' x = B (point (x.1 0) (θ + s * x.1 1) (x.1 2 - p₁))) ∧
      (∀ v, p₁ ≤ v → v ≤ p₁ + η → L' (point 0 0 v) = B (point 0 θ (v - p₁))) ∧
      ∀ v ∈ Ioc p₀ (p₁ + η), L' (point 0 0 v) ∈ K → v = p₁ := by
  set ax : ℝ → M := fun w => L (point 0 0 w) with hax
  set sq : ℝ × ℝ → M := fun q => B (point 0 q.1 q.2) with hsq
  have hsqc : Continuous sq :=
    hB.contMDiff.continuous.comp (continuous_point.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  have hsqb : ∀ q, sq q ∈ (𝓡∂ 3).boundary M := fun q => hB.boundary _ (by simp)
  have hsqi : Injective sq := fun q q' h => by
    have h' := congrArg Subtype.val (hB.isOpenEmbedding.injective h)
    simp only [val_point] at h'
    exact Prod.ext (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h')
      (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h')
  have haxc := hL.continuousOn_axis
  have hPc : IsCompact (ax '' Icc A (p₀ + e)) := isCompact_Icc.image_of_continuousOn haxc
  -- a square about the wall which the lane avoids
  obtain ⟨r, hr, hrρ, hsquare⟩ : ∃ r > 0, r ≤ ρ ∧ ∀ q : ℝ × ℝ, |q.1| ≤ r → |q.2| ≤ r →
      (sq q ∈ K ↔ q.2 = 0) ∧ sq q ∉ ax '' Icc A (p₀ + e) := by
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 0, (sq q ∈ K ↔ q.2 = 0) ∧ sq q ∉ ax '' Icc A (p₀ + e) := by
      refine hQ.and (hsqc.continuousAt.preimage_mem_nhds (hPc.isClosed.isOpen_compl.mem_nhds ?_))
      rintro ⟨v, hv, h⟩
      exact hne v hv h
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
    refine ⟨min r ρ, lt_min hr hρ, min_le_right _ _, fun q h1 h2 => hball ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    exact max_le (h1.trans (min_le_left _ _)) (h2.trans (min_le_left _ _))
  -- the path, and a lower square which it avoids
  obtain ⟨s₀, hs₀, hs₀p⟩ : ∃ s₀, (∀ᶠ b in 𝓝[<] (0 : ℝ),
      JoinedIn ((𝓡∂ 3).boundary M \ (K ∪ ax '' Icc A p₀)) (ax s₀) (sq (0, b))) ∧
      s₀ ∈ Ioo p₀ (p₀ + e) := (hpath.and (Ioo_mem_nhdsGT (by linarith))).exists
  obtain ⟨b, hjoin, hb⟩ : ∃ b, JoinedIn ((𝓡∂ 3).boundary M \ (K ∪ ax '' Icc A p₀))
      (ax s₀) (sq (0, b)) ∧ b ∈ Ioo (-r) 0 :=
    (hs₀.and (Ioo_mem_nhdsLT (by linarith))).exists
  obtain ⟨γ, hγ⟩ := hjoin
  obtain ⟨δ, hδ, hδb, hδγ⟩ : ∃ δ > 0, δ < -b ∧
      ∀ q : ℝ × ℝ, |q.1| ≤ r → |q.2| ≤ δ → sq q ∉ range γ := by
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ u ∈ Icc (-r) r, ∀ h ∈ Icc (-|δ|) |δ|, sq (u, h) ∉ range γ := by
      have h0 : ∀ u ∈ Icc (-r) r, sq (u, 0) ∉ range γ := fun u hu ⟨t, ht⟩ =>
        (hγ t).2 (Or.inl (ht ▸ ((hsquare (u, 0) (abs_le.2 hu) (by simp [hr.le])).1.2 rfl)))
      have hne' : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ u ∈ Icc (-r) r, sq (u, h) ∉ range γ := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
        exact ((hsqc.comp continuous_swap).continuousAt (x := ((0 : ℝ), u))).preimage_mem_nhds
          ((isCompact_range γ.continuous).isClosed.isOpen_compl.mem_nhds (x := sq (u, 0)) (h0 u hu))
      obtain ⟨m, hm, hball⟩ := Metric.eventually_nhds_iff.1 hne'
      filter_upwards [continuous_abs.continuousAt.eventually
        (gt_mem_nhds (show |(0 : ℝ)| < m by simpa using hm))] with δ hδ u hu h hh
      exact hball (by rw [Real.dist_eq, sub_zero]; exact (abs_le.2 hh).trans_lt hδ) u hu
    obtain ⟨δ, hδ, hδ'⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < -b by linarith [hb.2]))).exists
    refine ⟨δ, hδ'.1, hδ'.2, fun q h1 h2 => ?_⟩
    exact hδ q.1 (abs_le.1 h1) q.2 (by rw [abs_of_pos hδ'.1]; exact abs_le.1 h2)
  have hδr : δ ≤ r := by linarith [hb.1]
  set b₁ : ℝ := -δ / 2 with hb₁
  set b₀ : ℝ := -(3 * δ / 4) with hb₀
  set Cq : Set (ℝ × ℝ) := (Icc (-δ) δ ×ˢ Icc b₀ δ) ∩ {q | δ / 2 ≤ |q.1| ∨ 0 ≤ q.2} with hCq
  have hCqc : IsCompact Cq := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst.abs).union
      (isClosed_le continuous_const continuous_snd))
  have hCsub : ∀ q ∈ Cq, |q.1| ≤ r ∧ |q.2| ≤ δ := fun q hq => by
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hq
    exact ⟨abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩,
      abs_le.2 ⟨by linarith, h3⟩⟩
  -- the path, continued vertically into the lower square
  obtain ⟨γ', hγ'⟩ : JoinedIn ((𝓡∂ 3).boundary M \ (K ∪ ax '' Icc A p₀ ∪ sq '' Cq))
      (ax s₀) (sq (0, b₁)) := by
    refine JoinedIn.trans ⟨γ, fun t => ⟨(hγ t).1, ?_⟩⟩ (JoinedIn.ofLine
      (f := fun t => sq (0, (1 - t) * b + t * b₁))
      (hsqc.comp (continuous_const.prodMk (by fun_prop))).continuousOn (by simp) (by simp) ?_)
    · rintro (h | ⟨q, hq, h⟩)
      · exact (hγ t).2 h
      · exact hδγ q (hCsub q hq).1 (hCsub q hq).2 ⟨t, h.symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      set h := (1 - t) * b + t * b₁
      have hb1 : b ≤ b₁ := by linarith
      have hh : b ≤ h ∧ h ≤ b₁ := by constructor <;> nlinarith [ht.1, ht.2]
      obtain ⟨hKiff, hP⟩ := hsquare (0, h) (by simpa using hr.le)
        (abs_le.2 ⟨by linarith [hb.1], by linarith⟩)
      refine ⟨hsqb _, ?_⟩
      rintro ((hk | ⟨v, hv, he'⟩) | ⟨q, hq, he'⟩)
      · linarith [show h = 0 from hKiff.1 hk]
      · exact hP ⟨v, ⟨hv.1, by linarith [hv.2]⟩, he'⟩
      · obtain rfl := hsqi he'
        obtain ⟨-, h1 | h1⟩ := hq
        · simp at h1; linarith
        · simp at h1; linarith
  -- the last moment on the stub of the lane
  set S : Set unitInterval := γ' ⁻¹' (ax '' Icc p₀ s₀) with hS
  have hstub : Icc p₀ s₀ ⊆ Icc A (p₀ + e) := Icc_subset_Icc hA hs₀p.2.le
  have hSc : IsCompact S :=
    ((isCompact_Icc.image_of_continuousOn (haxc.mono hstub)).isClosed.preimage
      γ'.continuous).isCompact
  obtain ⟨t₀, ⟨a, haI, hat⟩, ht₀⟩ :=
    hSc.exists_isGreatest ⟨0, s₀, ⟨hs₀p.1.le, le_rfl⟩, γ'.source.symm⟩
  have hap : p₀ < a := lt_of_le_of_ne haI.1 fun h =>
    (hγ' t₀).2 (Or.inl (Or.inr ⟨a, ⟨h ▸ hA, h.ge⟩, hat⟩))
  set a₀ : ℝ := (p₀ + a) / 2 with ha₀
  set O : Set M := (K ∪ ax '' Icc A a₀ ∪ sq '' Cq)ᶜ with hO
  have hA0 : Icc A a₀ ⊆ Icc A (p₀ + e) :=
    Icc_subset_Icc le_rfl (by linarith [haI.2, hs₀p.2])
  have hOo : IsOpen O := ((hK.union
    (isCompact_Icc.image_of_continuousOn (haxc.mono hA0)).isClosed).union
      (hCqc.image hsqc).isClosed).isOpen_compl
  have hsfx : ∀ t, t₀ ≤ t → γ' t ∈ O ∧ γ' t ∈ (𝓡∂ 3).boundary M := by
    intro t ht
    refine ⟨?_, (hγ' t).1⟩
    rintro ((hk | ⟨v, hv, hv'⟩) | hC)
    · exact (hγ' t).2 (Or.inl (Or.inl hk))
    · rcases le_or_gt v p₀ with h | h
      · exact (hγ' t).2 (Or.inl (Or.inr ⟨v, ⟨hv.1, h⟩, hv'⟩))
      · have hts : t = t₀ := le_antisymm (ht₀ ⟨v, ⟨h.le, by linarith [hv.2, haI.2]⟩, hv'⟩) ht
        subst hts
        have : v = a := hL.injOn ⟨hv.1, by linarith [hv.2, haI.2, hs₀p.2]⟩
          ⟨by linarith, by linarith [haI.2, hs₀p.2]⟩ (hv'.trans hat.symm)
        linarith [hv.2]
    · exact (hγ' t).2 (Or.inr hC)
  -- the component in which the end is dragged
  have haA : a ∈ Icc A (p₀ + e) := ⟨by linarith, by linarith [haI.2, hs₀p.2]⟩
  set U : Set ((𝓡∂ 3).boundary M) := Subtype.val ⁻¹' O
  set x₀ : (𝓡∂ 3).boundary M := ⟨ax a, hL.axis_mem_boundary haA⟩
  set x₁ : (𝓡∂ 3).boundary M := ⟨sq (0, b₁), hsqb _⟩
  have : LocallyConnectedSpace ((𝓡∂ 3).boundary M) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hUo : IsOpen U := hOo.preimage continuous_subtype_val
  have hsuf : IsPreconnected (Subtype.val ⁻¹' (γ' '' Ici t₀) : Set ((𝓡∂ 3).boundary M)) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset (by
      rintro _ ⟨t, ht, rfl⟩; exact Subtype.range_coe ▸ (hsfx t ht).2)]
    exact isPreconnected_Ici.image _ γ'.continuous.continuousOn
  have hx₀ : x₀ ∈ (Subtype.val ⁻¹' (γ' '' Ici t₀) : Set _) := ⟨t₀, self_mem_Ici, hat.symm⟩
  have hx₁ : x₁ ∈ (Subtype.val ⁻¹' (γ' '' Ici t₀) : Set _) :=
    ⟨1, t₀.2.2, γ'.target⟩
  have hsufU : (Subtype.val ⁻¹' (γ' '' Ici t₀) : Set ((𝓡∂ 3).boundary M)) ⊆ U := by
    rintro x ⟨t, ht, hx⟩
    show x.1 ∈ O
    exact hx ▸ (hsfx t ht).1
  obtain ⟨G, ⟨hGs, hG0, C, hC, hCO, hfix⟩, -, hG1, -, -⟩ :=
    exists_boundaryDrag (W := connectedComponentIn U x₀) hUo.connectedComponentIn
      isPreconnected_connectedComponentIn (mem_connectedComponentIn (hsufU hx₀))
      (hsuf.subset_connectedComponentIn hx₀ hsufU hx₁) hOo
      (image_subset_iff.2 (connectedComponentIn_subset _ _))
  have hfixO : ∀ x ∉ O, G 1 x = x := fun x hx => hfix 1 x fun h => hx (hCO h)
  -- join the dragged lane
  have hL₁ : IsLaneOn (G 1 ∘ L) A a := (hL.mono le_rfl haA.2).diffeomorph_comp (G 1)
  obtain ⟨L', c, d, p₁, θ, s, hac, hcd, hdp, hθ, hs, hlane, hnear, hfar, hbetween⟩ :=
    exists_join hL₁ hB (a₀ := a₀) (η := δ) (b₀ := b₀) (b₁ := b₁) (by linarith) (by linarith) hδ
      (by linarith) (by linarith) hG1 (fun v hv u h hu hh he' => by
        rw [show (G 1 ∘ L) (point 0 0 v) = ax v from hfixO _ fun h =>
          h (Or.inl (Or.inr ⟨v, hv, rfl⟩))] at he'
        exact (hsquare (u, h) (hu.trans hδr)
          (abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩)).2 ⟨v, hA0 hv, he'⟩)
      (fun v hv u h hu hh he' => by
        by_contra hn
        have hC : sq (u, h) ∈ sq '' Cq := by
          refine mem_image_of_mem _ ⟨⟨abs_le.1 hu, hh⟩, ?_⟩
          by_contra hn'
          simp only [mem_ofPred_eq, not_or, not_le] at hn'
          exact hn hn'
        have hq : ax v = sq (u, h) := (G 1).injective
          (he'.trans (hfixO _ fun h => h (Or.inr hC)).symm)
        exact (hsquare (u, h) (hu.trans hδr)
          (abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩)).2 ⟨v, ⟨hv.1, hv.2.trans haA.2⟩, hq⟩)
  have hc0 : p₀ < c := by linarith
  have hold : ∀ v ∈ Icc A p₀, L' =ᶠ[𝓝 (point 0 0 v)] L := by
    intro v hv
    have hv' : v ∈ Icc A (p₀ + e) := ⟨hv.1, by linarith [hv.2]⟩
    have h1 : ∀ᶠ x in 𝓝 (point 0 0 v), L x ∉ C :=
      (hL.smooth v hv').self_of_nhds.continuousAt.preimage_mem_nhds
        (hC.isClosed.isOpen_compl.mem_nhds fun h =>
          hCO h (Or.inl (Or.inr ⟨v, ⟨hv.1, by linarith [hv.2]⟩, rfl⟩)))
    have h2 : ∀ᶠ x in 𝓝 (point 0 0 v), x.1 2 < c :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val).continuousAt.eventually (gt_mem_nhds (by simp; linarith [hv.2]))
    filter_upwards [h1, h2] with x hx hx'
    rw [hnear x hx']
    exact hfix 1 _ hx
  refine ⟨L', p₁, δ, θ, s, by linarith, hδ, hδr.trans hrρ, hθ, hs, hlane, hold, ?_,
    fun v hv1 _ => ?_, ?_⟩
  · filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      continuous_subtype_val).continuousAt.eventually
        (lt_mem_nhds (show d < (point 0 0 p₁).1 2 by simpa using hdp))] with x hx
    exact hfar x hx
  · rw [hfar _ (by simp; linarith)]
    simp
  · intro v hv hK'
    rcases lt_trichotomy v p₁ with h | h | h
    · exfalso
      rcases hbetween v (by linarith [hv.1]) h with ⟨w, hw, he'⟩ | ⟨u, h', hu, hb0, hb', he'⟩
      · rw [he'] at hK'
        have hw' : G 1 (ax w) ∈ K := hK'
        have hKw : ax w = G 1 (ax w) := (G 1).injective
          (hfixO _ fun h => h (Or.inl (Or.inl hw'))).symm
        have hwp : w ≤ p₀ := hseg w ⟨hw.1, hw.2.trans haA.2⟩ (show ax w ∈ K by rw [hKw]; exact hw')
        have hLw : L' (point 0 0 w) = ax w := (hold w ⟨hw.1, hwp⟩).self_of_nhds
        have : v = w := hlane.injOn ⟨by linarith [hv.1], hv.2⟩ ⟨hw.1, by linarith [hv.1, hv.2]⟩
          (he'.trans (hKw.symm.trans hLw.symm))
        linarith [hv.1]
      · rw [he'] at hK'
        exact hb'.ne ((hsquare (u, h') (hu.le.trans hδr)
          (abs_le.2 ⟨by linarith, by linarith⟩)).1.1 hK')
    · exact h
    · rw [hfar _ (by simp; linarith)] at hK'
      have := (hsquare (θ, v - p₁) (hθ.le.trans hδr)
        (abs_le.2 ⟨by linarith, by linarith [hv.2]⟩)).1.1 (by simpa [hsq] using hK')
      simp at this
      linarith

end Sutured.GoodSurface
