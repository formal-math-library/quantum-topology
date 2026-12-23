/-
The pieces of a manifold cut along a connected surface have no involutions.
-/
import Canon.Lemmas.FundamentalGroup.LoopBasis
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold3.Hierarchy.Proofs.First.CutPieces
import Canon.Manifold3.Hierarchy.Proofs.InputPieces
import Canon.Manifold3.TopologicalHaken.Proofs.CollarSide
import Canon.Manifold3.TopologicalHaken.Proofs.Separation
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Split

/-!
# The pieces of a cut have no involutions

Let the fundamental groups of an irreducible compact orientable 3-manifold have no involutions,
and let a connected two-sided surface in it be no sphere.  The pieces left by the band are then
irreducible with boundary, or the band lies in a ball; there it has two sides, of which the inner
one is irreducible and the outer one has its involutions conjugate into the group of the manifold.
In both cases the fundamental groups of the pieces have no involutions.

## Main results

* `NormalSurfaces.Haken.Hierarchy.eq_one_of_mul_self_component`
* `NormalSurfaces.Haken.Hierarchy.exists_sides_in_ball`
* `NormalSurfaces.Haken.Hierarchy.eq_one_of_mul_self_band_compl`
-/

open Set Function Topology Metric

namespace NormalSurfaces.Haken.Hierarchy

/-- Involutions of a space at a point of an open and closed embedded part are those of the part. -/
theorem eq_one_of_mul_self_of_isClopen_range {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] {j : C(Y, X)} (hj : IsEmbedding j) (hr : IsClopen (range j))
    (h : ∀ (y : Y) (p : FundamentalGroup Y y), p * p = 1 → p = 1) {x : X} (hx : x ∈ range j)
    {p : FundamentalGroup X x} (hp : p * p = 1) : p = 1 := by
  obtain ⟨y, rfl⟩ := hx
  have hb := FundamentalGroup.map_bijective_of_isClopen_range j hj hr y
  obtain ⟨q, rfl⟩ := hb.2 p
  rw [h y q (hb.1 (by rw [map_mul, hp, map_one])), map_one]

/-- A part holding a whole component is injective on fundamental groups there. -/
theorem injective_map_of_connectedComponent_subset {M : Type*} [TopologicalSpace M]
    [LocallyConnectedSpace M] {X : Set M} (x : X) (hx : connectedComponent (x : M) ⊆ X) :
    Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(X, M)) x) := by
  set K := connectedComponent (x : M)
  let y : K := ⟨x, mem_connectedComponent⟩
  let i : C(K, X) := ⟨inclusion hx, continuous_inclusion hx⟩
  have hK : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hi := FundamentalGroup.map_bijective_of_isClopen_range i (IsEmbedding.inclusion hx)
    (by
      rw [show range i = range (inclusion hx) from rfl, range_inclusion]
      exact hK.preimage continuous_subtype_val) y
  have hcomp : ∀ p, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(X, M)) x
      (FundamentalGroup.map i y p) =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(K, M)) y p := fun p => by
    induction p using Path.Homotopic.Quotient.ind with | mk γ => rfl
  intro p q hpq
  obtain ⟨p, rfl⟩ := hi.2 p
  obtain ⟨q, rfl⟩ := hi.2 q
  rw [hcomp, hcomp] at hpq
  rw [(FundamentalGroup.map_subtypeVal_bijective_of_isClopen hK y).1 hpq]

/-- In a compact orientable irreducible 3-manifold a component that meets the boundary has no
involutions in its fundamental group. -/
theorem eq_one_of_mul_self_component {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hor : Canon.IsOrientableManifold 3 X) (hirr : Manifold3.IsIrreducible X) {x : X}
    (hb : (connectedComponent x ∩ Canon.manifoldBoundary 3 X).Nonempty)
    {p : FundamentalGroup X x} (hp : p * p = 1) : p = 1 := by
  have := hor.1.locallyPathConnectedSpace
  set K := connectedComponent x
  have hK : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.1.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hopen := hK.2.isOpenEmbedding_subtypeVal
  obtain ⟨z, hz, hzb⟩ := hb
  refine eq_one_of_mul_self_of_isClopen_range
    (j := (⟨Subtype.val, continuous_subtype_val⟩ : C(K, X))) hopen.isEmbedding
    (by simpa using hK) (fun y q hq => eq_one_of_mul_self_piece (hor.of_isOpenEmbedding hopen)
      (hirr.of_isOpenEmbedding_of_isClosed_range hopen (by simpa using hK.1))
      ⟨⟨z, hz⟩, (Canon.mem_manifoldBoundary_subtype_iff hK.2 _).2 hzb⟩ hq)
    ⟨⟨x, mem_connectedComponent⟩, rfl⟩ hp

/-- An odd increasing open embedding of the line in an interval a little wider than the band. -/
theorem exists_squeeze {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ψ : ℝ → ℝ) (a : ℝ), 0 < a ∧ StrictMono ψ ∧ IsOpenEmbedding ψ ∧ ψ a = 1 ∧
      (∀ t, ψ (-t) = -ψ t) ∧ ∀ t, |ψ t| < 1 + δ := by
  set k : ℝ := (1 + δ) * (2 / Real.pi) with hk
  have hk0 : 0 < k := mul_pos (by linarith) (div_pos two_pos Real.pi_pos)
  have hm : StrictMono fun t => k * Real.arctan t := Real.arctan_strictMono.const_mul hk0
  have hkπ : k * (Real.pi / 2) = 1 + δ := by rw [hk]; field_simp
  have h1k : 1 / k < Real.pi / 2 := by rw [div_lt_iff₀ hk0]; linarith
  have h0k : 0 < 1 / k := by positivity
  have ha : k * Real.arctan (Real.tan (1 / k)) = 1 := by
    rw [Real.arctan_tan (by linarith [Real.pi_pos]) h1k]
    field_simp
  refine ⟨fun t => k * Real.arctan t, Real.tan (1 / k),
    Real.tan_pos_of_pos_of_lt_pi_div_two h0k h1k, hm,
    (Homeomorph.mulLeft₀ k hk0.ne').isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding),
    ha, fun t => by simp [Real.arctan_neg], fun t => abs_lt.2 ?_⟩
  constructor <;> nlinarith [Real.arctan_lt_pi_div_two t, Real.neg_pi_div_two_lt_arctan t]

variable {M : Type} [TopologicalSpace M] [CompactSpace M]

omit [CompactSpace M] in
/-- Sides in three-space of which the first holds the outside of a ball, completed in a manifold
with a chart. -/
theorem exists_completed_sides [T2Space M] [ConnectedSpace M]
    {g : EuclideanSpace ℝ (Fin 3) → M} (hg : IsOpenEmbedding g) {O : Set M}
    {P Q : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsClosed P) (hQ : IsClosed Q)
    (hPc : IsConnected P) (hQc : IsConnected Q) (hd : Disjoint P Q)
    (hPQ : ∀ z, z ∈ P ∪ Q ↔ g z ∉ O) (hO : O ⊆ g '' ball 0 1) (hO' : IsOpen O)
    (hout : (ball 0 1)ᶜ ⊆ P) :
    ∃ A, IsClosed A ∧ IsClosed (g '' Q) ∧ IsConnected A ∧ IsConnected (g '' Q) ∧
      Disjoint A (g '' Q) ∧ A ∪ g '' Q = Oᶜ ∧ g '' P ⊆ A ∧ g '' Q ⊆ g '' ball 0 1 := by
  have hQball : Q ⊆ ball 0 1 := fun z hz => by_contra fun h => disjoint_left.1 hd (hout h) hz
  have hQcpt : IsCompact Q :=
    (isCompact_closedBall 0 1).of_isClosed_subset hQ (hQball.trans ball_subset_closedBall)
  have hgP : g '' ball 0 1 ∩ g '' Q = g '' Q := inter_eq_right.2 (image_mono hQball)
  refine ⟨(O ∪ g '' Q)ᶜ, ?_, (hQcpt.image hg.continuous).isClosed, ?_,
    hQc.image _ hg.continuous.continuousOn,
    disjoint_left.2 fun y hy hy' => hy (.inr hy'), ?_, ?_, image_mono hQball⟩
  · rw [isClosed_compl_iff, show O ∪ g '' Q = O ∪ g '' (ball 0 1 \ P) from ?_]
    · exact hO'.union (hg.isOpenMap _ (isOpen_ball.sdiff hP))
    refine Subset.antisymm (union_subset_union_right _ (image_mono fun z hz =>
      ⟨hQball hz, disjoint_right.1 hd hz⟩)) (union_subset subset_union_left ?_)
    rintro _ ⟨z, ⟨-, hzP⟩, rfl⟩
    by_cases h : g z ∈ O
    · exact .inl h
    · exact .inr ⟨z, ((hPQ z).2 h).resolve_left hzP, rfl⟩
  · rw [show (O ∪ g '' Q)ᶜ = (g '' ball 0 1)ᶜ ∪ g '' P from ?_]
    · obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))
        (r := 1)).2 zero_le_one
      have hu' : u ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun h =>
        (mem_ball.1 h).ne (mem_sphere.1 hu)
      refine (isConnected_compl_ball hg).1.union ⟨g u, ?_, u, hout hu', rfl⟩
        (hPc.image _ hg.continuous.continuousOn)
      rwa [mem_compl_iff, hg.injective.mem_set_image]
    ext y
    rw [mem_compl_iff, mem_union, mem_union, mem_compl_iff]
    constructor
    · intro hy
      refine (em (y ∈ g '' ball 0 1)).symm.imp id fun ⟨z, hz, hzy⟩ => ⟨z, ?_, hzy⟩
      exact ((hPQ z).2 fun h => hy (.inl (hzy ▸ h))).resolve_right fun h =>
        hy (.inr ⟨z, h, hzy⟩)
    · rintro (hy | ⟨z, hz, rfl⟩) (h | h)
      · exact hy (hO h)
      · exact hy (image_mono hQball h)
      · exact (hPQ z).1 (.inl hz) h
      · exact disjoint_left.1 hd hz (hg.injective.mem_set_image.1 h)
  · ext y
    simp only [mem_union, mem_compl_iff, not_or]
    refine ⟨?_, fun hy => (em (y ∈ g '' Q)).symm.imp (⟨hy, ·⟩) id⟩
    rintro (hy | ⟨z, hz, rfl⟩)
    · exact hy.1
    · exact (hPQ z).1 (.inr hz)
  · rintro _ ⟨z, hz, rfl⟩ (h | h)
    · exact (hPQ z).1 (.inl hz) h
    · exact disjoint_left.1 hd hz (hg.injective.mem_set_image.1 h)

omit [CompactSpace M] in
/-- Closed sides of a band that hold its two ends hold the collar beyond them. -/
theorem collar_mem_sides_iff (C : Canon.TwoSidedCut M) {A B : Set M} (hA : IsClosed A)
    (hB : IsClosed B) (hd : Disjoint A B)
    (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ) (h1 : ∀ s, C.collar (s, 1) ∈ A)
    (h2 : ∀ s, C.collar (s, -1) ∈ B) :
    (∀ s t, C.collar (s, t) ∈ A ↔ 1 ≤ t) ∧ ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -1 := by
  have hout : ∀ s t, C.collar (s, t) ∈ A ∪ B ↔ t ≤ -1 ∨ 1 ≤ t := fun s t => by
    rw [hun, mem_compl_iff, C.isOpenEmbedding.injective.mem_set_image]
    simp only [mem_prod, mem_univ, true_and, mem_Ioo, not_and_or, not_lt]
  have hseg : ∀ s (J : Set ℝ), IsPreconnected J → (∀ t ∈ J, t ≤ -1 ∨ 1 ≤ t) →
      (fun t => C.collar (s, t)) '' J ⊆ A ∨ (fun t => C.collar (s, t)) '' J ⊆ B :=
    fun s J hJ hsub => isPreconnected_iff_subset_of_disjoint_closed.1
      (hJ.image _ (C.isOpenEmbedding.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn) A B hA hB
      (image_subset_iff.2 fun t ht => (hout s t).2 (hsub t ht))
      (by rw [hd.inter_eq, inter_empty])
  have hpos : ∀ s t, 1 ≤ t → C.collar (s, t) ∈ A := fun s t ht =>
    ((hseg s (Ici 1) isPreconnected_Ici fun r hr => .inr hr).resolve_right fun h =>
      disjoint_left.1 hd (h1 s) (h ⟨1, le_refl (1 : ℝ), rfl⟩)) ⟨t, ht, rfl⟩
  have hneg : ∀ s t, t ≤ -1 → C.collar (s, t) ∈ B := fun s t ht =>
    ((hseg s (Iic (-1)) isPreconnected_Iic fun r hr => .inl hr).resolve_left fun h =>
      disjoint_left.1 hd (h ⟨-1, le_refl (-1 : ℝ), rfl⟩) (h2 s)) ⟨t, ht, rfl⟩
  exact ⟨fun s t => ⟨fun h => ((hout s t).1 (.inl h)).resolve_left fun h' =>
      disjoint_left.1 hd h (hneg s t h'), hpos s t⟩,
    fun s t => ⟨fun h => ((hout s t).1 (.inr h)).resolve_right fun h' =>
      disjoint_left.1 hd (hpos s t h') h, hneg s t⟩⟩

omit [CompactSpace M] in
/-- The sides of a band in a ball: the inner one lies in the ball, the other is connected through
the outside. -/
theorem exists_sides_in_ball [T2Space M] [ConnectedSpace M]
    (C : Canon.TwoSidedCut M) [ConnectedSpace C.surface]
    {g₀ : EuclideanSpace ℝ (Fin 3) → M} (hg₀ : IsOpenEmbedding g₀)
    (hband : C.collar '' (univ ×ˢ Icc (-1) 1) ⊆ range g₀) :
    ∃ (g : EuclideanSpace ℝ (Fin 3) → M) (A B : Set M), IsOpenEmbedding g ∧ IsClosed A ∧
      IsClosed B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ ∧
      C.collar '' (univ ×ˢ Icc (-1) 1) ∪ B ⊆ g '' ball 0 1 ∧
      (((∀ s t, C.collar (s, t) ∈ A ↔ 1 ≤ t) ∧ ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -1) ∨
        ((∀ s t, C.collar (s, t) ∈ B ↔ 1 ≤ t) ∧ ∀ s t, C.collar (s, t) ∈ A ↔ t ≤ -1)) := by
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  -- the band in the unit ball of a chart
  have hK₀ : IsCompact (g₀ ⁻¹' (C.collar '' (univ ×ˢ Icc (-1) 1))) :=
    hg₀.isEmbedding.isCompact_preimage'
      ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous) hband
  obtain ⟨R, hR, hsub⟩ := hK₀.isBounded.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin 3))
  set g := g₀ ∘ Homeomorph.smulOfNeZero R hR.ne' with hg_def
  have hg : IsOpenEmbedding g := hg₀.comp (Homeomorph.isOpenEmbedding _)
  have hgball : g '' ball 0 1 = g₀ '' ball 0 R := by
    rw [hg_def, image_comp]
    congr 1
    show (R • ·) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 = _
    rw [image_smul, _root_.smul_ball hR.ne', smul_zero, mul_one, Real.norm_of_nonneg hR.le]
  have hbandg : C.collar '' (univ ×ˢ Icc (-1) 1) ⊆ g '' ball 0 1 := fun y hy => by
    obtain ⟨z, rfl⟩ := hband hy
    exact hgball ▸ mem_image_of_mem g₀ (hsub hy)
  -- the cut read in three-space, its heights squeezed to those of the band and a little more
  obtain ⟨u, v, hu, hv, hu0, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set C.surface)) (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (hg.isOpen_range.preimage C.isOpenEmbedding.continuous)
    (fun p hp => image_subset_range _ _ (hbandg ⟨p, ⟨mem_univ _, hp.2⟩, rfl⟩))
  obtain ⟨δ, hδ, hδv⟩ := isCompact_Icc.exists_thickening_subset_open hv hv0
  obtain ⟨ψ, a, ha, hψm, hψo, hψa, hψn, hψb⟩ := exists_squeeze (half_pos hδ)
  have hψ0 : ψ 0 = 0 := by
    have h := hψn 0
    rw [neg_zero] at h
    linarith
  have hψv : ∀ t, ψ t ∈ v := fun t => hδv (Metric.mem_thickening_iff.2
    ⟨projIcc (-1) 1 (by norm_num) (ψ t), (projIcc (-1) 1 _ (ψ t)).2, by
      obtain ⟨h1, h2⟩ := abs_lt.1 (hψb t)
      rw [Real.dist_eq, coe_projIcc, abs_lt]
      rcases le_total (ψ t) (-1) with h | h
      · rw [min_eq_right (h.trans (by norm_num)), max_eq_left h]
        constructor <;> linarith
      rcases le_total 1 (ψ t) with h' | h'
      · rw [min_eq_left h', max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        constructor <;> linarith
      · rw [min_eq_right h', max_eq_right h]
        constructor <;> linarith⟩)
  have hSr : C.surface ⊆ range g := fun x hx => image_subset_range _ _
    (hbandg ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, C.collar_zero ⟨x, hx⟩⟩)
  let e : (g ⁻¹' C.surface : Set _) ≃ₜ C.surface :=
    (hg.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr (image_preimage_eq_of_subset hSr))
  let c₀ : (g ⁻¹' C.surface : Set _) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    invFun g (C.collar (e p.1, ψ p.2))
  have hc₀ : ∀ p, g (c₀ p) = C.collar (e p.1, ψ p.2) := fun p =>
    invFun_eq (huv (mk_mem_prod (hu0 (mem_univ _)) (hψv p.2)) :
      C.collar (e p.1, ψ p.2) ∈ range g)
  let C₀ : Canon.TwoSidedCut (EuclideanSpace ℝ (Fin 3)) :=
    { surface := g ⁻¹' C.surface
      collar := c₀
      isCompact := hg.isEmbedding.isCompact_preimage' C.isCompact hSr
      isOpenEmbedding := IsOpenEmbedding.of_comp _ hg (by
        rw [show g ∘ c₀ = fun p => C.collar (e p.1, ψ p.2) from funext hc₀]
        exact C.isOpenEmbedding.comp (e.isOpenEmbedding.prodMap hψo))
      collar_zero := fun s => hg.injective (by
        rw [hc₀, hψ0, C.collar_zero]
        rfl) }
  have : ConnectedSpace C₀.surface := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨A₀, B₀, hA₀, hB₀, hA₀c, hB₀c, hd₀, hun₀, hposA₀, hnegB₀⟩ :=
    exists_shrunk_sides C₀ (fun x ψ' => by
      refine AddMonoidHom.ext fun γ => ?_
      rw [show γ = 0 from Subsingleton.elim (α := FundamentalGroup _ x) _ _, map_zero, map_zero]) ha
  have hmem : ∀ z, z ∈ C₀.collar '' (univ ×ˢ Ioo (-a) a) ↔
      g z ∈ C.collar '' (univ ×ˢ Ioo (-1) 1) := fun z => by
    constructor
    · rintro ⟨⟨s, t⟩, ⟨-, ht1, ht2⟩, rfl⟩
      exact ⟨(e s, ψ t), ⟨mem_univ _, by simpa [hψn, hψa] using hψm ht1,
        by simpa [hψa] using hψm ht2⟩, (hc₀ (s, t)).symm⟩
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩
      obtain ⟨t', rfl⟩ : t ∈ range ψ := mem_range_of_exists_le_of_exists_ge hψo.continuous
        ⟨-a, by rw [hψn, hψa]; exact ht.1.le⟩ ⟨a, by rw [hψa]; exact ht.2.le⟩
      obtain ⟨s', rfl⟩ := e.surjective s
      exact ⟨(s', t'), ⟨mem_univ _, hψm.lt_iff_lt.1 (by rw [hψn, hψa]; exact ht.1),
        hψm.lt_iff_lt.1 (by rw [hψa]; exact ht.2)⟩, hg.injective ((hc₀ (s', t')).trans hst)⟩
  have hOg : C.collar '' (univ ×ˢ Ioo (-1) 1) ⊆ g '' ball 0 1 :=
    (image_mono (prod_mono_right Ioo_subset_Icc_self)).trans hbandg
  have hO := C.isOpenEmbedding.isOpenMap (univ ×ˢ Ioo (-1) 1) (isOpen_univ.prod isOpen_Ioo)
  have hPQ : ∀ z, z ∈ A₀ ∪ B₀ ↔ g z ∉ C.collar '' (univ ×ˢ Ioo (-1) 1) := fun z => by
    rw [hun₀, mem_compl_iff, hmem]
  -- the ends of the band, read in three-space
  have hend : ∀ s, C.collar (s, 1) ∈ g '' A₀ ∧ C.collar (s, -1) ∈ g '' B₀ := fun s => by
    obtain ⟨s, rfl⟩ := e.surjective s
    exact ⟨⟨c₀ (s, a), (hposA₀ s a).2 le_rfl, by rw [hc₀, hψa]⟩,
      ⟨c₀ (s, -a), (hnegB₀ s (-a)).2 le_rfl, by rw [hc₀, hψn, hψa]⟩⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    isConnected_compl_unitBall.isPreconnected A₀ B₀ hA₀ hB₀
    (fun z hz => (hPQ z).2 fun h => hz (hg.injective.mem_set_image.1 (hOg h)))
    (by rw [hd₀.inter_eq, inter_empty]) with hA' | hB'
  · obtain ⟨A, hA, hB, hAc, hBc, hd, hun, hP, hQ⟩ :=
      exists_completed_sides hg hA₀ hB₀ hA₀c hB₀c hd₀ hPQ hOg hO hA'
    exact ⟨g, A, g '' B₀, hg, hA, hB, hAc, hBc, hd, hun, union_subset hbandg hQ,
      .inl (collar_mem_sides_iff C hA hB hd hun (fun s => hP (hend s).1) fun s => (hend s).2)⟩
  · obtain ⟨A, hA, hB, hAc, hBc, hd, hun, hP, hQ⟩ := exists_completed_sides hg hB₀ hA₀ hB₀c hA₀c
      hd₀.symm (fun z => by rw [union_comm]; exact hPQ z) hOg hO hB'
    exact ⟨g, A, g '' A₀, hg, hA, hB, hAc, hBc, hd, hun, union_subset hbandg hQ,
      .inr (collar_mem_sides_iff C hB hA hd.symm ((union_comm _ _).trans hun)
        (fun s => (hend s).1) fun s => hP (hend s).2)⟩

/-- The cut of a band in a ball has no involutions: the inner side is irreducible, and the outer
one has its involutions conjugate into the group of the manifold. -/
theorem eq_one_of_mul_self_engulfed [T2Space M] [ConnectedSpace M]
    (hor : Canon.IsOrientableManifold 3 M)
    (hno : ∀ (x : M) (q : FundamentalGroup M x), q * q = 1 → q = 1) (C : Canon.TwoSidedCut M)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface] [ConnectedSpace C.surface]
    (hsph : IsEmpty (C.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {g : EuclideanSpace ℝ (Fin 3) → M} (hg : IsOpenEmbedding g) {A B X : Set M} (hA : IsClosed A)
    (hB : IsClosed B) (hAc : IsConnected A) (hBc : IsConnected B) (hdis : Disjoint A B)
    (hX : A ∪ B = X) (hun : X = (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ)
    (hposA : ∀ s t, C.collar (s, t) ∈ A ↔ 1 ≤ t)
    (hnegB : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -1)
    (hK : C.collar '' (univ ×ˢ Icc (-1) 1) ∪ B ⊆ g '' ball 0 1)
    (hXor : Canon.IsOrientableManifold 3 X)
    (hXb : ∀ y : X, (connectedComponent y ∩ Canon.manifoldBoundary 3 X).Nonempty)
    {x : X} {p : FundamentalGroup X x} (hp : p * p = 1) : p = 1 := by
  subst hX
  -- the two sides are open and closed in the cut
  have hopen : ∀ P Q : Set M, IsClosed P → IsClosed Q → Disjoint P Q → ∀ h : P ⊆ A ∪ B,
      A ∪ B ⊆ P ∪ Q → IsClopen (range (inclusion h)) := fun P Q hP hQ hd h hcov => by
    rw [range_inclusion]
    refine ⟨hP.preimage continuous_subtype_val, ?_⟩
    convert hQ.isOpen_compl.preimage
      (continuous_subtype_val : Continuous ((↑) : ↥(A ∪ B) → M)) using 1
    ext y
    exact ⟨fun hy => disjoint_left.1 hd hy, fun hy => (hcov y.2).resolve_right hy⟩
  have hclA := hopen A B hA hB hdis subset_union_left subset_rfl
  have hclB := hopen B A hB hA hdis.symm subset_union_right (union_comm A B).subset
  have hemb : ∀ P : Set M, ∀ h : P ⊆ A ∪ B, IsClopen (range (inclusion h)) →
      IsOpenEmbedding (inclusion h) := fun P h hr => ⟨IsEmbedding.inclusion h, hr.2⟩
  have hjA := hemb A subset_union_left hclA
  have hjB := hemb B subset_union_right hclB
  have : Nonempty A := hAc.nonempty.to_subtype
  have : Nonempty B := hBc.nonempty.to_subtype
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 hAc
  have : ConnectedSpace B := isConnected_iff_connectedSpace.1 hBc
  have horA := hXor.of_isOpenEmbedding hjA
  have horB := hXor.of_isOpenEmbedding hjB
  rcases x.2 with hxA | hxB
  · refine eq_one_of_mul_self_of_isClopen_range
      (j := ⟨inclusion _, continuous_inclusion (subset_union_left : A ⊆ A ∪ B)⟩)
      hjA.isEmbedding hclA
      (fun y q hq => ?_) ⟨⟨x, hxA⟩, rfl⟩ hp
    obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace
      (TopManifold.IsTopologicalManifold.ofOther hor.1)
    let := cs
    obtain ⟨x₁, U, -, -, -, j, -, -, -, -, hconj⟩ := exists_split_of_engulfed C hsph hg one_pos
      hA hAc horA.1 hB hBc.isPreconnected hdis hun hposA hnegB hK
    have := horA.1.locallyPathConnectedSpace
    have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    let φ := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x₁
    obtain ⟨h, b, hb, hφ⟩ := hconj (φ q) (by rw [← map_mul, hq, map_one])
    rw [hno _ b hb, map_one, mul_one, mul_inv_cancel] at hφ
    exact φ.injective (hφ.trans (map_one φ).symm)
  · refine eq_one_of_mul_self_of_isClopen_range
      (j := ⟨inclusion _, continuous_inclusion (subset_union_right : B ⊆ A ∪ B)⟩)
      hjB.isEmbedding hclB
      (fun y q hq => ?_) ⟨⟨x, hxB⟩, rfl⟩ hp
    refine eq_one_of_mul_self_piece horB
      (isIrreducible_of_engulfed C horB.1 hg one_pos hA hAc.isPreconnected hdis hun hposA hnegB
        hK).toManifold3 ?_ hq
    obtain ⟨z, hz, hzb⟩ := hXb (inclusion subset_union_right y)
    obtain ⟨w, rfl⟩ := hclB.connectedComponent_subset ⟨y, rfl⟩ hz
    exact ⟨w, (Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hjB w).1 hzb⟩

/-- In a connected manifold the pieces of a cut along a connected surface, no sphere, have no
involutions. -/
theorem eq_one_of_mul_self_band_compl_of_connected [ConnectedSpace M]
    (hor : Canon.IsOrientableManifold 3 M) (hirr : Manifold3.IsIrreducible M)
    (hno : ∀ (x : M) (q : FundamentalGroup M x), q * q = 1 → q = 1) (C : Canon.TwoSidedCut M)
    (hconn : IsConnected C.surface) (hS : TopManifold.IsProperSubmanifold 3 2 C.surface)
    (hsph : IsEmpty (C.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {x : ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ}
    {p : FundamentalGroup (↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ) x} (hp : p * p = 1) : p = 1 := by
  have := hor.1.1
  have := hor.1.2
  have := hor.1.locallyPathConnectedSpace
  have hM := TopManifold.IsTopologicalManifold.ofOther hor.1
  have hS2 := hS.isTopologicalManifold hM
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hband : ∀ J : Set ℝ, C.collar '' (univ ×ˢ J) = C.collar '' {q | q.2 ∈ J} := fun J =>
    congrArg (C.collar '' ·) (Set.ext fun q => by simp)
  have hcut : Manifold3.IsCutAlong C.surface (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ :=
    hband (Ioo (-1) 1) ▸ isCutAlong_of_collar C.isOpenEmbedding C.collar_zero (by
      rw [← hband]
      exact ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed)
  have hXor := isOrientableManifold_of_isCutAlong hor hS2 hcut
  have : CompactSpace ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ := isCompact_iff_compactSpace.1
    (C.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl.isCompact
  obtain ⟨s, hs⟩ := hconn.nonempty
  have hXb : ∀ y : ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ,
      (connectedComponent y ∩ Canon.manifoldBoundary 3 _).Nonempty := fun y =>
    nonempty_component_inter_boundary hor.1 hS2 hcut y
      ⟨s, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, .inl hs⟩
  rcases isIrreducible_compl_band_or_subset_ball hor.1 hirr hconn.isPreconnected
    C.isOpenEmbedding with hX | ⟨f, hf, hfo, hin⟩
  · rw [← hband] at hX
    exact eq_one_of_mul_self_component hXor hX (hXb x) hp
  rw [← hband] at hin
  let g₀ := f ∘ (fun v => ⟨v, ball_subset_closedBall v.2⟩ : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∘ Homeomorph.unitBall
  have hrange : range g₀ = f '' {v | ‖(v : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
    rw [range_comp, range_comp, Homeomorph.range_coe, image_univ]
    congr 1
    ext v
    exact ⟨by rintro ⟨w, rfl⟩; exact mem_ball_zero_iff.1 w.2,
      fun hv => ⟨⟨v, mem_ball_zero_iff.2 hv⟩, rfl⟩⟩
  have hg₀ : IsOpenEmbedding g₀ :=
    ⟨hf.comp ((IsEmbedding.inclusion ball_subset_closedBall).comp Homeomorph.unitBall.isEmbedding),
      hrange ▸ hfo⟩
  -- the surface is closed, as it lies in the open ball
  have hS0 : Canon.manifoldInterior 2 C.surface = univ := eq_univ_of_forall fun z => by
    by_contra hz
    obtain ⟨v, hv⟩ := (hrange.symm.subset (hin ⟨(z, 0), by norm_num, C.collar_zero z⟩) :
      (z : M) ∈ range g₀)
    have hb : (z : M) ∈ Canon.manifoldBoundary 3 M := by
      rw [← hM.boundary_eq_other, ← hS.mem_boundary_subtype_iff z, hS2.boundary_eq_other]
      exact hz
    rw [← hv, Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hg₀] at hb
    exact hb (Canon.manifoldInterior_eq_univ_of_chartedSpace.symm.subset (mem_univ v))
  choose ch hch using fun z : C.surface =>
    (hS0.symm.subset (mem_univ z) : z ∈ Canon.manifoldInterior 2 C.surface)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface :=
    { atlas := range ch, chartAt := ch, mem_chart_source := hch,
      chart_mem_atlas := fun z => mem_range_self z }
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨g, A, B, hg, hA, hB, hAc, hBc, hd, hun, hK, h⟩ :=
    exists_sides_in_ball C hg₀ (hin.trans hrange.symm.subset)
  rcases h with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
  · exact eq_one_of_mul_self_engulfed hor hno C hsph hg hA hB hAc hBc hd hun rfl hpos hneg hK
      hXor hXb hp
  · let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (reverseCut C).surface :=
      inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface)
    have : ConnectedSpace (reverseCut C).surface := inferInstanceAs (ConnectedSpace C.surface)
    refine eq_one_of_mul_self_engulfed hor hno (reverseCut C) hsph hg hA hB hAc hBc hd hun ?_
      (fun s t => (hpos s (-t)).trans neg_le_neg_iff) (fun s t => (hneg s (-t)).trans le_neg)
      ?_ hXor hXb hp
    · rw [image_reverseCut, neg_Ioo, neg_neg]
    · rwa [image_reverseCut, neg_Icc, neg_neg]

/-- **The pieces of a cut have no involutions.** -/
theorem eq_one_of_mul_self_band_compl (hor : Canon.IsOrientableManifold 3 M)
    (hirr : Manifold3.IsIrreducible M)
    (hno : ∀ (x : M) (g : FundamentalGroup M x), g * g = 1 → g = 1)
    (C : Canon.TwoSidedCut M) (hconn : IsConnected C.surface)
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface)
    (hsph : IsEmpty (C.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (x : ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ)
    (g : FundamentalGroup (↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ) x) (hg : g * g = 1) : g = 1 := by
  have := hor.1.locallyPathConnectedSpace
  set K := connectedComponent (x : M)
  have hK : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hconn
  have hcol : IsPreconnected (range C.collar) := isPreconnected_range C.isOpenEmbedding.continuous
  by_cases hoff : Disjoint K (range C.collar)
  · refine (injective_map_of_connectedComponent_subset x fun y hy hyO =>
      disjoint_left.1 hoff hy (image_subset_range _ _ hyO)) ((hno _ _ ?_).trans (map_one _).symm)
    rw [← map_mul, hg, map_one]
  have hrange : range C.collar ⊆ K := hcol.subset_isClopen hK (by
    rw [inter_comm]
    exact not_disjoint_iff_nonempty_inter.1 hoff)
  have hSK : C.surface ⊆ K := C.surface_subset_range.trans hrange
  have hopen := hK.2.isOpenEmbedding_subtypeVal
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.1.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let e : ((↑) ⁻¹' C.surface : Set K) ≃ₜ C.surface :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (image_preimage_eq_of_subset (by rwa [Subtype.range_coe])))
  let C' : Canon.TwoSidedCut K :=
    { surface := (↑) ⁻¹' C.surface
      collar := fun q => ⟨C.collar (e q.1, q.2), hrange (mem_range_self _)⟩
      isCompact := IsEmbedding.subtypeVal.isCompact_preimage' C.isCompact
        (by rwa [Subtype.range_coe])
      isOpenEmbedding := IsOpenEmbedding.of_comp _ hopen
        (C.isOpenEmbedding.comp (e.isOpenEmbedding.prodMap IsOpenEmbedding.id))
      collar_zero := fun s => Subtype.ext ((C.collar_zero _).trans rfl) }
  have hconn' : IsConnected C'.surface := isConnected_iff_connectedSpace.2
    (e.symm.surjective.connectedSpace e.symm.continuous)
  have hS' : TopManifold.IsProperSubmanifold 3 2 C'.surface :=
    TopManifold.IsProperSubmanifold.of_image_of_isOpenEmbedding (f := ((↑) : K → M)) (by
      rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]) hopen
  have hband : ∀ y : K, (y : M) ∈ C.collar '' (univ ×ˢ Ioo (-1) 1) ↔
      y ∈ C'.collar '' (univ ×ˢ Ioo (-1) 1) := fun y => by
    constructor
    · rintro ⟨⟨s, t⟩, ht, hst⟩
      refine ⟨(e.symm s, t), ⟨mem_univ _, ht.2⟩, Subtype.ext ?_⟩
      show C.collar (e (e.symm s), t) = y
      rw [e.apply_symm_apply, hst]
    · rintro ⟨⟨s, t⟩, ht, rfl⟩
      exact ⟨(e s, t), ⟨mem_univ _, ht.2⟩, rfl⟩
  let j : C(↥(C'.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ, ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ) :=
    ⟨fun y => ⟨(y : K), fun h => y.2 ((hband y).1 h)⟩, by fun_prop⟩
  refine eq_one_of_mul_self_of_isClopen_range (j := j) ?_ ?_ (fun y q hq =>
    eq_one_of_mul_self_band_compl_of_connected (hor.of_isOpenEmbedding hopen)
      (hirr.of_isOpenEmbedding_of_isClosed_range hopen (by simpa using hK.1))
      (fun z r hr => (FundamentalGroup.map_subtypeVal_bijective_of_isClopen hK z).1
        ((hno _ _ (by rw [← map_mul, hr, map_one])).trans (map_one _).symm))
      C' hconn' hS' ⟨fun φ => hsph.false (e.symm.trans φ)⟩ hq)
    ⟨⟨⟨x, mem_connectedComponent⟩, fun h => x.2 ((hband _).2 h)⟩, rfl⟩ hg
  · refine (IsEmbedding.subtypeVal.of_comp_iff (f := j)).1 ?_
    exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
      IsEmbedding (((↑) : K → M) ∘ ((↑) : ↥(C'.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ → K)))
  · convert hK.preimage continuous_subtype_val using 1
    refine Subset.antisymm (range_subset_iff.2 fun y => y.1.2) fun y hy => ?_
    exact ⟨⟨⟨y, hy⟩, fun h => y.2 ((hband _).2 h)⟩, rfl⟩

end NormalSurfaces.Haken.Hierarchy
