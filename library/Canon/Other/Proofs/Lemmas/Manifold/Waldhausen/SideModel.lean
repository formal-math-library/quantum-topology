import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Compressing.SlabHeight
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.OpenImage
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageCut

/-!
# Side models of irreducible manifolds with boundary

A compact orientable irreducible manifold with non-empty boundary is, after an open collar has
been attached and a smooth structure chosen in which a level of the collar is smooth, a compact
side in an oriented smooth manifold without boundary. That manifold is homeomorphic to the
interior, so smooth spheres bound smooth balls in it and in the open side, and it retracts to the
side. If the boundary is π₁-injective, discs retreat from the side into its edge.

## Main results

* `Canon.IsIrreducible.isIrreducible_manifoldInterior`
* `Canon.IsIrreducible.exists_sideModel`
* `Canon.IsHaken.exists_sideModel`
-/

noncomputable section

open Set Metric Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The interior of an irreducible manifold is irreducible: a ball whose rim is in the interior
lies in the interior. -/
theorem IsIrreducible.isIrreducible_manifoldInterior {M : Type*} [TopologicalSpace M]
    (h : IsIrreducible M) :
    IsIrreducible (manifoldInterior 3 M) := by
  have hv : IsOpenEmbedding (Subtype.val : manifoldInterior 3 M → M) :=
    isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  refine ⟨h.1.of_isOpenEmbedding hv, fun S hS hc => ?_⟩
  obtain ⟨d, hd, hd0⟩ := hc
  let ι : S ≃ₜ ↥(Subtype.val '' S) := IsEmbedding.subtypeVal.homeomorphImage S
  obtain ⟨f, hf, hfS⟩ := h.2 (Subtype.val '' S) ⟨ι.symm.trans hS.some⟩
    ⟨fun p => (d (ι.symm p.1, p.2) : M), hv.comp (hd.comp
      (ι.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id)), fun x => by
        show ((d (ι.symm x, _) : manifoldInterior 3 M) : M) = x
        rw [hd0]
        exact congrArg Subtype.val (ι.apply_symm_apply x)⟩
  classical
  let j : E3 → M := fun x => if hx : x ∈ closedBall (0 : E3) 1 then f ⟨x, hx⟩
    else f ⟨0, mem_closedBall_self zero_le_one⟩
  have hjf : ∀ x : closedBall (0 : E3) 1, j x = f x := fun x => dif_pos x.2
  have hjc : ContinuousOn j (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    (hf.continuous.congr fun x => (hjf x).symm)
  have hji : InjOn j (closedBall 0 1) := fun a ha b hb e => congrArg Subtype.val
    (hf.injective ((hjf ⟨a, ha⟩).symm.trans (e.trans (hjf ⟨b, hb⟩))))
  have hmem : ∀ x, f x ∈ manifoldInterior 3 M := fun x => by
    rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hx | hx
    · rw [← hjf x]
      exact (h.1.isOpen_image isOpen_ball (hjc.mono ball_subset_closedBall)
        (hji.mono ball_subset_closedBall)).2 (mem_image_of_mem j (mem_ball_zero_iff.2 hx))
    · obtain ⟨y, -, hy⟩ := hfS.subset (mem_image_of_mem f hx)
      exact hy ▸ y.2
  refine ⟨fun x => ⟨f x, hmem x⟩,
    .of_comp (hf.continuous.subtype_mk hmem) continuous_subtype_val hf, ?_⟩
  apply image_injective.2 Subtype.val_injective
  rwa [image_image]

namespace Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- In an irreducible open subset of an oriented smooth manifold smooth spheres bound smooth
balls. -/
theorem spheresBoundBalls_of_isIrreducible (o : ManifoldOrientation (𝓡 3) N) (O : Opens N)
    (hirr : IsIrreducible O) : SpheresBoundBalls (O : Set N) := by
  intro U f hU hf hreg hsub hs
  rcases isEmpty_or_nonempty O with he | hne
  · obtain ⟨e⟩ := hs
    obtain ⟨y, hy⟩ : (sphere (0 : E3) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
    exact isEmptyElim (α := O) ⟨_, hsub (e.symm ⟨y, hy⟩).2⟩
  set Z := {x : O | (x : N) ∈ U ∧ f x = 0}
  have hZ : Subtype.val '' Z = {x | x ∈ U ∧ f x = 0} :=
    Subset.antisymm (image_subset_iff.2 fun _ h => h) fun x hx => ⟨⟨x, hsub hx⟩, hx, rfl⟩
  have hv : Continuous (Subtype.val : O → N) := continuous_subtype_val
  obtain ⟨Φ, h1, h2, h3, h4, -⟩ := spheresBoundBalls_univ_of_isIrreducible (o.restrict O) hirr
    (Subtype.val ⁻¹' U) (fun x => f x) (hU.preimage hv)
    (hf.comp contMDiff_subtype_val.contMDiffOn fun _ hx => hx)
    (fun x hx h0 => mfderiv_comp_val_ne_zero
      ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hreg x hx h0))
    (subset_univ _)
    ⟨((IsEmbedding.subtypeVal.homeomorphImage Z).trans (Homeomorph.setCongr hZ)).trans hs.some⟩
  let g := O.openPartialHomeomorphSubtypeCoe hne
  refine ⟨g.symm.trans Φ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hyΦ⟩
    obtain ⟨x, -, hxy⟩ : y ∈ g '' univ := by simpa [g] using hy
    have hloc : ContMDiffWithinAt (𝓡 3) (𝓡 3) ∞ g.symm (g.symm.trans Φ).source y := by
      refine ContMDiffAt.contMDiffWithinAt ?_
      have hl := O.isLocalDiffeomorph_val (I := 𝓡 3) (n := ∞) x
      obtain rfl : (x : N) = y := hxy
      refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse_eventuallyEq_right,
        g.open_target.mem_nhds hy] with z hz hzt
      exact Subtype.val_injective ((g.right_inv hzt).trans hz.symm)
    exact (h1 _ hyΦ).comp y hloc fun z hz => hz.2
  · have : ((g.symm.trans Φ).symm : E3 → N) = fun y => (Φ.symm y : N) := rfl
    rw [this]
    exact contMDiff_subtype_val.comp_contMDiffOn (h2.mono fun y hy => hy.1)
  · ext y
    simp [g, h3]
  · rw [← hZ, show Z = Φ.symm '' sphere 0 1 from h4, image_image]
    rfl
  · rintro _ ⟨y, -, rfl⟩
    exact (Φ.symm y).2

end Chartwise

namespace OpenCollarExtension

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- Pushed out to a constant height, the manifold is the part of the extension up to that height,
its interior the part strictly below and its boundary the level itself. -/
theorem exists_homeomorph_below (h : IsTopologicalManifoldWithBoundary n M) {a : ℝ} (ha : 0 < a) :
    ∃ e : M ≃ₜ {z : OpenCollarExtension n M | z.1.2 ≤ a},
      ∀ x, ((e x).1.1.2 = a ↔ x ∈ manifoldBoundary n M) := by
  obtain ⟨Ψ, -, hb, hr⟩ := exists_push h continuous_const (fun _ => ha.le)
    (f := fun _ : M => a) (isClosed_tsupport _).isCompact
  have hi : IsEmbedding (Ψ ∘ incl n M) := Ψ.isEmbedding.comp
    (.of_leftInverse (f := fun z : OpenCollarExtension n M => z.1.1) (fun _ => rfl)
      (continuous_fst.comp continuous_subtype_val) (incl n M).continuous)
  have hrange : range (Ψ ∘ incl n M) = {z : OpenCollarExtension n M | z.1.2 ≤ a} :=
    (range_comp _ _).trans hr
  refine ⟨hi.toHomeomorph.trans (Homeomorph.setCongr hrange), fun x =>
    ⟨fun hx => ?_, fun hx => congrArg Prod.snd (hb x hx)⟩⟩
  obtain ⟨⟨⟨y, t⟩, hz⟩, hzx⟩ : ∃ z, Ψ (incl n M x) = z := ⟨_, rfl⟩
  have ht : t = a := (congrArg (fun z : OpenCollarExtension n M => z.1.2) hzx).symm.trans hx
  have hy : y ∈ manifoldBoundary n M := (hz.resolve_left (ht ▸ ha.ne')).1
  subst ht
  have : incl n M y = incl n M x := Ψ.injective (hzx ▸ Subtype.ext (hb y hy))
  have hyx : y = x := congrArg (fun z : OpenCollarExtension n M => z.1.1) this
  exact hyx ▸ hy

/-- The part of the extension strictly below a height is homeomorphic to the interior. -/
theorem nonempty_homeomorph_lt (h : IsTopologicalManifoldWithBoundary n M) {a : ℝ} (ha : 0 < a) :
    Nonempty ({z : OpenCollarExtension n M | z.1.2 < a} ≃ₜ manifoldInterior n M) := by
  obtain ⟨e, he⟩ := exists_homeomorph_below h ha
  have hi : IsEmbedding fun x : manifoldInterior n M => (e x.1).1 :=
    IsEmbedding.subtypeVal.comp (e.isEmbedding.comp IsEmbedding.subtypeVal)
  refine ⟨(hi.toHomeomorph.trans (Homeomorph.setCongr ?_)).symm⟩
  ext z
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨x, rfl⟩
    exact (e x.1).2.lt_of_ne fun hx => (he x.1).1 hx x.2
  · obtain ⟨x, hx⟩ := e.surjective ⟨z, le_of_lt (mem_ofPred.1 hz)⟩
    exact ⟨⟨x, not_not.1 fun hb => (mem_ofPred.1 hz).ne
      (congrArg (fun w => (Subtype.val w).1.2) hx ▸ (he x).2 hb)⟩, congrArg Subtype.val hx⟩

end OpenCollarExtension

open OpenCollarExtension in
/-- A compact connected orientable irreducible manifold with non-empty boundary is a compact side,
the boundary its edge, in a connected oriented smooth manifold in which and in whose open side
spheres bound balls and from which discs retreat into the side. -/
theorem IsIrreducible.exists_sideModel {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hirr : IsIrreducible M) (hor : IsOrientableManifold 3 M)
    (hbd : (manifoldBoundary 3 M).Nonempty) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace E3 P) (_ : IsManifold (𝓡 3) ∞ P)
      (_ : T2Space P) (_ : SigmaCompactSpace P) (_ : ConnectedSpace P)
      (_ : ManifoldOrientation (𝓡 3) P) (h : P → ℝ),
      Chartwise.IsCompactSide h ∧ Chartwise.SpheresBoundBalls {x | 0 < h x} ∧
        Chartwise.SpheresBoundBalls (univ : Set P) ∧
        Chartwise.DiscsRetreat univ {x | 0 ≤ h x} ∧ {x | 0 ≤ h x} ≠ univ ∧
        ∃ e : M ≃ₜ {x | 0 ≤ h x}, ∀ x, h (e x) = 0 ↔ x ∈ manifoldBoundary 3 M := by
  obtain ⟨X, _, ⟨η⟩⟩ := hirr.1.exists_homeomorph_type
  have := η.compactSpace
  have : ConnectedSpace X := η.surjective.connectedSpace η.continuous
  have hX := hirr.of_homeomorph η
  have hXo := hor.of_homeomorph η
  have := hX.1.t2Space
  have := hX.1.secondCountable
  let E := OpenCollarExtension 3 X
  let _ : ChartedSpace E3 E := chartedSpace hX.1
  let B := manifoldBoundary 3 X
  have : CompactSpace B := isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  -- the bicollar of a level of the attached collar
  let c : B × Ioo (-1 : ℝ) 1 → E := fun p =>
    ⟨(p.1.1, 3 / 2 - p.2), .inr ⟨p.1.2, by linarith [p.2.2.2]⟩⟩
  have hce : IsEmbedding c := .of_comp (by fun_prop) continuous_subtype_val
    (IsEmbedding.subtypeVal.prodMap
      ((Homeomorph.subLeft (3 / 2 : ℝ)).isEmbedding.comp IsEmbedding.subtypeVal))
  have hlevel : ∀ z : E, 0 < z.1.2 → z.1.2 ∈ Ioo (1 / 2 : ℝ) (5 / 2) →
      ∃ p, c p = z ∧ (p.2 : ℝ) = 3 / 2 - z.1.2 := fun z h0 hz =>
    ⟨(⟨z.1.1, (z.2.resolve_left h0.ne').1⟩,
      ⟨3 / 2 - z.1.2, by linarith [hz.2], by linarith [hz.1]⟩),
      Subtype.ext (Prod.ext rfl (by simp [c])), rfl⟩
  have hc : IsOpenEmbedding c := ⟨hce, by
    rw [show range c = (fun z : E => z.1.2) ⁻¹' Ioo (1 / 2 : ℝ) (5 / 2) from ext fun z => ⟨by
      rintro ⟨p, rfl⟩
      show 3 / 2 - (p.2 : ℝ) ∈ Ioo (1 / 2 : ℝ) (5 / 2)
      constructor <;> linarith [p.2.2.1, p.2.2.2],
      fun hz => (hlevel z (by linarith [hz.1]) hz).imp fun _ hp => hp.1⟩]
    exact isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)⟩
  have hT : CompactSpace B := inferInstance
  have hcl : IsClosed (c '' {p | |(p.2 : ℝ)| ≤ 3 / 4}) := by
    have hs : IsCompact ((univ : Set B) ×ˢ (Subtype.val ⁻¹' Icc (-(3 / 4) : ℝ) (3 / 4) :
        Set (Ioo (-1 : ℝ) 1))) := isCompact_univ.prod
      (IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc (by
        rw [Subtype.range_coe]
        exact Icc_subset_Ioo (by norm_num) (by norm_num)))
    convert (hs.image hc.continuous).isClosed using 3
    ext p
    simp [abs_le]
  have hclosed : IsClosed {q : X × ℝ | q.2 = 0 ∨ q.1 ∈ B ∧ 0 ≤ q.2} :=
    (isClosed_eq continuous_snd continuous_const).union
      ((isClosed_manifoldBoundary.preimage continuous_fst).inter
        (isClosed_le continuous_const continuous_snd))
  have hbelow : ∀ a : ℝ, IsCompact {z : E | z.1.2 ≤ a} := fun a => by
    refine (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := a)))).of_isClosed_subset
        (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const)
        fun z hz => ⟨mem_univ _, ?_, hz⟩
    rcases z.2 with h0 | ⟨-, h0⟩
    · exact h0.ge
    · exact h0
  have hplane : HasPlaneCharts B :=
    hasPlaneCharts_of_manifoldInterior_eq_univ
      (hX.1.manifoldInterior_boundary_eq_univ (m := 1))
  obtain ⟨g, hg0, hgn, W, _, O, _, hO, hCO, hgs, hgr⟩ :=
    exists_smooth_slabHeight Smoothing.handleStraightens
      (fun x : E => ⟨chartAt E3 x, mem_chart_source _ x⟩) hplane hc hcl (hbelow 2)
  let P : Opens W := ⟨O ∩ {w | (w : E).1.2 < 2}, hO.inter
    (isOpen_lt (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_const)⟩
  let val : P → E := fun w => ((w : W) : E)
  have hval : IsEmbedding val := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hvr : range val = {z : E | z.1.2 < 2} := by
    ext z
    refine ⟨fun ⟨w, hw⟩ => hw ▸ w.2.2, fun hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hCO (le_of_lt (mem_ofPred.1 hz) : z.1.2 ≤ 2)
    exact ⟨⟨w, hw, hz⟩, rfl⟩
  let h : P → ℝ := fun w => g (val w)
  have hside : ∀ w, 0 ≤ h w ↔ (val w).1.2 ≤ 1 := fun w => by
    rw [show h w = g (val w) from rfl, hgn]
    refine ⟨fun hw => not_lt.1 fun h1 => ?_, fun h1 ⟨p, hp, hpw⟩ => ?_⟩
    · have h2 : (val w).1.2 < 2 := w.2.2
      obtain ⟨p, hp, hp2⟩ := hlevel (val w) (by linarith) ⟨by linarith, by linarith⟩
      exact hw ⟨p, by rw [mem_ofPred, hp2, abs_lt]; constructor <;> linarith, hp⟩
    · have hp' : |(p.2 : ℝ)| < 1 / 2 := hp
      rw [← hpw, show (c p).1.2 = 3 / 2 - p.2 from rfl] at h1
      linarith [(abs_lt.1 hp').2]
  have hedge : ∀ w, h w = 0 ↔ (val w).1.2 = 1 := fun w => by
    have h2 : (val w).1.2 < 2 := w.2.2
    rw [show h w = g (val w) from rfl, hg0]
    refine ⟨fun ⟨p, hpw, hp⟩ => ?_, fun h1 => ?_⟩
    · rw [← hpw, show (c p).1.2 = 3 / 2 - p.2 from rfl] at h2 ⊢
      rcases eq_or_eq_neg_of_abs_eq hp with e | e <;> linarith
    · obtain ⟨p, hp, hp2⟩ := hlevel (val w) (by linarith) ⟨by linarith, by linarith⟩
      exact ⟨p, hp, by rw [hp2, h1]; norm_num⟩
  have hpos : ∀ w, 0 < h w ↔ (val w).1.2 < 1 := fun w => by
    rw [lt_iff_le_and_ne, hside, lt_iff_le_and_ne, ne_comm, Ne, hedge]
  obtain ⟨θ⟩ := nonempty_homeomorph_lt hX.1 two_pos
  let θP : P ≃ₜ manifoldInterior 3 X := (hval.toHomeomorph.trans (Homeomorph.setCongr hvr)).trans θ
  have hint : IsOpenEmbedding (Subtype.val : manifoldInterior 3 X → X) :=
    isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have : PreconnectedSpace (manifoldInterior 3 X) :=
    isPreconnected_iff_preconnectedSpace.1 hX.1.isPreconnected_manifoldInterior
  obtain ⟨b, hb⟩ := hbd
  have hb' : η b ∈ B := (image_manifoldBoundary η).subset (mem_image_of_mem η hb)
  have hpoint : ∃ w, val w = ⟨(η b, 3 / 2), .inr ⟨hb', by norm_num⟩⟩ :=
    hvr.superset (show (3 / 2 : ℝ) < 2 by norm_num)
  obtain ⟨w₀, hw₀⟩ := hpoint
  have : Nonempty P := ⟨w₀⟩
  have : ConnectedSpace P :=
    { toPreconnectedSpace := θP.symm.surjective.denseRange.preconnectedSpace θP.symm.continuous
      toNonempty := inferInstance }
  have : SecondCountableTopology E :=
    (IsEmbedding.subtypeVal (p := fun q : X × ℝ => q.2 = 0 ∨ q.1 ∈ B ∧ 0 ≤ q.2)
      ).isInducing.secondCountableTopology
  have : SecondCountableTopology P := hval.isInducing.secondCountableTopology
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace E3 P
  obtain ⟨o⟩ := ((hXo.of_isOpenEmbedding (hint.comp θP.isOpenEmbedding))).isSmoothlyOrientable
  -- the open side
  let U : Opens P := ⟨{w | 0 < h w}, by
    simp only [hpos]
    exact isOpen_lt (continuous_snd.comp (continuous_subtype_val.comp hval.continuous))
      continuous_const⟩
  have hUirr : IsIrreducible U := by
    obtain ⟨θ₁⟩ := nonempty_homeomorph_lt hX.1 one_pos
    have hr : range (val ∘ (Subtype.val : U → P)) = {z : E | z.1.2 < 1} := by
      ext z
      refine ⟨fun ⟨w, hw⟩ => hw ▸ (hpos w.1).1 w.2, fun hz => ?_⟩
      obtain ⟨w, rfl⟩ := hvr.superset (lt_trans (mem_ofPred.1 hz) one_lt_two : z.1.2 < 2)
      exact ⟨⟨w, (hpos w).2 hz⟩, rfl⟩
    exact hX.isIrreducible_manifoldInterior.of_homeomorph
      (((hval.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr hr)).trans θ₁).symm
  -- the retraction
  have hρ : ∀ w : P, ∃ v : {x // 0 ≤ h x},
      (val v).1 = ((val w).1.1, min (val w).1.2 1) := fun w => by
    have hm : min (val w).1.2 1 = 0 ∨ (val w).1.1 ∈ B ∧ 0 ≤ min (val w).1.2 1 :=
      (val w).2.imp (fun h0 => by rw [h0, min_eq_left zero_le_one])
        fun h0 => ⟨h0.1, le_min h0.2 zero_le_one⟩
    obtain ⟨v, hv⟩ := hvr.superset (show (⟨(_, min (val w).1.2 1), hm⟩ : E).1.2 < 2 from
      (min_le_right _ _).trans_lt one_lt_two)
    exact ⟨⟨v, (hside v).2 (by rw [hv]; exact min_le_right _ _)⟩, congrArg Subtype.val hv⟩
  choose ρ hρ using hρ
  have hρc : Continuous ρ := by
    refine IsInducing.subtypeVal.continuous_iff.2 (hval.continuous_iff.2
      (IsInducing.subtypeVal.continuous_iff.2 ?_))
    have hv : Continuous fun w => (val w).1 := continuous_subtype_val.comp hval.continuous
    exact ((continuous_fst.comp hv).prodMk ((continuous_snd.comp hv).min continuous_const)).congr
      fun w => (hρ w).symm
  have hcpt : IsCompact {w : P | 0 ≤ h w} := by
    have : {w : P | 0 ≤ h w} = val ⁻¹' {z | z.1.2 ≤ 1} := ext fun w => hside w
    rw [this]
    exact hval.isInducing.isCompact_preimage' (hbelow 1) fun z hz =>
      hvr.superset (show z.1.2 < 2 from lt_of_le_of_lt hz one_lt_two)
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o, h, ⟨?_, ?_, hcpt⟩, Chartwise.spheresBoundBalls_of_isIrreducible o U hUirr,
    Chartwise.spheresBoundBalls_univ_of_isIrreducible o
      (hX.isIrreducible_manifoldInterior.of_homeomorph θP.symm),
    .of_retraction ⟨fun w => ρ w.1, hρc.comp continuous_subtype_val⟩ fun a ha => ?_,
    fun hu => ?_, ?_⟩
  · exact fun w => (hgs.contMDiffAt (hO.mem_nhds w.2.1)).comp w
      contMDiff_subtype_val.contMDiffAt
  · exact fun w hw => Chartwise.mfderiv_comp_val_ne_zero
      ((hgs.contMDiffAt (hO.mem_nhds w.2.1)).mdifferentiableAt (by simp)) (hgr _ w.2.1 hw)
  · exact hval.injective (Subtype.ext ((hρ a.1).trans
      (Prod.ext rfl (min_eq_left ((hside a.1).1 ha)))))
  · have := (hside w₀).1 (show w₀ ∈ {x | 0 ≤ h x} from hu ▸ mem_univ _)
    rw [hw₀] at this
    norm_num at this
  · obtain ⟨e, he⟩ := exists_homeomorph_below hX.1 one_pos
    have hr : range (val ∘ (Subtype.val : {w : P | 0 ≤ h w} → P)) = {z : E | z.1.2 ≤ 1} := by
      rw [range_comp, Subtype.range_coe]
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨w, hw, rfl⟩
        exact (hside w).1 hw
      · obtain ⟨w, rfl⟩ := hvr.superset (lt_of_le_of_lt (mem_ofPred.1 hz) one_lt_two : z.1.2 < 2)
        exact ⟨w, (hside w).2 hz, rfl⟩
    let κ := (hval.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr hr)
    refine ⟨(η.trans e).trans κ.symm, fun x => ?_⟩
    have hk : (e (η x) : E) = val (κ.symm (e (η x))).1 :=
      (congrArg Subtype.val (κ.apply_symm_apply (e (η x)))).symm
    refine (hedge _).trans ?_
    simp only [Homeomorph.trans_apply, ← hk, he]
    rw [← image_manifoldBoundary η, η.injective.mem_set_image]

/-- A Haken manifold with non-empty π₁-injective boundary has a side model in which discs retreat
from the side into the edge. -/
theorem IsHaken.exists_sideModel {M : Type*} [TopologicalSpace M] (hM : IsHaken M)
    (hbd : (manifoldBoundary 3 M).Nonempty) (hinj : IsPi1Injective (manifoldBoundary 3 M)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace E3 P) (_ : IsManifold (𝓡 3) ∞ P)
      (_ : T2Space P) (_ : SigmaCompactSpace P) (_ : ConnectedSpace P)
      (_ : ManifoldOrientation (𝓡 3) P) (h : P → ℝ),
      Chartwise.IsCompactSide h ∧ Chartwise.SpheresBoundBalls {x | 0 < h x} ∧
        Chartwise.SpheresBoundBalls (univ : Set P) ∧
        Chartwise.DiscsRetreat univ {x | 0 ≤ h x} ∧
        Chartwise.DiscsRetreat {x | 0 ≤ h x} {x | h x = 0} ∧ {x | 0 ≤ h x} ≠ univ ∧
        ∃ e : M ≃ₜ {x | 0 ≤ h x}, ∀ x, h (e x) = 0 ↔ x ∈ manifoldBoundary 3 M := by
  have := hM.compactSpace
  have := hM.connectedSpace
  obtain ⟨P, _, _, _, _, _, _, o, h, hh, hb, hP, hr, hne, e, he⟩ :=
    hM.isIrreducible.exists_sideModel hM.isOrientable hbd
  refine ⟨P, _, _, ‹_›, ‹_›, ‹_›, ‹_›, o, h, hh, hb, hP, hr, ?_, hne, e, he⟩
  refine Chartwise.discsRetreat_of_isPi1Injective ?_ (hinj.image e)
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := e.surjective ⟨z, (mem_ofPred.1 hz).ge⟩
    exact ⟨e x, mem_image_of_mem e ((he x).1 (by rw [hx]; exact hz)), congrArg Subtype.val hx⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (he x).2 hx

end Canon

end
