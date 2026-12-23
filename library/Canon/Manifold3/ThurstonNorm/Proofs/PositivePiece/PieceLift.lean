/-
A piece of positive weight lifts, and with it the line of the crossing beside it.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.PieceReduced
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.LevelSurface
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.RegionPiece

/-!
# The lift of a piece of positive weight

Let a piece of the fibre of `g` cut by `f` have positive weight. Its double is a sphere or a disc,
so it lifts to a simply connected covering space with its edge in one component of the boundary,
and its cut is connected. Slid along the box onto the crossing the cut gives a compact line over
the crossing with all its ends in one component of the boundary.

## Main results

* `Circle.IsTransversePair.exists_compact_line`
-/

noncomputable section

open Set Filter Function Topology Real Metric
open scoped Manifold ContDiff unitInterval

namespace Circle

open Manifold3 Manifold3.DoubleSum

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {f g : C(N, Circle)}

/-- **A piece of positive weight gives a compact line with its ends on one boundary component.** -/
theorem IsTransversePair.exists_compact_line (o : Manifold.Orientation (𝓡∂ 3) N)
    (h : IsTransversePair f g) {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hfv : ∀ x, 0 < angularSpeed (𝓡∂ 3) f x (v x))
    {X : Type} [TopologicalSpace X] [T2Space X] {p : X → N} (hp : IsCoveringMap p)
    (hps : Surjective p) (hnr : ¬ IsPieceReduced g f) :
    ∃ x, (f (p x) = 1 ∧ g (p x) = 1) ∧
      IsCompact (connectedComponentIn {y | f (p y) = 1 ∧ g (p y) = 1} x) ∧
      ∃ B, IsPreconnected B ∧ B ⊆ Canon.manifoldBoundary 3 X ∧
        connectedComponentIn {y | f (p y) = 1 ∧ g (p y) = 1} x ∩ Canon.manifoldBoundary 3 X ⊆ B :=
      by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  obtain ⟨r₀, hr₀, hr₀4, -, e, he, hefix, heb⟩ := h.exists_marked_box hv htan hfv
  have : Nonempty N := by
    by_contra hN
    exact hnr ⟨1, one_pos, fun w _ x => (hN ⟨x⟩).elim⟩
  obtain ⟨Y, _, _, _, _, _, _, η, s, r, φ, ψ, hs, hY, hφm, hφn, hφ, hψm, hψn, hψ⟩ :=
    exists_isSideModel_pair o h.contMDiff_right h.contMDiff_left
  have hc := hs.isCrossing hφm hφn hφ hψm hψn hψ h.symm
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  rw [hs.isPieceReduced_iff hφ hψ] at hnr
  simp only [DoubleSum.IsReduced, not_exists, not_and, not_forall, not_le, exists_prop] at hnr
  obtain ⟨ε, hε, hε40, hcutw⟩ := hc.exists_width
  obtain ⟨w, hw, z₁, hz₁, hzero, m, hm, hpos⟩ := hnr (min ε r₀) (lt_min hε hr₀)
  obtain ⟨hwε, hwr⟩ := lt_min_iff.1 hw.2
  have hcut := hcutw w ⟨hw.1, hwε⟩
  have hw2 : w ≤ 1 / 2 := by linarith
  set L := sheet η φ
  set P := connectedComponentIn (L ∩ {y | 0 ≤ gap ψ w y}) z₁
  have hgc := hcut.contMDiff.continuous
  have hPc : IsClosed P :=
    Canon.TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hcut.isCompact_nonneg.isClosed _
  obtain ⟨W, hW, hPW⟩ := hcut.exists_isOpen_component hY hz₁
  have hPsub : P ⊆ L ∩ {y | 0 ≤ gap ψ w y} := connectedComponentIn_subset _ _
  obtain ⟨b, κ, hκ, hκr⟩ := hcut.exists_band
  obtain ⟨hQsc, hQlpc, hQe⟩ := hcut.simplyConnected_doubled b hκ hκr hY hPc hW hPW
    isPreconnected_connectedComponentIn hzero hm hpos
  set Q := doubled b κ (gap ψ w) P
  set Z := P ∩ {y | gap ψ w y = 0}
  have hZc : IsCompact Z := (hcut.isCompact_nonneg.of_isClosed_subset hPc hPsub).inter_right
    (isClosed_eq hgc continuous_const)
  have hZp : IsPreconnected Z := by
    refine (isPreconnected_closed_iff.2 fun u u' hu hu' hsub ⟨a, ha, hau⟩ ⟨a', ha', hau'⟩ => ?_)
    by_contra hempty
    obtain ⟨ς, hς0, hς1, -⟩ := exists_continuous_zero_one_of_isCompact (hZc.inter_right hu)
      (hZc.inter_right hu').isClosed
      (disjoint_left.2 fun y hy hy' => hempty ⟨y, hy.1, hy.2, hy'.2⟩)
    have heq := hcut.constant_of_weight_pos hY hPc hW hPW isPreconnected_connectedComponentIn
      hzero hm hpos ς.continuous (fun y hy hy0 => (hsub ⟨hy, hy0⟩).imp
        (fun hyu => hς0 ⟨⟨hy, hy0⟩, hyu⟩) fun hyu => hς1 ⟨⟨hy, hy0⟩, hyu⟩)
      a ha.1 ha.2 a' ha'.1 ha'.2
    rw [hς0 ⟨ha, hau⟩, hς1 ⟨ha', hau'⟩] at heq
    exact zero_ne_one heq
  -- the lift of the double
  have hmemQ : ∀ z ∈ Z, z ∈ Q ∧ b.foot z = z := fun z hz =>
    ⟨((hcut.doubled_inter_zero b hκ hPsub).superset hz).1, (b.mem_band_self (hPsub hz.1).1).2.2⟩
  have hfootside : ∀ z : Q, 0 ≤ η (b.foot z) := fun z =>
    (hcut.isLevelPart.eq.subset (hPsub z.2.2.2.1).1).2.1
  let R : C(Q, N) := ⟨fun z => r (b.foot z), hs.contMDiffOn_retract.continuousOn.comp_continuous
    ((b.contMDiff_foot hcut.isLevelPart.contMDiff).continuous.comp continuous_subtype_val)
    hfootside⟩
  obtain ⟨z₀, hz₀⟩ := hzero
  set q₀ : Q := ⟨z₀, (hmemQ z₀ hz₀).1⟩
  obtain ⟨x₀, hx₀⟩ := hps (R q₀)
  obtain ⟨l, ⟨-, hl⟩, -⟩ := hp.existsUnique_continuousMap_lifts R q₀ x₀ hx₀
  have hl' : ∀ z, p (l z) = r (b.foot z) := fun z => congrFun hl z
  -- the cut in the manifold
  let t : N → ℝ := fun y => -Complex.arg (f y) / (2 * π)
  let U := {y : N | ‖(Complex.arg (g y) / (2 * π), -Complex.arg (f y) / (2 * π))‖ < r₀}
  have hside : ∀ z ∈ Z, 0 ≤ η z ∧ g (r z) = 1 ∧ |t (r z)| = w := fun z hz => by
    obtain ⟨hz0, hφ1⟩ := (hPsub hz.1).1
    have hgap : cos (2 * π * w) - (ψ z).re = 0 := hz.2
    rw [← hs.apply_retract z hz0, hψ] at hgap
    rw [← hs.apply_retract z hz0, hφ] at hφ1
    refine ⟨hz0, Circle.coe_eq_one.1 hφ1, ?_⟩
    simp only [t, neg_div, abs_neg]
    exact (re_eq_cos_iff _ hw.1.le hw2).1 (by linarith)
  have hnorm : ∀ z ∈ Z, r z ∈ U := fun z hz => by
    obtain ⟨-, hg1, ht⟩ := hside z hz
    show ‖(_, t (r z))‖ < r₀
    rw [Prod.norm_def, max_lt_iff]
    exact ⟨by simp [hg1, hr₀], by rw [Real.norm_eq_abs, ht]; exact hwr⟩
  have hrc : Continuous fun z : Z => r z :=
    hs.contMDiffOn_retract.continuousOn.comp_continuous continuous_subtype_val
      fun z => (hside z z.2).1
  let c : C(Z, {y | f y = 1 ∧ g y = 1}) :=
    ⟨fun z => (e ⟨r z, hnorm z z.2⟩).1,
      continuous_fst.comp (e.continuous.comp (hrc.subtype_mk _))⟩
  have htc : Continuous fun z : Z => t (r z) := by
    have h1 : Continuous fun z : Z => ((e ⟨r z, hnorm z z.2⟩).2 : ℝ × ℝ).2 :=
      continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp
        (e.continuous.comp (hrc.subtype_mk _))))
    refine h1.congr fun z => ?_
    rw [he]
  have hball : ∀ {x : ℝ}, |x| ≤ w → ((0 : ℝ), x) ∈ ball (0 : ℝ × ℝ) r₀ := fun {x} hx => by
    simpa [Prod.norm_def] using hx.trans_lt hwr
  have hscale : ∀ (a : I) (z : Z), |(1 - (a : ℝ)) * t (r z)| ≤ w := fun a z => by
    rw [abs_mul, (hside z z.2).2.2, abs_of_nonneg (by linarith [a.2.2])]
    exact mul_le_of_le_one_left hw.1.le (by linarith [a.2.1])
  let H : C(I × Z, N) :=
    ⟨fun az => (e.symm (c az.2, ⟨(0, (1 - (az.1 : ℝ)) * t (r az.2)), hball (hscale _ _)⟩)).1,
      continuous_subtype_val.comp (e.symm.continuous.comp
        ((c.continuous.comp continuous_snd).prodMk ((continuous_const.prodMk
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (htc.comp continuous_snd))).subtype_mk _)))⟩
  have hH0' : ∀ z : Z, H (0, z) = r z := fun z => by
    have h2 : (e ⟨r z, hnorm z z.2⟩).2 =
        ⟨(0, (1 - ((0 : I) : ℝ)) * t (r z)), hball (hscale 0 z)⟩ := by
      refine Subtype.ext ((he _).trans ?_)
      simp [t, (hside z z.2).2.1]
    show (e.symm ((e ⟨r z, hnorm z z.2⟩).1, _)).1 = r z
    rw [← h2, Prod.mk.eta, e.symm_apply_apply]
  let f₀ : C(Z, X) := ⟨fun z => l ⟨z, (hmemQ z z.2).1⟩,
    l.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hH0 : ∀ z, H (0, z) = p (f₀ z) := fun z => by
    rw [hH0']
    show _ = p (l _)
    rw [hl', (hmemQ z z.2).2]
  let Γ : Z → X := fun z => hp.liftHomotopy H f₀ hH0 (1, z)
  have hpH : ∀ az, p (hp.liftHomotopy H f₀ hH0 az) = H az :=
    congrFun (hp.liftHomotopy_lifts H f₀ hH0)
  have hΓ : ∀ z, p (Γ z) = (c z : N) := fun z => by
    refine (hpH _).trans ?_
    have hmem : ((0 : ℝ), (1 - ((1 : I) : ℝ)) * t (r z)) ∈ ball (0 : ℝ × ℝ) r₀ :=
      hball (hscale 1 z)
    set u := e.symm (c z, ⟨_, hmem⟩)
    have h1 : ((e u).2 : ℝ × ℝ) = 0 := by
      rw [e.apply_symm_apply]
      simp
    have hu : (u : N) ∈ {y | f y = 1 ∧ g y = 1} := by
      rw [he] at h1
      have h2 := (Prod.ext_iff.1 h1).1
      have h3 := (Prod.ext_iff.1 h1).2
      simp only [Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, neg_eq_zero,
        Real.two_pi_pos.ne', or_false] at h2 h3
      exact ⟨by rw [← exp_arg (f u), h3, exp_zero], by rw [← exp_arg (g u), h2, exp_zero]⟩
    show (u : N) = (c z : N)
    rw [← hefix u hu, e.apply_symm_apply]
  have hΓc : Continuous Γ := (hp.liftHomotopy H f₀ hH0).continuous.comp (by fun_prop)
  set T := {y : X | f (p y) = 1 ∧ g (p y) = 1}
  have hΓT : ∀ z, Γ z ∈ T := fun z => by
    show f (p (Γ z)) = 1 ∧ g (p (Γ z)) = 1
    rw [hΓ]
    exact (c z).2
  -- the component of the crossing beside the cut
  obtain ⟨ς, hς, hZς⟩ : ∃ ς : ℝ, |ς| = w ∧ ∀ z : Z, t (r z) = ς := by
    refine ⟨t (r z₀), (hside z₀ hz₀).2.2, fun z => ?_⟩
    have : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.1 hZp
    by_contra hne
    have hab := (abs_eq hw.1.le).1 (hside z z.2).2.2
    have hab' := (abs_eq hw.1.le).1 (hside z₀ hz₀).2.2
    obtain ⟨y, -, hy⟩ : (0 : ℝ) ∈ (fun y : Z => t (r y)) '' univ := by
      refine ((isPreconnected_univ.image _ htc.continuousOn).ordConnected.uIcc_subset
        (mem_image_of_mem _ (mem_univ z)) (mem_image_of_mem _ (mem_univ (⟨z₀, hz₀⟩ : Z)))) ?_
      show (0 : ℝ) ∈ uIcc (t (r z)) (t (r z₀))
      rcases hab with e₁ | e₁ <;> rcases hab' with e₂ | e₂ <;>
        first
          | exact absurd (e₁.trans e₂.symm) hne
          | (rw [e₁, e₂]; exact mem_uIcc.2 (by first
              | exact Or.inl ⟨by linarith [hw.1], by linarith [hw.1]⟩
              | exact Or.inr ⟨by linarith [hw.1], by linarith [hw.1]⟩))
    have := (hside y y.2).2.2
    rw [show t (r y) = 0 from hy, abs_zero] at this
    linarith [hw.1]
  let j : {y | f y = 1 ∧ g y = 1} → N := fun d => e.symm (d, ⟨(0, ς), hball hς.le⟩)
  have hj : ∀ d, ∀ hju : j d ∈ U,
      g (j d) = 1 ∧ t (j d) = ς ∧ (e ⟨j d, hju⟩).1 = d := fun d hju => by
    have hh : e ⟨j d, hju⟩ = (d, ⟨(0, ς), hball hς.le⟩) := e.apply_symm_apply _
    have h2 := he ⟨j d, hju⟩
    rw [hh] at h2
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    refine ⟨?_, h4.symm, congrArg Prod.fst hh⟩
    rw [eq_comm, div_eq_zero_iff, or_iff_left Real.two_pi_pos.ne'] at h3
    rw [← exp_arg (g _), h3, exp_zero]
  have hjU : ∀ d, j d ∈ U := fun d => Subtype.prop _
  have hjr : ∀ z : Z, j (c z) = r z := fun z => by
    have h2 : (e ⟨r z, hnorm z z.2⟩).2 = ⟨(0, ς), hball hς.le⟩ := by
      refine Subtype.ext ((he _).trans ?_)
      simp [← hZς z, t, (hside z z.2).2.1]
    show (e.symm ((e ⟨r z, hnorm z z.2⟩).1, _)).1 = r z
    rw [← h2, Prod.mk.eta, e.symm_apply_apply]
  have hjc : Continuous j := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hjZ : ∀ d, s (j d) ∈ W → s (j d) ∈ Z := fun d hd => by
    obtain ⟨hg1, ht, -⟩ := hj d (hjU d)
    have hgap : gap ψ w (s (j d)) = 0 := by
      simp only [gap, hψ]
      rw [(re_eq_cos_iff _ hw.1.le hw2).2 (by
        rw [← abs_neg, ← neg_div, show -Complex.arg (f (j d) : ℂ) / (2 * π) = ς from ht, hς]),
        sub_self]
    exact ⟨hPW.superset ⟨⟨⟨hs.mem_side _, by rw [hφ, hg1, Circle.coe_one]⟩, hgap.ge⟩, hd⟩, hgap⟩
  have hK : IsOpen (range c) := by
    have : range c = (fun d => s (j d)) ⁻¹' W := by
      ext d
      refine ⟨?_, fun hd => ⟨⟨_, hjZ d hd⟩, ?_⟩⟩
      · rintro ⟨z, rfl⟩
        show s (j (c z)) ∈ W
        rw [hjr, hs.apply_retract _ (hside z z.2).1]
        exact (hPW.subset z.2.1).2
      · show (e ⟨r (s (j d)), _⟩).1 = d
        simp only [hs.retract_apply]
        exact (hj d (hjU d)).2.2
    rw [this]
    exact hW.preimage (hs.contMDiff.continuous.comp hjc)
  have hcinj : Injective c := fun z z' hzz => Subtype.ext (by
    rw [← hs.apply_retract _ (hside z z.2).1, ← hs.apply_retract _ (hside z' z'.2).1, ← hjr, ← hjr,
      hzz])
  set L' := range Γ
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZc
  have hL' : IsCompact L' := isCompact_range hΓc
  have hsub : L' ⊆ T := range_subset_iff.2 hΓT
  set z₀' : Z := ⟨z₀, hz₀⟩
  have hcomp : connectedComponentIn T (Γ z₀') = L' := by
    have : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.1 hZp
    refine Subset.antisymm ?_
      ((isPreconnected_range hΓc).subset_connectedComponentIn (mem_range_self _) hsub)
    have hopen : IsOpen (Subtype.val ⁻¹' L' : Set T) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro ⟨_, hT⟩ ⟨z, rfl⟩
      let pT : T → {y | f y = 1 ∧ g y = 1} := fun y => ⟨p y, y.2⟩
      have hpT : Continuous pT := (hp.continuous.comp continuous_subtype_val).subtype_mk _
      let S : Set T := pT ⁻¹' range c
      have hS : IsOpen S := hK.preimage hpT
      obtain ⟨φ₀, hxφ, hφp⟩ := hp.isLocalHomeomorph (Γ z)
      let ec : range c ≃ₜ Z :=
        (c.continuous.isClosedEmbedding hcinj).isEmbedding.toHomeomorph.symm
      let back : S → X := fun y => Γ (ec ⟨pT y, y.2⟩)
      have hback : Continuous back :=
        hΓc.comp (ec.continuous.comp ((hpT.comp continuous_subtype_val).subtype_mk _))
      have hzS : (⟨Γ z, hT⟩ : T) ∈ S := ⟨z, Subtype.ext (hΓ z).symm⟩
      have hbz : back ⟨⟨Γ z, hT⟩, hzS⟩ = Γ z := congrArg Γ (hcinj (by
        refine Subtype.ext ?_
        show (c (ec ⟨pT ⟨Γ z, hT⟩, _⟩) : N) = (c z : N)
        rw [← hΓ z]
        exact congrArg Subtype.val
          (congrArg Subtype.val (ec.symm_apply_apply ⟨pT ⟨Γ z, hT⟩, hzS⟩))))
      have hnh : {y : S | back y ∈ φ₀.source ∧ y.1.1 ∈ φ₀.source} ∈ 𝓝 ⟨⟨Γ z, hT⟩, hzS⟩ :=
        ((φ₀.open_source.preimage hback).inter (φ₀.open_source.preimage
          (continuous_subtype_val.comp continuous_subtype_val))).mem_nhds
          ⟨show back ⟨⟨Γ z, hT⟩, hzS⟩ ∈ φ₀.source by rw [hbz]; exact hxφ, hxφ⟩
      refine mem_of_superset (hS.isOpenMap_subtype_val.image_mem_nhds hnh) ?_
      rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
      refine ⟨ec ⟨pT y, y.2⟩, φ₀.injOn h1 h2 ?_⟩
      rw [← hφp]
      show p (Γ _) = p y.1.1
      rw [hΓ]
      exact congrArg Subtype.val (congrArg Subtype.val (ec.symm_apply_apply ⟨pT y, y.2⟩))
    rw [connectedComponentIn_eq_image (hΓT z₀')]
    rintro _ ⟨y, hy, rfl⟩
    exact (IsClopen.connectedComponent_subset
      ⟨hL'.isClosed.preimage continuous_subtype_val, hopen⟩ (mem_range_self z₀')) hy
  refine ⟨Γ z₀', hΓT z₀', hcomp.symm ▸ hL', ?_⟩
  -- the ends lie in the lifted edge
  set E : Set Q := Subtype.val ⁻¹' {y | η y = 0}
  have hbd : ∀ {y}, y ∈ Canon.manifoldBoundary 3 N ↔ η (s y) = 0 := fun {y} => by
    rw [Canon.manifoldBoundary_eq_boundary, hs.edge_iff]
    rfl
  have hlE : l '' E ⊆ Canon.manifoldBoundary 3 X := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hp.isLocalHomeomorph.mem_manifoldBoundary_iff, hl', hbd, hs.apply_retract _ (hfootside z)]
    exact (b.sign_iff _ z.2.1).1.1 hz
  have hEp : IsPreconnected E := by
    rw [IsInducing.subtypeVal.isPreconnected_image.symm, Subtype.image_preimage_coe]
    exact hQe
  set Zb : Set Z := {z | r z ∈ Canon.manifoldBoundary 3 N}
  let seg : Z → Set X := fun z => range fun a : I => hp.liftHomotopy H f₀ hH0 (a, z)
  refine ⟨⋃ z ∈ Zb, (l '' E ∪ seg z), ?_, ?_, ?_⟩
  · rcases Zb.eq_empty_or_nonempty with h0 | ⟨z', hz'⟩
    · simp [h0, isPreconnected_empty]
    have hmemE : ∀ z ∈ Zb, hp.liftHomotopy H f₀ hH0 (0, z) ∈ l '' E := fun z hz => by
      rw [hp.liftHomotopy_zero]
      refine ⟨⟨z, (hmemQ z z.2).1⟩, ?_, rfl⟩
      show η z = 0
      rw [← hs.apply_retract _ (hside z z.2).1]
      exact hbd.1 hz
    refine isPreconnected_of_forall (hp.liftHomotopy H f₀ hH0 (0, z')) fun y hy => ?_
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
    exact ⟨_, subset_biUnion_of_mem (u := fun z => l '' E ∪ seg z) hz,
      Or.inl (hmemE z' hz'), hyz,
      (hEp.image _ l.continuous.continuousOn).union _ (hmemE z hz) ⟨0, rfl⟩
        (isPreconnected_range ((hp.liftHomotopy H f₀ hH0).continuous.comp (by fun_prop)))⟩
  · refine iUnion₂_subset fun z hz => union_subset hlE ?_
    rintro _ ⟨a, rfl⟩
    rw [hp.isLocalHomeomorph.mem_manifoldBoundary_iff, hpH]
    show (e.symm (c z, _)).1 ∈ _
    rw [heb, e.apply_symm_apply]
    exact (heb ⟨r z, hnorm z z.2⟩).1 hz
  · rw [hcomp]
    rintro _ ⟨⟨z, rfl⟩, hb⟩
    refine mem_iUnion₂.2 ⟨z, ?_, Or.inr ⟨1, rfl⟩⟩
    rw [hp.isLocalHomeomorph.mem_manifoldBoundary_iff, hΓ] at hb
    exact (heb ⟨r z, hnorm z z.2⟩).2 hb

end Circle
