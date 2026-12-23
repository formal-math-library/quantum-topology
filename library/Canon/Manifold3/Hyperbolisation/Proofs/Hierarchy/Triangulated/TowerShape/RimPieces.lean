/-
The pieces of the rim of a normal cut in the cusp part.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Lifts
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerLevel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Mathlib.Analysis.Convex.Contractible

/-!
# The rim in the cusps

The rim of a cut surface consists of finitely many circles.  A piece of it in the cusp part that is
no whole circle is an arc, whose ends are on sides as the rim leaves the cusps only there.  For a
normal cut these ends are its only points on sides and lift to different lifted sides; and a
piece that is a whole circle misses the sides and is not null-homotopic.

## Main results

* `Manifold3.Hyperbolisation.exists_rim_circle`, `Manifold3.Hyperbolisation.finite_rim_components`:
  the circles.
* `Manifold3.Hyperbolisation.IsNormalCut.rim_piece_cases`: arcs across and essential circles.
* `Manifold3.Hyperbolisation.IsNormalCut.finite_rim_pieces`: there are finitely many pieces.
-/

noncomputable section

open Set Function Topology TopManifold
open scoped Real

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] {A C L S : Set E}

/-- **The rim consists of circles**, each open in it. -/
theorem exists_rim_circle [CompactSpace A] {F : Set A} (hF : IsClosed F)
    (hp : IsProperSubmanifold 3 2 F) (hm : IsTopologicalManifold 2 F) {z : A}
    (hz : z ∈ F ∩ boundary 3 A) :
    ∃ e : C(Circle, A), IsEmbedding e ∧ range e = connectedComponentIn (F ∩ boundary 3 A) z ∧
      ∃ U, IsOpen U ∧ range e = F ∩ boundary 3 A ∩ U := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  have hb : Canon.manifoldBoundary 2 F = boundary 2 F :=
    (boundary_eq_other_of_other hm.toOther).symm
  have hmem : ∀ x : F, x ∈ Canon.manifoldBoundary 2 F ↔ (x : A) ∈ boundary 3 A := fun x => by
    rw [hb]
    exact hp.mem_boundary_subtype_iff x
  let j : Canon.manifoldBoundary 2 F → A := fun x => (x : F)
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hr : range j = F ∩ boundary 3 A := Subset.antisymm
    (range_subset_iff.2 fun x => ⟨x.1.2, (hmem x.1).1 x.2⟩)
    fun y hy => ⟨⟨⟨y, hy.1⟩, (hmem _).2 hy.2⟩, rfl⟩
  obtain ⟨x, rfl⟩ := hr.ge hz
  obtain ⟨hcl, ⟨φ⟩⟩ := hm.toOther.boundary_circles.2 x
  let e : C(Circle, A) := ⟨fun u => j (φ.symm u), hj.continuous.comp
    (continuous_subtype_val.comp φ.symm.continuous)⟩
  have her : range e = j '' connectedComponent x := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, (φ.symm u).2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨φ ⟨v, hv⟩, by simp [e]⟩
  obtain ⟨U, hU, hUx⟩ := hj.isInducing.isOpen_iff.1 hcl.2
  refine ⟨e, hj.comp (IsEmbedding.subtypeVal.comp φ.symm.isEmbedding), ?_, U, hU, ?_⟩
  · rw [her]
    refine Subset.antisymm ((isPreconnected_connectedComponent.image j hj.continuous.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem j mem_connectedComponent)
        ((image_subset_range _ _).trans hr.le)) fun y hy => ?_
    obtain ⟨v, rfl⟩ := hr.ge (connectedComponentIn_subset _ _ hy)
    refine mem_image_of_mem j (IsPreconnected.subset_connectedComponent
      (s := j ⁻¹' connectedComponentIn (F ∩ boundary 3 A) (j x)) ?_
      (mem_connectedComponentIn hz) hy)
    rw [← hj.isInducing.isPreconnected_image, image_preimage_eq_of_subset
      ((connectedComponentIn_subset _ _).trans hr.ge)]
    exact isPreconnected_connectedComponentIn
  · rw [her, ← hUx, image_preimage_eq_range_inter, hr]

/-- The rim has finitely many components. -/
theorem finite_rim_components [CompactSpace A] {F : Set A} (hF : IsClosed F)
    (hp : IsProperSubmanifold 3 2 F) (hm : IsTopologicalManifold 2 F) :
    {Γ | ∃ z ∈ F ∩ boundary 3 A, Γ = connectedComponentIn (F ∩ boundary 3 A) z}.Finite := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  have hb : Canon.manifoldBoundary 2 F = boundary 2 F :=
    (boundary_eq_other_of_other hm.toOther).symm
  let j : Canon.manifoldBoundary 2 F → A := fun x => (x : F)
  have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  have hjr : range j ⊆ F ∩ boundary 3 A := range_subset_iff.2 fun x =>
    ⟨x.1.2, (hp.mem_boundary_subtype_iff x.1).1 (hb ▸ x.2)⟩
  have := hm.toOther.boundary_circles.1
  refine (Set.finite_range fun c : ConnectedComponents (Canon.manifoldBoundary 2 F) =>
    connectedComponentIn (F ∩ boundary 3 A) (j c.out)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have hzm : (⟨z, hz.1⟩ : F) ∈ Canon.manifoldBoundary 2 F :=
    hb ▸ (hp.mem_boundary_subtype_iff ⟨z, hz.1⟩).2 hz.2
  set x : Canon.manifoldBoundary 2 F := ⟨⟨z, hz.1⟩, hzm⟩
  refine ⟨ConnectedComponents.mk x, connectedComponentIn_eq ?_⟩
  have hout : x ∈ connectedComponent (Quotient.out (ConnectedComponents.mk x)) := by
    rw [ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq (ConnectedComponents.mk x))]
    exact mem_connectedComponent
  exact (isPreconnected_connectedComponent.image j hj.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem j mem_connectedComponent)
    ((image_subset_range _ _).trans hjr) ⟨x, hout, rfl⟩

/-- A piece in a part of a circle whose frontier on the circle is marked is an arc between marked
points, unless it is the whole circle. -/
theorem exists_arc_of_ne_range {M : Type*} [TopologicalSpace M] [T2Space M] {e : Circle → M}
    (he : IsEmbedding e) {R N : Set M} (hR : IsClosed R)
    (hfr : R ∩ closure (range e \ R) ⊆ N) {u : Circle} (hu : e u ∉ R) {z : M}
    (hz : z ∈ range e ∩ R) :
    ∃ a b, a ≤ b ∧ InjOn (fun t => e (Circle.exp t)) (Icc a b) ∧
      (fun t => e (Circle.exp t)) '' Icc a b = connectedComponentIn (range e ∩ R) z ∧
      e (Circle.exp a) ∈ N ∧ e (Circle.exp b) ∈ N := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  set φ : ℝ → M := fun t => e (Circle.exp t) with hφdef
  have hφ : Continuous φ := he.continuous.comp Circle.exp.continuous
  set Γ := connectedComponentIn (range e ∩ R) z
  have hΓsub : Γ ⊆ range e ∩ R := connectedComponentIn_subset _ _
  have hΓc : IsCompact Γ := by
    have hK : IsCompact (range e ∩ R) := (isCompact_range he.continuous).inter_right hR
    have hcl : IsClosed Γ := by
      have hsub : closure Γ ⊆ range e ∩ R := closure_minimal hΓsub hK.isClosed
      refine isClosed_of_closure_subset ?_
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hz)) hsub
    exact hK.of_isClosed_subset hcl hΓsub
  have hend : φ θ ∉ R := hu
  have hend' : φ (θ + 2 * π) ∉ R := by
    show e (Circle.exp _) ∉ R
    rwa [Circle.periodic_exp θ]
  set J := Icc θ (θ + 2 * π) ∩ φ ⁻¹' Γ
  have hJc : IsCompact J := isCompact_Icc.inter_right (hΓc.isClosed.preimage hφ)
  have hJo : J ⊆ Ioo θ (θ + 2 * π) := fun t ht =>
    ⟨ht.1.1.lt_of_ne fun e' => hend (e' ▸ (hΓsub ht.2).2),
      ht.1.2.lt_of_ne fun e' => hend' (e' ▸ (hΓsub ht.2).2)⟩
  have hinj : InjOn φ J := fun x hx y hy hxy => Circle.exp_injOn_Ico (by simp)
    ⟨(hJo hx).1.le, (hJo hx).2⟩ ⟨(hJo hy).1.le, (hJo hy).2⟩ (he.injective hxy)
  have himg : φ '' J = Γ := Subset.antisymm (image_subset_iff.2 fun t ht => ht.2) fun y hy => by
    obtain ⟨⟨v, rfl⟩, -⟩ := hΓsub hy
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    obtain ⟨t, ht, hts⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos s θ
    rw [hts] at hy ⊢
    exact ⟨t, ⟨Ico_subset_Icc_self ht, hy⟩, rfl⟩
  have hJconn : IsConnected J := by
    have : CompactSpace J := isCompact_iff_compactSpace.1 hJc
    let ψ : J ≃ₜ φ '' J := Continuous.homeoOfEquivCompactToT2
      (f := (InjOn.bijOn_image hinj).equiv φ)
      ((hφ.comp continuous_subtype_val).subtype_mk _)
    have hc : IsConnected (φ '' J) :=
      himg ▸ isConnected_connectedComponentIn_iff.2 hz
    have := isConnected_iff_connectedSpace.1 hc
    exact isConnected_iff_connectedSpace.2 (ψ.symm.surjective.connectedSpace ψ.symm.continuous)
  have hJI : J = Icc (sInf J) (sSup J) := eq_Icc_of_connected_compact hJconn hJc
  set a := sInf J
  set b := sSup J
  have hab : a ≤ b := nonempty_Icc.1 (hJI ▸ hJconn.nonempty)
  have haJ : a ∈ J := hJI.ge (left_mem_Icc.2 hab)
  have hbJ : b ∈ J := hJI.ge (right_mem_Icc.2 hab)
  refine ⟨a, b, hab, hJI ▸ hinj, hJI ▸ himg, ?_, ?_⟩
  · by_contra hN
    have hnot : φ a ∉ closure (range e \ R) := fun h => hN (hfr ⟨(hΓsub haJ.2).2, h⟩)
    obtain ⟨l, r, har, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1 (Filter.inter_mem
      (Ioi_mem_nhds (hJo haJ).1) (hφ.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hnot)))
    obtain ⟨t, hlt, hta⟩ := exists_between har.1
    have hsub : φ '' Icc t a ⊆ Γ := (isPreconnected_Icc.image φ hφ.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem φ (right_mem_Icc.2 hta.le))
        (by
          rintro _ ⟨s, hs, rfl⟩
          refine ⟨mem_range_self _, by_contra fun hsR => ?_⟩
          exact (hlr ⟨hlt.trans_le hs.1, hs.2.trans_lt har.2⟩).2
            (subset_closure ⟨mem_range_self _, hsR⟩)) |>.trans_eq
      (connectedComponentIn_eq haJ.2).symm
    have htJ : t ∈ J := ⟨⟨((hlr ⟨hlt, hta.trans har.2⟩).1 : θ < t).le,
      hta.le.trans haJ.1.2⟩, hsub (mem_image_of_mem φ (left_mem_Icc.2 hta.le))⟩
    exact hta.not_ge (hJI.le htJ).1
  · by_contra hN
    have hnot : φ b ∉ closure (range e \ R) := fun h => hN (hfr ⟨(hΓsub hbJ.2).2, h⟩)
    obtain ⟨l, r, hbr, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1 (Filter.inter_mem
      (Iio_mem_nhds (hJo hbJ).2) (hφ.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hnot)))
    obtain ⟨t, hbt, htr⟩ := exists_between hbr.2
    have hsub : φ '' Icc b t ⊆ Γ := (isPreconnected_Icc.image φ hφ.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem φ (left_mem_Icc.2 hbt.le))
        (by
          rintro _ ⟨s, hs, rfl⟩
          refine ⟨mem_range_self _, by_contra fun hsR => ?_⟩
          exact (hlr ⟨hbr.1.trans_le hs.1, hs.2.trans_lt htr⟩).2
            (subset_closure ⟨mem_range_self _, hsR⟩)) |>.trans_eq
      (connectedComponentIn_eq hbJ.2).symm
    have htJ : t ∈ J := ⟨⟨hbJ.1.1.trans hbt.le,
      ((hlr ⟨hbr.1.trans hbt, htr⟩).1 : t < θ + 2 * π).le⟩,
      hsub (mem_image_of_mem φ (right_mem_Icc.2 hbt.le))⟩
    exact hbt.not_ge (hJI.le htJ).2

/-- A line cut at two or more of its points, or a circle, falls apart. -/
theorem not_isPreconnected_periodic {W : Type*} [TopologicalSpace W] [T2Space W] {Γ : ℝ → W}
    (hΓ : Continuous Γ) {l α β : ℝ} (hper : Periodic Γ l) (hinj : InjOn Γ (Ico α (α + l)))
    (hl : 0 < l) (hα : α < β) (hβ : β < α + l) :
    ¬ IsPreconnected (range Γ \ {Γ α, Γ β}) := fun h => by
  have hP : IsClosed (Γ '' Icc α β) := (isCompact_Icc.image hΓ).isClosed
  have hQ : IsClosed (Γ '' Icc β (α + l)) := (isCompact_Icc.image hΓ).isClosed
  obtain ⟨m, hm⟩ := exists_between hα
  obtain ⟨m', hm'⟩ := exists_between hβ
  have hne : ∀ t, α < t → t < α + l → t ≠ β → Γ t ∉ ({Γ α, Γ β} : Set W) := fun t h1 h2 h3 h' => by
    rcases h' with e | e
    · exact h1.ne' (hinj ⟨h1.le, h2⟩ ⟨le_rfl, by linarith⟩ e)
    · exact h3 (hinj ⟨h1.le, h2⟩ ⟨hα.le, hβ⟩ e)
  obtain ⟨y, hy, ⟨s, hs, rfl⟩, t, ht, hst⟩ := isPreconnected_closed_iff.1 h _ _ hP hQ
    (fun y hy => by
      obtain ⟨⟨x, rfl⟩, -⟩ := hy
      obtain ⟨t, ht, hxt⟩ := hper.exists_mem_Ico hl x α
      rw [hxt]
      rcases le_total t β with h' | h'
      exacts [Or.inl ⟨t, ⟨ht.1, h'⟩, rfl⟩, Or.inr ⟨t, ⟨h', ht.2.le⟩, rfl⟩])
    ⟨Γ m, ⟨mem_range_self _, hne m hm.1 (hm.2.trans hβ) hm.2.ne⟩, m, ⟨hm.1.le, hm.2.le⟩, rfl⟩
    ⟨Γ m', ⟨mem_range_self _, hne m' (hα.trans hm'.1) hm'.2 hm'.1.ne'⟩, m', ⟨hm'.1.le, hm'.2.le⟩,
      rfl⟩
  have hsα : s ≠ α := fun e => hy.2 (Or.inl (by rw [e]))
  have hsβ : s ≠ β := fun e => hy.2 (Or.inr (by rw [e]; rfl))
  rcases ht.2.eq_or_lt with e | htl
  · exact hy.2 (Or.inl (by rw [← hst, e, hper]))
  · have := hinj ⟨hs.1, hs.2.trans_lt hβ⟩ ⟨hα.le.trans ht.1, htl⟩ hst.symm
    exact hsβ (le_antisymm hs.2 (this ▸ ht.1))

/-- The frontier of the trace of the rim in the cusps is on sides. -/
private theorem IsNormalCut.frontier_rim (hn : IsNormalCut A C L S) :
    (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A) ∩
        closure ((Subtype.val ⁻¹' S ∩ boundary 3 A) \ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) ⊆
      Subtype.val ⁻¹' L := fun z ⟨⟨hzS, hzC⟩, hz⟩ => by
  refine hn.rim_frontier ⟨⟨hzS, hzC⟩, ?_⟩
  refine closure_mono ?_ (_root_.mem_closure_image continuous_subtype_val.continuousAt hz)
  rintro _ ⟨y, ⟨⟨hyS, hyb⟩, hy⟩, rfl⟩
  exact ⟨mem_image_of_mem _ hyb, fun h => hy ⟨hyS, h⟩⟩

/-- A null-homotopic loop lifts to the cover. -/
theorem exists_lift_of_nullhomotopic {M W : Type*} [TopologicalSpace M] [TopologicalSpace W]
    {p : W → M} (hp : IsCoveringMap p) (hsurj : Surjective p) {X : Type*} [TopologicalSpace X]
    {f : C(X, M)} (hf : f.Nullhomotopic) : ∃ g : C(X, W), ∀ x, p (g x) = f x := by
  obtain ⟨m, ⟨H⟩⟩ := hf
  obtain ⟨w, hw⟩ := hsurj m
  exact ⟨⟨fun x => hp.liftHomotopy H.symm.toContinuousMap (ContinuousMap.const X w)
      (fun a => by simp [hw]) (1, x), by fun_prop⟩, fun x => by
    have := congrFun (hp.liftHomotopy_lifts H.symm.toContinuousMap (ContinuousMap.const X w)
      (fun a => by simp [hw])) (1, x)
    simpa using this⟩

/-- **The rim pieces of a normal cut in the cusps**: arcs whose two ends alone are on sides and
lift to different lifted sides, and circles that miss the sides and are not null-homotopic. -/
theorem IsNormalCut.rim_piece_cases [CompactSpace A] (hn : IsNormalCut A C L S)
    (hC : C ⊆ setBoundary A) (hCc : IsClosed C)
    (hS : IsClosed (Subtype.val ⁻¹' S : Set A))
    (hp : IsProperSubmanifold 3 2 (Subtype.val ⁻¹' S : Set A))
    (hm : IsTopologicalManifold 2 (Subtype.val ⁻¹' S : Set A))
    {W : Type} [TopologicalSpace W] {p : W → A} (hW : Canon.IsUniversalCover p) {z : A}
    (hz : z ∈ Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) :
    (∃ c : C(unitInterval, A), Injective c ∧
        range c = connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) z ∧
        (∀ t, (c t : E) ∈ L ↔ t = 0 ∨ t = 1) ∧
        ∀ g : C(unitInterval, W), (∀ t, p (g t) = c t) →
          g 1 ∉ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) (g 0)) ∨
    ∃ e : C(Circle, A), IsEmbedding e ∧
        range e = connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) z ∧
        range e = connectedComponentIn (Subtype.val ⁻¹' S ∩ boundary 3 A) z ∧
        (∀ u, (e u : E) ∉ L) ∧ ¬ e.Nullhomotopic := by
  set R : Set A := Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C
  set T : Set A := Subtype.val ⁻¹' S ∩ boundary 3 A
  have hRT : R ⊆ T := fun y hy => by
    obtain ⟨w, hw, hwy⟩ := hC hy.2
    exact ⟨hy.1, Subtype.ext hwy ▸ hw⟩
  have hRc : IsClosed R := hS.inter (hCc.preimage continuous_subtype_val)
  obtain ⟨e, he, her, U, hU, heU⟩ := exists_rim_circle hS hp hm (hRT hz)
  have heT : range e ⊆ T := her ▸ connectedComponentIn_subset _ _
  have hcomp : connectedComponentIn (range e ∩ R) z = connectedComponentIn R z := by
    refine Subset.antisymm (connectedComponentIn_mono z inter_subset_right)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hz) fun y hy => ⟨?_, connectedComponentIn_subset _ _ hy⟩)
    exact her.ge (connectedComponentIn_mono z hRT hy)
  obtain ⟨w, rfl⟩ := hW.surjective z
  have : T2Space W := ⟨fun x y hxy => by
    by_cases h : p x = p y
    · exact hW.isCoveringMap.isSeparatedMap x y h hxy
    · exact separated_by_continuous hW.isCoveringMap.continuous h⟩
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  have : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  set Z := connectedComponentIn (p ⁻¹' R) w
  have hZ : p '' Z ⊆ connectedComponentIn R (p w) :=
    (isPreconnected_connectedComponentIn.image p hW.isCoveringMap.continuous.continuousOn
      ).subset_connectedComponentIn ⟨w, mem_connectedComponentIn hz, rfl⟩
      ((image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset _ _))
  by_cases hout : range e ⊆ R
  · right
    have hΓ : range e = connectedComponentIn R (p w) := by
      rw [← hcomp, inter_eq_left.2 hout]
      exact Subset.antisymm ((isPreconnected_range e.continuous).subset_connectedComponentIn
        (her.ge (mem_connectedComponentIn (hRT hz))) subset_rfl) (connectedComponentIn_subset _ _)
    obtain ⟨Γ, hΓc, hΓp, hΓr, hΓcases⟩ :=
      exists_lifted_circle hW.isCoveringMap he (Q := R) hz hΓ
    have hd : Disjoint Z (p ⁻¹' (Subtype.val ⁻¹' L)) := by
      rw [disjoint_left]
      rintro y hy hyL
      obtain ⟨α, rfl⟩ := hΓr.ge hy
      rcases hn.span W p hW w hz with hd | ⟨a, b, hab, hne⟩
      · exact disjoint_left.1 hd hy (Or.inl hyL)
      have hne' : a ≠ b := fun h => hne (h ▸ rfl)
      have hpts : ∀ t, (p (Γ t) : E) ∈ L → Γ t = a ∨ Γ t = b := fun t ht =>
        hab.le ⟨hΓr.le (mem_range_self t), ht⟩
      rcases hΓcases with ⟨hinj, -⟩ | ⟨⟨l, hl, hper, hinj⟩, -⟩
      · have hinf : (range fun k : ℕ => Γ (α + k * (2 * π))).Infinite :=
          infinite_range_of_injective fun i j h => by
            have := hinj h
            exact_mod_cast (mul_right_cancel₀ (by positivity : (2 * π) ≠ 0)
              (add_left_cancel this) : (i : ℝ) = j)
        refine hinf ((Set.toFinite {a, b}).subset (range_subset_iff.2 fun k => hpts _ ?_))
        rw [hΓp, Circle.periodic_exp.nat_mul k α, ← hΓp]
        exact hyL
      · obtain ⟨⟨s, hs⟩, hsL⟩ : a ∈ range Γ ∩ p ⁻¹' (Subtype.val ⁻¹' L) :=
          hΓr.symm ▸ hab.ge (mem_insert a _)
        obtain ⟨⟨s', hs'⟩, -⟩ : b ∈ range Γ ∩ p ⁻¹' (Subtype.val ⁻¹' L) :=
          hΓr.symm ▸ hab.ge (mem_insert_of_mem a rfl)
        obtain ⟨t, ht, hts⟩ := hper.exists_mem_Ico hl s' s
        have htb : Γ t = b := hts.symm.trans hs'
        have hst : s < t := ht.1.lt_of_ne fun e => hne' (by rw [← hs, ← htb, e])
        refine not_isPreconnected_periodic hΓc hper (hinj s) hl hst ht.2 ?_
        have := (hn.rim_arc W p hW w hz).1
        rw [← sdiff_self_inter, hab] at this
        rwa [hΓr, hs, htb]
    refine ⟨e, he, hΓ, her, fun u hu => ?_, fun hnull => ?_⟩
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      exact disjoint_left.1 hd (hΓr.le (mem_range_self θ))
        (show (p (Γ θ) : E) ∈ L by rw [hΓp]; exact hu)
    obtain ⟨g, hg⟩ := exists_lift_of_nullhomotopic hW.isCoveringMap hW.surjective hnull
    obtain ⟨w', hw'⟩ : ∃ w', g 1 = w' := ⟨_, rfl⟩
    have hw'R : p w' ∈ R := hw' ▸ (hg 1).symm ▸ hout (mem_range_self 1)
    have he' : range e = connectedComponentIn R (p w') :=
      hΓ.trans (connectedComponentIn_eq (hΓ.le ⟨1, (hg 1).symm.trans (congrArg p hw')⟩))
    obtain ⟨Δ, hΔc, hΔp, hΔr, -⟩ := exists_lifted_circle hW.isCoveringMap he hw'R he'
    obtain ⟨s, hs⟩ := hΔr.ge (mem_connectedComponentIn hw'R)
    have hsw : Circle.exp s = 1 := he.injective (by rw [← hΔp, hs, ← hw', hg])
    have heq : (fun t => g (Circle.exp t)) = Δ := hW.isCoveringMap.eq_of_comp_eq (by fun_prop) hΔc
      (funext fun t => by simp [hg, hΔp]) s (by rw [hsw, hs, hw'])
    have hsub : connectedComponentIn (p ⁻¹' R) w' ⊆ range g :=
      hΔr.symm.le.trans (by rw [← heq]; exact range_subset_iff.2 fun t => mem_range_self _)
    have hdisj : Disjoint (connectedComponentIn (p ⁻¹' R) w') (p ⁻¹' (Subtype.val ⁻¹' L)) := by
      rw [disjoint_left]
      intro y hy hyL
      obtain ⟨u, rfl⟩ := hsub hy
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      exact disjoint_left.1 hd (hΓr.le (mem_range_self θ))
        (show (p (Γ θ) : E) ∈ L by rw [hΓp, ← hg]; exact hyL)
    refine ((hn.rim_arc W p hW w' hw'R).2 hdisj).2
      ((isCompact_range g.continuous).of_isClosed_subset ?_ hsub)
    rw [← hΔr, ← heq, range_comp' g Circle.exp, Circle.exp_surjective.range_eq, image_univ]
    have := hW.isCoveringMap.isLocalHomeomorph
    exact (isCompact_range g.continuous).isClosed
  left
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := not_subset.1 hout
  obtain ⟨a, b, hab, hinj, himg, haL, hbL⟩ := exists_arc_of_ne_range he hRc
    (N := Subtype.val ⁻¹' L) (fun y ⟨hyR, hy⟩ => hn.frontier_rim
      ⟨hyR, closure_mono (sdiff_subset_sdiff_left heT) hy⟩) hu
    (z := p w) ⟨her.ge (mem_connectedComponentIn (hRT hz)), hz⟩
  rw [hcomp] at himg
  have hlt : a < b := hab.lt_of_ne fun h => by
    subst h
    rw [Icc_self, image_singleton] at himg
    rcases hn.span W p hW w hz with hd | ⟨x, y, hxy, hne⟩
    · refine disjoint_left.1 hd (mem_connectedComponentIn hz) (Or.inl ?_)
      have : p w = e (Circle.exp a) := himg.ge (mem_connectedComponentIn hz)
      show p w ∈ Subtype.val ⁻¹' L
      rw [this]
      exact haL
    · refine hne (congrArg _ ?_)
      have hsub : p '' Z ⊆ {e (Circle.exp a)} := hZ.trans himg.ge
      have hZc : Z.Subsingleton := fun u hu v hv =>
        IsPreconnected.constant_of_mapsTo (f := id) isPreconnected_connectedComponentIn
          (T := p ⁻¹' {e (Circle.exp a)}) ⟨(hW.isCoveringMap _).1⟩ continuousOn_id
          (fun y hy => hsub (mem_image_of_mem p hy)) hu hv
      exact hZc (hxy.ge (mem_insert x _)).1 (hxy.ge (mem_insert_of_mem x rfl)).1
  let c : C(unitInterval, A) := ⟨fun t => e (Circle.exp (a + t * (b - a))), by fun_prop⟩
  have hct : ∀ t : unitInterval, a + t * (b - a) ∈ Icc a b := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  have hcinj : Injective c := fun s t h => Subtype.ext <| mul_right_cancel₀ (sub_pos.2 hlt).ne'
    (add_left_cancel (hinj (hct s) (hct t) h))
  have hcr : range c = connectedComponentIn R (p w) := by
    rw [← himg]
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, hct t, rfl⟩) ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨⟨(s - a) / (b - a), div_nonneg (by linarith [hs.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hs.2])⟩, ?_⟩
    simp only [c, ContinuousMap.coe_mk]
    rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne', add_sub_cancel]
  have hc0 : (c 0 : E) ∈ L := by simpa [c] using haL
  have hc1 : (c 1 : E) ∈ L := by simpa [c] using hbL
  have hcR : ∀ t, c t ∈ R := fun t => connectedComponentIn_subset R (p w) (hcr.le (mem_range_self t))
  -- a lift of the arc is the whole lifted piece
  have hlift : ∀ g : C(unitInterval, W), (∀ t, p (g t) = c t) →
      ∃ α β, connectedComponentIn (p ⁻¹' R) (g 0) ∩ p ⁻¹' (Subtype.val ⁻¹' L) = {α, β} ∧
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) α ≠
          connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) β ∧
        range g = connectedComponentIn (p ⁻¹' R) (g 0) := fun g hg => by
    let θ : unitInterval ≃ₜ range c :=
      (c.continuous.isClosedEmbedding hcinj).isEmbedding.toHomeomorph
    have : ContractibleSpace (range c) := θ.symm.contractibleSpace
    have : LocallyPathConnectedSpace (range c) := θ.symm.isOpenEmbedding.locallyPathConnectedSpace
    have hg0 : p (g 0) ∈ range c := ⟨0, (hg 0).symm⟩
    obtain ⟨σ, hσp, hσ0, hσr⟩ := exists_section_component hW.isCoveringMap hg0
    have hσg : (fun t => σ (θ t)) = g := hW.isCoveringMap.eq_of_comp_eq (by fun_prop) g.continuous
      (funext fun t => (hσp (θ t)).trans (hg t).symm) 0 (by
        rw [← hσ0]
        exact congrArg σ (Subtype.ext (hg 0).symm))
    have hg0R : p (g 0) ∈ R := (hg 0).symm ▸ hcR 0
    have hrange : range g = connectedComponentIn (p ⁻¹' R) (g 0) := by
      conv_lhs => rw [← hσg, range_comp' σ θ, θ.surjective.range_eq, image_univ, hσr]
      refine Subset.antisymm (connectedComponentIn_mono _ (preimage_mono
        (hcr.le.trans (connectedComponentIn_subset _ _)))) ?_
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hg0R) fun y hy => ?_
      show p y ∈ range c
      rw [hcr, connectedComponentIn_eq (hcr.le hg0)]
      exact (isPreconnected_connectedComponentIn.image p
        hW.isCoveringMap.continuous.continuousOn).subset_connectedComponentIn
        ⟨g 0, mem_connectedComponentIn hg0R, rfl⟩
        ((image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset _ _))
        ⟨y, hy, rfl⟩
    rcases hn.span W p hW (g 0) hg0R with hd | ⟨α, β, hαβ, hne⟩
    · exact absurd (Or.inl (show (p (g 0) : E) ∈ L from (hg 0).symm ▸ hc0))
        (disjoint_left.1 hd (mem_connectedComponentIn hg0R))
    · exact ⟨α, β, hαβ, hne, hrange⟩
  have hends : ∀ g : C(unitInterval, W), (∀ t, p (g t) = c t) →
      connectedComponentIn (p ⁻¹' R) (g 0) ∩ p ⁻¹' (Subtype.val ⁻¹' L) = {g 0, g 1} ∧
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) (g 0) ≠
          connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) (g 1) := fun g hg => by
    obtain ⟨α, β, hαβ, hne, hr⟩ := hlift g hg
    have h0 : g 0 ∈ ({α, β} : Set W) := hαβ.le ⟨hr.le (mem_range_self 0),
      show (p (g 0) : E) ∈ L from (hg 0).symm ▸ hc0⟩
    have h1 : g 1 ∈ ({α, β} : Set W) := hαβ.le ⟨hr.le (mem_range_self 1),
      show (p (g 1) : E) ∈ L from (hg 1).symm ▸ hc1⟩
    have h01 : g 0 ≠ g 1 := fun h => zero_ne_one (hcinj (by rw [← hg, ← hg, h]) :
      (0 : unitInterval) = 1)
    rcases h0 with rfl | rfl <;> rcases h1 with h1 | h1
    · exact absurd h1.symm h01
    · exact ⟨h1 ▸ hαβ, h1 ▸ hne⟩
    · exact ⟨by rw [h1, pair_comm]; exact hαβ, h1 ▸ hne.symm⟩
    · exact absurd h1.symm h01
  refine ⟨c, hcinj, hcr, fun t => ⟨fun ht => ?_, ?_⟩, fun g hg hmem => ?_⟩
  · have := hW.isCoveringMap
    obtain ⟨g, ⟨-, hg⟩, -⟩ := this.existsUnique_continuousMap_lifts c 0 (hW.surjective (c 0)).choose
      (hW.surjective (c 0)).choose_spec
    have hg' : ∀ s, p (g s) = c s := congrFun hg
    obtain ⟨α, β, -, -, hr⟩ := hlift g hg'
    rcases (hends g hg').1.le ⟨hr.le (mem_range_self t),
      show (p (g t) : E) ∈ L from (hg' t).symm ▸ ht⟩ with h | h
    · exact Or.inl (hcinj (by rw [← hg', ← hg', h]))
    · exact Or.inr (hcinj (by rw [← hg', ← hg', mem_singleton_iff.1 h]))
  · rintro (rfl | rfl)
    exacts [hc0, hc1]
  · exact (hends g hg).2 (connectedComponentIn_eq hmem)

/-- **There are finitely many rim pieces.** -/
theorem IsNormalCut.finite_rim_pieces [CompactSpace A] (hn : IsNormalCut A C L S)
    (hC : C ⊆ setBoundary A) (hCc : IsClosed C)
    (hS : IsClosed (Subtype.val ⁻¹' S : Set A))
    (hp : IsProperSubmanifold 3 2 (Subtype.val ⁻¹' S : Set A))
    (hm : IsTopologicalManifold 2 (Subtype.val ⁻¹' S : Set A)) (hfin : (L ∩ S).Finite)
    {W : Type} [TopologicalSpace W] {p : W → A} (hW : Canon.IsUniversalCover p) :
    {Γ | ∃ z ∈ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A),
      Γ = connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) z}.Finite := by
  refine (((hfin.preimage Subtype.val_injective.injOn).image fun y : A =>
    connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) y).union
      (finite_rim_components hS hp hm)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  rcases hn.rim_piece_cases hC hCc hS hp hm hW hz with ⟨c, -, hcr, hcL, -⟩ | ⟨e, -, her, her', -, -⟩
  · have h0 := hcr.le (mem_range_self 0)
    exact Or.inl ⟨c 0, ⟨(hcL 0).2 (Or.inl rfl), (connectedComponentIn_subset _ _ h0).1⟩,
      (connectedComponentIn_eq h0).symm⟩
  · refine Or.inr ⟨z, ⟨hz.1, ?_⟩, her.symm.trans her'⟩
    obtain ⟨w, hw, hwz⟩ := hC hz.2
    exact Subtype.ext hwz ▸ hw

end Manifold3.Hyperbolisation
