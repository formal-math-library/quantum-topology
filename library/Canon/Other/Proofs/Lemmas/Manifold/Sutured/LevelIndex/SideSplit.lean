import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.BorderedFill
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutCount
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutPush
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.EdgeAdapted
import Canon.Other.Proofs.Lemmas.Topology.CirclePreconnectedCompl

/-!
# A pattern whose sutures split its edge

The sutures split the edge in two halves, and the loops of either half that bound discs in the
piece bound discs in the edge off the filled sutures. So an essential curve that bounds in the
piece crosses twice, and in a planar face a curve whose companions are trivial bounds in the
piece. So the index is not negative, as for the product of a surface and an interval.

Original definition: the pattern of the collar in the level argument for the genus bound in zero
surgery.

## Main definitions

* `Canon.Sutured.Pattern.IsBorderedLevel`, `Canon.Sutured.Pattern.IsSplit`

## Main results

* `Canon.Sutured.Pattern.IsBorderedLevel.index_nonneg`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped unitInterval

namespace Canon.Sutured

open Chartwise

variable {N : Type} [TopologicalSpace N]

/-- A sphere meets the pattern in a bordered region, and the sutures in finitely many points. -/
structure Pattern.IsBorderedLevel (p : Pattern N) (L : Set N) : Prop where
  edge_subset : p.edge ⊆ p.side
  hasPlaneCharts_edge : HasPlaneCharts p.edge
  filled_subset : p.filled ⊆ p.sutures
  isClosed_filled : IsClosed p.filled
  finite_sutures : (p.sutures ∩ L).Finite
  bordered : IsBorderedRegion L (p.side ∩ L) (p.edge ∩ L)
  sphere : Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The closed halves `W true` and `W false` of the edge have only sutures in common, both are
seen beside a filled point of the level, near which all sutures are filled, and a loop of a half
off the filled sutures that bounds a disc in the piece bounds one in the edge off them. -/
structure Pattern.IsSplit (p : Pattern N) (L : Set N) (W : Bool → Set N) : Prop where
  isClosed : ∀ e, IsClosed (W e)
  cover : p.edge ⊆ W true ∪ W false
  inter : p.edge ∩ (W true ∩ W false) ⊆ p.sutures
  filled_nhds : ∀ x ∈ p.filled ∩ L, ∀ᶠ y in 𝓝 x, y ∈ p.sutures → y ∈ p.filled
  beside : ∀ x ∈ p.filled ∩ L, ∀ e, x ∈ closure (connectedComponentIn (p.edge ∩ L) x \ W e)
  push : ∀ e, ∀ f : ℂ → N, ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) p.side →
    MapsTo f (sphere 0 1) ((p.edge \ p.filled) ∩ W e) →
    ∃ f' : ℂ → N, ContinuousOn f' (closedBall 0 1) ∧
      MapsTo f' (closedBall 0 1) (p.edge \ p.filled) ∧ EqOn f' f (sphere 0 1)

namespace Pattern.IsBorderedLevel

variable [T2Space N] {p : Pattern N} {L c : Set N} {W : Bool → Set N}

/-- A curve of a split pattern that bounds a disc in the piece and none in the edge off the filled
sutures crosses twice. -/
theorem two_le_minCrossing (h : p.IsBorderedLevel L) (hW : p.IsSplit L W)
    (hc : c ∈ p.curves L) (hess : ¬ p.IsTrivial c)
    (hdisc : ∀ γ : C(Circle, N), range γ ⊆ c → ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧
      MapsTo f (closedBall 0 1) p.side ∧ ∀ θ : Circle, f θ = γ θ) :
    2 ≤ p.minCrossing c := by
  obtain ⟨x₀, hx₀, rfl⟩ := hc
  set c := connectedComponentIn (p.edge ∩ L) x₀
  have hcE : c ⊆ p.edge ∩ L := connectedComponentIn_subset _ _
  obtain ⟨δ, hδi, hδ⟩ := h.bordered.exists_circle hx₀
  have hfin : (c ∩ p.sutures).Finite :=
    h.finite_sutures.subset fun x hx => ⟨hx.2, (hcE hx.1).2⟩
  have hδfin : (δ ⁻¹' p.sutures).Finite := by
    refine Finite.of_finite_image (hfin.subset ?_) hδi.injOn
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨hδ.subset (mem_range_self θ), hθ⟩
  obtain ⟨γ, hγ, hγfin, hγn⟩ := Pattern.exists_isMoved_minCrossing
    (Pattern.isMoved_self hδi hδ fun x hx => (hcE hx).1) hδfin
  by_contra hlt
  have hsub : (γ ⁻¹' p.sutures).Subsingleton := fun u hu v hv =>
    (ncard_le_one hγfin).1 (hγn.le.trans (Nat.le_of_lt_succ (not_le.1 hlt))) u hu v hv
  obtain ⟨H, hHi, hHc, hH1, hH⟩ := hγ
  let γ₀ : C(Circle, N) := ⟨fun θ => H (0, θ), H.continuous.comp (Continuous.prodMk_right 0)⟩
  have hfix : ∀ θ, H (0, θ) ∈ p.filled → γ θ ∈ p.sutures := fun θ hθ => by
    rw [← hH1, (hH 1 θ).2.2 hθ]
    exact h.filled_subset hθ
  -- the moved curve is in one half
  set s := γ ⁻¹' p.sutures
  obtain ⟨e, he⟩ : ∃ e, ∀ θ, γ θ ∈ W e := by
    have hs : IsClosed s := hγfin.isClosed
    have hpre : IsPreconnected sᶜ := Circle.isPreconnected_compl hs hsub.isPreconnected
    have hγE : ∀ θ, γ θ ∈ p.edge := fun θ => hH1 θ ▸ (hH 1 θ).1
    have hcov : sᶜ ⊆ γ ⁻¹' W true ∪ γ ⁻¹' W false := fun θ _ => hW.cover (hγE θ)
    have hint : sᶜ ∩ (γ ⁻¹' W true ∩ γ ⁻¹' W false) = ∅ := eq_empty_iff_forall_notMem.2
      fun θ hθ => hθ.1 (hW.inter ⟨hγE θ, hθ.2⟩)
    obtain ⟨e, he⟩ : ∃ e, sᶜ ⊆ γ ⁻¹' W e := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _
        ((hW.isClosed true).preimage γ.continuous) ((hW.isClosed false).preimage γ.continuous)
        hcov hint with hl | hr
      exacts [⟨true, hl⟩, ⟨false, hr⟩]
    have hdense : Dense sᶜ := by
      rcases hsub.eq_empty_or_singleton with hs₀ | ⟨θ, hs₀⟩
      · simp [hs₀]
      · have : Nontrivial Circle := nontrivial_of_ne (Circle.exp Real.pi) 1 fun h' => by
          have := congrArg (fun z : Circle => (z : ℂ)) h'
          norm_num [Circle.coe_exp] at this
        exact hs₀ ▸ dense_compl_singleton θ
    exact ⟨e, fun θ => ((hW.isClosed e).preimage γ.continuous).closure_subset_iff.2 he
      (hdense θ)⟩
  by_cases hfill : ∃ θ₀, H (0, θ₀) ∈ p.filled
  · -- near a filled point the curve would stay in one half
    obtain ⟨θ₀, hθ₀⟩ := hfill
    set x := H (0, θ₀)
    have hxc : x ∈ c := hHc.subset (mem_range_self θ₀)
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hW.filled_nhds x ⟨hθ₀, (hcE hxc).2⟩)
    obtain ⟨U, hU, hUθ, hUO⟩ : ∃ U : Set Circle, IsOpen U ∧ θ₀ ∈ U ∧
        ∀ θ ∈ U, ∀ t, H (t, θ) ∈ O := by
      obtain ⟨u, v, -, hv, hu, hθv, huv⟩ := generalized_tube_lemma (isCompact_univ (X := I))
        (isCompact_singleton (x := θ₀)) (hOo.preimage H.continuous) (fun a ha => by
          show H a ∈ O
          rw [show a = (a.1, θ₀) from Prod.ext rfl (mem_singleton_iff.1 (mem_prod.1 ha).2),
            (hH a.1 θ₀).2.2 hθ₀]
          exact hxO)
      exact ⟨v, hv, hθv rfl, fun θ hθ t => huv (mk_mem_prod (hu (mem_univ t)) hθ)⟩
    have hstay : ∀ θ ∈ U, θ ≠ θ₀ → H (0, θ) ∈ W e := fun θ hθ hne => by
      have hoff : ∀ t, H (t, θ) ∉ p.sutures := fun t hs =>
        hne (hsub (hfix θ ((hH t θ).2.1.1 (hO _ (hUO θ hθ t) hs))) (hfix θ₀ hθ₀))
      have hcont : Continuous fun t => H (t, θ) := H.continuous.comp (Continuous.prodMk_left θ)
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hcont) _ _
        (hW.isClosed true) (hW.isClosed false) (range_subset_iff.2 fun t => hW.cover (hH t θ).1)
        (eq_empty_iff_forall_notMem.2 fun y ⟨⟨t, ht⟩, hy⟩ =>
          hoff t (hW.inter ⟨(hH t θ).1, by rw [show H (t, θ) = y from ht]; exact hy⟩)) with h' | h'
      all_goals
        have h1 := h' (mem_range_self 1)
        have h0 := h' (mem_range_self 0)
        cases e
      all_goals first
        | exact h0
        | exact absurd (hW.inter ⟨(hH 1 θ).1, h1, hH1 θ ▸ he θ⟩) (hoff 1)
        | exact absurd (hW.inter ⟨(hH 1 θ).1, hH1 θ ▸ he θ, h1⟩) (hoff 1)
    -- but it is seen on both sides
    obtain ⟨y, hyV, hy⟩ := mem_closure_iff_nhds.1 (hW.beside x ⟨hθ₀, (hcE hxc).2⟩ e)
      ((fun θ => H (0, θ)) '' Uᶜ)ᶜ
      ((hU.isClosed_compl.isCompact.image γ₀.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨θ, hθ, hθe⟩ => hθ (hHi hθe ▸ hUθ))
    rw [← show c = connectedComponentIn (p.edge ∩ L) x from connectedComponentIn_eq hxc] at hy
    replace hy : y ∈ (range fun θ => H (0, θ)) ∧ y ∉ W e := ⟨hHc.superset hy.1, hy.2⟩
    obtain ⟨⟨θ, rfl⟩, hye⟩ := hy
    refine hye (hstay θ (by_contra fun hθ => hyV ⟨θ, hθ, rfl⟩) fun e' => hye ?_)
    rw [e']
    have := he θ₀
    rw [← hH1, (hH 1 θ₀).2.2 hθ₀] at this
    exact this
  · -- the curve bounds in the edge
    push Not at hfill
    set S := p.edge \ p.filled
    have hHS : ∀ t θ, H (t, θ) ∈ S := fun t θ =>
      ⟨(hH t θ).1, fun hF => hfill θ ((hH t θ).2.1.1 hF)⟩
    have hSside : S ⊆ p.side := fun x hx => h.edge_subset hx.1
    let γS : C(Circle, S) := ⟨fun θ => ⟨γ θ, hH1 θ ▸ hHS 1 θ⟩, γ.continuous.subtype_mk _⟩
    let γ₀S : C(Circle, S) := ⟨fun θ => ⟨γ₀ θ, hHS 0 θ⟩, γ₀.continuous.subtype_mk _⟩
    have hhom : γ₀S.Homotopic γS := ⟨
      { toFun := fun a => ⟨H a, hHS a.1 a.2⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun θ => rfl
        map_one_left := fun θ => Subtype.ext (hH1 θ) }⟩
    let ι : C(S, p.side) := ⟨inclusion hSside, continuous_inclusion _⟩
    obtain ⟨f, hf, hfs, hfe⟩ := hdisc γ₀ hHc.subset
    obtain ⟨y, hy⟩ := nullhomotopic_of_disc hf hfs (ι.comp γ₀S) fun θ => (hfe θ).symm
    obtain ⟨g, hg, hgs, hge⟩ := exists_disc_of_nullhomotopic (ι.comp γS)
      ⟨y, ((ContinuousMap.Homotopic.refl ι).comp hhom).symm.trans hy⟩
    have hgW : MapsTo g (Metric.sphere 0 1) (S ∩ W e) := fun z hz => by
      have := hge ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩
      rw [show g z = γ ⟨z, _⟩ from this]
      exact ⟨(γS _).2, he _⟩
    obtain ⟨g', hg', hg's, hg'e⟩ := hW.push e g hg hgs hgW
    obtain ⟨y', hy'⟩ := nullhomotopic_of_disc hg' hg's γS fun θ =>
      ((hg'e (mem_sphere_zero_iff_norm.2 (Circle.norm_coe θ))).trans (hge θ)).symm
    obtain ⟨F, hF, hFS, hFe⟩ := exists_disc_of_nullhomotopic γ₀S ⟨y', hhom.trans hy'⟩
    classical
    have hST : HasPlaneCharts S := by
      refine h.hasPlaneCharts_edge.of_isOpenEmbedding (i := inclusion sdiff_subset)
        ⟨IsEmbedding.inclusion sdiff_subset, ?_⟩
      rw [range_inclusion]
      refine (congrArg IsOpen (Set.ext fun u => ?_)).mp
        (h.isClosed_filled.preimage continuous_subtype_val).isOpen_compl
      exact ⟨fun h' => ⟨u.2, h'⟩, fun h' => h'.2⟩
    obtain ⟨F', hF'c, hF'⟩ := exists_lift_subtype hF hFS (hFS (mem_closedBall_self zero_le_one))
    obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hST hF'c fun z hz w hw hzw => by
      have hz' := hF' z (sphere_subset_closedBall hz)
      rw [hzw, hF' w (sphere_subset_closedBall hw)] at hz'
      exact congrArg Subtype.val (hHi (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩)
        ((hFe ⟨z, hz⟩).symm.trans (hz'.symm.trans (hFe ⟨w, hw⟩))))
    refine hess ⟨fun z => G z, ⟨continuous_subtype_val.comp_continuousOn hG.continuousOn,
      fun z hz w hw hzw => hG.injOn hz hw (Subtype.ext hzw)⟩, fun z _ => (G z).2, ?_⟩
    rw [← image_image (fun y : S => (y : N)) G, hGs, image_image]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      simp only [hF' z (sphere_subset_closedBall hz)]
      rw [hFe ⟨z, hz⟩]
      exact hHc.subset (mem_range_self _)
    · obtain ⟨θ, rfl⟩ := hHc.superset hy
      exact ⟨θ, mem_sphere_zero_iff_norm.2 (Circle.norm_coe θ),
        (hF' θ (sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (Circle.norm_coe θ)))).trans
          (hFe θ)⟩

/-- The faces of a bordered level are finitely many. -/
theorem finite_faces (h : p.IsBorderedLevel L) : (p.faces L).Finite := by
  have hL := isPreconnected_of_homeomorph_sphere h.sphere
  by_cases e : p.side ∩ L = L
  · refine Subsingleton.finite ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact connectedComponentIn_eq ((e.symm ▸ hL).subset_connectedComponentIn hu subset_rfl hv)
  · exact h.bordered.finite_components hL e

/-- An essential curve of a split pattern that is alone in its face crosses twice. -/
theorem two_le_minCrossing_of_alone (h : p.IsBorderedLevel L) (hW : p.IsSplit L W) :
    ∀ F ∈ p.kept L, ∀ c ∈ p.essential L, c ⊆ F → (∀ c' ∈ p.essential L, c' ⊆ F → c' = c) →
      2 ≤ p.minCrossing c := by
  intro F ⟨hFf, _⟩ c hc hcF halone
  -- the face caps the curve off
  refine h.two_le_minCrossing hW hc.1 hc.2 fun γ hγ => ?_
  have hLK : IsPreconnected F := by
    obtain ⟨a, -, rfl⟩ := hFf
    exact isPreconnected_connectedComponentIn
  have hFX : F ⊆ p.side ∩ L := by
    obtain ⟨a, -, rfl⟩ := hFf
    exact connectedComponentIn_subset _ _
  have hF' := h.bordered.component h.finite_faces hFf
  have hcomp : ∀ y ∈ p.edge ∩ L ∩ F, connectedComponentIn (p.edge ∩ L ∩ F) y =
      connectedComponentIn (p.edge ∩ L) y := fun y hy => by
    refine (connectedComponentIn_mono y inter_subset_left).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy.1) fun u hu => ⟨connectedComponentIn_subset _ _ hu, ?_⟩)
    obtain ⟨a, -, rfl⟩ := hFf
    rw [connectedComponentIn_eq hy.2]
    exact connectedComponentIn_mono y (inter_subset_inter_left _ h.edge_subset) hu
  obtain ⟨x₀, hx₀, hx₀c⟩ := hc.1
  have hx₀F : x₀ ∈ p.edge ∩ L ∩ F := ⟨hx₀, hcF (hx₀c ▸ mem_connectedComponentIn hx₀)⟩
  refine hF'.exists_disc_of_caps (Z := p.side) h.sphere hLK
    (mem_image_of_mem _ hx₀F) (hFX.trans inter_subset_left) (fun C hC hne => ?_) γ
    (by rwa [hcomp x₀ hx₀F, hx₀c])
  obtain ⟨y, hy, rfl⟩ := hC
  rw [hcomp y hy] at hne ⊢
  rw [hcomp x₀ hx₀F, hx₀c] at hne
  have hyF : connectedComponentIn (p.edge ∩ L) y ⊆ F := by
    rw [← hcomp y hy]
    exact (connectedComponentIn_subset _ _).trans inter_subset_right
  have htriv : p.IsTrivial (connectedComponentIn (p.edge ∩ L) y) := by_contra fun hnt =>
    hne (halone _ ⟨mem_image_of_mem _ hy.1, hnt⟩ hyF)
  obtain ⟨g, hg, hgm, hgs⟩ := htriv
  exact ⟨g, hg.continuousOn, hg.injOn, fun z hz => h.edge_subset (hgm hz).1,
    hgs ▸ image_mono sphere_subset_closedBall⟩

/-- The index of a split pattern is not negative. -/
theorem index_nonneg (h : p.IsBorderedLevel L) (hW : p.IsSplit L W) :
    0 ≤ p.index L := by
  classical
  obtain ⟨hcfin, hffin⟩ := And.intro h.bordered.finite_border h.finite_faces
  have hess : (p.essential L).Finite := hcfin.subset fun c hc => hc.1
  have hkept : (p.kept L).Finite := hffin.subset fun F hF => hF.1
  have hface : ∀ c ∈ p.essential L, ∃ F ∈ p.kept L, c ⊆ F := fun c hc =>
    have ⟨F, hF, hcF⟩ := Pattern.exists_face_superset L h.edge_subset hc.1
    ⟨F, ⟨hF, c, hc, hcF⟩, hcF⟩
  choose! face hface hcface using hface
  rw [Pattern.index, finsum_mem_eq_finite_toFinset_sum _ hess, ncard_eq_toFinset_card _ hkept,
    ← Finset.sum_fiberwise_of_maps_to (g := face) (t := hkept.toFinset)
      fun c hc => hkept.mem_toFinset.2 (hface c (hess.mem_toFinset.1 hc))]
  suffices h4 : ∀ F ∈ hkept.toFinset, (4 : ℤ) ≤
      ∑ c ∈ hess.toFinset.filter (fun c => face c = F), (p.minCrossing c + 2 : ℤ) by
    have := Finset.card_nsmul_le_sum hkept.toFinset _ _ h4
    rw [nsmul_eq_mul] at this
    linarith
  intro F hF
  obtain ⟨hFf, c, hc, hcF⟩ := hkept.mem_toFinset.1 hF
  have hmem : ∀ {d}, d ∈ p.essential L → d ⊆ F → face d = F := fun {d} hd hdF => by
    obtain ⟨a, ha, hda⟩ := hd.1
    exact Pattern.eq_of_mem_faces L (hface d hd).1 hFf
      (hcface d hd (hda ▸ mem_connectedComponentIn ha))
      (hdF (hda ▸ mem_connectedComponentIn ha))
  set T := hess.toFinset.filter fun c => face c = F
  have hcT : c ∈ T := Finset.mem_filter.2 ⟨hess.mem_toFinset.2 hc, hmem hc hcF⟩
  rcases Nat.lt_or_ge T.card 2 with hone | htwo
  swap
  · have h2 := Finset.card_nsmul_le_sum T (fun c => (p.minCrossing c + 2 : ℤ)) 2
      fun c _ => by simp
    rw [nsmul_eq_mul] at h2
    have : (2 : ℤ) ≤ T.card := by exact_mod_cast htwo
    linarith
  suffices h2 : 2 ≤ p.minCrossing c by
    refine le_trans ?_ (Finset.single_le_sum (fun d _ => ?_) hcT)
    · have : (2 : ℤ) ≤ p.minCrossing c := by exact_mod_cast h2
      linarith
    · positivity
  refine h.two_le_minCrossing_of_alone hW F ⟨hFf, c, hc, hcF⟩ c hc hcF fun d hd hdF => ?_
  exact Finset.card_le_one.1 (Nat.le_of_lt_succ hone) d
    (Finset.mem_filter.2 ⟨hess.mem_toFinset.2 hd, hmem hd hdF⟩) c hcT

end Pattern.IsBorderedLevel

/-- Each part of a cut level is a bordered level. -/
theorem IsCutLevel.isBorderedLevel [T2Space N] {p : Pattern N} {q : Bool → Pattern N} {L : Set N}
    (h : IsCutLevel p q L) (b : Bool) : (q b).IsBorderedLevel L where
  edge_subset := h.edge_subset_side b
  hasPlaneCharts_edge := h.hasPlaneCharts_edge b
  filled_subset := h.filled_subset b
  isClosed_filled := h.isClosed_filled b
  finite_sutures := ((h.finite_sutures.subset (fun _ hx => ⟨hx.2, hx.1.2⟩) :
    (p.edge ∩ L ∩ p.sutures).Finite).union h.finite_seam).subset (h.sutures_inter_subset b)
  bordered := h.bordered_side b
  sphere := h.sphere

end Canon.Sutured
