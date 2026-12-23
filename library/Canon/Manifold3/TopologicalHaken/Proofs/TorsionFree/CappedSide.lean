/-
The part of a side inside a ball, capped off.
-/
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Canon.Manifold3.Fibration.Proofs.BoundaryPieces
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Capped
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Engulf
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Involution
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.SphereInversion

/-!
# The capped side

A chart by three-space whose unit ball holds what is off a side collapses the manifold onto the
3-sphere.  It carries the part of the side in the ball onto the outside of a ball in the capped
side, the image of the whole side: a compact irreducible piece of the sphere, whose boundary is
the surface.  So that part has the fundamental group of the capped side, and this group has no
involutions.

## Main results

* `NormalSurfaces.Haken.exists_capped_side`
-/

open Set Metric Topology Function Filter
open Canon (SphereThree toSphereThree inversionDisc)
open scoped Manifold

namespace NormalSurfaces.Haken

/-- An embedding onto a set with the fundamental group of the space keeps the fundamental
group. -/
theorem bijective_map_of_isEmbedding {U Y : Type*} [TopologicalSpace U] [TopologicalSpace Y]
    (u : C(U, Y)) (hu : IsEmbedding u) {T : Set Y} (hT : range u = T)
    (h : ∀ y : T, Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(T, Y)) y)) (x : U) :
    Bijective (FundamentalGroup.map u x) := by
  subst hT
  let e : U ≃ₜ range u := hu.toHomeomorph
  have he : Bijective (FundamentalGroup.map (e : C(U, range u)) x) := by
    refine ⟨(injective_iff_map_eq_one _).2 fun a ha => ?_, fun b => ?_⟩
    · induction a using Path.Homotopic.Quotient.ind with | mk γ =>
      have h' := ((Path.Homotopic.Quotient.eq.1 ha).map (e.symm : C(range u, U))).pathCast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm
      refine Path.Homotopic.Quotient.eq.2 ?_
      convert h' using 1 <;> exact Path.ext (funext fun t => (e.symm_apply_apply _).symm)
    · induction b using Path.Homotopic.Quotient.ind with | mk γ =>
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm)),
        congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => e.apply_symm_apply _))⟩
  have hcomp : (FundamentalGroup.map u x : _ → _) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(range u, Y)) (e x) ∘
        FundamentalGroup.map (e : C(U, range u)) x := funext fun a => by
    induction a using Path.Homotopic.Quotient.ind with | mk γ => rfl
  rw [hcomp]
  exact (h (e x)).comp he

/-- The chart about the pole carries the closed unit ball onto the outside of the open one. -/
theorem image_inversionDisc_closedBall :
    inversionDisc 1 '' closedBall 0 1 = (toSphereThree '' ball 0 1)ᶜ := by
  have he := Canon.isOpenEmbedding_toSphereThree
  rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, image_closure_of_isCompact
      (by rw [closure_ball _ one_ne_zero]; exact isCompact_closedBall 0 1)
      (Canon.isOpenEmbedding_inversionDisc one_ne_zero).continuous.continuousOn,
    KneserMilnor.image_inversionDisc_ball one_pos, closure_compl]
  congr 1
  refine Subset.antisymm (fun q hq => ?_) (interior_maximal (image_mono ball_subset_closedBall)
    (he.isOpenMap _ isOpen_ball))
  obtain ⟨v, -, rfl⟩ := interior_subset hq
  refine ⟨v, interior_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero ▸ ?_, rfl⟩
  exact interior_maximal (fun w hw => he.injective.mem_set_image.1 (interior_subset hw))
    (isOpen_interior.preimage he.continuous) hq

/-- Three-space squeezed radially into a larger ball, the unit ball kept fixed. -/
theorem exists_openEmbedding_fixing_ball {δ : ℝ} (hδ : 1 < δ) :
    ∃ φ : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), IsOpenEmbedding φ ∧
        range φ ⊆ ball 0 δ ∧ φ '' ball 0 1 = ball 0 1 := by
  let f : ℝ → ℝ := fun r => δ - (δ - 1) / max r 1
  let φ : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun v =>
      (f ‖v‖ / max ‖v‖ 1) • v
  have hm : ∀ v : (EuclideanSpace ℝ (Fin 3)), 0 < max ‖v‖ 1 := fun v => lt_max_of_lt_right one_pos
  have hf : ∀ r, 1 ≤ f r ∧ f r < δ := fun r => by
    have h1 : 1 ≤ max r 1 := le_max_right r 1
    have h2 : (δ - 1) / max r 1 ≤ δ - 1 := div_le_self (by linarith) h1
    have h3 : 0 < (δ - 1) / max r 1 := div_pos (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hin : ∀ v : (EuclideanSpace ℝ (Fin 3)), ‖v‖ ≤ 1 → φ v = v := fun v hv => by simp [φ, f,
      max_eq_right hv]
  have hnorm : ∀ v : (EuclideanSpace ℝ (Fin 3)), 1 ≤ ‖v‖ → ‖φ v‖ = f ‖v‖ := fun v hv => by
    simp only [φ, norm_smul, Real.norm_eq_abs, max_eq_left hv]
    rw [abs_of_nonneg (div_nonneg (by linarith [(hf ‖v‖).1]) (norm_nonneg v)),
      div_mul_cancel₀ _ (by linarith)]
  have hinj : Injective φ := fun v w h => by
    have hvw : ‖v‖ = ‖w‖ := by
      have hfw : ∀ u : (EuclideanSpace ℝ (Fin 3)), 1 < ‖u‖ → 1 < f ‖u‖ := fun u hu => by
        simp only [f, max_eq_left hu.le]
        have := div_lt_self (show 0 < δ - 1 by linarith) hu
        linarith
      rcases le_or_gt ‖v‖ 1 with hv | hv <;> rcases le_or_gt ‖w‖ 1 with hw | hw
      · rw [hin v hv, hin w hw] at h
        rw [h]
      · have := congrArg (‖·‖) h
        simp only [hin v hv, hnorm w hw.le] at this
        linarith [hfw w hw]
      · have := congrArg (‖·‖) h
        simp only [hin w hw, hnorm v hv.le] at this
        linarith [hfw v hv]
      · have := congrArg (‖·‖) h
        simp only [hnorm v hv.le, hnorm w hw.le, f, max_eq_left hv.le, max_eq_left hw.le] at this
        have h' : (δ - 1) / ‖v‖ = (δ - 1) / ‖w‖ := by linarith
        rw [div_eq_div_iff (by linarith) (by linarith)] at h'
        exact (mul_left_cancel₀ (by linarith) h').symm
    simp only [φ, hvw] at h
    exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) (div_ne_zero (by linarith [(hf ‖w‖).1])
        (hm w).ne') h
  have hc : Continuous φ := by
    refine Continuous.smul (Continuous.div ?_ (by fun_prop) fun v => (hm v).ne') continuous_id
    exact continuous_const.sub (Continuous.div continuous_const (by fun_prop) fun v => (hm v).ne')
  refine ⟨φ, .of_continuous_injective_isOpenMap hc hinj
    (Brouwer.isOpenMap_of_continuous_of_injective (E := (EuclideanSpace ℝ (Fin 3))) (F :=
        (EuclideanSpace ℝ (Fin 3))) rfl (ι := id) continuous_id
      injective_id (fun p => ⟨OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 3)), mem_univ p⟩)
      (fun p => ⟨OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 3)), mem_univ p⟩) hc hinj), ?_,
          ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [mem_ball_zero_iff]
    rcases le_or_gt ‖v‖ 1 with hv | hv
    · rw [hin v hv]
      linarith
    · rw [hnorm v hv.le]
      exact (hf _).2
  · refine Subset.antisymm (image_subset_iff.2 fun v hv => ?_) fun v hv =>
      ⟨v, hv, hin v (mem_ball_zero_iff.1 hv).le⟩
    rwa [mem_preimage, hin v (mem_ball_zero_iff.1 hv).le]

variable {M : Type} [TopologicalSpace M] [T2Space M] {g : (EuclideanSpace ℝ (Fin 3)) → M}

/-- A chart by three-space collapses the space onto the 3-sphere. -/
theorem exists_collapse (hg : IsOpenEmbedding g) :
    ∃ r : C(M, SphereThree), (∀ v, r (g v) = toSphereThree v) ∧
      ∀ x ∉ range g, r x = Canon.SphereThree.northPole := by
  classical
  let r : M → SphereThree := fun x =>
    if x ∈ range g then toSphereThree (invFun g x) else Canon.SphereThree.northPole
  have hrg : ∀ v, r (g v) = toSphereThree v := fun v => by
    simp [r, leftInverse_invFun hg.injective v]
  refine ⟨⟨r, continuous_iff_continuousAt.2 fun x => ?_⟩, hrg, fun x hx => if_neg hx⟩
  by_cases hx : x ∈ range g
  · obtain ⟨v, rfl⟩ := hx
    rw [← hg.continuousAt_iff, show r ∘ g = toSphereThree from funext hrg]
    exact Canon.continuous_toSphereThree.continuousAt
  · rw [ContinuousAt, show r x = Canon.SphereThree.northPole from if_neg hx]
    intro V hV
    rw [← Canon.inversionDisc_zero 1] at hV
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
      ((Canon.isOpenEmbedding_inversionDisc one_ne_zero).continuous.continuousAt.preimage_mem_nhds
        hV)
    have hK : IsClosed (g '' closedBall 0 (2 / δ)) :=
      ((isCompact_closedBall 0 _).image hg.continuous).isClosed
    refine mem_map.2 (mem_of_superset (hK.isOpen_compl.mem_nhds fun h =>
      hx (image_subset_range _ _ h))
      fun y hy => ?_)
    by_cases hyg : y ∈ range g
    · obtain ⟨w, rfl⟩ := hyg
      have hw : 2 / δ < ‖w‖ := not_le.1 fun h => hy ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((by positivity : 0 < 2 / δ).trans hw)
      have hv : (1 / ‖w‖ ^ 2) • w ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) δ := by
        rw [mem_ball_zero_iff, norm_smul, norm_div, norm_one, norm_pow, norm_norm]
        rw [div_lt_iff₀ hδ] at hw
        have : 0 < ‖w‖ := norm_pos_iff.2 hw0
        field_simp
        nlinarith
      have h := hsub hv
      rw [mem_preimage, Canon.inversionDisc_apply one_ne_zero (smul_ne_zero (by
        have : 0 < ‖w‖ := norm_pos_iff.2 hw0
        positivity) hw0), norm_smul, norm_div, norm_one, norm_pow, norm_norm, smul_smul] at h
      show r (g w) ∈ V
      rw [hrg]
      convert h using 2
      have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
      field_simp
      simp
    · show r y ∈ V
      rw [show r y = Canon.SphereThree.northPole from if_neg hyg, ← Canon.inversionDisc_zero 1]
      exact mem_of_mem_nhds hV

variable (C : Canon.TwoSidedCut M) {a : ℝ} {A B : Set M}

/-- The collapse of a chart, on a set holding what is off its ball, onto the capped set. -/
theorem exists_capped_map [CompactSpace M] (hg : IsOpenEmbedding g)
    (hout : (g '' ball 0 1)ᶜ ⊆ A) :
    ∃ (R : C(M, SphereThree)) (r : C(A, ↥(toSphereThree '' (g ⁻¹' Aᶜ))ᶜ)),
      (∀ v, R (g v) = toSphereThree v) ∧ (∀ x ∉ range g, R x = Canon.SphereThree.northPole) ∧
      (∀ x, x ∈ A ↔ R x ∉ toSphereThree '' (g ⁻¹' Aᶜ)) ∧
      (∀ x, (r x : SphereThree) = R x) ∧ Surjective r := by
  obtain ⟨R, hR, hRout⟩ := exists_collapse hg
  have hmem : ∀ x, x ∈ A ↔ R x ∉ toSphereThree '' (g ⁻¹' Aᶜ) := fun x => by
    by_cases hxg : x ∈ range g
    · obtain ⟨w, rfl⟩ := hxg
      rw [hR, Canon.toSphereThree_injective.mem_set_image, mem_preimage, mem_compl_iff, not_not]
    · refine iff_of_true (hout fun h => hxg (image_subset_range _ _ h)) fun ⟨v, _, hvx⟩ => ?_
      exact Canon.toSphereThree_ne_northPole v (hvx.trans (hRout x hxg))
  refine ⟨R, ⟨fun x => ⟨R x, (hmem x).1 x.2⟩, by fun_prop⟩, hR, hRout, hmem, fun _ => rfl,
    fun ⟨q, hq⟩ => ?_⟩
  rcases eq_or_ne q Canon.SphereThree.northPole with rfl | hqn
  · obtain ⟨x, hx⟩ : ∃ x, x ∉ range g := by
      by_contra! h
      have := (hg.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr
        (eq_univ_of_forall h)).trans (Homeomorph.Set.univ M))).symm.compactSpace
      exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 3)) isCompact_univ.isBounded
    exact ⟨⟨x, hout fun h => hx (image_subset_range _ _ h)⟩, Subtype.ext (hRout x hx)⟩
  · obtain ⟨v, rfl⟩ := Canon.range_toSphereThree.symm.subset hqn
    exact ⟨⟨g v, by_contra fun h => hq ⟨v, h, rfl⟩⟩, Subtype.ext (hR v)⟩

omit [T2Space M] in
/-- The closed band and the far side of a cut join up. -/
theorem isPreconnected_band_union [ConnectedSpace C.surface] (ha : 0 < a) (hBc : IsPreconnected B)
    (hnegB : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -a) :
    IsPreconnected (C.collar '' (univ ×ˢ Ioo (-a) a) ∪ B) := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.surface)
  have hmem : C.collar (s₀, -a) ∈ B := (hnegB s₀ (-a)).2 le_rfl
  have hlim : C.collar (s₀, -a) ∈ closure (C.collar '' (univ ×ˢ Ioo (-a) a)) := by
    refine image_closure_subset_closure_image C.isOpenEmbedding.continuous ⟨(s₀, -a), ?_, rfl⟩
    rw [closure_prod_eq, closure_univ, closure_Ioo (by linarith)]
    exact ⟨mem_univ _, le_rfl, neg_le_self ha.le⟩
  have h := (((isPreconnected_univ.prod isPreconnected_Ioo).image _
    C.isOpenEmbedding.continuous.continuousOn).subset_closure
      (t := C.collar '' (univ ×ˢ Ioo (-a) a) ∪ {C.collar (s₀, -a)}) subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 hlim))).union'
          ⟨C.collar (s₀, -a), .inr rfl, hmem⟩ hBc
  rwa [union_assoc, union_eq_right.2 (singleton_subset_iff.2 hmem)] at h

omit [T2Space M] in
/-- A collar of a level of a cut that stays inside an open set. -/
theorem exists_collar_in_open (hC : IsCompact (univ : Set C.surface)) {W : Set M} (hW : IsOpen W)
    (ha : ∀ s, C.collar (s, a) ∈ W) :
    ∃ ψ : ℝ → ℝ, IsOpenEmbedding ψ ∧ ψ 0 = a ∧ (∀ t, a ≤ ψ t ↔ 0 ≤ t) ∧
      ∀ s t, C.collar (s, ψ t) ∈ W := by
  obtain ⟨u, v, hu, hv, hu0, hv0, huv⟩ := generalized_tube_lemma hC (isCompact_singleton (x := a))
    (hW.preimage C.isOpenEmbedding.continuous)
    fun p hp => by rw [mem_preimage, ← Prod.mk.eta (p := p), show p.2 = a from hp.2]; exact ha _
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (hv0 rfl))
  refine ⟨fun t => a + ε * (Homeomorph.unitBall t : ℝ), ((Homeomorph.mulLeft₀ ε hε.ne').trans
    (Homeomorph.addLeft a)).isOpenEmbedding.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp
      Homeomorph.unitBall.isOpenEmbedding), by simp, fun t => ?_, fun s t => huv
        ⟨hu0 (mem_univ s), hεv ?_⟩⟩
  · have hval : (Homeomorph.unitBall t : ℝ) = (√(1 + ‖t‖ ^ 2))⁻¹ * t := rfl
    have hpos : 0 < (√(1 + ‖t‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    simp only [le_add_iff_nonneg_right, hval]
    exact ⟨fun h => nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hε) hpos,
      fun h => mul_nonneg hε.le (mul_nonneg hpos.le h)⟩
  · have hb := (Homeomorph.unitBall t).2
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hb
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε hb

/-- A compact piece of the 3-sphere bounded by a collared surface other than the sphere, with
connected outside, is a manifold whose fundamental group has no involutions. -/
theorem eq_one_of_mul_self_compl {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [ConnectedSpace S]
    (hsph : IsEmpty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {K : Set SphereThree} [CompactSpace ↥Kᶜ] [ConnectedSpace ↥Kᶜ] (hK : IsPreconnected K)
    {c : S × ℝ → SphereThree} (hc : IsOpenEmbedding c)
    (hcK : ∀ s t, |t - 0| < 1 → (c (s, t) ∈ Kᶜ ↔ 0 ≤ t))
    (hopen : IsOpen (Kᶜ \ range fun s => c (s, 0))) :
    Canon.IsTopologicalManifoldWithBoundary 3 ↥Kᶜ ∧
      ∀ (z : ↥Kᶜ) (h : FundamentalGroup ↥Kᶜ z), h * h = 1 → h = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨hm, hbd⟩ := isTopologicalManifoldWithBoundary_of_level
    (U := Kᶜ) Canon.manifoldInterior_eq_univ_of_chartedSpace hc one_pos hcK hopen
  have hor : Canon.IsOrientableManifold 3 ↥Kᶜ := by
    refine (Canon.isOrientableManifold_sphere (n := 3)).of_homeomorph
      (Homeomorph.Set.univ SphereThree).symm |>.of_piece hm (O := Kᶜ \ range fun s => c (s, 0))
        sdiff_subset (subset_univ _) (hopen.preimage continuous_subtype_val)
        (hopen.preimage continuous_subtype_val) fun x hx => ⟨x.2, fun hxl => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hbd.symm.subset hxl
    exact hy (by rw [Subtype.ext hyx]; exact hx)
  have hirr : Canon.IsIrreducible ↥Kᶜ := Manifold3.IsIrreducible.toOther
    (fun d hd => Manifold3.exists_ball_of_bicollar_compl_of_isPreconnected hK hd)
    (TopManifold.IsTopologicalManifold.ofOther hm)
  have hbne : (Canon.manifoldBoundary 3 ↥Kᶜ).Nonempty := by
    obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
    obtain ⟨y, hy, -⟩ := hbd.symm.subset (mem_range_self s₀)
    exact ⟨y, hy⟩
  have hnos : ∀ y ∈ Canon.manifoldBoundary 3 ↥Kᶜ, IsEmpty (connectedComponentIn
      (Canon.manifoldBoundary 3 ↥Kᶜ) y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    intro y hy
    have hl : IsEmbedding fun s => c (s, 0) := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    let e : S ≃ₜ Canon.manifoldBoundary 3 ↥Kᶜ := hl.toHomeomorph.trans
      ((Homeomorph.setCongr hbd.symm).trans
        (IsEmbedding.subtypeVal.homeomorphImage _).symm)
    have : ConnectedSpace (Canon.manifoldBoundary 3 ↥Kᶜ) :=
      e.surjective.connectedSpace e.continuous
    rw [(isPreconnected_iff_preconnectedSpace.2 inferInstance).connectedComponentIn hy]
    exact ⟨fun f => hsph.false (e.trans f)⟩
  refine ⟨hm, fun z h hh => ?_⟩
  have := infinite_fundamentalGroup_of_boundary hor hbne hnos z
  exact eq_one_of_mul_self hor hirr hh

/-- In the outside of a set within the open unit ball, what is outside that ball is simply
connected. -/
theorem isSimplyConnected_preimage_compl_ball {K : Set SphereThree}
    (hK : K ⊆ toSphereThree '' ball 0 1) :
    IsSimplyConnected (Subtype.val ⁻¹' (toSphereThree '' ball 0 1)ᶜ : Set ↥Kᶜ) := by
  refine IsEmbedding.subtypeVal.isSimplyConnected_image.1 ?_
  rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 (compl_subset_compl.2 hK),
    ← image_inversionDisc_closedBall]
  refine (Canon.isOpenEmbedding_inversionDisc one_ne_zero).isEmbedding.isSimplyConnected_image.2 ?_
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  exact SimplyConnectedSpace.ofContractible _

/-- An embedding onto the closed unit ball less a set deep inside it has the fundamental group of
the outside of that set in the 3-sphere. -/
theorem bijective_map_into_capped {K : Set SphereThree} [ConnectedSpace ↥Kᶜ]
    (hm : Canon.IsTopologicalManifoldWithBoundary 3 ↥Kᶜ)
    {L : Set (EuclideanSpace ℝ (Fin 3))} (hL : IsCompact L) (hL1 : L ⊆ ball 0 1)
    (hKL : K ⊆ toSphereThree '' L) {U : Type} [TopologicalSpace U] (u : C(U, ↥Kᶜ))
    (hu : IsEmbedding u)
    (hur : ∀ q : ↥Kᶜ, q ∈ range u ↔ (q : SphereThree) ∈ toSphereThree '' closedBall 0 1) :
    PathConnectedSpace U ∧ ∀ x, Bijective (FundamentalGroup.map u x) := by
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 1, ball 0 δ ⊆ inversionDisc 1 ⁻¹' (toSphereThree '' L)ᶜ := by
    obtain ⟨ε, hε, hεU⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
      ).exists_thickening_subset_open ((hL.image Canon.continuous_toSphereThree).isClosed
        |>.isOpen_compl.preimage (Canon.isOpenEmbedding_inversionDisc one_ne_zero).continuous)
      fun v hv => compl_subset_compl.2 (image_mono hL1)
        (image_inversionDisc_closedBall.subset (mem_image_of_mem _ hv))
    exact ⟨ε + 1, by linarith, by rwa [thickening_closedBall hε zero_le_one] at hεU⟩
  -- stretched to a chart of the whole space, keeping the unit ball
  obtain ⟨φ, hφ, hφr, hφb⟩ := exists_openEmbedding_fixing_ball hδ
  let i : EuclideanSpace ℝ (Fin 3) → ↥Kᶜ := fun v =>
    ⟨inversionDisc 1 (φ v), fun h => hδK (hφr (mem_range_self v)) (hKL h)⟩
  have hh := (Canon.isOpenEmbedding_inversionDisc one_ne_zero).comp hφ
  have hi : IsOpenEmbedding i := by
    refine ⟨hh.isEmbedding.codRestrict Kᶜ fun v h => hδK (hφr (mem_range_self v)) (hKL h), ?_⟩
    rw [show range i = Subtype.val ⁻¹' range (inversionDisc 1 ∘ φ) from Set.ext fun y =>
      ⟨fun ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩]
    exact hh.isOpen_range.preimage continuous_subtype_val
  have himg : Subtype.val '' (i '' ball 0 1) = (toSphereThree '' closedBall 0 1)ᶜ := by
    rw [← KneserMilnor.image_inversionDisc_ball one_pos, image_image]
    show (fun v => inversionDisc 1 (φ v)) '' ball 0 1 = _
    rw [← image_image (inversionDisc 1) φ, hφb]
  have hur' : range u = (i '' ball 0 1)ᶜ := by
    ext q
    rw [hur, mem_compl_iff, ← Subtype.val_injective.mem_set_image (s := i '' ball 0 1), himg,
      mem_compl_iff, not_not]
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace
    (TopManifold.IsTopologicalManifold.ofOther hm)
  let := cs
  obtain ⟨hpc, hbij⟩ := bijective_map_compl_ball (𝓡∂ 3) hi
  refine ⟨?_, bijective_map_of_isEmbedding u hu hur' hbij⟩
  have : PathConnectedSpace (range u) :=
    isPathConnected_iff_pathConnectedSpace.1 (hur'.symm ▸ hpc)
  exact hu.toHomeomorph.symm.surjective.pathConnectedSpace hu.toHomeomorph.symm.continuous

variable [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface]
  [ConnectedSpace C.surface]

/-- **The capped side.** The part of a side in the ball has the fundamental group of a space
without involutions, by a map defined on the whole side that carries what is off the ball into a
ball. -/
theorem exists_capped_side (hsph : IsEmpty (C.surface ≃ₜ sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1))
    (hg : IsOpenEmbedding g) (ha : 0 < a) (hA : IsClosed A) (hAc : IsConnected A)
    (hB : IsClosed B) (hBc : IsPreconnected B) (hdis : Disjoint A B)
    (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hposA : ∀ s t, C.collar (s, t) ∈ A ↔ a ≤ t)
    (hnegB : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -a)
    (hK : C.collar '' (univ ×ˢ Icc (-a) a) ∪ B ⊆ g '' ball 0 1) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (r : C(A, Y)),
      (∀ z : Y, ∀ h : FundamentalGroup Y z, h * h = 1 → h = 1) ∧
      IsPathConnected (Subtype.val ⁻¹' (g '' closedBall 0 1) : Set A) ∧
      (∀ x : (Subtype.val ⁻¹' (g '' closedBall 0 1) : Set A), Bijective
        (FundamentalGroup.map (r.comp ⟨Subtype.val, continuous_subtype_val⟩) x)) ∧
      ∃ T : Set Y, IsSimplyConnected T ∧ ∀ x : A, (x : M) ∉ g '' ball 0 1 → r x ∈ T := by
  classical
  obtain ⟨hout, -⟩ := side_outside_ball C hg hdis hun hposA hK
  have hband : C.collar '' (univ ×ˢ Ioo (-a) a) ∪ B = Aᶜ := (compl_side C hdis hun hposA).symm
  set L : Set M := C.collar '' (univ ×ˢ Icc (-a) a) ∪ B
  have hAL : Aᶜ ⊆ L := hband ▸ union_subset_union_left _
    (image_mono (prod_mono_right Ioo_subset_Icc_self))
  have hLg : L ⊆ range g := hK.trans (image_subset_range _ _)
  have hL1 : g ⁻¹' L ⊆ ball 0 1 := fun v hv => hg.injective.mem_set_image.1 (hK hv)
  set K : Set SphereThree := toSphereThree '' (g ⁻¹' Aᶜ) with hKdef
  obtain ⟨R, r, hR, hRout, hmem, hrR, hsurj⟩ : ∃ (R : C(M, SphereThree)) (r : C(A, ↥Kᶜ)),
      (∀ v, R (g v) = toSphereThree v) ∧ (∀ x ∉ range g, R x = Canon.SphereThree.northPole) ∧
      (∀ x, x ∈ A ↔ R x ∉ K) ∧ (∀ x, (r x : SphereThree) = R x) ∧ Surjective r :=
    exists_capped_map hg hout
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace ↥Kᶜ := hsurj.compactSpace r.continuous
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 hAc
  have : ConnectedSpace ↥Kᶜ := hsurj.connectedSpace r.continuous
  have hcs : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  obtain ⟨ψ, hψ, hψ0, hψa, hψg⟩ := exists_collar_in_open C isCompact_univ
    (hg.isOpenMap _ isOpen_ball)
    fun s => hK (.inl ⟨(s, a), ⟨mem_univ _, neg_le_self ha.le, le_rfl⟩, rfl⟩)
  let c : C.surface × ℝ → SphereThree := fun p =>
    toSphereThree (invFun g (C.collar (p.1, ψ p.2)))
  have hinv : ∀ s t, g (invFun g (C.collar (s, ψ t))) = C.collar (s, ψ t) := fun s t =>
    invFun_eq (image_subset_range _ _ (hψg s t))
  have hc : IsOpenEmbedding c := Canon.isOpenEmbedding_toSphereThree.comp
    (IsOpenEmbedding.of_comp _ hg (by
      rw [show (g ∘ fun p : C.surface × ℝ => invFun g (C.collar (p.1, ψ p.2))) =
        C.collar ∘ Prod.map id ψ from funext fun p => hinv p.1 p.2]
      exact C.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hψ)))
  have hcR : ∀ s t, R (C.collar (s, ψ t)) = c (s, t) := fun s t =>
    (congrArg R (hinv s t).symm).trans (hR _)
  have hKc : IsCompact (g ⁻¹' L) := hg.isEmbedding.isCompact_preimage'
    (((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).union
      hB.isCompact) hLg
  have hopen : IsOpen (Kᶜ \ range fun s => c (s, 0)) := by
    rw [show Kᶜ \ range (fun s => c (s, 0)) = (toSphereThree '' (g ⁻¹' L))ᶜ from ?_]
    · exact (hKc.image Canon.continuous_toSphereThree).isClosed.isOpen_compl
    ext q
    constructor
    · rintro ⟨hq, hql⟩ ⟨v, hv, rfl⟩
      by_cases hvA : g v ∈ A
      · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ : g v ∈ C.collar '' (univ ×ˢ Icc (-a) a) :=
          (show g v ∈ L from hv).resolve_right (disjoint_left.1 hdis hvA)
        refine hql ⟨s, (hcR s 0).symm.trans ?_⟩
        rw [hψ0, ← le_antisymm ht.2 ((hposA s t).1 (hst.symm ▸ hvA)), hst, hR]
      · exact hq ⟨v, hvA, rfl⟩
    · intro hq
      refine ⟨fun ⟨v, hv, hvq⟩ => hq ⟨v, hAL hv, hvq⟩, ?_⟩
      rintro ⟨s, rfl⟩
      refine hq ⟨invFun g (C.collar (s, ψ 0)), ?_, rfl⟩
      rw [mem_preimage, hinv, hψ0]
      exact .inl ⟨(s, a), ⟨mem_univ _, neg_le_self ha.le, le_rfl⟩, rfl⟩
  obtain ⟨hm, hno⟩ := eq_one_of_mul_self_compl hsph
    ((((hband ▸ isPreconnected_band_union C ha hBc hnegB :) : IsPreconnected Aᶜ
      ).preimage_of_isOpenMap hg.injective hg.isOpenMap (hAL.trans hLg)).image _
        Canon.continuous_toSphereThree.continuousOn)
    hc (fun s t _ => by rw [mem_compl_iff, ← hcR, ← hmem, hposA, hψa]) hopen
  have : CompactSpace (Subtype.val ⁻¹' (g '' closedBall 0 1) : Set A) :=
    isCompact_iff_compactSpace.1
      (((isCompact_closedBall 0 1).image hg.continuous).isClosed.preimage
        continuous_subtype_val).isCompact
  let u : C((Subtype.val ⁻¹' (g '' closedBall 0 1) : Set A), ↥Kᶜ) :=
    r.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hu : IsEmbedding u := (u.continuous.isClosedEmbedding fun p q hpq => by
    obtain ⟨v, -, hv⟩ := p.2
    obtain ⟨w, -, hw⟩ := q.2
    have h : R (p.1 : M) = R (q.1 : M) :=
      (hrR _).symm.trans ((congrArg Subtype.val hpq).trans (hrR _))
    rw [← hv, ← hw, hR, hR] at h
    refine Subtype.ext (Subtype.ext ?_)
    rw [← hv, ← hw, Canon.toSphereThree_injective h]).isEmbedding
  obtain ⟨hpc, hbij⟩ := bijective_map_into_capped hm hKc hL1
    (image_mono (preimage_mono hAL)) u hu fun q => ⟨fun ⟨p, hp⟩ => by
      obtain ⟨v, hv, hvp⟩ := p.2
      exact ⟨v, hv, (((hR v).symm.trans (congrArg R hvp)).trans (hrR _).symm).trans
        (congrArg Subtype.val hp)⟩,
    fun ⟨v, hv, hvq⟩ => ⟨⟨⟨g v, by_contra fun h => q.2 ⟨v, h, hvq⟩⟩, ⟨v, hv, rfl⟩⟩,
      Subtype.ext ((hrR _).trans ((hR v).trans hvq))⟩⟩
  refine ⟨↥Kᶜ, inferInstance, r, hno, isPathConnected_iff_pathConnectedSpace.2 hpc, hbij,
    Subtype.val ⁻¹' (toSphereThree '' ball 0 1)ᶜ,
    isSimplyConnected_preimage_compl_ball (image_mono ((preimage_mono hAL).trans hL1)),
    fun x hx ⟨v, hv, hvx⟩ => hx ?_⟩
  by_cases hxg : (x : M) ∈ range g
  · obtain ⟨w, hw⟩ := hxg
    rw [hrR] at hvx
    rw [← hw, hR] at hvx
    exact ⟨v, hv, Canon.toSphereThree_injective hvx ▸ hw⟩
  · exact absurd ((hvx.trans (hrR x)).trans (hRout _ hxg)) (Canon.toSphereThree_ne_northPole v)

end NormalSurfaces.Haken
