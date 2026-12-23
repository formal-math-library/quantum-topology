/-
Open subsets of the range of a chart are glued from basics, given those off the cone-locus.
-/
import Canon.Lemmas.Topology.Conical.Generation.Cut
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Open parts of a chart

The points of a chart at radii in an interval off `0` form a cylinder on the product of the
cone-locus with the link.  An open set of the chart is the increasing union of sets which are a
tube over an open set of the cone-locus near it, so it is a gluing of a tube and a set off the
cone-locus.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.IsGluedFromBasics.of_subset_range`.
-/

open Set Filter OpenPartialHomeomorph
open scoped NNReal

noncomputable section

namespace Topology

/-- The points of a cone off the vertex, with the radius read on a line by `exp`. -/
theorem OpenCone.isOpenEmbedding_mk_exp {L : Type*} [TopologicalSpace L] :
    IsOpenEmbedding fun z : ℝ × L => OpenCone.mk (Real.toNNReal (Real.exp z.1)) z.2 := by
  let e : ℝ ≃ₜ Ioi (0 : ℝ≥0) :=
    { toFun := fun x => ⟨Real.toNNReal (Real.exp x), Real.toNNReal_pos.2 (Real.exp_pos x)⟩
      invFun := fun t => Real.log ((t : ℝ≥0) : ℝ)
      left_inv := fun x => by simp [Real.coe_toNNReal _ (Real.exp_pos x).le]
      right_inv := fun t => Subtype.ext <| by simp [Real.exp_log (NNReal.coe_pos.2 t.2)]
      continuous_toFun := (continuous_real_toNNReal.comp Real.continuous_exp).subtype_mk _
      continuous_invFun := (NNReal.continuous_coe.comp continuous_subtype_val).log fun t =>
        (NNReal.coe_pos.2 t.2).ne' }
  exact OpenCone.isOpenEmbedding_mk.comp (e.isOpenEmbedding.prodMap IsOpenEmbedding.id)

namespace ConicallySmoothStratifiedSpace

open Conical

variable {X : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)

include hφ in
/-- A collar of radii in a chart, over an open set of the cone-locus and the link, has slice
charts. -/
theorem exists_isSliceChart_radial {O : Set (EuclideanSpace ℝ (Fin φ.dim))} (hO : IsOpen O)
    (θ : OpenPartialHomeomorph ℝ ℝ) (hθ : θ.source = univ) (hθs : IsSmoothPartialDiffeo θ)
    (h : O × φ.link.carrier) :
    ∃ (n : ℕ) (L : StratifiedSpace.{0}) (a : ConicallySmoothStructure L)
      (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → O × φ.link.carrier),
      X.IsSliceChart (fun w : ℝ × O × φ.link.carrier =>
        φ.map (w.2.1.1, OpenCone.mk (Real.toNNReal (Real.exp (θ w.1))) w.2.2)) n L a σ ∧
        h ∈ range σ := by
  obtain ⟨⟨p₀, hp₀⟩, y⟩ := h
  obtain ⟨η, hη, v, rfl⟩ := φ.str.exists_locus_chart y
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO p₀ hp₀
  let b := univBall p₀ r
  have hmem : ∀ x, b x ∈ O := fun x =>
    hrO (univBall_target p₀ hr ▸ b.map_source (univBall_source p₀ r ▸ mem_univ x))
  have hb : IsOpenEmbedding fun x => (⟨b x, hmem x⟩ : O) :=
    IsOpenEmbedding.of_comp _ hO.isOpenEmbedding_subtypeVal
      (b.isOpenEmbedding (univBall_source p₀ r))
  have := φ.str.compactSpace_link hη
  let k := φ.dim + η.dim
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ]
      EuclideanSpace ℝ (Fin φ.dim) × EuclideanSpace ℝ (Fin η.dim) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [k])
  refine ⟨k, η.link, η.str,
    fun z => (⟨b (e z.1).1, hmem _⟩, η.map ((e z.1).2, shrink 1 z.2)),
    ⟨(hb.prodMap ((φ.str.isOpenEmbedding_map hη).comp (IsOpenEmbedding.id.prodMap
      (isOpenEmbedding_shrink one_pos)))).comp ((e.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
        (Homeomorph.prodAssoc _ _ _)).isOpenEmbedding, ?_⟩,
    (e.symm (0, v), OpenCone.apex), ?_⟩
  · let E : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin φ.dim) × ℝ × EuclideanSpace ℝ (Fin η.dim) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [k]; omega)
    obtain ⟨hσ, hσs⟩ := φ.str.isSmoothOpenEmbedding_coneChart_comp hη E
    have hψ := X.str.comp_mem_charts hφ (k + 1) η.str (φ.str.compactSpace_link hη)
      ((φ.str.rank_lt_of_mem hη).trans (X.str.rank_lt_of_mem hφ)) _
      ((X.str.isStratifiedOpenEmbedding_map hφ).comp hσs) hσ
    let F : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ]
        ℝ × EuclideanSpace ℝ (Fin φ.dim) × EuclideanSpace ℝ (Fin η.dim) :=
      (headTail k).trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e)
    let G : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ]
        ℝ × EuclideanSpace ℝ (Fin φ.dim) × EuclideanSpace ℝ (Fin η.dim) :=
      E.trans ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm.trans
        (((ContinuousLinearEquiv.prodComm ℝ _ _).prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans
          (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)))
    let ρ := (F.toHomeomorph.toOpenPartialHomeomorph.trans
      (θ.prod (b.prod (OpenPartialHomeomorph.refl _)))).trans
        G.symm.toHomeomorph.toOpenPartialHomeomorph
    have hρ : ρ.source = univ := eq_univ_of_forall fun z =>
      ⟨⟨trivial, hθ ▸ mem_univ _, univBall_source p₀ r ▸ mem_univ _, trivial⟩, trivial⟩
    have key := base_shrink_mem_charts hψ ρ hρ (((IsSmoothPartialDiffeo.ofEquiv _).trans
      (hθs.prod (IsSmoothPartialDiffeo.prod ⟨contDiff_univBall.contDiffOn,
        (univBall_target p₀ hr).symm ▸ contDiffOn_univBall_symm⟩ .refl))).trans
          (IsSmoothPartialDiffeo.ofEquiv _)) one_pos
    convert key using 1
    refine congrArg (fun m => (⟨k + 1, η.link, η.str, m⟩ : BasicChart ConicallySmoothStructure _))
      (funext fun z => ?_)
    have hE : E (ρ z.1) =
        (b (e (headTail k z.1).2).1, θ (headTail k z.1).1, (e (headTail k z.1).2).2) := by
      have hG := G.apply_symm_apply (θ (F z.1).1, b (F z.1).2.1, (F z.1).2.2)
      exact congrArg (fun q : ℝ × _ × _ => (q.2.1, q.1, q.2.2)) hG
    show φ.map (b _, OpenCone.mk _ (η.map _)) = φ.map (η.coneChart _ (E (ρ z.1), shrink 1 z.2))
    rw [hE]
    rfl
  · refine Prod.ext (Subtype.ext ?_) ?_
    · simp [b]
    · simp [shrink_apex]

include hφ in
/-- An open subset of the range of a chart is glued from basics, if the open sets of the range off
the cone-locus are. -/
theorem IsGluedFromBasics.of_subset_range [SecondCountableTopology X.carrier]
    (hoff : ∀ V, IsOpen V → V ⊆ φ.map '' {z | z.2 ≠ OpenCone.apex} → X.IsGluedFromBasics V)
    {U : Set X.carrier} (hU : IsOpen U) (hUφ : U ⊆ range φ.map) : X.IsGluedFromBasics U := by
  have := X.str.compactSpace_link hφ
  have hφe := X.str.isOpenEmbedding_map hφ
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  let Φ := hφe.toOpenPartialHomeomorph φ.map
  have hΦ : ∀ z, Φ.symm (φ.map z) = z := fun z => Φ.left_inv (mem_univ z)
  have hrad : Continuous fun z : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier =>
      (OpenCone.radius z.2 : ℝ) :=
    NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd)
  let η : ℕ → ℝ≥0 := fun k => 1 / ((k : ℝ≥0) + 1)
  have hη : ∀ k, 0 < (η k : ℝ) := fun k => by positivity
  have hηm : ∀ {i j}, i ≤ j → (η j : ℝ) ≤ η i := fun {i j} hij => by
    have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    push_cast [η]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have htend : Tendsto (fun k => (η k : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k => by push_cast [η]; rfl
  let Ok : ℕ → Set (EuclideanSpace ℝ (Fin φ.dim)) := fun k =>
    {p | ∀ c ∈ {c : OpenCone φ.link.carrier | OpenCone.radius c ≤ η k}, φ.map (p, c) ∈ U}
  have hOo : ∀ k, IsOpen (Ok k) := fun k => isOpen_iff_mem_nhds.2 fun p hp =>
    (OpenCone.isCompact_radius_le (η k)).eventually_forall_of_forall_eventually
      (P := fun p c => φ.map (p, c) ∈ U) fun c hc =>
        (hU.preimage hφe.continuous).mem_nhds (x := (p, c)) (hp c hc)
  let W : ℕ → Set X.carrier := fun k => φ.map '' ((φ.map ⁻¹' U ∩ {z | (η k : ℝ) / 2 <
    OpenCone.radius z.2}) ∪ Ok k ×ˢ {c | (OpenCone.radius c : ℝ) < η k})
  have hWo : ∀ k, IsOpen (W k) := fun k => hφe.isOpenMap _
    (((hU.preimage hφe.continuous).inter (isOpen_lt continuous_const hrad)).union
      ((hOo k).prod (isOpen_lt (NNReal.continuous_coe.comp OpenCone.continuous_radius)
        continuous_const)))
  have hWU : ∀ k, W k ⊆ U := by
    rintro k _ ⟨z, ⟨hz, -⟩ | ⟨hz, hc⟩, rfl⟩
    · exact hz
    · exact hz z.2 (NNReal.coe_le_coe.1 (show (OpenCone.radius z.2 : ℝ) < η k from hc).le)
  have hmono : Monotone W := by
    rintro i j hij _ ⟨z, ⟨hz, hr⟩ | ⟨hz, hc⟩, rfl⟩ <;> refine mem_image_of_mem _ ?_
    · exact .inl ⟨hz, lt_of_le_of_lt (div_le_div_of_nonneg_right (hηm hij) zero_le_two) hr⟩
    · by_cases hj : (η j : ℝ) / 2 < OpenCone.radius z.2
      · exact .inl ⟨hz z.2 (NNReal.coe_le_coe.1 (show (OpenCone.radius z.2 : ℝ) < η i from hc).le),
          hj⟩
      · exact .inr ⟨fun c hc' => hz c (le_trans hc' (NNReal.coe_le_coe.1 (hηm hij))),
          (not_lt.1 hj).trans_lt (half_lt_self (hη j))⟩
  have hunion : U = ⋃ k, W k := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset hWU)
    obtain ⟨⟨p, c⟩, rfl⟩ := hUφ hx
    by_cases hc : c = OpenCone.apex
    · subst hc
      obtain ⟨r, ε, hr, hε, hsub⟩ := exists_ball_shrink_subset p
        ((hU.preimage hφe.continuous).mem_nhds (x := (p, OpenCone.apex)) hx)
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
      refine mem_iUnion.2 ⟨k, mem_image_of_mem _ (.inr ⟨fun c hc => ?_, by simpa using hη k⟩)⟩
      have := hsub (0, expand ε c)
      rwa [univBall_apply_zero, shrink_expand (lt_of_le_of_lt (NNReal.coe_le_coe.2 hc) hk)] at this
    · have hc' : (0 : ℝ) < OpenCone.radius c :=
        NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h => hc (OpenCone.radius_eq_zero_iff.1 h))
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hc')).exists
      exact mem_iUnion.2 ⟨k, mem_image_of_mem _ (.inl ⟨hx, lt_trans (half_lt_self (hη k)) hk⟩)⟩
  rw [hunion]
  refine .sequential W hmono fun k => ?_
  let C := (η k : ℝ) / 4
  let D := (η k : ℝ) / 8
  have hD : 0 < D := by have := hη k; positivity
  have hDC : D < C := div_lt_div_of_pos_left (hη k) (by norm_num) (by norm_num)
  let aff : OpenPartialHomeomorph ℝ ℝ :=
    ((univUnitBall (E := ℝ)).trans ((Homeomorph.mulLeft₀ D hD.ne').trans
      (Homeomorph.addLeft C)).toOpenPartialHomeomorph).trans Real.expPartialHomeomorph.symm
  have haff : IsSmoothPartialDiffeo aff := by
    refine ((IsSmoothPartialDiffeo.trans ⟨contDiff_univUnitBall.contDiffOn,
      contDiffOn_univUnitBall_symm⟩ ⟨?_, ?_⟩)).trans (IsSmoothPartialDiffeo.symm ⟨?_, ?_⟩)
    · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
    · exact (contDiff_const.mul (contDiff_const.add contDiff_id)).contDiffOn
    · exact Real.contDiff_exp.contDiffOn
    · exact Real.contDiffOn_log.mono fun x hx => ne_of_gt (show (0 : ℝ) < x from hx)
  have hpos : ∀ t, 0 < C + D * univUnitBall t := fun t => by
    have := univUnitBall_mem_Ioo t
    nlinarith [this.1]
  have haffs : aff.source = univ := eq_univ_of_forall fun t => ⟨⟨mem_univ t, trivial⟩, hpos t⟩
  have haffe : ∀ t, Real.exp (aff t) = C + D * univUnitBall t := fun t => Real.exp_log (hpos t)
  let f : X.carrier → ℝ := fun x =>
    max (-1) (min 1 (((OpenCone.radius (Φ.symm x).2 : ℝ) - C) / D))
  have hfz : ∀ z, f (φ.map z) = max (-1) (min 1 (((OpenCone.radius z.2 : ℝ) - C) / D)) := fun z => by
    simp only [f, hΦ]
  have hfIoo : ∀ z, f (φ.map z) ∈ Ioo (-1 : ℝ) 1 ↔
      C - D < OpenCone.radius z.2 ∧ (OpenCone.radius z.2 : ℝ) < C + D := fun z => by
    rw [hfz]
    simp only [mem_Ioo, max_lt_iff, lt_max_iff, min_lt_iff, lt_min_iff, lt_self_iff_false,
      false_or, div_lt_iff₀ hD, lt_div_iff₀ hD, neg_one_mul, one_mul, lt_sub_iff_add_lt,
      sub_lt_iff_lt_add]
    constructor
    · rintro ⟨⟨-, h⟩, -, h'⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨by norm_num, by linarith⟩, by norm_num, by linarith⟩
  have hf : ContinuousOn f (W k) :=
    ((continuous_const.max (continuous_const.min
      ((continuous_id.sub continuous_const).div_const D))).comp_continuousOn
      (hrad.comp_continuousOn Φ.continuousOn_symm)).mono
      ((hWU k).trans (hUφ.trans (by rintro _ ⟨z, rfl⟩; exact Φ.map_source (mem_univ z))))
  -- near the cone-locus the set is a tube
  have hprod : ∀ z, (OpenCone.radius z.2 : ℝ) < η k / 2 → (φ.map z ∈ W k ↔ z.1 ∈ Ok k) := by
    intro z hz
    refine ⟨?_, fun h => mem_image_of_mem _ (.inr ⟨h, hz.trans (half_lt_self (hη k))⟩)⟩
    rintro ⟨z', hz', he⟩
    obtain rfl := hφe.injective he
    rcases hz' with ⟨-, hr⟩ | ⟨h, -⟩
    · exact absurd hr (not_lt.2 hz.le)
    · exact h
  have hoff' : ∀ z, -1 < f (φ.map z) → z.2 ≠ OpenCone.apex := by
    intro z hz hc
    rw [hfz, hc, OpenCone.radius_apex] at hz
    rcases lt_max_iff.1 hz with h | h
    · exact lt_irrefl _ h
    · rw [lt_min_iff, lt_div_iff₀ hD] at h
      push_cast at h
      linarith [h.2]
  have hCD : C + D < η k / 2 := by show (η k : ℝ) / 4 + η k / 8 < η k / 2; linarith [hη k]
  let κ : ℝ × Ok k × φ.link.carrier → X.carrier :=
    fun w => φ.map (w.2.1.1, OpenCone.mk (Real.toNNReal (Real.exp (aff w.1))) w.2.2)
  have hκ : IsOpenEmbedding κ := by
    let shuffle : ℝ × Ok k × φ.link.carrier ≃ₜ Ok k × ℝ × φ.link.carrier :=
      (Homeomorph.prodAssoc _ _ _).symm.trans
        (((Homeomorph.prodComm _ _).prodCongr (Homeomorph.refl _)).trans
          (Homeomorph.prodAssoc _ _ _))
    exact hφe.comp (((hOo k).isOpenEmbedding_subtypeVal.prodMap (OpenCone.isOpenEmbedding_mk_exp.comp
      ((aff.isOpenEmbedding haffs).prodMap IsOpenEmbedding.id))).comp shuffle.isOpenEmbedding)
  have hκr : ∀ t (p : Ok k) (y : φ.link.carrier), (OpenCone.radius (OpenCone.mk (Real.toNNReal (Real.exp (aff t))) y) : ℝ) =
      C + D * univUnitBall t := fun t p y => by
    rw [OpenCone.radius_mk, Real.coe_toNNReal _ (Real.exp_pos _).le, haffe]
  refine .of_collar (hWo k) hf (fun x _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
    hκ ?_ ?_ (fun h => exists_isSliceChart_radial hφ (hOo k) aff haffs haff h) ?_ ?_ ?_
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, p, y⟩, rfl⟩
      have ht := univUnitBall_mem_Ioo t
      have hr := hκr t p y
      refine ⟨(hprod _ ?_).2 p.2, (hfIoo _).2 ?_⟩
      · exact lt_trans (by rw [hr]; nlinarith [ht.2]) hCD
      · rw [hr]
        constructor <;> nlinarith [ht.1, ht.2]
    · rintro _ ⟨⟨⟨p, c⟩, hz, rfl⟩, hfz'⟩
      obtain ⟨h1, h2⟩ := (hfIoo (p, c)).1 hfz'
      have hp := (hprod (p, c) (h2.trans hCD)).1 (mem_image_of_mem _ hz)
      rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨s, y, hs, rfl⟩
      · simp at h1
        linarith
      simp only [OpenCone.radius_mk] at h1 h2
      have hu : ((s : ℝ) - C) / D ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by rw [lt_div_iff₀ hD]; linarith, by rw [div_lt_iff₀ hD]; linarith⟩
      refine ⟨((univUnitBall (E := ℝ)).symm (((s : ℝ) - C) / D), ⟨p, hp⟩, y),
        congrArg φ.map (Prod.ext rfl ?_)⟩
      show OpenCone.mk (Real.toNNReal (Real.exp (aff _))) y = _
      rw [haffe, univUnitBall_symm_apply_of_mem hu, mul_div_cancel₀ _ hD.ne', add_sub_cancel,
        Real.toNNReal_coe]
  · rintro t ⟨p, y⟩
    have ht := univUnitBall_mem_Ioo t
    show f (φ.map _) = _
    rw [hfz, hκr t p y, add_sub_cancel_left, mul_div_cancel_left₀ _ hD.ne', min_eq_right ht.2.le,
      max_eq_right ht.1.le]
  · have h : W k ∩ f ⁻¹' Ico (-1) 1 =
        φ.map '' (Ok k ×ˢ {c | (OpenCone.radius c : ℝ) < C + D}) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨z, hz, rfl⟩, hfz'⟩
        have hz2 : (OpenCone.radius z.2 : ℝ) < C + D := by
          by_contra hc
          have hq : (1 : ℝ) ≤ ((OpenCone.radius z.2 : ℝ) - C) / D := by
            rw [le_div_iff₀ hD]; linarith
          have := hfz'.2
          rw [hfz, min_eq_left hq] at this
          simp at this
        exact mem_image_of_mem _ ⟨(hprod z (hz2.trans hCD)).1 (mem_image_of_mem _ hz), hz2⟩
      · rintro _ ⟨z, ⟨hp, hz2⟩, rfl⟩
        refine ⟨(hprod z (lt_trans hz2 hCD)).2 hp, ?_⟩
        rw [mem_preimage, hfz]
        refine ⟨le_max_left _ _, max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) ?_)⟩
        rw [div_lt_iff₀ hD]
        linarith [show (OpenCone.radius z.2 : ℝ) < C + D from hz2]
    rw [h]
    exact .tube hφ (by linarith) (.of_isOpen (hOo k))
  · have h : W k ∩ f ⁻¹' Ioc (-1) 1 = W k ∩ f ⁻¹' Ioi (-1) := by
      ext x
      simp [f]
    rw [h]
    refine hoff _ (hf.isOpen_inter_preimage (hWo k) isOpen_Ioi) ?_
    rintro _ ⟨⟨z, -, rfl⟩, hz⟩
    exact mem_image_of_mem _ (hoff' z hz)
  · refine hoff _ (hf.isOpen_inter_preimage (hWo k) isOpen_Ioo) ?_
    rintro _ ⟨⟨z, -, rfl⟩, hz⟩
    exact mem_image_of_mem _ (hoff' z hz.1)

end ConicallySmoothStratifiedSpace

end Topology
