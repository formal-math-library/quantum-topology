import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.TangentPlanes
import Canon.Other.Proofs.Lemmas.Knot.SliceSurface.LevelIsotopy

/-!
# Regular times of a cobordism

At a time without critical points, the ends included, the slice is a link, and the slices at the
nearby times are one moving link.

## Main results

* `LinkCobordism.exists_levelField_of_regular`;
* `LinkCobordism.exists_isSliceFamily_of_regular`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Canon.LinkCobordism

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- Over times in the slab without critical points some field cuts the oriented slices out of the
surface. -/
theorem exists_levelField_of_regular {I : Set ℝ} (hI : IsClosed I) (hI01 : I ⊆ Icc 0 1)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ I → ¬ T.IsCriticalPoint p) :
    ∃ V : SpaceTime → Space, IsLevelField T.carrier I V ∧
      ∀ (t : ℝ) (L : Link), t ∈ I → IsLevelLink T.carrier V t L → T.IsSliceAt t L := by
  obtain ⟨form, hfc, halt, hne, hiff⟩ := T.exists_form
  let A : SpaceTime → Set Space := fun x =>
    {v | x ∈ T.carrier → x.2 ∈ I → (v, (0 : ℝ)) ∈ tangentSpan T.carrier x ∧
      ∀ w ∈ tangentSpan T.carrier x, 0 < w.2 → 0 < form x w (v, (0 : ℝ))}
  have hA : ∀ x, Convex ℝ (A x) := by
    intro x v hv v' hv' a b ha hb hab hx hxI
    obtain ⟨h₁, h₂⟩ := hv hx hxI
    obtain ⟨h₁', h₂'⟩ := hv' hx hxI
    have he : ((a • v + b • v', (0 : ℝ)) : SpaceTime) =
        a • (v, (0 : ℝ)) + b • (v', (0 : ℝ)) := by simp [Prod.ext_iff]
    rw [he]
    refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₁'),
      fun w hw hpos => ?_⟩
    have e₁ := h₂ w hw hpos
    have e₂ := h₂' w hw hpos
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · nlinarith [show b = 1 by linarith]
    · nlinarith [mul_pos ha' e₁, mul_nonneg hb e₂.le]
  have hloc : ∀ p, ∃ U ∈ 𝓝 p, ∃ f : SpaceTime → Space,
      ContMDiffOn 𝓘(ℝ, SpaceTime) 𝓘(ℝ, Space) ∞ f U ∧ ∀ x ∈ U, f x ∈ A x := by
    intro p
    by_cases hp : p ∈ T.carrier ∧ p.2 ∈ I
    swap
    · exact ⟨(T.carrier ∩ Prod.snd ⁻¹' I)ᶜ,
        (T.isCompact.isClosed.inter (hI.preimage continuous_snd)).isOpen_compl.mem_nhds hp,
        fun _ => 0, contMDiffOn_const, fun x hx h h' => absurd ⟨h, h'⟩ hx⟩
    obtain ⟨hpT, hpI⟩ := hp
    obtain ⟨U, P, hU, hpU, hP, hPv⟩ := T.exists_planeProjection hpT
    have hcr := hreg p hpT hpI
    simp only [IsCriticalPoint, hpT, true_and, not_forall] at hcr
    obtain ⟨w₀, hw₀, hw₀2⟩ := hcr
    obtain ⟨v₀, v₁, hli, hspan, -⟩ := T.exists_curves hpT
    have hv : v₀ ∈ tangentSpan T.carrier p ∧ v₁ ∈ tangentSpan T.carrier p := by
      rw [hspan]
      exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    set u : SpaceTime := if v₁.2 = 0 then v₁ else v₁.2 • v₀ - v₀.2 • v₁ with hu
    have hu2 : u.2 = 0 := by
      rw [hu]; split_ifs with h
      exacts [h, by simp [mul_comm]]
    have huT : u ∈ tangentSpan T.carrier p := by
      rw [hu]; split_ifs
      exacts [hv.2, Submodule.sub_mem _ (Submodule.smul_mem _ _ hv.1)
        (Submodule.smul_mem _ _ hv.2)]
    have hu0 : u ≠ 0 := by
      rw [hu]; split_ifs with h
      · exact hli.ne_zero 1
      · intro h0
        rw [LinearIndependent.pair_iff] at hli
        exact h ((hli v₁.2 (-v₀.2) (by rw [neg_smul, ← sub_eq_add_neg]; exact h0)).1)
    -- moved along
    let W : SpaceTime → SpaceTime := fun x => P x w₀
    let Q : SpaceTime → SpaceTime := fun x => P x u - ((P x u).2 / (W x).2) • W x
    have hWp : W p = w₀ := (hPv p hpU hpT w₀).2 hw₀
    have hQp : Q p = u := by simp [Q, (hPv p hpU hpT u).2 huT, hu2]
    have hW : ContDiffOn ℝ ∞ W U := hP.clm_apply contDiffOn_const
    have hU' : IsOpen (U ∩ (fun x => (W x).2) ⁻¹' {0}ᶜ) :=
      hW.continuousOn.snd.isOpen_inter_preimage hU isOpen_compl_singleton
    have hpU' : p ∈ U ∩ (fun x => (W x).2) ⁻¹' {0}ᶜ := ⟨hpU, by simpa [hWp] using hw₀2⟩
    have hQ : ContDiffOn ℝ ∞ Q (U ∩ (fun x => (W x).2) ⁻¹' {0}ᶜ) :=
      (((hP.clm_apply contDiffOn_const).mono inter_subset_left)).sub
        ((((hP.clm_apply contDiffOn_const).mono inter_subset_left).snd.div
          (hW.mono inter_subset_left).snd fun x hx => hx.2).smul (hW.mono inter_subset_left))
    have hQ2 : ∀ x ∈ U ∩ (fun x => (W x).2) ⁻¹' {0}ᶜ, (Q x).2 = 0 := fun x hx => by
      simp [Q, div_mul_cancel₀ _ (show (W x).2 ≠ 0 from hx.2)]
    have hQT : ∀ x ∈ U ∩ (fun x => (W x).2) ⁻¹' {0}ᶜ, x ∈ T.carrier →
        W x ∈ tangentSpan T.carrier x ∧ Q x ∈ tangentSpan T.carrier x := fun x hx hxT =>
      ⟨(hPv x hx.1 hxT _).1, Submodule.sub_mem _ (hPv x hx.1 hxT _).1
        (Submodule.smul_mem _ _ (hPv x hx.1 hxT _).1)⟩
    -- the sign
    set g : SpaceTime → ℝ := fun x => (W x).2 * form x (W x) (Q x) with hg
    have hgp : g p ≠ 0 := by
      simp only [hg, hWp, hQp]
      refine mul_ne_zero hw₀2 (hne p hpT _ hw₀ _ huT ?_)
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have : a = 0 := by
        have := congrArg Prod.snd hab
        simpa [hu2, hw₀2] using this
      subst this
      simpa [hu0] using hab
    have hgc : ContinuousWithinAt g T.carrier p := by
      have hc : ∀ {f : SpaceTime → SpaceTime} {V}, IsOpen V → p ∈ V → ContDiffOn ℝ ∞ f V →
          ContinuousWithinAt f T.carrier p := fun hV hm hf =>
        (hf.continuousOn.continuousAt (hV.mem_nhds hm)).continuousWithinAt
      exact ((hc hU hpU hW).snd).mul (((hfc p hpT).clm_apply (hc hU hpU hW)).clm_apply
        (hc hU' hpU' hQ))
    have hsgn : ∀ᶠ x in 𝓝[T.carrier] p, 0 < g p * g x :=
      (continuousWithinAt_const.mul hgc).eventually (lt_mem_nhds (mul_self_pos.2 hgp))
    obtain ⟨O, hO, hOp, hOg⟩ := mem_nhdsWithin.1 hsgn
    refine ⟨U ∩ (fun x => (W x).2) ⁻¹' {0}ᶜ ∩ O, (hU'.inter hO).mem_nhds ⟨hpU', hOp⟩,
      fun x => g p • (Q x).1, ?_, fun x hx hxT _ => ?_⟩
    · rw [contMDiffOn_iff_contDiffOn]
      exact (contDiffOn_const (c := g p)).smul (hQ.mono inter_subset_left).fst
    obtain ⟨hWx, hQx⟩ := hQT x hx.1 hxT
    have he : ((g p • (Q x).1, (0 : ℝ)) : SpaceTime) = g p • Q x := by
      simp [Prod.ext_iff, hQ2 x hx.1]
    rw [he]
    refine ⟨Submodule.smul_mem _ _ hQx, fun w hw hw2 => ?_⟩
    have hgx : 0 < g p * g x := hOg ⟨hx.2, hxT⟩
    have hli' : LinearIndependent ℝ ![W x, Q x] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have ha : a = 0 := by
        have := congrArg Prod.snd hab
        simpa [hQ2 x hx.1, show (W x).2 ≠ 0 from hx.1.2] using this
      subst ha
      rw [zero_smul, zero_add, smul_eq_zero] at hab
      refine ⟨rfl, hab.resolve_right fun h0 => ?_⟩
      simp [hg, h0] at hgx
    obtain ⟨a₀, a₁, hli₂, heq, -⟩ := T.exists_curves hxT
    have hle : Submodule.span ℝ (range ![W x, Q x]) ≤ tangentSpan T.carrier x := by
      rw [Submodule.span_le]
      rintro z ⟨i, rfl⟩
      fin_cases i
      exacts [hWx, hQx]
    have hsp : Submodule.span ℝ (range ![W x, Q x]) = tangentSpan T.carrier x := by
      refine Submodule.eq_of_le_of_finrank_le hle ?_
      rw [heq, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli₂,
        finrank_span_eq_card hli']
    rw [← hsp, Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hw
    obtain ⟨a, b, rfl⟩ := hw
    have hexp : form x (a • W x + b • Q x) (g p • Q x) = g p * (a * form x (W x) (Q x)) := by
      simp [halt x hxT, mul_comm, mul_left_comm]
    have hw2' : 0 < a * (W x).2 := by simpa [hQ2 x hx.1] using hw2
    rw [hexp]
    simp only [hg] at hgx
    rcases lt_or_gt_of_ne (show (W x).2 ≠ 0 from hx.1.2) with hs | hs
    · nlinarith [neg_of_mul_pos_left hw2' hs.le, mul_pos hgx hw2']
    · nlinarith [pos_of_mul_pos_left hw2' hs.le, mul_pos hgx hw2']
  obtain ⟨V, hV⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, SpaceTime) hA hloc
  have hVs : ContDiff ℝ ∞ V := contMDiff_iff_contDiff.1 V.contMDiff
  have hrise : ∀ x ∈ T.carrier, x.2 ∈ I → ∃ w ∈ tangentSpan T.carrier x, 0 < w.2 :=
    fun x hx hxI => by
      have hcr := hreg x hx hxI
      simp only [IsCriticalPoint, hx, true_and, not_forall] at hcr
      obtain ⟨w, hw, hw2⟩ := hcr
      exact ⟨w.2 • w, Submodule.smul_mem _ _ hw, by simpa using mul_self_pos.2 hw2⟩
  have hV0 : ∀ x ∈ T.carrier, x.2 ∈ I → V x ≠ 0 := fun x hx hxI h0 => by
    obtain ⟨w, hw, hw2⟩ := hrise x hx hxI
    simpa [h0, Prod.mk_zero_zero] using (hV x hx hxI).2 w hw hw2
  refine ⟨V, ⟨hVs, fun p hp hpI => ?_, hV0⟩, fun t L ht hL => ⟨hL.1.symm, fun i s => ?_⟩⟩
  · obtain ⟨φ, hpφ, hφ, hφ', hslab, hmem⟩ := T.exists_chart p hp
    let π : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj (2 : Fin 4)).prod (EuclideanSpace.proj 3)
    have hd : ∀ x ∈ φ.source, HasFDerivAt (fun y => (φ y 2, φ y 3))
        (π.comp (fderiv ℝ φ x)) x := fun x hx => π.hasFDerivAt.comp x
      ((hφ.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hx)).hasFDerivAt
    -- the horizontal rank
    obtain ⟨w, hw, hw2⟩ := hrise p hp hpI
    have hker : π (fderiv ℝ φ p w) = 0 := by
      obtain ⟨h₂, h₃⟩ := T.apply_eq_zero_of_mem_tangentSpan hφ hmem hp hpφ hw
      simp [π, h₂, h₃]
    have hDsurj : Surjective (fderiv ℝ φ p) := by
      intro z
      have hE : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ p)) (φ p) :=
        ((hφ'.differentiableOn (by simp)).differentiableAt
          (φ.open_target.mem_nhds (φ.map_source hpφ))).hasFDerivAt
      have hD : HasFDerivAt φ (fderiv ℝ φ p) (φ.symm (φ p)) := by
        rw [φ.left_inv hpφ]
        exact ((hφ.differentiableOn (by simp)).differentiableAt
          (φ.open_source.mem_nhds hpφ)).hasFDerivAt
      exact ⟨fderiv ℝ φ.symm (φ p) z, DFunLike.congr_fun (((hD.comp (φ p) hE).congr_of_eventuallyEq
        (eventually_of_mem (φ.open_target.mem_nhds (φ.map_source hpφ))
          fun y hy => (φ.right_inv hy).symm)).unique (hasFDerivAt_id (φ p))) z⟩
    have hhor : ∀ c, ∃ v : Space, π (fderiv ℝ φ p (v, 0)) = c := fun c => by
      obtain ⟨z, hz⟩ := hDsurj (c.1 • EuclideanSpace.single 2 1 + c.2 • EuclideanSpace.single 3 1)
      refine ⟨z.1 - (z.2 / w.2) • w.1, ?_⟩
      rw [show ((z.1 - (z.2 / w.2) • w.1, (0 : ℝ)) : SpaceTime) = z - (z.2 / w.2) • w by
        simp [Prod.ext_iff, div_mul_cancel₀ _ hw2.ne'], map_sub, map_sub, map_smul, map_smul,
        hker, hz]
      simp [π]
    obtain ⟨e₁, he₁⟩ := hhor (1, 0)
    obtain ⟨e₂, he₂⟩ := hhor (0, 1)
    let d : SpaceTime → ℝ := fun x =>
      (π (fderiv ℝ φ x (e₁, 0))).1 * (π (fderiv ℝ φ x (e₂, 0))).2 -
        (π (fderiv ℝ φ x (e₁, 0))).2 * (π (fderiv ℝ φ x (e₂, 0))).1
    have hdc : ContinuousOn d φ.source := by
      have hD : ContinuousOn (fderiv ℝ φ) φ.source :=
        hφ.continuousOn_fderiv_of_isOpen φ.open_source (by simp)
      have h : ∀ e : Space, ContinuousOn (fun x => π (fderiv ℝ φ x (e, 0))) φ.source := fun e =>
        π.continuous.comp_continuousOn (hD.clm_apply continuousOn_const)
      exact ((h e₁).fst.mul (h e₂).snd).sub ((h e₁).snd.mul (h e₂).fst)
    refine ⟨φ.source ∩ d ⁻¹' {0}ᶜ, fun y => (φ y 2, φ y 3),
      hdc.isOpen_inter_preimage φ.open_source isOpen_compl_singleton,
      ⟨hpφ, by simp [d, he₁, he₂]⟩,
      ((contDiff_euclidean.1 contDiff_id 2).comp_contDiffOn hφ |>.prodMk
        ((contDiff_euclidean.1 contDiff_id 3).comp_contDiffOn hφ)).mono inter_subset_left,
      fun x hx hxI => ?_, fun x hx => ⟨fun c => ?_, fun hxT hxI => ?_⟩⟩
    · rw [hmem x hx.1, and_iff_right ((hslab x hx.1).1 (hI01 hxI)), Prod.mk_eq_zero]
    · rw [(hd x hx.1).fderiv]
      set p₁ := π (fderiv ℝ φ x (e₁, 0))
      set p₂ := π (fderiv ℝ φ x (e₂, 0))
      have hdx : p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0 := hx.2
      refine ⟨((c.1 * p₂.2 - c.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) • e₁ +
        ((p₁.1 * c.2 - p₁.2 * c.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)) • e₂, ?_⟩
      set r := (c.1 * p₂.2 - c.2 * p₂.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)
      set r' := (p₁.1 * c.2 - p₁.2 * c.1) / (p₁.1 * p₂.2 - p₁.2 * p₂.1)
      show π (fderiv ℝ φ x (r • e₁ + r' • e₂, 0)) = c
      rw [show ((r • e₁ + r' • e₂, (0 : ℝ)) : SpaceTime) = r • (e₁, (0 : ℝ)) + r' • (e₂, (0 : ℝ))
        by simp [Prod.ext_iff], map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      show r • p₁ + r' • p₂ = c
      ext <;> simp only [r, r', Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdx] <;> ring
    · rw [(hd x hx.1).fderiv]
      obtain ⟨h₂, h₃⟩ := T.apply_eq_zero_of_mem_tangentSpan hφ hmem hxT hx.1 ((hV x hxT hxI).1)
      simp [π, h₂, h₃]
  · obtain ⟨r, hr, hrd⟩ := hL.2 i s
    have hx : (L.curve i s, t) ∈ T.carrier := hL.1.le (mem_iUnion.2 ⟨i, s, rfl⟩)
    obtain ⟨h₁, h₂⟩ := hV _ hx ht
    obtain ⟨w, hw, hw2⟩ := hrise _ hx ht
    refine ⟨w, hw2, (hiff _ _ _).2 ⟨hx, hw, ?_, ?_⟩⟩
    · rw [hrd, show ((r • V (L.curve i s, t), (0 : ℝ)) : SpaceTime) =
        r • (V (L.curve i s, t), (0 : ℝ)) by simp [Prod.ext_iff]]
      exact Submodule.smul_mem _ _ h₁
    · rw [hrd, show ((r • V (L.curve i s, t), (0 : ℝ)) : SpaceTime) =
        r • (V (L.curve i s, t), (0 : ℝ)) by simp [Prod.ext_iff], map_smul, smul_eq_mul]
      exact mul_pos hr (h₂ w hw hw2)

/-- About a time without critical points, which may be an end, the slices at any two times of a
small interval are the first and last member of one moving link. -/
theorem exists_isSliceFamily_of_regular {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ p ∈ T.carrier, p.2 = t₀ → ¬ T.IsCriticalPoint p) :
    ∃ δ > 0, ∀ a b, a < b → Icc a b ⊆ Icc (t₀ - δ) (t₀ + δ) ∩ Icc 0 1 →
      ∃ F : CurveFamily, T.IsSliceFamily a b F := by
  have hclosed : IsClosed {p ∈ T.carrier | T.IsCriticalPoint p} := by
    refine isSeqClosed_iff_isClosed.1 fun x p hx hxp => ?_
    have hp : p ∈ T.carrier :=
      T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall fun n => (hx n).1)
    refine ⟨hp, hp, fun v hv => ?_⟩
    obtain ⟨w, hw, hwv⟩ := T.exists_tendsto_tangentSpan hp (fun n => (hx n).1) hxp hv
    exact tendsto_nhds_unique ((continuous_snd.tendsto v).comp hwv)
      (tendsto_const_nhds.congr fun n => ((hx n).2.2 _ (hw n)).symm)
  have hcpt : IsCompact {p ∈ T.carrier | T.IsCriticalPoint p} :=
    T.isCompact.of_isClosed_subset hclosed fun p hp => hp.1
  have hout : t₀ ∉ Prod.snd '' {p ∈ T.carrier | T.IsCriticalPoint p} := by
    rintro ⟨p, ⟨hp, hc⟩, rfl⟩
    exact hreg p hp rfl hc
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
    ((hcpt.image continuous_snd).isClosed.isOpen_compl.mem_nhds hout)
  let I : Set ℝ := Icc (t₀ - η / 2) (t₀ + η / 2) ∩ Icc 0 1
  have hI : ∀ p ∈ T.carrier, p.2 ∈ I → ¬ T.IsCriticalPoint p := fun p hp hpI hc =>
    hball (show p.2 ∈ ball t₀ η by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hpI.1.1, hpI.1.2]) ⟨p, ⟨hp, hc⟩, rfl⟩
  obtain ⟨V, hV, hVs⟩ := T.exists_levelField_of_regular (isClosed_Icc.inter isClosed_Icc)
    inter_subset_right hI
  have ht₀I : t₀ ∈ I := ⟨⟨by linarith, by linarith⟩, ht₀⟩
  obtain ⟨L, hL⟩ := hV.exists_levelLink T.isCompact ht₀I
  obtain ⟨δ, hδ, H, hH, hper, -, hlink⟩ := hV.exists_levelFamily T.isCompact ht₀I hL
  refine ⟨min δ η / 2, by positivity, fun a b hab hsub => ?_⟩
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ I ∧ dist (a + s * (b - a)) t₀ < δ :=
    fun s hs => by
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hsub (show a + s * (b - a) ∈ Icc a b from
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
      have := min_le_left δ η
      have := min_le_right δ η
      refine ⟨⟨⟨by linarith, by linarith⟩, h₃⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => H i (a + q.1 * (b - a)) q.2 := fun i =>
    (hH i).comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
  have hcj : ∀ i j, ContDiff ℝ ∞ fun q : ℝ × ℝ => H i (a + q.1 * (b - a)) q.2 j := fun i j =>
    contDiff_euclidean.1 (hc i) j
  let F : CurveFamily :=
    { numComponents := L.numComponents
      plane := fun i q => (H i (a + q.1 * (b - a)) q.2 0, H i (a + q.1 * (b - a)) q.2 1)
      height := fun i q => H i (a + q.1 * (b - a)) q.2 2
      contDiff_plane := fun i => (hcj i 0).prodMk (hcj i 1)
      contDiff_height := fun i => hcj i 2
      periodic_plane := fun i τ t => by simp only [hper i _ t]
      periodic_height := fun i τ t => by simp only [hper i _ t]
      injective := fun τ hτ i j s t h₁ h₂ => by
        obtain ⟨L', e, he, -⟩ := hlink _ (hmem τ hτ).1 (hmem τ hτ).2
        obtain ⟨hij, hk⟩ := L'.eq_imp (e i) (e j) s t (by
          rw [he, he]
          simp only [Prod.mk.injEq] at h₁
          ext k
          fin_cases k
          exacts [h₁.1, h₁.2, h₂])
        exact ⟨e.injective hij, hk⟩
      immersed := fun τ hτ i t => by
        obtain ⟨L', e, he, -⟩ := hlink _ (hmem τ hτ).1 (hmem τ hτ).2
        by_contra h
        push_neg at h
        have hp := (hasDerivAt_param (((hcj i 0).prodMk (hcj i 1)).differentiable (by simp)
          (τ, t)))
        have hz := (hasDerivAt_param ((hcj i 2).differentiable (by simp) (τ, t)))
        rw [h.1] at hp
        rw [h.2] at hz
        apply L'.deriv_ne_zero (e i) t
        rw [he]
        have hd := (((hc i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
          t).hasDerivAt (f := fun u => H i (a + τ * (b - a)) u)
        ext k
        have hk := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
        fin_cases k
        · exact hk.unique ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hp)
        · exact hk.unique ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hp)
        · exact hk.unique hz }
  refine ⟨F, hab, fun s hs => ?_⟩
  obtain ⟨L', e, he, hL'⟩ := hlink _ (hmem s hs).1 (hmem s hs).2
  have hcur : ∀ i u, (F.link hs).curve i u = L'.curve (e i) u := fun i u => by
    refine Eq.trans ?_ (congrFun (he i) u).symm
    ext k
    fin_cases k <;> rfl
  refine hVs _ _ (hmem s hs).1 ⟨?_, fun i u => ?_⟩
  · rw [← hL'.1]
    refine subset_antisymm (iUnion_subset fun i => range_subset_iff.2 fun u =>
      mem_iUnion.2 ⟨e i, u, (hcur i u).symm⟩) (iUnion_subset fun j => range_subset_iff.2 fun u =>
      mem_iUnion.2 ⟨e.symm j, u, (hcur _ u).trans ?_⟩)
    exact congrArg (L'.curve · u) (e.apply_symm_apply j)
  · obtain ⟨r, hr, hrd⟩ := hL'.2 (e i) u
    rw [show (F.link hs).curve i = L'.curve (e i) from funext (hcur i)]
    exact ⟨r, hr, hrd⟩

end Canon.LinkCobordism
