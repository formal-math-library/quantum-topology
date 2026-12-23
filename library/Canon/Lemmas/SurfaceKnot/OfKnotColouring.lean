/-
Colourings and state sums of diagrams as those of the family of a moving surface-knot.
-/
import Canon.SurfaceKnot.StateSum
import Canon.Lemmas.SurfaceKnot.OfKnotRegular
import Canon.Lemmas.SurfaceKnot.GermRulesBranch
import Canon.Lemmas.SurfaceKnot.ColourGerm

/-!
# Colourings of diagrams and of families

At a time at which a moving surface-knot has a generic projection, the colourings of its diagram
are the germ colourings of its family, hence correspond to the colourings of legs, and its triple
points are those of the family.  So both state sums agree, and the diagram has finitely many
colourings by a finite quandle and finitely many triple points.

## Main results

* `SurfaceKnot.colouringEquivGerm`: the colourings.
* `SurfaceKnot.stateSum_movingFamily`: the state sums.
* `SurfaceKnot.finite_colouring_triplePoint`: finiteness.
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Quandles

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
  [CompactSpace M] [T2Space M]

omit [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] in
/-- A point at short straight distance from `a` is near `a`. -/
theorem tendsto_nearby (a : M) (v : E2) :
    Tendsto (nearby a v) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have h : ContinuousAt (nearby a v) 0 := by
    refine ContinuousAt.comp (g := (extChartAt (𝓡 2) a).symm) ?_ (by fun_prop)
    simpa using continuousAt_extChartAt_symm (I := 𝓡 2) a
  have h0 : nearby a v 0 = a := by simp [nearby]
  exact (h0 ▸ h.tendsto).mono_left nhdsWithin_le_nhds

/-- The projection of a short straight segment from `a` starts along the image of its vector. -/
theorem hasDerivAt_shadow_nearby (L : SurfaceKnot M) (a : M) (v : E2) :
    HasDerivAt (fun r => L.shadow (nearby a v r)) (L.shadowDeriv a v) 0 := by
  have hd : DifferentiableAt ℝ (L.localShadow a) (extChartAt (𝓡 2) a a) :=
    ((projection.contDiff.comp_contDiffOn (L.contDiffOn_extChartAt_symm a)).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a))).differentiableAt (by simp)
  have hline : HasDerivAt (fun r : ℝ => extChartAt (𝓡 2) a a + r • v) v 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (extChartAt (𝓡 2) a a)
    rwa [one_smul] at this
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

variable (K : SurfaceKnot M) {ψ : ℝ → E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4}
  (hψ : ContDiff ℝ ∞ fun p : ℝ × E4 => ψ p.1 p.2) {s : ℝ}

/-- The points above a point are the sheets above it. -/
theorem mem_overPoints_iff (h : (K.movingFamily hψ).IsRegularAt s) {a d : M} :
    d ∈ (K.moved (ψ s)).overPoints a ↔
      d ∈ (K.movingFamily hψ).sheetsAbove s ((K.movingFamily hψ).toFun s a) := by
  rw [h.mem_sheetsAbove]
  rfl

/-- The under points are those with sheets above them. -/
theorem mem_underPoints_iff (h : (K.movingFamily hψ).IsRegularAt s) {a : M} :
    a ∈ (K.moved (ψ s)).underPoints ↔
      (K.movingFamily hψ).sheetsAbove s ((K.movingFamily hψ).toFun s a) ≠ [] := by
  rw [ne_eq, List.eq_nil_iff_forall_not_mem, not_forall]
  simp only [not_not, ← mem_overPoints_iff K hψ h]
  rfl

/-- One point above means one sheet above. -/
theorem overPoints_eq_singleton_iff (h : (K.movingFamily hψ).IsRegularAt s) {a b : M} :
    (K.moved (ψ s)).overPoints a = {b} ↔
      (K.movingFamily hψ).sheetsAbove s ((K.movingFamily hψ).toFun s a) = [b] := by
  constructor
  · intro hb
    refine h.sheetsAbove_eq (List.pairwise_singleton _ _) fun d => ?_
    rw [List.mem_singleton, ← h.mem_sheetsAbove, ← mem_overPoints_iff K hψ h, hb,
      mem_singleton_iff]
  · intro hb
    ext d
    rw [mem_overPoints_iff K hψ h, hb]
    simp

/-- Leaving `a` along a vector, one gets to the side of a sheet over `a` given by the inner product
of its image with the normal of the sheet. -/
theorem eventually_sideAt_nearby {a b : M} (hb : (K.movingFamily hψ).IsImmersedAt s b)
    (hab : (K.movingFamily hψ).shadow s b = (K.movingFamily hψ).shadow s a) {v : E2}
    (hv : ⟪(K.moved (ψ s)).normal b, (K.moved (ψ s)).shadowDeriv a v⟫ ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < ⟪(K.moved (ψ s)).normal b, (K.moved (ψ s)).shadowDeriv a v⟫ *
      (K.movingFamily hψ).sideAt s b ((K.moved (ψ s)).shadow (nearby a v r)) := by
  obtain ⟨k, hk, hside⟩ := Family.hasStrictFDerivAt_sideAt hb
  set η := (K.moved (ψ s)).shadowDeriv a v
  set c := ⟪(K.moved (ψ s)).normal b, η⟫ with hc
  set g := fun r => (K.movingFamily hψ).sideAt s b ((K.moved (ψ s)).shadow (nearby a v r)) with hg
  have h0 : (K.moved (ψ s)).shadow (nearby a v 0) = (K.movingFamily hψ).shadow s b := by
    rw [hab]; simp [nearby]; rfl
  have hgd : HasDerivAt g (k * c) 0 := by
    have := hside.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_shadow_nearby (K.moved (ψ s)) a v) h0.symm
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, normal_movingFamily] at this
    exact this
  have hg0 : g 0 = 0 := by
    show (K.movingFamily hψ).sideAt s b _ = 0
    rw [h0]; exact Family.sideAt_self hb
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hgd).mono_left
    (nhdsWithin_mono (0 : ℝ) fun r (hr : r ∈ Ioi (0 : ℝ)) => (ne_of_gt hr : r ≠ 0))
  have hpos : 0 < c * (k * c) := by nlinarith [mul_self_pos.2 hv]
  filter_upwards [(hslope.const_mul c).eventually (eventually_gt_nhds hpos),
    self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  rw [slope_def_field, hg0, sub_zero, sub_zero, ← mul_div_assoc] at hr
  exact (div_pos_iff_of_pos_right hr0).1 hr

/-- At a regular time the image of the tangent plane at an immersed point pairs with two vectors
that are independent with its normal in every possible way. -/
theorem exists_inner_shadowDeriv_eq {a : M} (ha : (K.movingFamily hψ).IsImmersedAt s a)
    {m₁ m₂ : E3} (hdet : det₃ ((K.movingFamily hψ).normal s a) m₁ m₂ ≠ 0) (x y : ℝ) :
    ∃ v, ⟪m₁, (K.moved (ψ s)).shadowDeriv a v⟫ = x ∧
      ⟪m₂, (K.moved (ψ s)).shadowDeriv a v⟫ = y := by
  set L : E2 →L[ℝ] ℝ × ℝ := ((innerSL ℝ m₁).prod (innerSL ℝ m₂)).comp
    ((K.movingFamily hψ).shadowDeriv s a) with hL
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hw
    refine ha ?_
    rw [eq_zero_of_inner_eq_zero hdet ((K.movingFamily hψ).inner_normal_shadowDeriv s a w) h1 h2,
      map_zero]
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).1 hinj (x, y)
  refine ⟨(chartFlip K.orientation a).symm w, ?_, ?_⟩
  · have := congrArg Prod.fst hw
    simpa [hL, shadowDeriv_movingFamily] using this
  · have := congrArg Prod.snd hw
    simpa [hL, shadowDeriv_movingFamily] using this

variable {X : Type*} [Quandle X]

/-- The colours of a diagram obey the rules on the surface of its family. -/
theorem obeysRules_colour (h : (K.movingFamily hψ).IsRegularAt s)
    (C : (K.moved (ψ s)).Colouring X) : (K.movingFamily hψ).ObeysRules s C.colour where
  sheet S hS hnil p hp q hq := by
    have hsub : S ⊆ (K.moved (ψ s)).underPointsᶜ := fun d hd hu =>
      (mem_underPoints_iff K hψ h).1 hu (hnil d hd)
    exact C.colour_sheet q (hsub hq) p (hS.subset_connectedComponentIn hq hsub hp)
  negative a hne N hN := by
    set e := K.movingFamily hψ with he
    have hmem : ∀ d ∈ e.sheetsAbove s (e.toFun s a),
        e.shadow s d = e.shadow s a ∧ e.level s a < e.level s d :=
      fun d hd => h.mem_sheetsAbove.1 hd
    have ha : e.IsImmersedAt s a := by
      by_contra hb
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
      exact (hmem d hd).2.ne' (congrArg (e.level s) (h.branch_alone a d hb (hmem d hd).1))
    obtain ⟨v, hv⟩ : ∃ v, ∀ d ∈ e.sheetsAbove s (e.toFun s a),
        ⟪(K.moved (ψ s)).normal d, (K.moved (ψ s)).shadowDeriv a v⟫ = -1 := by
      simp only [← normal_movingFamily K hψ]
      rcases hl : e.sheetsAbove s (e.toFun s a) with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, l⟩⟩⟩
      · exact absurd hl hne
      · obtain ⟨hb, hlt⟩ := hmem b₁ (by simp [hl])
        obtain ⟨v, h1, -⟩ := exists_inner_shadowDeriv_eq K hψ ha (h.det₃_double_ne_zero
          (fun hab => hlt.ne (congrArg (e.level s) hab)) hb) (-1) 0
        exact ⟨v, fun d hd => by rwa [List.mem_singleton.1 hd]⟩
      · obtain ⟨v, h1, h2⟩ := exists_inner_shadowDeriv_eq K hψ ha (h.det₃_pair_ne_zero hl) (-1) (-1)
        refine ⟨v, fun d hd => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        exacts [h1, h2]
      · have hp := h.pairwise_sheetsAbove (e.toFun s a)
        rw [hl] at hp hmem
        simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hp
        obtain ⟨⟨h12, -⟩, ⟨h23, -⟩, -⟩ := hp
        obtain ⟨s1, l1⟩ := hmem b₁ (by simp)
        obtain ⟨s2, -⟩ := hmem b₂ (by simp)
        obtain ⟨s3, -⟩ := hmem b₃ (by simp)
        refine absurd ⟨Function.Injective.of_comp (f := e.level s) (StrictMono.injective
          (Fin.strictMono_iff_lt_succ.2 fun i => ?_)), fun i j => ?_⟩
          (h.no_quadruple ![a, b₁, b₂, b₃])
        · fin_cases i
          exacts [l1, h12, h23]
        · fin_cases i <;> fin_cases j <;> simp [s1, s2, s3]
    have hcol := C.colour_negative a ((mem_underPoints_iff K hψ h).2 hne) v fun d hd => by
      rw [hv d ((mem_overPoints_iff K hψ h).1 hd)]; norm_num
    have hside : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d ∈ {d | d ∈ e.sheetsAbove s (e.toFun s a)},
        e.sideAt s d ((K.moved (ψ s)).shadow (nearby a v r)) < 0 := by
      refine (List.finite_toSet _).eventually_all.2 fun d hd => ?_
      refine (eventually_sideAt_nearby K hψ (h.isImmersedAt_of_mem hd) (hmem d hd).1
        (v := v) (by rw [hv d hd]; norm_num)).mono fun r hr => ?_
      rw [hv d hd] at hr
      linarith
    obtain ⟨r, ⟨hrN, hrs⟩, hrc⟩ :=
      (((tendsto_nearby a v).eventually hN).and hside |>.and hcol).exists
    exact ⟨_, hrN, hrs, hrc⟩
  positive a b hab N hN := by
    set e := K.movingFamily hψ with he
    obtain ⟨hb, hlt⟩ := h.mem_sheetsAbove.1
      (show b ∈ e.sheetsAbove s (e.toFun s a) by simp [hab])
    have ha : e.IsImmersedAt s a := by
      by_contra hb'
      exact hlt.ne' (congrArg (e.level s) (h.branch_alone a b hb' hb))
    obtain ⟨v, h1, -⟩ := exists_inner_shadowDeriv_eq K hψ ha (h.det₃_double_ne_zero
      (fun hab => hlt.ne (congrArg (e.level s) hab)) hb) 1 0
    rw [normal_movingFamily] at h1
    obtain ⟨r, ⟨hrN, hrs⟩, hrc⟩ := (((tendsto_nearby a v).eventually hN).and
      (eventually_sideAt_nearby K hψ (h.isImmersedAt_of_mem (a := a)
        (show b ∈ e.sheetsAbove s (e.toFun s a) by simp [hab])) hb (v := v)
          (by rw [h1]; norm_num)) |>.and
        (C.colour_positive a b ((overPoints_eq_singleton_iff K hψ h).2 hab) v
          (by rw [h1]; norm_num))).exists
    rw [h1, one_mul] at hrs
    exact ⟨_, hrN, hrs, hrc⟩

/-- A germ colouring colours the diagram. -/
def Colouring.ofGerm (h : (K.movingFamily hψ).IsRegularAt s) (c : M → X)
    (hc : (K.movingFamily hψ).IsGermColouring s c) : (K.moved (ψ s)).Colouring X where
  colour := c
  colour_sheet a ha b hb := by
    have hsub := connectedComponentIn_subset (K.moved (ψ s)).underPointsᶜ a
    refine (isPreconnected_connectedComponentIn.induction₂ (fun p q => c q = c p)
      (fun p hp => ?_) (fun x y z _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ _ => Eq.symm)
      (mem_connectedComponentIn ha) hb)
    refine ((hc p).filter_mono nhdsWithin_le_nhds).mono fun q hq => ?_
    rw [hq, Family.sheetFlip, show (K.movingFamily hψ).sheetsAbove s _ = [] from
      by_contra fun hne => hsub hp ((mem_underPoints_iff K hψ h).2 hne)]
    rfl
  colour_negative a _ v hv := by
    set e := K.movingFamily hψ
    have hside : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d ∈ {d | d ∈ e.sheetsAbove s (e.toFun s a)},
        e.positiveSide s d (e.shadow s (nearby a v r)) = false := by
      refine (List.finite_toSet _).eventually_all.2 fun d hd => ?_
      have hlt := hv d ((mem_overPoints_iff K hψ h).2 hd)
      refine (eventually_sideAt_nearby K hψ (h.isImmersedAt_of_mem hd)
        (h.mem_sheetsAbove.1 hd).1 (v := v) hlt.ne).mono fun r hr => ?_
      refine decide_eq_false fun hp : 0 < e.sideAt s d (e.shadow s (nearby a v r)) => ?_
      exact hr.not_ge (mul_nonpos_of_nonpos_of_nonneg hlt.le hp.le)
    filter_upwards [(tendsto_nearby a v).eventually (hc a), hside] with r hr hs
    rw [hr, Family.sheetFlip, Quandle.flipProduct_eq_one hs]
    rfl
  colour_positive a b hab v hv := by
    set e := K.movingFamily hψ
    have hl := (overPoints_eq_singleton_iff K hψ h).1 hab
    have hb : b ∈ e.sheetsAbove s (e.toFun s a) :=
      (mem_overPoints_iff K hψ h).1 (hab.symm ▸ mem_singleton b)
    filter_upwards [(tendsto_nearby a v).eventually (hc a), eventually_sideAt_nearby K hψ
      (h.isImmersedAt_of_mem hb) (h.mem_sheetsAbove.1 hb).1 (v := v) hv.ne'] with r hr hs
    rw [hr, Family.sheetFlip, hl]
    have : e.positiveSide s b (e.shadow s (nearby a v r)) = true :=
      decide_eq_true ((pos_iff_pos_of_mul_pos hs).1 hv)
    simp [Quandle.flipProduct, this]

/-- **The colourings of a generic diagram** are the germ colourings of the family. -/
def colouringEquivGerm (hgen : (K.moved (ψ s)).HasGenericProjection) :
    (K.moved (ψ s)).Colouring X ≃
      {c : M → X // (K.movingFamily hψ).IsGermColouring s c} where
  toFun C := ⟨C.colour, (obeysRules_colour K hψ (K.isRegularAt_movingFamily hψ hgen) C
    ).isGermColouring (K.isRegularAt_movingFamily hψ hgen) (K.finite_branch hψ hgen)⟩
  invFun c := Colouring.ofGerm K hψ (K.isRegularAt_movingFamily hψ hgen) c.1 c.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The triple points of a generic diagram** are those of the family. -/
def triplePointEquiv (hgen : (K.moved (ψ s)).HasGenericProjection) :
    (K.moved (ψ s)).TriplePoint ≃ (K.movingFamily hψ).triples s where
  toFun τ := ⟨![τ.bottom, τ.middle, τ.top], by
    obtain ⟨h1, h2⟩ := τ.middle_mem
    obtain ⟨h3, h4⟩ := τ.top_mem
    refine ⟨⟨Function.Injective.of_comp (f := (K.movingFamily hψ).level s)
      (StrictMono.injective (Fin.strictMono_iff_lt_succ.2 fun i => ?_)), fun i j => ?_⟩, h2, h4⟩
    · fin_cases i
      exacts [h2, h4]
    · have : ∀ i, (K.moved (ψ s)).shadow (![τ.bottom, τ.middle, τ.top] i) =
          (K.moved (ψ s)).shadow τ.bottom := fun i => by
        fin_cases i
        exacts [rfl, h1, h3.trans h1]
      exact (this i).trans (this j).symm⟩
  invFun p :=
    { bottom := p.1 0
      middle := p.1 1
      top := p.1 2
      middle_mem := ⟨p.2.1.2 1 0, p.2.2.1⟩
      top_mem := ⟨p.2.1.2 2 1, p.2.2.2⟩
      eq_or := fun d hd => by
        by_contra hne
        simp only [not_or] at hne
        refine (hgen _).no_quadruple (Fin.cons d p.1) (Fin.cons_injective_iff.2 ⟨?_, p.2.1.1⟩)
          (Fin.cases hd fun i => p.2.1.2 i 0)
        rintro ⟨i, hi⟩
        fin_cases i <;> simp_all }
  left_inv τ := by ext <;> rfl
  right_inv p := Subtype.ext (funext fun i => by fin_cases i <;> rfl)

/-- **The state sum of a generic diagram** is that of the family. -/
theorem stateSum_movingFamily [Nonempty X] {G : Type*} [CommGroup G] (θ : X → X → X → G)
    (hgen : (K.moved (ψ s)).HasGenericProjection) {R : ℝ}
    (hR : ∀ a, (K.movingFamily hψ).level s a ≤ R) :
    (K.movingFamily hψ).stateSum θ s R = (K.moved (ψ s)).stateSum θ := by
  have h := K.isRegularAt_movingFamily hψ hgen
  let E := (h.colouringEquivGerm (K.movingAmbient hψ) hR (K.finite_branch hψ hgen) (X := X)).trans
    (colouringEquivGerm K hψ hgen).symm
  refine finsum_eq_of_bijective E E.bijective fun C => ?_
  rw [MonoidAlgebra.of_apply]
  congr 1
  rw [← finprod_set_coe_eq_finprod_mem]
  exact (finprod_eq_of_bijective _ (triplePointEquiv K hψ hgen).bijective fun τ => by
    simp only [Family.tripleWeight, Family.tripleSign, Colouring.weight, TriplePoint.sign,
      normal_movingFamily]
    rfl).symm

include K hψ in
/-- A generic time has a diagram with finitely many colourings and triple points. -/
theorem finite_colouring_triplePoint_moved [Finite X]
    (hgen : (K.moved (ψ s)).HasGenericProjection) :
    Finite ((K.moved (ψ s)).Colouring X) ∧ Finite (K.moved (ψ s)).TriplePoint := by
  have h := K.isRegularAt_movingFamily hψ hgen
  refine ⟨?_, ?_⟩
  · cases isEmpty_or_nonempty X
    · exact Finite.of_injective Colouring.colour fun _ _ => Colouring.ext
    obtain ⟨R, hR⟩ := (K.movingFamily hψ).exists_isBelow (isCompact_singleton (x := s))
    have := h.finite_colouring (K.movingAmbient hψ) (hR s rfl) (K.finite_branch hψ hgen) (X := X)
    exact Finite.of_equiv _ ((h.colouringEquivGerm (K.movingAmbient hψ) (hR s rfl)
      (K.finite_branch hψ hgen) (X := X)).trans (colouringEquivGerm K hψ hgen).symm)
  · have := h.finite_triples.to_subtype
    exact Finite.of_equiv _ (triplePointEquiv K hψ hgen).symm

/-- **A generic diagram has finitely many colourings and triple points.** -/
theorem finite_colouring_triplePoint [Finite X] (L : SurfaceKnot M)
    (hgen : L.HasGenericProjection) : Finite (L.Colouring X) ∧ Finite L.TriplePoint :=
  L.finite_colouring_triplePoint_moved (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) (s := 0)
    contDiff_snd hgen

end SurfaceKnot
