/-
Generic projections of a moving surface-knot are regular times of its family.
-/
import Canon.Lemmas.SurfaceKnot.OfKnot
import Canon.Lemmas.SurfaceKnot.SheetSide
import Canon.Lemmas.SurfaceKnot.Isolated
import Canon.Lemmas.SurfaceKnot.Perturb.Generic

/-!
# Generic projections as regular times

A time at which a moving surface-knot has a generic projection is a regular time of its family.
There the branch points, being Whitney umbrellas, are finite in number, and so are the triple
points of a regular time on a compact surface.

## Main results

* `SurfaceKnot.isRegularAt_movingFamily`: regularity.
* `SurfaceKnot.finite_branch`: finitely many branch points.
* `SurfaceKnot.Family.IsRegularAt.finite_triples`: finitely many triple points.
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter

namespace SurfaceKnot

/-- Three rows are independent exactly when the determinant is not zero. -/
theorem det₃_ne_zero_iff_linearIndependent (a b c : E3) :
    det₃ a b c ≠ 0 ↔ LinearIndependent ℝ ![a, b, c] := by
  set L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap with hL
  rw [← L.linearIndependent_iff (LinearEquiv.ker _), det₃, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  congr! 1
  funext i
  fin_cases i <;> rfl

/-- Two vectors of three-space are independent exactly when their cross product is not zero. -/
theorem cross₃_ne_zero_iff_linearIndependent (a b : E3) :
    cross₃ a b ≠ 0 ↔ LinearIndependent ℝ ![a, b] := by
  set L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap with hL
  rw [← L.linearIndependent_iff (LinearEquiv.ker _), cross₃, ne_eq,
    ContinuousLinearEquiv.map_eq_zero_iff, ← ne_eq, crossProduct_ne_zero_iff_linearIndependent]
  congr! 1
  funext i
  fin_cases i <;> rfl

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ}

/-- A point at which the projection has rank one and the second derivatives along a vector of the
kernel and along it and a second vector leave the image, independently, is an isolated singular
point. -/
theorem eventually_isImmersedAt_of_umbrella {b : M} {v w : E2} (hv : e.shadowDeriv t b v = 0)
    (hli : LinearIndependent ℝ ![e.shadowDeriv t b w,
      fderiv ℝ (fderiv ℝ (e.shadow t ∘ (A.chart b).symm)) (A.chart b b) v v,
      fderiv ℝ (fderiv ℝ (e.shadow t ∘ (A.chart b).symm)) (A.chart b b) v w]) :
    ∀ᶠ b' in 𝓝[≠] b, e.IsImmersedAt t b' := by
  set g := e.shadow t ∘ (A.chart b).symm with hg
  set x₀ := A.chart b b with hx₀
  have hx : x₀ ∈ (A.chart b).target := (A.chart b).map_source (A.mem_source b)
  have hcd : ContDiffAt ℝ 2 g x₀ := by
    have h := (e.contDiffAt_chartShadow (a := b) (p := (t, x₀)) hx).comp x₀
      (f := fun x => (t, x)) (contDiffAt_const.prodMk contDiffAt_id)
    exact h.of_le (WithTop.coe_le_coe.2 le_top)
  set G := fderiv ℝ g with hG
  set H := fderiv ℝ G x₀ with hH
  rw [show e.shadowDeriv t b = G x₀ from rfl] at hv hli
  have hsym : ∀ u u', H u u' = H u' u := hcd.isSymmSndFDerivAt (by simp)
  have hHd : HasFDerivAt G H x₀ :=
    ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hDw : G x₀ w ≠ 0 := hli.ne_zero 0
  -- the two vectors form a basis of the plane
  have hvw : LinearIndependent ℝ ![v, w] := by
    rw [LinearIndependent.pair_iff]
    intro p q hpq
    have h1 := congrArg (G x₀) hpq
    simp only [map_add, map_smul, hv, smul_zero, zero_add, map_zero] at h1
    have hq : q = 0 := (smul_eq_zero.1 h1).resolve_right hDw
    subst hq
    have hv0 : v ≠ 0 := fun h0 => hli.ne_zero 1 (by simp [h0])
    simp only [zero_smul, add_zero] at hpq
    exact ⟨(smul_eq_zero.1 hpq).resolve_right hv0, rfl⟩
  -- the equation of dependence of the two images has an injective differential
  set F : E2 × ℝ → E3 := fun q => G q.1 v - q.2 • G q.1 w with hF
  have hFd : HasFDerivAt F (((H.flip v).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) -
      (ContinuousLinearMap.snd ℝ E2 ℝ).smulRight (G x₀ w)) (x₀, 0) := by
    have hv' : HasFDerivAt (fun q : E2 × ℝ => G q.1 v)
        ((H.flip v).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) (x₀, 0) :=
      HasFDerivAt.comp (g := fun x => G x v) (f := Prod.fst) (x₀, (0 : ℝ))
        (show HasFDerivAt (fun x => G x v) (H.flip v) x₀ from
          (hHd.clm_apply (hasFDerivAt_const v x₀)).congr_fderiv (by ext; simp)) hasFDerivAt_fst
    have hw' : HasFDerivAt (fun q : E2 × ℝ => G q.1 w)
        ((H.flip w).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) (x₀, 0) :=
      HasFDerivAt.comp (g := fun x => G x w) (f := Prod.fst) (x₀, (0 : ℝ))
        (show HasFDerivAt (fun x => G x w) (H.flip w) x₀ from
          (hHd.clm_apply (hasFDerivAt_const w x₀)).congr_fderiv (by ext; simp)) hasFDerivAt_fst
    refine (hv'.sub (hasFDerivAt_snd.smul hw')).congr_fderiv ?_
    ext <;> simp
  obtain ⟨C, -, hC⟩ : ∃ C > (0 : NNReal), AntilipschitzWith C
      (((H.flip v).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) -
        (ContinuousLinearMap.snd ℝ E2 ℝ).smulRight (G x₀ w)) := by
    refine (LinearMap.injective_iff_antilipschitz
      (ContinuousLinearMap.toLinearMap _)).1 ((injective_iff_map_eq_zero _).2 fun q hq => ?_)
    rw [ContinuousLinearMap.coe_coe] at hq
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.flip_apply] at hq
    set B := basisOfLinearIndependentOfCardEqFinrank hvw (by simp) with hB
    have hrep : q.1 = B.repr q.1 0 • v + B.repr q.1 1 • w := by
      conv_lhs => rw [← B.sum_repr q.1]
      simp [hB, Fin.sum_univ_two]
    rw [hrep, map_add, map_smul, map_smul] at hq
    simp only [add_apply, smul_apply, hsym w v] at hq
    have h0 := Fintype.linearIndependent_iff.1 hli ![-q.2, B.repr q.1 0, B.repr q.1 1] (by
      rw [Fin.sum_univ_three, ← hq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      module)
    have e0 := h0 0; have e1 := h0 1; have e2 := h0 2
    simp at e0 e1 e2
    rw [Prod.ext_iff, hrep, e0, e1, e2]
    simp
  have hne : ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), q.1 ≠ x₀ → F q ≠ 0 := by
    have h := (hFd.eventually_ne ⟨C, hC⟩ : ∀ᶠ q in 𝓝[≠] (x₀, (0 : ℝ)), F q ≠ 0)
    rw [eventually_nhdsWithin_iff] at h
    exact h.mono fun q hq hqx => hq fun h0 => hqx (congrArg Prod.fst h0)
  -- dependence near the point forces a small coefficient
  have hcont : ∀ u, ContinuousAt (fun x => G x u) x₀ := fun u =>
    hHd.continuousAt.clm_apply continuousAt_const
  have hlam : Tendsto (fun x => ⟪G x w, G x v⟫ / ⟪G x w, G x w⟫) (𝓝 x₀) (𝓝 0) := by
    have h := ((hcont w).inner (hcont v)).div ((hcont w).inner (hcont w))
      ((inner_self_ne_zero (𝕜 := ℝ)).2 hDw)
    rw [show (0 : ℝ) = ⟪G x₀ w, G x₀ v⟫ / ⟪G x₀ w, G x₀ w⟫ by
      simp [show G x₀ v = 0 from hv]]
    exact h
  have hmove : Tendsto (fun x => (x, ⟪G x w, G x v⟫ / ⟪G x w, G x w⟫)) (𝓝 x₀) (𝓝 (x₀, 0)) :=
    tendsto_id.prodMk_nhds hlam
  have hev : ∀ᶠ x in 𝓝 x₀, x ≠ x₀ → Function.Injective (G x) := by
    filter_upwards [hmove.eventually hne, (hcont w).eventually_ne hDw] with x hx hxw hxne
    have hind : LinearIndependent ℝ ![G x v, G x w] := by
      rw [LinearIndependent.pair_iff' (fun h0 => ?_)]
      · intro c hc
        rcases eq_or_ne c 0 with rfl | hc0
        · exact hxw (by rw [← hc, zero_smul])
        · have e1 : G x v = c⁻¹ • G x w := by rw [← hc, inv_smul_smul₀ hc0]
          refine hx hxne ?_
          simp only [hF]
          rw [e1, real_inner_smul_right, mul_div_assoc, div_self (inner_self_ne_zero.2 hxw), mul_one,
            sub_self]
      · refine hx hxne ?_
        simp [hF, h0]
    intro u₁ u₂ hu
    have hu' : G x (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
    set B := basisOfLinearIndependentOfCardEqFinrank hvw (by simp) with hB
    have hrep : u₁ - u₂ = B.repr (u₁ - u₂) 0 • v + B.repr (u₁ - u₂) 1 • w := by
      conv_lhs => rw [← B.sum_repr (u₁ - u₂)]
      simp [hB, Fin.sum_univ_two]
    rw [hrep, map_add, map_smul, map_smul] at hu'
    obtain ⟨e0, e1⟩ := LinearIndependent.pair_iff.1 hind _ _ hu'
    rw [← sub_eq_zero, hrep, e0, e1, zero_smul, zero_smul, add_zero]
  have hc := ((A.chart b).continuousAt (A.mem_source b)).eventually hev
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hc, (A.chart b).open_source.mem_nhds (A.mem_source b)] with b' hb' hsrc hne'
  obtain ⟨T, hT, hD⟩ := e.exists_shadowDeriv_eq_comp (a := b) hsrc t
  rw [IsImmersedAt, hD, ← e.fderiv_chartShadow_snd ((A.chart b).map_source hsrc),
    ContinuousLinearMap.coe_comp]
  refine (hb' fun h => hne' ((A.chart b).injOn hsrc (A.mem_source b) h)).comp ?_
  exact LinearMap.ker_eq_bot.1 (by
    by_contra hker
    exact hT.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker))

/-- At a regular time a compact surface has finitely many triple points. -/
theorem IsRegularAt.finite_triples [CompactSpace M] (h : e.IsRegularAt t) :
    (e.triples t).Finite := by
  have hloc : ∀ z : Fin 3 → M, ∀ᶠ p in 𝓝 z, p ∈ e.triples t → p = z := by
    intro z
    by_cases hz : z ∈ e.triples t
    · exact h.isGenericAt.eventually_triples_eq hz
    have hsh : ∀ i, ContinuousAt (fun p : Fin 3 → M => e.shadow t (p i)) z := fun i =>
      ((e.continuous_shadow.comp (continuous_const.prodMk (continuous_apply i)))).continuousAt
    have hlev : ∀ i, ContinuousAt (fun p : Fin 3 → M => e.level t (p i)) z := fun i =>
      ((e.continuous_level.comp (continuous_const.prodMk (continuous_apply i)))).continuousAt
    by_cases heq : ∀ i j, e.shadow t (z i) = e.shadow t (z j)
    · by_cases hinj : Function.Injective z
      · -- in the wrong order
        rcases not_and_or.1 (fun hh => hz ⟨⟨hinj, heq⟩, hh⟩) with ho | ho
        · have : e.level t (z 1) < e.level t (z 0) :=
            lt_of_le_of_ne (not_lt.1 ho) (e.level_ne (hinj.ne (by decide)) (heq 1 0))
          exact ((hlev 1).eventually_lt (hlev 0) this).mono fun p hp hpt =>
            absurd hp hpt.2.1.not_gt
        · have : e.level t (z 2) < e.level t (z 1) :=
            lt_of_le_of_ne (not_lt.1 ho) (e.level_ne (hinj.ne (by decide)) (heq 2 1))
          exact ((hlev 2).eventually_lt (hlev 1) this).mono fun p hp hpt =>
            absurd hp hpt.2.2.not_gt
      · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hinj
        by_cases hd : e.IsImmersedAt t (z i)
        · obtain ⟨N, hN, huniq⟩ := e.eventually_eq_of_shadow_eq hd
          have hN' : ∀ᶠ d in 𝓝 (z i), (t, d) ∈ N :=
            (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hN
          filter_upwards [(continuous_apply i).continuousAt.eventually hN',
            ((continuous_apply j).tendsto' z (z i) hij.symm).eventually hN'] with p hpi hpj hpt
          exact absurd (huniq t _ _ hpi hpj (hpt.1.2 i j)) (hpt.1.1.ne hne)
        · have hall : z = fun _ => z i := funext fun k => h.branch_alone _ _ hd (heq k i)
          have hev := h.branch.eventually_not_isMultiple hd
          rw [← hall] at hev
          exact ((continuous_const.prodMk continuous_id).continuousAt.eventually hev).mono
            fun p hp hpt => absurd hpt.1 hp
    · push Not at heq
      obtain ⟨i, j, hij⟩ := heq
      exact (((hsh i).prodMk (hsh j)).eventually
        (isClosed_diagonal.isOpen_compl.eventually_mem hij)).mono
          fun p hp hpt => absurd (hpt.1.2 i j) hp
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover _ fun z _ => hloc z
  refine s.finite_toSet.subset fun p hp => ?_
  obtain ⟨z, hzs, hpz⟩ : ∃ z ∈ s, p ∈ e.triples t → p = z := by
    simpa using hs.2 (mem_univ p)
  exact hpz hp ▸ hzs

end Family

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
  [CompactSpace M] [T2Space M] (K : SurfaceKnot M)
  {ψ : ℝ → E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4} (hψ : ContDiff ℝ ∞ fun p : ℝ × E4 => ψ p.1 p.2) {s : ℝ}

/-- The second differential in positive coordinates. -/
theorem shadowHessian_movingFamily (a : M) (u u' : E2) :
    fderiv ℝ (fderiv ℝ ((K.movingFamily hψ).shadow s ∘ ((atlas K.orientation).chart a).symm))
      ((atlas K.orientation).chart a a) u u' =
      (K.moved (ψ s)).shadowHessian a ((chartFlip K.orientation a).symm u)
        ((chartFlip K.orientation a).symm u') := by
  rw [shadow_movingFamily, comp_atlas_chart_symm]
  set σ := (chartFlip K.orientation a).symm with hσ
  set f := (K.moved (ψ s)).localShadow a with hf
  show fderiv ℝ (fderiv ℝ (f ∘ σ)) _ u u' = _
  have h1 : fderiv ℝ (f ∘ σ) =
      (ContinuousLinearEquiv.arrowCongr σ.symm (ContinuousLinearEquiv.refl ℝ E3)) ∘
        (fderiv ℝ f ∘ σ) := by
    funext x
    rw [ContinuousLinearEquiv.comp_right_fderiv]
    ext w
    simp
  rw [h1, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    hσ, chartFlip_symm_chart_self]
  simp [SurfaceKnot.shadowHessian, hf]

/-- At a singular point of a generic projection the family has a Whitney umbrella. -/
theorem exists_umbrella_movingFamily (hgen : (K.moved (ψ s)).HasGenericProjection) {b : M}
    (hb : ¬ (K.movingFamily hψ).IsImmersedAt s b) :
    ∃ v w, (K.movingFamily hψ).shadowDeriv s b v = 0 ∧
      LinearIndependent ℝ ![(K.movingFamily hψ).shadowDeriv s b w,
        fderiv ℝ (fderiv ℝ ((K.movingFamily hψ).shadow s ∘ ((atlas K.orientation).chart b).symm))
          ((atlas K.orientation).chart b b) v v,
        fderiv ℝ (fderiv ℝ ((K.movingFamily hψ).shadow s ∘ ((atlas K.orientation).chart b).symm))
          ((atlas K.orientation).chart b b) v w] := by
  rw [isImmersedAt_movingFamily] at hb
  obtain ⟨v, w, hv, hli⟩ := ((hgen _).immersed_or_umbrella b rfl).resolve_left hb
  refine ⟨chartFlip K.orientation b v, chartFlip K.orientation b w, ?_, ?_⟩
  · simp [shadowDeriv_movingFamily, hv]
  · simpa [shadowDeriv_movingFamily, shadowHessian_movingFamily] using hli

/-- **A time with a generic projection is regular.** -/
theorem isRegularAt_movingFamily (hgen : (K.moved (ψ s)).HasGenericProjection) :
    (K.movingFamily hψ).IsRegularAt s where
  branch b hb := by
    obtain ⟨v, w, hv, hli⟩ := K.exists_umbrella_movingFamily hψ hgen hb
    set e := K.movingFamily hψ
    refine ⟨fun h0 => hli.ne_zero 0 (by simp [h0]), fun u hu hDu z hz => ?_⟩
    rw [Family.shadowSecond_eq] at hz
    have hvw : LinearIndependent ℝ ![v, w] := by
      rw [LinearIndependent.pair_iff]
      intro p q hpq
      have h1 := congrArg (e.shadowDeriv s b) hpq
      simp only [map_add, map_smul, hv, smul_zero, zero_add, map_zero] at h1
      have hq : q = 0 := (smul_eq_zero.1 h1).resolve_right (hli.ne_zero 0)
      subst hq
      have hv0 : v ≠ 0 := fun h0 => hli.ne_zero 1 (by simp [h0])
      simp only [zero_smul, add_zero] at hpq
      exact ⟨(smul_eq_zero.1 hpq).resolve_right hv0, rfl⟩
    set B := basisOfLinearIndependentOfCardEqFinrank hvw (by simp) with hB
    have hrep : ∀ x : E2, x = B.repr x 0 • v + B.repr x 1 • w := fun x => by
      conv_lhs => rw [← B.sum_repr x]
      simp [hB, Fin.sum_univ_two]
    have hD : ∀ x, e.shadowDeriv s b x = B.repr x 1 • e.shadowDeriv s b w := fun x => by
      conv_lhs => rw [hrep x]
      simp [hv]
    have hu1 : B.repr u 1 = 0 :=
      (smul_eq_zero.1 ((hD u).symm.trans hDu)).resolve_right (hli.ne_zero 0)
    have huv : u = B.repr u 0 • v := by simpa [hu1] using hrep u
    rw [hD z, huv] at hz
    simp only [map_smul, smul_apply, smul_smul] at hz
    have h0 := Fintype.linearIndependent_iff.1 hli
      ![B.repr z 1, -(B.repr u 0 * B.repr u 0), 0] (by
        rw [Fin.sum_univ_three]
        simp [hz]) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero, mul_self_eq_zero] at h0
    exact hu (by rw [huv, h0, zero_smul])
  branch_alone a b ha hb := (hgen _).branch_alone a b rfl hb fun h =>
    ha ((K.isImmersedAt_movingFamily hψ s a).2 h)
  double p hp := by
    rw [cross₃_ne_zero_iff_linearIndependent, normal_movingFamily, normal_movingFamily]
    exact (hgen _).double _ _ (hp.1.ne (by decide)) rfl (hp.2 1 0)
  triple p hp := by
    rw [det₃_ne_zero_iff_linearIndependent, normal_movingFamily, normal_movingFamily,
      normal_movingFamily]
    exact (hgen _).triple _ _ _ (hp.1.ne (by decide)) (hp.1.ne (by decide)) (hp.1.ne (by decide))
      rfl (hp.2 1 0) (hp.2 2 0)
  no_quadruple p hp := (hgen ((K.moved (ψ s)).shadow (p 0))).no_quadruple p hp.1 fun i => hp.2 i 0

/-- **A generic projection has finitely many branch points.** -/
theorem finite_branch (hgen : (K.moved (ψ s)).HasGenericProjection) :
    {b | ¬ (K.movingFamily hψ).IsImmersedAt s b}.Finite := by
  set e := K.movingFamily hψ with he
  have hloc : ∀ a : M, ∀ᶠ b in 𝓝 a, ¬ e.IsImmersedAt s b → b = a := fun a => by
    by_cases ha : e.IsImmersedAt s a
    · exact (Family.eventually_isImmersedAt ha).mono fun b hb hb' => absurd hb hb'
    · obtain ⟨v, w, hv, hli⟩ := K.exists_umbrella_movingFamily hψ hgen ha
      have h := eventually_nhdsWithin_iff.1
        (Family.eventually_isImmersedAt_of_umbrella hv hli)
      exact h.mono fun b hb hb' => by_contra fun hne => hb' (hb hne)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun z _ => hloc z
  refine t.finite_toSet.subset fun p hp => ?_
  obtain ⟨z, hzs, hpz⟩ : ∃ z ∈ t, ¬ e.IsImmersedAt s p → p = z := by
    simpa using ht.2 (mem_univ p)
  exact hpz hp ▸ hzs

end SurfaceKnot
