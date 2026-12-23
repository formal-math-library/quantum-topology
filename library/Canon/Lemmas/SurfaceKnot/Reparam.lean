/-
Reparametrising a family of surfaces by a diffeomorphism of the surfaces.
-/
import Canon.Lemmas.SurfaceKnot.ColourGerm
import Canon.Lemmas.SurfaceKnot.Isolated
import Canon.Lemmas.SurfaceKnot.TripleLine
import Canon.Lemmas.GenericProjection.Jet

/-!
# Reparametrisation

Two families of surfaces over different atlases that differ by a homeomorphism of the surfaces,
which in charts is smooth and keeps the orientation, have the same sheets with the same normals up
to positive factors.  Hence they are regular at the same times and their state sums agree.

## Main definitions

* `SurfaceKnot.Family.IsReparam`: two families differ by such a homeomorphism.

## Main results

* `SurfaceKnot.Family.IsReparam.isRegularAt_iff`: the same regular times.
* `SurfaceKnot.Family.IsReparam.stateSum_eq`: the same state sums.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology

namespace SurfaceKnot

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : Atlas M} {B : Atlas N}

namespace Family

/-- The second family is the first one seen through the homeomorphism `g`, which in the charts
around corresponding points is smooth with positive Jacobian determinant. -/
structure IsReparam (e : Family A) (e' : Family B) (g : M ≃ₜ N) : Prop where
  /-- Corresponding points have one image. -/
  toFun_eq : ∀ s a, e'.toFun s (g a) = e.toFun s a
  /-- The change of charts. -/
  change : ∀ a, ∃ φ : E2 → E2, ContDiffAt ℝ ∞ φ (A.chart a a) ∧
    φ (A.chart a a) = B.chart (g a) (g a) ∧ 0 < (fderiv ℝ φ (A.chart a a)).det ∧
    ∀ᶠ x in 𝓝 (A.chart a a), g ((A.chart a).symm x) = (B.chart (g a)).symm (φ x)

namespace IsReparam

variable {e : Family A} {e' : Family B} {g : M ≃ₜ N} (h : IsReparam e e' g) {t : ℝ}

include h

theorem shadow_eq (s : ℝ) (a : M) : e'.shadow s (g a) = e.shadow s a := by
  simp [shadow, h.toFun_eq]

theorem level_eq (s : ℝ) (a : M) : e'.level s (g a) = e.level s a := by
  simp [level, h.toFun_eq]

theorem surface_eq (s : ℝ) : e'.surface s = e.surface s := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨g.symm a, by rw [← h.toFun_eq, g.apply_symm_apply]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨g a, h.toFun_eq s a⟩

/-- The differential and the second derivative along a vector, in corresponding charts. -/
theorem exists_jet_eq (t : ℝ) (a : M) : ∃ T : E2 →L[ℝ] E2, 0 < T.det ∧
    e.shadowDeriv t a = (e'.shadowDeriv t (g a)).comp T ∧
    ∀ w, ∃ u, e.shadowSecond t a w =
      e'.shadowSecond t (g a) (T w) + e'.shadowDeriv t (g a) u := by
  obtain ⟨φ, hφ, hφ₀, hdet, hev⟩ := h.change a
  set x₀ := A.chart a a
  set F : E2 → E3 := e'.shadow t ∘ (B.chart (g a)).symm with hF
  have htgt : φ x₀ ∈ (B.chart (g a)).target :=
    hφ₀ ▸ (B.chart (g a)).map_source (B.mem_source _)
  have hF2 : ∀ {x}, x ∈ (B.chart (g a)).target → ContDiffAt ℝ 2 F x := fun {x} hx =>
    (contDiffAt_shadow_chart t (g a) hx).of_le (WithTop.coe_le_coe.2 le_top)
  have hφ2 : ContDiffAt ℝ 2 φ x₀ := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨φ1, φ2⟩ := GenericProjection.eventually_differentiableAt hφ2
  obtain ⟨-, hF'⟩ := GenericProjection.eventually_differentiableAt (hF2 htgt)
  have heq : e.shadow t ∘ (A.chart a).symm =ᶠ[𝓝 x₀] F ∘ φ := by
    filter_upwards [hev] with x hx
    simp [F, ← hx, h.shadow_eq]
  have hd : fderiv ℝ (e.shadow t ∘ (A.chart a).symm) =ᶠ[𝓝 x₀] fun x =>
      (fderiv ℝ F (φ x)).comp (fderiv ℝ φ x) := by
    have h1 : ∀ᶠ x in 𝓝 x₀, φ x ∈ (B.chart (g a)).target :=
      hφ.continuousAt.eventually ((B.chart (g a)).open_target.mem_nhds htgt)
    filter_upwards [heq.fderiv (𝕜 := ℝ), h1, φ1] with x hx hx1 hx2
    rw [hx]
    exact fderiv_comp x ((hF2 hx1).differentiableAt (by norm_num)) hx2
  refine ⟨fderiv ℝ φ x₀, hdet, ?_, fun w => ⟨fderiv ℝ (fderiv ℝ φ) x₀ w w, ?_⟩⟩
  · rw [shadowDeriv, hd.eq_of_nhds, shadowDeriv, hφ₀]
  · have hl : HasFDerivAt (fun x => fderiv ℝ F (φ x))
        ((fderiv ℝ (fderiv ℝ F) (φ x₀)).comp (fderiv ℝ φ x₀)) x₀ :=
      hF'.hasFDerivAt.comp x₀ φ1.self_of_nhds.hasFDerivAt
    rw [shadowSecond_eq, shadowSecond_eq, hd.fderiv_eq,
      fderiv_clm_comp hl.differentiableAt φ2, hl.fderiv, shadowDeriv, ← hφ₀]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
    exact add_comm _ _

/-- The normals differ by positive factors. -/
theorem exists_normal_eq_smul (t : ℝ) (a : M) :
    ∃ c : ℝ, 0 < c ∧ e.normal t a = c • e'.normal t (g a) := by
  obtain ⟨T, hT, hD, -⟩ := h.exists_jet_eq t a
  refine ⟨T.det, hT, ?_⟩
  have hkey : ∀ w : E2, e'.shadowDeriv t (g a) w =
      w 0 • e'.shadowDeriv t (g a) (EuclideanSpace.single 0 1) +
        w 1 • e'.shadowDeriv t (g a) (EuclideanSpace.single 1 1) := fun w => by
    conv_lhs => rw [E2.eq_sum_single w]
    rw [map_add, map_smul, map_smul]
  rw [normal, normal, shadowTangent_eq, shadowTangent_eq, shadowTangent_eq, shadowTangent_eq, hD]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hkey (T _), hkey (T _), cross₃_combination, E2.det_eq]

/-- The projections are immersions at corresponding points. -/
theorem isImmersedAt_iff (t : ℝ) (a : M) : e.IsImmersedAt t a ↔ e'.IsImmersedAt t (g a) := by
  obtain ⟨c, hc, hn⟩ := h.exists_normal_eq_smul t a
  rw [Family.isImmersedAt_iff, Family.isImmersedAt_iff, hn, ne_eq, smul_eq_zero]
  simp [hc.ne']

/-- Multiple points correspond. -/
theorem isMultiple_iff (t : ℝ) {n : ℕ} (p : Fin n → M) :
    e'.IsMultiple t (g ∘ p) ↔ e.IsMultiple t p := by
  simp [IsMultiple, g.injective.of_comp_iff, h.shadow_eq]

/-- Branch points are nondegenerate in both or in neither. -/
theorem hasNondegenerateBranches_iff (t : ℝ) :
    e'.HasNondegenerateBranches t ↔ e.HasNondegenerateBranches t := by
  unfold HasNondegenerateBranches
  rw [g.surjective.forall]
  refine forall_congr' fun a => imp_congr (not_congr (h.isImmersedAt_iff t a).symm) ?_
  obtain ⟨T, hT, hD, hS⟩ := h.exists_jet_eq t a
  have hbij : Function.Bijective T := by
    have hinj : Function.Injective T.toLinearMap := LinearMap.ker_eq_bot.1 (by
      by_contra hker
      exact hT.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker))
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine and_congr ⟨fun h0 h1 => h0 ?_, fun h0 h1 => h0 (by rw [hD, h1]; simp)⟩
    ⟨fun hsec v hv hv0 z hz => ?_, fun hsec v hv hv0 z hz => ?_⟩
  · ext1 w
    obtain ⟨w', rfl⟩ := hbij.2 w
    rw [hD] at h1
    simpa using DFunLike.congr_fun h1 w'
  · obtain ⟨u, hu⟩ := hS v
    rw [hD, ContinuousLinearMap.comp_apply] at hv0
    rw [hu, hD, ContinuousLinearMap.comp_apply] at hz
    exact hsec _ (fun h0 => hv (hbij.1 (h0.trans (map_zero T).symm))) hv0 (T z - u)
      (by rw [map_sub, hz, add_sub_cancel_right])
  · obtain ⟨v', rfl⟩ := hbij.2 v
    obtain ⟨u, hu⟩ := hS v'
    obtain ⟨z', hz'⟩ := hbij.2 (z + u)
    refine hsec v' (fun h0 => hv (by rw [h0, map_zero])) (by rw [hD]; exact hv0) z' ?_
    rw [hu, hD, ContinuousLinearMap.comp_apply, hz', map_add, hz]

/-- The two families are regular at the same times. -/
theorem isRegularAt_iff (t : ℝ) : e'.IsRegularAt t ↔ e.IsRegularAt t := by
  have hbr := h.hasNondegenerateBranches_iff t
  have hcross : ∀ a b : M, cross₃ (e.normal t a) (e.normal t b) ≠ 0 ↔
      cross₃ (e'.normal t (g a)) (e'.normal t (g b)) ≠ 0 := fun a b => by
    obtain ⟨c, hc, ha⟩ := h.exists_normal_eq_smul t a
    obtain ⟨c', hc', hb⟩ := h.exists_normal_eq_smul t b
    have : cross₃ (c • e'.normal t (g a)) (c' • e'.normal t (g b)) =
        (c * c') • cross₃ (e'.normal t (g a)) (e'.normal t (g b)) := by
      simpa using cross₃_combination (e'.normal t (g a)) (e'.normal t (g b)) c 0 0 c'
    rw [ha, hb, this, ne_eq, smul_eq_zero]
    simp [hc.ne', hc'.ne']
  have hdet : ∀ a b d : M, det₃ (e.normal t a) (e.normal t b) (e.normal t d) ≠ 0 ↔
      det₃ (e'.normal t (g a)) (e'.normal t (g b)) (e'.normal t (g d)) ≠ 0 := fun a b d => by
    obtain ⟨c, hc, ha⟩ := h.exists_normal_eq_smul t a
    obtain ⟨c', hc', hb⟩ := h.exists_normal_eq_smul t b
    obtain ⟨c'', hc'', hd⟩ := h.exists_normal_eq_smul t d
    rw [ha, hb, hd, det₃_smul, mul_ne_zero_iff]
    simp [hc.ne', hc'.ne', hc''.ne']
  constructor
  · intro hr
    exact ⟨hbr.1 hr.branch, fun a b ha hb => g.injective (hr.branch_alone (g a) (g b)
        (fun h' => ha ((h.isImmersedAt_iff t a).2 h')) (by rw [h.shadow_eq, h.shadow_eq, hb])),
      fun p hp => (hcross (p 0) (p 1)).2 (hr.double (g ∘ p) ((h.isMultiple_iff t p).2 hp)),
      fun p hp => (hdet (p 0) (p 1) (p 2)).2 (hr.triple (g ∘ p) ((h.isMultiple_iff t p).2 hp)),
      fun p hp => hr.no_quadruple (g ∘ p) ((h.isMultiple_iff t p).2 hp)⟩
  · intro hr
    refine ⟨hbr.2 hr.branch, g.surjective.forall.2 fun a => g.surjective.forall.2 fun b => ?_,
      fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · intro ha hb
      rw [h.shadow_eq, h.shadow_eq] at hb
      rw [hr.branch_alone a b (fun h' => ha ((h.isImmersedAt_iff t a).1 h')) hb]
    all_goals
      obtain ⟨p, rfl⟩ : ∃ p', p = g ∘ p' :=
        ⟨g.symm ∘ p, funext fun i => (g.apply_symm_apply _).symm⟩
      have hp' := (h.isMultiple_iff t p).1 hp
    · exact (hcross (p 0) (p 1)).1 (hr.double p hp')
    · exact (hdet (p 0) (p 1) (p 2)).1 (hr.triple p hp')
    · exact hr.no_quadruple p hp'

variable [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]

omit [CompactSpace N] [T2Space N] in
/-- Sheets through corresponding points have the same positive sides. -/
theorem eventually_positiveSide_eq {a : M} (ha : e.IsImmersedAt t a) :
    ∀ᶠ x in 𝓝 (e.shadow t a), e.positiveSide t a x = e'.positiveSide t (g a) x := by
  have ha' := (h.isImmersedAt_iff t a).1 ha
  obtain ⟨c, hc, hn⟩ := h.exists_normal_eq_smul t a
  set S' := e'.sheetData t ha'
  have hp : (t, e'.shadow t (g a)) = (t, e.shadow t a) := by rw [h.shadow_eq]
  let S : e.SheetData t a :=
    { side := S'.side
      sheetLevel := S'.sheetLevel
      point := fun q => g.symm (S'.point q)
      side_self := hp ▸ S'.side_self
      sheetLevel_self := by rw [← hp, S'.sheetLevel_self, h.level_eq]
      side_deriv := by
        obtain ⟨D, k, hk, hD, hDη⟩ := S'.side_deriv
        refine ⟨D, k / c, div_pos hk hc, hp ▸ hD, fun η => ?_⟩
        rw [hDη, hn, real_inner_smul_left]
        field_simp
      sheetLevel_continuous := hp ▸ S'.sheetLevel_continuous
      side_continuous := hp ▸ S'.side_continuous
      point_continuous := g.symm.continuous.continuousAt.comp (hp ▸ S'.point_continuous)
      point_self := by rw [← hp, S'.point_self, g.symm_apply_apply]
      eventually_point := by
        have ht : Tendsto (fun p : ℝ × M => (p.1, g p.2)) (𝓝 (t, a)) (𝓝 (t, g a)) :=
          (continuous_fst.prodMk (g.continuous.comp continuous_snd)).tendsto _
        filter_upwards [ht.eventually S'.eventually_point] with p hp'
        obtain ⟨h1, h2, h3⟩ := hp'
        simp only [h.shadow_eq, h.level_eq] at h1 h2 h3
        exact ⟨by rw [h1, g.symm_apply_apply], h2, h3⟩
      eventually_shadow := by
        rw [← hp]
        filter_upwards [S'.eventually_shadow] with q hq h0
        rw [← h.shadow_eq, ← h.level_eq, g.apply_symm_apply]
        exact hq h0 }
  filter_upwards [(S.eventually_positiveSide_iff ha).self_of_nhds] with x hx
  rw [Bool.eq_iff_iff, hx, positiveSide_eq_true_iff ha']

omit [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] in
/-- The sheets above corresponding points correspond. -/
theorem sheetsAbove_eq (hr : e.IsRegularAt t) (z : E4) :
    e'.sheetsAbove t z = (e.sheetsAbove t z).map g := by
  refine ((h.isRegularAt_iff t).2 hr).sheetsAbove_eq ?_ fun d => ?_
  · rw [List.pairwise_map]
    exact (hr.pairwise_sheetsAbove z).imp fun hab => by rwa [h.level_eq, h.level_eq]
  · obtain ⟨d, rfl⟩ := g.surjective d
    rw [List.mem_map_of_injective g.injective, hr.mem_sheetsAbove, h.shadow_eq, h.level_eq]

variable {X : Type*} [Quandle X]

omit [CompactSpace N] [T2Space N] in
/-- Colourings of the projections correspond. -/
theorem isGermColouring_iff (hr : e.IsRegularAt t) (c : N → X) :
    e.IsGermColouring t (c ∘ g) ↔ e'.IsGermColouring t c := by
  have key : ∀ a, (∀ᶠ a' in 𝓝 a, (c ∘ g) a' =
      e.sheetFlip t (c ∘ g) (e.toFun t a) (e.shadow t a') ((c ∘ g) a)) ↔
      ∀ᶠ b in 𝓝 (g a), c b =
        e'.sheetFlip t c (e'.toFun t (g a)) (e'.shadow t b) (c (g a)) := fun a => by
    have hside : ∀ d ∈ e.sheetsAbove t (e.toFun t a), ∀ᶠ a' in 𝓝 a,
        e.positiveSide t d (e.shadow t a') = e'.positiveSide t (g d) (e.shadow t a') := by
      intro d hd
      have hsh : Tendsto (e.shadow t) (𝓝 a) (𝓝 (e.shadow t d)) := by
        rw [(hr.mem_sheetsAbove.1 hd).1]
        exact (proj.continuous.comp (e.continuous_toFun t)).tendsto a
      exact hsh.eventually (h.eventually_positiveSide_eq (hr.isImmersedAt_of_mem hd))
    rw [← g.map_nhds_eq a, Filter.eventually_map]
    refine Filter.eventually_congr ?_
    filter_upwards [(List.finite_toSet _).eventually_all.2 hside] with a' ha'
    have hflip : e'.sheetFlip t c (e'.toFun t (g a)) (e'.shadow t (g a')) =
        e.sheetFlip t (c ∘ g) (e.toFun t a) (e.shadow t a') := by
      rw [sheetFlip, sheetFlip, h.toFun_eq, h.sheetsAbove_eq hr, Quandle.flipProduct_map,
        h.shadow_eq]
      exact Quandle.flipProduct_congr fun d hd => ⟨(ha' d hd).symm, fun _ => rfl⟩
    rw [hflip]
    rfl
  exact ⟨fun hc => g.surjective.forall.2 fun a => (key a).1 (hc a),
    fun hc a => (key a).2 (hc (g a))⟩

variable [Nonempty X] {R : ℝ} {G : Type*} [CommGroup G] (θ : X → X → X → G)

/-- **The state sums agree.** -/
theorem stateSum_eq (H : e.Ambient) (H' : e'.Ambient) (hr : e.IsRegularAt t)
    (hfin : {a | ¬ e.IsImmersedAt t a}.Finite) (hR : ∀ d, e.level t d ≤ R) :
    e.stateSum θ t R = e'.stateSum θ t R := by
  have hr' := (h.isRegularAt_iff t).2 hr
  have hR' : ∀ d, e'.level t d ≤ R := g.surjective.forall.2 fun a => by rw [h.level_eq]; exact hR a
  have hfin' : {b | ¬ e'.IsImmersedAt t b}.Finite :=
    (hfin.image g).subset fun b hb => ⟨g.symm b,
      fun hi => hb (by simpa using (h.isImmersedAt_iff t (g.symm b)).1 hi), g.apply_symm_apply b⟩
  let E₁ : e.Colouring t R X ≃ {c : M → X // e.IsGermColouring t c} :=
    hr.colouringEquivGerm H hR hfin
  let E₂ : e'.Colouring t R X ≃ {c : N → X // e'.IsGermColouring t c} :=
    hr'.colouringEquivGerm H' hR' hfin'
  let Φ : e'.Colouring t R X ≃ e.Colouring t R X :=
    (E₂.trans
      { toFun := fun c => ⟨c.1 ∘ g, (h.isGermColouring_iff hr c.1).2 c.2⟩
        invFun := fun c => ⟨c.1 ∘ g.symm, (h.isGermColouring_iff hr (c.1 ∘ g.symm)).1 (by
          simpa [Function.comp_def] using c.2)⟩
        left_inv := fun c => Subtype.ext (funext fun b => by simp)
        right_inv := fun c => Subtype.ext (funext fun a => by simp) }).trans E₁.symm
  have hcol : ∀ K' a, (Φ K').colour a = K'.colour (g a) := fun K' a => by
    have h1 : E₁ (Φ K') = ⟨_, (h.isGermColouring_iff hr (E₂ K').1).2 (E₂ K').2⟩ :=
      E₁.apply_symm_apply _
    exact congrArg (fun c => c.1 a) h1
  refine (finsum_eq_of_bijective Φ Φ.bijective fun K' => ?_).symm
  have himage : e'.triples t = (fun p : Fin 3 → M => g ∘ p) '' e.triples t := by
    ext p
    constructor
    · intro hp
      refine ⟨g.symm ∘ p, ?_, funext fun i => g.apply_symm_apply _⟩
      have hm : e.IsMultiple t (g.symm ∘ p) := (h.isMultiple_iff t _).1 (by
        simpa [Function.comp_def] using hp.1)
      refine ⟨hm, ?_, ?_⟩ <;>
        simpa [← h.level_eq] using (by first | exact hp.2.1 | exact hp.2.2)
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(h.isMultiple_iff t p).2 hp.1, by simpa [h.level_eq] using hp.2.1,
        by simpa [h.level_eq] using hp.2.2⟩
  congr 1
  rw [himage, finprod_mem_image ((g.injective.comp_left).injOn)]
  refine finprod_mem_congr rfl fun p _ => ?_
  simp only [tripleWeight, hcol, Function.comp_apply]
  congr 1
  obtain ⟨c, hc, ha⟩ := h.exists_normal_eq_smul t (p 2)
  obtain ⟨c', hc', hb⟩ := h.exists_normal_eq_smul t (p 1)
  obtain ⟨c'', hc'', hd⟩ := h.exists_normal_eq_smul t (p 0)
  simp only [tripleSign, Function.comp_apply, ha, hb, hd, det₃_smul, sign_mul,
    sign_pos hc, sign_pos hc', sign_pos hc'', one_mul]

end IsReparam

end Family

end SurfaceKnot
