/-
The surface flow on a level of a parallel potential.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitFlow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.ProductBoxes

/-!
# The flow on a level of a parallel potential

The slices of the product boxes fit together to a Ricci flow on the level, for which the
inclusion is isometric.

* `Riemannian.IsParallelPotential.exists_levelFlow`: the flow of the level.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space)

/-- The derivative of a slice of a function of two variables. -/
theorem fderiv_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E × ℝ → F} {z : E} {s : ℝ} (hf : DifferentiableAt ℝ f (z, s)) (a : E) :
    fderiv ℝ (fun w => f (w, s)) z a = fderiv ℝ f (z, s) (a, 0) :=
  congrArg (fun L : E →L[ℝ] F => L a)
    (HasFDerivAt.comp (g := f) (f := fun w => (w, s)) z hf.hasFDerivAt
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const s z))).fderiv

/-- The scalar curvature and the norm of the curvature depend only on the germ of the metric. -/
theorem scal_curvatureNormSq_congr {n : ℕ}
    {m m' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {y : Space n} (h : m =ᶠ[𝓝 y] m') :
    Coord.scal m y = Coord.scal m' y ∧ curvatureNormSq m y = curvatureNormSq m' y := by
  simp [Coord.scal, Coord.ginv, Coord.gram, Coord.ric, Coord.riem, curvatureNormSq,
    LocalModels.curvature_congr h, h.eq_of_nhds]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space (n + 1)) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 (n + 1)) ∞ (Space (n + 1)) (fun x : M => TangentSpace (𝓡 (n + 1)) x)}
  {φ : M → ℝ} {c : ℝ}

/-- Two slices that overlap give the same metric at a time, in one another's coordinates. -/
theorem pullsBackNear_slice {B B' : OpenPartialHomeomorph (Space n × ℝ) M}
    (hB : Manifold.IsLevelBox φ c B) (hB' : Manifold.IsLevelBox φ c B')
    {e e' : OpenPartialHomeomorph M (Space (n + 1))} (he : e ∈ atlas (Space (n + 1)) M)
    (he' : e' ∈ atlas (Space (n + 1)) M) (hBe : B.target ⊆ e.source) (hBe' : B'.target ⊆ e'.source)
    (hs : ContDiffOn ℝ ∞ (e ∘ B) B.source) (hs' : ContDiffOn ℝ ∞ (e' ∘ B') B'.source) {t : ℝ}
    {h h' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hh : ∀ p ∈ B.source, p.2 = 0 → ∀ a b, chartMetric (g t).inner e (e (B p))
      (fderiv ℝ (e ∘ B) p (a, 0)) (fderiv ℝ (e ∘ B) p (b, 0)) = h p.1 a b)
    (hh' : ∀ p ∈ B'.source, p.2 = 0 → ∀ a b, chartMetric (g t).inner e' (e' (B' p))
      (fderiv ℝ (e' ∘ B') p (a, 0)) (fderiv ℝ (e' ∘ B') p (b, 0)) = h' p.1 a b)
    {y : Space n} (hy : (y, (0 : ℝ)) ∈ B.source) (hy' : B (y, 0) ∈ B'.target) :
    PullsBackNear h h' (fun z => (B'.symm (B (z, 0))).1) y := by
  set τ : Space n → Space n := fun z => (B'.symm (B (z, 0))).1
  have hW : {z : Space n | (z, (0 : ℝ)) ∈ B.source ∧ B (z, 0) ∈ B'.target} ∈ 𝓝 y :=
    IsOpen.mem_nhds ((B.isOpen_inter_preimage B'.open_target).preimage
      (continuous_id.prodMk continuous_const)) ⟨hy, hy'⟩
  filter_upwards [eventually_mem_nhds_iff.2 hW] with z hzW
  intro u v
  obtain ⟨hz, hz'⟩ := mem_of_mem_nhds hzW
  have hτ0 : ∀ {w}, (w, (0 : ℝ)) ∈ B.source → B (w, 0) ∈ B'.target →
      (τ w, (0 : ℝ)) = B'.symm (B (w, 0)) :=
    fun hw hw' => Prod.ext rfl (hB'.snd_symm (hB.apply_zero hw) hw').symm
  set p' : Space n × ℝ := (τ z, 0) with hp'
  have hp's : p' ∈ B'.source := by rw [hp', hτ0 hz hz']; exact B'.map_target hz'
  have hBB : B' p' = B (z, 0) := by rw [hp', hτ0 hz hz', B'.right_inv hz']
  -- smoothness of the change of slices and of the change of charts
  have hτd : DifferentiableAt ℝ τ z := by
    have := (hB'.smooth_symm.comp (hB.smooth.comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contMDiff.contMDiffOn
      (s := {w : Space n | (w, (0 : ℝ)) ∈ B.source ∧ B (w, 0) ∈ B'.target}) fun w hw => hw.1)
      fun w hw => hw.2).contMDiffAt hzW
    exact (contMDiffAt_iff_contDiffAt.1
      (contDiff_fst.contMDiff.contMDiffAt.comp z this)).differentiableAt (by simp)
  have hze : B (z, 0) ∈ e.source := hBe (B.map_source hz)
  have hze' : e.symm (e (B (z, 0))) ∈ e'.source := by
    rw [e.left_inv hze]; exact hBe' hz'
  have hTd : DifferentiableAt ℝ (e' ∘ e.symm) (e (B (z, 0))) :=
    (contDiffAt_transition he he' (e.map_source hze) hze').differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (e ∘ B) (z, 0) :=
    (hs.contDiffAt (B.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (e' ∘ B') p' :=
    (hs'.contDiffAt (B'.open_source.mem_nhds hp's)).differentiableAt (by simp)
  have key : ∀ a, fderiv ℝ (e' ∘ e.symm) (e (B (z, 0))) (fderiv ℝ (e ∘ B) (z, 0) (a, 0)) =
      fderiv ℝ (e' ∘ B') p' (fderiv ℝ τ z a, 0) := fun a => by
    have h1 : HasFDerivAt (fun w : Space n => (e' ∘ B') (τ w, 0))
        ((fderiv ℝ (e' ∘ B') p').comp ((fderiv ℝ τ z).prod (0 : Space n →L[ℝ] ℝ))) z :=
      HasFDerivAt.comp (g := e' ∘ B') (f := fun w : Space n => (τ w, (0 : ℝ))) z hd'.hasFDerivAt
        (hτd.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) z))
    have h2 : HasFDerivAt (fun w : Space n => (e' ∘ e.symm) ((e ∘ B) (w, 0)))
        ((fderiv ℝ (e' ∘ e.symm) (e (B (z, 0)))).comp ((fderiv ℝ (e ∘ B) (z, 0)).comp
          ((ContinuousLinearMap.id ℝ (Space n)).prod (0 : Space n →L[ℝ] ℝ)))) z :=
      HasFDerivAt.comp (g := e' ∘ e.symm) (f := fun w : Space n => (e ∘ B) (w, 0)) z
        hTd.hasFDerivAt (HasFDerivAt.comp (g := e ∘ B) (f := fun w : Space n => (w, (0 : ℝ))) z
          hd.hasFDerivAt ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z)))
    exact congrArg (fun L : Space n →L[ℝ] Space (n + 1) => L a)
      (h2.unique (h1.congr_of_eventuallyEq (eventually_of_mem hzW fun w hw => by
        simp only [Function.comp_apply, hτ0 hw.1 hw.2, B'.right_inv hw.2,
          e.left_inv (hBe (B.map_source hw.1))])))
  have hG := (pullsBackNear_chartMetric (g t) he he' (e.map_source hze) hze').self_of_nhds
    (fderiv ℝ (e ∘ B) (z, 0) (u, 0)) (fderiv ℝ (e ∘ B) (z, 0) (v, 0))
  rw [hh _ hz rfl, key, key, show (e' ∘ e.symm) (e (B (z, 0))) = e' (B' p') by
    rw [hBB]; exact congrArg e' (e.left_inv hze), hh' _ hp's rfl] at hG
  exact hG

/-- **The flow of a level.**  The level has a surface structure and a Ricci flow for which the
inclusion is isometric; about each of its points the flow is the slice of a product box, with the
curvatures of the space. -/
theorem IsParallelPotential.exists_levelFlow (hp : IsParallelPotential g φ)
    (hg : IsRicciFlowOn g (Iic 0)) (c : ℝ) :
    ∃ (_ : ChartedSpace (Space n) {x // φ x = c}) (_ : IsManifold (𝓡 n) ∞ {x // φ x = c})
      (gS : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
        (fun x : {x // φ x = c} => TangentSpace (𝓡 n) x)),
      IsRicciFlowOn gS (Iic 0) ∧
      ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (Subtype.val : {x // φ x = c} → M) ∧
      (∀ t ≤ 0, ∀ (x : {x // φ x = c}) (v w : TangentSpace (𝓡 n) x), (gS t).inner x v w =
        (g t).inner (x : M) (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val x v)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val x w)) ∧
      ∀ x : {x // φ x = c}, ∃ r > 0, ∃ B : OpenPartialHomeomorph (Space n × ℝ) M,
        ∃ e ∈ atlas (Space (n + 1)) M, ∃ es ∈ atlas (Space n) {x // φ x = c},
          Manifold.IsLevelBox φ c B ∧ B.source = ball 0 r ×ˢ Ioo (-r) r ∧ B 0 = x ∧
          B.target ⊆ e.source ∧ ContDiffOn ℝ ∞ (e ∘ B) B.source ∧ es.target = ball 0 r ∧
          es.source = Subtype.val ⁻¹' B.target ∧ (∀ y, es y = (B.symm y).1) ∧
          (∀ z ∈ ball 0 r, (es.symm z : M) = B (z, 0)) ∧
          ∀ t ≤ 0, ∀ p ∈ B.source,
            (∀ a b σ τ, chartMetric (g t).inner e (e (B p)) (fderiv ℝ (e ∘ B) p (a, σ))
                (fderiv ℝ (e ∘ B) p (b, τ)) =
              chartMetric (gS t).inner es p.1 a b + σ * τ) ∧
            Coord.scal (chartMetric (g t).inner e) (e (B p)) =
              Coord.scal (chartMetric (gS t).inner es) p.1 ∧
            curvatureNormSq (chartMetric (g t).inner e) (e (B p)) =
              curvatureNormSq (chartMetric (gS t).inner es) p.1 ∧
            ∀ u v, sectionalCurvature (chartMetric (gS t).inner es) p.1 u v =
              sectionalCurvature (chartMetric (g t).inner e) (e (B p))
                (fderiv ℝ (e ∘ B) p (u, 0)) (fderiv ℝ (e ∘ B) p (v, 0)) := by
  choose r hr B e he h hB hsrc hB0 hBe hs hflow hprop using
    fun x : {x // φ x = c} => hp.exists_slice hg x.2
  have h0 : ∀ x, (0 : ℝ) ∈ Ioo (-r x) (r x) := fun x => ⟨neg_lt_zero.2 (hr x), hr x⟩
  have hxB : ∀ x : {x // φ x = c}, (x : M) ∈ (B x).target := fun x => by
    rw [← hB0 x]
    exact (B x).map_source (hsrc x ▸ ⟨mem_ball_self (hr x), h0 x⟩)
  obtain ⟨cs, hm, hval, hatlas⟩ := Manifold.exists_levelBox_structure (φ := φ) (c := c)
    fun x hx => ⟨B ⟨x, hx⟩, hB _, hxB ⟨x, hx⟩⟩
  let P : {x // φ x = c} → OpenPartialHomeomorph (Space n) {x // φ x = c} :=
    fun x => ((hB x).chart x).symm
  have hPs : ∀ x, ((hB x).chart x).target = ball 0 (r x) := fun x => by
    ext z
    rw [(hB x).chart_target, mem_preimage, hsrc]
    exact and_iff_left (h0 x)
  obtain ⟨gS, hgS, hchart⟩ := exists_isRicciFlowOn_of_charts (P := P) (I := Iic 0)
    (fun x => by simpa [P] using hatlas (hB x) x)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hxB x⟩) h ordConnected_Iic
    ⟨-1, by simp, 0, by simp, by norm_num⟩ (fun x => by show Coord.IsFlowOn _ _ ((hB x).chart x).target; rw [hPs x]; exact hflow x)
    fun t ht a b y hy hy' => by
      have hya : (y, (0 : ℝ)) ∈ (B a).source := hy
      have hyb : B a (y, 0) ∈ (B b).target := (hB a).val_chart_symm a hy ▸ hy'
      refine (pullsBackNear_slice (hB a) (hB b) (he a) (he b) (hBe a) (hBe b) (hs a) (hs b)
        (fun p hp' _ u v => ((hprop a t ht p hp').1 u v 0 0).trans (by rw [mul_zero, add_zero]))
        (fun p hp' _ u v => ((hprop b t ht p hp').1 u v 0 0).trans (by rw [mul_zero, add_zero]))
        hya hyb).congr ?_
      filter_upwards [(P a).open_source.mem_nhds hy] with z hz
      show ((B b).symm ((((hB a).chart a).symm z : {x // φ x = c}) : M)).1 = _
      rw [(hB a).val_chart_symm a hz]
  have hes : ∀ x, ∀ t ≤ 0, ∀ z ∈ ball 0 (r x),
      chartMetric (gS t).inner ((hB x).chart x) z = h x t z := fun x t ht z hz => by
    simpa [P] using hchart t ht x z (show z ∈ ((hB x).chart x).target by rwa [hPs x])
  have heq : ∀ x, ∀ t ≤ 0, ∀ z ∈ ball (0 : Space n) (r x),
      chartMetric (gS t).inner ((hB x).chart x) =ᶠ[𝓝 z] h x t := fun x t ht z hz =>
    eventually_of_mem (isOpen_ball.mem_nhds hz) (hes x t ht)
  refine ⟨cs, hm, gS, hgS, hval, fun t ht x v w => ?_, fun x => ⟨r x, hr x, B x, e x, he x,
    (hB x).chart x, hatlas (hB x) x, hB x, hsrc x, hB0 x, hBe x, hs x, hPs x, rfl, fun y => rfl,
    fun z hz => (hB x).val_chart_symm x (by rwa [hPs x]), fun t ht p hp' => ?_⟩⟩
  · set es := (hB x).chart x
    have hesA := hatlas (hB x) x
    have hx : x ∈ es.source := hxB x
    have hz : es x ∈ ball 0 (r x) := hPs x ▸ es.map_source hx
    have hp' : (es x, (0 : ℝ)) ∈ (B x).source := es.map_source hx
    set F : Space n → Space (n + 1) := fun z => e x (B x (z, 0)) with hF
    have hd : DifferentiableAt ℝ (e x ∘ B x) (es x, 0) :=
      ((hs x).contDiffAt ((B x).open_source.mem_nhds hp')).differentiableAt (by simp)
    have hev : (e x ∘ Subtype.val : {x // φ x = c} → Space (n + 1)) =ᶠ[𝓝 x] F ∘ es := by
      filter_upwards [es.open_source.mem_nhds hx] with y hy
      show e x (y : M) = e x (B x (es y, 0))
      rw [← (hB x).val_chart_symm x (es.map_source hy), es.left_inv hy]
    have hxe : (x : M) ∈ (e x).source := hBe x hx
    have hesd : MDifferentiableAt (𝓡 n) (𝓡 n) es x :=
      mdifferentiableAt_atlas (I := 𝓡 n) hesA hx
    have hFd : DifferentiableAt ℝ F (es x) :=
      DifferentiableAt.comp (g := e x ∘ B x) (f := fun z : Space n => (z, (0 : ℝ))) (es x) hd
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have hcomp : ∀ v : TangentSpace (𝓡 n) x,
        mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (e x) (x : M) (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val x v) =
          fderiv ℝ (e x ∘ B x) (es x, 0) (mfderiv (𝓡 n) (𝓡 n) es x v, 0) := fun v => by
      have h1 := mfderiv_comp x (mdifferentiableAt_atlas (I := 𝓡 (n + 1)) (he x) hxe)
        ((hval x).mdifferentiableAt (by simp))
      have h2 := mfderiv_comp x (g := F) hFd.mdifferentiableAt hesd
      rw [hev.mfderiv_eq, h2, mfderiv_eq_fderiv] at h1
      refine (congrArg (fun L : Space n →L[ℝ] Space (n + 1) => L v) h1).symm.trans ?_
      exact fderiv_slice (f := e x ∘ B x) hd _
    have hG := chartMetric_form_mfderiv (gS t).inner hesA hx v w
    rw [hes x t ht _ hz] at hG
    rw [← hG, ← chartMetric_apply_mfderiv (g t) (he x) hxe, hcomp, hcomp]
    have hBx : B x (es x, 0) = x :=
      ((hB x).val_chart_symm x (es.map_source hx)).symm.trans (congrArg Subtype.val (es.left_inv hx))
    have := (hprop x t ht _ hp').1 (mfderiv (𝓡 n) (𝓡 n) es x v) (mfderiv (𝓡 n) (𝓡 n) es x w) 0 0
    rw [hBx, mul_zero, add_zero] at this
    exact this.symm
  · obtain ⟨h1, h2, h3, h4⟩ := hprop x t ht p hp'
    have hz : p.1 ∈ ball 0 (r x) := (hsrc x ▸ hp' : p ∈ ball 0 (r x) ×ˢ Ioo (-r x) (r x)).1
    refine ⟨fun a b σ τ => (h1 a b σ τ).trans (by rw [hes x t ht _ hz]), ?_, ?_, fun u v => ?_⟩
    · exact h2.trans (scal_curvatureNormSq_congr (heq x t ht _ hz)).1.symm
    · exact h3.trans (scal_curvatureNormSq_congr (heq x t ht _ hz)).2.symm
    · exact (LocalModels.sectionalCurvature_congr (heq x t ht _ hz) u v).trans (h4 u v)

end Riemannian
