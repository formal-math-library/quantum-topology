/-
The linearisation at a Nahm pole with a knot is elliptic iterated-edge.
-/
import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.SectionOperator
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Profile

/-!
# Ellipticity in the iterated-edge calculus

Near a link the fields with the knot condition differ by less than `y⁻¹` from a model whose
multiple by `y` depends continuously on the direction at the axis.  A change between two charts
that straighten a component acts continuously on these directions, so `y A` and `y Φ` extend
continuously to the blow-up of every such chart, and `y L` is an elliptic iterated-edge operator.

## Main results

* `KapustinWitten.KnotElliptic.isEllipticIteratedEdge_of_isKnotPole`: that ellipticity, given the
  continuity of the scaled models of the labels.
-/

open Set Filter
open scoped Manifold ContDiff Bundle Topology Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten.KnotElliptic

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W}

/-- If `y A` and `y Φ` have limits over `y = 0` on a space over the domain of a chart, `y L` has
coefficients there: smooth ones at the derivatives, with invertible symbol, and a continuous one,
smooth where `y > 0`. -/
theorem exists_operator {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P}
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hφ : IsOrientedChart o φ) {i : P.ι} (hi : φ.source ⊆ P.baseSet i) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X} {β : X → Coord} (hβ : ContDiff ℝ ∞ β)
    (hβS : MapsTo β S (domain φ)) (hcl : S ⊆ closure (S ∩ {p | 0 < β p 3}))
    (hlim : ∀ p ∈ S, β p 3 = 0 → ∀ μ,
      (∃ L, Tendsto (fun q => β q 3 • F.connectionIn φ i (β q) μ)
          (𝓝[S ∩ {q | 0 < β q 3}] p) (𝓝 L)) ∧
        ∃ L, Tendsto (fun q => β q 3 • F.higgsIn φ i (β q) μ)
          (𝓝[S ∩ {q | 0 < β q 3}] p) (𝓝 L)) :
    ∃ (L : (Coord → fieldValues G) → Coord → equationValues G)
      (a : Fin 4 → X → fieldValues G →L[ℝ] equationValues G)
      (b : X → fieldValues G →L[ℝ] equationValues G),
      (∀ μ, ContDiffOn ℝ ∞ (a μ) S) ∧ ContinuousOn b S ∧
      ContDiffOn ℝ ∞ b (S ∩ {p | 0 < β p 3}) ∧
      (∀ u : Coord → fieldValues G, ∀ p ∈ S, 0 < β p 3 →
        (L u (β p) : Target 𝔸) = scaledLinearization g F φ i u (β p) ∧
        L u (β p) = ∑ μ, a μ p (β p 3 • fderiv ℝ u (β p) (Pi.single μ 1)) + b p (u (β p))) ∧
      ∀ p ∈ S, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → Function.Bijective fun v => ∑ μ, ξ μ • a μ p v := by
  set A : X → Fin 4 → 𝔸 := fun p μ =>
    extendFrom (S ∩ {q | 0 < β q 3}) (fun q => β q 3 • F.connectionIn φ i (β q) μ) p
  set Φ : X → Fin 4 → 𝔸 := fun p μ =>
    extendFrom (S ∩ {q | 0 < β q 3}) (fun q => β q 3 • F.higgsIn φ i (β q) μ) p
  have hat : ∀ p ∈ S ∩ {q | 0 < β q 3}, ∀ μ,
      ContinuousAt (fun q => β q 3 • F.connectionIn φ i (β q) μ) p ∧
        ContinuousAt (fun q => β q 3 • F.higgsIn φ i (β q) μ) p := fun p hp μ =>
    ⟨((continuous_apply 3).comp hβ.continuous).continuousAt.smul
        ((continuousAt_connectionIn_higgsIn F hφ.1 hi (hβS hp.1) hp.2 μ).1.comp
          hβ.continuous.continuousAt),
      ((continuous_apply 3).comp hβ.continuous).continuousAt.smul
        ((continuousAt_connectionIn_higgsIn F hφ.1 hi (hβS hp.1) hp.2 μ).2.comp
          hβ.continuous.continuousAt)⟩
  have h : ∀ p ∈ S, 0 < β p 3 →
      A p = β p 3 • F.connectionIn φ i (β p) ∧ Φ p = β p 3 • F.higgsIn φ i (β p) := fun p hp hy =>
    ⟨funext fun μ => extendFrom_extends (fun q hq => (hat q hq μ).1.continuousWithinAt) p ⟨hp, hy⟩,
      funext fun μ => extendFrom_extends (fun q hq => (hat q hq μ).2.continuousWithinAt) p ⟨hp, hy⟩⟩
  have hA : ContinuousOn A S := continuousOn_pi.2 fun μ => continuousOn_extendFrom hcl fun p hp =>
    (nonneg_of_mem_domain (hβS hp)).lt_or_eq.elim
      (fun hy => ⟨_, (hat p ⟨hp, hy⟩ μ).1.tendsto.mono_left nhdsWithin_le_nhds⟩)
      fun hy => (hlim p hp hy.symm μ).1
  have hΦ : ContinuousOn Φ S := continuousOn_pi.2 fun μ => continuousOn_extendFrom hcl fun p hp =>
    (nonneg_of_mem_domain (hβS hp)).lt_or_eq.elim
      (fun hy => ⟨_, (hat p ⟨hp, hy⟩ μ).2.tendsto.mono_left nhdsWithin_le_nhds⟩)
      fun hy => (hlim p hp hy.symm μ).2
  exact exists_edgeCoefficients hlie hφ hi hβ hβS hA hΦ h

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P}

/-- Fields modelled on `(A₀, Φ₀)` have limits times `y` along a filter along which the model has. -/
theorem exists_tendsto_of_isModelledBy {j : P.ι} {e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {ε : ℝ} (hε : 0 < ε) {A₀ Φ₀ : Coord → Fin 4 → Matrix n n ℂ}
    (hF : IsModelledBy g o F ψ j e ε A₀ Φ₀) {X : Type*} {l : Filter X} {w : X → Coord} {q : Coord}
    (hq : q ∈ domain ψ) (hq0 : q 3 = 0) (hw : Tendsto w l (𝓝[domain ψ ∩ {z | 0 < z 3}] q))
    (hA : ∀ μ, ∃ L, Tendsto (fun x => w x 3 • A₀ (w x) μ) l (𝓝 L))
    (hΦ : ∀ μ, ∃ L, Tendsto (fun x => w x 3 • Φ₀ (w x) μ) l (𝓝 L)) (μ : Fin 4) :
    (∃ L, Tendsto (fun x => w x 3 • F.connectionIn ψ j (w x) μ) l (𝓝 L)) ∧
      ∃ L, Tendsto (fun x => w x 3 • F.higgsIn ψ j (w x) μ) l (𝓝 L) := by
  obtain ⟨-, ⟨he, -⟩, u, v, C, ⟨hu, hv, huv⟩, hbound⟩ := hF
  have hev : ∀ᶠ x in l, w x ∈ domain ψ ∧ 0 < w x 3 := (tendsto_nhdsWithin_iff.1 hw).2
  have hwd : Tendsto w l (𝓝[domain ψ] q) := hw.mono_right (nhdsWithin_mono _ inter_subset_left)
  have hy : Tendsto (fun x => w x 3) l (𝓝 0) :=
    hq0 ▸ ((continuous_apply 3).tendsto q).comp (tendsto_nhdsWithin_iff.1 hw).1
  have hbnd : ∀ R : Coord → Matrix n n ℂ,
      (∀ z ∈ domain ψ, 0 < z 3 → ‖R z‖ ≤ C * z 3 ^ (ε - 1)) →
        Tendsto (fun x => w x 3 • R (w x)) l (𝓝 0) := by
    intro R hR
    refine squeeze_zero_norm' (a := fun x => C * w x 3 ^ ε) ?_ ?_
    · filter_upwards [hev] with x ⟨hxd, hx3⟩
      calc ‖w x 3 • R (w x)‖ = w x 3 * ‖R (w x)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx3]
        _ ≤ w x 3 * (C * w x 3 ^ (ε - 1)) := mul_le_mul_of_nonneg_left (hR _ hxd hx3) hx3.le
        _ = C * w x 3 ^ ε := by rw [Real.rpow_sub_one hx3.ne']; field_simp
    · simpa [Real.zero_rpow hε.ne'] using (hy.rpow_const (Or.inr hε.le)).const_mul C
  have htu := ((hu q hq).continuousWithinAt).tendsto.comp hwd
  have htv := ((hv q hq).continuousWithinAt).tendsto.comp hwd
  constructor
  · obtain ⟨L, hL⟩ := hA μ
    have hd := (((hu.continuousOn_fderivWithin (uniqueDiffOn_domain ψ) (by simp)).clm_apply
      (continuousOn_const (c := (Pi.single μ 1 : Coord)))) q hq).tendsto.comp hwd
    refine ⟨_, (((htu.mul ((hbnd _ fun z hz hz3 => (hbound z hz hz3 μ).1).add hL)).mul htv).sub
      ((hy.smul hd).mul htv)).congr' ?_⟩
    filter_upwards [hev] with x hx
    simp only [Function.comp_apply]
    rw [fderivWithin_of_mem_nhds
      (mem_of_superset ((isOpen_domain_inter_pos ψ).mem_nhds hx) inter_subset_left), smul_sub,
      sub_add_cancel]
    simp only [smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
      (huv _ hx.1).2.2.1, one_mul]
    simp only [mul_assoc, (huv _ hx.1).2.2.1, mul_one]
    exact add_sub_cancel_right _ _
  · choose L hL using hΦ
    have hei : ∀ a b, Tendsto (fun x => e (Fin.init (w x)) a b) l (𝓝 (e (Fin.init q) a b)) :=
      fun a b => (((he a b).continuousOn _ (mem_image_of_mem _ hq)).comp
        (continuous_pi fun k : Fin 3 => continuous_apply k.castSucc).continuousWithinAt
        (mapsTo_image _ _)).tendsto.comp hwd
    have hs : ∃ M, Tendsto (fun x => w x 3 • (Fin.snoc (fun b => ∑ a, e (Fin.init (w x)) a b •
        Φ₀ (w x) a.castSucc) (Φ₀ (w x) 3) : Fin 4 → Matrix n n ℂ) μ) l (𝓝 M) := by
      induction μ using Fin.lastCases with
      | last => exact ⟨L 3, by simpa [Fin.snoc] using hL 3⟩
      | cast b =>
        refine ⟨∑ a, e (Fin.init q) a b • L a.castSucc, ?_⟩
        simp only [Fin.snoc_castSucc, Finset.smul_sum]
        exact tendsto_finsetSum _ fun a _ =>
          ((hei a b).smul (hL a.castSucc)).congr fun x => smul_comm _ _ _
    obtain ⟨M, hM⟩ := hs
    refine ⟨_, ((htu.mul ((hbnd _ fun z hz hz3 => (hbound z hz hz3 μ).2).add hM)).mul htv).congr'
      ?_⟩
    filter_upwards [hev] with x hx
    simp only [Function.comp_apply]
    rw [smul_sub, sub_add_cancel]
    simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, (huv _ hx.1).2.2.1, one_mul]
    simp only [mul_assoc, (huv _ hx.1).2.2.1, mul_one]

/-- Fields modelled in `ψ` have limits times `y` in another chart along a filter along which the
model has. -/
theorem exists_tendsto_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i j : P.ι}
    (hi : φ.source ⊆ P.baseSet i) {e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {ε : ℝ}
    (hε : 0 < ε) {A₀ Φ₀ : Coord → Fin 4 → Matrix n n ℂ} (hM : IsModelledBy g o F ψ j e ε A₀ Φ₀)
    {z₀ : Coord} (hz₀ : z₀ ∈ domain φ) (h0 : z₀ 3 = 0) (hxψ : param φ z₀ ∈ ψ.source) {X : Type*}
    {l : Filter X} {β : X → Coord} (hl : Tendsto β l (𝓝[domain φ ∩ {z | 0 < z 3}] z₀))
    (hA : ∀ μ, ∃ L, Tendsto (fun x => coords ψ (param φ (β x)) 3 •
      A₀ (coords ψ (param φ (β x))) μ) l (𝓝 L))
    (hΦ : ∀ μ, ∃ L, Tendsto (fun x => coords ψ (param φ (β x)) 3 •
      Φ₀ (coords ψ (param φ (β x))) μ) l (𝓝 L)) (μ : Fin 4) :
    (∃ L, Tendsto (fun x => β x 3 • F.connectionIn φ i (β x) μ) l (𝓝 L)) ∧
      ∃ L, Tendsto (fun x => β x 3 • F.higgsIn φ i (β x) μ) l (𝓝 L) := by
  have hψ := hM.1.1.1
  have hj := hM.1.2.2
  set N := 𝓝[domain φ ∩ {z : Coord | 0 < z 3}] z₀
  set O := domain φ ∩ param φ ⁻¹' ψ.source
  set T := coords ψ ∘ param φ with hTdef
  have hq : T z₀ ∈ domain ψ := coords_mem_domain hxψ
  have hq0 : T z₀ 3 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain hq)
    exact lt_irrefl (0 : ℝ) (h0 ▸ (coords_param_pos_iff hφ hψ hz₀ hxψ).1 h)
  have hNφ : N ≤ 𝓝[domain φ] z₀ := nhdsWithin_mono _ inter_subset_left
  have hev : ∀ᶠ z in N, z ∈ O ∧ 0 < z 3 :=
    Eventually.and (hNφ (overlap_mem_nhdsWithin hφ hz₀ hxψ) : ∀ᶠ z in N, z ∈ O)
      (mem_of_superset self_mem_nhdsWithin fun z hz => hz.2)
  have hNO : N ≤ 𝓝[O] z₀ := le_inf inf_le_left (le_principal_iff.2 (hev.mono fun z hz => hz.1))
  have hT : Tendsto T N (𝓝[{w : Coord | 0 < w 3}] (T z₀)) :=
    tendsto_nhdsWithin_iff.2
      ⟨((contDiffOn_coords_param hφ hψ).continuousOn z₀ ⟨hz₀, hxψ⟩).tendsto.mono_left hNO,
        hev.mono fun z hz => (coords_param_pos_iff hφ hψ hz.1.1 hz.1.2).2 hz.2⟩
  obtain ⟨r, hr⟩ := exists_tendsto_div_coords hφ hψ hq hq0
    (by rw [hTdef, Function.comp_apply, param_coords hxψ]; exact param_mem_source hz₀)
  have hlim := exists_tendsto_of_isModelledBy hε hM hq hq0
    (w := fun x => coords ψ (param φ (β x))) (tendsto_nhdsWithin_iff.2
      ⟨(tendsto_nhdsWithin_iff.1 (hT.comp hl)).1, (hl.eventually hev).mono fun x hx =>
        ⟨coords_mem_domain hx.1.2, (coords_param_pos_iff hφ hψ hx.1.1 hx.1.2).2 hx.2⟩⟩) hA hΦ
  have hy : Tendsto (fun x => β x 3) l (𝓝 0) :=
    h0 ▸ ((continuous_apply 3).tendsto z₀).comp (tendsto_nhdsWithin_iff.1 hl).1
  have hJ : ∀ ν, Tendsto (fun x => fderivWithin ℝ T O (β x) (Pi.single μ 1) ν) l
      (𝓝 (fderivWithin ℝ T O z₀ (Pi.single μ 1) ν)) := fun ν =>
    ((((continuous_apply ν).comp_continuousOn (((contDiffOn_coords_param hφ hψ
      ).continuousOn_fderivWithin (uniqueDiffOn_overlap hφ ψ) (by simp)).clm_apply
        continuousOn_const)) z₀ ⟨hz₀, hxψ⟩).tendsto.mono_left hNO).comp hl
  have hlg : ∀ a b : P.ι, param φ z₀ ∈ P.baseSet a ∩ P.baseSet b →
      N ≤ 𝓝[domain φ ∩ param φ ⁻¹' (P.baseSet a ∩ P.baseSet b)] z₀ := fun a b hab =>
    le_inf inf_le_left <| le_principal_iff.2 <| hNφ <| inter_mem self_mem_nhdsWithin <|
      ((contMDiffOn_param hφ).continuousOn z₀ hz₀).preimage_mem_nhdsWithin
        (((P.isOpen_baseSet a).inter (P.isOpen_baseSet b)).mem_nhds hab)
  have hi₀ : param φ z₀ ∈ P.baseSet i := hi (param_mem_source hz₀)
  have hj₀ : param φ z₀ ∈ P.baseSet j := hj hxψ
  have hg : ∀ a b : P.ι, param φ z₀ ∈ P.baseSet a ∩ P.baseSet b →
      Tendsto (fun x => P.transition a b (param φ (β x))) l (𝓝 (P.transition a b (param φ z₀))) :=
    fun a b hab => ((((contDiffOn_transition_param hφ a b).continuousOn) z₀
      ⟨hz₀, hab⟩).tendsto.mono_left (hlg a b hab)).comp hl
  have hsum : ∀ f : Coord → Fin 4 → Matrix n n ℂ,
      (∀ ν, ∃ L, Tendsto (fun x => T (β x) 3 • f (T (β x)) ν) l (𝓝 L)) →
      ∃ L, Tendsto (fun x => β x 3 • ∑ ν, fderivWithin ℝ T O (β x) (Pi.single μ 1) ν •
        f (T (β x)) ν) l (𝓝 L) := by
    intro f hf
    choose L hL using hf
    refine ⟨∑ ν, fderivWithin ℝ T O z₀ (Pi.single μ 1) ν • (r • L ν),
      (tendsto_finsetSum _ fun ν _ =>
        (hJ ν).smul (((hr.comp hT).comp hl).smul (hL ν))).congr' ?_⟩
    filter_upwards [hl.eventually hev] with x hz
    have hT3 : T (β x) 3 ≠ 0 := ((coords_param_pos_iff hφ hψ hz.1.1 hz.1.2).2 hz.2).ne'
    have hback : coords φ (param ψ (T (β x))) = β x := by
      rw [hTdef, Function.comp_apply, param_coords hz.1.2, coords_param hz.1.1]
    simp only [Function.comp_apply, hback, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_smul, smul_smul, smul_smul, mul_assoc, div_mul_cancel₀ _ hT3, mul_comm]
  constructor
  · obtain ⟨L, hL⟩ := hsum (F.connectionIn ψ j) fun ν => (hlim ν).1
    have hd := ((((contDiffOn_transition_param (P := P) hφ j i).continuousOn_fderivWithin
      (fun z hz => (uniqueDiffWithinAt_inter' (((contMDiffOn_param hφ).continuousOn z
        hz.1).preimage_mem_nhdsWithin (((P.isOpen_baseSet j).inter (P.isOpen_baseSet i)).mem_nhds
          hz.2))).2 (uniqueDiffOn_domain φ z hz.1)) (by simp)).clm_apply
      (continuousOn_const (c := (Pi.single μ 1 : Coord))) z₀ ⟨hz₀, hj₀, hi₀⟩).tendsto.mono_left
        (hlg j i ⟨hj₀, hi₀⟩)).comp hl
    refine ⟨_, ((((hg i j ⟨hi₀, hj₀⟩).mul hL).mul (hg j i ⟨hj₀, hi₀⟩)).add
      (hy.smul ((hg i j ⟨hi₀, hj₀⟩).mul hd))).congr' ?_⟩
    filter_upwards [hl.eventually hev] with x hz
    have hc : F.connectionIn φ j (β x) μ = ∑ ν, fderivWithin ℝ T O (β x) (Pi.single μ 1) ν •
        F.connectionIn ψ j (T (β x)) ν := component_eq_sum _ hφ hψ hz.1.1 hz.2 hz.1.2 μ
    simp only [Function.comp_apply]
    rw [connectionIn_change F hφ hz.1.1 hz.2 (hi (param_mem_source hz.1.1)) (hj hz.1.2) μ, hc,
      smul_add]
    simp only [mul_smul_comm, smul_mul_assoc]
  · obtain ⟨L, hL⟩ := hsum (F.higgsIn ψ j) fun ν => (hlim ν).2
    refine ⟨_, (((hg i j ⟨hi₀, hj₀⟩).mul hL).mul (hg j i ⟨hj₀, hi₀⟩)).congr' ?_⟩
    filter_upwards [hl.eventually hev] with x hz
    have hc : F.higgsIn φ j (β x) μ = ∑ ν, fderivWithin ℝ T O (β x) (Pi.single μ 1) ν •
        F.higgsIn ψ j (T (β x)) ν := component_eq_sum _ hφ hψ hz.1.1 hz.2 hz.1.2 μ
    rw [higgsIn_change F hφ hz.1.1 hz.2 (hi (param_mem_source hz.1.1)) (hj hz.1.2) μ, hc,
      ← smul_mul_assoc, ← mul_smul_comm]

/-- The offset from the axis of a point under the blow-down is `R ω`. -/
theorem tail_knotBlowDown (p : ℝ × ℝ × (Fin 3 → ℝ)) :
    Fin.tail (knotBlowDown p) = p.2.1 • p.2.2 :=
  funext fun a => by fin_cases a <;> rfl

/-- The direction from the axis of a point with `y > 0` lies in the hemisphere. -/
theorem direction_mem {z : Coord} (hy : 0 < z 3) :
    ((axisDist z)⁻¹ • Fin.tail z : Fin 3 → ℝ) ∈ {w | ∑ a, w a ^ 2 = 1 ∧ 0 ≤ w 2} := by
  refine ⟨?_, mul_nonneg (inv_nonneg.2 (axisDist_pos hy).le) hy.le⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow, axisDist_sq,
    Fin.sum_univ_three, Fin.tail]
  exact inv_mul_cancel₀ (ne_of_gt (by positivity))

/-- The blow-down map is smooth. -/
theorem contDiff_knotBlowDown : ContDiff ℝ ∞ knotBlowDown := by
  refine contDiff_pi.2 fun μ => ?_
  fin_cases μ <;> simp [knotBlowDown] <;> fun_prop

omit [IsManifold (𝓡∂ 4) ∞ W] [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- The points over `y > 0` are dense in the blow-up of a chart. -/
theorem knotBlowUp_subset_closure :
    knotBlowUp φ ⊆ closure (knotBlowUp φ ∩ {p | 0 < knotBlowDown p 3}) := by
  rintro ⟨x, R, v⟩ ⟨hR, hv, hv2, hd⟩
  simp only at hR hv hv2
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  set d : ℝ → Fin 3 → ℝ := fun t => v + t • (Pi.single 2 1 : Fin 3 → ℝ) with hd'
  set N : ℝ → ℝ := fun t => Real.sqrt (∑ a, d t a ^ 2) with hN
  have hN1 : N 0 = 1 := by simp [hN, hd', hv]
  have hc : Tendsto (fun t => ((x, R + t, (N t)⁻¹ • d t) : ℝ × ℝ × (Fin 3 → ℝ))) (𝓝[>] 0)
      (𝓝 (x, R, v)) := by
    have h : ContinuousAt (fun t => ((x, R + t, (N t)⁻¹ • d t) : ℝ × ℝ × (Fin 3 → ℝ))) 0 :=
      continuousAt_const.prodMk ((continuousAt_const.add continuousAt_id).prodMk
        (((show Continuous N by fun_prop).continuousAt.inv₀ (by simp [hN1])).smul
          (show Continuous d by fun_prop).continuousAt))
    simpa [hN1, hd'] using h.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [(contDiff_knotBlowDown.continuous.tendsto _).comp hc |>.eventually
    (hU.mem_nhds (hUe ▸ hd).1), self_mem_nhdsWithin] with t htU (ht : 0 < t)
  have hd2 : 0 < d t 2 := by simpa [hd'] using add_pos_of_nonneg_of_pos hv2 ht
  have hsum : 0 < ∑ a, d t a ^ 2 :=
    Finset.sum_pos' (fun a _ => sq_nonneg _) ⟨2, Finset.mem_univ _, pow_pos hd2 2⟩
  have hy : 0 < knotBlowDown (x, R + t, (N t)⁻¹ • d t) 3 :=
    mul_pos (by linarith) (mul_pos (inv_pos.2 (Real.sqrt_pos.2 hsum)) hd2)
  refine ⟨⟨by linarith, ?_, (mul_pos (inv_pos.2 (Real.sqrt_pos.2 hsum)) hd2).le,
    hUe ▸ ⟨htU, hy.le⟩⟩, hy⟩
  simp only [hN, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
    Real.sq_sqrt hsum.le]
  exact inv_mul_cancel₀ hsum.ne'

/-- A `C¹` map that vanishes on the axis is, near a point of it, its derivative at the offset. -/
theorem eventually_norm_sub_le {f : Coord → Fin 3 → ℝ} {O : Set Coord} {z₀ : Coord}
    (hz₀ : Fin.tail z₀ = 0) (hO : O ∈ 𝓝[{z : Coord | 0 ≤ z 3}] z₀) (hu : UniqueDiffOn ℝ O)
    (hf : ContDiffOn ℝ 1 f O) (h0 : ∀ z ∈ O, Fin.tail z = 0 → f z = 0) {e : ℝ} (he : 0 < e) :
    ∀ᶠ z in 𝓝[{z : Coord | 0 ≤ z 3}] z₀,
      ‖f z - fderivWithin ℝ f O z₀ (Fin.cons 0 (Fin.tail z))‖ ≤ e * ‖Fin.tail z‖ := by
  have h3 : z₀ 3 = 0 := congrFun hz₀ 2
  have hz₀O : z₀ ∈ O := mem_of_mem_nhdsWithin (by simp [h3] : z₀ ∈ {z : Coord | 0 ≤ z 3}) hO
  obtain ⟨d₁, hd₁, hd₁'⟩ :=
    Metric.continuousWithinAt_iff.1 (hf.continuousOn_fderivWithin hu le_rfl z₀ hz₀O) e he
  obtain ⟨d₂, hd₂, hd₂'⟩ := Metric.mem_nhdsWithin_iff.1 hO
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ (lt_min hd₁ hd₂))] with z hz hzd
  set s := Metric.ball z₀ (min d₁ d₂) ∩ {z : Coord | 0 ≤ z 3} with hs
  have hsO : s ⊆ O := fun w hw =>
    hd₂' ⟨Metric.ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩
  have hconv : Convex ℝ s := (convex_ball z₀ _).inter
    (convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).isLinear 0)
  set z' : Coord := Fin.cons (z 0) 0 with hz'
  have hz's : z' ∈ s := by
    refine ⟨Metric.mem_ball.2 (lt_of_le_of_lt ?_ hzd), le_refl (0 : ℝ)⟩
    refine (dist_pi_le_iff dist_nonneg).2 (Fin.cases (dist_le_pi_dist z z₀ 0) fun a => ?_)
    simp [hz', show z₀ a.succ = 0 from congrFun hz₀ a]
  have hsub : z - z' = (Fin.cons 0 (Fin.tail z) : Fin 4 → ℝ) :=
    funext (Fin.cases (by simp [hz']) fun a => by simp [hz', Fin.tail])
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fderivWithin ℝ f O) (φ := fderivWithin ℝ f O z₀) (C := e) (s := s)
    (fun w hw => (((hf w (hsO hw)).differentiableWithinAt one_ne_zero).hasFDerivWithinAt).mono hsO)
    (fun w hw => by
      rw [← dist_eq_norm]
      exact (hd₁' (hsO hw) (lt_of_lt_of_le hw.1 (min_le_left _ _))).le) hconv hz's ⟨hzd, hz⟩
  rw [h0 z' (hsO hz's) (by simp [hz']), sub_zero, hsub] at key
  refine key.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_)
    he.le)
  exact Fin.cases (by simp) fun a => by simpa using norm_le_pi_norm (Fin.tail z) a

/-- A change of charts that keeps the axis acts continuously on the directions at the axis. -/
theorem exists_tendsto_direction (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hax : ∀ z ∈ domain φ, param φ z ∈ ψ.source →
      (Fin.tail (coords ψ (param φ z)) = 0 ↔ Fin.tail z = 0))
    {p₀ : ℝ × ℝ × (Fin 3 → ℝ)} (hp₀ : p₀ ∈ knotBlowUp φ) (hR : p₀.2.1 = 0)
    (hxψ : param φ (knotBlowDown p₀) ∈ ψ.source) :
    ∃ d ∈ {w : Fin 3 → ℝ | ∑ a, w a ^ 2 = 1 ∧ 0 ≤ w 2},
      Tendsto (fun p => (axisDist (coords ψ (param φ (knotBlowDown p))))⁻¹ •
          Fin.tail (coords ψ (param φ (knotBlowDown p))))
        (𝓝[knotBlowUp φ ∩ {p | 0 < knotBlowDown p 3}] p₀)
        (𝓝[{w : Fin 3 → ℝ | ∑ a, w a ^ 2 = 1 ∧ 0 ≤ w 2}] d) := by
  set l := 𝓝[knotBlowUp φ ∩ {p | 0 < knotBlowDown p 3}] p₀
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (knotBlowUp_subset_closure hp₀)
  set T := coords ψ ∘ param φ with hT
  set T' := coords φ ∘ param ψ with hT'
  set z₀ := knotBlowDown p₀
  have hz₀ : Fin.tail z₀ = 0 := by rw [tail_knotBlowDown, hR, zero_smul]
  have hq : Fin.tail (T z₀) = 0 := (hax _ hp₀.2.2.2 hxψ).2 hz₀
  have hdom : ∀ {χ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {z : Coord},
      z ∈ domain χ → 𝓝[domain χ] z = 𝓝[{z : Coord | 0 ≤ z 3}] z := by
    intro χ z hz
    obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq χ
    rw [hUe, inter_comm]
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hUe ▸ hz).1))
  have hqd : T z₀ ∈ domain ψ := coords_mem_domain hxψ
  have hback : param ψ (T z₀) ∈ φ.source := by
    rw [hT, Function.comp_apply, param_coords hxψ]
    exact param_mem_source hp₀.2.2.2
  have hO : domain φ ∩ param φ ⁻¹' ψ.source ∈ 𝓝[{z : Coord | 0 ≤ z 3}] z₀ :=
    hdom hp₀.2.2.2 ▸ overlap_mem_nhdsWithin hφ hp₀.2.2.2 hxψ
  have hcd : ∀ {χ χ' : OpenPartialHomeomorph W (EuclideanHalfSpace 4)},
      χ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W → χ' ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W →
        ContDiffOn ℝ 1 (fun z => Fin.tail ((coords χ' ∘ param χ) z))
          (domain χ ∩ param χ ⁻¹' χ'.source) := fun h h' =>
    contDiffOn_pi.2 fun a => (contDiffOn_pi.1 (contDiffOn_coords_param h h') a.succ).of_le (by simp)
  have hflim : Tendsto (fun p : ℝ × ℝ × (Fin 3 → ℝ) => knotBlowDown p) l
      (𝓝[{z : Coord | 0 ≤ z 3}] z₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(contDiff_knotBlowDown.continuous.tendsto p₀).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun p hp =>
        show (0 : ℝ) ≤ knotBlowDown p 3 from le_of_lt hp.2⟩
  set L := fderivWithin ℝ (fun z => Fin.tail (T z)) (domain φ ∩ param φ ⁻¹' ψ.source) z₀
  set v₀ : Fin 3 → ℝ := L (Fin.cons 0 p₀.2.2)
  have hpos : ∀ᶠ p in l, 0 < p.2.1 ∧ p ∈ knotBlowUp φ := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    refine ⟨lt_of_le_of_ne hp.1.1 fun h => ?_, hp.1⟩
    exact lt_irrefl (0 : ℝ) (hp.2.trans_eq (by
      show p.2.1 * p.2.2 2 = 0
      rw [← h, zero_mul]))
  have hn : ∀ p ∈ knotBlowUp φ, ‖p.2.2‖ ≤ 1 := fun p hp =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => by
      have := hp.2.1 ▸ Finset.single_le_sum (fun b _ => sq_nonneg (p.2.2 b)) (Finset.mem_univ a)
      simpa [Real.norm_eq_abs] using sq_le_one_iff_abs_le_one _ |>.1 this
  have hcons : ∀ (c : ℝ) (w : Fin 3 → ℝ),
      (Fin.cons 0 (c • w) : Fin 4 → ℝ) = c • Fin.cons 0 w := fun c w =>
    funext (Fin.cases (by simp) fun a => by simp)
  have hf : Tendsto (fun p => p.2.1⁻¹ • Fin.tail (T (knotBlowDown p))) l (𝓝 v₀) := by
    have hL : Continuous fun p : ℝ × ℝ × (Fin 3 → ℝ) => L (Fin.cons 0 p.2.2) :=
      L.continuous.comp (continuous_pi (Fin.cases (by simp [continuous_const])
        fun a => by simp only [Fin.cons_succ]; fun_prop))
    suffices h : Tendsto (fun p => p.2.1⁻¹ • Fin.tail (T (knotBlowDown p)) -
        L (Fin.cons 0 p.2.2)) l (𝓝 0) by
      simpa using h.add ((hL.tendsto p₀).mono_left nhdsWithin_le_nhds)
    refine NormedAddGroup.tendsto_nhds_zero.2 fun c hc => ?_
    filter_upwards [hflim.eventually (eventually_norm_sub_le hz₀ hO (uniqueDiffOn_overlap hφ ψ)
      (hcd hφ hψ) (fun z hz => (hax z hz.1 hz.2).2) (half_pos hc)), hpos] with p hp ⟨hp1, hp'⟩
    rw [tail_knotBlowDown, hcons, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hp1] at hp
    rw [← inv_smul_smul₀ hp1.ne' (L (Fin.cons 0 p.2.2)), ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hp1), inv_mul_lt_iff₀ hp1]
    nlinarith [hp, hn p hp', norm_nonneg p.2.2, mul_le_mul_of_nonneg_left (hn p hp') hp1.le]
  have hTlim : Tendsto (fun p => T (knotBlowDown p)) l (𝓝[{z : Coord | 0 ≤ z 3}] (T z₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((contDiffOn_coords_param hφ hψ).continuousOn z₀ ⟨hp₀.2.2.2, hxψ⟩).tendsto.comp
        (hflim.mono_right (le_inf inf_le_left (le_principal_iff.2 hO)))
    · filter_upwards [hflim.eventually hO] with p hp using
        nonneg_of_mem_domain (coords_mem_domain hp.2)
  have hv₀ : v₀ ≠ 0 := fun h => by
    set L' := fderivWithin ℝ (fun z => Fin.tail (T' z)) (domain ψ ∩ param ψ ⁻¹' φ.source) (T z₀)
    have hev := eventually_norm_sub_le hq (hdom hqd ▸ overlap_mem_nhdsWithin hψ hqd hback)
      (uniqueDiffOn_overlap hψ φ) (hcd hψ hφ) (fun w hw hw0 => (hax _ (coords_mem_domain hw.2)
        (by rw [param_coords hw.2]; exact param_mem_source hw.1)).1
          (by rw [param_coords hw.2, coords_param hw.1]; exact hw0)) one_pos
    have hle : ‖p₀.2.2‖ ≤ (‖L'‖ + 1) * ‖v₀‖ := by
      refine le_of_tendsto_of_tendsto ((continuous_norm.comp (continuous_snd.comp continuous_snd)
        ).tendsto p₀ |>.mono_left nhdsWithin_le_nhds) (hf.norm.const_mul _) ?_
      filter_upwards [hTlim.eventually hev, hflim.eventually hO, hpos] with p hp hpO ⟨hp1, hp'⟩
      have hb : Fin.tail (T' (T (knotBlowDown p))) = p.2.1 • p.2.2 := by
        rw [hT', hT, Function.comp_apply, Function.comp_apply, param_coords hpO.2,
          coords_param hpO.1, tail_knotBlowDown]
      rw [hb] at hp
      have hb' : ‖(Fin.cons 0 (Fin.tail (T (knotBlowDown p))) : Fin 4 → ℝ)‖ ≤
          ‖Fin.tail (T (knotBlowDown p))‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        (Fin.cases (by simp) fun a => by
          simpa using norm_le_pi_norm (Fin.tail (T (knotBlowDown p))) a)
      have h1 := norm_le_norm_add_norm_sub' (p.2.1 • p.2.2)
        (L' (Fin.cons 0 (Fin.tail (T (knotBlowDown p)))))
      have h2 := (L'.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg L'))
      simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hp1,
        abs_of_pos (inv_pos.2 hp1)] at h1 ⊢
      rw [mul_left_comm, le_inv_mul_iff₀ hp1]
      nlinarith
    rw [h, norm_zero, mul_zero, norm_le_zero_iff] at hle
    simpa [hle] using hp₀.2.1
  set N : (Fin 3 → ℝ) → ℝ := fun v => Real.sqrt (∑ a, v a ^ 2) with hN
  have hN0 : 0 < N v₀ := by
    refine Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) fun h => ?_)
    exact hv₀ (funext fun a => by
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 h.symm a
        (Finset.mem_univ a))
  have hS : IsClosed {w : Fin 3 → ℝ | ∑ a, w a ^ 2 = 1 ∧ 0 ≤ w 2} :=
    (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 2))
  have hgoal : Tendsto (fun p => (axisDist (T (knotBlowDown p)))⁻¹ • Fin.tail (T (knotBlowDown p)))
      l (𝓝 ((N v₀)⁻¹ • v₀)) := by
    refine (((show Continuous N by fun_prop).tendsto v₀).comp hf |>.inv₀ hN0.ne' |>.smul hf).congr'
      ?_
    filter_upwards [hpos] with p ⟨hp1, _⟩
    have hsc : N (p.2.1⁻¹ • Fin.tail (T (knotBlowDown p))) =
        p.2.1⁻¹ * axisDist (T (knotBlowDown p)) := by
      simp only [hN, axisDist, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.2 hp1).le, Fin.sum_univ_three]
      rfl
    simp only [Function.comp_apply, hsc, smul_smul, mul_inv, inv_inv]
    rw [mul_right_comm, mul_inv_cancel₀ hp1.ne', one_mul]
  have hmem : ∀ᶠ p in l, (axisDist (T (knotBlowDown p)))⁻¹ • Fin.tail (T (knotBlowDown p)) ∈
      {w : Fin 3 → ℝ | ∑ a, w a ^ 2 = 1 ∧ 0 ≤ w 2} := by
    filter_upwards [hflim.eventually hO, self_mem_nhdsWithin] with p hp hp'
    exact direction_mem ((coords_param_pos_iff hφ hψ hp.1 hp.2).2 hp'.2)
  exact ⟨_, hS.mem_of_tendsto hgoal hmem, tendsto_nhdsWithin_iff.2 ⟨hgoal, hmem⟩⟩

omit [IsManifold (𝓡∂ 4) ∞ W] [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- Membership in a set straightened by a chart, read on the coordinates. -/
theorem mem_iff_tail_eq_zero {K : Set W} (h : IsStraightAlong φ K) {x : W} (hx : x ∈ φ.source) :
    x ∈ K ↔ Fin.tail (coords φ x) = 0 := by
  rw [h x hx, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

omit [IsManifold (𝓡∂ 4) ∞ W] [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- The blow-down map tends to a point of the chart along the part of the blow-up over `y > 0`. -/
theorem tendsto_knotBlowDown {p : ℝ × ℝ × (Fin 3 → ℝ)} :
    Tendsto knotBlowDown (𝓝[knotBlowUp φ ∩ {q | 0 < knotBlowDown q 3}] p)
      (𝓝[domain φ ∩ {z | 0 < z 3}] (knotBlowDown p)) :=
  tendsto_nhdsWithin_iff.2
    ⟨(contDiff_knotBlowDown.continuous.tendsto p).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hq => ⟨hq.1.2.2.2, hq.2⟩⟩

section Generic

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P}

/-- `y L` is elliptic iterated-edge along a link if `y A` and `y Φ` have limits at the points over
`y = 0` of every oriented chart off the link, and of its blow-up when the link is its axis. -/
theorem isEllipticIteratedEdge_of_tendsto
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {K : Set W} (hK : IsClosed K)
    (hKc : ∀ x ∈ K, ∃ φ, IsOrientedChart o φ ∧ x ∈ φ.source ∧
      (∃ i : P.ι, φ.source ⊆ P.baseSet i) ∧ IsStraightAlong φ K)
    (hoff : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
      ∀ z ∈ domain φ, z 3 = 0 → param φ z ∉ K → ∀ μ,
        (∃ L, Tendsto (fun w => w 3 • F.connectionIn φ i w μ)
            (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 L)) ∧
          ∃ L, Tendsto (fun w => w 3 • F.higgsIn φ i w μ) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 L))
    (hon : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i → IsStraightAlong φ K →
      ∀ p ∈ knotBlowUp φ, knotBlowDown p 3 = 0 → param φ (knotBlowDown p) ∈ K → ∀ μ,
        (∃ L, Tendsto (fun q => knotBlowDown q 3 • F.connectionIn φ i (knotBlowDown q) μ)
            (𝓝[knotBlowUp φ ∩ {q | 0 < knotBlowDown q 3}] p) (𝓝 L)) ∧
          ∃ L, Tendsto (fun q => knotBlowDown q 3 • F.higgsIn φ i (knotBlowDown q) μ)
            (𝓝[knotBlowUp φ ∩ {q | 0 < knotBlowDown q 3}] p) (𝓝 L)) :
    IsEllipticIteratedEdge P o K (scaledLinearization g F) := by
  refine ⟨hK, hKc, ComparisonTheorems.IteratedEdge.exists_sectionOperator_scaled o g F,
    fun φ hφ i hi => ⟨fun hdis => ?_, fun _ hstr => ?_⟩⟩
  · have hcl : domain φ ⊆ closure (domain φ ∩ {z : Coord | 0 < id z 3}) := fun z hz => by
      obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
      have hsub : U ∩ (fun w : Coord => w 3) ⁻¹' Ioi 0 ⊆ domain φ ∩ {w : Coord | 0 < id w 3} :=
        fun w hw => ⟨hUe ▸ ⟨hw.1, show (0 : ℝ) ≤ w 3 from le_of_lt hw.2⟩, hw.2⟩
      refine closure_mono hsub (hU.inter_closure ⟨(hUe ▸ hz).1, ?_⟩)
      rw [← (isOpenMap_eval (X := fun _ : Fin 4 => ℝ) 3).preimage_closure_eq_closure_preimage
        (continuous_apply 3), closure_Ioi]
      exact nonneg_of_mem_domain hz
    obtain ⟨L, a, b, ha, hb, hb', hL, hbij⟩ := exists_operator (g := g) (F := F) hlie hφ hi
      contDiff_id (mapsTo_id _) hcl fun z hz h0 =>
        hoff φ hφ i hi z hz h0 (disjoint_left.1 hdis (param_mem_source hz))
    exact ⟨L, ⟨hφ.1, a, b, ha, contDiffOn_zero.2 hb, hb', fun u z hz hy _ => (hL u z hz hy).2, hbij⟩,
      fun u z hz hy _ => (hL u z hz hy).1⟩
  · obtain ⟨L, a, b, ha, hb, hb', hL, hbij⟩ := exists_operator (g := g) (F := F) hlie hφ hi
      contDiff_knotBlowDown (S := knotBlowUp φ) (fun p hp => hp.2.2.2)
      knotBlowUp_subset_closure fun p hp h0 μ => by
        by_cases hp' : param φ (knotBlowDown p) ∈ K
        · exact hon φ hφ i hi hstr p hp h0 hp' μ
        · obtain ⟨⟨L₁, h₁⟩, L₂, h₂⟩ := hoff φ hφ i hi _ hp.2.2.2 h0 hp' μ
          exact ⟨⟨L₁, h₁.comp tendsto_knotBlowDown⟩, L₂, h₂.comp tendsto_knotBlowDown⟩
    refine ⟨L, ⟨hφ.1, a, b, ha, hb, hb', fun u p hp hy _ => (hL u p hp hy).2, hbij⟩,
      ⟨b, contDiffOn_zero.2 hb, fun v p hp hy => by simpa using (hL (fun _ => v) p hp hy).2⟩,
      fun u z hz hy _ => ?_⟩
    have hz' : knotBlowDown (z 0, axisDist z, (axisDist z)⁻¹ • Fin.tail z) = z := funext fun κ => by
      fin_cases κ <;> simp [knotBlowDown, Fin.tail, mul_inv_cancel_left₀ (axisDist_pos hy).ne']
    have hmem : (z 0, axisDist z, (axisDist z)⁻¹ • Fin.tail z) ∈ knotBlowUp φ :=
      ⟨(axisDist_pos hy).le, (direction_mem hy).1, (direction_mem hy).2, hz'.symm ▸ hz⟩
    simpa only [hz'] using (hL u _ hmem (hz'.symm ▸ hy)).1

end Generic

/-- **`y L` at fields with the knot condition is elliptic iterated-edge**, when the scaled models
of the labels depend continuously on the direction at the axis alone. -/
theorem isEllipticIteratedEdge_of_isKnotPole
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {t : Fin 3 → Matrix n n ℂ} {k : ℕ} {K : Fin k → Set W} {H : Fin k → Matrix n n ℂ}
    {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x}
    (hK : IsBoundaryLink K) (hF : IsKnotPole g o t K d H F)
    (hmod : ∀ j A₀ Φ₀, IsModelKnotSolution G t (H j) A₀ Φ₀ →
      ∃ a f : (Fin 3 → ℝ) → Fin 4 → Matrix n n ℂ,
        ContinuousOn a {w | ∑ c, w c ^ 2 = 1 ∧ 0 ≤ w 2} ∧
        ContinuousOn f {w | ∑ c, w c ^ 2 = 1 ∧ 0 ≤ w 2} ∧
        ∀ z : Coord, 0 < z 3 → z 3 • A₀ z = a ((axisDist z)⁻¹ • Fin.tail z) ∧
          z 3 • Φ₀ z = f ((axisDist z)⁻¹ • Fin.tail z)) :
    IsEllipticIteratedEdge P o (⋃ j, K j) (scaledLinearization g F) := by
  obtain ⟨-, ε, hε, hoff, hon⟩ := hF
  refine isEllipticIteratedEdge_of_tendsto hlie (isClosed_iUnion_of_finite fun j => (hK.2 j).1)
    (fun x hx => ?_) (fun φ hφ i hi z₀ hz₀ h0 hz₀K μ => ?_) fun φ hφ i hi hstr p hp h0 hpK μ => ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨ψ, i', e, A₀, Φ₀, hxψ, hψK, hdis, -, -, -, hM⟩ := hon j x hj
    refine ⟨ψ, hM.1.1, hxψ, ⟨i', hM.1.2.2⟩, fun y hy => ⟨fun hy' => ?_, fun hy' =>
      mem_iUnion.2 ⟨j, (hψK y hy).2 hy'⟩⟩⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hy'
    rcases eq_or_ne l j with rfl | hne
    · exact (hψK y hy).1 hl
    · exact absurd hl (disjoint_left.1 (hdis l hne) hy)
  · have hbd : param φ z₀ ∈ (𝓡∂ 4).boundary W := by
      simp [← ModelWithCorners.compl_interior, param_mem_interior_iff hφ.1 hz₀, h0]
    obtain ⟨ψ, j, e, hxψ, hM⟩ := hoff _ hbd hz₀K
    refine exists_tendsto_change (β := id) hφ.1 hi hε hM hz₀ h0 hxψ tendsto_id
      (fun μ => ⟨0, by simp [tendsto_const_nhds]⟩) (fun μ =>
        ⟨(Fin.snoc t 0 : Fin 4 → Matrix n n ℂ) μ, tendsto_const_nhds.congr' ?_⟩) μ
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_mono _ inter_subset_left :
        𝓝[domain φ ∩ {z : Coord | 0 < z 3}] z₀ ≤ _) (overlap_mem_nhdsWithin hφ.1 hz₀ hxψ)]
      with x hx hx'
    exact (smul_inv_smul₀ ((coords_param_pos_iff hφ.1 hM.1.1.1 hx.1 hx'.2).2 hx.2).ne' _).symm
  · have hl := tendsto_knotBlowDown (φ := φ) (p := p)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hpK
    obtain ⟨ψ, i', e, A₀, Φ₀, hxψ, hψK, hdis, -, -, hsol, hM⟩ := hon j _ hj
    have hR : p.2.1 = 0 := by
      have h := (mem_iff_tail_eq_zero hstr (param_mem_source hp.2.2.2)).1 hpK
      rw [coords_param hp.2.2.2, tail_knotBlowDown, smul_eq_zero] at h
      exact h.resolve_right fun h' => by simpa [h'] using hp.2.1
    have hax : ∀ z ∈ domain φ, param φ z ∈ ψ.source →
        (Fin.tail (coords ψ (param φ z)) = 0 ↔ Fin.tail z = 0) := fun z hz hzψ => by
      rw [← mem_iff_tail_eq_zero hψK hzψ, ← coords_param (φ := φ) hz,
        ← mem_iff_tail_eq_zero hstr (param_mem_source hz), param_coords (param_mem_source hz),
        mem_iUnion]
      exact ⟨fun h => ⟨j, h⟩, fun ⟨m, hm⟩ => by_contra fun h =>
        disjoint_left.1 (hdis m fun hmj => h (hmj ▸ hm)) hzψ hm⟩
    obtain ⟨d, hd, hdir⟩ := exists_tendsto_direction hφ.1 hM.1.1.1 hax hp hR hxψ
    obtain ⟨a', f', ha', hf', hAΦ⟩ := hmod j A₀ Φ₀ hsol
    have hpos : ∀ᶠ q in 𝓝[knotBlowUp φ ∩ {q | 0 < knotBlowDown q 3}] p,
        0 < coords ψ (param φ (knotBlowDown q)) 3 := by
      filter_upwards [hl.eventually (eventually_nhdsWithin_of_forall fun z hz => hz),
        hl.eventually ((nhdsWithin_mono _ inter_subset_left :
          𝓝[domain φ ∩ {z : Coord | 0 < z 3}] (knotBlowDown p) ≤ _)
            (overlap_mem_nhdsWithin hφ.1 hp.2.2.2 hxψ))] with q hq hq'
      exact (coords_param_pos_iff hφ.1 hM.1.1.1 hq.1 hq'.2).2 hq.2
    exact exists_tendsto_change hφ.1 hi hε hM hp.2.2.2 h0 hxψ hl
      (fun ν => ⟨a' d ν, ((continuousOn_pi.1 ha' ν d hd).tendsto.comp hdir).congr'
        (hpos.mono fun q hq => (congrFun (hAΦ _ hq).1 ν).symm)⟩)
      (fun ν => ⟨f' d ν, ((continuousOn_pi.1 hf' ν d hd).tendsto.comp hdir).congr'
        (hpos.mono fun q hq => (congrFun (hAΦ _ hq).2 ν).symm)⟩) μ

end KapustinWitten.KnotElliptic

end
