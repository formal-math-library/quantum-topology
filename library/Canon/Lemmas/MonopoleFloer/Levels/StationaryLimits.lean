/-
Limits of stationary pairs of a path of data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.QuadraticLimits
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.JetFrameChange
import Canon.Lemmas.MonopoleFloer.Levels.NearHessians
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.AlmostStationary
import Canon.Lemmas.SeibergWitten.VortexLine.NearbySolution

/-!
# Limits of stationary pairs

The frame and the perturbation of a path of data change with the time, and with them the stationary
pairs.  Stationary pairs at times which tend to a time have gauge transforms of which a subsequence
tends, with all derivatives, to a stationary pair at that time.

## Main results

* `FurtherProofs.MonopoleKnot.extendedSection_gradient_eq`: the equations of stationary pairs as a
  quadratic equation of Dirac type.
* `FurtherProofs.MonopoleKnot.DataPath.exists_subseq_isStationary`: the limits.
-/

open scoped ContDiff Manifold Quaternion Topology
open Filter Set Manifold MonopoleFloer FarTopology.InstantonClosed
open SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten (direction imQ)

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Equation

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {x : MonopoleFloer.Field Y}

/-- The gradient and the divergence of the one-form as a quadratic map of Dirac type. -/
theorem extendedSection_gradient_eq (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (c : Y → Fin 3 → ℝ) (hx : IsSmoothField x) (y : Y) :
    extendedSection (orbitAdjoint he u 0 x, gradient he u (fun _ => (c, 0)) x) y =
      systemApply sliceSymbol (sliceTerm u 0 he) e (extendedSection (0, x)) y +
        quadraticTerm (imQ (direction he u y)) (extendedSection (0, x) y)
          (extendedSection (0, x) y) +
            extendedSection (0, gradient he u (fun _ => (c, 0)) 0) y := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hV := contMDiff_extendedSection (w := (0, x)) ⟨contMDiff_const, hx⟩
  have h1 := extendedSection_gradient_add (v := 0) (b := -c) hn h0 (.mk he _ hV) 0 y
  have h2 : perturbation 0 (-c) 0 = fun _ : MonopoleFloer.Field Y => (c, 0) := by
    funext x
    simp [perturbation]
  rw [coe_sliceOperator_zero hn h0, FrameFields.coe_mk, LinearEquiv.symm_apply_apply, zero_add,
    orbitDirection_zero, add_zero, h2, ← quadraticTerm_apply] at h1
  rw [h1]
  abel

/-- The first component of the linear part is the divergence of the one-form. -/
theorem fst_symm_systemApply (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hx : IsSmoothField x) : (extendedSection.symm (systemApply sliceSymbol (sliceTerm u 0 he) e
      (extendedSection (0, x)))).1 = orbitAdjoint he u 0 x := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hV := contMDiff_extendedSection (w := (0, x)) ⟨contMDiff_const, hx⟩
  have h1 := coe_sliceOperator_zero hn h0 (.mk he _ hV)
  rw [coe_sliceOperator, FrameFields.coe_mk, LinearEquiv.symm_apply_apply] at h1
  rw [← h1, LinearEquiv.symm_apply_apply]
  rfl

end Equation

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)
  [MeasurableSpace Y] [BorelSpace Y]

omit [ConnectedSpace Y] in
/-- The sections of a pair at near times differ by small multiples of its norm. -/
theorem eventually_jetNorm_transfer_sub_le (t : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x : MonopoleFloer.Field Y, IsSmoothField x →
      jetNorm (P.frame t) k (extendedSection (0, P.transfer t s x) - extendedSection (0, x)) ≤
        ε * jetNorm (P.frame t) k (extendedSection (0, x)) := by
  obtain ⟨A, hA⟩ := exists_jetNorm_extendedSection_le (P.isLocalFrameOn t) k
  obtain ⟨B, hB⟩ := exists_fieldNorm_symm_le (P.isLocalFrameOn t) k
  have hK : 0 < |A| * |B| + 1 := by positivity
  filter_upwards [P.eventually_fieldNorm_transfer_sub_le_mul t k (div_pos hε hK)] with s hs x hx
  have hw : IsSmoothField (P.transfer t s x) := isSmoothField_transfer hx
  have h1 := hB _ (contMDiff_extendedSection (w := (0, x)) ⟨contMDiff_const, hx⟩)
  rw [LinearEquiv.symm_apply_apply] at h1
  rw [← map_sub, Prod.mk_sub_mk, sub_zero]
  set J := jetNorm (P.frame t) k (extendedSection (0, x))
  have hJ : 0 ≤ J := jetNorm_nonneg _ _
  calc jetNorm (P.frame t) k (extendedSection (0, P.transfer t s x - x))
      ≤ |A| * (ε / (|A| * |B| + 1) * (|B| * J)) := by
        refine (hA _ ⟨hw.1.sub hx.1, hw.2.sub hx.2⟩).trans ((mul_le_mul_of_nonneg_right
          (le_abs_self A) (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left
            ((hs x hx).trans (mul_le_mul_of_nonneg_left (h1.trans
              (mul_le_mul_of_nonneg_right (le_abs_self B) hJ)) (by positivity))) (abs_nonneg A)))
    _ = ε * J * (|A| * |B| / (|A| * |B| + 1)) := by ring
    _ ≤ ε * J := mul_le_of_le_one_right (by positivity) (by
        rw [div_le_one hK]
        linarith)

/-- A stationary pair at a near time nearly solves the equations at the time `t`, if its one-form
has no divergence there. -/
theorem eventually_jetNorm_gradient_le (t : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ w : MonopoleFloer.Field Y, IsStationary (P.isLocalFrameOn s) (P.datum s).field
      (P.datum s).perturbation w →
      orbitAdjoint (P.isLocalFrameOn t) (P.datum t).field 0 (P.transfer s t w) = 0 →
      jetNorm (P.frame t) k (extendedSection
        (orbitAdjoint (P.isLocalFrameOn t) (P.datum t).field 0 w,
          gradient (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation w)) ≤
          ε * (1 + jetNorm (P.frame t) (k + 1) (extendedSection (0, w))) := by
  have he := P.isLocalFrameOn t
  let u (r : ℝ) : (y : Y) → TangentSpace (𝓡 3) y := (P.datum r).field
  have hn (r : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (SeibergWitten.direction (P.isLocalFrameOn r) (u r)) :=
    SeibergWitten.contMDiff_direction (P.isLocalFrameOn r) (u r) (P.datum r).contMDiff_field
      (P.datum r).field_ne_zero
  obtain ⟨c, hc, hc'⟩ := P.exists_gradient_zero_eq
  obtain ⟨C, hC, hC'⟩ := exists_jetNorm_variation_le he k
  have hZ (r : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (P.trivialTerm r) :=
    contMDiff_sliceTerm (he := P.isLocalFrameOn r) (u := u r) (P.datum r).contMDiff_field
      (P.datum r).field_ne_zero ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨B, hB, hB'⟩ := exists_jetNorm_firstOrder_le he k (Z := fun i _ => sliceSymbol i)
    (fun _ => contMDiff_const) (hZ t)
  have hf : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y =>
      extendedSection (0, (c p.1, 0)) p.2 := by
    refine (tripleValue.contMDiff.comp (contMDiff_const (c := (0 : ℍ[ℝ])) |>.prodMk_space
      (hc.neg.prodMk_space (contMDiff_const (c := (0 : ℝ)))))).congr fun p => ?_
    have h := SeibergWitten.imQ_smul (-1) (c p.1 p.2)
    rw [neg_one_smul, neg_one_smul] at h
    simp [tripleValue_apply, extendedSection_apply, h]
  set K := (1 + C) * (2 * B) + C + 1
  have hK : 0 < K := by positivity
  set δ := min (1 / 2) (ε / K)
  have hδ : 0 < δ := by positivity
  filter_upwards [P.eventually_jetNorm_systemApply_sub_le t k hδ,
    P.eventually_jetNorm_transfer_sub_le t (k + 1) hδ,
    Cylinder.eventually_jetNorm_sub_le he (X := fun r => extendedSection (0, (c r, 0))) hf k t hδ]
    with s h1 h2 h3 w hw hco
  set y := P.transfer s t w
  have hy : IsSmoothField y := isSmoothField_transfer hw.smooth
  have hyw : P.transfer t s y = w := transfer_transfer.trans transfer_self
  have hS {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (extendedSection (0, x)) :=
    contMDiff_extendedSection ⟨contMDiff_const, hx⟩
  let D (r : ℝ) := systemApply sliceSymbol (P.trivialTerm r) (P.frame r)
  have hD (r : ℝ) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (D r (extendedSection (0, x))) :=
    contMDiff_systemApply (P.isLocalFrameOn r) (hZ r) (hS hx)
  have hG (r : ℝ) : extendedSection (orbitAdjoint (P.isLocalFrameOn r) (u r) 0 w,
      gradient (P.isLocalFrameOn r) (u r) (fun _ => (P.form r, 0)) w) =
        D r (extendedSection (0, w)) + (fun y => quadraticTerm
          (imQ (SeibergWitten.direction (P.isLocalFrameOn t) (u t) y)) (extendedSection (0, w) y)
            (extendedSection (0, w) y)) + extendedSection (0, (c r, 0)) := by
    funext y
    have h4 := extendedSection_gradient_eq (hn r) (P.form r) hw.smooth y
    have h5 : SeibergWitten.direction (P.isLocalFrameOn r) (u r) y =
      SeibergWitten.direction (P.isLocalFrameOn t) (u t) y :=
        (direction_datum r y).trans (direction_datum t y).symm
    rw [h5] at h4
    exact h4.trans (congrArg _ (congrArg (fun z => extendedSection (0, z) y) (hc' r)))
  set R₁ := D t (extendedSection (0, w)) - D t (extendedSection (0, y))
  set R₂ := D s (extendedSection (0, w)) - D t (extendedSection (0, w))
  set J := jetNorm (P.frame t) (k + 1) (extendedSection (0, w))
  have hJ : 0 ≤ J := jetNorm_nonneg _ _
  have hR₁ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ R₁ := (hD t hw.smooth).sub (hD t hy)
  have hR₂ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ R₂ := (hD s hw.smooth).sub (hD t hw.smooth)
  have h4 : jetNorm (P.frame t) k R₁ ≤ B * (2 * δ * J) := by
    set v := extendedSection (0, w) - extendedSection (0, y)
    have hv : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ v := (hS hw.smooth).sub (hS hy)
    have e1 : R₁ = fun x => (∑ i, sliceSymbol i (frameDeriv (P.frame t) i v x)) +
        P.trivialTerm t x (v x) := by
      funext x
      have e2 : extendedSection (0, w) = v + extendedSection (0, y) := (sub_add_cancel _ _).symm
      simp only [R₁, D, e2, systemApply, frameDeriv_add' _ hv (hS hy), Pi.sub_apply, Pi.add_apply,
        map_add, Finset.sum_add_distrib]
      abel
    have e2 := h2 y hy
    rw [hyw] at e2
    have e3 := jetNorm_sub_le he (k + 1) (hS hw.smooth) hv
    rw [show extendedSection (0, w) - v = extendedSection (0, y) from sub_sub_cancel _ _] at e3
    rw [e1]
    refine (hB' v hv).trans (mul_le_mul_of_nonneg_left ?_ hB)
    have e4 : δ ≤ 1 / 2 := min_le_left _ _
    have e5 : 0 ≤ jetNorm (P.frame t) (k + 1) (extendedSection (0, y)) := jetNorm_nonneg _ _
    have e6 : jetNorm (P.frame t) (k + 1) (extendedSection (0, y)) ≤ 2 * J := by
      linarith [mul_le_mul_of_nonneg_right e4 e5]
    exact e2.trans ((mul_le_mul_of_nonneg_left e6 hδ.le).trans_eq (by ring))
  have h5 : (extendedSection.symm R₁).1 = orbitAdjoint he (u t) 0 w := by
    have e1 : (extendedSection.symm (D t (extendedSection (0, w)))).1 = orbitAdjoint he (u t) 0 w :=
      fst_symm_systemApply (hn t) hw.smooth
    have e2 : (extendedSection.symm (D t (extendedSection (0, y)))).1 = 0 :=
      (fst_symm_systemApply (hn t) hy).trans hco
    rw [map_sub, Prod.fst_sub, e1, e2, sub_zero]
  have h6 : gradient he (u t) (fun _ => (P.form t, 0)) w =
      -(extendedSection.symm R₂).2 - ((c s, 0) - (c t, 0)) := by
    have e1 : ((orbitAdjoint he (u t) 0 w, gradient he (u t) (fun _ => (P.form t, 0)) w) :
        Extended Y) - (orbitAdjoint (P.isLocalFrameOn s) (u s) 0 w,
          gradient (P.isLocalFrameOn s) (u s) (fun _ => (P.form s, 0)) w) =
            -extendedSection.symm R₂ - ((0, (c s, 0)) - (0, (c t, 0))) := by
      refine extendedSection.injective ?_
      rw [map_sub, hG, hG, map_sub, map_neg, LinearEquiv.apply_symm_apply, map_sub]
      simp only [R₂]
      abel
    have e2 := congrArg Prod.snd e1
    have e3 : gradient (P.isLocalFrameOn s) (u s) (fun _ => (P.form s, 0)) w = 0 :=
      hw.gradient_eq_zero
    simpa [e3] using e2
  have hc2 (r : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (extendedSection (0, (c r, 0))) :=
    hS ⟨hc.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
  have h7 : extendedSection (orbitAdjoint he (u t) 0 w,
      gradient he (u t) (fun _ => (P.form t, 0)) w) =
        (R₁ - extendedSection (0, (extendedSection.symm R₁).2)) -
          (extendedSection (0, (extendedSection.symm R₂).2) +
            (extendedSection (0, (c s, 0)) - extendedSection (0, (c t, 0)))) := by
    refine extendedSection.symm.injective ?_
    simp only [map_sub, map_add, LinearEquiv.symm_apply_apply, h6, ← h5]
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_sub, Prod.snd_add]
      abel
  have e1 := hS (isSmoothExtended_symm hR₁).2
  have e2 := hS (isSmoothExtended_symm hR₂).2
  have e3 := (hc2 s).sub (hc2 t)
  change jetNorm _ k (extendedSection (orbitAdjoint he (u t) 0 w,
    gradient he (u t) (fun _ => (P.form t, 0)) w)) ≤ _
  rw [h7]
  have e4 : (1 + C) * (B * (2 * δ * J)) + (C * (δ * J) + δ) ≤ ε * (1 + J) := by
    have e5 : δ * K ≤ ε := (le_div_iff₀ hK).1 (min_le_right _ _)
    have e6 : 0 ≤ δ * ((1 + C) * (2 * B) + C + J) := by positivity
    linarith [mul_le_mul_of_nonneg_right e5 (add_nonneg zero_le_one hJ)]
  refine (jetNorm_sub_le he k (hR₁.sub e1) (e2.add e3)).trans (le_trans (add_le_add
    ((jetNorm_sub_le he k hR₁ e1).trans ((add_le_add_right (hC' R₁ hR₁) _).trans ?_))
    ((jetNorm_add_le he k e2 e3).trans (add_le_add ((hC' R₂ hR₂).trans
      (mul_le_mul_of_nonneg_left (h1 _ (hS hw.smooth)) hC)) h3))) e4)
  linarith [mul_le_mul_of_nonneg_left h4 hC]

omit [MeasurableSpace Y] [BorelSpace Y]

/-- **Limits of stationary pairs**: stationary pairs at times which tend to `t₀` have gauge
transforms of which a subsequence tends to a stationary pair at `t₀`, with all derivatives. -/
theorem exists_subseq_isStationary {t₀ : ℝ} {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    {x : ℕ → MonopoleFloer.Field Y} (hx : ∀ n, IsStationary (P.isLocalFrameOn (t n))
      (P.datum (t n)).field (P.datum (t n)).perturbation (x n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ x₀, IsStationary (P.isLocalFrameOn t₀) (P.datum t₀).field (P.datum t₀).perturbation x₀ ∧
        ∀ k, Tendsto (fun n => fieldNorm (P.datum 0).frame k
          (gaugeField (P.isLocalFrameOn (t (φ n))) (P.datum (t (φ n))).field (g n) (x (φ n)) - x₀))
            atTop (𝓝 0) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have he := P.isLocalFrameOn t₀
  let u (r : ℝ) : (y : Y) → TangentSpace (𝓡 3) y := (P.datum r).field
  have hu (r : ℝ) : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, u r y⟩ : TangentBundle (𝓡 3) Y) := (P.datum r).contMDiff_field
  have hu0 (r : ℝ) (y : Y) : u r y ≠ 0 := (P.datum r).field_ne_zero y
  have hn (r : ℝ) := SeibergWitten.contMDiff_direction (P.isLocalFrameOn r) (u r) (hu r) (hu0 r)
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (P.form t₀) :=
    P.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨C, hC⟩ := P.exists_fieldNorm_gradient_transfer_le t₀
  set z : ℕ → MonopoleFloer.Field Y := fun n => P.transfer (t n) t₀ (x n)
  have hz (n : ℕ) : IsSmoothField (z n) := isSmoothField_transfer (hx n).smooth
  have h1 : Tendsto (fun n => fieldNorm (P.frame t₀) 0
      (gradient he (u t₀) (fun _ => (P.form t₀, 0)) (z n))) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n => C * |t n - t₀|) (.of_forall fun n => Real.sqrt_nonneg _)
      ((ht.eventually hC).mono fun n h => h (x n) (hx n)) ?_
    simpa using ((ht.sub_const t₀).abs).const_mul C
  obtain ⟨φ, hφ, g, hg, hco, x₀, hx₀, hx₀', hlim⟩ :=
    SeibergWitten.FlowAsymptotics.exists_tendsto_of_tendsto_gradient (hu t₀) (hu0 t₀) hb hz h1
  refine ⟨φ, hφ, g, hg, x₀, hx₀, fun k => ?_⟩
  set w : ℕ → MonopoleFloer.Field Y := fun n =>
    gaugeField (P.isLocalFrameOn (t (φ n))) (u (t (φ n))) (g n) (x (φ n))
  set y : ℕ → MonopoleFloer.Field Y := fun n => gaugeField he (u t₀) (g n) (z (φ n))
  have hy (n : ℕ) : IsSmoothField (y n) := isSmoothField_gaugeField (hn t₀) (hg n) (hz (φ n))
  have hwy (n : ℕ) : P.transfer (t (φ n)) t₀ (w n) = y n := transfer_gaugeField (g n)
  have hyw (n : ℕ) : P.transfer t₀ (t (φ n)) (y n) = w n := by
    rw [← hwy, transfer_transfer, transfer_self]
  have hw (n : ℕ) : IsStationary (P.isLocalFrameOn (t (φ n))) (u (t (φ n)))
      (fun _ => (P.form (t (φ n)), 0)) (w n) :=
    IsStationary.gaugeField (P.datum (t (φ n))).isTame (hu0 _) (hn _) (hg n) (hx (φ n))
  have htφ : Tendsto (fun n => t (φ n)) atTop (𝓝 t₀) := ht.comp hφ.tendsto_atTop
  have hS {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (extendedSection (0, x)) :=
    contMDiff_extendedSection ⟨contMDiff_const, hx⟩
  have hsub (x x' : MonopoleFloer.Field Y) : extendedSection (0, x) - extendedSection (0, x') =
      extendedSection (0, x - x') := by rw [← map_sub, Prod.mk_sub_mk, sub_zero]
  have h2 : Tendsto (fun n => jetNorm (P.frame t₀) 1
      (extendedSection (0, y n) - extendedSection (0, x₀))) atTop (𝓝 0) := by
    obtain ⟨A, hA⟩ := exists_jetNorm_extendedSection_le he 1
    refine squeeze_zero (fun n => jetNorm_nonneg _ _) (fun n => ?_)
      (by simpa using hlim.const_mul A)
    rw [hsub]
    exact hA _ ⟨(hy n).1.sub hx₀.smooth.1, (hy n).2.sub hx₀.smooth.2⟩
  have h3 : Tendsto (fun n => jetNorm (P.frame t₀) 1
      (extendedSection (0, w n) - extendedSection (0, y n))) atTop (𝓝 0) := by
    set M := jetNorm (P.frame t₀) 1 (extendedSection (0, x₀)) + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (jetNorm_nonneg _ _) one_pos
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (jetNorm_nonneg _ _),
      fun ε hε => ?_⟩
    filter_upwards [htφ.eventually (P.eventually_jetNorm_transfer_sub_le t₀ 1
      (ε := ε / 2 / M) (by positivity)), h2.eventually_le_const one_pos] with n h3 h4
    have h5 := h3 (y n) (hy n)
    rw [hyw] at h5
    have h6 := jetNorm_add_le he 1 (u := extendedSection (0, y n) - extendedSection (0, x₀))
      ((hS (hy n)).sub (hS hx₀.smooth)) (hS hx₀.smooth)
    rw [sub_add_cancel] at h6
    refine (h5.trans (mul_le_mul_of_nonneg_left (h6.trans (by linarith : _ ≤ M))
      (by positivity))).trans_lt ?_
    rw [div_mul_cancel₀ _ hM.ne']
    linarith
  have h4 := tendsto_jetNorm_sub_of_quadratic he isCliffordSystem_sliceSymbol
    (contMDiff_sliceTerm (he := he) (x := 0) (hu t₀) (hu0 t₀) ⟨contMDiff_const, contMDiff_const⟩)
    (contMDiff_quadraticTerm (hn t₀)) (l := atTop) (v := fun n => extendedSection (0, w n))
    (fun n => hS (hw n).smooth) (hS hx₀.smooth) (fun k ε hε => ?_) ?_ k
  · obtain ⟨A, hA⟩ := exists_fieldNorm_symm_le (P.isLocalFrameOn 0) k
    obtain ⟨B, hB, hB'⟩ := Cylinder.exists_jetNorm_le_of_frames (V := SpinorPair) he
      (P.isLocalFrameOn 0) k
    refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => ?_)
      (by simpa using h4.const_mul (|A| * B))
    have h5 := hS (x := w n - x₀)
      ⟨(hw n).smooth.1.sub hx₀.smooth.1, (hw n).smooth.2.sub hx₀.smooth.2⟩
    have h6 := hA _ h5
    rw [LinearEquiv.symm_apply_apply] at h6
    rw [hsub, mul_assoc]
    exact h6.trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (jetNorm_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left (hB' _ h5) (abs_nonneg A)))
  · filter_upwards [htφ.eventually (P.eventually_jetNorm_gradient_le t₀ k hε)] with n h5
    refine (le_of_eq (congrArg _ (funext fun p => ?_))).trans (h5 (w n) (hw n)
      ((congrArg _ (hwy n)).trans (hco n)))
    have h6 := extendedSection_gradient_eq (hn t₀) (P.form t₀) (hw n).smooth p
    have h7 := extendedSection_gradient_eq (hn t₀) (P.form t₀) hx₀.smooth p
    rw [hx₀', hx₀.gradient_eq_zero, show extendedSection (0, 0) p = 0 from
      congrFun (map_zero extendedSection) p] at h7
    exact (congrArg _ (eq_neg_of_add_eq_zero_left h7.symm)).trans
      ((sub_neg_eq_add _ _).trans h6.symm)
  · refine squeeze_zero (fun n => jetNorm_nonneg _ _) (fun n => ?_) (by simpa using h3.add h2)
    have h5 := jetNorm_add_le he 1 (u := extendedSection (0, w n) - extendedSection (0, y n))
      (v := extendedSection (0, y n) - extendedSection (0, x₀)) ((hS (hw n).smooth).sub (hS (hy n)))
      ((hS (hy n)).sub (hS hx₀.smooth))
    rwa [sub_add_sub_cancel] at h5

end DataPath

end FurtherProofs.MonopoleKnot
