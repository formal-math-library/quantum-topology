/-
Connections carried by isomorphisms of bundles over an open set.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Transport
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance

/-!
# Connections carried by isomorphisms over an open set

Let two bifold bundles be isomorphic over an open set.  A connection on the first is carried to a
form which has the law of a connection on the second over the open set.  The difference to a
connection on the second bundle, times a function with support in the regular part of the open set,
is a one-form.

## Main definitions

* `WebFoams.IsBundleIsoOver`: isomorphisms over a set.

## Main results

* `WebFoams.IsBundleIsoOver.isOneForm_smul_sub`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis
open GaugeAnalysis.Marking (carriedForm)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- Over the set `V` the rotations `τ` of the frames are an isomorphism from the bundle `P` to the
bundle `Q`. -/
structure IsBundleIsoOver (P Q : BifoldBundle A) (V : Set M) (τ : FrameZeroForm A) : Prop where
  contDiffOn i : ContDiffOn ℝ ∞ (τ i) (A.domain i ∩ A.chart i ⁻¹' V)
  isRotation {i x} : x ∈ A.domain i → A.chart i x ∈ V → IsRotation (τ i x)
  transition_mul {i j x y} : A.IsRegularPoint i x → A.IsRegularPoint j y →
    A.chart i x = A.chart j y → A.chart i x ∈ V →
      Q.transition i j x y * τ i x = τ j y * P.transition i j x y

/-- The algebra of the law. -/
private theorem law_aux {R : Type*} [Ring R] {h k s s' t t' X Y b ds dh dk : R} (hs : s * s' = 1)
    (ht : t' * t = 1) (e : h * s = t * k) (e1 : X * k = k * b - dk)
    (e2 : dh * s + h * ds = Y * k + t * dk) :
    (t * X - Y) * t' * h = h * ((s * b - ds) * s') - dh := by
  have h1 : t' * h = k * s' := by
    calc t' * h = t' * (h * s) * s' := by rw [mul_assoc, mul_assoc, hs, mul_one]
      _ = k * s' := by rw [e, ← mul_assoc, ht, one_mul]
  calc (t * X - Y) * t' * h = (t * (X * k) - Y * k) * s' := by
        rw [mul_assoc, h1]
        noncomm_ring
    _ = (t * k * b - (Y * k + t * dk)) * s' := by
        rw [e1]
        noncomm_ring
    _ = h * ((s * b - ds) * s') - dh * (s * s') := by
        rw [← e, ← e2]
        noncomm_ring
    _ = _ := by rw [hs, mul_one]

namespace IsBundleIsoOver

variable {P Q : BifoldBundle A} {V : Set M} {τ : FrameZeroForm A} {B B' : FrameOneForm A}
  {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n} {r : Coord n} {χ : M → ℝ}

/-- The part of a chart over an open set is open. -/
private theorem isOpen_over (hV : IsOpen V) (i : A.Index) :
    IsOpen (A.domain i ∩ A.chart i ⁻¹' V) :=
  (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hV

theorem contDiffAt (h : IsBundleIsoOver P Q V τ) (hV : IsOpen V) (hr : r ∈ A.domain i)
    (hrV : A.chart i r ∈ V) : ContDiffAt ℝ ∞ (τ i) r :=
  (h.contDiffOn i).contDiffAt ((isOpen_over hV i).mem_nhds ⟨hr, hrV⟩)

/-- The carried form is smooth. -/
theorem contDiffOn_carriedForm (h : IsBundleIsoOver P Q V τ) (hV : IsOpen V)
    (hB : P.IsConnection B) (i : A.Index) (μ : Fin n) :
    ContDiffOn ℝ ∞ (fun x => carriedForm τ B i x μ) (A.domain i ∩ A.chart i ⁻¹' V) :=
  ((((h.contDiffOn i).mul ((hB.1 i μ).mono inter_subset_left)).sub
    (((h.contDiffOn i).fderiv_of_isOpen (isOpen_over hV i) le_rfl).clm_apply contDiffOn_const)).mul
      ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn (h.contDiffOn i))).congr
        fun _ hx => if_pos hx.1

/-- The carried form is skew. -/
theorem star_carriedForm (h : IsBundleIsoOver P Q V τ) (hV : IsOpen V) (hB : P.IsConnection B)
    (hr : r ∈ A.domain i) (hrV : A.chart i r ∈ V) (μ : Fin n) :
    star (carriedForm τ B i r μ) = -carriedForm τ B i r μ := by
  have h1 := Marking.pderiv_star_rotation ((h.contDiffAt hV hr hrV).differentiableAt (by simp))
    (eventually_of_mem ((isOpen_over hV i).mem_nhds ⟨hr, hrV⟩) fun t ht =>
      h.isRotation ht.1 ht.2) μ
  have h2 := mul_star_of_isRotation (h.isRotation hr hrV)
  rw [pderiv_star] at h1
  simp only [carriedForm, if_pos hr]
  rw [star_mul, star_star, star_sub_end3, star_mul, hB.2.2.1, h1]
  simp only [mul_sub, sub_mul, mul_neg_end3, neg_mul_end3, ← mul_assoc, h2, one_mul, neg_sub]
  abel

/-- **The carried form has the law of a connection.** -/
theorem carriedForm_law (h : IsBundleIsoOver P Q V τ) (hV : IsOpen V) (hB : P.IsConnection B)
    (hl : A.IsLift i j U ψ) (hr : r ∈ U) (hf : IsFree (A.axes i) r) (hrV : A.chart i r ∈ V)
    (μ : Fin n) : (∑ ν, jacobian ψ r ν μ • carriedForm τ B j (ψ r) ν) * Q.transition i j r (ψ r) =
      Q.transition i j r (ψ r) * carriedForm τ B i r μ -
        pderiv μ (fun t => Q.transition i j t (ψ t)) r := by
  obtain ⟨k, hk, hke⟩ := exists_frameChange P hl hr hf
  obtain ⟨g, hg, hge⟩ := exists_frameChange Q hl hr hf
  have hri := hl.2.1 hr
  have hrj := hl.2.2.1 hr
  have hc := hl.2.2.2.2 r hr
  have hjV : A.chart j (ψ r) ∈ V := hc ▸ hrV
  have hψ : ContDiffAt ℝ ∞ ψ r := hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)
  have hi := h.contDiffAt hV hri hrV
  have hj := h.contDiffAt hV hrj hjV
  have hjψ : ContDiffAt ℝ ∞ (fun y => τ j (ψ y)) r := hj.comp r hψ
  have e : (fun y => g y * τ i y) =ᶠ[𝓝 r] fun y => τ j (ψ y) * k y := by
    filter_upwards [hke, hge, (isOpen_over hV i).mem_nhds ⟨hri, hrV⟩] with y hy hy' hyV
    have h1 := hl.2.2.2.2 y hy.1
    rw [hy.2.2, hy'.2.2]
    refine h.transition_mul ⟨hyV.1, hy.2.1⟩ ⟨hl.2.2.1 hy.1, not_not.1 fun h2 => ?_⟩ h1.symm hyV.2
    exact (A.chart_mem_iff i y hyV.1).1 (h1 ▸ (A.chart_mem_iff j _ (hl.2.2.1 hy.1)).2 h2) hy.2.1
  have e2 := pderiv_congr (μ := μ) e
  rw [pderiv_mul (hg.differentiableAt (by simp)) (hi.differentiableAt (by simp)),
    pderiv_mul (hjψ.differentiableAt (by simp)) (hk.differentiableAt (by simp)),
    pderiv_comp (hj.differentiableAt (by simp)) (hψ.differentiableAt (by simp))] at e2
  have e3 := law_aux (mul_star_of_isRotation (h.isRotation hri hrV)) (h.isRotation hrj hjV).1
    e.self_of_nhds (connection_law hB hl hke μ) e2
  simp only [carriedForm, if_pos hri, if_pos hrj]
  rw [← pderiv_congr (hge.mono fun y hy => hy.2.2), ← hge.self_of_nhds.2.2, ← e3]
  refine congrArg (· * g r) ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [mul_smul_end3, ← smul_sub_end3, smul_mul_end3]

/-- **The difference to a connection, cut off, is a one-form.** -/
theorem isOneForm_smul_sub (h : IsBundleIsoOver P Q V τ) (hV : IsOpen V) (hB : P.IsConnection B)
    (hB' : Q.IsConnection B') (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (h0 : tsupport χ ⊆ V \ S) :
    Q.IsOneForm fun i x μ => χ (A.chart i x) • (carriedForm τ B i x μ - B' i x μ) := by
  have h1 {p : M} (hp : p ∉ V) : χ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (h0 h).1
  refine ⟨fun i μ x hx => ContDiffAt.contDiffWithinAt ?_, fun i x hx => ?_, fun i x μ => ?_,
    fun i j U ψ hl r hr hf μ => ?_⟩
  · by_cases hxV : A.chart i x ∈ tsupport χ
    · have hf : IsFree (A.axes i) x := not_not.1 fun h2 =>
        (h0 hxV).2 ((A.chart_mem_iff i x hx).2 h2)
      have h2 : ContDiffAt ℝ ∞ (fun x => χ (A.chart i x)) x :=
        (hχ.contMDiffAt.comp x (A.contMDiffAt_chart i x hx hf)).contDiffAt
      exact h2.smul (((h.contDiffOn_carriedForm hV hB i μ).contDiffAt
        ((isOpen_over hV i).mem_nhds ⟨hx, (h0 hxV).1⟩)).sub
          ((hB'.1 i μ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)))
    · refine (contDiffAt_const (c := (0 : End3))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_over (isClosed_tsupport χ).isOpen_compl i).mem_nhds ⟨hx, hxV⟩]
        with y hy
      rw [image_eq_zero_of_notMem_tsupport hy.2, zero_smul_end3]
  · funext μ
    simp [carriedForm, if_neg hx, hB'.2.1 i x hx]
  · beta_reduce
    by_cases hxV : A.chart i x ∈ V
    · have h2 : star (carriedForm τ B i x μ - B' i x μ) = -(carriedForm τ B i x μ - B' i x μ) := by
        by_cases hx : x ∈ A.domain i
        · rw [star_sub_end3, h.star_carriedForm hV hB hx hxV, hB'.2.2.1]
          abel
        · simp [carriedForm, if_neg hx, hB'.2.1 i x hx, star_zero_end3]
      rw [star_smul_end3, h2]
      exact smul_neg _ _
    · rw [h1 hxV, zero_smul_end3, star_zero_end3]
      exact neg_zero.symm
  · have h2 : χ (A.chart i r) • ((∑ ν, jacobian ψ r ν μ • (carriedForm τ B j (ψ r) ν -
        B' j (ψ r) ν)) * Q.transition i j r (ψ r)) =
          χ (A.chart i r) • (Q.transition i j r (ψ r) * (carriedForm τ B i r μ - B' i r μ)) := by
      by_cases hrV : A.chart i r ∈ V
      · have e := h.carriedForm_law hV hB hl hr hf hrV μ
        have e' := hB'.2.2.2 i j U ψ hl r hr hf μ
        simp only [smul_sub, Finset.sum_sub_distrib, sub_mul, mul_sub, e, e']
        abel_nf
      · rw [h1 hrV, zero_smul_end3, zero_smul_end3]
    rw [← smul_mul_end3, ← mul_smul_end3, Finset.smul_sum] at h2
    simp only [hl.2.2.2.2 r hr, ← h2, smul_comm (χ (A.chart i r))]

end IsBundleIsoOver

end WebFoams
