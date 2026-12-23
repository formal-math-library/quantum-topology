/-
Products of a two-form with two-forms that tend to a graph.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.WeakGraph
import Canon.Lemmas.SeibergWitten.MovingPath.WedgeIntegral

/-!
# Weak convergence to a graph in coordinates

Let thick curves tend to a graph in holomorphic coordinates of the product of the line with a
three-manifold. Then the integrals of their two-forms against a two-form with support in the
coordinates tend to the integral of this form over the graph.

## Main result

* `SeibergWitten.MovingPath.PathForm.tendsto_integral_wedge`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Set Topology
open SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath.PathForm

/-- The exterior product as a sum of six products. -/
private theorem exists_wedgePairing_eq_sum : ∃ (s : Fin 6 → ℝ) (u v u' v' : Fin 6 → ℂ × ℂ),
    ∀ S T, wedgePairing S T = ∑ i, s i * (S (u i) (v i) * T (u' i) (v' i)) :=
  ⟨![1, -1, 1, 1, -1, 1], ![(1, 0), (1, 0), (1, 0), (I, 0), (I, 0), (0, 1)],
    ![(I, 0), (0, 1), (0, I), (0, 1), (0, I), (0, I)],
    ![(0, 1), (I, 0), (I, 0), (1, 0), (1, 0), (1, 0)],
    ![(0, I), (0, I), (0, 1), (0, I), (0, 1), (I, 0)], fun S T => by
      simp [wedgePairing, Fin.sum_univ_six]
      ring⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The exterior product with the two-form of a complex line is the value on the line. -/
private theorem wedgePairing_graph (θ : PathForm Y) (p : ℝ × Y)
    (L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)) (d : ℂ) :
    wedgePairing (fun u v => θ.apply he p (L u) (L v))
      (fun u v => (conj (u.2 - d * u.1) * (v.2 - d * v.1)).im) =
        θ.apply he p (L (1, d)) (L (I, d * I)) := by
  let c := (he.toBasisAt (mem_univ p.2)).equivFun.toLinearMap ∘ₗ
    LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let S : ℂ × ℂ → ℂ × ℂ → ℝ := fun u v => (L u).1 * (θ.1 p.1 p.2 ⬝ᵥ c (L v)) -
    (L v).1 * (θ.1 p.1 p.2 ⬝ᵥ c (L u)) + θ.2 p.1 p.2 ⬝ᵥ (c (L u) ⨯₃ c (L v))
  have hS (u v : ℂ × ℂ) : θ.apply he p (L u) (L v) = S u v := rfl
  have h0 (u v : ℂ × ℂ) : S u v = -S v u := by
    simp only [S, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    ring
  have h1 (u v w : ℂ × ℂ) (a : ℝ) : S (u + a • v) w = S u w + a * S v w := by
    simp only [S, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val, map_add, map_smul,
      Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 (u v w : ℂ × ℂ) (a : ℝ) : S w (u + a • v) = S w u + a * S w v := by
    rw [h0, h1, h0 w u, h0 w v]
    ring
  have h3 : ((1, d) : ℂ × ℂ) = (1, 0) + d.re • (0, 1) + d.im • (0, I) := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp
  have h4 : ((I, d * I) : ℂ × ℂ) = (I, 0) + d.re • (0, I) + (-d.im) • (0, 1) := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp
  have h5 (u : ℂ × ℂ) : S u u = 0 := by linarith [h0 u u]
  simp only [hS, h3, h4, h1, h2, h5, h0 (0, 1) (I, 0), h0 (0, I) (I, 0), h0 (0, I) (0, 1),
    wedgePairing]
  simp
  ring

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Weak convergence to a graph** in holomorphic coordinates. -/
theorem tendsto_integral_wedge {w : Y → Fin 3 → ℝ} {V W : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y}
    (hV : IsOpen V) (hΦ : IsBox (leftMul he w) V Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ))
    (hVW : V ⊆ W) (hW : IsOpen W) (hb : Bornology.IsBounded W) {Z : ℕ → Set (ℂ × ℂ)}
    {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {f : ℂ × ℂ → ℂ}
    (h : TendstoZeros V Z (fun n => boxForm Φ (τ n)) f) {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ}
    {ε : ℕ → ℝ} (hτ : ∀ᶠ n in atTop, IsThickCurve J K (ε n) W (Z n) (boxForm Φ (τ n)) ∧
      ∫ p in W, ‖boxForm Φ (τ n) p‖ ≤ K)
    {D : Set ℂ} (hD : IsOpen D) {y : ℂ → ℂ} (hy : DifferentiableOn ℂ y D)
    (hf : ∀ p ∈ V, p.1 ∈ D ∧ (p.2 ≠ y p.1 → f p ≠ 0) ∧
      (p.2 = y p.1 → analyticOrderAt (fun w => f (p.1, w)) p.2 = 1))
    {θ : PathForm Y} (hθ : θ.IsTest) (hs : θ.closedSupport ⊆ Φ '' V) :
    IntegrableOn (fun x => θ.apply he (Φ (x, y x)) (boxDeriv Φ (x, y x) (1, deriv y x))
        (boxDeriv Φ (x, y x) (I, deriv y x * I))) {x | (x, y x) ∈ V} ∧
      Tendsto (fun n => ∫ p : ℝ × Y, θ.wedge (.ofForm e (τ n)) p.1 p.2
        ∂(volume.prod (frameVolume e))) atTop (𝓝 (∫ x in {x | (x, y x) ∈ V}, θ.apply he
          (Φ (x, y x)) (boxDeriv Φ (x, y x) (1, deriv y x))
            (boxDeriv Φ (x, y x) (I, deriv y x * I)))) := by
  obtain ⟨s, u, v, u', v', hsum⟩ := exists_wedgePairing_eq_sum
  let A (p u v : ℂ × ℂ) : ℝ := θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v)
  let T (x : ℂ) (u v : ℂ × ℂ) : ℝ := (conj (u.2 - deriv y x * u.1) * (v.2 - deriv y x * v.1)).im
  let g (i : Fin 6) : ℂ × ℂ → ℝ := V.indicator fun p => A p (u i) (v i)
  have hL : IsCompact (hΦ.chart hV '' θ.closedSupport) :=
    hθ.isCompact_closedSupport.image_of_continuousOn ((hΦ.chart hV).continuousOn.mono hs)
  have hLV : hΦ.chart hV '' θ.closedSupport ⊆ V :=
    image_subset_iff.2 fun x hx => (hΦ.chart hV).map_source (hs hx)
  set L := hΦ.chart hV '' θ.closedSupport
  have hg0 (i : Fin 6) (p) (hp : p ∉ L) : g i p = 0 := by
    refine indicator_apply_eq_zero.2 fun hpV => apply_eq_zero he (fun h => hp ⟨Φ p, h, ?_⟩) _ _
    exact (hΦ.chart hV).right_inv hpV
  have hgt (i : Fin 6) : tsupport (g i) ⊆ V :=
    (closure_minimal (fun p hp => not_imp_comm.1 (hg0 i p) hp) hL.isClosed).trans hLV
  have hg (i : Fin 6) : Continuous (g i) := ((continuousOn_apply he hV hΦ.contMDiffOn hθ
    (u i) (v i)).congr fun p hp => indicator_of_mem hp _).continuous_of_tsupport_subset hV (hgt i)
  have hlim (i : Fin 6) := h.tendsto_integral_graph hV hVW hW hb hτ hD hy hf (hg i)
    (.intro hL (hg0 i)) (hgt i) (u' i) (v' i)
  have hED : {x | (x, y x) ∈ V} ⊆ D := fun x hx => (hf _ hx).1
  have hyD : ContinuousOn (fun x => (x, y x)) D := continuousOn_id.prodMk hy.continuousOn
  have hE : IsOpen {x | (x, y x) ∈ V} := by
    have h1 : IsOpen (D ∩ {x | (x, y x) ∈ V}) := hyD.isOpen_inter_preimage hD hV
    rwa [inter_eq_right.2 hED] at h1
  have hi (i : Fin 6) : IntegrableOn (fun x => g i (x, y x) * T x (u' i) (v' i)) D := by
    have h1 : Prod.fst '' L ⊆ D := image_subset_iff.2 fun p hp => (hf p (hLV hp)).1
    have h2 (w : ℂ × ℂ) : ContinuousOn (fun x => w.2 - deriv y x * w.1) D :=
      continuousOn_const.sub ((hy.deriv hD).continuousOn.mul continuousOn_const)
    refine IntegrableOn.of_forall_sdiff_eq_zero (((((hg i).comp_continuousOn hyD).mul
      (continuous_im.comp_continuousOn ((continuous_conj.comp_continuousOn (h2 _)).mul
        (h2 _)))).mono h1).integrableOn_compact (hL.image continuous_fst)) hD.measurableSet
      fun x hx => ?_
    rw [hg0 i _ fun h => hx.2 ⟨_, h, rfl⟩, zero_mul]
  have hG (x) (hx : (x, y x) ∈ V) : ∑ i, s i * (g i (x, y x) * T x (u' i) (v' i)) =
      θ.apply he (Φ (x, y x)) (boxDeriv Φ (x, y x) (1, deriv y x))
        (boxDeriv Φ (x, y x) (I, deriv y x * I)) := by
    rw [← wedgePairing_graph, hsum]
    exact Finset.sum_congr rfl fun i _ => by rw [show g i (x, y x) = _ from indicator_of_mem hx _]
  have hGi : IntegrableOn (fun x => ∑ i, s i * (g i (x, y x) * T x (u' i) (v' i))) D :=
    integrable_finsetSum _ fun i _ => (hi i).const_mul (s i)
  refine ⟨(hGi.mono_set hED).congr_fun hG hE.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun hE.measurableSet hG,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hED fun x hx => ?_,
    integral_finsetSum _ fun i _ => (hi i).const_mul (s i)]
  · simp only [integral_const_mul]
    refine (tendsto_finsetSum _ fun i _ => (hlim i).const_mul (s i)).congr' ?_
    filter_upwards [hτ] with n ⟨hn, _⟩
    have hn := hn.contDiffOn.continuousOn.mono hVW
    rw [integral_wedge_eq he hV hΦ hθ hs hn]
    have hm (i : Fin 6) (p : ℂ × ℂ) : g i p * boxForm Φ (τ n) p ![u' i, v' i] =
        V.indicator (fun p => A p (u i) (v i) * boxForm Φ (τ n) p ![u' i, v' i]) p :=
      (indicator_mul_left V (fun p => A p (u i) (v i))
        fun p => boxForm Φ (τ n) p ![u' i, v' i]).symm
    have hgi (i : Fin 6) : IntegrableOn
        (fun p => A p (u i) (v i) * boxForm Φ (τ n) p ![u' i, v' i]) V := by
      rw [← integrable_indicator_iff hV.measurableSet, ← funext (hm i)]
      refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := L) (((hg i).continuousOn.mul
        ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![u' i, v' i]).continuous.comp_continuousOn
          (hn.mono hLV))).integrableOn_compact hL) fun p hp => ?_
      rw [hg0 i p hp, zero_mul]
    simp only [hsum]
    rw [integral_finsetSum _ fun i _ => (hgi i).const_mul (s i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hm, integral_const_mul, integral_indicator hV.measurableSet]
  · exact Finset.sum_eq_zero fun i _ => by
      rw [show g i (x, y x) = 0 from indicator_of_notMem (s := V) hx.2 _, zero_mul, mul_zero]

end SeibergWitten.MovingPath.PathForm
