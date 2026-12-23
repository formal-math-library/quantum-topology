/-
Gauge transformations of the data of a good path of frames and gradients.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPath
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal

/-!
# Gauge covariance along a path of frames

For covariant gradients the linearised operator along a path of frames is covariant under gauge
transformations constant in time, acting through the frame of each time.  So a transform of a
solution without kernel has none, and the value of a pair of connections does not change when
both move by one gauge transformation.

* `FarTopology.InstantonClosed.pathLinearization_gaugeTransform`: covariance.
* `FarTopology.InstantonClosed.kernel_pathLinearization_gaugeTransform_eq_zero`: no kernel.
* `FarTopology.InstantonClosed.pathValue_gaugeTransform`: the value.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {g : M → ℍ[ℝ]} {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}

/-- The derivative of a covariant gradient along a path of frames is covariant. -/
theorem deriv_pathGradient_gaugeTransform (hg : g ∈ gaugeGroup M)
    (hG : ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    (t : ℝ) {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) (a : Fin 3) (x : M) :
    deriv (fun s : ℝ => pathGradient e F G t
        (gaugeTransform (F t) g A + s • (fun a x => star (g x) * b a x * g x : Form M)) a x) 0 =
      star (g x) * deriv (fun s : ℝ => pathGradient e F G t (A + s • b) a x) 0 * g x := by
  have hs : ∀ s : ℝ, gaugeTransform (F t) g A +
      s • (fun a x => star (g x) * b a x * g x : Form M) =
      gaugeTransform (F t) g (A + s • b) := fun s => by
    funext a x
    simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, Pi.add_apply, Pi.smul_apply,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    abel
  simp only [hs, fun s : ℝ => pathGradient_gaugeTransform (F := F) hG t (hA.add (hb.smul s))]
  exact deriv_mul_mul_of_inverse (mul_star_of_mem_gaugeGroup hg x)
    (mul_star_of_mem_gaugeGroup hg x) _ _

/-- **The linearised operator along a path of frames is covariant.** -/
theorem pathLinearization_gaugeTransform (hg : g ∈ gaugeGroup M)
    (hG : ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) {u : PairPath M}
    (hu : ∀ t, IsSmoothPair (u t)) :
    pathLinearization e F G (fun t => gaugeTransform (F t) g (A t)) (gaugeConj g u) =
      gaugeConj g (pathLinearization e F G A u) := by
  have hinv := inv_eq_star_of_mem_gaugeGroup hg
  have hd : ∀ (f : ℝ → ℍ[ℝ]) (x : M) (t : ℝ),
      deriv (fun s => star (g x) * f s * g x) t = star (g x) * deriv f t * g x := fun f x t =>
    deriv_mul_mul_of_inverse (mul_star_of_mem_gaugeGroup hg x) (mul_star_of_mem_gaugeGroup hg x) f t
  funext t
  simp only [pathLinearization, pathOperatorAt, gaugeConj, hinv, timeDeriv, hd]
  rw [extendedHessian_gaugeTransform (F t) hg (A t) (hu t), matForm_conj]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [mul_add, add_mul, mul_sub, sub_mul]
  · simp [deriv_pathGradient_gaugeTransform hg hG t (hA t) (hu t).2.2, mul_add, add_mul,
      mul_sub, sub_mul]

/-- **A transform of a solution without kernel has none.** -/
theorem kernel_pathLinearization_gaugeTransform_eq_zero [CompactSpace M] (hg : g ∈ gaugeGroup M)
    (hG : ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (h : ∀ u ∈ sections e, pathLinearization e F G A u = 0 → u = 0) :
    ∀ u ∈ sections e,
      pathLinearization e F G (fun t => gaugeTransform (F t) g (A t)) u = 0 → u = 0 := by
  intro u hu hu0
  have hi := inv_eq_star_of_mem_gaugeGroup hg
  have hsg := star_mem_gaugeGroup hg
  have hi' := inv_eq_star_of_mem_gaugeGroup hsg
  have h1 := mul_star_of_mem_gaugeGroup hg
  have h2 := star_mul_of_mem_gaugeGroup hg
  set v := gaugeConj (fun x => star (g x)) u with hv
  have hvu : gaugeConj g v = u := by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp only [hv, gaugeConj, hi, hi', star_star, ← mul_assoc, h2, one_mul] <;>
      rw [mul_assoc, h2, mul_one]
  have hv0 : pathLinearization e F G A v = 0 := by
    have hc := pathLinearization_gaugeTransform (F := F) hg hG hA
      (isSmoothPair_of_mem_sections (gaugeConj_mem_sections hsg hu))
    rw [← hv, hvu, hu0] at hc
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simpa [gaugeConj, hi, left_ne_zero_of_mul_eq_one (h1 x),
        right_ne_zero_of_mul_eq_one (h1 x)] using congrFun (congrArg Prod.fst (congrFun hc t)) x
    · simpa [gaugeConj, hi, left_ne_zero_of_mul_eq_one (h1 x),
        right_ne_zero_of_mul_eq_one (h1 x)] using
        congrFun (congrFun (congrArg Prod.snd (congrFun hc t)) a) x
  rw [← hvu, h v (gaugeConj_mem_sections hsg hu) hv0]
  funext t
  exact Prod.ext (funext fun x => by simp [gaugeConj]) (funext fun a => funext fun x => by
    simp [gaugeConj])

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {P : PerturbationFamily e} {π : P.Element} {f : Form M → ℝ}

/-- **The value does not change** when both connections move by one gauge transformation. -/
theorem pathValue_gaugeTransform
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hg : g ∈ gaugeGroup M) {p q : Form M} (hp : IsConnection p) (hq : IsConnection q) :
    pathValue P π f (gaugeTransform e g p) (gaugeTransform e g q) = pathValue P π f p q := by
  simp only [pathValue, hinv g hg _ hp, hinv g hg _ hq,
    perturbedChernSimons_gaugeTransform P π hp hg, perturbedChernSimons_gaugeTransform P π hq hg,
    add_sub_add_right_eq_sub]

end FarTopology.InstantonClosed

end
