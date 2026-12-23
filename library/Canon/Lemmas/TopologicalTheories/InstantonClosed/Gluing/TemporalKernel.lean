/-
The linearised operator in the temporal gauge.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathNonlinearMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace

/-!
# The linearised operator in the temporal gauge

A family of gauge transformations with `∂u/∂t = -γ u` conjugates the linearised operator along
`B`, with the bracket with `γ` added, to the one along the transform of `B`, each time in its
frame.  So a decaying section that solves the equation near a path gives a solution of
interpolating data of index one, as soon as that operator at the sum of the path and the section
has one line of decaying kernel.

* `FarTopology.InstantonClosed.pathLinearization_temporal`: the conjugation.
* `FarTopology.InstantonClosed.timeConj_star_cancel`: its inverse.
* `FarTopology.InstantonClosed.kernelLine_temporal_iff`: one line of kernel in both gauges.
* `FarTopology.InstantonClosed.exists_isIndexOneSolution_of_section`: the solution of index one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}

/-- Conjugation of a path of pairs by a family of gauge transformations. -/
def timeConj (u : ℝ → M → ℍ[ℝ]) (w : PairPath M) : PairPath M := fun t => gaugeConj (u t) w t

/-- The bracket of a path of pairs with a path of functions. -/
def timeBracket (γ : ℝ → M → ℍ[ℝ]) (w : PairPath M) : PairPath M :=
  fun t => (fun x => ⁅γ t x, (w t).1 x⁆, fun a x => ⁅γ t x, (w t).2 a x⁆)

/-- **The linearised operator in the temporal gauge.** -/
theorem pathLinearization_temporal
    (hG : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {B : ℝ → Form M} (hB : ∀ t, IsConnection (B t)) {γ u : ℝ → M → ℍ[ℝ]}
    (hγre : ∀ t x, (γ t x).re = 0) (hug : ∀ t, u t ∈ gaugeGroup M)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) {w : PairPath M}
    (hw1 : IsSmoothFamily fun t => (w t).1) (hw2 : ∀ a, IsSmoothFamily fun t => (w t).2 a)
    (hw : ∀ t, IsSmoothPair (w t)) :
    pathLinearization e F G (fun t => gaugeTransform (F t) (u t) (B t)) (timeConj u w) =
      timeConj u (pathLinearization e F G B w + timeBracket γ w) := by
  funext t
  have hinv : ∀ s x, (u s x)⁻¹ = star (u s x) := fun s => inv_eq_star_of_mem_gaugeGroup (hug s)
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hd : ∀ {f : ℝ → M → ℍ[ℝ]}, IsSmoothFamily f → ∀ x,
      deriv (fun s => star (u s x) * f s x * u s x) t =
        star (u t x) * (deriv (fun s => f s x) t + ⁅γ t x, f t x⁆) * u t x := fun {f} hf x => by
    have hs : HasDerivAt (fun s => star (u s x)) (star (-γ t x * u t x)) t := by
      simpa [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt t (hud t x)
    rw [show deriv (fun s => star (u s x) * f s x * u s x) t = _ from
      ((hs.mul ((contDiff_time hf x).differentiable (by simp) t).hasDerivAt).mul (hud t x)).deriv]
    simp only [Pi.mul_apply, Ring.lie_def, StarMul.star_mul, star_neg,
      Quaternion.star_eq_neg.2 (hγre t x), neg_neg, mul_add, add_mul, mul_sub, sub_mul, mul_neg,
      neg_mul, mul_assoc]
    abel
  have hD : ∀ a x, deriv (fun s : ℝ => pathGradient e F G t
        (gaugeTransform (F t) (u t) (B t) +
          s • (fun a x => star (u t x) * (w t).2 a x * u t x : Form M)) a x) 0 =
      star (u t x) * deriv (fun s : ℝ => pathGradient e F G t (B t + s • (w t).2) a x) 0 *
        u t x := fun a x => by
    have hs : ∀ s : ℝ, gaugeTransform (F t) (u t) (B t) +
        s • (fun a x => star (u t x) * (w t).2 a x * u t x : Form M) =
        gaugeTransform (F t) (u t) (B t + s • (w t).2) := fun s => by
      funext a x
      simp only [gaugeTransform, hinv, Pi.add_apply, Pi.smul_apply, mul_add, add_mul,
        mul_smul_comm, smul_mul_assoc]
      abel
    simp only [hs, fun s : ℝ =>
      pathGradient_gaugeTransform (F := F) (hG (u t) (hug t)) t ((hB t).add ((hw t).2.2.smul s))]
    exact deriv_mul_mul_of_inverse (mul_star_of_mem_gaugeGroup (hug t) x)
      (mul_star_of_mem_gaugeGroup (hug t) x) _ _
  simp only [pathLinearization, pathOperatorAt, timeConj, gaugeConj, hinv, timeDeriv]
  rw [extendedHessian_gaugeTransform (F t) (hug t) (B t) (hw t), matForm_conj]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp only [Prod.fst_sub, Prod.fst_add, Pi.sub_apply, Pi.add_apply, hd hw1, timeBracket]
    simp [pathLinearization, pathOperatorAt, timeDeriv, mul_add, add_mul, mul_sub, sub_mul]
    abel
  · simp only [Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply, hd (hw2 a), hD,
      timeBracket]
    simp [pathLinearization, pathOperatorAt, timeDeriv, mul_add, add_mul, mul_sub, sub_mul]
    abel

/-- Conjugation by a family with all derivatives bounded keeps the decaying sections. -/
theorem timeConj_mem_sections {u : ℝ → M → ℍ[ℝ]} (hu : IsSmoothFamily u)
    (hug : ∀ t, u t ∈ gaugeGroup M) (hub : ∀ n, IsFamilyBounded e univ (fun _ => 1) n u)
    {w : PairPath M} (hw : w ∈ sections e) : timeConj u w ∈ sections e := by
  obtain ⟨h1', h2', h3, h4⟩ := hw
  have h1 : IsSmoothFamily fun t => (w t).1 := h1'
  have h2 : ∀ a, IsSmoothFamily fun t => (w t).2 a := h2'
  have hinv : ∀ s x, (u s x)⁻¹ = star (u s x) := fun s => inv_eq_star_of_mem_gaugeGroup (hug s)
  have hs := isSmoothFamily_star hu
  have hsm : ∀ {f : ℝ → M → ℍ[ℝ]}, IsSmoothFamily f →
      IsSmoothFamily fun t x => star (u t x) * f t x * u t x := fun hf =>
    isSmoothFamily_mul (isSmoothFamily_mul hs hf) hu
  obtain ⟨δ, hδ, hb⟩ := (isExpSmall_iff_isFamilyBounded h1 h2).1 h4
  have hexp : ∀ t : ℝ, 0 ≤ Real.exp (-δ * |t|) := fun t => (Real.exp_pos _).le
  have hbd : ∀ {f : ℝ → M → ℍ[ℝ]}, IsSmoothFamily f → ∀ {n},
      IsFamilyBounded e univ (fun t => Real.exp (-δ * |t|)) n f →
      IsFamilyBounded e univ (fun t => Real.exp (-δ * |t|)) n
        fun t x => star (u t x) * f t x * u t x := fun {f} hf {n} hfb =>
    ((((hub n).star hu).mul (fun _ => zero_le_one) hs hf hfb).mul (ψ := fun _ => 1)
      (fun t => by rw [one_mul]; exact hexp t) (isSmoothFamily_mul hs hf) hu (hub n)).mono
        subset_rfl fun t _ => by simp
  have heq : timeConj u w = fun t => (fun x => star (u t x) * (w t).1 x * u t x,
      fun a x => star (u t x) * (w t).2 a x * u t x) :=
    funext fun t => by simp [timeConj, gaugeConj, hinv]
  have hre : ∀ t x (p : ℍ[ℝ]), p.re = 0 → (star (u t x) * p * u t x).re = 0 := fun t x p hp => by
    rw [re_star_mul_mul (star_mul_of_mem_gaugeGroup (hug t) x), hp]
  rw [heq]
  have k1 : IsSmoothFamily fun t x => star (u t x) * (w t).1 x * u t x := hsm h1
  have k2 : ∀ a, IsSmoothFamily fun t x => star (u t x) * (w t).2 a x * u t x := fun a =>
    hsm (h2 a)
  refine ⟨k1, k2, fun t x => ⟨hre t x _ (h3 t x).1, fun a => hre t x _ ((h3 t x).2 a)⟩, ?_⟩
  exact (isExpSmall_iff_isFamilyBounded (u := fun t => ((fun x => star (u t x) * (w t).1 x * u t x),
      fun a x => star (u t x) * (w t).2 a x * u t x)) k1 k2).2
      ⟨δ, hδ, fun n => ⟨hbd h1 (hb n).1, fun a => hbd (h2 a) ((hb n).2 a)⟩⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Conjugation of paths of pairs commutes with scalars. -/
theorem timeConj_smul (u : ℝ → M → ℍ[ℝ]) (r : ℝ) (w : PairPath M) :
    timeConj u (r • w) = r • timeConj u w := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [timeConj, gaugeConj]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Conjugation of paths of pairs is additive. -/
theorem timeConj_add (u : ℝ → M → ℍ[ℝ]) (v w : PairPath M) :
    timeConj u (v + w) = timeConj u v + timeConj u w := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [timeConj, gaugeConj, mul_add, add_mul]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Conjugation of the zero path of pairs is zero. -/
theorem timeConj_zero (u : ℝ → M → ℍ[ℝ]) : timeConj u (0 : PairPath M) = 0 := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [timeConj, gaugeConj]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Conjugation by a family of gauge transformations and by its conjugate are inverse. -/
theorem timeConj_star_cancel {u : ℝ → M → ℍ[ℝ]} (hug : ∀ t, u t ∈ gaugeGroup M) (w : PairPath M) :
    timeConj u (timeConj (fun t x => star (u t x)) w) = w ∧
      timeConj (fun t x => star (u t x)) (timeConj u w) = w := by
  have h1 := fun t => mul_star_of_mem_gaugeGroup (hug t)
  have h2 := fun t => star_mul_of_mem_gaugeGroup (hug t)
  constructor <;>
  · funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [timeConj, gaugeConj, inv_eq_star_of_mem_gaugeGroup (hug t),
        inv_eq_star_of_mem_gaugeGroup (star_mem_gaugeGroup (hug t)), ← mul_assoc, h1 t x, h2 t x,
        mul_assoc _ (u t x) (star (u t x)), mul_assoc _ (star (u t x)) (u t x)]

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The temporal gauge keeps one line of kernel**: of the linearised operator at `B` with the
bracket with `γ` added, and of the one at the transform of `B`. -/
theorem kernelLine_temporal_iff (H : Homotopy P π P' π') {B : ℝ → Form M}
    (hB : ∀ t, IsConnection (B t)) {γ u : ℝ → M → ℍ[ℝ]} (hγre : ∀ t x, (γ t x).re = 0)
    (hu : IsSmoothFamily u) (hug : ∀ t, u t ∈ gaugeGroup M)
    (hub : ∀ n, IsFamilyBounded e univ (fun _ => 1) n u)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) :
    (∃ k ∈ sections e, k ≠ 0 ∧ H.linearizedOperator B k + timeBracket γ k = 0 ∧
      ∀ w ∈ sections e, H.linearizedOperator B w + timeBracket γ w = 0 → ∃ r : ℝ, w = r • k) ↔
    ∃ k ∈ sections e, k ≠ 0 ∧
      H.linearizedOperator (fun t => gaugeTransform (H.frame t) (u t) (B t)) k = 0 ∧
      ∀ w ∈ sections e,
        H.linearizedOperator (fun t => gaugeTransform (H.frame t) (u t) (B t)) w = 0 →
          ∃ r : ℝ, w = r • k := by
  have husg : ∀ t, (fun x => star (u t x)) ∈ gaugeGroup M := fun t => star_mem_gaugeGroup (hug t)
  have husb : ∀ n, IsFamilyBounded e univ (fun _ => 1) n fun t x => star (u t x) := fun n =>
    (hub n).star hu
  set u' : ℝ → M → ℍ[ℝ] := fun t x => star (u t x)
  have hinv : ∀ w : PairPath M, timeConj u (timeConj u' w) = w ∧
      timeConj u' (timeConj u w) = w := timeConj_star_cancel hug
  have hop : ∀ w ∈ sections e,
      (H.linearizedOperator (fun t => gaugeTransform (H.frame t) (u t) (B t)) (timeConj u w) = 0 ↔
        H.linearizedOperator B w + timeBracket γ w = 0) := fun w hw => by
    have h : H.linearizedOperator (fun t => gaugeTransform (H.frame t) (u t) (B t)) (timeConj u w) =
        timeConj u (H.linearizedOperator B w + timeBracket γ w) :=
      pathLinearization_temporal (F := H.frame) (G := H.baseGradient)
        (fun g hg t B hB => baseGradient_gaugeTransform H hg t hB) hB hγre hug hud hw.1 hw.2.1
        (isSmoothPair_of_mem_sections hw)
    rw [h]
    exact ⟨fun h0 => by rw [← (hinv (_ + _)).2, h0, timeConj_zero],
      fun h0 => by rw [h0, timeConj_zero]⟩
  have hto : ∀ w ∈ sections e, timeConj u w ∈ sections e := fun w hw =>
    timeConj_mem_sections hu hug hub hw
  have hfrom : ∀ w ∈ sections e, timeConj u' w ∈ sections e := fun w hw =>
    timeConj_mem_sections (isSmoothFamily_star hu) husg husb hw
  constructor
  · rintro ⟨k, hk, hk0, hkker, hline⟩
    refine ⟨timeConj u k, hto k hk, fun h => hk0 (by rw [← (hinv k).2, h, timeConj_zero]),
      (hop k hk).2 hkker, fun w hw hw0 => ?_⟩
    obtain ⟨r, hr⟩ := hline _ (hfrom w hw) ((hop _ (hfrom w hw)).1 (by rwa [(hinv w).1]))
    exact ⟨r, by rw [← (hinv w).1, hr, timeConj_smul]⟩
  · rintro ⟨k, hk, hk0, hkker, hline⟩
    refine ⟨timeConj u' k, hfrom k hk, fun h => hk0 (by rw [← (hinv k).1, h, timeConj_zero]),
      (hop _ (hfrom k hk)).1 (by rwa [(hinv k).1]), fun w hw hw0 => ?_⟩
    obtain ⟨r, hr⟩ := hline _ (hto w hw) ((hop w hw).2 hw0)
    exact ⟨r, by rw [← (hinv w).2, hr, timeConj_smul]⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- A gauge to the temporal gauge of a section is bounded with all its derivatives. -/
theorem isFamilyBounded_temporalGauge {v : PairPath M} (hv : v ∈ sections e)
    {u : ℝ → M → ℍ[ℝ]} (hu : IsSmoothFamily u)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-(v t).1 x * u t x) t) (n : ℕ) :
    IsFamilyBounded e univ (fun _ => 1) n u := by
  have hγs : IsSmoothFamily fun t => (v t).1 := hv.1
  have hγre : ∀ t x, ((v t).1 x).re = 0 := fun t x => (hv.2.2.1 t x).1
  obtain ⟨δ, hδ, hvb⟩ := (isExpSmall_iff_isFamilyBounded hγs hv.2.1).1 hv.2.2.2
  exact isFamilyBounded_of_linearEquation (c := fun t x => -(v t).1 x) (f := fun _ _ => 0) hδ
    hγs.neg (fun t x => by simp [hγre]) (fun n => (hvb n).1.neg hγs) n hu contMDiff_const
    (fun t x => by simpa using hud t x) (isFamilyBounded_zero univ _ n)

/-- **A decaying section that solves the equation near a path gives a solution of index one**,
where the linearised operator at their sum, with the bracket with the time component added, has
one line of decaying kernel. -/
theorem exists_isIndexOneSolution_of_section [T2Space M] (H : Homotopy P π P' π') {α β : Form M}
    (hα : IsConnection α) (hβ : IsConnection β) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hAs : IsSmoothPath A) (hAα : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hAβ : IsExpSmall e (Ici 0) fun t => (0, A t - β)) {v : PairPath M} (hv : v ∈ sections e)
    (heq : ∀ t a x, deriv (fun s => A s a x) t - pathField e H.frame H.baseGradient t (A t) a x +
      (H.linearizedOperator A v t).2 a x -
        (pathRemainder e H.frame H.baseGradient t (A t) (v t)).2 a x = 0)
    (hker : ∃ k ∈ sections e, k ≠ 0 ∧
      H.linearizedOperator (fun t => A t + (v t).2) k + timeBracket (fun t => (v t).1) k = 0 ∧
      ∀ w ∈ sections e,
        H.linearizedOperator (fun t => A t + (v t).2) w + timeBracket (fun t => (v t).1) w = 0 →
          ∃ r : ℝ, w = r • k) :
    ∃ (u : ℝ → M → ℍ[ℝ]) (g : M → ℍ[ℝ]), IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
      g ∈ gaugeGroup M ∧ (∀ t x, HasDerivAt (fun s => u s x) (-(v t).1 x * u t x) t) ∧
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
      IsIndexOneSolution H α (gaugeTransform e' g β)
        fun t => gaugeTransform (H.frame t) (u t) (A t + (v t).2) := by
  obtain ⟨u, g, hu, hug, hg, hud, hlim, hflow⟩ :=
    exists_homotopy_isFlowLine_of_section H hα hβ hA hAs hAα hAβ hv heq
  have hb : ∀ t, IsConnection (A t + (v t).2) := fun t => (hA t).add fun a =>
    ⟨contMDiff_slice (F := fun s => (v s).2 a) (hv.2.1 a) t, fun x => (hv.2.2.1 t x).2 a⟩
  exact ⟨u, g, hu, hug, hg, hud, hlim, hflow,
    (kernelLine_temporal_iff H hb (fun t x => (hv.2.2.1 t x).1) hu hug
      (isFamilyBounded_temporalGauge hv hu hud) hud).1 hker⟩

/-- **A decaying section that solves the equation near a path between representatives gives a
point of the moduli space**, where the linearised operator at their sum has one line of kernel. -/
theorem exists_mem_moduliSpace_of_section [T2Space M] (H : Homotopy P π P' π')
    {d : OrientationData P π} {d' : OrientationData P' π'} {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'} (ha : IsConnection (d.rep a))
    (hc : IsConnection (d'.rep c)) {g₀ : M → ℍ[ℝ]} (hg₀ : g₀ ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (hAs : IsSmoothPath A)
    (hAα : IsExpSmall e (Iic 0) fun t => (0, A t - d.rep a))
    (hAβ : IsExpSmall e (Ici 0) fun t => (0, A t - gaugeTransform e' g₀ (d'.rep c)))
    {v : PairPath M} (hv : v ∈ sections e)
    (heq : ∀ t a x, deriv (fun s => A s a x) t - pathField e H.frame H.baseGradient t (A t) a x +
      (H.linearizedOperator A v t).2 a x -
        (pathRemainder e H.frame H.baseGradient t (A t) (v t)).2 a x = 0)
    (hker : ∃ k ∈ sections e, k ≠ 0 ∧
      H.linearizedOperator (fun t => A t + (v t).2) k + timeBracket (fun t => (v t).1) k = 0 ∧
      ∀ w ∈ sections e,
        H.linearizedOperator (fun t => A t + (v t).2) w + timeBracket (fun t => (v t).1) w = 0 →
          ∃ r : ℝ, w = r • k) :
    ∃ (u : ℝ → M → ℍ[ℝ]) (F : C(ℝ × M, Fin 3 → ℍ[ℝ])), F ∈ moduliSpace H d d' a c ∧
      IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun s => u s x) (-(v t).1 x * u t x) t) ∧
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
      ∀ t x i, F (t, x) i = gaugeTransform (H.frame t) (u t) (A t + (v t).2) i x := by
  obtain ⟨u, g, hu, hug, hg, hud, hlim, hB⟩ := exists_isIndexOneSolution_of_section H ha
    (isConnection_gaugeTransform e' hg₀ hc) hA hAs hAα hAβ hv heq hker
  rw [← gaugeTransform_mul e' hg₀ hg] at hB
  obtain ⟨F, hF, hFB⟩ := exists_mem_moduliSpace (mul_mem_gaugeGroup hg₀ hg) hB
  exact ⟨u, F, hF, hu, hug, hud, hlim, hFB⟩

end FarTopology.InstantonClosed

end
