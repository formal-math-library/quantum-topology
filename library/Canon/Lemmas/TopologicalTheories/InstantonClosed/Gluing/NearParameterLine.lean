/-
One line of kernel with a parameter near a path.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ExceptionalSolutions
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PointMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalNear

/-!
# Small sections keep one line of kernel with a parameter

Gauge transformations constant in time carry the derivative of the gradients in a parameter to its
conjugate, so the passage to the temporal gauge keeps one line of kernel with the parameter.  Let
all solutions near a path of connections between transforms of its ends have one line of kernel
with the parameter.  A small section over the path that solves the equation near it gives such a
solution, so the linearised operator at their sum with the column of the parameter has one line.

* `FarTopology.InstantonClosed.parameterColumn_gaugeTransform`: the column in the temporal gauge.
* `FarTopology.InstantonClosed.parameterLine_temporal_iff`: one line of kernel in both gauges.
* `FarTopology.InstantonClosed.exists_radius_parameterLine`: one line of kernel near the path.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} {G : ℝ → ℝ → Form M → Form M}
  (hG : ∀ g ∈ gaugeGroup M, ∀ r t B, IsConnection B →
    G r t (gaugeTransform e g B) = fun a x => star (g x) * G r t B a x * g x)

include hG in
/-- **The column of the parameter is covariant**: at the transforms of a path it is the conjugate
of the column at the path. -/
theorem parameterColumn_gaugeTransform {B : ℝ → Form M} (hB : ∀ t, IsConnection (B t))
    {u : ℝ → M → ℍ[ℝ]} (hug : ∀ t, u t ∈ gaugeGroup M) (r : ℝ) :
    parameterColumn e (fun _ => F) G r (fun t => gaugeTransform (F t) (u t) (B t)) =
      timeConj u (parameterColumn e (fun _ => F) G r B) := by
  funext t
  have hd : ∀ a x,
      deriv (fun s => pathField e F (G s) t (gaugeTransform (F t) (u t) (B t)) a x) r =
        star (u t x) * deriv (fun s => pathField e F (G s) t (B t) a x) r * u t x := fun a x => by
    have hp : ∀ (C : Form M), deriv (fun s => pathField e F (G s) t C a x) r =
        deriv (fun s => pathGradient e F (G s) t C a x) r := fun C =>
      deriv_const_add (matForm (pathVelocity e F t) C a x + starCurvature (F t) C a x)
    rw [hp, hp, funext fun s => congrFun (congrFun (pathGradient_gaugeTransform (F := F)
      (G := G s) (fun r' C hC => hG (u t) (hug t) s r' C hC) t (hB t)) a) x]
    exact deriv_mul_mul_of_inverse (mul_star_of_mem_gaugeGroup (hug t) x)
      (mul_star_of_mem_gaugeGroup (hug t) x) _ _
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [parameterColumn, timeConj, gaugeConj, hd, inv_eq_star_of_mem_gaugeGroup (hug t)]

/-- The linearisation with the parameter is the linearised operator plus the column. -/
theorem parametrisedLinearization_eq_add_column (r : ℝ) (A : ℝ → Form M) (τ : ℝ)
    (k : PairPath M) :
    parametrisedLinearization e (fun _ => F) G r A τ k =
      pathLinearization e F (G r) A k + τ • parameterColumn e (fun _ => F) G r A := by
  funext t
  simp [parametrisedLinearization, parameterColumn, sub_eq_add_neg]

include hG in
/-- **The temporal gauge keeps one line of kernel with the parameter.** -/
theorem parameterLine_temporal_iff {r : ℝ} {B : ℝ → Form M} (hB : ∀ t, IsConnection (B t))
    {γ u : ℝ → M → ℍ[ℝ]} (hγre : ∀ t x, (γ t x).re = 0) (hu : IsSmoothFamily u)
    (hug : ∀ t, u t ∈ gaugeGroup M) (hub : ∀ n, IsFamilyBounded e univ (fun _ => 1) n u)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) :
    (∃ (τ₀ : ℝ) (k : PairPath M), k ∈ sections e ∧ (τ₀ ≠ 0 ∨ k ≠ 0) ∧
        pathLinearization e F (G r) B k + timeBracket γ k +
          τ₀ • parameterColumn e (fun _ => F) G r B = 0 ∧
        ∀ τ, ∀ l ∈ sections e, pathLinearization e F (G r) B l + timeBracket γ l +
            τ • parameterColumn e (fun _ => F) G r B = 0 →
          ∃ s : ℝ, τ = s * τ₀ ∧ l = s • k) ↔
      ∃ (τ₀ : ℝ) (k : PairPath M), k ∈ sections e ∧ (τ₀ ≠ 0 ∨ k ≠ 0) ∧
        parametrisedLinearization e (fun _ => F) G r
          (fun t => gaugeTransform (F t) (u t) (B t)) τ₀ k = 0 ∧
        ∀ τ, ∀ l ∈ sections e, parametrisedLinearization e (fun _ => F) G r
            (fun t => gaugeTransform (F t) (u t) (B t)) τ l = 0 →
          ∃ s : ℝ, τ = s * τ₀ ∧ l = s • k := by
  have husg : ∀ t, (fun x => star (u t x)) ∈ gaugeGroup M := fun t => star_mem_gaugeGroup (hug t)
  have hinv := timeConj_star_cancel hug
  have hop : ∀ τ, ∀ w ∈ sections e, (parametrisedLinearization e (fun _ => F) G r
      (fun t => gaugeTransform (F t) (u t) (B t)) τ (timeConj u w) = 0 ↔
        pathLinearization e F (G r) B w + timeBracket γ w +
          τ • parameterColumn e (fun _ => F) G r B = 0) := fun τ w hw => by
    rw [parametrisedLinearization_eq_add_column,
      pathLinearization_temporal (F := F) (G := G r) (fun g hg t B hB => hG g hg r t B hB) hB
        hγre hug hud hw.1 hw.2.1 (isSmoothPair_of_mem_sections hw),
      parameterColumn_gaugeTransform hG hB hug, ← timeConj_smul, ← timeConj_add]
    exact ⟨fun h0 => by rw [← (hinv (_ + _)).2, h0, timeConj_zero],
      fun h0 => by rw [h0, timeConj_zero]⟩
  have hto : ∀ w ∈ sections e, timeConj u w ∈ sections e := fun w hw =>
    timeConj_mem_sections hu hug hub hw
  have hfrom : ∀ w ∈ sections e, timeConj (fun t x => star (u t x)) w ∈ sections e := fun w hw =>
    timeConj_mem_sections (isSmoothFamily_star hu) husg (fun n => (hub n).star hu) hw
  constructor
  · rintro ⟨τ₀, k, hk, hne, hker, hline⟩
    refine ⟨τ₀, timeConj u k, hto k hk, hne.imp_right fun h0 h =>
      h0 (by rw [← (hinv k).2, h, timeConj_zero]), (hop _ k hk).2 hker, fun τ w hw hw0 => ?_⟩
    obtain ⟨s, hs, hs'⟩ := hline τ _ (hfrom w hw)
      ((hop τ _ (hfrom w hw)).1 (by rwa [(hinv w).1]))
    exact ⟨s, hs, by rw [← (hinv w).1, hs', timeConj_smul]⟩
  · rintro ⟨τ₀, k, hk, hne, hker, hline⟩
    refine ⟨τ₀, timeConj _ k, hfrom k hk, hne.imp_right fun h0 h =>
      h0 (by rw [← (hinv k).1, h, timeConj_zero]),
      (hop _ _ (hfrom k hk)).1 (by rwa [(hinv k).1]), fun τ w hw hw0 => ?_⟩
    obtain ⟨s, hs, hs'⟩ := hline τ _ (hto w hw) ((hop τ w hw).2 hw0)
    exact ⟨s, hs, by rw [← (hinv w).2, hs', timeConj_smul]⟩

variable [CompactSpace M] [T2Space M]

include hG in
/-- **One line of kernel with the parameter near a path**: with one radius for all paths of one
bound and all parameters, a small section over a path that solves the equation near it has one
line where the solutions that near the path have one. -/
theorem exists_radius_parameterLine {R : ℝ}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b)
    (hFe : ∀ t, R ≤ |t| → F t = e) {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    {δ ρ₁ : ℝ} (hδ : 0 < δ) (hρ₁ : 0 < ρ₁) (Ha : ℝ) :
    ∃ ρ₀ > 0, ∀ A : ℝ → Form M, (∀ t, IsConnection (A t)) → IsSmoothPath A →
      IsExpSmall e (Iic 0) (fun t => (0, A t - α)) →
      IsExpSmall e (Ici 0) (fun t => (0, A t - β)) → (∀ t i x, ‖A t i x‖ ≤ Ha) →
      ∀ r, ∀ v ∈ sections e, ∀ ρ ≤ ρ₀,
        (∀ t x, ‖(v t).1 x‖ ≤ ρ * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v t).1 x‖ ≤ ρ * Real.exp (-δ * |t|) ∧ ‖(v t).2 i x‖ ≤ ρ) →
        (∀ t i x, deriv (fun s => A s i x) t - pathField e F (G r) t (A t) i x +
          (pathLinearization e F (G r) A v t).2 i x -
            (pathRemainder e F (G r) t (A t) (v t)).2 i x = 0) →
        (∀ g ∈ gaugeGroup M, ∀ B, IsPathSolution e F (G r) α (gaugeTransform e g β) B →
          (∀ t i x, ‖B t i x - A t i x‖ ≤ ρ₁) →
          ∃ (τ₀ : ℝ) (k : PairPath M), k ∈ sections e ∧ (τ₀ ≠ 0 ∨ k ≠ 0) ∧
            parametrisedLinearization e (fun _ => F) G r B τ₀ k = 0 ∧
            ∀ τ, ∀ l ∈ sections e, parametrisedLinearization e (fun _ => F) G r B τ l = 0 →
              ∃ s : ℝ, τ = s * τ₀ ∧ l = s • k) →
        ∃ (τ₀ : ℝ) (k : PairPath M), k ∈ sections e ∧ (τ₀ ≠ 0 ∨ k ≠ 0) ∧
          pathLinearization e F (G r) (fun t => A t + (v t).2) k +
              timeBracket (fun t => (v t).1) k +
            τ₀ • parameterColumn e (fun _ => F) G r (fun t => A t + (v t).2) = 0 ∧
          ∀ τ, ∀ l ∈ sections e,
            pathLinearization e F (G r) (fun t => A t + (v t).2) l +
              timeBracket (fun t => (v t).1) l +
              τ • parameterColumn e (fun _ => F) G r (fun t => A t + (v t).2) = 0 →
            ∃ s : ℝ, τ = s * τ₀ ∧ l = s • k := by
  have hFl : ∀ t, t ≤ -|R| → F t = e := fun t ht =>
    hFe t ((le_abs_self R).trans ((le_neg_of_le_neg ht).trans (neg_le_abs t)))
  have hFr : ∀ t, |R| ≤ t → F t = e := fun t ht =>
    hFe t (((le_abs_self R).trans ht).trans (le_abs_self t))
  obtain ⟨Λ, -, hΛ⟩ := exists_abs_transition_le (e := e) hF
    (fun t ht => (hFl t ht).trans (hFl _ le_rfl).symm)
    (fun t ht => (hFr t ht).trans (hFr _ le_rfl).symm)
  obtain ⟨C, hC, hnear⟩ := exists_norm_temporal_sub_le (M := M) (o := o) (e := e) (Λ := Λ) hδ
  set K := C * (2 + |Ha|) + 1 with hK
  refine ⟨min 1 (ρ₁ / K), lt_min one_pos (by positivity),
    fun A hA hAs hAα hAβ hAb r v hv ρ hρ hsize heq hline => ?_⟩
  have hγs : IsSmoothFamily fun t => (v t).1 := hv.1
  have hγre : ∀ t x, ((v t).1 x).re = 0 := fun t x => (hv.2.2.1 t x).1
  obtain ⟨δ', hδ', hvb⟩ := (isExpSmall_iff_isFamilyBounded hγs hv.2.1).1 hv.2.2.2
  obtain ⟨u, g, hu, hug, hg, hud, hlim, hsol⟩ := exists_isPathSolution_of_section hF hFl hFr
    (fun g hg t B hB => hG g hg r t B hB) hα hβ hA hAs hAα hAβ hv heq
  refine (parameterLine_temporal_iff hG (fun t => (hA t).add fun i =>
      ⟨contMDiff_slice (F := fun s => (v s).2 i) (hv.2.1 i) t, fun x => (hv.2.2.1 t x).2 i⟩)
    hγre hu hug (isFamilyBounded_temporalGauge hv hu hud) hud).2
      (hline g hg _ hsol fun t i x => ?_)
  have hb : ‖(v t).2 i x‖ ≤ ρ := ((hsize t x).2 i).2
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hb
  have h := hnear _ u ρ hγs hu hγre hug hud hlim
    (fun j y => tendsto_deriv_of_temporalGauge hγs hγre hδ' (fun n => (hvb n).1) hud hlim j y)
    (fun s y => (hsize s y).1) (fun j s y => ((hsize s y).2 j).1) (F t) (A t + (v t).2) t i x
    fun j => hΛ t i j x
  have hρ1 : ρ ≤ 1 := hρ.trans (min_le_left _ _)
  have hAv : ‖(A t + (v t).2) i x‖ ≤ |Ha| + 1 :=
    (norm_add_le _ _).trans (add_le_add ((hAb t i x).trans (le_abs_self Ha)) (hb.trans hρ1))
  calc ‖gaugeTransform (F t) (u t) (A t + (v t).2) i x - A t i x‖
      ≤ ‖gaugeTransform (F t) (u t) (A t + (v t).2) i x - (A t + (v t).2) i x‖ +
          ‖(A t + (v t).2) i x - A t i x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * ρ * (1 + (|Ha| + 1)) + ρ := by
        refine add_le_add (h.trans ?_) ?_
        · gcongr
        · simpa using hb
    _ = ρ * K := by rw [hK]; ring
    _ ≤ ρ₁ := (le_div_iff₀ (by positivity)).1 (hρ.trans (min_le_right _ _))

end FarTopology.InstantonClosed

end
