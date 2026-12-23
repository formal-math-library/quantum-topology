/-
Small changes of the field of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LevelEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SlowFlux
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.ShortMotion
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Small changes of the field of a plug

The field of a plug moves from one place of a path to a near one. The solutions for large multiples
of it, from one label to the same label, form a region: their energy is bounded, and the flux of
their curvature is small.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_isRegionLine_slow`: one change.
* `SeibergWitten.HeegaardPlug.exists_holds_isRegionFamily_slow`: the family of all shorter ones.
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric
open MonopoleFloer Set Topology Uniformity
open FurtherProofs.MonopoleKnot SymmetricProductSpace
open FurtherProofs.PropertyP (isLocalFrameOn_neg_fun)
open SeibergWitten.VortexSurface (curvatureFlux formField)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx

/-- **Small changes of the field of a plug are lines with a region**, and their flux is nearly zero.
The fields `Γ s v` belong to the places `s` and the speeds `v`. -/
theorem exists_holds_isRegionLine_slow {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ μ₀ > 0, ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ D₀ : ℝ, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      ∀ {K' : ℝ → ExactField (-o)} {Γ : ℝ → ℝ → ExactField (-o)}, IsMildPath K' →
      (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (K' t) L μ₀ ∧ Γ t 0 = K' t) →
      (∀ t v, (Γ t v).frame = (K' 0).frame) →
      (ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : (ℝ × ℝ) × Y =>
        formField (K' 0).frame (Γ q.1.1 q.1.2).form q.2) →
      (∃ κ > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ C, (∀ t v, ∀ y ∉ C, (Γ t v).form y = (Γ 0 0).form y) ∧
        ∀ G' : ℝ → ExactField (-o), (∀ τ, ∃ t ∈ Icc (0 : ℝ) 1, ∃ v, |t - t₀| ≤ κ ∧ |v| ≤ κ ∧
          G' τ = Γ t v) → N.RunsForward (K' 0).frame C G') →
      ∀ β₀ > 0, ∃ κ > 0, ∀ C₀ : ℝ, ∀ b > 0, ∀ β ≥ b + β₀,
        ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
          (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (X : DataPath Y V) (p : V),
          X.frame p = (fun k y => -(K' 0).frame k y) → X.direction = m →
        ∀ l, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, |t₁ - t₀| ≤ κ →
          let c' (t : ℝ) : ℝ := t₀ + (t₁ - t₀) * Real.smoothTransition t
          (X.datum p).IsRegionLine lab l r r (Real.pi * r)⁻¹ a (1 / 2) (D₀ * r) C₀ (b * r ^ 2)
            (β * r ^ 2) ((F n).reducibleValue (A n) * r ^ 2) 1
            (fun t => r • formField (X.frame p) (Γ (c' t) (-deriv c' t)).form) 0 := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨μ, hμ, ε₁, hε₁, h1⟩ := exists_holds_forall_isLevelEnd hE hD hz hF ht hcl hshort hwind hv
    hw hA hx' hLT haL hx hm hm1
  obtain ⟨ε₂, hε₂, h2⟩ := exists_holds_abs_curvatureFlux_lt hE hD hz hF ht hcl hshort hpos hwind hv
    hw hA hx' hLT haL hx hm hm1
  refine ⟨μ, hμ, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε' hε' hfine K hK hK1 hK2 hK3 D₀ => ?_⟩
  obtain ⟨hε'1, hε'2⟩ := lt_min_iff.1 hε'
  refine ((h1 ε' hε'1 hfine K hK hK1 hK2 hK3 D₀).and
    (h2 ε' hε'2 hfine K hK hK1 hK2 hK3 D₀)).mono ?_
  intro n _ _ _ _ η N _ ⟨h1, h2⟩ G G₀ Q hG hQ hG₀ hQs K' Γ hK' hΓK hΓe hΓ hrun β₀ hβ₀
  subst hQ
  have hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun k y => -(K' 0).frame k y) univ :=
    isLocalFrameOn_neg_fun (K' 0).isFrame
  have hdir : direction hf (fun y => ∑ k, Q.direction y k • -(K' 0).frame k y) = Q.direction :=
    funext fun y => direction_sum_smul hf (by simpa only [dotProduct, ← sq] using hm1 y)
  obtain ⟨κ₁, hκ₁, h2⟩ := h2 G G₀ Q hG rfl hG₀ hQs hΓe hΓ hrun hf
  obtain ⟨b₀, hb₀, hbK⟩ := hK'.exists_isZeroEnergy hm hm1
  obtain ⟨C, hC, hunit⟩ := VortexSurface.exists_forall_shortMotion_le hf (hdir.symm ▸ hm)
  -- the fields and the forms along the clocks
  obtain ⟨D₁, hD₁⟩ := exists_forall_slowClock hf (ζ := fun q : ℝ × ℝ => (Γ q.1 q.2).field)
    (isSmoothFamily_field (F := fun q : ℝ × ℝ => Γ q.1 q.2) (fun q => hΓe q.1 q.2) hΓ) 0
  obtain ⟨D₂, hD₂⟩ := exists_forall_slowClock hf
    (ζ := fun q : ℝ × ℝ => formField (fun k y => -(K' 0).frame k y) (Γ q.1 q.2).form)
    (hΓ.neg.congr fun q => congrFun (formField_neg _ _) q.2) 0
  -- the distance of the places
  obtain ⟨δ', hδ', hb₀⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hb₀) (1 / (2 * Real.pi)) (by positivity)
  have h3 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ≤ κ₁ ∧ κ ≤ δ' ∧ C * (|D₂| * κ) ≤ 2 ∧
      C * (|D₂| * κ) * (3 * (C * (|D₂| * κ)) + C * |D₁|) ≤ β₀ / 3 := by
    refine nhdsWithin_le_nhds ((eventually_le_nhds hκ₁).and ((eventually_le_nhds hδ').and
      (((by fun_prop : Continuous fun κ => C * (|D₂| * κ)).tendsto' 0 0
        (by simp)).eventually_le_const two_pos |>.and
        (((by fun_prop : Continuous fun κ => C * (|D₂| * κ) * (3 * (C * (|D₂| * κ)) +
          C * |D₁|)).tendsto' 0 0 (by simp)).eventually_le_const (by positivity)))))
  obtain ⟨κ, ⟨hκ1, hκ2, hκ3, hκ4⟩, hκ⟩ := (h3.and self_mem_nhdsWithin).exists
  refine ⟨κ, hκ, fun C₀ b hb β hβ => ?_⟩
  filter_upwards [h1 G G₀ Q hG rfl hG₀ hQs K' hK' (fun t ht => (hΓK t ht).1) b hb, h2,
    eventually_gt_atTop 0, (tendsto_id.const_mul_atTop
      (by positivity : 0 < β₀ / 3)).eventually_ge_atTop (C * (|D₂| * κ) * |C₀|)] with r h1 h2 hr hr1
  intro D hD lab V _ _ X p hX hXm l t₀ ht₀ t₁ ht₁ ht c'
  obtain ⟨-, -, h3, -, -⟩ := hD₁ t₀ ht₀ t₁ ht₁
  obtain ⟨h4, h5, -, h6, h7⟩ := hD₂ t₀ ht₀ t₁ ht₁
  have key (f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
      (u : (y : Y) → TangentSpace (𝓡 3) y) (hff : f = fun k y => -(K' 0).frame k y)
      (hu : u = fun y => ∑ k, Q.direction y k • f k y) :
      let ξ t := r • formField f (Γ (c' t) (-deriv c' t)).form
      let W t y := deriv (fun t => ξ t y) t
      IsSmoothFunctionFamily ξ ∧ (∀ t, ξ t = ξ (max 0 (min 1 t))) ∧
      (∀ t, exactForm hf' (ξ t) = r • (Γ (c' t) (-deriv c' t)).field) ∧
      |curvatureFlux hf' u W 0| ≤ C * (r * (|D₂| * κ)) ∧
      (∀ z, IsFlowOn hf' u (fun t => exactPerturbation hf' (ξ t)) univ z →
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
        ∀ l, (∀ᶠ t in atBot, z t ∈ lab l) → (∃ l' ≤ l, ∀ᶠ t in atTop, z t ∈ lab l') ∧
          ((∀ᶠ t in atTop, z t ∈ lab l) → |curvatureFlux hf' u W z| < r)) ∧
      let v t := fieldNorm f 0 (timeDeriv 1 (fun t => (ξ t, 0)) t)
      |∫ t, v t * (3 * v t + fieldNorm f 0 (exactForm hf' (ξ t), 0) + C₀)| ≤
        C * (r * (|D₂| * κ)) * (3 * (C * (r * (|D₂| * κ))) + C * (r * |D₁|) + |C₀|) := by
    subst hff hu
    intro ξ W
    have k1 (t : ℝ) (y : Y) : W t y = r • deriv (fun t =>
        formField (fun k y => -(K' 0).frame k y) (Γ (c' t) (-deriv c' t)).form y) t :=
      deriv_const_smul_field r _
    have k3 (t : ℝ) : exactForm hf' (ξ t) = r • (Γ (c' t) (-deriv c' t)).field := by
      refine (congrArg (exactForm hf') ?_).trans
        (ExactField.exactForm_opposite (F := Γ (c' t) (-deriv c' t)) hf' (by rw [hΓe]) r)
      rw [hΓe]
      exact congrArg (r • ·) (formField_neg _ _)
    obtain ⟨k4, k6⟩ := hunit W (r * (|D₂| * κ)) (by positivity) (fun t y => by
      rw [k1, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left ((h6 t y).trans (mul_le_mul (le_abs_self _) ht (abs_nonneg _)
        (abs_nonneg _))) hr.le) fun t ht => funext fun y => by rw [k1, h7 t ht y, smul_zero]; rfl
    refine ⟨(r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp h4,
      fun t => congrArg (r • ·) (h5 t), k3, k4, fun z hz => ?_, ?_⟩
    · have k7 : (fun t => exactPerturbation hf' (ξ t)) = fun t _ =>
          (r • (Γ (c' t) (-deriv c' t)).field, 0) := funext₂ fun t _ => Prod.ext (k3 t) rfl
      exact h2 t₀ ht₀ t₁ ht₁ (ht.trans hκ1) D hD z (k7 ▸ hz)
    · have k7 (t : ℝ) : timeDeriv 1 (fun t => (ξ t, (0 : Y → ℍ[ℝ]))) t = (W t, 0) :=
        Prod.ext (funext fun y => congrFun iteratedDeriv_one t) (funext fun y =>
          (congrFun iteratedDeriv_one t).trans (deriv_const t _))
      simp only [k7]
      refine k6 (fun t => exactForm hf' (ξ t)) (r * |D₁|) (by positivity) (fun t y => ?_) C₀
      rw [k3, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left ((h3 t y).trans (le_abs_self _)) hr.le
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key (X.frame p) (X.datum p).isLocalFrameOn (X.datum p).field hX
    (by rw [← hXm]; rfl)
  have hc0 : c' (-1) = t₀ ∧ deriv c' (-1) = 0 := by
    constructor
    · simp [c', Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
    · rw [deriv_const_add', deriv_const_mul_field,
        Real.deriv_smoothTransition_of_nonpos (by norm_num), mul_zero]
  have hc1 : c' 1 = t₁ ∧ deriv c' 1 = 0 := by
    constructor
    · simp [c', Real.smoothTransition.one_of_one_le le_rfl]
    · rw [deriv_const_add', deriv_const_mul_field, Real.deriv_smoothTransition_of_one_le le_rfl,
        mul_zero]
  exact
    { nonneg := zero_le_one
      isSmooth := k1
      eq_left := fun {t} h => (k2 t).trans (.trans (congrArg _ (by
        rw [max_eq_left ((min_le_right _ _).trans (h.trans (by norm_num))),
          max_eq_left (by norm_num)])) (k2 (-1)).symm)
      eq_right := fun {t} h => (k2 t).trans (.trans (congrArg _ (by rw [min_eq_left h, min_self]))
        (k2 1).symm)
      exists_isLevelEnd := by
        refine ⟨b₀ t₀, b₀ t₁, h1 D hD t₀ ht₀ _ (hbK t₀ ht₀) X p ?_ hXm _ ((k3 (-1)).trans ?_),
          h1 D hD t₁ ht₁ _ (hbK t₁ ht₁) X p ?_ hXm _ ((k3 1).trans ?_), ?_⟩
        · exact hX.trans (by rw [← (hΓK t₀ ht₀).2, hΓe])
        · rw [hc0.1, hc0.2, neg_zero, (hΓK t₀ ht₀).2]
        · exact hX.trans (by rw [← (hΓK t₁ ht₁).2, hΓe])
        · rw [hc1.1, hc1.2, neg_zero, (hΓK t₁ ht₁).2]
        · have h8 : b₀ t₁ - b₀ t₀ ≤ 1 / (2 * Real.pi) := (le_abs_self _).trans
            (hb₀ t₁ ht₁ t₀ ht₀ (ht.trans hκ2))
          have h9 := (abs_le.1 k4).1
          rw [div_inv_eq_mul]
          have h10 : (b₀ t₁ - b₀ t₀) * (Real.pi * r) ≤ 1 / (2 * Real.pi) * (Real.pi * r) :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
          rw [show 1 / (2 * Real.pi) * (Real.pi * r) = r / 2 by field_simp] at h10
          have h11 : C * (r * (|D₂| * κ)) ≤ r * 2 :=
            (show _ = r * (C * (|D₂| * κ)) by ring).trans_le (mul_le_mul_of_nonneg_left hκ3 hr.le)
          have h12 : -(X.datum p).velocityFlux
              (fun t => r • formField (X.frame p) (Γ (c' t) (-deriv c' t)).form) 0 ≤ r * 2 :=
            (neg_le.1 h9).trans h11
          linarith
      exists_le := fun {z m} hz hE _ _ h => (k5 z hz hE m h).1
      abs_sub_lt := fun {z} hz hE _ h h' => by
        rw [sub_zero]
        exact (k5 z hz hE l h).2 h'
      add_integral_lt := fun _ => by
        refine (add_le_add_right ((le_abs_self _).trans k6) _).trans_lt ?_
        have h8 : (b + β₀) * r ^ 2 ≤ β * r ^ 2 := mul_le_mul_of_nonneg_right hβ (sq_nonneg r)
        calc _ = b * r ^ 2 + (r ^ 2 * (C * (|D₂| * κ) * (3 * (C * (|D₂| * κ)) + C * |D₁|)) +
              r * (C * (|D₂| * κ) * |C₀|)) := by ring
          _ ≤ b * r ^ 2 + (r ^ 2 * (β₀ / 3) + r * (β₀ / 3 * r)) :=
            add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left hκ4 (sq_nonneg r))
              (mul_le_mul_of_nonneg_left hr1 hr.le)) _
          _ < β * r ^ 2 := by
            have h9 : 0 < β₀ * r ^ 2 := by positivity
            linarith }

/-- **Small changes of the field of a plug are families of lines with regions**: the change from the
place `t₀` to the place `t₁` is reached in short steps. -/
theorem exists_holds_isRegionFamily_slow {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ μ₀ > 0, ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ D₀ : ℝ, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      ∀ {K' : ℝ → ExactField (-o)} {Γ : ℝ → ℝ → ExactField (-o)}, IsMildPath K' →
      (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (K' t) L μ₀ ∧ Γ t 0 = K' t) →
      (∀ t v, (Γ t v).frame = (K' 0).frame) →
      (ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : (ℝ × ℝ) × Y =>
        formField (K' 0).frame (Γ q.1.1 q.1.2).form q.2) →
      (∃ κ > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ C, (∀ t v, ∀ y ∉ C, (Γ t v).form y = (Γ 0 0).form y) ∧
        ∀ G' : ℝ → ExactField (-o), (∀ τ, ∃ t ∈ Icc (0 : ℝ) 1, ∃ v, |t - t₀| ≤ κ ∧ |v| ≤ κ ∧
          G' τ = Γ t v) → N.RunsForward (K' 0).frame C G') →
      ∀ β₀ > 0, ∃ κ > 0, ∀ C₀ : ℝ, ∀ b > 0, ∀ β ≥ b + β₀,
        ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
          (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (X : DataPath Y V) (p : V),
          X.frame p = (fun k y => -(K' 0).frame k y) → X.direction = m →
        ∀ l, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, |t₁ - t₀| ≤ κ →
          let c' (s t : ℝ) : ℝ := t₀ + s * (t₁ - t₀) * Real.smoothTransition t
          (X.datum p).IsRegionFamily lab l r r (Real.pi * r)⁻¹ a (1 / 2) (D₀ * r) C₀ (b * r ^ 2)
            (β * r ^ 2) ((F n).reducibleValue (A n) * r ^ 2) 1
            (fun s t => r • formField (X.frame p) (Γ (c' s t) (-deriv (c' s) t)).form)
            fun _ => 0 := by
  obtain ⟨μ, hμ, ε₀, hε₀, h⟩ := exists_holds_isRegionLine_slow hE hD hz hF ht hcl hshort hpos hwind
    hv hw hA hx' hLT haL hx hm hm1
  refine ⟨μ, hμ, ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 D₀ =>
    (h ε₁ hε₁ hfine K hK hK1 hK2 hK3 D₀).mono ?_⟩
  intro n _ _ _ _ η N _ h G G₀ Q hG hQ hG₀ hQs K' Γ hK' hΓK hΓe hΓ hrun β₀ hβ₀
  obtain ⟨κ, hκ, h⟩ := h G G₀ Q hG hQ hG₀ hQs hK' hΓK hΓe hΓ hrun β₀ hβ₀
  refine ⟨κ, hκ, fun C₀ b hb β hβ => ?_⟩
  filter_upwards [h C₀ b hb β hβ] with r h D hD
  intro lab V _ _ X p hX hXm l t₀ ht₀ t₁ ht₁ ht c'
  have hc (s t : ℝ) : deriv (c' s) t = s * (t₁ - t₀) * deriv Real.smoothTransition t := by
    rw [deriv_const_add', deriv_const_mul_field]
  have hσ : ContDiff ℝ ∞ (deriv Real.smoothTransition) := Real.smoothTransition.contDiff.deriv'
  have hform : IsSmoothFunctionFamily fun q : ℝ × ℝ => formField (X.frame p) (Γ q.1 q.2).form :=
    hΓ.neg.congr fun q => by simp only [hX, formField_neg]; rfl
  have h1 {s t : ℝ} (h : t ≤ -1) : c' s t = t₀ ∧ deriv (c' s) t = 0 := by
    have h2 : t ≤ 0 := by linarith
    simp [c', hc, Real.smoothTransition.zero_of_nonpos h2, Real.deriv_smoothTransition_of_nonpos h2]
  have h3 {s t : ℝ} (h : 1 ≤ t) : c' s t = t₀ + s * (t₁ - t₀) ∧ deriv (c' s) t = 0 := by
    simp [c', hc, Real.smoothTransition.one_of_one_le h, Real.deriv_smoothTransition_of_one_le h]
  exact
    { isSmooth := by
        refine (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp (hform.comp_left
          (g := fun q : ℝ × ℝ => (c' q.1 q.2, -deriv (c' q.1) q.2)) ?_)
        simp only [hc]
        exact (contDiff_const.add ((contDiff_fst.mul contDiff_const).mul
          (Real.smoothTransition.contDiff.comp contDiff_snd))).prodMk
            ((contDiff_fst.mul contDiff_const).mul (hσ.comp contDiff_snd)).neg
      continuous := continuous_const
      eq_left := fun s t ht => by rw [(h1 ht).1, (h1 ht).2, (h1 le_rfl).1, (h1 le_rfl).2]
      eq_right := fun s t ht => by rw [(h3 ht).1, (h3 ht).2, (h3 le_rfl).1, (h3 le_rfl).2]
      isRegionLine := fun {s} hs => by
        have h4 := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ht₀ ht₁ hs
        have h5 := h D hD X p hX hXm l t₀ ht₀ (t₀ + s * (t₁ - t₀)) h4 (by
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ht)
        simpa only [add_sub_cancel_left] using h5 }

end SeibergWitten.HeegaardPlug
