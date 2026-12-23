/-
Lines of a plug along slow clocks.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LabelFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSmooth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlowClock

/-!
# Lines of a plug along slow clocks

The fields of a family belong to places and speeds. A clock moves for a unit of time from one place
to a near one, and the field of the plug moves with it. For large multiples of the fields the
solutions lead down, and the flux of their curvature is small if they lead from a label to itself.

## Main results

* `SeibergWitten.HeegaardPlug.formField_neg`: the components of a one-form in the opposite frame.
* `SeibergWitten.HeegaardPlug.exists_holds_abs_curvatureFlux_lt`
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric
open MonopoleFloer Set Topology Uniformity
open FurtherProofs.MonopoleKnot SymmetricProductSpace
open SeibergWitten.VortexSurface (curvatureFlux formField)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Every set of pairs of numbers that is not empty is a set of values. -/
private theorem exists_range_eq {B : Set (ℝ × ℝ)} (hB : B.Nonempty) :
    ∃ x : ℝ → ℝ × ℝ, range x = B := by
  obtain ⟨i⟩ : Nonempty (ℝ × ℝ ≃ ℝ) := Cardinal.eq.1 (by simp [Cardinal.mk_real])
  have := hB.to_subtype
  refine ⟨fun t => (Function.invFun (fun p : B => i p) t : B), Subset.antisymm ?_ fun p hp => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact Subtype.coe_prop _
  · obtain ⟨t, ht⟩ := Function.invFun_surjective (f := fun p : B => i p)
      (i.injective.comp Subtype.val_injective) ⟨p, hp⟩
    exact ⟨t, congrArg Subtype.val ht⟩

/-- The components of a one-form in the opposite frame. -/
theorem formField_neg {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    formField (fun k x => -e k x) β = fun x k => -formField e β x k :=
  funext₂ fun x k => map_neg ((ContinuousAlternatingMap.ofSubsingleton ℝ
    (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm (β x)) (e k x)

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

/-- **Lines along slow clocks** lead down, and they have a small flux if they lead from a label to
itself. The field `Γ s v` belongs to the place `s` and the speed `v`. -/
theorem exists_holds_abs_curvatureFlux_lt {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ D₀ : ℝ, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {Γ : ℝ → ℝ → ExactField (-o)},
      (∀ t v, (Γ t v).frame = e) →
      (IsSmoothFunctionFamily fun q : ℝ × ℝ => formField e (Γ q.1 q.2).form) →
      (∃ κ > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ C, (∀ t v, ∀ y ∉ C, (Γ t v).form y = (Γ 0 0).form y) ∧
        ∀ G' : ℝ → ExactField (-o), (∀ τ, ∃ t ∈ Icc (0 : ℝ) 1, ∃ v, |t - t₀| ≤ κ ∧ |v| ≤ κ ∧
          G' τ = Γ t v) → N.RunsForward e C G') →
      ∀ (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun k y => -e k y) univ),
        ∃ κ > 0, ∀ᶠ r in atTop, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, |t₁ - t₀| ≤ κ →
        ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
          (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        let u y := ∑ k, m y k • -e k y
        let c' (t : ℝ) : ℝ := t₀ + (t₁ - t₀) * Real.smoothTransition t
        ∀ z, IsFlowOn hf u (fun t _ => (r • (Γ (c' t) (-deriv c' t)).field, 0)) univ z →
          (∀ a b, a ≤ b →
            ∫ t in a..b, fieldNorm (fun k y => -e k y) 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
          ∀ l, (∀ᶠ t in atBot, z t ∈ lab l) → (∃ l' ≤ l, ∀ᶠ t in atTop, z t ∈ lab l') ∧
            ((∀ᶠ t in atTop, z t ∈ lab l) → |curvatureFlux hf u (fun t y => deriv (fun t =>
              (r • formField (fun k y => -e k y) (Γ (c' t) (-deriv c' t)).form) y) t) z| < r) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨C₀, hC₀⟩ := exists_hasVacuumMeans hD hF m
  obtain ⟨ε₁, hε₁, h1⟩ := exists_holds_forall_follows hE hD hz hF ht hcl hshort hwind hv hw hA hx'
    hLT haL hx hm hm1 hC₀
  obtain ⟨ε₂, hε₂, h2⟩ := exists_holds_abs_curvatureFlux_le hE hD hz hF ht hcl hshort hpos hwind hv
    hw hA hx' hLT haL hx hm hm1
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε' hε' hfine K hK hK1 hK2 hK3 D₀ => ?_⟩
  obtain ⟨hε'1, hε'2⟩ := lt_min_iff.1 hε'
  have hB : HoldsForFineFields F w A P ν ε δ fun {_ _ H _ B} _ _ => H.radius 0 < B :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ H' _ _ => (eventually_gt_atTop (H'.radius 0)).mono fun _ hB =>
        .of_forall fun _ => .of_forall fun _ _ _ => hB⟩
  refine (((h1 ε' hε'1 hfine K hK hK1 hK2 hK3 univ univ_mem D₀).and
    (h2 ε' hε'2 hfine K hK hK1 hK2 hK3 D₀)).and hB).mono ?_
  intro n d H μ B η N _ ⟨⟨h1, h2⟩, hB⟩ G G₀ Q hG hQ hG₀ hQs e Γ hΓe hΓ ⟨κ₁, hκ₁, hrun⟩ hf
  -- the fields and the forms along the clocks
  obtain ⟨D₁, hD₁⟩ := exists_forall_slowClock hf (ζ := fun q : ℝ × ℝ => (Γ q.1 q.2).field)
    (isSmoothFamily_field (F := fun q : ℝ × ℝ => Γ q.1 q.2) (fun q => hΓe q.1 q.2) hΓ) 3
  obtain ⟨D₂, hD₂⟩ := exists_forall_slowClock hf
    (ζ := fun q : ℝ × ℝ => formField (fun k y => -e k y) (Γ q.1 q.2).form)
    (hΓ.neg.congr fun q => congrFun (formField_neg e _) q.2) 0
  -- the fields near each place are the values of one field that runs forward
  choose q hq using fun s₀ : Icc (0 : ℝ) 1 => exists_range_eq
    (B := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ |p.1 - s₀| ≤ κ₁ ∧ |p.2| ≤ κ₁})
    ⟨(s₀, 0), s₀.2, by simpa using hκ₁.le, by simpa using hκ₁.le⟩
  choose Z hΓZ hZ using fun s₀ : Icc (0 : ℝ) 1 => hrun s₀ s₀.2
  replace hZ (s₀ : Icc (0 : ℝ) 1) := hZ s₀ (fun τ => Γ (q s₀ τ).1 (q s₀ τ).2) fun τ => by
    obtain ⟨h3, h4, h5⟩ := hq s₀ ▸ mem_range_self τ
    exact ⟨_, h3, _, h4, h5, rfl⟩
  choose C hC using fun s₀ => h2 G G₀ Q hG hQ hG₀ hQs (hZ s₀) hf D₁
  obtain ⟨J, hJ⟩ := CompactSpace.elim_nhds_subcover
    (fun s₀ : Icc (0 : ℝ) 1 => closedBall s₀ (κ₁ / 2))
    fun s₀ => closedBall_mem_nhds s₀ (half_pos hκ₁)
  obtain ⟨C₁, hC₁⟩ := (J.finite_toSet.image C).bddAbove
  refine ⟨min (κ₁ / 2) (1 / ((|C₁| + 1) * (|D₂| + 1))), by positivity, ?_⟩
  filter_upwards [h1 G G₀ Q hG hQ hG₀ hQs _ hf D₁,
    (Filter.eventually_all_finset J).2 fun s₀ _ => hC s₀, eventually_gt_atTop 0] with r h1 h2 hr
  intro t₀ ht₀ t₁ ht₁ ht D hD lab u c' z hz hzE l hl
  obtain ⟨s₀, hs₀, h3⟩ : ∃ s₀ ∈ J, |t₀ - s₀| ≤ κ₁ / 2 := by
    obtain ⟨s₀, h4⟩ := mem_iUnion.1 (hJ.ge (mem_univ (⟨t₀, ht₀⟩ : Icc (0 : ℝ) 1)))
    obtain ⟨hs₀, h4⟩ := mem_iUnion.1 h4
    exact ⟨s₀, hs₀, h4⟩
  obtain ⟨ht1, ht2⟩ := le_min_iff.1 ht
  obtain ⟨h5, h6, h7, -, -⟩ := hD₁ t₀ ht₀ t₁ ht₁
  obtain ⟨-, -, -, h8, h9⟩ := hD₂ t₀ ht₀ t₁ ht₁
  let v (t : ℝ) := (Γ (c' t) (-deriv c' t)).field
  have hmem (t : ℝ) : (c' t, -deriv c' t) ∈ range (q s₀) := by
    have h10 := Real.smoothTransition.nonneg t
    have h11 := Real.smoothTransition.le_one t
    have h12 : deriv c' t = (t₁ - t₀) * deriv Real.smoothTransition t := by
      rw [deriv_const_add', deriv_const_mul_field]
    have h13 := Real.deriv_smoothTransition_le_two t
    have h14 : 0 ≤ deriv Real.smoothTransition t := Real.smoothTransition.monotone.deriv_nonneg
    rw [hq]
    refine ⟨?_, ?_, ?_⟩
    · simpa [c', mul_comm] using (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ht₀ ht₁ ⟨h10, h11⟩
    · have h15 : |(t₁ - t₀) * Real.smoothTransition t| ≤ κ₁ / 2 := by
        rw [abs_mul, abs_of_nonneg h10]
        exact (mul_le_of_le_one_right (abs_nonneg _) h11).trans ht1
      rw [show c' t - s₀ = (t₁ - t₀) * Real.smoothTransition t + (t₀ - s₀) by simp only [c']; ring]
      exact (abs_add_le _ _).trans (by linarith)
    · rw [abs_neg, h12, abs_mul, abs_of_nonneg h14]
      exact (mul_le_mul ht1 h13 h14 (by positivity)).trans_eq (by ring)
  have hmean : IsMeanField e D₁ (fun τ => Γ (q s₀ τ).1 (q s₀ τ).2) fun t => v (-t) := by
    refine ⟨h5.comp_left contDiff_neg, fun t y => ?_, fun t y => subset_closedConvexHull ?_,
      fun _ => hΓe _ _⟩
    · have h10 := derivSize_comp_neg (f := fun k y => -e k y) 3 v t y
      simp only [neg_neg] at h10
      exact h10.trans_le (h7 _ _)
    · obtain ⟨τ, hτ⟩ := hmem (-t)
      exact ⟨τ, congrArg (fun p : ℝ × ℝ => (Γ p.1 p.2).field y) hτ⟩
  have hstop : ∃ S, ∀ t, v t = v (max (-S) (min S t)) := by
    refine ⟨1, fun t => (h6 t).trans (.trans (congrArg v ?_) (h6 _).symm)⟩
    simp only [max_def, min_def]
    split_ifs <;> linarith
  refine ⟨(h1 D hD v ((hZ s₀).isMotion (hA.isClosed n) hB hmean hstop) z hz hzE l hl).1,
    fun hl' => ?_⟩
  -- the velocity of the one-forms
  have hW (t : ℝ) (y : Y) : deriv (fun t =>
      (r • formField (fun k y => -e k y) (Γ (c' t) (-deriv c' t)).form) y) t =
        r • deriv (fun t => formField (fun k y => -e k y) (Γ (c' t) (-deriv c' t)).form y) t :=
    deriv_const_smul_field r _
  have h10 := h2 s₀ hs₀ D hD v hmean hstop z hz hzE l hl hl' (fun t y => deriv (fun t =>
    (r • formField (fun k y => -e k y) (Γ (c' t) (-deriv c' t)).form) y) t) 0
      (r * (|D₂| * |t₁ - t₀|)) (fun t y => ?_) fun t y h => ?_
  · refine h10.trans_lt ?_
    have h11 : C s₀ ≤ |C₁| := (hC₁ (mem_image_of_mem C hs₀)).trans (le_abs_self _)
    refine (mul_le_mul_of_nonneg_right h11 (by positivity)).trans_lt ?_
    have h12 : |t₁ - t₀| * ((|C₁| + 1) * (|D₂| + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 ht2
    have h13 := abs_nonneg C₁
    have h14 := abs_nonneg D₂
    have h15 := abs_nonneg (t₁ - t₀)
    have h16 : |C₁| * (|D₂| * |t₁ - t₀|) < 1 := by
      rcases h15.eq_or_lt with h15 | h15
      · simp [← h15]
      · nlinarith [mul_nonneg h13 h15.le, mul_nonneg h14 h15.le]
    calc _ = r * (|C₁| * (|D₂| * |t₁ - t₀|)) := by ring
      _ < r * 1 := mul_lt_mul_of_pos_left h16 hr
      _ = r := mul_one r
  · rw [hW, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left ((h8 t y).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (abs_nonneg _))) hr.le
  · rw [hW] at h
    refine ⟨by_contra fun h11 => h ?_, by_contra fun h11 => h ?_⟩
    · rw [h9 t (by simpa using h11), smul_zero]
    · have h12 : (fun t => formField (fun k y => -e k y) (Γ (c' t) (-deriv c' t)).form y) =
          fun _ => formField (fun k y => -e k y) (Γ 0 0).form y :=
        funext fun t => funext fun k => congrArg (fun β => β fun _ => -e k y) (hΓZ s₀ _ _ y h11)
      rw [h12, deriv_const, smul_zero]

end SeibergWitten.HeegaardPlug
