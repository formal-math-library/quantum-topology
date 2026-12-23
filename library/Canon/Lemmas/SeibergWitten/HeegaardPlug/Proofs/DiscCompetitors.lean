/-
The competitors of the line of a rigid disc.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Clock
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GaugeMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FollowedDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedMotion
import Canon.Lemmas.SeibergWitten.VortexSurface.Competitors
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCurves

/-!
# The competitors of the line of a disc

Let a solution for a moving field follow a rigid holomorphic disc. The other solutions in a region
about the means of this disc, which are limits of solutions for small changes of the equations, lead
between the same monopoles, and they follow the disc, too.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_mem_of_sum_pageMeans_le`
* `SeibergWitten.HeegaardPlug.exists_forall_exists_competitor`
-/

open ContinuousLog Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface Set Topology Uniformity
open scoped ContDiff ENNReal Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Discs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {c : OpenPartialHomeomorph S ℂ}

/-- **A region about the means of a disc** at the time zero: paths in the region that follow a disc
of index one between the same points follow this one, without a translation. -/
private theorem exists_forall_mem_of_isRigidDisc [RiemannSurface S] [Nonempty S] [CompactSpace S]
    {a b : Fin g → Circle → S} (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) (hc : closedBall 0 1 ⊆ c.target)
    (hcb : Disjoint (c.symm '' closedBall 0 1) (Manifold3.circleSet b)) {z : S}
    {x y : SymmetricProductSpace S g} {n : ℤ}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {Q : Type*} [Finite Q]
    {u : Q → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : ∀ q, IsRigidDisc a b z x y n (u q))
    (hui : ∀ q q' τ, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      stripForm (u q) (s, t) = stripForm (u q') (s, t + τ)) → q = q')
    (hus : ∀ v, IsRigidDisc a b z x y n v → ∃ q τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      stripForm v (s, t) = stripForm (u q) (s, t + τ)) (C : PageFunction c → ℝ) (q : Q)
    {V : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ))}
    (hV : V ∈ 𝓤 (Weight × PageFunction c → ℝ)) :
    ∃ (J : Finset (Weight × PageFunction c)) (r₀ : ℝ), 0 < r₀ ∧
      ∃ V' ∈ 𝓤 (Weight × PageFunction c → ℝ), ∀ f : ℝ → Weight × PageFunction c → ℝ,
        ∑ j ∈ J, (f 0 j - discMeans C (u q) 0 j) ^ 2 ≤ r₀ → ∀ v σ,
          (∀ τ, (discMeans C v τ, f (σ + τ)) ∈ V') → (∀ e, (∀ w, v w = e) → e ≠ x ∧ e ≠ y) ∧
            (IsRigidDisc a b z x y n v → ∀ τ, (discMeans C (u q) τ, f τ) ∈ V) := by
  let k (_ : Q) : Weight × PageFunction c := ⟨⟨0, contDiff_const, HasCompactSupport.zero⟩,
    ⟨0, contMDiff_const, HasCompactSupport.zero, by simp⟩⟩
  obtain ⟨-, h1, h2, h3, h4⟩ := discMeans_curves hc hcb ((hu q).ne ha hb hab hx) hy.2 hx.2
    (fun q => (hu q).choose) (fun q => (hu q).choose_spec.1) hui C k
  let e (w : SymmetricProductSpace S g) := discMeans C (.const _ w) 0
  have h5 {i : Q} {τ : ℝ} {w : SymmetricProductSpace S g} (h : discMeans C (u i) τ = e w) :
      (fun j => discMeans C (u i) τ (clockPlace k j)) = fun j => e w (clockPlace k j) :=
    funext fun j => congrFun h _
  obtain ⟨J, r₀, hr₀, V', hV', h⟩ := exists_forall_mem_of_sum_le (E := {e y, e x})
    (c := fun q => discMeans C (u q)) (Set.toFinite _)
    (fun q => continuous_pi fun j => continuous_iff_continuousAt.2 fun τ =>
      (h1 q (.inl j) τ).continuousAt)
    (fun q => ⟨e y, .inl rfl, e x, .inr rfl, tendsto_pi_nhds.2 fun j =>
      tendsto_pi_nhds.1 (h2 q).1 (.inl j), tendsto_pi_nhds.2 fun j =>
        tendsto_pi_nhds.1 (h2 q).2 (.inl j)⟩)
    (fun p p' h => h3 (funext fun j => congrFun h _))
    (fun q τ h => h.elim (fun h => (h4 q τ).1 (h5 h)) fun h => (h4 q τ).2 (h5 h)) q hV
  refine ⟨J, r₀, hr₀, V', hV', fun f hf v σ hv => ?_⟩
  have hv' (τ : ℝ) : (discMeans C v (-σ + τ), f τ) ∈ V' := by simpa using hv (-σ + τ)
  obtain ⟨h6, h7⟩ := h J subset_rfl (f 0) hf
  refine ⟨fun w hw => ?_, fun hr τ => ?_⟩
  · have h8 := hv' 0
    rw [discMeans_const C hw] at h8
    constructor <;> rintro rfl
    exacts [h6 _ (.inr rfl) h8, h6 _ (.inl rfl) h8]
  · obtain ⟨q', τ', h8⟩ := hus v hr
    refine (h7 q' (-σ - τ') f rfl fun τ => ?_).2 τ
    have h9 := hv' τ
    rwa [discMeans_eq_of_stripForm_eq C h8, show -σ + τ - τ' = -σ - τ' + τ by ring] at h9

end Discs

/-- Two transforms of a pair are transforms of each other. -/
private theorem exists_gaugeField_eq {D : SliceDatum} {x y z : MonopoleFloer.Field D.Slice}
    (hx : ∃ γ ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field γ z = x)
    (hy : ∃ γ ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field γ z = y) :
    ∃ γ ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field γ x = y := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨g', hg', rfl⟩ := hy
  have h1 := mul_mem_gaugeGroup (inv_mem_gaugeGroup hg) hg'
  refine ⟨_, h1, ?_⟩
  rw [gaugeField_gaugeField D.field_ne_zero h1 hg]
  simp only [mul_inv_cancel_left₀ (norm_ne_zero_iff.1 ((hg.2 _).trans_ne one_ne_zero))]

section Diagram

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (hLT : L ≤ T) {a : ℝ} (haL : a < L)
  (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hLT haL hx hx'

variable {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
  (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {C : (E.Surface × ℝ → ℝ) → ℝ}
  (hC : letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    HasVacuumMeans F m C)
  {x y : E.spinGenerators s} {i : ℕ} {Q : Type} [Finite Q]
  {u : Q → C(closedBall (0 : ℂ) 1, E.SymProduct)}
  (hu : ∀ q, IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 i (u q))
  (hui : ∀ q q' τ, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
    stripForm (u q) (s, t) = stripForm (u q') (s, t + τ)) → q = q')
  (hus : ∀ v, IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 i v → ∃ q τ,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, stripForm v (s, t) = stripForm (u q) (s, t + τ))
  (q : Q)
include hm hm1 hC hu hui hus

/-- **Lines between the labels of a rigid disc** follow the disc if the degree falls by at most one,
and the means at one time are close to those of the disc. -/
theorem exists_forall_mem_of_sum_pageMeans_le : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
      Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ V ∈ 𝓤 (Weight × PageFunction c → ℝ), ∃ (J : Finset (Weight × PageFunction c)) (r₀ : ℝ),
      0 < r₀ ∧ ∀ D₀ : ℝ, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ κ : ℝ,
        ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
          (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        let B := Q.opposite.datum r
        ∀ v, (F n).IsMotion (A n) B.frame κ v → ∀ z,
          IsFlowOn B.isLocalFrameOn B.field (fun t _ => (r • v t, 0)) univ z →
          (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
          ∑ j ∈ J, ((F n).pageMeans B.isLocalFrameOn B.field z j -
            discMeans (fun h => C h.1) (u q) 0 j) ^ 2 ≤ r₀ → ∀ l, (∀ᶠ t in atBot, z t ∈ lab l) →
          (∃ l' ≤ l, ∀ᶠ t in atTop, z t ∈ lab l') ∧ ∀ l', (∀ᶠ t in atTop, z t ∈ lab l') →
            l.degree ≤ l'.degree + 1 → (l = l' → l.label.1 ≠ x ∧ l.label.1 ≠ y) ∧
            ∀ k, l.label = (y, k + i) → l'.label = (x, k) →
              ∀ τ, (discMeans (fun h => C h.1) (u q) τ,
                (F n).pageMeans B.isLocalFrameOn B.field fun t => z (t + τ)) ∈ V := by
  have hfin : Finite E.Generator := AnalyticBridge.finite_generator E
  have hS : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have hcb : Disjoint (c.symm '' closedBall 0 1) (Manifold3.circleSet E.lower) := by
    refine disjoint_iUnion_right.2 fun i => (hD.disjoint_upper i).symm.mono_left ?_
    exact image_mono (closedBall_subset_closedBall one_le_two)
  obtain ⟨ε₀, hε₀, h⟩ := exists_holds_follows hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL
    hx hm hm1 hC
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 V hV => ?_⟩
  obtain ⟨J, r₀, hr₀, V', hV', hJ⟩ := exists_forall_mem_of_isRigidDisc hD.isCurveFamily_lower
    hD.isCurveFamily_upper hD.crosses ((closedBall_subset_closedBall one_le_two).trans
      hD.closedBall_subset) hcb (hgT x) (hgT y) hu hui hus (fun h => C h.1) q hV
  refine ⟨J, r₀, hr₀, fun D₀ => (h ε₁ hε₁ hfine K hK hK1 hK2 hK3 V' hV' D₀).mono ?_⟩
  intro n _ _ _ _ η N _ h G G₀ Q hQ hQm hG₀ hQs κ
  filter_upwards [h G G₀ Q hQ hQm hG₀ hQs κ] with r h D hD lab B v hv z hz hE hJz l hl
  obtain ⟨h1, h2⟩ := h D hD v hv z hz hE l hl
  refine ⟨h1, fun l' hl' hdeg => ?_⟩
  obtain ⟨u', σ, h3, h4⟩ := h2 l' hl' hdeg
  have h5 := hJ (fun τ => (F n).pageMeans B.isLocalFrameOn B.field fun t => z (t + τ))
    (by simpa only [add_zero] using hJz) u' σ h4
  have h6 (h : ∀ w, u' w = l.label.1.1.1) : l.label.1 ≠ x ∧ l.label.1 ≠ y :=
    ⟨fun h' => (h5.1 _ h).1 (by rw [h']), fun h' => (h5.1 _ h).2 (by rw [h'])⟩
  refine ⟨fun h7 => ?_, fun k h7 h8 => ?_⟩
  · subst h7
    exact h3.elim (fun h3 => h6 h3.2) fun h3 => by omega
  · rcases h3 with ⟨-, h3⟩ | ⟨-, h3⟩
    · exact absurd (by rw [h7]) (h6 h3).2
    · exact h5.2 (by simpa [h7, h8] using h3)

variable {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hy' : ∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1)
  {κ ℓ : ℝ} (C₁ : ℕ → ℝ) (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
include hy'

/-- **The competitors of the line of a disc** follow the disc, too. -/
theorem exists_forall_exists_competitor : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
      Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ V ∈ 𝓤 (Weight × PageFunction c → ℝ), ∃ (J : Finset (Weight × PageFunction c)) (r₀ : ℝ),
      0 < r₀ ∧ ∀ D₁ : ℝ, HoldsForFineFields F w A P ν ε δ fun {n d H' _ _} η N =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ (v : (y : Y) → TangentSpace (𝓡 3) y) (G₂ : ExactField (-o)), direction N.isFrame v = m →
        N.IsStill η y' G₂ → ∀ (k : ℕ) (δ₁ η₁ : ℝ)
          (R : N.RigidSurface (K₁ d H'.stretch H'.radius) κ ℓ C₁ η
            (fun ζ => stripForm (u q) (ζ.re, ζ.im)) v (G x) G₂ x.1.1 k (k + i) 1 δ₁ η₁),
        (F n).action y.1.1 + (k + i : ℕ) ≤ a →
        ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
          (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        let B := Q.opposite.datum r
        let ξ t := r • stoppedForm B.frame R.field (G x) G₂ (Real.log r ^ 2) (-t)
        ∀ l : Fin 2 → GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2,
          (l 0).label = (y, k + i) → (l 1).label = (x, k) → (l 0).degree = (l 1).degree + 1 →
          ∀ (left right : MonopoleFloer.Field Y) (path : ℝ → MonopoleFloer.Field Y)
            (h : B.IsRigidLine (fun t => R.perturbation r (-t)) (Real.log r ^ 2 + 1 + 22)
              (fun i t => R.weight i (-t)) R.test left right path),
            left ∈ lab (l 0) → right ∈ lab (l 1) →
            (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 path t) ^ 2 ≤ D₁ * r) →
            ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
              (Z : TameFamily B.isLocalFrameOn B.field X) (z : ℝ → MonopoleFloer.Field Y),
              IsFlowOn B.isLocalFrameOn B.field (fun t _ => (R.perturbation r (-t), 0)) univ z →
              ∑ j ∈ J, ((F n).pageMeans B.isLocalFrameOn B.field z j -
                discMeans (fun h => C h.1) (u q) 0 j) ^ 2 ≤ r₀ →
              |B.velocityFlux ξ z - B.velocityFlux ξ path| ≤ r →
              (∀ T ≥ Real.log r ^ 2 + 1 + 22, h.drop (z (-T)) (z T) ≤ h.drop left right) →
              (∃ ε θ x' y' z', h.IsNearbySequence Z ε θ x' y' z' ∧ ∃ g : ℕ → Y → ℂ,
                (∀ n, g n ∈ gaugeGroup Y) ∧ TendsToPath B.frame univ
                  (fun n t => gaugeField B.isLocalFrameOn B.field (g n) (z' n t)) z) →
              ∃ γ ∈ gaugeGroup Y, let z₁ t := gaugeField B.isLocalFrameOn B.field γ (z t)
                (∀ a b, a ≤ b →
                  ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 z₁ t) ^ 2 ≤ (4 * D₁ + 1) * r) ∧
                (∀ᶠ t in atBot, z₁ t ∈ lab (l 0)) ∧ (∀ᶠ t in atTop, z₁ t ∈ lab (l 1)) ∧
                (∀ τ, (discMeans (fun h => C h.1) (u q) τ,
                  (F n).pageMeans B.isLocalFrameOn B.field fun t => z₁ (t + τ)) ∈ V) ∧
                ∃ left' right', IsMovingLine B.isLocalFrameOn B.field
                    (fun t => R.perturbation r (-t)) left' right' z₁ ∧
                  (∃ g ∈ gaugeGroup Y, gaugeField B.isLocalFrameOn B.field g left' = left) ∧
                  ∃ g ∈ gaugeGroup Y, gaugeField B.isLocalFrameOn B.field g right' = right := by
  have hfin : Finite E.Generator := AnalyticBridge.finite_generator E
  have hS : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have hkT (x : E.spinGenerators s) (k : ℕ) (h : (F 0).action x.1.1 + k ≤ a) : (k : ℝ) < T := by
    obtain ⟨n, hn⟩ := hv.exists
    have h1 := PlugField.action_nonneg hn.hasMildZeros (x := x.1.1) fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (hgT x) h).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    rw [hF.action_eq] at h1
    linarith
  have hcb : Disjoint (c.symm '' closedBall 0 1) (Manifold3.circleSet E.lower) := by
    refine disjoint_iUnion_right.2 fun i => (hD.disjoint_upper i).symm.mono_left ?_
    exact image_mono (closedBall_subset_closedBall one_le_two)
  obtain ⟨ε₁, hε₁, h21⟩ := exists_forall_mem_of_sum_pageMeans_le hE hD hz hF ht hcl hshort hwind hv
    hw hA hLT haL hx hx' hm hm1 hC hu hui hus q
  obtain ⟨ε₂, hε₂, h23⟩ := exists_forall_holds_still hE hD hz hF ht hcl hshort hv hwind hw hA hx'
    hLT haL hx hm hm1
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε₀ hε₀ hfine K hK hK1 hK2 hK3 V hV => ?_⟩
  obtain ⟨hε₀1, hε₀2⟩ := lt_min_iff.1 hε₀
  obtain ⟨J, r₀, hr₀, h21⟩ := h21 ε₀ hε₀1 hfine K hK hK1 hK2 hK3 V hV
  refine ⟨J, r₀, hr₀, fun D₁ => ?_⟩
  have hB : HoldsForFineFields F w A P ν ε δ fun {_ _ H μ B} _ _ => H.radius 0 < B :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ H' _ _ => (eventually_gt_atTop (H'.radius 0)).mono fun _ hB =>
        .of_forall fun _ => .of_forall fun _ _ _ => hB⟩
  have h23' := h23 ε₀ hε₀2 hfine K hK hK1 hK2 hK3 1 one_pos (12 * D₁ + 2)
  refine (((h21 (4 * D₁ + 1)).and hB).and
    ((h23' x (x' x) (hx' x)).and (h23' y y' hy'))).mono ?_
  intro n d H' μ B η N _ ⟨⟨h1, hB⟩, h2, h3⟩ G G₀ Q hQ hQm hG₀ hQs v G₂ hvm hG₂ k δ₁ η₁ R hka
  have hfN (r : ℝ) (k : Fin 3) (y : Y) : Q.opposite.frame r k y = -N.frame k y := by
    rw [← hQ.frame_eq]
    exact congrArg Neg.neg (congrFun₂ (hQ.isFieldPath.frame_eq r) k y)
  obtain ⟨κ', hκ'⟩ := R.exists_isMotion (hfN 0) (hA.isClosed n) hB
  filter_upwards [h1 G G₀ Q hQ hQm hG₀ hQs κ', (h2 G G₀ Q hQ hQm hG₀ hQs (G x) (hQ.isStill x)).2,
    (h3 G G₀ Q hQ hQm hG₀ hQs G₂ hG₂).2, eventually_gt_atTop 0] with r h1 h2 h3 hr D hD lab B ξ l
    hl0 hl1 hl left right path h hleft hright hpath X _ _ _ Z z hz hJz hflux hdrop hnear
  obtain ⟨⟨b₁, hb₁⟩, hx1⟩ := h2 D hD
  obtain ⟨⟨b₂, hb₂⟩, hy1⟩ := h3 D hD
  have hlog : 0 ≤ Real.log r ^ 2 := sq_nonneg _
  -- the field at rest
  have hw0 : R.perturbation r (-(-(Real.log r ^ 2 + 1 + 22))) = r • G₂.field := by
    rw [neg_neg]
    exact congrArg _ (stoppedField_of_le hlog (by linarith)).2
  have hw1 : R.perturbation r (-(Real.log r ^ 2 + 1 + 22)) = r • (G x).field :=
    congrArg _ (stoppedField_of_le hlog (by linarith)).1
  have hmot : (F n).IsMotion (A n) B.frame κ' fun t =>
      stoppedField R.field (G x) G₂ (Real.log r ^ 2) (-t) := by
    have h4 : B.frame = Q.opposite.frame 0 :=
      funext₂ fun k y => (hfN r k y).trans (hfN 0 k y).symm
    exact h4 ▸ hκ' r
  obtain ⟨hα, hα0, hw⟩ := R.deriv_perturbation (hfN r) B.isLocalFrameOn r
  obtain ⟨hE, hE'⟩ := h.integral_sq_le_of_drop_le (by linarith) hz hα
    (fun t ht => hα0 t (by linarith)) hw hpath ((le_abs_self _).trans hflux) hdrop
  have hu0 := B.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction B.isLocalFrameOn B.field B.contMDiff_field hu0
  -- the solution in other gauges
  have hfol {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
      let z₁ t := gaugeField B.isLocalFrameOn B.field g (z t)
      ∀ m', (∀ᶠ t in atBot, z₁ t ∈ lab m') → (∃ m'' ≤ m', ∀ᶠ t in atTop, z₁ t ∈ lab m'') ∧
        ∀ m'', (∀ᶠ t in atTop, z₁ t ∈ lab m'') → m'.degree ≤ m''.degree + 1 →
          (m' = m'' → m' ≠ l 0 ∧ m' ≠ l 1) ∧ (m' = l 0 → m'' = l 1 →
            ∀ τ, (discMeans (fun h => C h.1) (u q) τ,
              (F n).pageMeans B.isLocalFrameOn B.field fun t => z₁ (t + τ)) ∈ V) := by
    intro z₁ m' hm'
    have h3 : (F n).pageMeans B.isLocalFrameOn B.field z₁ =
        (F n).pageMeans B.isLocalFrameOn B.field z :=
      (F n).pageMeans_gaugeField hdir hu0 hg (isSmoothField_slice hz.1)
    obtain ⟨h4, h5⟩ := h1 D hD _ hmot z₁ (hz.gaugeField B.contMDiff_field hu0 hg fun t _ x hx =>
      apply_gaugeField_of_isTame (h.isTame t) hu0 hdir hg hx) (fun a b hab =>
        (integral_gaugeField_eq hg hz.1 a b).trans_le ((hE a b hab).trans_eq (by ring)))
      (h3 ▸ hJz) m' hm'
    refine ⟨h4, fun m'' hm'' hdeg => ?_⟩
    obtain ⟨h6, h7⟩ := h5 m'' hm'' hdeg
    refine ⟨fun h8 => ?_, fun h8 h9 => h7 k (h8 ▸ hl0) (h9 ▸ hl1)⟩
    constructor <;> rintro rfl
    exacts [(h6 h8).2 (by rw [hl0]), (h6 h8).1 (by rw [hl1])]
  -- the monopoles at the ends
  obtain ⟨p₁, -, -, hp₁⟩ := hy1 (k + i) (hkT y (k + i) (hF.action_eq n ▸ hka))
  obtain ⟨p₂, -, -, hp₂⟩ := hx1 k (hkT x k (by
    have h4 := hright.1
    rwa [hl1, hF.action_eq n] at h4))
  have hend {i' : Fin 2} {m' : GradedLabel fun q : E.spinGenerators s × ℕ =>
      (F n).action q.1.1.1 + q.2} (h : m'.label = (l i').label) {p : MonopoleFloer.Field Y}
      (hp : p ∈ lab m') : p ∈ (F n).labelSet m ε₀ r (l i').label.1.1.1 (l i').label.2 := h ▸ hp.2.1
  have hleft' {m'} (hm' : m'.label = (l 0).label) {p} (hp : p ∈ lab m') (hps : IsStationary
      B.isLocalFrameOn B.field (fun _ => (R.perturbation r (-(-(Real.log r ^ 2 + 1 + 22))), 0)) p) :
      ∃ γ ∈ gaugeGroup Y, gaugeField B.isLocalFrameOn B.field γ p₁ = p :=
    hp₁ p (by simpa only [hl0] using hend hm' hp) (by simpa only [hw0] using hps)
  have hright' {m'} (hm' : m'.label = (l 1).label) {p} (hp : p ∈ lab m') (hps : IsStationary
      B.isLocalFrameOn B.field (fun _ => (R.perturbation r (-(Real.log r ^ 2 + 1 + 22)), 0)) p) :
      ∃ γ ∈ gaugeGroup Y, gaugeField B.isLocalFrameOn B.field γ p₂ = p :=
    hp₂ p (by simpa only [hl1] using hend hm' hp) (by simpa only [hw1] using hps)
  obtain ⟨γ, hγ, h4, h5, x₁, y₁, h6, h7, h8⟩ := h.exists_isMovingLine_of_isNearbySequence hz
    hb₁.isLabelling (fun g hg m x hx hxs k l hk hl => hb₁.gaugeField_mem hg hx hxs hk hl)
    (E := (12 * D₁ + 2) * r) (by
      rintro t (rfl | rfl)
      · simp only [hw0]
        exact hb₂.keepsLabels ⟨le_rfl, zero_le_one⟩ _ _
      · simp only [hw1]
        exact hb₁.keepsLabels ⟨le_rfl, zero_le_one⟩ _ _)
    (hE'.trans_lt (by linarith)) ⟨_, hE⟩ hl hleft hright
    (fun m' p hp hm' hps => exists_gaugeField_eq (hleft' hm' hp hps)
      (hleft' rfl hleft h.isNondegenerate_left.1.toIsStationary))
    (fun m' p hp hm' hps => exists_gaugeField_eq (hright' hm' hp hps)
      (hright' rfl hright h.isNondegenerate_right.1.toIsStationary))
    (fun g hg m' hm' => by
      obtain ⟨⟨m'', hm'', h4⟩, h5⟩ := hfol hg m' hm'
      refine ⟨m'', hm'', h4, fun h6 h7 => ?_⟩
      subst h7
      have h8 := (h5 _ h4 (by omega)).1 rfl
      exact h6.elim h8.1 h8.2) hnear
  exact ⟨γ, hγ, fun a b hab => (integral_gaugeField_eq hγ hz.1 a b).trans_le
    ((hE a b hab).trans_eq (by ring)), h4, h5, ((hfol hγ _ h4).2 _ h5 hl.le).2 rfl rfl, x₁, y₁, h6,
      h7, h8⟩

end Diagram

end SeibergWitten.HeegaardPlug
