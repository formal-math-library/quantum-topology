/-
The energy of the solutions for a moving field of a plug, by the actions of their ends.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorLevels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineSegment
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedEnergy

/-!
# The energy of lines for moving fields

A field follows a holomorphic disc between two generators of a Heegaard diagram. For a large
multiple of it the energy of a solution between monopoles near these generators is at most a
multiple of the strength, up to the flux of the curvature through the velocity of the one-forms. In
this flux we compare the curvature with that of the vacua.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_integral_le_flux`: the energy.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Zeros

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}

/-- Near the zeros of a stopped field that follows a surface the one-forms do not move. -/
private theorem eventually_form_eq [T2Space M] [CompactSpace M]
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) {s : ℝ} (hs : 0 ≤ s) {t : ℝ} {y : M}
    (hy : stoppedField R.field G₁ G₂ s t y = 0) :
    ∀ᶠ z in 𝓝 y, (∀ t, (R.field t).form z = G₁.form z) ∧ G₂.form z = G₁.form z := by
  have hN := N.contMDiff.continuous
  have h1 : N.field y = 0 := by
    by_contra h
    have h2 : 0 < N.field y ⬝ᵥ N.field y := (Finset.sum_nonneg fun _ _ =>
      mul_self_nonneg _).lt_of_ne fun h0 => h (dotProduct_self_eq_zero.1 h0.symm)
    have h3 := R.isMovingField.stoppedField_mem (x := y)
      (K := {v | min (15 / 16) (N.field y ⬝ᵥ N.field y) ≤ N.field y ⬝ᵥ v})
      (convex_halfSpace_ge ⟨dotProduct_add _, fun c => dotProduct_smul c _⟩ _)
      (isClosed_le continuous_const (continuous_const.dotProduct continuous_id)) (fun t => by
        obtain h3 | ⟨-, h3⟩ := R.isGuided.field_eq_or t y
        · rw [h3]
          exact min_le_right (15 / 16) (N.field y ⬝ᵥ N.field y)
        · exact (min_le_left _ _).trans (h3.trans_eq (dotProduct_comm _ _))) hs t
    rw [hy, mem_ofPred_eq, dotProduct_zero] at h3
    exact h3.not_gt (lt_min (by norm_num) h2)
  filter_upwards [(hN.dotProduct hN).continuousAt.eventually_lt continuousAt_const
    (show N.field y ⬝ᵥ N.field y < 1 by simp [h1])] with z hz
  have h3 (j) (p) (hp : p ∈ N.strip η j) : N.line j p ≠ z := by
    rintro rfl
    exact hz.ne (R.isGuided.isLineMap j p hp).dotProduct_self
  obtain ⟨x', hx'⟩ := R.exists_isStill
  have h4 (i : Fin 2) : (![G₁, G₂] i).form z = N.form z :=
    (hx' i).1.form_eq z (by simpa using h3)
  exact ⟨fun t => (R.isGuided.form_eq t z fun j p hp _ => h3 j p hp).trans (h4 0).symm,
    (h4 1).trans (h4 0).symm⟩

end Zeros

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hD : IsPlugDiagram E.upper E.lower c T) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) {a : ℝ} (haL : a < L) (hLT : L ≤ T)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hD hF ht hv hw hA haL hLT hx' hm hm1

/-- **The energy of a line for a moving field** is at most a multiple of the strength, up to the
flux of the curvature, compared with that of the vacua, through the velocity of the one-forms. -/
theorem exists_holds_integral_le_flux : ∃ ε₀ > 0, ∃ D : ℝ, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (x y : E.spinGenerators s) (y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
      (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) →
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → ∀ G₂, N.IsStill η y' G₂ →
        ∀ (K κ ℓ : ℝ) (C : ℕ → ℝ) (q : ℂ → E.SymProduct) (v : (y : Y) → TangentSpace (𝓡 3) y)
          (k l i : ℕ) (δ₁ η₁ : ℝ) (σ₀ : Option ℂ)
          (R : N.RigidSurface K κ ℓ C η q v (G x) G₂ x.1.1 k l i δ₁ η₁ σ₀),
        direction N.isFrame v = m → (F n).action x.1.1 + k ≤ a → (F n).action y.1.1 + l ≤ a →
        ∀ᶠ r in atTop,
          let B := Q.opposite.datum r
          let S := Real.log r ^ 2
          ∀ (b : Fin i → ℝ → ℝ) (ζ : Fin i → Y → Fin 3 → ℝ) (left right : MonopoleFloer.Field Y)
            (path z : ℝ → MonopoleFloer.Field Y), ∀ γ ∈ gaugeGroup Y,
            (∀ t, path t = gaugeField B.isLocalFrameOn B.field γ (reverseField z t)) →
            B.IsRigidLine (fun t => R.perturbation r (-t)) (S + 23) b ζ left right path →
            left ∈ (F n).labelSet m ε₁ r y.1.1 l → right ∈ (F n).labelSet m ε₁ r x.1.1 k →
            ∀ (W : ℝ → Y → Fin 3 → ℝ) (τ : ℝ → Y → Fin 3 → Fin 3 → ℝ),
              (∀ t, IsVacuumData N.isFrame v (stoppedField R.field (G x) G₂ S t) (W t) (τ t)) →
              ∀ t₀ t₁, t₀ ≤ t₁ → ∫ t in t₀..t₁, fieldNorm N.frame 0 (timeDeriv 1 z t) ^ 2 ≤
                r * (D + |∫ t, ∫ y, deriv (fun t => stoppedForm N.frame R.field (G x) G₂ S t y) t ⬝ᵥ
                  (starCurvature N.isFrame v (z t).1 y - W t y) ∂frameVolume N.frame|) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  obtain ⟨ε₀, hε₀, hnear⟩ :=
    exists_forall_abs_level_sub_le_of_mem_labelSet hD hF hA.toIsShrinking hm hm1
  refine ⟨ε₀, hε₀, 4 * Real.pi * (a + 4), fun ε₁ hε₁ hfine x y y' hy' => ?_⟩
  obtain ⟨μ', hμ', hμg⟩ := exists_pos_mul_lt one_half_pos ((E.genus + 1 - 1 : ℕ) : ℝ)
  let p (j : Bool) : E.spinGenerators s := cond j y x
  have hp (j : Bool) : (p j).1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) :=
    ⟨(p j).1.2.2, (p j).1.2.1⟩
  have hseg := hA.holds_exists_function hF hD ht hv hw hp (x' := fun j => cond j y' (x' x))
    (by rintro (_ | _); exacts [hx' x, hy']) hμ'
  have hn : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => _ :=
    .of_eventually (((hnear ε₁ hε₁ hfine).and hv).mono fun n hn _ => hn)
  refine (hseg.and hn).mono fun {n d H μ B} η N _ h G G₀ Q hG hQm G₂ hG₂ K κ ℓ C q v k l i δ₁ η₁ σ₀
    R hv hk hl => ?_
  obtain ⟨⟨f, hf, hseg⟩, hnear, hvn⟩ := h
  have hpos (x : E.Generator) : 0 ≤ (F n).action x.1 := by
    refine PlugField.action_nonneg hvn.hasMildZeros fun h => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points ⟨x.2.2, x.2.1⟩ h).1
    exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
  -- the levels of the ends
  have hlevel (j : Bool) {G' : ExactField (-o)} (h : N.IsStill η (cond j y' (x' x)) G') {k : ℕ}
      (hk : (F n).action (p j).1.1 + k ≤ a) : ∃ (H : ExactField (-o)) (β : ℝ), H.HasMildZeros ∧
        (H.frame = N.frame ∧ H.field = G'.field ∧ H.form = G'.form + differential (𝓡 3) f) ∧
        H.IsZeroEnergy m β ∧ ∀ᶠ r in atTop, ∀ (h : IsTame (Q.opposite.datum r).isLocalFrameOn
            (Q.opposite.datum r).field fun _ => (r • G'.field, 0)) z,
          IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
            (fun _ => (r • G'.field, 0)) z → z ∈ (F n).labelSet m ε₁ r (p j).1.1 k →
          ∀ i, (Q.opposite.datum r).HasDegree z i →
            |(Real.pi * r)⁻¹ * ((Q.opposite.datum r).perturb h).value z i + β -
              ((F n).action (p j).1.1 + k)| ≤ 2 := by
    obtain ⟨G'', h1, h2, h3, h4, h5, h6⟩ := hseg j G' h
    have hQ : IsFieldPath Q (G'' 0) :=
      ⟨fun t => (hG.isFieldPath.frame_eq t).trans (hG.frame_eq.trans (h2 0).symm),
        fun t y => h4 G₀ hG.frame_eq hG.form_eq ▸ hG.isFieldPath.form_eq t y⟩
    obtain ⟨β, hβ, hlev⟩ := hnear G'' h1.toIsMildPath μ' hμg.le h5 a
    refine ⟨G'' 1, β 1, h1.hasMildZeros 1 (right_mem_Icc.2 zero_le_one), ⟨h2 1, h3, h6⟩,
      hβ 1 (right_mem_Icc.2 zero_le_one), ?_⟩
    filter_upwards [hlev] with r hr hT z hz hzk i hi
    have h7 := hr 1 (right_mem_Icc.2 zero_le_one) Q.opposite r (h1.frame_opposite hQ r 1) hQm
    rw [h3] at h7
    exact h7 hT z hz _ (hp j) k (by linarith [hpos (p j).1]) hzk hk i hi
  obtain ⟨H₁, β₁, hH₁, hHG₁, hβ₁, h1⟩ := hlevel false (hG.isStill x) hk
  obtain ⟨H₂, β₂, hH₂, hHG₂, hβ₂, h2⟩ := hlevel true hG₂ hl
  filter_upwards [h1, h2, eventually_gt_atTop 0] with r h1 h2 hr
  intro D S b ζ left right path z γ hγ hz h hleft hright W τ hW t₀ t₁ ht
  have hQf : Q.frame r = N.frame := (hG.isFieldPath.frame_eq r).trans hG.frame_eq
  have hdir : direction N.isFrame v =
      direction (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field := by
    funext y
    have h3 : ∑ j, m y j ^ 2 = 1 := by simpa only [sq, dotProduct] using hm1 y
    refine Eq.trans ?_ (Q.opposite.direction_datum r y).symm
    change _ = (√(∑ j, Q.direction y j ^ 2))⁻¹ • Q.direction y
    rw [hv, hQm, h3, Real.sqrt_one, inv_one, one_smul]
  have hS : 0 ≤ S := sq_nonneg _
  obtain ⟨k', l', hk', hl', h3⟩ := R.isMovingField.exists_integral_le_flux (he := N.isFrame)
    (u := v) (D := Q.opposite.datum r) (hG.isStill x).frame_eq (by rw [← hQf]; rfl) hdir rfl hS
    (by linarith) (fun t y hy => eventually_form_eq R hS hy) hf hH₁ hH₂ hHG₁ hHG₂
    (hv.symm ▸ hβ₁) (hv.symm ▸ hβ₂) hγ hz h hW
  have hw := stoppedField_of_le (F := R.field) (G := G x) (G' := G₂) (R := S) (t := S + 23) hS
    (by linarith)
  have hL : R.perturbation r (-(-(S + 23))) = r • G₂.field := by
    rw [neg_neg]
    exact congrArg (r • ·) hw.2
  have hR : R.perturbation r (-(S + 23)) = r • (G x).field := congrArg (r • ·) hw.1
  have hTL := h.isTame (-(S + 23))
  have hTR := h.isTame (S + 23)
  have hsL : IsStationary D.isLocalFrameOn D.field (fun _ => (R.perturbation r (-(-(S + 23))), 0))
    left := h.isNondegenerate_left.1.toIsStationary
  have hsR : IsStationary D.isLocalFrameOn D.field (fun _ => (R.perturbation r (-(S + 23)), 0))
    right := h.isNondegenerate_right.1.toIsStationary
  rw [hL] at hTL hsL
  rw [hR] at hTR hsR
  have hπr : 0 < Real.pi * r := by positivity
  have key (L₁ L₂ I : ℝ) (h4 : (Real.pi * r)⁻¹ * L₁ + β₂ - ((F n).action y.1.1 + l) ≤ 2)
      (h5 : -2 ≤ (Real.pi * r)⁻¹ * L₂ + β₁ - ((F n).action x.1.1 + k)) :
      4 * (L₁ + Real.pi * r * β₂ - (L₂ + Real.pi * r * β₁)) + r * I ≤
        r * (4 * Real.pi * (a + 4) + |I|) := by
    have h6 : L₁ + Real.pi * r * β₂ ≤ Real.pi * r * (a + 2) := by
      rw [← inv_mul_le_iff₀ hπr, mul_add, inv_mul_cancel_left₀ hπr.ne']
      linarith
    have h7 : Real.pi * r * -2 ≤ L₂ + Real.pi * r * β₁ := by
      rw [← le_inv_mul_iff₀ hπr, mul_add, inv_mul_cancel_left₀ hπr.ne']
      linarith [hpos x.1, (k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hr.le)
    linarith
  exact (h3 hTL hTR t₀ t₁ ht).trans (key _ _ _ (abs_le.1 (h2 hTL left hsL hleft k' hk')).2
    (abs_le.1 (h1 hTR right hsR hright l' hl')).1)

end SeibergWitten.HeegaardPlug
