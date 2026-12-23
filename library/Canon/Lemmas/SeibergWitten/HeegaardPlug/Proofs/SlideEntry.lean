/-
The entries of small slides of a line in a neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FamilyClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SlideOnly
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SlowRegion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedLift
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionEntry

/-!
# Entries of small slides

A line of a generator slides in a neck. If the slide is small, there is one official solution along
it. The entry of the normal maps along the slide is the sign of this solution.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_hasEntry_slide`: the entries of small slides.
-/

open ContinuousLog Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion Real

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
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (x : E.spinGenerators s) {y : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hy : ∀ j, P j (y j) ∈ points x.1.1) (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
  (i : Fin 2)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx ha hm hm1 hy

/-- **The entries of small slides.** In the slide `i` of a turn a line slides from the place `t₀` to
`t₁` near it. Read backwards, the surface `R` of this part has solutions `z r`. For late `r` there
is one of them up to gauge transformations, and the normal maps along the part have its sign as the
entry from the generator to itself. -/
theorem exists_holds_hasEntry_slide : ∃ μ₀ > 0, ∃ ε₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ ε₁ < ε₀,
    (F 0).IsFine ε₁ → ∀ K₀ : Set E.Surface, IsClosed K₀ → Disjoint K₀ (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
      Disjoint K₀ (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K₀ → HasLogOn f univ) →
    ∀ δ₁ ≤ (1 / 10 : ℝ), ∀ η₁ ≤ (1 / 4 : ℝ),
    HoldsForFineFields F w A P ν ε δ fun {n d _ _ _} η N =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        -- the slide
        ∀ Z₀ Z₁ Θ K K', N.IsStill η y Z₀ → N.IsStill η (Function.update y j (y j + w)) Z₁ →
        N.IsTurnWay x.1.1 y j μ G₀ Z₀ Z₁ Θ K K' →
        let S := turnSlide w (y j + w) i d
        let K₁ := turnPart K i
        ∀ Z ζ Γ, ζ ∈ Ioc 0 (1 / 4) →
        let n' (p : ℂ × ℝ) : Y := N.neck j (p.1 + S.curve (0, p.2), p.2)
        MapsTo n' (lineBox S.first S.last ζ) (N.handle j).target →
        IsSlidingLine K₁ (Θ i.succ) Z n' S.first S.last ζ →
        IsSpeedFamily K₁ (Θ i.succ) Z n' S.first S.last ζ Γ →
        -- a small part of it
        ∃ κ > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, |t₁ - t₀| ≤ κ →
          let c' (t : ℝ) : ℝ := t₀ + (t₁ - t₀) * Real.smoothTransition (-t)
          ∀ k : ℕ, (F n).action x.1.1 + k ≤ a →
          ∀ (R : N.SolvableSurface (K₁ 0).isFrame (fun y => (K₁ 0).vector (m y) y) (K₁ t₁) (K₁ t₀) k
              k 0 δ₁ η₁) K₂, R.IsSliding Γ (Θ i.succ) c' (![0, 1] i) x.1.1
                (![Function.update y j (y j + w), y] i) K₂ → R.HasTimes →
          ∀ x₁ x₂ z, R.AreLines x.1.1 x.1.1 ε₁ x₁ x₂ z →
          -- the data
          ∀ X : DataPath Y, IsFieldPath X (K₁ 0) → X.direction = m → ∀ᶠ r in atTop, ∀ D,
            (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁
              r K₀ D →
            let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
            let B := X.opposite.datum r
            let b (i : Fin 0) (t : ℝ) : ℝ := R.weight i (-t)
            ∃ left right, B.IsRigidLine (fun t => r • (R.field (-t)).field) 23 b R.test left right
                (reverseField (z r)) ∧
              ∀ {ς κ' s₀ s₁ l}, B.IsLimitLine ς → SliceDatum.IsPathSign ς κ' →
                B.IsLimitAt (r • (K₁ t₀).field) left s₀ → B.IsLimitAt (r • (K₁ t₁).field) right s₁ →
                B.HasClockSign ς b R.test s₀ s₁ (reverseField (z r)) l → ∃ r₁ > 0,
                ∀ (hw : X.opposite.AreForms r fun u => r • (K₁ (t₀ + u * (t₁ - t₀))).field)
                  (σ : SignSystem (fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) a),
                  (∀ u ∈ ({0, 1} : Set ℝ), ∀ (X' : B.LabelledDatum lab a) g μ,
                    σ (hw.toPath.datum u) lab (X'.on hw u) g μ →
                      X'.HasSign ς κ' r₁ (r • (K₁ (t₀ + u * (t₁ - t₀))).field) g μ) →
                  hw.toPath.HasEntry (Icc 0 1) ((F n).reducibleValue (A n) / 4 * r ^ 2) lab (x, k) σ
                    0 1 l := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : Nonempty (E.spinGenerators s) := ⟨x⟩
  obtain ⟨μ₁, hμ₁, ε₁, hε₁, hreg⟩ := exists_holds_isRegionFamily_slow hE hD hz hF ht hcl hshort hpos
    hwind hv hw hA hx' hLT haL hx hm hm1
  obtain ⟨γ, η', C₁, hη', ε₂, hε₂, hclust⟩ := exists_holds_hasClusters hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx ha hm hm1
  obtain ⟨ε₃, hε₃, hone⟩ := exists_holds_isOnlyLine_slide hE hD hz hF ht hcl hshort hpos hwind hv hw
    hA hx' hLT haL hx hm hm1 x hy j i
  obtain ⟨μ₂, hμ₂, hμη⟩ := exists_pos_mul_lt hη' (E.genus + 1 - 1 : ℕ)
  let D₀ : ℝ := 100 * (2 + π * (|a| + 5) + 20)
  refine ⟨min μ₁ μ₂, by positivity, min ε₁ (min ε₂ ε₃), by positivity,
    fun μ hμ ε' hε' hfine K₀ hK₀ hK1 hK2 hKlog δ₁ hδ₁ η₁ hη₁ => ?_⟩
  obtain ⟨hε'1, hε'2, hε'3⟩ : ε' < ε₁ ∧ ε' < ε₂ ∧ ε' < ε₃ := by simpa only [lt_min_iff] using hε'
  obtain ⟨hμ1, hμ2⟩ := le_min_iff.1 hμ.2
  -- the lifts of the generator
  obtain ⟨C₂, hC₂⟩ := (finite_range fun k => max |y k| |Function.update y j (y j + w) k|).bddAbove
  have hC₂ k := max_le_iff.1 (hC₂ ⟨k, rfl⟩)
  have hguide := hA.holds_isGuided_const hD hw one_pos one_pos (C := fun _ => C₂)
    fun _ => (abs_nonneg _).trans (hC₂ j).1
  refine ((hreg ε' hε'1 hfine K₀ hK₀ hK1 hK2 hKlog D₀).and
    ((hclust ε' hε'2 hfine K₀ hK₀ hK1 hK2 hKlog μ
      ((mul_le_mul_of_nonneg_left hμ2 (Nat.cast_nonneg _)).trans_lt hμη)).and
      ((hone ε' hε'3 hfine D₀ δ₁ hδ₁ η₁ hη₁).and
        (hguide.and (hA.holds_sizes hF hD hwind (show (0 : ℝ) < 1 / 4 by norm_num)))))).mono ?_
  rintro n d H μ' B η N - ⟨hreg, hclust, hone, ⟨K', hguide⟩, -, hB, -, hεn, -, -, -, hAi⟩
  intro G G₀ Q hG hQ hG₀ hQs Z₀ Z₁ Θ K K'' hZ₀ hZ₁ hK S K₁ Z ζ Γ hζ n' hn' hZ hΓ
  -- the fields of the slide run forward
  have hFA : Disjoint (F n).screen (A n) :=
    (hAi.mono_right ((F n).screen_subset_inner hD.lt hεn)).symm
  have hguided : ∃ ξ X', N.IsGuided K' 1 1 η (fun _ => x.1.1) (fun _ => ![Z₁, Z₀] i) ξ X' := by
    fin_cases i
    · exact ⟨_, _, (hguide x.1.1 _ Z₁ ⟨x.1.2.2, x.1.2.1⟩ (fun k =>
        ⟨hA.mem_points_update hy j k, (hC₂ k).2⟩) hZ₁).2.2⟩
    · exact ⟨_, _, (hguide x.1.1 _ Z₀ ⟨x.1.2.2, x.1.2.1⟩ (fun k => ⟨hy k, (hC₂ k).1⟩) hZ₀).2.2⟩
  obtain ⟨ξ, X', hguided⟩ := hguided
  have hbox : n' '' (closedBall 0 (ζ / 2) ×ˢ Icc (S.first - ζ / 2) (S.last + ζ / 2)) ⊆
      N.handle j '' (ball 0 B \ ball 0 (H.radius 0)) := by
    have hS := (hK.isSlide i).isFlat
    have h1 := hS.one_le
    have h2 := hS.lt
    have h3 := hS.le_sub
    rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    have h4 : 0 ≤ p.2 := by linarith [hp'.1, hζ.2]
    refine ⟨_, ⟨N.neckPoint_mem_ball (j := j) (k := fun t => S.curve (0, t))
      (hS.contDiff_curve.continuous.comp (by fun_prop)) hζ.1 (by linarith [hζ.2]) h2.le
      (by linarith [H.strictMono_radius (show S.first < d + 1 by linarith)])
      (fun q hq => (hZ.isLocalDiffeomorphAt q hq).contMDiffAt.continuousAt.continuousWithinAt) hn'
      ⟨closedBall_subset_ball (by linarith [hζ.1]) hp, by linarith [hp'.1, hζ.1],
        by linarith [hp'.2, hζ.1]⟩, fun h => ?_⟩, rfl⟩
    exact (mem_ball_zero_iff.1 h).not_ge ((H.strictMono_radius.monotone h4).trans
      (H.radius_le_norm_neckPoint _ h4))
  obtain ⟨κ₀, hκ₀, hrun⟩ := (hK.isSlide i).exists_runsForward (hA.isClosed n) hFA hB hguided
    (hK.isStillAt i) hbox hΓ fun t _ =>
      (hK.exists_rising_slide i).imp fun f hf => ⟨hf.1, hf.2 t⟩
  -- the distance of the places
  have hpos := (F n).reducibleValue_pos (A n)
  have hvar (t : ℝ) : (F n).IsVariant (A n) (K₁ t) L μ₁ :=
    { hK.isVariant_slide i t with
      exists_mem_range := fun γ hγ h0 h hs => by
        obtain ⟨i', j', p, hp, h1, h2, h3, h4, h5⟩ :=
          (hK.isVariant_slide i t).exists_mem_range γ hγ h0 h hs
        exact ⟨i', j', p, hp, h1, h2, h3, h4, h5.trans hμ1⟩ }
  obtain ⟨κ₁, hκ₁, hreg⟩ := hreg G G₀ Q hG hQ hG₀ hQs
    ((hK.isVariantFamily_slide i).isMildPath contDiff_id)
    (fun t _ => ⟨hvar t, hΓ.eq_static t⟩) hΓ.frame_eq hΓ.contMDiff_form ⟨κ₀, hκ₀, hrun⟩
    ((F n).reducibleValue (A n) / 16) (by positivity)
  obtain ⟨κ₂, hκ₂, hone⟩ := hone G G₀ Q hG hQ hG₀ hQs Z₀ Z₁ μ Θ K K'' hZ₀ hZ₁ hK Z ζ Γ hζ hZ hΓ
  refine ⟨min κ₁ (κ₂ / 2), by positivity, fun t₀ ht₀ t₁ ht₁ ht => ?_⟩
  obtain ⟨ht1, ht2⟩ := le_min_iff.1 ht
  intro c' k hk R K₂ hR hRt x₁ x₂ z hz X hX hXm
  -- the clock
  have hc' (t : ℝ) : deriv c' t = -((t₁ - t₀) * deriv Real.smoothTransition (-t)) := by
    rw [deriv_const_add', deriv_const_mul_field, deriv_comp_neg, mul_neg]
  have hσ {t : ℝ} (h : t ≤ 0) : Real.smoothTransition t = 0 ∧ deriv Real.smoothTransition t = 0 :=
    ⟨Real.smoothTransition.zero_of_nonpos h, Real.deriv_smoothTransition_of_nonpos h⟩
  have hσ1 {t : ℝ} (h : 1 ≤ t) : Real.smoothTransition t = 1 ∧ deriv Real.smoothTransition t = 0 :=
    ⟨Real.smoothTransition.one_of_one_le h, Real.deriv_smoothTransition_of_one_le h⟩
  have hone := hone c' t₁ ht₁ t₀ ht₀
    (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_neg)))
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hσ1 ht
      obtain ⟨h3, h4⟩ := hσ (t := -t) (by linarith)
      simp [hc', c', h1, h2, h3, h4])
    (fun t => by
      have h1 := Real.smoothTransition.nonneg (-t)
      have h2 := Real.smoothTransition.le_one (-t)
      refine ⟨?_, ?_, ?_⟩
      · have h3 := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ht₀ ht₁ ⟨h1, h2⟩
        rwa [smul_eq_mul, mul_comm] at h3
      · rw [hc', abs_neg, abs_mul, abs_of_nonneg (Real.deriv_smoothTransition_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (Real.deriv_smoothTransition_le_two _)
          (abs_nonneg _)).trans (by linarith)
      · rw [show c' t - t₁ = (t₁ - t₀) * (Real.smoothTransition (-t) - 1) by ring, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans
          (by linarith))
    k hk R K₂ hR hRt x₁ x₂ z hz X hX hXm
  obtain ⟨C₀, hC₀, hentry⟩ := X.opposite.exists_forall_hasEntry fun t =>
    congrArg (fun e k y => -e k y) ((hX.frame_eq t).trans (hX.frame_eq 0).symm)
  -- the clusters
  have hZ' := (hK.isVariantFamily_slide i).comp (m := fun u => t₀ + u * (t₁ - t₀)) (by fun_prop)
  obtain ⟨b, -, hb⟩ :=
    IsMildPath.exists_continuous_isZeroEnergy (fun hγ => hZ'.isMildPath hγ) hm hm1
  filter_upwards [hreg C₀ (3 / 16 * (F n).reducibleValue (A n)) (by positivity)
      ((F n).reducibleValue (A n) / 4) (by linarith), hone,
    hclust G G₀ Q hG hQ hG₀ hQs hZ' (isCompact_Icc (a := 0) (b := 1)) fun u _ => hb u,
    eventually_ge_atTop 1]
    with r hreg hone hclust hr D hD'
  intro lab B' b'
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpr : 0 < (F n).reducibleValue (A n) * r ^ 2 := by positivity
  have hB' : B'.frame = fun k y => -(K₁ 0).frame k y :=
    congrArg (fun e k y => -e k y) (hX.frame_eq r)
  have hfield (G' : ExactField (-o)) (h : G'.frame = (K₁ 0).frame) :
      exactForm B'.isLocalFrameOn (r • formField B'.frame G'.form) = r • G'.field := by
    refine (congrArg (exactForm B'.isLocalFrameOn) ?_).trans
      (ExactField.exactForm_opposite (F := G') B'.isLocalFrameOn (by rw [hB', h]) r)
    rw [hB', ← h]
    exact congrArg (r • ·) (formField_neg _ _)
  obtain ⟨left, right, l, l', hl, hl', hrigid, hleft, hright, honly⟩ := hone D
  obtain ⟨Ξ, hΞ, hreg⟩ : ∃ Ξ : ℝ → ℝ → Y → Fin 3 → ℝ, (∀ u t, Ξ u t = r • formField B'.frame
      (Γ (t₀ + u * (t₁ - t₀) * Real.smoothTransition t)
        (-deriv (fun t => t₀ + u * (t₁ - t₀) * Real.smoothTransition t) t)).form) ∧
      B'.IsRegionFamily lab l r r (π * r)⁻¹ a (1 / 2) (D₀ * r) C₀
        (3 / 16 * (F n).reducibleValue (A n) * r ^ 2) ((F n).reducibleValue (A n) / 4 * r ^ 2)
        ((F n).reducibleValue (A n) * r ^ 2) 1 Ξ fun _ => 0 :=
    ⟨_, fun _ _ => rfl, hreg D hD' X.opposite r hB' hXm l t₀ ht₀ t₁ ht₁ ht1⟩
  have hΞ1 : Ξ 1 = fun t => r • formField B'.frame (R.field (-t)).form := by
    funext t
    rw [hΞ, hR.field_eq, hc', neg_neg, deriv_const_add', deriv_const_mul_field, one_mul]
    simp only [c', neg_neg]
    rfl
  have hΞ0 (t : ℝ) : Ξ 0 t = Ξ 0 (-1) := by
    simp only [hΞ, zero_mul, add_zero, deriv_const]
    rfl
  have hΞ2 (u : ℝ) : exactForm B'.isLocalFrameOn (Ξ u 1) =
      r • (K₁ (t₀ + u * (t₁ - t₀))).field := by
    rw [hΞ, deriv_const_add', deriv_const_mul_field, (hσ1 le_rfl).1, (hσ1 le_rfl).2, mul_one,
      mul_zero, neg_zero, hΓ.eq_static]
    exact hfield _ (hZ.frame_eq _)
  have hΞ3 : exactForm B'.isLocalFrameOn (Ξ 1 (-1)) = r • (K₁ t₀).field := by
    rw [hΞ, deriv_const_add', deriv_const_mul_field, (hσ (by norm_num)).1, (hσ (by norm_num)).2,
      mul_zero, add_zero, neg_zero, hΓ.eq_static]
    exact hfield _ (hZ.frame_eq _)
  refine ⟨left, right, ?_, fun {ς κ' s₀ s₁ l₀} hς hκ' hs₀ hs₁ hsign => ?_⟩
  · rw [← funext fun t => hfield (R.field (-t)) (by rw [hR.field_eq, hΓ.frame_eq])]
    exact hrigid
  by_cases hw' : X.opposite.AreForms r fun u => r • (K₁ (t₀ + u * (t₁ - t₀))).field
  swap
  · exact ⟨1, one_pos, fun h => (hw' h).elim⟩
  have hE : 100 * (r + (a + 5) / (π * r)⁻¹ + r + 20) ≤ D₀ * r := by
    have h1 : (a + 5) * (π * r) ≤ (|a| + 5) * (π * r) := by
      gcongr
      exact le_abs_self a
    rw [div_inv_eq_mul]
    simp only [D₀]
    linarith
  obtain ⟨r₁, hr₁, h⟩ := hentry le_rfl hreg contDiff_const (by positivity) le_rfl hr0 hr0.le
    hE (by simpa only [hl] using hk) ⟨by linarith, by linarith⟩ (by linarith) hΞ0
    (by simpa using hr0) hw' (fun u => (hΞ2 u).symm)
    (hclust D hD' hw'.toPath hXm fun u hu => ⟨by rw [hZ.frame_eq]; exact hB', rfl⟩)
    (by rw [hΞ1]; norm_num; exact hrigid) (by rw [hΞ1]; exact hleft)
    ⟨l', hl'.trans hl.symm, by rw [hΞ1]; exact hright⟩ (by rw [hΞ1]; exact honly) hς hκ'
    (hΞ3 ▸ hs₀) (by rw [hΞ2, one_mul, add_sub_cancel]; exact hs₁) hsign
  simp only [hΞ2] at h
  exact ⟨r₁, hr₁, fun _ σ hσ => hl ▸ h σ hσ⟩

end SeibergWitten.HeegaardPlug
