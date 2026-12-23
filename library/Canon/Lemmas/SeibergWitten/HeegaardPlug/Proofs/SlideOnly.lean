/-
The official solutions of small slides of a line in a neck.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NormalTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RestingLegs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SlideLimits
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlowLine
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure

/-!
# Small slides have one official solution

A line of a generator slides in a neck, slowly. Then its moving surface belongs to official
solutions from the generator to itself. If the slide is small, this solution is rigid, and it is the
only one of bounded energy.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_isOnlyLine_slide`: the solutions of small slides.
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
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
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (x : E.spinGenerators s) {y : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hy : ∀ j, P j (y j) ∈ points x.1.1) (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
  (i : Fin 2)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx hm hm1 hy

/-- **One official solution for each small slide** that takes two units of time, for late `r`. -/
theorem exists_holds_isOnlyLine_slide : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ D₀ : ℝ, ∀ δ₁ ≤ (1 / 10 : ℝ), ∀ η₁ ≤ (1 / 4 : ℝ),
    HoldsForFineFields F w A P ν ε δ fun {n d _ _ _} η N =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ Z₀ Z₁ μ Θ K K', N.IsStill η y Z₀ → N.IsStill η (Function.update y j (y j + w)) Z₁ →
        N.IsTurnWay x.1.1 y j μ G₀ Z₀ Z₁ Θ K K' →
        let S := turnSlide w (y j + w) i d
        let K₁ := turnPart K i
        ∀ Z ζ Γ, ζ ∈ Ioc 0 (1 / 4) →
        let n' (p : ℂ × ℝ) : Y := N.neck j (p.1 + S.curve (0, p.2), p.2)
        IsSlidingLine K₁ (Θ i.succ) Z n' S.first S.last ζ →
        IsSpeedFamily K₁ (Θ i.succ) Z n' S.first S.last ζ Γ →
        ∃ κ > 0, ∀ (c' : ℝ → ℝ), ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ c' →
          (∀ t ≥ 1, (c' (-t) = t₁ ∧ deriv c' (-t) = 0) ∧ c' t = t₂ ∧ deriv c' t = 0) →
          (∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ ∧ |c' t - t₁| ≤ κ) →
          ∀ k : ℕ, (F n).action x.1.1 + k ≤ a →
          ∀ (R : N.SolvableSurface (K₁ 0).isFrame (fun y => (K₁ 0).vector (m y) y) (K₁ t₁) (K₁ t₂) k
              k 0 δ₁ η₁) K₂, R.IsSliding Γ (Θ i.succ) c' (![0, 1] i) x.1.1
                (![Function.update y j (y j + w), y] i) K₂ → R.HasTimes →
          ∀ x₁ x₂ z, R.AreLines x.1.1 x.1.1 ε₁ x₁ x₂ z →
          ∀ X : DataPath Y, IsFieldPath X (K₁ 0) → X.direction = m → ∀ᶠ r in atTop,
          ∀ D : E.SymProduct × ℕ → MonopoleFloer.Field Y → ℤ,
            let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
            let B := X.opposite.datum r
            let ξ t := r • formField B.frame (R.field (-t)).form
            let w t := exactForm B.isLocalFrameOn (ξ t)
            ∃ left right l l', l.label = (x, k) ∧ l'.label = (x, k) ∧
              B.IsRigidLine w 23 (fun i t => R.weight i (-t)) R.test left right
                (reverseField (z r)) ∧
              B.IsOnlyPair lab l (ξ (-1)) left ∧ B.IsOnlyPair lab l' (ξ 1) right ∧
              ∀ left' right' z', IsMovingLine B.isLocalFrameOn B.field w left' right' z' →
                (∀ a b, a ≤ b →
                  ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 z' t) ^ 2 ≤ D₀ * r) →
                (∃ γ ∈ gaugeGroup Y, gaugeField B.isLocalFrameOn B.field γ left' = left) →
                (∃ γ ∈ gaugeGroup Y, gaugeField B.isLocalFrameOn B.field γ right' = right) →
                  ∃ γ ∈ gaugeGroup Y, ∀ t,
                    gaugeField B.isLocalFrameOn B.field γ (z' t) = reverseField (z r) t := by
  borelize Y
  have hxT : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨ε₁, hε₁, hzero⟩ := exists_holds_hasZeroLimit_slide hE hD hz hF ht hcl hshort hpos hwind hv
    hw hA hx' hLT haL hx hm hm1 x hy j i
  obtain ⟨ε₂, hε₂, hmono⟩ := exists_holds_exists_monopole_leg (s := s) hD hz hF hcl hv hwind hm hm1
    hw hA
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε' hε' hfine D₀ δ₁ hδ₁ η₁ hη₁ => ?_⟩
  obtain ⟨hε'1, hε'2⟩ := lt_min_iff.1 hε'
  have hyi (k) : P k ((![Function.update y j (y j + w), y] : Fin 2 → _) i k) ∈ points x.1.1 := by
    clear * - hA hy
    fin_cases i
    · change P k (Function.update y j (y j + w) k) ∈ points x.1.1
      rcases eq_or_ne k j with rfl | hk
      · rw [Function.update_self, ((hA.isCollar k).eq_iff _ (y k) (by simp [hA.pos])
          (by simp [hA.pos])).2 ⟨-1, by push_cast; ring⟩]
        exact hy k
      · rw [Function.update_of_ne hk]
        exact hy k
    · exact hy k
  refine (((hzero ε' hε'1 hfine D₀ δ₁ η₁).and (hmono ε' hε'2 hfine x _ hyi j
    fun d => turnSlide w (y j + w) i d)).and (hA.holds_sizes hF hD hwind one_pos)).mono
      fun {n d H μ' B} η N _ h G G₀ Q hG hQm hG₀ hs Z₀ Z₁ μ Θ K K' hZ₀ hZ₁ hK => ?_
  obtain ⟨⟨hzero, hmono⟩, hd, hB, -, -, hH, -, -, -⟩ := h
  intro S K₁ Z ζ Γ hζ n' hZ hΓ
  have hKv (t) : (F n).IsVariant (A n) (K₁ t) L μ := hK.isVariant_slide i t
  obtain ⟨κ, hκ, hzero⟩ := hzero G G₀ Q hG hQm hG₀ hs Z₀ Z₁ μ Θ K K' hZ₀ hZ₁ hK Z ζ Γ hζ hZ hΓ
  refine ⟨κ, hκ, fun c' t₁ ht₁ t₂ ht₂ hc hrest hcκ k hk R K₂ hR hRT x₁ x₂ z hz X hX hXm => ?_⟩
  have hdir : direction (K₁ 0).isFrame (fun y => (K₁ 0).vector (m y) y) = m :=
    ExactField.direction_eq hm1
  have hcore : H.core < B := by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  have hshort' : ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    rw [(hF.short_eq n).1, hF.winding_eq n]
    rintro _ ⟨p, hp, rfl⟩
    exact (hF.short_eq n).2 p ▸ hwind _ ⟨p, hp, rfl⟩
  have hkT : (k : ℝ) < T := by
    have h1 : 0 ≤ (F n).action x.1.1 := by
      obtain ⟨n', hn'⟩ := hv.exists
      rw [hF.action_eq n, ← hF.action_eq n']
      refine PlugField.action_nonneg hn'.hasMildZeros fun hp => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points hxT hp).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    linarith
  have hX1 (p : Y) : X.direction p ⬝ᵥ X.direction p = 1 := by rw [hXm, hm1]
  have hi : (![0, 1] i : ℝ) ∈ Icc (0 : ℝ) 1 := by
    clear * -
    fin_cases i <;> simp
  have hstill : N.IsStill η (![Function.update y j (y j + w), y] i) (![Z₁, Z₀] i) := by
    clear * - hZ₀ hZ₁
    fin_cases i
    exacts [hZ₁, hZ₀]
  have hone {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᶠ r in atTop, ∃ z₀,
      ∀ z' ∈ (F n).labelSet X.direction ε' r x.1.1 k,
        IsStationary (X.opposite.datum r).isLocalFrameOn (X.opposite.datum r).field
          (fun _ => (r • (K₁ t).field, 0)) z' → ∃ γ ∈ gaugeGroup Y,
            gaugeField (X.opposite.datum r).isLocalFrameOn (X.opposite.datum r).field γ z₀ =
              z' := by
    filter_upwards [hmono _ G₀ Q hstill hG.frame_eq hG.isFieldPath hG.isFitting hQm hs _ _
      (hK.isSlide i) μ (fun t _ => hKv t) _ hi (hK.isStillAt i) t ht (fun _ => K₁ t)
      (hKv t).hasMildZeros.isMildPath_const μ (fun _ _ => hKv t) ((hK.isSlide i).frame_eq t) rfl
      (.of_forall fun _ _ _ => ⟨fun _ => rfl, rfl⟩)] with r h
    have hf : X.opposite.frame r = fun k y => -(K₁ t).frame k y := by
      rw [(hK.isSlide _).frame_eq t, ← hX.frame_eq r]
      rfl
    have hw' : X.opposite.AreForms r fun _ : ℝ => r • (K₁ t).field :=
      ⟨(hKv t).hasMildZeros.isMildPath_const.isSmoothFunctionFamily_field.const_smul r,
        fun _ => ExactField.isTame_opposite (X.opposite.isLocalFrameOn r) hf _ r⟩
    obtain ⟨z, hz, -⟩ := h k hkT hw'.toPath (fun _ => hf) hXm fun _ _ => rfl
    rw [hXm]
    exact ⟨z 0, (hz 0 (by simp)).2.2⟩
  have key := hz.eventually_isOnlyLine (gen := fun x : E.spinGenerators s => x.1.1) (x := x) hRT hδ₁
    hη₁ hR.isRigidSurface ((K₁ 0).contMDiff_vector_comp hm) ((K₁ 0).vector_ne_zero hm1) hD hcore hH
    hshort' hxT (hKv t₁) (hKv t₂) (hR.exists_isLabelSection (-1, K₁ t₁) (.inl rfl))
    (hR.exists_isLabelSection (1, K₁ t₂) (.inr rfl)) ((hF.isFine_iff n).2 hfine) (E := D₀)
    (fun σ hσ hσ0 r y₁ y₂ z hr h => hzero c' t₁ t₂ hc
      ((eventually_le_atBot (-1)).mono fun t ht => by
        simpa using (hrest (-t) (by linarith)).1.1)
      ((eventually_ge_atTop 1).mono fun t ht => (hrest t ht).2.1) hcκ _ hdir k hk R hR.field_eq
        hR.surface_eq σ hσ hσ0 r y₁ y₂ z hr (by simpa only [hdir] using h))
    hX1 hX rfl (hdir.trans hXm.symm) (τ := 1) zero_le_one (fun t ht => ⟨?_, ?_⟩) ?_ hk
  · simp only [hXm] at key
    filter_upwards [key] with r h D
    obtain ⟨left, right, l, l', h1, h2, h3, h4, h5, h6⟩ := h D
    rw [show (1 : ℝ) + 22 = 23 by norm_num] at h3
    exact ⟨left, right, l, l', h1, h2, h3, h4, h5, h6⟩
  · rw [hR.field_eq, (hrest t ht).1.1, (hrest t ht).1.2, hΓ.eq_static]
  · rw [hR.field_eq, (hrest t ht).2.1, (hrest t ht).2.2, hΓ.eq_static]
  · rintro _ (rfl | rfl)
    exacts [hone ht₁, hone ht₂]

end SeibergWitten.HeegaardPlug

