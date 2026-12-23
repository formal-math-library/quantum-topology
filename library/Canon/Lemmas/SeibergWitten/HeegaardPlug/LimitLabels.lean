/-
Limits of pairs near the generators of a plug.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClearPairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillLabel

/-!
# Limits of pairs with labels

The solutions for large perturbations of a plug have labels. A stationary pair that is a limit of
pairs with labels has one of these labels itself. We need the equations of the plug off small sets
only.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_exists_mem_gradedSet_of_isPathOff`: solutions off small
  sets.
* `SeibergWitten.HeegaardPlug.exists_forall_exists_mem_gradedSet`: stationary pairs.
-/

open Filter HeegaardFloer Metric Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hA : IsShrinking F A) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1) {J : Type*}
  {q : J → SymmetricProductSpace S g}
  (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
include hD hF hA hd hd1 hqT

/-- **Limits of pairs with labels** have labels, if they solve the equations of the plug off the
sets `A n` and the degrees `E` depend on the phases only. -/
theorem exists_forall_exists_mem_gradedSet_of_isPathOff : ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε →
    ∀ K : Set S, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
      ∀ c₀ : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) → ∀ᶠ n in atTop,
        ∀ᶠ r in atTop, ∀ E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ,
          (∀ q z w, (F n).IsClear d K z → (F n).IsClear d K w →
            (F n).phaseClass d K z w = 1 → E q z = E q w) → ∀ x, MonopoleFloer.IsSmoothField x →
              (F n).IsPathOff (A n) d 0 r (fun _ => (-x.1, (√r)⁻¹ • x.2)) →
                ∀ f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
                  IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ →
                  (∀ k, ∀ δ > 0, ∃ l, ∃ y ∈ (F n).gradedSet d ε r c₀ E q l,
                    MonopoleFloer.IsSmoothField y ∧ MonopoleFloer.fieldNorm f k (y - x) < δ) →
                    ∃ l, x ∈ (F n).gradedSet d ε r c₀ E q l := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_hasLabel_of_isPathAt hD hF hA hd hd1
  refine ⟨ε₁, hε₁, fun ε hε hε' K hK hK1 hK2 c₀ hc₀ => ?_⟩
  filter_upwards [h1 ε hε hε', hF.eventually_isThin hD.lt] with n h1 h4
  filter_upwards [h1, eventually_gt_atTop 0] with r h1 hr E hE x hx hxA f hf hlim
  obtain ⟨C, hC, hC'⟩ := exists_norm_le_fieldNorm hf
  obtain ⟨l, y, ⟨hy1, ⟨x', hx's, hx'l, hyx'⟩, hyE⟩, hys, hyx⟩ :=
    hlim 2 (√r / (32 * (C + 1))) (by positivity)
  have hsc {w : MonopoleFloer.Field M} (hw : MonopoleFloer.IsSmoothField w) :
      MonopoleFloer.IsSmoothField (w.1, (√r)⁻¹ • w.2) :=
    ⟨hw.1, (contMDiff_const (c := (√r)⁻¹) (I' := 𝓘(ℝ, ℝ))).smul hw.2⟩
  have h6 (z : M) : ‖(√r)⁻¹ • x.2 z - x'.2 z‖ ≤ 1 / 16 := by
    have h8 := (hC' (y - x) ⟨hys.1.sub hx.1, hys.2.sub hx.2⟩ z).2
    have h9 : ‖(√r)⁻¹ • (y - x).2 z‖ ≤ 1 / 32 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      refine h8.trans ((mul_le_mul_of_nonneg_left hyx.le hC).trans ?_)
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg r]
    have h10 : (√r)⁻¹ • x.2 z - x'.2 z = ((√r)⁻¹ • y.2 z - x'.2 z) - (√r)⁻¹ • (y - x).2 z := by
      show _ = _ - (√r)⁻¹ • (y.2 z - x.2 z)
      module
    rw [h10]
    exact (norm_sub_le _ _).trans (by linarith [hyx' z])
  have h7 := h1 _ (isSmoothField_slice hxA.1 0) hxA.2.1 (q l.label.1) (hqT _) l.label.2
    (hc₀ _ _ (by rwa [← hF.action_eq n])) x' hx's hx'l h6
  refine ⟨l, hy1, ⟨(x.1, (√r)⁻¹ • x.2), hsc hx, h7, by simp⟩, ?_⟩
  have h8 {w : MonopoleFloer.Field M} (hw : MonopoleFloer.IsSmoothField w)
      (hwx : ∀ z, ‖(√r)⁻¹ • w.2 z - x'.2 z‖ ≤ 1 / 16) :=
    hx'l.isClear hd hd1 ((hF.isFine_iff n).2 hε') hK1 hK2 (hqT _) (hsc hw) hwx
  rw [← hyE]
  refine hE _ _ _ (h8 hx h6) (h8 hys fun z => (hyx' z).le.trans (by norm_num)) ?_
  exact hx'l.phaseClass_eq_one hd hd1 ((hF.isFine_iff n).2 hε') hK1 hK2 (hqT _) h4
    hK.isCompact (hsc hx) h6 (hsc hys) fun z => (hyx' z).le.trans (by norm_num)

/-- **Stationary pairs that are limits of pairs with labels** have labels, for fields at rest. -/
theorem exists_forall_exists_mem_gradedSet : ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ K : Set S,
    IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
      ∀ c₀ : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) → ∀ᶠ n in atTop,
        ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
          (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ),
          ∀ᶠ r in atTop, ∀ v, (F n).IsMotion (A n) f κ (fun _ => v) →
            ∀ E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ,
            (∀ q z w, (F n).IsClear d K z → (F n).IsClear d K w →
              (F n).phaseClass d K z w = 1 → E q z = E q w) → ∀ x,
                IsStationary hf (fun x => ∑ k, d x k • f k x) (fun _ => (r • v, 0)) x →
                (∀ k, ∀ δ > 0, ∃ l, ∃ y ∈ (F n).gradedSet d ε r c₀ E q l,
                  MonopoleFloer.IsSmoothField y ∧ MonopoleFloer.fieldNorm f k (y - x) < δ) →
                  ∃ l, x ∈ (F n).gradedSet d ε r c₀ E q l := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_exists_mem_gradedSet_of_isPathOff hD hF hA hd hd1 hqT
  refine ⟨ε₁, hε₁, fun ε hε hε' K hK hK1 hK2 c₀ hc₀ => ?_⟩
  filter_upwards [h1 ε hε hε' K hK hK1 hK2 c₀ hc₀] with n h1 f hf κ
  filter_upwards [h1, (F n).eventually_norm_spinor_le ((hA.handles_subset _).trans interior_subset)
    hd hd1 hf κ, eventually_gt_atTop 0] with r h1 h2 hr v hv E hE x hx
  exact h1 E hE x hx.smooth (PlugField.isPathOff_of_isStationary (hA.isClosed _) hd1 hf hv.frame_eq
    (hv.eq_field 0) hr hx (h2 _ hv _ (isFlowOn_const hx) 0)) f hf

end SeibergWitten.HeegaardPlug
