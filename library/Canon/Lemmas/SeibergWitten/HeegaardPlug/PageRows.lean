/-
Operators at the lines of a page with modes in the place of the clocks, for all fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageModes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PairBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneAxis

/-!
# The clocks of a page as modes

The solutions of the Seiberg-Witten equations along a page have two clocks. In operators on paths
their equations may be replaced by those for two modes, which belong together for the complex
structure. This holds for all fine fields.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.exists_holds_rows`
-/

open Complex Filter HeegaardFloer Manifold Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Modes in the place of the clocks of a page**, for all fine fields. The two modes belong
together for the complex structure, and they are small off the supports of the clocks. -/
theorem IsAligning.exists_holds_rows [ConnectedSpace M] {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f)
    (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F) (hD : IsPlugDiagram a b c T)
    (X : (F 0).PageDisc) : ∃ η₀ > 0, ∃ O ∈ 𝓝 ((0 : ℝ), X.point 0),
      ∀ {O' : Set (ℝ × M)} (Z : X.Clocks O'), O' ⊆ O →
        HoldsForFineFields F w A P ν ε δ fun η N =>
          ∀ {K κ ℓ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o}
            {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ} {k : ℕ} {δ₁ η₁ : ℝ}
            (R : N.RigidSurface K κ ℓ C η (fun _ => x) u G G x k (k + 1) 2 δ₁ η₁ (some X.time)),
            R.IsPage x' Z → η₁ ≤ η₀ → (∀ y, u y ≠ 0) →
            ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) →
            ∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ {ε₁ : ℝ}
              {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
              (s : R.toSolvable.LineStart f ε₁ x₁ x₂ z), ε₁ ≤ pairBound M g f → s.l = l →
              s.ε' = ε' → s.S = S → s.r = r →
              let V i ρ := unitMode N.isFrame u R.unit (1 / 2) f s.σ s.d s.foot
                (clockNormal N.isFrame u R.unit s.σ (R.weight i) (R.test i)) ρ
              Tendsto (fun ρ => pathMean N.frame fun t y =>
                turnPair (R.unit t y) (direction N.isFrame u y) (V 0 ρ t y) + V 1 ρ t y)
                  atTop (𝓝 0) ∧
                (∀ i, ∀ {β : ℝ → M → ℝ}, HasBoundedDerivs N.frame β →
                  (∀ t, ∀ y ∈ tsupport (R.test i), β t y = 0) →
                    Tendsto (fun ρ => pathMean N.frame fun t y => β t y • V i ρ t y) atTop (𝓝 0)) ∧
                ∃ ε₂ > 0, ∀ᶠ ρ in atTop, (∀ i, IsTestField univ (V i ρ)) ∧
                  HaveSameSigns N.isFrame u ε₂ (s.A ρ) (s.φ ρ)
                    (fun i => clockField N.isFrame (R.weight i) (R.test i)) fun i => V i ρ := by
  have hε₀ := pairBound_le_rows M g hf
  obtain ⟨η₀, -, hη₀, H⟩ :=
    (StillSet.HasSurface.eventually_exists_eq_of_rows (Y := M) hf).choose_spec
  have hT := hD.lt
  have hX : X.time.im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [X.im_time]
    constructor <;> linarith
  have h0 : ((0 : ℝ), X.point 0) = (F 0).backMap (2 + I * X.time, X.place 0) := by
    rw [← (F 0).planeMap_zero, ← X.planeMap_eq (z := 0) (by simpa using X.radius_pos.le), zero_re]
  obtain ⟨O, hO, hOF⟩ := hF.exists_hasPlaneChart hT hX (X.place 0)
  refine ⟨η₀ / (Nat.card (Fin g ⊕ Fin g) + 1), by positivity, O, h0 ▸ hO, fun {O'} Z hO' =>
    .of_isFlat ⟨0, 0, 1, one_pos, fun l d H' a₀ a₁ b₁ _ _ _ _ _ => ?_⟩⟩
  filter_upwards [hOF, hA.eventually_time (1 / 8) (by norm_num),
    hA.tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hOn hAt hεn
  refine .of_forall fun α H'' hH _ => ?_
  filter_upwards [eventually_gt_atTop (H'.radius 0)] with B hB
  refine .of_forall fun η => ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ N _ K κ ℓ C u G x x' k δ₁ η₁ R hR hη₁ hu0 hu
  obtain ⟨hirr, S₁, hS₁⟩ := R.toSolvable.irrational_and_isNonresonant hD.irrational
  have h1 := H hu0 hu R.hasSurface (R.areCutoffs.mono hη₁) (fun _ _ => hirr)
    ⟨S₁, fun _ => hS₁⟩ R.isInvertibleWith.isInvertible even_two fun i => ⟨R.contDiff_weight i,
      R.hasCompactSupport_weight i, R.contMDiff_test i,
      disjoint_left.2 fun y hy h => (R.notMem_tsupport i y hy).1 (.inr h),
      fun _ s hs => (R.notMem_tsupport i _ hs).2 s rfl⟩
  filter_upwards [h1] with l h1
  filter_upwards [h1] with ε' h1
  filter_upwards [h1] with S h1
  filter_upwards [h1] with r h1 ε₁ x₁ x₂ z s hε h2 h3 h4 h5
  obtain ⟨h6, h7⟩ := h1 s (hε.trans hε₀) h2 h3 h4 h5
  refine ⟨h6 0 1 fun p hp h8 => ?_, h7⟩
  exact hR.clockNormal_eq_neg_mul hT (hA.isClosed n) (fun y hy => by
      simpa only [hF.winding_eq n] using hAt y hy) hμ ⟨hA.pos_left n, hεn⟩ (hH.radius_eq ▸ hB)
    (funext fun x => by rw [PlugField.planeMap_eq, PlugField.planeMap_eq, hF.back_eq n,
      hF.backHeight_eq n]) (fun p hp => hOn.exists_winding_eq (by linarith) (hO' hp))
    s.isCurveSetting s.isPositiveMultiple hp h8

end SeibergWitten.HeegaardPlug
