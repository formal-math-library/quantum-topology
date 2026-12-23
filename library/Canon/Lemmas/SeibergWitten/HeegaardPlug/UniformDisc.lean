/-
Uniform surfaces of regular holomorphic discs exist for all fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformGuided

/-!
# Uniform surfaces exist

For each regular holomorphic disc of a Heegaard diagram there is a moving field that follows it, for
all fine fields. So its surface is rigid, with bounds that do not depend on the height of the
barriers on the handles.

## Main result

* `SeibergWitten.HeegaardPlug.exists_uniformSurface`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer
open Manifold Metric Set
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The surfaces of regular discs**, for all fine fields. Their bounds do not depend on the height
of the barriers. -/
theorem exists_uniformSurface (hD : IsPlugDiagram a b c T) (hF : IsThinning F) {H₁ H₂ : Set M}
    (hFH : ∀ n, (F n).HasClasses H₁ H₂) {E : ℝ}
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField E 0)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : SymmetricProductSpace S g} {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {n : ℕ} (D : RegularDisc p a b (c.symm 0) x y f n)
    (Dx : RegularDisc p a b (c.symm 0) x x (.const _ x) 0)
    (Dy : RegularDisc p a b (c.symm 0) y y (.const _ y) 0) {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x) {δ₁ η₁ : ℝ} (hδ₁ : 0 < δ₁) (hη₁ : 0 < η₁) :
    let q (ζ : ℂ) := stripForm f (ζ.re, ζ.im)
    let m := {ζ ∈ verticalStrip 0 1 | c.symm 0 ∈ points (q ζ)}.ncard
    ∃ C' : Fin n → StripClock q (c.symm '' closedBall 0 1), D.AreClocks C' ∧
      ∃ (κ ℓ : ℝ) (C : ℕ → ℝ) (e : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (y' : Fin g ⊕ Fin g → ℝ)
        (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), 0 < κ ∧ 0 < ℓ ∧
        (∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (e j) ∧ ∀ s, ∀ r ∈ Ico 0 ℓ,
          P j (e j (s, r)) ∈ points (stripForm f (1 / 2 + zeroSign j * (1 / 2 - r), s))) ∧
        (∀ j, P j (y' j) ∈ points y) ∧ AreLiftedEnds P x' y' ∧
        HoldsWithScale F w A P ν ε δ fun {i d H _ _} s η N =>
          ∀ {u : (x : M) → TangentSpace (𝓡 3) x}
            (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
            (hu0 : ∀ x, u x ≠ 0), N.IsFitting (direction N.isFrame u) →
            (∀ t, SymmetricProductSpace.mk t = x → IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i)
              (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ t)
                (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0))) →
            ∀ G₁ G₂, N.IsStill η x' G₁ → N.IsStill η y' G₂ → ∀ k : ℕ, (k + m : ℕ) < T →
              ∃ R : N.RigidSurface (K d H.stretch H.radius) κ ℓ C η q u G₁ G₂ x k (k + m) n δ₁ η₁,
                R.HasClocks C' ∧ R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube)
                  (fun _ => k) (fun _ => k) (fun _ => k + m) (fun _ => (F i).short.rotation 0)
                  R.ends (N.surface q R.curve) R.σ R.weight R.test ∧ R.IsUniform s e := by
  intro q m
  have hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) := by
    rw [← D.isWhitneyDisk.1 ⟨-I, by simp⟩ rfl]
    exact ⟨D.isWhitneyDisk.2.2.1 _ (by simp) (by simp), D.isWhitneyDisk.2.2.2 _ (by simp) (by simp)⟩
  obtain ⟨hxn, hxc⟩ := hD.nodup_points hx
  have h12 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hKc : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (c.continuousOn_symm.mono (h12.trans hD.closedBall_subset))).isClosed
  obtain ⟨C', hC'⟩ := D.exists_areClocks hKc hxn fun s hs h => hxc s hs (image_mono h12 h)
  obtain ⟨κ, ℓ, d₁, C, e, y', hκ, hℓ, he, hy', hxy, hex, hguide⟩ := exists_isGuided (o := o)
    (ι := ι) (T := T) (L := L) hD D.isWhitneyDisk D.isHolomorphicDisk D.isSmoothUpToBoundary
    D.hasExponentialEnds D.isCleanAt hw hA.pos (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) hx'
  obtain ⟨d₀, K, hK⟩ := exists_forall_handle ⟨d₁, hguide⟩
  have he' (j) : IsEdge (zeroSign j) κ ℓ C (ν j) (e j) ∧ ∀ s, ∀ r ∈ Ico 0 ℓ,
      P j (e j (s, r)) ∈ points (stripForm f (1 / 2 + zeroSign j * (1 / 2 - r), s)) :=
    ⟨(he j).mono le_rfl (by linarith) fun k => (abs_of_nonneg ((he j).nonneg (by linarith) k)).le,
      fun s r hr => (hex j s r ⟨hr.1, by linarith [hr.2]⟩).2⟩
  refine ⟨C', hC', κ, ℓ, C, e, y', K, hκ, hℓ, he', hy', hxy, ?_⟩
  have hg : HoldsForFineFields F w A P ν ε δ fun {i d H μ _} η N =>
      ∀ G₁ G₂, N.IsStill η x' G₁ → N.IsStill η y' G₂ →
      ∃ (G : ℝ → ExactField o) (e' : Fin g ⊕ Fin g → ℝ × ℝ → ℂ),
        let ξ j := (N.guide j (e' j)).curve
        IsMovingField G (A i) G₁ G₂ ∧ N.IsGuided (K d H.stretch H.radius) κ ℓ η q G ξ
          (fun j => curlField (N.edgeForm η j (e' j))) ∧
        IsMovingCurve G N.offAxes (N.surface q ξ) ∧
        (∀ j s, ∀ t ∈ Ioc (-ℓ) 0, ξ j (s, t) =
          e j (s / (1 - 2 * ε i + 2 * μ), (μ - t) / (1 - 2 * ε i + 2 * μ))) ∧
        (∀ s x, ‖deriv (fun s => formField N.frame (G s).form x) s‖ ≤
          K d H.stretch H.radius * μ * Real.exp (-κ * |s|)) ∧
        ∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (e' j) ∧
          Tendsto (fun s => e' j (s, 0)) atBot (𝓝 (x' j : ℂ)) ∧
          Tendsto (fun s => e' j (s, 0)) atTop (𝓝 (y' j : ℂ)) := by
    refine .of_isFlat ⟨0, d₀, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
    filter_upwards [hA.eventually_isProductAt, hA.eventually_le,
      hA.tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with i hFA hδ hε
    rw [← hF.page_eq i, ← hF.height_eq i] at hFA
    refine .of_forall fun α H' _ _ => ?_
    filter_upwards [eventually_ge_atTop (H'.radius (d + 1) + 1)] with B hB
    obtain ⟨H₀, hH₀, h⟩ := hK d hd H'
    obtain ⟨η₂, hη₂, h⟩ := h (thin i) (F i) (A i) (ε i) (δ i) B (hA.isClosed i)
      ⟨hA.pos_left i, hε⟩ ⟨hA.pos_right i, hδ⟩ (by rwa [hH₀]) hFA
    filter_upwards [Ioc_mem_nhdsGT hη₂] with η hη
    filter_upwards [h η hη] with μ h N _ G₁ G₂ h₁ h₂
    obtain ⟨G, ξ, V, hG, hGu, hGc, hξe, -, hG', e', he'⟩ := h N G₁ G₂ h₁ h₂
    obtain rfl : ξ = fun j => (N.guide j (e' j)).curve := funext fun j => (he' j).2.1
    obtain rfl : V = fun j => curlField (N.edgeForm η j (e' j)) := funext fun j => (he' j).2.2.1
    exact ⟨G, e', hG, hGu, hGc, hξe, hG', fun j => ⟨(he' j).1, (he' j).2.2.2⟩⟩
  refine ((exists_uniformSurface_of_isGuided hD hF hFH hv hshort hA hw D Dx Dy hC' hκ hℓ
    (fun j => (he' j).1) (fun j => (he' j).2) hx' hy' hδ₁ hη₁ C K rfl).and hg.holdsWithScale).mono
      fun {i d H μ B} s η N h => ?_
  intro u hu hu0 hfit hux G₁ G₂ h₁ h₂ k hk
  obtain ⟨G, e', h3, h4, h5, h6, h7, h8⟩ := h.2 G₁ G₂ h₁ h₂
  obtain ⟨R, -, -, -, h9⟩ := h.1 hu hu0 hfit hux G₁ G₂ h₁ h₂ k hk G e' h3 h4 h5 h6 h7 h8
  exact ⟨R, h9⟩

end SeibergWitten.HeegaardPlug
