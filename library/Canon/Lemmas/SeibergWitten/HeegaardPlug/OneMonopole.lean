/-
Solutions of the monopole equations whose ends are given monopoles near generators.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Datum
import Canon.Lemmas.MonopoleFloer.SameDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine

/-!
# The ends of solutions near a surface

Near a generator of a Heegaard diagram there is often one monopole, up to gauge. Then the solutions
near a surface between two generators tend to gauge transforms of any given monopoles near them.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.HasOneMonopole`: there is at most one monopole.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.hasOneMonopole_of_forall`: the data in the opposite frame.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.AreLines.eventually_tendsToField`: the
  ends of solutions.
-/

open Filter HeegaardFloer Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : M) → TangentSpace (𝓡 3) y} {n : M → Fin 3 → ℝ} {ε r : ℝ}
  {x : SymmetricProductSpace S g} {k : ℕ}

/-- Two monopoles near a generator are gauge transforms of each other, if this is true in the
opposite frame. -/
private theorem PlugField.exists_gaugeField_eq_of_areOpposite (ho : AreOpposite e e' u u' 0 0)
    (hu0 : ∀ y, u y ≠ 0) {f : M → Fin 3 → ℝ} {z : MonopoleFloer.Field M}
    (h : ∀ z' ∈ F.labelSet n ε r x k, IsStationary he' u' (fun _ => (f, 0)) z' →
      ∃ γ ∈ gaugeGroup M, gaugeField he' u' γ z = z') {x₁ x₂ : MonopoleFloer.Field M}
    (h₁ : IsStationary he u (fun _ => (f, 0)) x₁) (hl₁ : F.HasLabel n ε x k (x₁.1, (√r)⁻¹ • x₁.2))
    (h₂ : IsStationary he u (fun _ => (f, 0)) x₂) (hl₂ : F.HasLabel n ε x k (x₂.1, (√r)⁻¹ • x₂.2)) :
    ∃ γ ∈ gaugeGroup M, gaugeField he u γ x₁ = x₂ := by
  have ho' := areOpposite_form ho f
  have key {y : MonopoleFloer.Field M} (hy : IsStationary he u (fun _ => (f, 0)) y)
      (hl : F.HasLabel n ε x k (y.1, (√r)⁻¹ • y.2)) :
      ∃ γ ∈ gaugeGroup M, gaugeField he' u' γ z = oppositeField y := by
    refine h _ ⟨(y.1, (√r)⁻¹ • y.2), ⟨hy.smooth.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ
      ℍ[ℝ]).contMDiff.comp hy.smooth.2⟩, hl, fun y => ?_⟩ ⟨⟨hy.smooth.1.neg, hy.smooth.2⟩, ?_⟩
    · simp [oppositeField]
    · rw [ho'.gradient he he', hy.gradient_eq_zero]
      exact Prod.ext (by simp [oppositeField]) (by simp [oppositeField])
  obtain ⟨γ₁, hγ₁, e₁⟩ := key h₁ hl₁
  obtain ⟨γ₂, hγ₂, e₂⟩ := key h₂ hl₂
  have hu0' (y : M) : u' y ≠ 0 := by
    rw [ho.field]
    exact neg_ne_zero.2 (hu0 y)
  refine ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hγ₁) hγ₂, ?_⟩
  rw [← gaugeField_gaugeField hu0 hγ₂ (inv_mem_gaugeGroup hγ₁)]
  have h3 (γ : M → ℂ) (y : MonopoleFloer.Field M) :
      gaugeField he u γ y = oppositeField (gaugeField he' u' γ (oppositeField y)) := by
    rw [ho.gaugeField he he', oppositeField_oppositeField]
  rw [h3 γ₂, h3, oppositeField_oppositeField, ← e₁, gaugeField_inv_gaugeField hu0' hγ₁, e₂,
    oppositeField_oppositeField]

/-- Two monopoles for the field `G` near the generator `[x, k]` are gauge transforms of each other,
for the perturbation of the strength `r`. -/
def PlugField.HasOneMonopole (F : PlugField o ι a b c thin T L) (n : M → Fin 3 → ℝ) (ε r : ℝ)
    (x : SymmetricProductSpace S g) (k : ℕ) (G : ExactField o) : Prop :=
  ∀ ⦃e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y⦄
    ⦃he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ⦄
    ⦃u : (y : M) → TangentSpace (𝓡 3) y⦄, G.frame = e → direction he u = n →
    ∀ x₁ x₂, IsStationary he u (fun _ => (r • G.field, 0)) x₁ →
      F.HasLabel n ε x k (x₁.1, (√r)⁻¹ • x₁.2) →
      IsStationary he u (fun _ => (r • G.field, 0)) x₂ →
      F.HasLabel n ε x k (x₂.1, (√r)⁻¹ • x₂.2) → ∃ γ ∈ gaugeGroup M, gaugeField he u γ x₁ = x₂

/-- **Two monopoles near a generator are gauge transforms of each other**, if the data in the
opposite frame have only one monopole there. -/
theorem PlugField.hasOneMonopole_of_forall {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {F : PlugField o ι a b c thin T L} {G : ExactField o} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Q : DataPath M V} {v : V} (hQ : Q.frame v = fun i y => -G.frame i y)
    (hQ1 : ∀ y, Q.direction y ⬝ᵥ Q.direction y = 1) {z : MonopoleFloer.Field M}
    (h : ∀ z' ∈ F.labelSet Q.direction ε r x k, IsStationary (Q.isLocalFrameOn v) (Q.datum v).field
      (fun _ => (r • G.field, 0)) z' → ∃ γ ∈ gaugeGroup M,
        gaugeField (Q.isLocalFrameOn v) (Q.datum v).field γ z = z') :
    F.HasOneMonopole Q.direction ε r x k G := by
  rintro e he u rfl hu x₁ x₂ h₁ hl₁ h₂ hl₂
  let u₁ (y : M) := ∑ j, Q.direction y j • G.frame j y
  have hu₁ : direction he u₁ = direction he u := hu ▸ funext fun y => direction_sum_smul he (by
    rw [← hQ1 y, dotProduct]
    exact Finset.sum_congr rfl fun j _ => sq _)
  have h3 {y : MonopoleFloer.Field M} (hy : IsStationary he u (fun _ => (r • G.field, 0)) y) :
      IsStationary he u₁ (fun _ => (r • G.field, 0)) y :=
    ⟨hy.smooth, by rw [gradient_eq_of_direction_eq hu₁, hy.gradient_eq_zero]⟩
  have hu0 (y : M) : u₁ y ≠ 0 := fun h4 => by
    have h5 := hQ1 y
    rw [← congrFun (hu₁.trans hu) y] at h5
    simp [SeibergWitten.direction, h4] at h5
  rw [← gaugeField_eq_of_direction_eq hu₁]
  refine exists_gaugeField_eq_of_areOpposite (u' := (Q.datum v).field)
    ⟨hQ, funext fun (y : M) => ?_, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩ hu0 h (h3 h₁)
    hl₁ (h3 h₂) hl₂
  show ∑ j, Q.direction y j • Q.frame v j y = -∑ j, Q.direction y j • G.frame j y
  simp only [hQ, smul_neg, Finset.sum_neg_distrib]

namespace AlignedField.SolvableSurface

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {w d : ℝ} {A : Set M}
  {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε' δ μ B : ℝ}
  {N : AlignedField F A H P ν ε' δ μ B} {G₁ G₂ : ExactField o} {m j : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m j δ₁ η₁} {y : SymmetricProductSpace S g}
  {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}

/-- **The solutions near a surface tend to given monopoles** near the generators of its ends, up to
gauge, if there are no others. -/
theorem AreLines.eventually_tendsToField (hz : R.AreLines x y ε x₁ x₂ z) (hu : direction he u = n)
    (hn : ∀ y, n y ⬝ᵥ n y = 1) (h₁ : ∀ᶠ r in atTop, F.HasOneMonopole n ε r x k G₁)
    (h₂ : ∀ᶠ r in atTop, F.HasOneMonopole n ε r y m G₂) {X X' : ℝ → MonopoleFloer.Field M}
    (hX : ∀ᶠ r in atTop, IsStationary G₁.isFrame (fun y => G₁.vector (n y) y)
      (fun _ => (r • G₁.field, 0)) (X r) ∧ F.HasLabel n ε x k ((X r).1, (√r)⁻¹ • (X r).2))
    (hX' : ∀ᶠ r in atTop, IsStationary G₂.isFrame (fun y => G₂.vector (n y) y)
      (fun _ => (r • G₂.field, 0)) (X' r) ∧ F.HasLabel n ε y m ((X' r).1, (√r)⁻¹ • (X' r).2)) :
    ∀ᶠ r in atTop, ∃ γ ∈ gaugeGroup M, ∃ γ' ∈ gaugeGroup M,
      TendsToField e atBot (z r) (gaugeField he u γ (X r)) ∧
        TendsToField e atTop (z r) (gaugeField he u γ' (X' r)) := by
  subst hu
  have hu0 (y : M) : u y ≠ 0 := fun h => by
    have h1 := hn y
    simp [SeibergWitten.direction, h] at h1
  have key {G : ExactField o} (hG : G.frame = e) {f : M → Fin 3 → ℝ} {X : MonopoleFloer.Field M}
      (hX : IsStationary G.isFrame (fun y => G.vector (direction he u y) y) (fun _ => (f, 0)) X) :
      IsStationary he u (fun _ => (f, 0)) X := by
    subst hG
    exact ⟨hX.smooth, by
      rw [← gradient_eq_of_direction_eq (ExactField.direction_eq hn), hX.gradient_eq_zero]⟩
  filter_upwards [h₁, h₂, hX, hX', hz.eventually_isMovingLine, hz.eventually_hasLabel]
    with r h₁ h₂ hX hX' h3 h4
  obtain ⟨⟨-, S, w₀, w₁, hw₀, hw₁, h5⟩, h6⟩ := h3
  have h7 {t : ℝ} (ht : Real.log r ^ 2 + 1 ≤ t) : R.perturbation r (-t) = r • G₁.field ∧
      R.perturbation r t = r • G₂.field := by
    obtain ⟨h7, h8⟩ := stoppedField_of_le (F := R.field) (G := G₁) (G' := G₂) (sq_nonneg _) ht
    exact ⟨congrArg (r • ·) h7, congrArg (r • ·) h8⟩
  obtain rfl := (hw₀ _ (neg_le_neg (le_max_left S _))).symm.trans (h7 (le_max_right _ _)).1
  obtain rfl := (hw₁ _ (le_max_left S _)).symm.trans (h7 (le_max_right _ _)).2
  obtain ⟨γ, hγ, h9⟩ := h₁ R.frame_first rfl _ _ (key R.frame_first hX.1) hX.2
    (h5 _ (.inl rfl)).2.1.toIsStationary h4.1
  have hG₂ : G₂.frame = e := R.isMovingField.frame_end_eq.trans R.frame_first
  obtain ⟨γ', hγ', h10⟩ := h₂ hG₂ rfl _ _ (key hG₂ hX'.1) hX'.2
    (h5 _ (.inr rfl)).2.1.toIsStationary h4.2
  obtain ⟨q, hq, h11⟩ := h6.exists_tendsto_atTop
  refine ⟨γ, hγ, _, mul_mem_gaugeGroup hγ' hq, h9 ▸ h6.tendsto_atBot, ?_⟩
  rwa [← gaugeField_gaugeField hu0 hq hγ', h10]

end AlignedField.SolvableSurface

end SeibergWitten.HeegaardPlug
