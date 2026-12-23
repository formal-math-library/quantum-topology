/-
Signs of pairs of labels in a plug exist.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NonnegActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LiftOrder

/-!
# Signs of pairs of labels exist

The monopoles near the generators of a Heegaard diagram have labels. Each pair of labels has a sign
if lifts of the generators are chosen: it is the sign of the static ends at these lifts.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForStars_arePairSigns`: **signs of pairs of labels**, and
  common signs beside each of them.
-/

open Filter HeegaardFloer SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y} {E : AnalyticDiagram o}
  {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w) {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀)

/-- The class of the generators. -/
private theorem holdsForStars_isOver {a : ℝ}
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} :
    HoldsForStars F w A P ν ε δ a x' m Empty.elim fun {_ _ _ _ _} _ _ _ Q _ _ _ _ _ =>
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) :=
  ⟨1, one_pos, fun _ _ _ _ _ _ _ _ => .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ =>
    .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ _ _ h _ _ => .of_forall fun _ _ _ => h⟩⟩

include hE hD hz hF hcl ht hv hwind hm hm1 hw hA in
/-- **Signs of all pairs** of finitely many labels with lifts. Beside each of them there are common
signs. -/
theorem exists_holdsForStars_arePairSigns (hLT : L ≤ T) {a : ℝ} (haL : a < L)
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} {I : Type}
    [Finite I] [Nonempty I] (l : I → E.spinGenerators s × ℕ)
    (hl : ∀ i, (F 0).action (l i).1.1.1 + (l i).2 ≤ a)
    (y : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (hy : ∀ i j, P j (y i j) ∈ points (l i).1.1.1) :
    ∃ n₁ : ℕ, ∀ n₀ ≥ n₁,
      HoldsForStars F w A P ν ε δ a x' m Empty.elim fun {_ _ _ _ _} σ η N Q r _ _ _ _ =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ {ρ}, (Q.opposite.datum r).IsLimitLine ρ → ∃ σ₀ e, N.ArePairSigns Ω n₀ σ η Q r ρ σ₀ e ∧
          (∀ i, N.IsCommonSign Ω n₀ σ η Q r ρ σ₀ fun u => e u (y i, (l i).2)) ∧
          ∀ i j, l i = l j → e (y i, (l i).2) (y j, (l j).2) = e (y j, (l j).2) (y i, (l i).2) := by
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, ∀ i, (∀ j, |y i j| ≤ n₁) ∧ (l i).2 ≤ n₁ := by
    obtain ⟨C, hC⟩ := Finite.exists_le fun p : I × _ => |y p.1 p.2|
    obtain ⟨k, hk⟩ := Finite.exists_le fun i => (l i).2
    exact ⟨max ⌈C⌉₊ k, fun i => ⟨fun j => (hC (i, j)).trans ((Nat.le_ceil C).trans
      (Nat.cast_le.2 (le_max_left _ _))), (hk i).trans (le_max_right _ _)⟩⟩
  have hT (i : I) : ((l i).2 : ℝ) < T := by linarith [hF.action_nonneg hD hv (l i).1.1 0, hl i]
  borelize Y
  refine ⟨n₁, fun n₀ hn₀ => ?_⟩
  have h1 := holdsForStars_hasEndCurve (a := a) (x' := x') hE hD hz hF hcl ht hv hwind hm hm1 hw hA
    Ω n₀
  have h2 := (holdsWithScale_exists_arePairSigns hA hw hD.isCurveFamily_lower Ω n₀).holdsForStars
    (a := a) (x' := x') (m := m) (b := Empty.elim)
  have h3 := holdsForStars_symm (a := a) (x' := x') hE hD hz hF hcl ht hv hwind hm hm1 hw hA Ω n₀
  refine ((h1.and h2).and (h3.and holdsForStars_isOver)).mono ?_
  rintro n _ _ _ _ σ η N Q r - - - - ⟨⟨h1, h2⟩, h3, h4⟩ ρ hρ
  have hL (i : I) : IsEndLabel P n₀ (l i).1.1 (y i, (l i).2) :=
    ⟨fun j => ⟨hy i j, ((hn₁ i).1 j).trans (Nat.cast_le.2 hn₀)⟩, (hn₁ i).2.trans hn₀⟩
  have hC (i : I) := h1 (l i).1 _ (hL i) (hT i)
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨σ₀, e, he⟩ := h2 ⟨⟨(N.liftEnd η (l i₀).1.1 (y i₀, (l i₀).2), 0), by simp, hC i₀⟩⟩ hρ
  refine ⟨σ₀, e, he, fun i => ⟨e, (l i).1.1, _, hL i, hT i, ⟨s, (l i).1.2, h4⟩, hC i, he,
    fun _ => rfl⟩, fun i j hij => ?_⟩
  exact h3 he (l i).1 _ _ (hL i) (hij ▸ hL j) (hT i) (hT j)

end SeibergWitten.HeegaardPlug
