/-
The entries of the parts 2 and 3 of a turn in both copies.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopyLegEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnLegs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.CopyLegFrames

/-!
# The entries of the carried part of a turn

A turn of a generator leads through eight stops. Between the stops `2` and `3` the field rests near
the curve, and between the stops `3` and `4` it is carried by diffeomorphisms. There are no static
ends at the stop `3`, but ends which are carried along. So the entries of both copies on these two
parts are products of the numbers of the static ends at the stops `2` and `4` and of one number.

## Main result

* `SeibergWitten.HeegaardPlug.holdsForTurns_leg_three_mul_eq`: **the entries of both parts.**
-/

open Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)} (hE : IsGenericDiagram E)
  (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ points x.1.1) {m : Y → Fin 3 → ℝ}
  (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (l : Fin 2 → E.spinGenerators s × ℕ)
  (x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
  (hxl : ∀ i j, P j (x i j) ∈ points (l i).1.1.1)
  (j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (hj : (j 0).isLeft = (j 1).isLeft)

include hE hD hz hF ht hcl hshort hwind hv hw hA hLT haL hx ha hx' hm hm1 hxl hj

/-- **The entries of the parts `2` and `3` of a turn** in both copies. The number `e` between them
is free. -/
theorem holdsForTurns_leg_three_mul_eq (n₀ : ℕ) :
    HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x j
      fun {n _ _ _ _} σ _ N _ r _ _ _ K _ X _ lab =>
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      let v (i : Fin 2) (u : ℝ) : StopEnd E := (K i (u, 0), (l i).1.1, (l i).2)
      (∀ i, act (l i) ≤ a) → (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        ∀ Q p, N.IsLegDisc m j K Q p → ∀ O Z S, N.IsStripSize σ Z →
        N.AreDiscSigns Ω n₀ σ m r O Z j (Q 0) (Q 1) p S →
        ∃ r₁ > 0, ∃ (c c' : Fin 2 → ℤˣ) (e : ℤˣ),
          (∀ i,
            (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (2, 0) (3, 0) (c i) ∧
            (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (3, 0) (4, 0)
              (c' i)) ∧
          c 0 * c 1 = S 1 (v 0 2, 0) (v 1 2) * e ∧ c' 0 * c' 1 = e * S 0 (v 0 4, 0) (v 1 4) := by
  refine ((exists_holdsForTurns_hasLegEntry hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx
    ha hm hm1 (fun i => (l i).1) x j).and (holdsForTurns_hasCopyLegEnds hE hD hz hF ht hcl hwind hv
      hw hA Ω hLT haL hm hm1 l x hxl j hj n₀)).mono_of_isTurnWay ?_
  rintro n d H μ B σ η N G R r G₀ Z₀ Z₁ K K' X X' lab ζ₀ - - - hX ⟨hleg, hP⟩
  intro e act v hl hm' Q p hQ O Z S hZ hS
  choose γ ψ hγ hψ h1 h2 h3 h4 h5 h6 using fun k : Fin 2 => hQ.exists_way k.succ
  have h7 (k : Fin 2) (i) (t : ℝ) :
      (X i).frame ((![2, 3] k : ℝ) + ψ k t, 0) = (Q i).frame (γ k t) := by
    rw [((hX i).1.eq _).1, h6]
    rfl
  have h8 (k) (t : ℝ) : γ k t ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (h1 k t).1
  have h9 (k : Fin 2) (i) : (X i).HasLegEntry (Icc 0 6 ×ˢ Icc 0 1) e lab a (l i) O
      fun t => ((![2, 3] k : ℝ) + ψ k t, 0) := by
    have h10 : (![2, 3] k : ℝ) ∈ Icc (2 : ℝ) 3 := by
      clear * -
      fin_cases k <;> norm_num
    have h11 (t : ℝ) : (![2, 3] k : ℝ) + ψ k t ∈ Icc (0 : ℝ) 6 :=
      ⟨by linarith [h10.1, (h1 k t).2.1], by linarith [h10.2, (h1 k t).2.2]⟩
    have h12 := (hleg O i (l i).2 (hl i) (fun t => ((![2, 3] k : ℝ) + ψ k t, 0))
      (by have := hψ k; fun_prop)).1
    exact @h12 fun t _ => ⟨h11 t, le_rfl, zero_le_one⟩
  have h11 : γ 0 1 = γ 1 0 := (h5 0).trans (h4 1).symm
  obtain ⟨r₁, hr₁, c, c', b, h12, h13, h14⟩ := hS.exists_hasEntry_copy (X := X) (lab := lab)
    (l := l) (h9 0) (h9 1) (by have := hψ 0; fun_prop) (by have := hψ 1; fun_prop) (hγ 0) (hγ 1)
    (ℓ := fun v => ⟨γ 0 v, h8 0 v⟩) (ℓ' := fun v => ⟨γ 1 v, h8 1 v⟩) (fun _ => rfl) (fun _ => rfl)
    (h7 0) (h7 1) (fun i => (hX i).1.direction_eq.trans (hQ.direction_eq i).symm) (k₀ := 1)
    (k₁ := 2) (k₂ := 0) (Subtype.ext (h4 0)) (Subtype.ext (h5 0)) (Subtype.ext (h5 1))
    (e₀ := fun i => v i 2) (e₁ := fun i => v i 4) fun h h' => hP hl hm' Q p hQ Z hZ h8
      (fun k => ⟨hψ k, fun t => (h1 k t).2, h2 k, h3 k, hγ k, h7 k⟩) h11 h h'
  refine ⟨r₁, hr₁, c, c', b, fun i => ?_, h13, h14⟩
  simpa [h2, h3, show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num] using h12 i

end SeibergWitten.HeegaardPlug
