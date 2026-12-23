/-
The entries of the first part and of the last parts of a turn, in both copies of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnRests
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LegEnds

/-!
# The outer parts of two turns

Two generators turn about handles on the same side of a plug, and the two copies of the plug are
exchanged beside each other. On the first part of the turns and on the last two parts no line
slides. There the entries of both copies are known from the signs of the static ends between which
a part leads.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForTurns_leg_mul_eq`: **the product of the entries** of
  one such part in both copies is the product of the signs of its static ends.
-/

open Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open Metric SymmetricProductSpace
open scoped ContDiff Manifold Matrix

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
  (hx' : ∀ x j, P j (x' x j) ∈ points x.1.1)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (l : Fin 2 → E.spinGenerators s × ℕ)
  (x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
  (hxl : ∀ i j, P j (x i j) ∈ points (l i).1.1.1)
  (j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (hj : (j 0).isLeft = (j 1).isLeft)

include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx hm hm1 ha hxl hj

omit [MeasurableSpace Y] [BorelSpace Y] hj in
/-- The entries of the last part of the way through copies, which is at rest. -/
private theorem exists_holdsForTurns_hasEntry_rest :
    HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x j
      fun {n _ _ _ _} _ _ _ _ r _ _ _ K _ X _ lab =>
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      (∀ i, act (l i) ≤ a) → ∀ O : OfficialLines, ∃ r₁ > 0, ∀ i,
        (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (5, 0) (6, 0) 1 ∧
          K i (6, 0) = K i (5, 0) := by
  refine (exists_holdsForTurns_hasEntry_last hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx
    ha hm hm1 l x hxl j).mono_of_isTurnWay ?_
  rintro n d H μ B σ η N G R r G₀ Z₀ Z₁ K K' X X' lab ζ₀ - - hK - h
  intro e act hl O
  obtain ⟨r₁, hr₁, h1⟩ := h hl O
  refine ⟨r₁, hr₁, fun i => ⟨h1 i, ?_⟩⟩
  obtain ⟨-, -, Θ, h2⟩ := hK i
  exact h2.isCopyWay.eq_last (by norm_num)

/-- **The entries of the parts `0`, `5` and `6` of two turns.** Their product in both copies is the
product of the signs of the static ends at both ends of the part. -/
theorem exists_holdsForTurns_leg_mul_eq (n₀ : ℕ) {u : Fin 7} (hu : u = 0 ∨ 5 ≤ u) :
    HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x j
      fun {n _ _ _ _} σ _ N _ r _ Z₀ Z₁ K _ X X' lab =>
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      let v (i : Fin 2) (u : Fin 8) : StopEnd E :=
        (if u = 0 then Z₁ i else if u = 7 then Z₀ i else K i (u, 0), (l i).1.1, (l i).2)
      (∀ i, act (l i) ≤ a) → (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        ∀ Q p, N.IsLegDisc m j K Q p → ∀ O Z S, N.IsStripSize σ Z →
        N.AreDiscSigns Ω n₀ σ m r O Z j (Q 0) (Q 1) p S → ∃ r₁ > 0, ∃ c : Fin 2 → ℤˣ,
          (∀ i, if u = 6 then
            (X' i).HasEntry (Icc 0 7 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (6, 1) (7, 1) (c i)
            else (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (u, 0)
              (u + 1, 0) (c i)) ∧
          c 0 * c 1 = S (stopFrame u.castSucc) (v 0 u.castSucc, 0) (v 1 u.castSucc) *
            S (stopFrame u.succ) (v 0 u.succ, 0) (v 1 u.succ) := by
  obtain rfl | hu : u = 5 ∨ u = 0 ∨ u = 6 := by
    clear * - hu
    revert u
    decide
  · refine (exists_holdsForTurns_hasEntry_rest hE hD hz hF ht hcl hshort hwind hv hw hA hLT haL hx
      ha hx' hm hm1 l x hxl j).mono ?_
    intro n d H μ B σ η N R r G₀ Z₀ Z₁ K K' X X' lab h e act v hl _ Q p _ O Z S _ _
    obtain ⟨r₁, hr₁, h1⟩ := h hl O
    refine ⟨r₁, hr₁, fun _ => 1, fun i => ?_, ?_⟩
    · rw [if_neg (by decide)]
      convert (h1 i).1 using 2 <;> norm_num
    · have h2 (i) : v i (Fin.succ 5) = v i (Fin.castSucc 5) := by
        have h3 : v i 6 = (K i (6, 0), (l i).1.1, (l i).2) := by
          simp only [v, if_neg (show (6 : Fin 8) ≠ 0 by decide),
            if_neg (show (6 : Fin 8) ≠ 7 by decide)]
          norm_num
        have h4 : v i 5 = (K i (5, 0), (l i).1.1, (l i).2) := by
          simp only [v, if_neg (show (5 : Fin 8) ≠ 0 by decide),
            if_neg (show (5 : Fin 8) ≠ 7 by decide)]
          norm_num
        refine Eq.trans (b := v i 6) rfl (Eq.trans ?_ (b := v i 5) rfl)
        rw [h3, h4, (h1 i).2]
      rw [h2, h2, show stopFrame (Fin.succ 5) = stopFrame (Fin.castSucc 5) by decide, mul_one,
        Int.units_mul_self]
  · refine ((exists_holdsForTurns_hasLegEntry hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL
      hx ha hm hm1 (fun i => (l i).1) x j).and (exists_holdsForTurns_hasLegEnds hE hD hz hF ht hcl
        hwind hv hw hA Ω hLT haL hm hm1 l x hxl j hj n₀ hu)).mono_of_isTurnWay ?_
    rintro n d H μ B σ η N G R r G₀ Z₀ Z₁ K K' X X' lab ζ₀ - - hK hX ⟨hleg, hP⟩
    intro e act v hl hm' Q p hQ O Z S hZ hS
    obtain rfl | rfl := hu
    · obtain ⟨γ, ψ, hγ, hψ, h1, h2, h3, h4, h5, h6⟩ := hQ.exists_way 0
      have h7 (i) (t : ℝ) : (X i).frame (0 + ψ t, 0) = (Q i).frame (γ t) := by
        rw [((hX i).1.eq _).1, h6]
        rfl
      have h8 (t : ℝ) : γ t ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (h1 t).1
      obtain ⟨r₁, hr₁, c, h10, h11⟩ := hS.exists_hasEntry (X := X) (lab := lab) (l := l)
        (τ := fun t => (0 + ψ t, 0))
        (fun i => (hleg O i (l i).2 (hl i) _ (by fun_prop)).1 fun t _ =>
          ⟨⟨by linarith [(h1 t).2.1], by linarith [(h1 t).2.2]⟩, le_rfl, zero_le_one⟩) (by fun_prop)
        hγ (ℓ := fun v => ⟨γ v, h8 v⟩) (fun _ => rfl) h7
        (fun i => (hX i).1.direction_eq.trans (hQ.direction_eq i).symm) (k₀ := 0) (k₁ := 1)
        (Subtype.ext h4) (Subtype.ext h5) (e₀ := fun i => v i (Fin.castSucc 0))
        (e₁ := fun i => v i (Fin.succ 0)) fun h h' => by
          simpa [v] using hP hl hm' Q p hQ Z hZ (X₁ := X) (ψ := ψ) (γ := γ)
            (ℓ := fun v => ⟨γ v, h8 v⟩) (if_neg (by decide)).symm hψ (fun t => (h1 t).2) h2 h3 hγ h8
              (fun _ => rfl) (fun i t => by simpa using h7 i t) h h'
      refine ⟨r₁, hr₁, c, fun i => ?_, h11⟩
      rw [if_neg (by decide)]
      simpa [h2, h3] using h10 i
    · have h1 (i) (t : ℝ) : (X' i).frame (6 + Real.smoothTransition t, 1) = (Q i).frame (p 0) := by
        obtain ⟨-, h2, Θ, h3⟩ := hK i
        rw [((hX i).2.eq _).1, h3.isStraightWay.frame_eq, h2.frame_eq]
        exact funext₂ fun k y => (hQ.frame_eq i k y).symm
      obtain ⟨r₁, hr₁, c, h10, h11⟩ := hS.exists_hasEntry (X := X') (lab := lab) (l := l)
        (τ := fun t => (6 + Real.smoothTransition t, 1))
        (fun i => (hleg O i (l i).2 (hl i) _ (by fun_prop)).2 fun t _ =>
          ⟨⟨by linarith [Real.smoothTransition.nonneg t],
            by linarith [Real.smoothTransition.le_one t]⟩, zero_le_one, le_rfl⟩) (by fun_prop)
        (γ := fun _ => p 0) contDiff_const (ℓ := fun _ => p 0) (fun _ => rfl) h1
        (fun i => (hX i).2.direction_eq.trans (hQ.direction_eq i).symm) (k₀ := 0) (k₁ := 0)
        rfl rfl (e₀ := fun i => v i (Fin.castSucc 6)) (e₁ := fun i => v i (Fin.succ 6))
        fun h h' => by
          simpa [v] using hP hl hm' Q p hQ Z hZ (X₁ := X') (ψ := Real.smoothTransition)
            (γ := fun _ => p 0) (ℓ := fun _ => p 0) (if_pos rfl).symm Real.smoothTransition.contDiff
            (fun t => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
              Real.smoothTransition.zero Real.smoothTransition.one contDiff_const
                (fun _ => (p 0).2) (fun _ => rfl) (fun i t => by simpa using h1 i t) h h'
      refine ⟨r₁, hr₁, c, fun i => ?_, h11⟩
      rw [if_pos rfl]
      convert h10 i using 2 <;> norm_num

end SeibergWitten.HeegaardPlug
