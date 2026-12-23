/-
Cut-off functions on the wide strips of fine fields.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.ExistsCutoffs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayPlaces

/-!
# Cut-off functions on the wide strips of fine fields

The wide strip of a disc in the plug goes on along the rays of the handles. Behind the place where
the barriers begin, functions on it are cut off.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStripSize.exists_isEdgeCutoff`: the cut-off functions
  of one wide strip.
* `SeibergWitten.HeegaardPlug.holdsWithScale_exists_isEdgeCutoff`: **all fine fields have them.**
-/

open Filter FloerAnalysis SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- The cut-off functions behind the edges of a wide strip. -/
theorem AlignedField.IsStripSize.exists_isEdgeCutoff {thin : Set (S × ℝ)} {d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {ε δ μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
    (hZ : N.IsStripSize s Z) (h : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hε : ε < 1 / 2)
    (hμ : 0 < μ) : ∃ η, IsEdgeCutoff Z.p₁ Z.q η := by
  refine FloerAnalysis.exists_isEdgeCutoff fun j => ?_
  have h1 (j : Fin g ⊕ Fin g) :
      N.rayPlace s s.right j < N.rayPlace s (s.right + s.room / 4) j := by
    have h2 := s.hasLongRay.add_le_tubeLength
    rw [N.rayPlace_eq_add s h hw hd (r := s.right + s.room / 4) (r' := s.right) (by linarith)
      (by linarith)]
    have h3 : 0 < (1 - 2 * ε) / μ := div_pos (by linarith) hμ
    exact lt_add_of_pos_right _ (div_pos (by linarith) h3)
  rw [hZ.p₁_eq, hZ.q_eq]
  exact ⟨h1 (.inr j), sub_lt_sub_left (h1 (.inl j)) 1⟩

/-- **There are cut-off functions** behind the edges of the wide strips of fine fields. -/
theorem holdsWithScale_exists_isEdgeCutoff {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N => ∀ {Z : StripSize g},
      N.IsStripSize s Z → ∃ η, IsEdgeCutoff Z.p₁ Z.q η := by
  refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩
  filter_upwards [hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hε
  refine .of_forall fun K => .of_forall fun α H' _ _ => .of_forall fun _ => .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ N _ Z hZ
  exact hZ.exists_isEdgeCutoff hl hw (by linarith) hε hμ

end SeibergWitten.HeegaardPlug
