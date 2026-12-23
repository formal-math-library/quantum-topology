/-
The pairs along the copies of one turn about a handle, in different times.
-/
import Canon.Lemmas.MonopoleFloer.Copies.PhaseTimes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantData

/-!
# The copies of one turn in different times

The way of one turn about a handle runs through copies of a field. The pairs which are carried along
to the last copy do not depend on the time.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.eq_of_isPhasedFamily`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → Y} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
  {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {K K' : ℝ × ℝ → ExactField o}

/-- **The copies of one turn** in different times. -/
theorem AlignedField.IsTurnWay.eq_of_isPhasedFamily (h : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K')
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) {ψ ψ' : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ' : ContDiff ℝ ∞ ψ') (h0 : ψ 0 = 0) (h0' : ψ' 0 = 0) (h1 : ψ 1 = ψ' 1)
    {ξ ξ' : ℝ → Y → ℝ} (hξ : ξ 1 = ξ' 1) {I I' : ℝ → PairIso Y Y}
    (hI : IsPhasedFamily m (fun v k z => -(K (3 + ψ v, 0)).frame k z) (copyTurn (Θ 0) ψ) ξ I)
    (hI' : IsPhasedFamily m (fun v k z => -(K (3 + ψ' v, 0)).frame k z) (copyTurn (Θ 0) ψ') ξ'
      I') :
    (I 1).map = (I' 1).map ∧ (I 1).form = (I' 1).form ∧ (I 1).spinor = (I' 1).spinor := by
  obtain ⟨X, h2, -⟩ := (h.isVariantFamily.comp (m := fun u : ℝ => (3 + u, 0))
    ((contDiff_const.add contDiff_id).prodMk contDiff_const)).exists_dataPath
      (n := fun _ _ => 1) contMDiff_const (fun _ h => one_ne_zero (congrFun h 0)) 1
  obtain ⟨h3, -⟩ := h.isCopyWay.isIsotopy (Θ 0) (.inl rfl)
  have h4 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × Y => ((Θ 0 1).symm.trans (Θ 0 (1 - p.1))) p.2 := h3.comp
    (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      ((Θ 0 1).symm.contMDiff.comp contMDiff_snd))
  have h5 (φ : ℝ → ℝ) : (fun v => X.frame (φ v)) = fun v k z => -(K (3 + φ v, 0)).frame k z :=
    funext fun v => h2 (φ v)
  refine IsPhasedFamily.eq_of_time (e := X.frame)
    (Φ := fun u => (Θ 0 1).symm.trans (Θ 0 (1 - u)))
    ⟨X.frame 0, X.isLocalFrameOn 0, X.contMDiff_frame⟩ (X.isLocalFrameOn 0) h4 hm hψ hψ' h0 h0' h1 hξ
    ?_ ?_
  · rw [h5]
    exact hI
  · rw [h5]
    exact hI'

end SeibergWitten.HeegaardPlug
