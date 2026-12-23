/-
The action on monopole Floer homology leads along the pages of a Heegaard diagram.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingCurveLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PassageShifts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PassageLines
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The action leads along the pages

The fields of a plug that lead the lines of a generator of a Heegaard diagram to the handles have
solutions near these lines and a page outside the plug. So the action on the complexes of near
regular data leads from the monopole near a generator with one point more of the short orbit to that
with one point less, for all fine fields.

## Main result

* `SeibergWitten.HeegaardPlug.holdsForLabels_hasShifts`
-/

open Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot
open Set Topology
open scoped ContDiff Manifold Matrix Quaternion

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
  (hpos : ∀ y, (F 0).field y ≠ 0 → 0 < (F 0).density y)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) {a : ℝ} (haL : a < L) (hLT : L ≤ T)
  (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) {m : Y → Fin 3 → ℝ}
  (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA haL hLT hx hx' hm hm1

/-- **The action leads along the pages**, for the labels of all fine fields. -/
theorem holdsForLabels_hasShifts :
    HoldsForLabels F w A P ν ε δ a x' m fun n Q r _ G _ _ lab => ∀ x,
      HasShifts (A := fun x : E.spinGenerators s => (F n).action x.1.1) Q.opposite r x
        (r • (G x).field) lab a := by
  refine holdsForLabels_hasShifts_of_hasPassages (C₀ := 4 * (a + 2) * Real.pi + 1) fun C hC => ?_
  obtain ⟨ε₀, hε₀, h⟩ := exists_holds_nonempty_passageLine (s := s) hE hD hz hF ht hcl hshort hpos
    hwind hv hw hA haL hLT hx hx' hm hm1
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => ⟨1 / 2, by norm_num, C,
    (h ε₁ hε₁ hf K hK hK1 hK2 hK3 C ((lt_add_of_pos_right _ zero_lt_one).trans_le hC)).mono
        fun {n _ _ _ _} η N _ h => ?_⟩⟩
  intro G G₀ Q hG hQ hG₀ hs b _ N₀ _ d b' _ _
  filter_upwards [h G G₀ Q hG hQ hG₀ hs] with r h D hD lab _ hlab x
  obtain ⟨p, ψ, h1, h2⟩ := h D hD x _ _ _ (hlab x) (by norm_num)
    ⟨1, right_mem_Icc.2 zero_le_one, by rw [one_smul, add_sub_cancel]⟩
  have hξ := (G x).exactForm_smul (Q.opposite.isLocalFrameOn r) (fun k y => congrArg Neg.neg <|
    congrFun₂ ((hG.isFieldPath.frame_eq r).trans (hG.frame_eq.trans (hG.isStill x).frame_eq.symm))
      k y) r
  exact ⟨p, ψ, _, hξ.symm, h1, fun k hk => h2 _ k hξ hk⟩

end SeibergWitten.HeegaardPlug
