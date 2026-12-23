/-
The sheets of the surface of a holomorphic disc at the edges of the strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideWalls
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeSheets

/-!
# The sheets of a disc

The surface of a holomorphic disc has one sheet for each handle. The handles of one system of curves
belong to one edge of the strip.

## Main definitions

* `SeibergWitten.HeegaardPlug.edgeHandle`: the handles at the edges.
* `SeibergWitten.HeegaardPlug.DiscSetting.edgeSheets`: the sheets at the edges.
-/

open Complex HeegaardFloer SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {g : ℕ}

/-- The handle at the left edge of the strip (`false`) or at the right one (`true`). -/
def edgeHandle (i : Fin g) (s : Bool) : Fin g ⊕ Fin g := if s then .inl i else .inr i

theorem edgeHandle_inj {i i' : Fin g} {s s' : Bool} :
    edgeHandle i s = edgeHandle i' s' ↔ i = i' ∧ s = s' := by
  cases s <;> cases s' <;> simp [edgeHandle]

/-- The distance from an edge. -/
theorem re_edgeCoord_edgeHandle (i : Fin g) (s : Bool) (z : ℂ) :
    (edgeCoord (zeroSign (edgeHandle i s)) z).re = if s then 1 - z.re else z.re := by
  cases s
  · simp [edgeHandle, zeroSign, edgeCoord]
  · simp [edgeHandle, zeroSign, edgeCoord]
    ring

/-- The part of the strip that belongs to a sheet. -/
theorem mem_sheetPart_edgePlaces {r ℓ : ℝ} {x : Fin g ⊕ Fin g → ℝ} {i : Fin g} {s : Bool} {z : ℂ} :
    z ∈ sheetPart r ℓ (edgePlaces x) i s ↔
      (edgeCoord (zeroSign (edgeHandle i s)) z).re ∈ Ioo (x (edgeHandle i s) - r) ℓ := by
  rw [re_edgeCoord_edgeHandle]
  cases s <;> simp only [sheetPart, edgePlaces, edgeHandle, if_true, Bool.false_eq_true, if_false,
    mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The sheets of the surface of a disc at the edges of the strip, from the points `F₁ j`, the
frames `E j`, the values `k j`, the factors `n j` and the terms `S₀ j` of the handles `j`. -/
def DiscSetting.edgeSheets (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
    (F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M) (E k : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ])
    (n : Fin g ⊕ Fin g → ℂ → ℂ) (S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ) : EdgeSheets M g where
  point i s := F₁ (edgeHandle i s)
  field i s z := (derivMap D.field.frame D.σ (F₁ (edgeHandle i s) z)).comp (E (edgeHandle i s) z)
  value i s := k (edgeHandle i s)
  factor i s := n (edgeHandle i s)
  term i s z := -S₀ (edgeHandle i s) z

end SeibergWitten.HeegaardPlug
