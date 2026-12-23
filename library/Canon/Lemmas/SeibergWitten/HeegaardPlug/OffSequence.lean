/-
Solutions of the equations of a Heegaard plug off small sets.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Shrinking
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Subsequences
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists

/-!
# Solutions off small sets

Closed neighbourhoods of the handles of a plug shrink with them. Paths of pairs that solve the
equations of the plug off these sets, for larger and larger multiples of the field, are a sequence
for the plug, to which the theorems on limits apply.

## Main results

* `SeibergWitten.HeegaardPlug.IsShrinking.isPlugSequence`: sequences of paths.
* `SeibergWitten.HeegaardPlug.exists_isPlugSequence`: existence of such sequences.
-/

open Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L D : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- Sequences of paths that solve the equations of the plug off the sets `A n`. -/
theorem IsShrinking.isPlugSequence (hA : IsShrinking F A) (hF : IsThinning F) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {P : PathSequence o} (hPF : ∀ n, P.field n = (F (φ n)).toExactField)
    (hP : ∀ n S, LargeField.IsPathOn (P.field n).isFrame
      (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S
        (A (φ n))ᶜ (P.path n)) : IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D P where
  isThinning := hF.comp hφ
  field_eq := hPF
  isClosed _ := hA.isClosed _
  handles_subset _ := (hA.handles_subset _).trans interior_subset
  eventually_notMem x hx := (hφ.tendsto_atTop.prodMap tendsto_id).eventually
    (hA.eventually_notMem x (hF.visible_eq (φ 0) ▸ hx))
  eventually_time ε hε :=
    hφ.tendsto_atTop.eventually (hF.winding_eq (φ 0) ▸ hA.eventually_time ε hε)
  isPathOn := hP

omit [BorelSpace M] [MeasurableSpace M] in
/-- Smooth paths form a sequence, for any exact fields. -/
theorem exists_pathSequence (G : ℕ → ExactField o) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {z : ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ n, MonopoleFloer.IsSmoothFamily (z n)) : ∃ P : PathSequence o,
      (∀ n, P.field n = G n) ∧ P.direction = d ∧ P.strength = r ∧ P.path = z := by
  have hdir (n : ℕ) := ExactField.direction_eq (G := G n) hd1
  choose τ hτ using fun n => LargeField.exists_isWindingForm (he := (G n).isFrame)
    (u := fun x => (G n).vector (d x) x) (v := (G n).field) ((hdir n).symm ▸ hd)
    (fun y => by rw [hdir n, hd1]) (G n).contMDiff (hz n)
  exact ⟨⟨G, d, r, z, τ, hd, hd1, hr, hτ⟩, fun _ => rfl, rfl, rfl, rfl⟩

/-- **Solutions off small sets**: paths that solve the equations of the plug off the sets `A n` form
a sequence for the plug. -/
theorem exists_isPlugSequence (hF : IsThinning F) (hA : IsShrinking F A) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {z : ℕ → ℝ → MonopoleFloer.Field M} (hzs : ∀ n, MonopoleFloer.IsSmoothFamily (z n))
    (hz : ∀ n t, ∀ y ∉ A (φ n), LargeField.IsPathAt (F (φ n)).isFrame
      (fun y => (F (φ n)).vector (d y) y) (F (φ n)).field 0 (r n) (z n) t y ∧ ‖(z n t).2 y‖ ≤ 2)
    (hzD : ∀ n S, ∫ t in (-S)..S, ∫ y in (A (φ n))ᶜ, (‖imQ fun k =>
      deriv (fun s => (z n s).1 y k) t‖ ^ 2 + r n * ‖deriv (fun s => (z n s).2 y) t‖ ^ 2)
        ∂frameVolume (F (φ n)).frame ≤ D * r n) :
    ∃ P : PathSequence o, P.direction = d ∧ P.strength = r ∧ P.path = z ∧
      IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D P := by
  obtain ⟨P, hP, rfl, rfl, rfl⟩ :=
    exists_pathSequence (fun n => (F (φ n)).toExactField) hd hd1 hr hzs
  refine ⟨P, rfl, rfl, rfl, hA.isPlugSequence hF hφ hP fun n S => ?_⟩
  rw [hP]
  exact ⟨fun t _ y hy => (hz n t y hy).1, fun t _ y hy => (hz n t y hy).2, hzD n S⟩

end SeibergWitten.HeegaardPlug
