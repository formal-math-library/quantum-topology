/-
Exact fields that differ from an aligned field in the necks of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField

/-!
# Bent necks

The lines of a static field are those of an aligned field, except in the necks of the handles, where
they turn to the axes.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.HasBentNecks`: fields with other lines in the necks.
-/

open Manifold Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The exact field `G` differs from the aligned field `N` in the necks of the handles only. There
its lines have a slope of at most one, and those in the plane `p 2 = 0` remain in this plane. -/
structure AlignedField.HasBentNecks (N : AlignedField F A H P ν ε δ μ B) (G : ExactField o) :
    Prop where
  frame_eq : G.frame = N.frame
  form_eq (x : M) (hx : ∀ j, ∀ p : ℂ × ℝ, |p.1.im| ≤ 3 / 4 → p.2 ∈ Icc 1 d →
    x ≠ N.handle j (neckPoint w H.radius p)) : G.form x = N.form x
  exists_vector_eq (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (hz : |z.im| ≤ 3 / 4) (ht : t ∈ Icc 1 d) :
    let x := N.handle j (neckPoint w H.radius (z, t))
    ∃ (a : ℂ) (k : ℝ), |a.re| ≤ 1 ∧ |a.im| ≤ 1 ∧ (z.im = 0 → a.im = 0) ∧ 0 < k ∧
      G.vector (G.field x) x = (zeroSign j * k) • mfderiv (𝓡 3) (𝓡 3) (N.handle j)
        (neckPoint w H.radius (z, t)) (fderiv ℝ (neckPoint w H.radius) (z, t) (a, 1))
  abs_form_sub_le (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (hz : |z.im| ≤ 3 / 4) (ht : t ∈ Icc 1 d)
    (q : ℂ × ℝ) :
    let x := N.handle j (neckPoint w H.radius (z, t))
    let y : TangentSpace (𝓡 3) x := mfderiv (𝓡 3) (𝓡 3) (N.handle j)
      (neckPoint w H.radius (z, t)) (fderiv ℝ (neckPoint w H.radius) (z, t) q)
    |G.form x (fun _ => y) - N.form x (fun _ => y)| ≤ μ ^ 2 * |z.im| * (|q.1.re| + |q.2|)

end SeibergWitten.HeegaardPlug
