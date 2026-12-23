/-
The corners of the generators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiagramCorner
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripAxis

/-!
# The corners of the generators

Two curves of the diagram meet in each point of a generator. There the frames of their collars
differ by a number, and only by this one.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugDiagram.exists_isCorner`: **each generator has corners.**
* `SeibergWitten.HeegaardPlug.IsPlugDiagram.eq_of_isCorner`: the number of a corner is unique.
-/

open HeegaardFloer Manifold Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.IsPlugDiagram

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T w δ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} (hD : IsPlugDiagram a b c T)
  (hδ : 0 < δ) (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j))
  {x : Fin g ⊕ Fin g → ℝ}
include hD hδ hP

/-- The frames of two collars at a common point. -/
private theorem exists_frame {i j : Fin g} (h : P (.inl i) (x (.inl i)) = P (.inr j) (x (.inr j))) :
    let φ := chartAt ℂ (P (.inl i) (x (.inl i)))
    ∃ u k : ℂ, u.im ≠ 0 ∧ k ≠ 0 ∧ (∀ y : ℂ, fderiv ℝ (fun z => φ (P (.inr j) z)) (x (.inr j))
      (collarFrame (ν (.inr j)) (x (.inr j)) y) = k * y) ∧
      ∀ y : ℂ, fderiv ℝ (fun z => φ (P (.inl i) z)) (x (.inl i))
        (collarFrame (ν (.inl i)) (x (.inl i)) (u * y)) = k * y := by
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have h1 (j) (z : ℂ) (hz : |z.im| < δ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z) :=
    ⟨(hP j).1.contMDiffOn.contMDiffAt (hO.mem_nhds hz), (hP j).1.injective_mfderiv z hz⟩
  exact exists_stillFrame hδ (h1 _) (h1 _) (hP _).1.eq_iff (hP _).1.eq_iff (hP _).2 (hP _).2 h
    (hD.linearIndependent hδ (hP (.inl i)).1 (hP (.inr j)).1 h)

/-- The number of a corner is unique. -/
theorem eq_of_isCorner {i j : Fin g} {u u' : ℂ} (h : IsCorner P ν x i j u)
    (h' : IsCorner P ν x i j u') : u = u' := by
  obtain ⟨u₀, k, hu₀, hk, h2, h1⟩ := hD.exists_frame hδ hP h.eq
  have hu₀ : u₀ ≠ 0 := fun h0 => hu₀ (by simp [h0])
  have key {v : ℂ} (hv : IsCorner P ν x i j v) : v = u₀ := by
    have h3 := hv.frame 1
    have h4 := h1 (v / u₀)
    rw [mul_div_cancel₀ _ hu₀] at h4
    dsimp only at h3
    rw [mul_one, h4, h2, mul_one] at h3
    exact (div_eq_one_iff_eq hu₀).1 (mul_left_cancel₀ hk (h3.trans (mul_one k).symm))
  rw [key h, key h']

/-- **In each point of a generator** two curves of the diagram have a corner. -/
theorem exists_isCorner {y : SymmetricProductSpace S g}
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hx : ∀ j, P j (x j) ∈ points y) :
    ∃ (τ : Fin g ≃ Fin g) (v : Fin g → ℂ), ∀ i, IsCorner P ν x i (τ i) (v i) := by
  have h1 (i : Fin g) : ∃ j, P (.inl i) (x (.inl i)) = P (.inr j) (x (.inr j)) := by
    obtain ⟨j | j, hj, h⟩ := (hD.mem_points_iff hy hδ (fun j => (hP j).1) hx (.inr i) _).1
      (hx (.inl i))
    · norm_num [zeroSign] at hj
    · exact ⟨j, h⟩
  choose τ hτ using h1
  have h2 (i : Fin g) : P (.inl i) (x (.inl i)) ∈ range (a i) :=
    ((hP (.inl i)).1.mem_iff _ (by simpa using hδ)).2 (by simp)
  have h3 : Function.Injective τ := fun i i' h => by_contra fun h' =>
    disjoint_left.1 (hD.isCurveFamily_lower.disjoint h') (h2 i)
      (Set.mem_of_eq_of_mem ((hτ i).trans (h ▸ (hτ i').symm)) (h2 i'))
  choose v k hv _ h4 h5 using fun i => hD.exists_frame hδ hP (hτ i)
  exact ⟨.ofBijective τ (Finite.injective_iff_bijective.1 h3), v,
    fun i => ⟨hτ i, hv i, fun b => (h5 i b).trans (h4 i b).symm⟩⟩

end SeibergWitten.HeegaardPlug.IsPlugDiagram
