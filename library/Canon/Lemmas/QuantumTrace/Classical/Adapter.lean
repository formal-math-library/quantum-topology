/-
The trace of the secant frame lift of a lifted cut curve is the itinerary trace.
-/
import Canon.Lemmas.QuantumTrace.Classical.DevelopedItinerary
import Canon.Lemmas.QuantumTrace.Classical.FaceInj
import Canon.Lemmas.QuantumTrace.Classical.Normalisers
import Canon.Lemmas.Teichmuller.SecantLift

/-!
# The holonomy along a lifted cut curve

Let `dev` be a developing map with shear parameters `x` along an ideal triangulation, and let
`κ` be a continuous lift of a closed curve `γ` with a cut structure
(`Surface.IdealTriangulation.IsCutStructure`) which is injective on every two consecutive
pieces.  The development `dev ∘ κ` is a curve of the upper half-plane, and the matrix obtained by
following its secant directions of a small step over one period
(`Teichmuller.IsFrameLiftOn`, `Teichmuller.secantDir`) has the itinerary trace of the cut
structure (`Teichmuller.itineraryTrace`) as its trace.

The normal forms of the developed faces along the lift
(`Teichmuller.IsShearCoordinates.exists_normalisers`) describe the development piece by piece
in the standard ideal triangle, and `Teichmuller.trace_eq_trace_prod_of_pieces` computes the
trace from such a description.

## Main statements

* `Teichmuller.IsShearCoordinates.trace_eq_itineraryTrace_of_secantLift`: the trace of the
  secant frame lift along a lifted cut curve.
-/

open UpperHalfPlane Topology Surface Set
open scoped MatrixGroups Matrix

namespace Teichmuller

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

open Classical in
/-- **The trace of the holonomy along a lifted cut curve.**  Let `dev` be a developing map with
shear parameters `x`, and let `κ` be a continuous lift of a closed curve `γ` with a cut
structure, `γ` being injective on every two consecutive pieces.  Let `T` be a matrix by which
the development `dev ∘ κ` changes after one period, and suppose that the development is never at
the same point at two times which differ by at most `ε`.  If the matrix `M` follows the secant
directions of every step `δ ≤ ε` along the development over one period, then the trace of `M`
is the itinerary trace of the cut structure. -/
theorem IsShearCoordinates.trace_eq_itineraryTrace_of_secantLift
    {lam : IdealTriangulation S F E} {π : X → S} {dev : X → ℍ} {x : E → ℝ}
    (hx : IsShearCoordinates lam π dev x) (hdev : IsDevelopment π dev) {γ : ℝ → S} {m : ℕ}
    {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (hc : lam.IsCutStructure γ m t f a b y) {κ : ℝ → X} (hκ : Continuous κ)
    (hκγ : ∀ s, π (κ s) = γ s) (hinj : ∀ j, InjOn γ (Icc (t j) (t (j + 2))))
    {T : SL(2, ℝ)} (hT : ∀ s, dev (κ (s + 1)) = T • dev (κ s)) {ε : ℝ} (hε : 0 < ε)
    (hne : ∀ t, ∀ s ∈ Ioc (0 : ℝ) ε, dev (κ (t + s)) ≠ dev (κ t)) {M : SL(2, ℝ)}
    (hM : ∀ δ ∈ Ioc (0 : ℝ) ε, IsFrameLiftOn (fun t => dev (κ t))
      (fun t => secantDir (dev (κ t)) (dev (κ (t + δ)))) 0 1 M) :
    Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ) = itineraryTrace lam x m t f a b y := by
  obtain ⟨N, hR, hC, hG1, hG2, hG3, hG4⟩ := hx.exists_normalisers hdev hc hκ hκγ hT
  have hcont : Continuous fun s => dev (κ s) := hx.2.1.1.comp hκ
  have hsucc : ∀ j : ℕ, ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := fun j => Nat.cast_succ j
  -- a step smaller than `ε` and than the pieces of one period
  have hgap : ∀ j : ℕ, 0 < t ((j : ℤ) + 1) - t j := fun j =>
    sub_pos.2 (hc.strictMono (lt_add_one _))
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image (Finset.range (m + 1))
    (fun j : ℕ => t ((j : ℤ) + 1) - t j) ⟨0, by simp⟩
  have hδ : 0 < min ε ((t ((j₀ : ℤ) + 1) - t j₀) / 2) := lt_min hε (half_pos (hgap j₀))
  have hδε : min ε ((t ((j₀ : ℤ) + 1) - t j₀) / 2) ∈ Ioc 0 ε := ⟨hδ, min_le_left _ _⟩
  have hδt : ∀ j ≤ m, min ε ((t ((j₀ : ℤ) + 1) - t j₀) / 2) < t ((j : ℤ) + 1) - t j :=
    fun j hj => by
      have h1 := hj₀ j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      have h2 : min ε ((t ((j₀ : ℤ) + 1) - t j₀) / 2) ≤ (t ((j₀ : ℤ) + 1) - t j₀) / 2 :=
        min_le_right _ _
      linarith [hgap j₀]
  -- the secant frame lift over the period from the first cut
  have htm : t m = t 0 + 1 := by
    have h := hc.t_add 0
    rwa [zero_add] at h
  have hF : IsFrameLiftOn (fun s => dev (κ s)) (fun s => secantDir (dev (κ s))
      (dev (κ (s + min ε ((t ((j₀ : ℤ) + 1) - t j₀) / 2))))) (t ((0 : ℕ) : ℤ)) (t m) M := by
    rw [Nat.cast_zero, htm]
    exact (isFrameLiftOn_secantDir_add_one_iff hcont hT (fun s => hne s _ hδε) (t 0) M).2
      (hM _ hδε)
  have hxs : x (lam.side (f (m : ℕ)) (a (m : ℕ))) =
      x (lam.side (f ((0 : ℕ) : ℤ)) (a ((0 : ℕ) : ℤ))) := by
    have h1 := hc.f_add 0
    have h2 := hc.a_add 0
    rw [zero_add] at h1 h2
    rw [h1, h2, Nat.cast_zero]
  exact trace_eq_trace_prod_of_pieces (t := fun j : ℕ => t j)
    (fun i j hij => hc.strictMono (Nat.cast_lt.2 hij)) (by simpa using htm) hcont hT
    (fun j _ => by
      have h := hx.injOn_dev_lift hc hκ hκγ (j : ℤ) (hinj j)
      simpa using h)
    (a := fun j : ℕ => a j) (b := fun j : ℕ => b j)
    (first := fun j : ℕ => y j (t j) (a j + 1) < y j (t (j + 1)) (a j + 1))
    (xs := fun j : ℕ => x (lam.side (f j) (a j))) (fun j => hx.2.2.1 _) hxs
    (fun j _ => by
      have h := hR j
      rw [hc.side_eq j] at h
      simpa [hsucc] using h)
    hC (fun j _ => hG1 j) (fun j _ => by simpa [hsucc] using hG2 j)
    (fun j _ => by simpa [hsucc] using hG3 j) (fun j _ => by simpa [hsucc] using hG4 j) hδ
    (fun j hj => by simpa [hsucc] using hδt j hj) hF

end Teichmuller
