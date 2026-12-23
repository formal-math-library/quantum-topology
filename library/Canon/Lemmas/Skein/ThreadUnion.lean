/-
A threaded link with spectators as threading of a family of polynomials.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.Threading
import Canon.Skein.ThreadUnion

/-!
# A threaded link with spectators as threading

The element `p(L) ∪ L'` is threading of the family of polynomials which is `p` on the components
of `L` and `X` on those of `L'`.

## Main results

* `Skein.threadUnion_eq_threadFamily`
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R]

/-- `p(L) ∪ L'` is threading with the polynomial `p` on the bands of `L` and `X` on those
of `L'`. -/
theorem threadUnion_eq_threadFamily (o : Manifold.Orientation I M) (A : Rˣ) {m n : ℕ} (p : R[X])
    (b : Fin m → ℝ × ℝ → M) (c : Fin n → ℝ × ℝ → M) :
    threadUnion o A p b c =
      threadFamily o A (Fin.append (fun _ => p) fun _ => X) (Fin.append b c) := by
  rw [thread_eq_threadSum,
    show (fun k => SkeinModule.mk o R A (cable I (Fin.append b c) k)) =
        fun k : Fin (m + n) → ℕ => SkeinModule.mk o R A (cable I (Fin.append b c)
          (Fin.append (fun i => k (Fin.castAdd n i)) fun j => k (Fin.natAdd m j))) from
      funext fun k => by rw [Fin.append_castAdd_natAdd],
    threadSum_append (fun _ : Fin m => p) (fun _ : Fin n => X)
      fun k₁ k₂ => SkeinModule.mk o R A (cable I (Fin.append b c) (Fin.append k₁ k₂))]
  simp only [threadSum_X]
  rfl

end Skein
