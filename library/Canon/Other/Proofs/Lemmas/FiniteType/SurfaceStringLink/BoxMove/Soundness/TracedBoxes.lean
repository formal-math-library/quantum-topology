import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedBand
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedStates

/-!
# Boxes in traced braids move images by `A_k`-moves

A conjugate of a realised braid with a strand off the obstacles, multiplied on to a labelled
traced braid at the top, carries the images of the tangles that show it into `A_k`-equivalent
ones of tangles that show the product.

## Main definitions

* `Canon.SlabMap.ShowsUpTo`

## Main results

* `Canon.SlabMap.showsUpTo_mul`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function

namespace Canon

open BraidGroup (ofWord toPerm inclusion)
open BraidWord (invWord)
open TracedBraid (Labelled strandPerm)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

namespace SlabMap

open SlabTangle

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {n h N : ℕ}
  {x : Fin n → S}

/-- Every tangle that shows the first labelled traced braid has an image `A_k`-equivalent to the
image of a tangle that shows the second. -/
def ShowsUpTo (F : SlabMap o x h) (e : V → V) (obst : Finset (Fin (N + 2)))
    (γ : SlabTangle n h) (k : ℕ) (z z' : Labelled ℕ) : Prop :=
  ∀ (δ : SlabTangle n h) (L : SurfaceStringLink I x),
    (∃ w, ofWord w = z.1.2 ∧ Shows e obst γ w z.2 δ) → F.IsImage δ L →
    ∃ (δ' : SlabTangle n h) (L' : SurfaceStringLink I x),
      (∃ w, ofWord w = z'.1.2 ∧ Shows e obst γ w z'.2 δ') ∧ F.IsImage δ' L' ∧
        L.toProperLink.IsAkEquivalent o k L'.toProperLink

/-- Putting a conjugate of a realised braid with a strand off the obstacles on top. -/
theorem showsUpTo_mul {F : SlabMap o x h} {e : V → V} {obst : Finset (Fin (N + 2))}
    {γ : SlabTangle n h} {k : ℕ} (hk : 1 ≤ k) (hN : k ≤ N + 1) {b : BraidWord (N + 2)}
    (hb : toPerm (ofWord b) = 1) (hreal : IsRealised N b) {m : ℕ} (hm : N + 2 ≤ m)
    (c β : BraidGroup m) {f : ℕ → ℕ} (hf : ∀ q < m, f q < N + 2)
    (hfree : ∃ q < N + 2, f (strandPerm m c q) ∈ {i | ∃ p ∉ obst, ((p : Fin (N + 2)) : ℕ) = i}) :
    ShowsUpTo F e obst γ k (⟨m, β⟩, f) (⟨m, c * inclusion hm (ofWord b) * c⁻¹ * β⟩, f) := by
  rintro δ L ⟨v, hv, hs⟩ hL
  obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective c
  have hd : 0 + (N + 2) ≤ m := by omega
  obtain ⟨j, hj, hjm, hinter, hband⟩ := exists_tracedBand hd a (invWord a ++ v) f
  obtain ⟨Ψ, hΨ, hw⟩ := hband b hb
  obtain ⟨q, hq, p, hp, hpq⟩ := hfree
  obtain ⟨δ', L', hs', hL', hLL⟩ := (hs.of_carries (tracedCarries_of_ofWord_eq
    (w := a ++ (invWord a ++ v)) (by simp [BraidGroup.ofWord_append, BraidWord.braid_invWord]) f)
    ).exists_isAkEquivalent hL hb hreal hk hN hj hjm
      (l := fun q : Fin (N + 2) => f (strandPerm m (ofWord a) (0 + q)))
      (fun q => hf _ (TracedBraid.strandPerm_lt _ (by omega)))
      ⟨⟨q, hq⟩, p, hp, by simpa using hpq⟩ hinter hΨ hw
  refine ⟨δ', L', ⟨_, ?_, hs'⟩, hL', hLL⟩
  rw [BraidGroup.ofWord_append, BraidGroup.ofWord_append, BraidGroup.ofWord_append,
    BraidWord.braid_invWord, SlicedTangle.ofWord_shiftWord, DFunLike.congr_fun
      (BraidGroup.hom_ext (φ := BraidGroup.shift 0 hd) (ψ := inclusion hm) fun i => by simp) _,
    hv, mul_assoc (ofWord a * _)]

end SlabMap

end Canon
