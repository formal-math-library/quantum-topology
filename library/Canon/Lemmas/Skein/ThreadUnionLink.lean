/-
A threaded link with spectators depends on the two framed links alone.
-/
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.ThreadUnion

/-!
# The framed links behind a threaded link with spectators

The element `p(L) ∪ L'` of the skein module is given by bands that sweep out the framed links `L`
and `L'`.  Neither the number, the order nor the parametrisation of these bands matters, and the
element is the same when the two links move together by an isotopy of framed links, as they do
when all bands are made thinner.

## Main results

* `Skein.threadUnion_eq_of_bandSet_eq`: the element depends on the two framed links alone.
* `Skein.threadUnion_eq_of_isFramedLinkIsotopy`: it is an isotopy invariant of the pair.
* `Skein.threadUnion_thin`: bands of a smaller width give the same element.
-/

open scoped Manifold ContDiff
open Polynomial

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-- **The element `p(L) ∪ L'` depends on the framed links alone.**  If the bands `b` and `b'` sweep
out the same framed link, and the bands `c` and `c'` sweep out the same framed link disjoint from
it, then threading `p` along the first link beside the second gives the same element of the skein
module for both choices. -/
theorem threadUnion_eq_of_bandSet_eq {m n m' n' : ℕ} {b : Fin m → ℝ × ℝ → M}
    {c : Fin n → ℝ × ℝ → M} {b' : Fin m' → ℝ × ℝ → M} {c' : Fin n' → ℝ × ℝ → M}
    (h : AreDisjointFramedLinks I b c) (h' : AreDisjointFramedLinks I b' c')
    (hb : bandSet b = bandSet b') (hc : bandSet c = bandSet c') (p : R[X]) :
    threadUnion o A p b c = threadUnion o A p b' c' := by
  obtain ⟨e₁, he₁, -⟩ := FramedLink.exists_equiv_isotopic_cable h.1 h'.1 hb
  obtain ⟨e₂, he₂, -⟩ := FramedLink.exists_equiv_isotopic_cable h.2.1 h'.2.1 hc
  let e : Fin (m + n) ≃ Fin (m' + n') :=
    finSumFinEquiv.symm.trans ((e₁.sumCongr e₂).trans finSumFinEquiv)
  have hl : ∀ i, e (Fin.castAdd n i) = Fin.castAdd n' (e₁ i) := fun i => by simp [e]
  have hr : ∀ j, e (Fin.natAdd m j) = Fin.natAdd m' (e₂ j) := fun j => by simp [e]
  have hP : (fun i => Fin.append (fun _ : Fin m' => p) (fun _ : Fin n' => X) (e i)) =
      Fin.append (fun _ : Fin m => p) fun _ : Fin n => X := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [hl, Fin.append_left, Fin.append_left]
    | right j => rw [hr, Fin.append_right, Fin.append_right]
  have hband : ∀ i, band (Fin.append b c) i = band (fun i => Fin.append b' c' (e i)) i := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [band, hl, Fin.append_left] using he₁ i
    | right j => simpa only [band, hr, Fin.append_right] using he₂ j
  have hfam := h.1.append h.2.1 h.2.2
  have hfam' := (h'.1.append h'.2.1 h'.2.2).reindex e.injective
  rw [threadUnion_eq_threadFamily, threadUnion_eq_threadFamily, ← KCF.thread_comp_equiv e, hP]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (SkeinModule.mk_eq_of_isotopic o R A
    (FramedLink.isotopic_cable_of_band_eq hfam hfam' hband k)).symm

/-- **Isotopic pairs of framed links give the same element.**  If an isotopy of framed links goes
from the bands of `L` and `L'` together to those of `L₂` and `L₂'`, then `p(L) ∪ L'` is
`p(L₂) ∪ L₂'`. -/
theorem threadUnion_eq_of_isFramedLinkIsotopy {m n : ℕ} {b b' : Fin m → ℝ × ℝ → M}
    {c c' : Fin n → ℝ × ℝ → M} {G : ℝ → Fin (m + n) → ℝ × ℝ → M} (hG : IsFramedLinkIsotopy I G)
    (h₁ : G 1 = Fin.append b c) (h₂ : G 2 = Fin.append b' c') (p : R[X]) :
    threadUnion o A p b c = threadUnion o A p b' c' := by
  have key := thread_eq_of_family o A (B := fun u => G (u + 1))
    (fun i => (hG.1 i).comp (contMDiff_iff_contDiff.2 (by fun_prop :
      ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1 + 1, q.2))))
    (fun u hu => hG.2.1 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (Fin.append (fun _ : Fin m => p) fun _ : Fin n => X)
  rw [zero_add, one_add_one_eq_two, h₁, h₂] at key
  rw [threadUnion_eq_threadFamily, threadUnion_eq_threadFamily, key]

/-- **The width of the bands does not matter.**  Replacing every band of two disjoint framed links
by its middle part of relative width `w ≤ 1` leaves `p(L) ∪ L'` as it is. -/
theorem threadUnion_thin {m n : ℕ} {b : Fin m → ℝ × ℝ → M} {c : Fin n → ℝ × ℝ → M}
    (h : AreDisjointFramedLinks I b c) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (p : R[X]) :
    threadUnion o A p (fun i q => b i (q.1, w * q.2)) (fun j q => c j (q.1, w * q.2)) =
      threadUnion o A p b c := by
  rw [threadUnion_eq_threadFamily, threadUnion_eq_threadFamily,
    ← KCF.thread_comp_mul_snd (h.1.append h.2.1 h.2.2) (fun _ => hw) fun _ => hw1]
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]
  | right j => simp only [Fin.append_right]

end Skein
