/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Subfactor
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsCalculus

/-!
# The calculus of Temperley–Lieb boxes and the Temperley–Lieb planar algebra

`TemperleyLiebB.subfactorCalculus` computes with boxes, the combinations of crossingless pairings
of any number of points on the top edge: it has cups, caps, insertions, a reflection and the
coefficient of the empty box.  `ShadedPlanar.temperleyLieb` lets every shaded planar tangle act on
the combinations of pairings of an even number of points.

## Main results

* `Published3.Links.TemperleyLiebCalculus.act_eq_eval`: a tangle acts by the cups, caps and
  insertions of its slices.
* `Published3.Links.TemperleyLiebCalculus.subfactorCalculus_eq`: the spaces of the two are the
  same, and each operation of the calculus is the action of one tangle.
-/

noncomputable section

namespace Published3.Links.TemperleyLiebCalculus

open TemperleyLiebB ShadedPlanar PlanarEmbedding

variable {δ : ℝ}

/-- A tangle acts on the Temperley–Lieb planar algebra by the cups, caps and insertions of its
slices, applied to the empty box. -/
theorem act_eq_eval (hδ : 2 ≤ δ) {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
    (x : ∀ i, TemperleyLiebSpace (X i)) :
    boxEmb (2 * Y.2) ((temperleyLieb δ).act T x) =
      (TemperleyLiebB.subfactorCalculus hδ).eval (s := Y.1) (c := fun i => (X i).1)
        (fun i => boxEmb (2 * (X i).2) (x i)) T.word
        ((TemperleyLiebB.subfactorCalculus hδ).unit Y.1) :=
  boxEmb_stackWord δ x T.word T.valid _

/-- An odd number of points has no pairing. -/
private theorem isEmpty_diagram {m : ℕ} (hm : Odd m) : IsEmpty (Diagram 0 m) := by
  refine ⟨fun D => ?_⟩
  have h := Equiv.Perm.card_fixedPoints_modEq (f := (D.1 : Function.End (Fin 0 ⊕ Fin m)))
    (p := 2) (n := 1) (funext fun x => D.2.1 x)
  have h0 : IsEmpty (Function.fixedPoints D.1) := ⟨fun x => D.2.2.1 x.1 x.2⟩
  have h1 : m % 2 = 0 := by simpa [Nat.ModEq] using h
  have h2 := Nat.odd_iff.1 hm
  omega

/-- The calculus of boxes is the Temperley–Lieb planar algebra: the boxes with `2 k` points are
its space of colour `(s, k)` and there are none with an odd number of points; the empty box is the
empty diagram; a cup, a cap and an insertion are the actions of the tangles with one minimum, one
maximum and one inserted disc; the reflection is the involution, the coefficient of the empty box
the number of an element without points, and a loop has the same value. -/
theorem subfactorCalculus_eq (hδ : 2 ≤ δ) :
    let K := TemperleyLiebB.subfactorCalculus hδ
    let O := temperleyLieb δ
    (∀ s k, Set.BijOn (boxEmb (2 * k)) Set.univ (K.gr s (2 * k))) ∧
    (∀ s m, Odd m → K.gr s m = ⊥) ∧
    (∀ s, K.unit s = boxEmb 0 (O.empty s)) ∧
    (∀ s k p (hp : p ≤ 2 * k) (y : TemperleyLiebSpace (s, k)),
      K.cup (s := s) p (boxEmb (2 * k) y) =
        boxEmb (2 * (k + 1)) (O.act (minPicture s p k hp) fun _ => y)) ∧
    (∀ s k p (hp : p ≤ 2 * k) (y : TemperleyLiebSpace (s, k + 1)),
      K.cap (s := s) p (boxEmb (2 * (k + 1)) y) =
        boxEmb (2 * k) (O.act (maxPicture s p k hp) fun _ => y)) ∧
    (∀ s t j k p (hp : p ≤ 2 * k) (ht : t = ShadedPlanar.shade s p)
      (x : TemperleyLiebSpace (t, j)) (y : TemperleyLiebSpace (s, k)),
      K.ins (s := s) (t := t) p (boxEmb (2 * j) x) (boxEmb (2 * k) y) =
        boxEmb (2 * (k + j)) (O.act (insPicture hp ht rfl)
          (pairFamily (P := TemperleyLiebSpace) x y))) ∧
    (∀ s k (y : TemperleyLiebSpace (s, k)),
      K.adj (s := s) (boxEmb (2 * k) y) = boxEmb (2 * k) (O.star (c := (s, k)) y)) ∧
    (∀ s (y : TemperleyLiebSpace (s, 0)), K.coeff (s := s) (boxEmb 0 y) = O.scalar s y) ∧
    K.δ = δ := by
  intro K O
  have hmem : ∀ s k (y : TemperleyLiebSpace (s, k)), boxEmb (2 * k) y ∈ K.gr s (2 * k) :=
    fun s k y => boxEmb_mem y
  have hunit : ∀ s, K.unit s = boxEmb 0 (O.empty s) := fun s =>
    (act_eq_eval hδ (Picture.empty s) nofun).symm
  refine ⟨fun s k => ⟨fun y _ => boxEmb_mem y, (boxEmb_injective _).injOn, ?_⟩, fun s m hm => ?_,
    hunit, fun s k p hp y => ?_, fun s k p hp y => ?_, fun s t j k p hp ht x y => ?_,
    fun s k y => (boxEmb_star δ (m := (s, k)) y).symm, fun s y => ?_, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨y, Set.mem_univ y, rfl⟩
  · have := isEmpty_diagram hm
    refine eq_bot_iff.2 ?_
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y 0, map_zero]
    exact zero_mem _
  · refine Eq.trans ?_ (act_eq_eval hδ (minPicture s p k hp) fun _ => y).symm
    exact congrArg (K.cup p) (K.ins_unit (hmem s k y)).symm
  · refine Eq.trans ?_ (act_eq_eval hδ (maxPicture s p k hp) fun _ => y).symm
    exact congrArg (K.cap p) (K.ins_unit (hmem s (k + 1) y)).symm
  · refine Eq.trans ?_ (act_eq_eval hδ (insPicture hp ht rfl)
      (pairFamily (P := TemperleyLiebSpace) x y)).symm
    exact congrArg (K.ins p (boxEmb (2 * j) x)) (K.ins_unit (hmem s k y)).symm
  · refine (scalar_eq (isSubfactor_temperleyLieb hδ) (boxEmb_injective 0 ?_)).symm
    rw [map_smul, ← hunit]
    exact (K.eq_coeff_smul (hmem s 0 y)).symm

end Published3.Links.TemperleyLiebCalculus

end
