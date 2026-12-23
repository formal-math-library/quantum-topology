/-
The circles at a seam and the others.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PartTurns

/-!
# The circles at a seam

A seam is given by the vertices of a triangulated curve with a successor along the sides of discs
and a mark in every component, the marks being those of the discs at the seam.  Every vertex of
the seam then starts a side of one of these discs.  A side of any other disc starts off the seam.

## Main results

* `exists_side_at_seam`: the sides at the seam.
* `notMem_seam_of_face`: **the other circles are off the seam.**
-/

open PreAbstractSimplicialComplex Relation Function

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n l : ℕ} {ι J : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : _root_.TuraevViro.DiscClosure K P v)
  {rim : Fin l → Fin n} {nxt : Fin l → Fin l} {edge : Fin l → Fin l → Prop}
  {letter : Fin l → J} {mark : J → Fin l} {disc : J → ι}
  (hside : ∀ u, ∃ d : K.Dart, (∃ a, S.toMap.face d = Sum.inr a) ∧ d.1 = (rim u, rim (nxt u)))
  (hedge : ∀ u w, edge u w → u = w ∨ nxt u = w ∨ nxt w = u)
  (hconn : ∀ u w, letter u = letter w → ReflTransGen edge u w)
  (hletter : ∀ j, letter (mark j) = j) (hmark : ∀ j, rim (mark j) = v (disc j))
include hside hedge hconn hletter hmark

/-- At every vertex of the seam a side of the disc of its component starts. -/
theorem exists_side_at_seam (u : Fin l) :
    ∃ d : K.Dart, S.toMap.face d = Sum.inr (disc (letter u)) ∧ d.1.1 = rim u := by
  choose d hda he using hside
  choose a hd using hda
  -- the side after the one at `u` starts at the next vertex and is of the same disc
  have hnext : ∀ u, a (nxt u) = a u := fun u => by
    have hf : S.toMap.face ((S.rot⁻¹ * Dart.flip K) (d u)) = Sum.inr (a u) :=
      (((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm).trans (hd u)
    have hv : ((S.rot⁻¹ * Dart.flip K) (d u)).1.1 = (d (nxt u)).1.1 := by
      have h₁ : ((S.rot⁻¹ * Dart.flip K) (d u)).1.1 = (Dart.flip K (d u)).1.1 :=
        (S.vert_eq_iff _ _).2 ⟨1, by simp⟩
      rw [h₁, he (nxt u)]
      exact congrArg Prod.snd (he u)
    have e := S.disc_vertex_inj _ _ _ _ hf (hd (nxt u)) hv
    exact Sum.inr_injective ((hd _).symm.trans ((congrArg S.toMap.face e).symm.trans hf))
  have hsame : ∀ u w, ReflTransGen edge u w → a u = a w := fun u w h => by
    induction h with
    | refl => rfl
    | tail _ hbc ih =>
      rcases hedge _ _ hbc with rfl | rfl | rfl
      exacts [ih, ih.trans (hnext _).symm, ih.trans (hnext _)]
  have hm : a (mark (letter u)) = disc (letter u) := by
    have e := S.disc_vertex_inj _ _ _ _ (hd (mark (letter u))) (S.face_discBase (disc (letter u)))
      (by rw [S.vert_discBase, he, hmark])
    exact Sum.inr_injective ((hd _).symm.trans ((congrArg S.face e).trans (S.face_discBase _)))
  exact ⟨d u, (hd u).trans (congrArg _ ((hsame u _ (hconn u _ (hletter _).symm)).trans hm)),
    congrArg Prod.fst (he u)⟩

/-- **A side of a disc off the seam starts off the seam.** -/
theorem notMem_seam_of_face {z : K.Dart} {c : ι} (hz : S.toMap.face z = Sum.inr c)
    (hc : ∀ j, disc j ≠ c) : z.1.1 ∉ Set.range rim := by
  rintro ⟨u, hu⟩
  obtain ⟨d, hd, hdu⟩ := exists_side_at_seam S hside hedge hconn hletter hmark u
  have e := S.disc_vertex_inj _ _ _ _ hd hz (hdu.trans hu)
  exact hc _ (Sum.inr_injective ((hd.symm.trans (congrArg S.toMap.face e)).trans hz))

end ShortProofs.TuraevViroExtended
