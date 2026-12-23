import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketModel
import Canon.Other.Proofs.Lemmas.LinkHomology.BracketSymmetry
import Canon.Other.Proofs.Lemmas.LinkHomology.Invariance.Renumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.Kink.Contraction
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Normalise

/-!
# Khovanov homology under the oriented first Reidemeister move

A curl whose `0`-resolution cuts off a small circle lowers the degree of the bracket by one; the
other curl is the mirror image of such a one, so by transposing the complexes it raises the height
by one and the degree by two. The sign of the curl fixes which case occurs, and the normalisation
by the numbers of crossings of each sign cancels the shift.
-/

namespace Canon

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram}

theorem IsErasure.rotate {S : Finset (Fin D'.numCrossings)}
    {e : Fin D.numCrossings → Fin D'.numCrossings} (h : D'.IsErasure S D e)
    (k : Fin D'.numCrossings → Fin 4) (k₀ : Fin D.numCrossings → Fin 4)
    (hk : ∀ c, k (e c) = k₀ c) : (D'.rotate k).IsErasure S (D.rotate k₀) e := by
  obtain ⟨hinj, hrange, hmem, hcomp⟩ := h
  refine ⟨hinj, hrange, fun x => ?_,
    (D.numComponents_rotate _).trans (hcomp.trans (D'.numComponents_rotate _).symm)⟩
  let φ : Fin D'.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 := D'.rotateSlots k
  have hpass : ∀ y, φ ((D'.rotate k).passThrough S y) = D'.passThrough S (φ y) := by
    rintro ⟨c, r⟩
    by_cases hc : c ∈ S
    · exact (congrArg φ (if_pos hc)).trans
        ((show φ (c, r + 2) = D'.opposite (φ (c, r)) from
          Prod.ext rfl (add_right_comm r 2 (k c))).trans (if_pos hc).symm)
    · exact (congrArg φ (if_neg hc)).trans (if_neg hc).symm
  have heq := closureUnder_map φ (f := (D'.rotate k).edge) (f' := D'.edge)
    (fun y => φ.apply_symm_apply _) hpass (Prod.map e id x)
  have hx := hmem (x.1, x.2 + k₀ x.1)
  have hφ : Prod.map e id (x.1, x.2 + k₀ x.1) = φ (Prod.map e id x) := by
    exact Prod.ext rfl (congrArg (x.2 + ·) (hk x.1).symm)
  rw [hφ, ← heq] at hx
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
  have hy' : φ y = φ (Prod.map e id ((D.rotate k₀).edge x)) := by
    rw [hyx]
    obtain ⟨c, r⟩ := x
    show Prod.map e id (D.edge (c, r + k₀ c)) =
      (e (D.edge (c, r + k₀ c)).1,
        (D.edge (c, r + k₀ c)).2 - k₀ (D.edge (c, r + k₀ c)).1 + k (e (D.edge (c, r + k₀ c)).1))
    rw [hk (D.edge (c, r + k₀ c)).1, sub_add_cancel]
    rfl
  exact φ.injective hy' ▸ hy

theorem IsErasure.mirror {S : Finset (Fin D'.numCrossings)}
    {e : Fin D.numCrossings → Fin D'.numCrossings} (h : D'.IsErasure S D e) :
    D'.mirror.IsErasure S D.mirror e :=
  h.rotate _ _ fun _ => rfl

end UnorientedDiagram

namespace LinkHomology

open UnorientedDiagram

variable {R : Type*} [CommRing R]

/-- A curl numbered last shifts the bracket by `(0, -1)` or `(1, 2)` by the parity of its slot. -/
theorem bracketEquivalent_of_isKink {D D' : UnorientedDiagram}
    {e : Fin D.numCrossings → Fin D'.numCrossings} {a : Fin D'.numCrossings} {s : Fin 4}
    (hk : D'.IsKink a s) (he : D'.IsErasure {a} D e) (hmono : StrictMono e)
    (hlt : ∀ c, e c < a) (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    BracketEquivalent R D D'
      (if (s : ℕ) % 2 = 0 then ((0 : ℤ), (-1 : ℤ)) else ((1 : ℤ), (2 : ℤ))) := by
  have hparity : ∀ r : Fin 4, ((r : ℕ) % 2 = 0 → r = 0 ∨ r = 2) ∧
      ((r : ℕ) % 2 ≠ 0 → r + 3 = 0 ∨ r + 3 = 2) ∧ r + 3 + 1 = r := by decide
  split_ifs with hs
  · exact IsSplitKink.bracketEquivalent ⟨hk, (hparity s).1 hs, he, hmono, hlt⟩ hD'
  · have hk' : D'.mirror.IsKink a (s + 3) := by
      show (D'.rotateSlots fun _ => 1).symm (D'.edge (a, s + 3 + 1)) = (a, s + 3 + 1)
      rw [(hparity s).2.2, hk]
      exact Prod.ext rfl (add_sub_cancel_right s 1)
    have hm : D.mirror.IsPlanar := (D.isPlanar_rotate_iff _).2 hD
    have hm' : D'.mirror.IsPlanar := (D'.isPlanar_rotate_iff _).2 hD'
    have h : IsSplitKink D'.mirror D.mirror e a (s + 3) :=
      ⟨hk', (hparity s).2.1 hs, he.mirror, hmono, hlt⟩
    obtain ⟨U, hU, hUd⟩ :=
      (SlotMatch.ofRotate D (fun _ => 1) true fun _ => rfl).exists_transpose (R := R) rfl
        (fun _ _ h => h) hm hD
    obtain ⟨V, hV, hVd⟩ :=
      (SlotMatch.ofRotate D' (fun _ => 1) true fun _ => rfl).exists_transpose (R := R) rfl
        (fun _ _ h => h) hm' hD'
    have hn : (D'.numCrossings : ℤ) = D.numCrossings + 1 := by
      have := he.numCrossings_add
      simp only [Finset.card_singleton] at this
      omega
    convert (h.bracketEquivalent hm').of_transpose U V _ _ hU hV hUd hVd using 1
    ext <;> simp [UnorientedDiagram.rotate, hn]

/-- Renumbering puts a given curl last, keeping its slot; its sign is fixed by the parity of that
slot, and the other crossings keep their signs. -/
theorem exists_isKink_last_of_isErasure {D D' : LinkDiagram} (hD : D.IsPlanar)
    {c : Fin D.numCrossings} {s : Fin 4} {e : Fin D'.numCrossings → Fin D.numCrossings}
    (hk : D.IsKink c s) (he : D.IsErasure {c} D'.toUnorientedDiagram e)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x)) :
    ∃ (E : LinkDiagram) (a : Fin E.numCrossings)
      (e : Fin D'.numCrossings → Fin E.numCrossings),
      D.IsIso E ∧ E.IsPlanar ∧ E.IsKink a s ∧ E.IsErasure {a} D'.toUnorientedDiagram e ∧
      StrictMono e ∧ (∀ c, e c < a) ∧ (∀ c, E.isPositive (e c) = D'.isPositive c) ∧
      E.numPositive = D'.numPositive + (if (s : ℕ) % 2 = 0 then 1 else 0) ∧
      E.numNegative = D'.numNegative + (if (s : ℕ) % 2 = 0 then 0 else 1) := by
  have hcard : D'.numCrossings + 1 = D.numCrossings := by simpa using he.numCrossings_add
  have hsurj : Function.Surjective (Fin.snoc e c : Fin (D'.numCrossings + 1) → _) := fun x => by
    by_cases hx : x = c
    · exact ⟨Fin.last _, by simp [hx]⟩
    · obtain ⟨y, rfl⟩ := (he.mem_range x).2 (by simpa using hx)
      exact ⟨y.castSucc, by simp⟩
  let σ : Fin D.numCrossings ≃ Fin (D'.numCrossings + 1) := (Equiv.ofBijective _
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp [hcard]⟩)).symm
  have hc : σ c = Fin.last _ := σ.symm.injective (by simp [σ])
  have hold : σ ∘ e = Fin.castSucc := funext fun y => σ.symm.injective (by simp [σ])
  let E := D.renumber σ
  have hiso : D.IsIso E := LinkDiagram.isIso_renumber σ
  have hE : E.IsPlanar := by
    refine (UnorientedDiagram.IsIso.isPlanar_iff ?_).1 hD
    exact ⟨rfl, σ, fun _ => false, fun x => by
      simp only [Bool.false_eq_true, if_false, add_zero]
      exact (LinkDiagram.renumber_edge σ x).symm⟩
  have hkE : E.IsKink (Fin.last _) s := by
    rw [← hc]
    show E.edge (Prod.map σ id (c, s)) = Prod.map σ id (c, s + 1)
    rw [LinkDiagram.renumber_edge, hk]
  have heE : E.IsErasure {Fin.last _} D'.toUnorientedDiagram Fin.castSucc := by
    have hm : ({c} : Finset _).map σ.toEmbedding = {Fin.last D'.numCrossings} :=
      (Finset.map_singleton _ _).trans (congrArg _ hc)
    exact hold ▸ hm ▸ LinkDiagram.isErasure_renumber σ he
  have hp : E.isPositive (Fin.last _) = decide ((s : ℕ) % 2 = 0) :=
    LinkDiagram.isPositive_of_isKink hkE
  have hsignE : ∀ y : Fin D'.numCrossings, E.isPositive y.castSucc = D'.isPositive y := fun y => by
    rw [hsign, ← congrFun hold y]
    exact congrArg D.isPositive (σ.symm_apply_apply _)
  have hcount : ∀ b, (Finset.univ.filter fun x => E.isPositive x = b).card =
      (Finset.univ.filter fun x => D'.isPositive x = b).card +
        if E.isPositive (Fin.last _) = b then 1 else 0 := fun b => by
    rw [Finset.card_filter, Finset.card_filter]
    refine (Fin.sum_univ_castSucc (n := D'.numCrossings) _).trans ?_
    simp only [hsignE]
  have hpos : E.numPositive = D'.numPositive + if (s : ℕ) % 2 = 0 then 1 else 0 := by
    rw [LinkDiagram.numPositive, LinkDiagram.numPositive, hcount, hp]
    simp
  have hneg : E.numNegative = D'.numNegative + if (s : ℕ) % 2 = 0 then 0 else 1 := by
    rw [LinkDiagram.numNegative, LinkDiagram.numNegative, hcount, hp]
    rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with h | h <;> simp [h]
  exact ⟨E, Fin.last _, Fin.castSucc, hiso, hE, hkE, heE, Fin.strictMono_castSucc,
    Fin.castSucc_lt_last, hsignE, hpos, hneg⟩

/-- Every first Reidemeister move can be renumbered to take out the last crossing. -/
theorem exists_isKink_last {D D' : LinkDiagram} (hD : D.IsPlanar) (h : D.IsReidemeisterOne D') :
    ∃ (E : LinkDiagram) (s : Fin 4) (a : Fin E.numCrossings)
      (e : Fin D'.numCrossings → Fin E.numCrossings),
      D.IsIso E ∧ E.IsPlanar ∧ E.IsKink a s ∧ E.IsErasure {a} D'.toUnorientedDiagram e ∧
      StrictMono e ∧ (∀ c, e c < a) ∧ (∀ c, E.isPositive (e c) = D'.isPositive c) ∧
      E.numPositive = D'.numPositive + (if (s : ℕ) % 2 = 0 then 1 else 0) ∧
      E.numNegative = D'.numNegative + (if (s : ℕ) % 2 = 0 then 0 else 1) :=
  let ⟨_, s, _, hk, he, hsign⟩ := h
  let ⟨E, h'⟩ := exists_isKink_last_of_isErasure hD hk he hsign
  ⟨E, s, h'⟩

/-- A first Reidemeister move on planar codes keeps Khovanov homology in every bidegree. -/
theorem nonempty_khovanovHomology_equiv_of_isReidemeisterOne (R : Type*) [CommRing R]
    {D D' : LinkDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar) (h : D.IsReidemeisterOne D')
    (i j : ℤ) : Nonempty (khovanovHomology R D i j ≃ₗ[R] khovanovHomology R D' i j) := by
  obtain ⟨E, s, a, e, hiso, hE, hk, he, hmono, hlt, -, hpos, hneg⟩ := exists_isKink_last hD h
  obtain ⟨e₁⟩ := nonempty_khovanovHomology_equiv_of_isIso R hiso hD i j
  obtain ⟨e₂⟩ := (bracketEquivalent_of_isKink (R := R) hk he hmono hlt hD' hE
    ).nonempty_linearEquiv_of_shift hD' hE
      (by split_ifs at hneg ⊢ <;> simp <;> omega)
      (by split_ifs at hneg hpos ⊢ <;> simp <;> omega) i j
  exact ⟨e₁.trans e₂.symm⟩

end LinkHomology

end Canon
