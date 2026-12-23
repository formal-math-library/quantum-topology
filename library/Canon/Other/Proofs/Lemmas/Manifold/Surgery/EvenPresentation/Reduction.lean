import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Alexander
import Canon.Other.Proofs.Lemmas.Braid.OddTwist
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.ClosureUnique
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Knot.TorusLink.Degenerate
import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Characteristic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.TwistLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.TwistStrands
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.UnknotPosition
import Mathlib.Tactic.LinearCombination

/-!
# Removing a characteristic knot

A characteristic knot of a framed link becomes an unknot by blow-ups of circles round three and
round five of its strands in a closed braid, then gets framing one by blow-ups of meridians, and is
then blown down. Together with handle slides this takes every framed link to one with all
framings even.

## Main results

* `Canon.SpatialFramedLink.exists_related_even_framings`
-/

noncomputable section

open Set

namespace Canon

namespace SpatialFramedLink

variable {A B L : SpatialFramedLink}

/-- A set of components stays characteristic along an isotopy of framed links. -/
private lemma isCharacteristicSet_map {f : Fin L.numComponents ≃ Fin B.numComponents}
    (h : L.IsIsotopicVia B f) {C : Finset (Fin L.numComponents)}
    (hC : IsCharacteristicSet L.linkingMatrix C) :
    IsCharacteristicSet B.linkingMatrix (C.map f.toEmbedding) := fun k' => by
  obtain ⟨k, rfl⟩ := f.surjective k'
  rw [Finset.sum_map, h.linkingMatrix_eq]
  simp only [Equiv.coe_toEmbedding, h.linkingMatrix_eq]
  exact hC k

/-- The braid of a knot has a single cycle. -/
private lemma sameCycle_toPerm {K : Link} (hK : K.numComponents = 1) {n : ℕ} {w : BraidWord n}
    (h : K.IsIsotopic w.closedLink) :
    0 < n ∧ ∀ p q, (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle p q := by
  obtain ⟨e, -⟩ := h
  have hcard : Nat.card w.closedSystem.Component = 1 := by
    simpa [BraidWord.closedLink, StrandSystem.toLink, hK, Fintype.card_fin] using
      (Fin.equiv_iff_eq.1 ⟨e⟩).symm
  obtain ⟨hsub, ⟨c⟩⟩ := Nat.card_eq_one_iff_unique.1 hcard
  refine ⟨c.out.pos, fun p q => ?_⟩
  have := Quotient.exact (Subsingleton.elim (α := w.closedSystem.Component) ⟦p⟧ ⟦q⟧)
  exact Equiv.Perm.sameCycle_inv.1 this

variable {R : SpatialFramedLink → SpatialFramedLink → Prop}
  (htrans : ∀ {A B C}, R A B → R B C → R A C)
  (hiso : ∀ {A B : SpatialFramedLink}, A.IsIsotopicUnoriented B → R A B)
  (hunknot : ∀ {A B : SpatialFramedLink}, A.IsUnknotSurgery B → R A B ∧ R B A)

include htrans hiso hunknot in
/-- Inserting a circle that links a characteristic knot an odd number of times leaves it
characteristic, with framing changed by that number squared. -/
private lemma exists_step {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5)
    (i : Fin L.numComponents) (hC : IsCharacteristicSet L.linkingMatrix {i}) {n : ℕ}
    (hmn : m ≤ n)
    {w : BraidWord n} (hw : (L.toLink.componentKnot i).1.IsIsotopic w.closedLink) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) :
    ∃ (A : SpatialFramedLink) (j : Fin A.numComponents) (v : BraidWord n),
      R L A ∧ IsCharacteristicSet A.linkingMatrix {j} ∧
      (A.toLink.componentKnot j).1.IsIsotopic v.closedLink ∧
      BraidGroup.ofWord v = BraidGroup.ofWord w * BraidGroup.inclusion hmn
        ((List.ofFn fun j : Fin (m - 1) => BraidGroup.σ j).prod ^ m) ^ ε ∧
      A.linkingMatrix j j = L.linkingMatrix i i + ε * (m : ℤ) ^ 2 := by
  obtain ⟨B, A, f, e, v, hf, he, hlk, hv, hvw⟩ :=
    exists_isCircleTwistVia_closedLink L i w hw hm hmn hε
  refine ⟨A, e (some (f i)), v, htrans (hiso (IsIsotopic.isIsotopicUnoriented ⟨f, hf⟩))
    (hunknot (he.isUnknotSurgery hε)).2, ?_, hv, hvw, ?_⟩
  · have hB : ∀ k, (B.linkingMatrix k (f i) : ZMod 2) = B.linkingMatrix k k := fun k => by
      simpa using isCharacteristicSet_map hf hC k
    have ha : (A.linkingMatrix (e none) (e (some (f i))) : ZMod 2) = 1 := by
      rw [ZMod.intCast_eq_one_iff_odd, ← Int.natAbs_odd,
        show (A.linkingMatrix (e none) (e (some (f i)))).natAbs = m from
          Int.natCast_inj.1 (by rwa [Int.natCast_natAbs])]
      rcases hm with rfl | rfl | rfl <;> decide
    have hεc : (ε : ZMod 2) = 1 := by rcases hε with rfl | rfl <;> rfl
    have sq : ∀ x : ZMod 2, x * x = x := by decide
    intro k'
    obtain ⟨k, rfl⟩ := e.surjective k'
    rw [Finset.sum_singleton]
    cases k with
    | none => rw [ha, show A.linkingMatrix (e none) (e none) = ε from ?_, hεc]
              simpa [linkingMatrix] using he.2.1
    | some k =>
      have h1 := congrArg (Int.cast : ℤ → ZMod 2) (he.linkingMatrix_eq k (f i))
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) (he.linkingMatrix_eq k k)
      push_cast at h1 h2
      rw [ha, hεc, hB k, h2, hεc, sq, mul_one, sub_left_inj] at h1
      exact h1.symm
  · have h1 := he.linkingMatrix_eq (f i) (f i)
    rw [hf.linkingMatrix_eq] at h1
    have h2 : A.linkingMatrix (e none) (e (some (f i))) *
        A.linkingMatrix (e none) (e (some (f i))) = (m : ℤ) ^ 2 := by
      rw [← hlk, sq_abs, sq]
    rw [h2] at h1
    linear_combination -h1

include htrans hiso hunknot in
/-- A characteristic unknot is blown down after its framing has been brought to one, and all
framings are then even. -/
private lemma exists_even_of_unknot (i : Fin L.numComponents)
    (hC : IsCharacteristicSet L.linkingMatrix {i}) {w : BraidWord 1}
    (hw : (L.toLink.componentKnot i).1.IsIsotopic w.closedLink) :
    ∃ L' : SpatialFramedLink, R L L' ∧ ∀ k, Even (L'.linkingMatrix k k) := by
  induction hd : (L.linkingMatrix i i - 1).natAbs generalizing L w with
  | succ d ih =>
    obtain ⟨ε, hε, hd'⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        (L.linkingMatrix i i + ε - 1).natAbs = d := by
      rcases le_or_gt (L.linkingMatrix i i) 1 with h | h
      · exact ⟨1, .inl rfl, by omega⟩
      · exact ⟨-1, .inr rfl, by omega⟩
    obtain ⟨A, j, v, hR, hA, hv, hvw, hjj⟩ :=
      exists_step @htrans @hiso @hunknot (.inl rfl) i hC le_rfl hw ε hε
    obtain ⟨L', hR', heven⟩ := ih j hA hv (by rw [hjj]; simpa using hd')
    exact ⟨L', htrans hR hR', heven⟩
  | zero =>
    have hii : L.linkingMatrix i i = 1 := by omega
    have hunk : (L.toLink.componentKnot i).1.IsIsotopic (Link.unlink 1) := by
      refine hw.trans ((BraidWord.isIsotopic_closedLink_of_ofWord_eq (w' := []) ?_).trans
        (BraidWord.isIsotopic_closedLink_nil_unlink 1))
      induction w with
      | nil => rfl
      | cons l w => exact l.1.elim0
    obtain ⟨A, f, hf, hcirc, hwall⟩ := exists_isIsotopicVia_horizontalUnitCircle L i hunk
    obtain ⟨m, hm⟩ : ∃ m, A.numComponents = m + 1 :=
      ⟨A.numComponents - 1, by have := (f i).2; omega⟩
    let e : Option (Fin m) ≃ Fin A.numComponents :=
      (finSuccEquiv' (finCongr hm (f i))).symm.trans (finCongr hm).symm
    have he0 : e none = f i := by simp [e]
    have hw' : ∀ k t, A.curve (e (some k)) t ∉ twistWall := fun k =>
      hwall _ fun h => by simpa [← he0] using e.injective (h.trans he0.symm)
    have hA : A.linkingMatrix (e none) (e none) = 1 := by rw [he0, hf.linkingMatrix_eq, hii]
    have he : IsCircleTwistVia A (fullTwisted A (-1) m e hw') e 1 :=
      ⟨he0 ▸ hcirc, (dif_pos rfl).symm.trans hA,
        fun k t => ⟨hw' k t, rfl, rfl⟩⟩
    refine ⟨fullTwisted A (-1) m e hw',
      htrans (hiso (IsIsotopic.isIsotopicUnoriented ⟨f, hf⟩))
      (hunknot (he.isUnknotSurgery (.inl rfl))).1, fun k => ?_⟩
    have hrow := isCharacteristicSet_map hf hC (e (some k))
    rw [Finset.map_singleton, Finset.sum_singleton, Equiv.coe_toEmbedding, ← he0,
      A.isSymm_linkingMatrix.apply] at hrow
    have hkk := congrArg (Int.cast : ℤ → ZMod 2) (he.linkingMatrix_eq k k)
    push_cast at hkk
    rw [one_mul, (by decide : ∀ x : ZMod 2, x * x = x)] at hkk
    exact even_iff_two_dvd.2
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (hkk.trans (sub_eq_zero.2 hrow.symm)))

include htrans hiso hunknot in
/-- A characteristic knot can be removed. -/
private theorem exists_even_of_singleton (i : Fin L.numComponents)
    (hC : IsCharacteristicSet L.linkingMatrix {i}) :
    ∃ L' : SpatialFramedLink, R L L' ∧ ∀ k, Even (L'.linkingMatrix k k) := by
  obtain ⟨n, β, hβ⟩ := (L.toLink.componentKnot i).1.exists_closure
  obtain ⟨w₀, rfl⟩ := BraidGroup.ofWord_surjective β
  obtain ⟨hn, hcyc⟩ := sameCycle_toPerm (L.toLink.componentKnot i).2 hβ.isIsotopic_closedLink
  let P : ∀ n, BraidGroup n → Prop := fun n β =>
    ∃ (A : SpatialFramedLink) (j : Fin A.numComponents) (w : BraidWord n),
      R L A ∧ IsCharacteristicSet A.linkingMatrix {j} ∧
      (A.toLink.componentKnot j).1.IsIsotopic w.closedLink ∧ BraidGroup.ofWord w = β
  have htwist : ∀ {m} (_ : m = 1 ∨ m = 3 ∨ m = 5) n (h : m ≤ n) (β : BraidGroup n),
      P n (β * BraidGroup.inclusion h ((List.ofFn fun j : Fin (m - 1) => BraidGroup.σ j).prod ^ m))
        ↔ P n β := fun hm n h β => by
    refine ⟨fun ⟨A, j, w, hR, hA, hw, he⟩ => ?_, fun ⟨A, j, w, hR, hA, hw, he⟩ => ?_⟩
    · obtain ⟨A', j', v, hR', hA', hv, hvw, -⟩ :=
        exists_step @htrans @hiso @hunknot hm j hA h hw (-1) (.inr rfl)
      exact ⟨A', j', v, htrans hR hR', hA', hv, by rw [hvw, he, zpow_neg_one]; group⟩
    · obtain ⟨A', j', v, hR', hA', hv, hvw, -⟩ :=
        exists_step @htrans @hiso @hunknot hm j hA h hw 1 (.inl rfl)
      exact ⟨A', j', v, htrans hR hR', hA', hv, by rw [hvw, he, zpow_one]⟩
  have h1 : P 1 1 := by
    refine BraidGroup.oddTwist_induction (P := P) (fun n α β ⟨A, j, w, hR, hA, hw, he⟩ => ?_)
      (fun n hn β b => ?_) (fun n h β => by
        simpa [BraidGroup.natGen, List.ofFn_succ, mul_assoc] using
          htwist (.inr (.inl rfl)) n h β)
      (fun n h β => by
        simpa [BraidGroup.natGen, List.ofFn_succ, mul_assoc] using
          htwist (.inr (.inr rfl)) n h β) hn (BraidGroup.ofWord w₀) hcyc
      ⟨L, i, w₀, hiso (isIsotopicUnoriented_refl L), hC, hβ.isIsotopic_closedLink, rfl⟩
    · obtain ⟨w', hw'⟩ := BraidGroup.ofWord_surjective (α⁻¹ * β * α)
      exact ⟨A, j, w', hR, hA,
        hw.trans (BraidWord.isIsotopic_closedLink_conj α (he ▸ hw')), hw'⟩
    · refine ⟨fun ⟨A, j, w', hR, hA, hw, he⟩ => ?_,
        fun ⟨A, j, w, hR, hA, hw, he⟩ => ?_⟩
      · obtain ⟨w, hw'⟩ := BraidGroup.ofWord_surjective β
        exact ⟨A, j, w, hR, hA,
          hw.trans (w.isIsotopic_closedLink_stabilization hn b w' (hw' ▸ he)), hw'⟩
      · obtain ⟨w', hw'⟩ := BraidGroup.ofWord_surjective (BraidGroup.stabilization hn β b)
        exact ⟨A, j, w', hR, hA,
          hw.trans (w.isIsotopic_closedLink_stabilization hn b w' (he ▸ hw')).symm, hw'⟩
  obtain ⟨A, j, w, hR, hA, hw, -⟩ := h1
  obtain ⟨L', hR', h⟩ := exists_even_of_unknot @htrans @hiso @hunknot j hA hw
  exact ⟨L', htrans hR hR', h⟩

include htrans hiso hunknot in
/-- A transitive relation containing isotopy, band slides and surgeries on unknots, in both
directions, relates every framed link to one with even framings. -/
theorem exists_related_even_framings
    (hslide : ∀ {A B : SpatialFramedLink}, A.IsBandSlide B → R A B) :
    ∃ L' : SpatialFramedLink, R L L' ∧ ∀ k, Even (L'.linkingMatrix k k) := by
  obtain ⟨C, hC⟩ := exists_isCharacteristicSet L.isSymm_linkingMatrix
  obtain ⟨L₁, C₁, hR, hC₁, hle⟩ :=
    exists_related_isCharacteristicSet_card_le_one @htrans @hiso @hslide L C hC
  rcases C₁.eq_empty_or_nonempty with rfl | hne
  · exact ⟨L₁, hR, (isCharacteristicSet_empty_iff _).1 hC₁⟩
  obtain ⟨i, rfl⟩ : ∃ i, C₁ = {i} :=
    Finset.card_eq_one.1 (le_antisymm hle hne.card_pos)
  obtain ⟨L', hR', h⟩ :=
    exists_even_of_singleton @htrans @hiso @hunknot i hC₁
  exact ⟨L', htrans hR hR', h⟩

end SpatialFramedLink

end Canon
