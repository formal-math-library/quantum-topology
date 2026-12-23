import Canon.Lemmas.Tangle.FramedClass
import Canon.Lemmas.Tangle.FramedGluing
import Canon.Lemmas.Tangle.FramedNormalForm
import Canon.Lemmas.Tangle.ProductClass
import Canon.Lemmas.Tangle.ProductFreeIsotopy

/-!
# Existence of products of framed tangles

A framed tangle is in normal form at the faces of its box when its arcs are vertical and its
framing is the blackboard framing near the end points of the arcs.

* `FramedTangleB.exists_fixedEndIsotopic_hasStraightEnds`: a framed tangle in normal form can be
  deformed, with fixed end points, into a framed tangle with straight ends, again with the
  blackboard framing near the end points of its arcs.
* `FramedTangleB.exists_isotopic_isProduct`: if the word of signs on the bottom line of a framed
  tangle is the word on the top line of another, the first is isotopic, and the second isotopic
  with fixed ends, to framed tangles that have a product.
* `TangleB.FramedHom.exists_isComp`: two classes of framed tangles, the second starting at the
  word at which the first ends, have a composite.
-/

open Set

namespace FramedTangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- **Straightening the ends of a framed tangle.**  A framed tangle whose arcs are vertical and
whose framing is `(0, -1, 0)` near the end points of the arcs can be deformed, with fixed end
points, into a framed tangle with straight ends, with the same end points, whose arcs are
vertical there and whose framing is `(0, -1, 0)` near the end points of the arcs. -/
theorem exists_fixedEndIsotopic_hasStraightEnds {T : FramedTangleB a c}
    (hv : T.toTangleB.HasVerticalEnds) (hb : T.HasBlackboardEnds) :
    ∃ S : FramedTangleB a c, T.FixedEndIsotopic S ∧ S.toTangleB.HasStraightEnds ∧
      S.HasBlackboardEnds ∧ (∀ i, S.arc i 0 = T.arc i 0 ∧ S.arc i 1 = T.arc i 1) ∧
      ∀ i, ((deriv (S.arc i) 0).1 = 0 ∧ (deriv (S.arc i) 0).2.1 = 0) ∧
        (deriv (S.arc i) 1).1 = 0 ∧ (deriv (S.arc i) 1).2.1 = 0 := by
  have ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0 := by
    intro i
    obtain ⟨ε, hε, hc⟩ := hv i
    have h0 := hc 0 (Or.inl ⟨le_rfl, hε.le⟩)
    have h1 := hc 1 (Or.inr ⟨by linarith, le_rfl⟩)
    exact ⟨fun hz => T.arc_deriv_ne_zero i 0 ⟨le_rfl, zero_le_one⟩
        (Prod.ext h0.1 (Prod.ext h0.2 hz)),
      fun hz => T.arc_deriv_ne_zero i 1 ⟨zero_le_one, le_rfl⟩
        (Prod.ext h1.1 (Prod.ext h1.2 hz))⟩
  obtain ⟨S, hTS, hS, hends, hvert⟩ :=
    TangleB.exists_fixedEndIsotopic_hasStraightEnds T.toTangleB ht
  obtain ⟨S', rfl, hTS', hbS'⟩ :=
    exists_fixedEndIsotopic_of_toTangle hTS hv (hS.hasVerticalEnds hvert)
  exact ⟨S', hTS', hS, hbS' hb, hends, hvert⟩

/-- **The product of two framed tangles in normal form, up to isotopy.**  Let the arcs of two
framed tangles be vertical, and their framings `(0, -1, 0)`, near the end points of the arcs.
If the word of signs on the bottom line of the first is the word on the top line of the second,
then the first is isotopic, and the second isotopic with fixed ends, to framed tangles with
straight ends that have a product; the product has straight ends, and the three framings are
`(0, -1, 0)` near the end points of the arcs. -/
theorem exists_isotopic_isProduct_of_hasVerticalEnds {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} (h : T₁.botWord = T₂.topWord)
    (hv₁ : T₁.toTangleB.HasVerticalEnds) (hb₁ : T₁.HasBlackboardEnds)
    (hv₂ : T₂.toTangleB.HasVerticalEnds) (hb₂ : T₂.HasBlackboardEnds) :
    ∃ (S₁ : FramedTangleB a₁ c₁) (S₂ : FramedTangleB a₂ c₂) (m n : ℕ) (T : FramedTangleB m n),
      T₁.IsotopicB S₁ ∧ T₂.FixedEndIsotopic S₂ ∧ S₁.IsProduct S₂ T ∧
      (S₁.toTangleB.HasStraightEnds ∧ S₁.HasBlackboardEnds) ∧
      (S₂.toTangleB.HasStraightEnds ∧ S₂.HasBlackboardEnds) ∧
      T.toTangleB.HasStraightEnds ∧ T.HasBlackboardEnds := by
  -- the width of the first is rescaled so that the end points match
  obtain ⟨f, hf, hf0, hfw, hm⟩ := TangleB.exists_isIncrDiffeo_ends_match T₁.toTangleB T₂.toTangleB h
  obtain ⟨R, hR, hRw, hRv, hRb, hRarc⟩ : ∃ R : FramedTangleB a₁ c₁, T₁.IsRescaling R ∧
      R.width = f T₁.width ∧ R.toTangleB.HasVerticalEnds ∧ R.HasBlackboardEnds ∧
      ∀ i t, R.arc i t = (f (T₁.arc i t).1, (T₁.arc i t).2.1, (T₁.arc i t).2.2) :=
    ⟨T₁.rescale f (fun t => t) hf TangleB.isIncrDiffeo_id hf0 rfl,
      isRescaling_rescale T₁ hf TangleB.isIncrDiffeo_id hf0 rfl, rfl,
      hv₁.rescale hf TangleB.isIncrDiffeo_id hf0 rfl,
      hb₁.rescale hf TangleB.isIncrDiffeo_id hf0 rfl, fun _ _ => rfl⟩
  have hend : ∀ (x' : ℝ) (s : Bool),
      (∃ i, R.arc i (if s = false then 0 else 1) = (x', 0, 0)) ↔
        ∃ i, T₂.arc i (if s = true then 0 else 1) = (x', 0, T₂.height) := by
    intro x' s
    obtain ⟨x, rfl⟩ := hf.surjective x'
    rw [← hm x s]
    refine exists_congr fun i => ?_
    rw [hRarc]
    constructor
    · intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (hf.strictMono.injective e1) e2
    · intro e
      rw [e]
  -- both are straightened at their ends
  obtain ⟨S₁, hRS₁, hs₁, hbS₁, he₁, hvt₁⟩ := exists_fixedEndIsotopic_hasStraightEnds hRv hRb
  obtain ⟨S₂, hTS₂, hs₂, hbS₂, he₂, hvt₂⟩ := exists_fixedEndIsotopic_hasStraightEnds hv₂ hb₂
  have hh : S₂.height = T₂.height := hTS₂.toTangleB.height_eq.symm
  have hw : S₁.width = S₂.width :=
    hRS₁.toTangleB.width_eq.symm.trans (hRw.trans (hfw.trans hTS₂.toTangleB.width_eq))
  have hends := TangleB.ends_iff_of_hasStraightEnds hs₁ hs₂ hvt₁ hvt₂
    (fun x => by
      simp only [fun i => (he₁ i).1, fun i => (he₂ i).2, hh]
      simpa using hend x false)
    (fun x => by
      simp only [fun i => (he₁ i).2, fun i => (he₂ i).1, hh]
      simpa using hend x true)
  obtain ⟨m, n, T, hT, hbT, hP⟩ := exists_isProduct hw hends hs₁ hs₂ hbS₁ hbS₂
  exact ⟨S₁, S₂, m, n, T, ⟨R, hR, hRS₁⟩, hTS₂, hP, ⟨hs₁, hbS₁⟩, ⟨hs₂, hbS₂⟩, hT, hbT⟩

/-- **The product of two framed tangles, up to isotopy.**  If the word of signs on the bottom
line of a framed tangle is the word on the top line of another, then the first is isotopic, and
the second isotopic with fixed ends, to framed tangles with straight ends that have a product;
the product has straight ends, and the three framings are `(0, -1, 0)` near the end points of
the arcs. -/
theorem exists_isotopic_isProduct {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    (h : T₁.botWord = T₂.topWord) :
    ∃ (S₁ : FramedTangleB a₁ c₁) (S₂ : FramedTangleB a₂ c₂) (m n : ℕ) (T : FramedTangleB m n),
      T₁.IsotopicB S₁ ∧ T₂.FixedEndIsotopic S₂ ∧ S₁.IsProduct S₂ T ∧
      (S₁.toTangleB.HasStraightEnds ∧ S₁.HasBlackboardEnds) ∧
      (S₂.toTangleB.HasStraightEnds ∧ S₂.HasBlackboardEnds) ∧
      T.toTangleB.HasStraightEnds ∧ T.HasBlackboardEnds := by
  obtain ⟨N₁, i₁, hv₁, hb₁⟩ := T₁.exists_fixedEndIsotopic_normal
  obtain ⟨N₂, i₂, hv₂, hb₂⟩ := T₂.exists_fixedEndIsotopic_normal
  have hN : N₁.botWord = N₂.topWord := by
    rw [← i₁.toTangleB.botWord_eq, ← i₂.toTangleB.topWord_eq]
    exact h
  obtain ⟨S₁, S₂, m, n, T, j₁, j₂, hP, hn₁, hn₂, hn⟩ :=
    exists_isotopic_isProduct_of_hasVerticalEnds hN hv₁ hb₁ hv₂ hb₂
  exact ⟨S₁, S₂, m, n, T, i₁.isotopic.trans j₁, i₂.trans j₂, hP, hn₁, hn₂, hn⟩

end FramedTangleB

namespace TangleB.FramedHom

/-- **Composites of classes of framed tangles exist.**  Two classes of framed tangles, the
second starting at the sign word at which the first ends, have a composite: some member of the
second put on top of some member of the first is a framed tangle. -/
theorem exists_isComp {u v w : List Bool} (f : FramedHom u v) (g : FramedHom v w) :
    ∃ h : FramedHom u w, f.IsComp g h := by
  obtain ⟨a₁, c₁, S, hS⟩ := f.exists_isClassOf
  obtain ⟨a₂, c₂, T, hT⟩ := g.exists_isClassOf
  have hSe : S.HasEnds u v := hS.1
  have hTe : T.HasEnds v w := hT.1
  obtain ⟨T', S', m, n, U, iT, iS, hP, -⟩ :=
    FramedTangleB.exists_isotopic_isProduct (hTe.1.trans hSe.2.symm)
  have hU : U.HasEnds u w :=
    ⟨hP.1.botWord_eq.trans (iS.toTangleB.botWord_eq.symm.trans hSe.1),
      hP.1.topWord_eq.trans (iT.freeEndIsotopic.topWord_eq.symm.trans hTe.2)⟩
  exact ⟨mk U hU, a₁, c₁, a₂, c₂, m, n, S', T', U,
    hS.of_freeEndIsotopic iS.isotopic.freeEndIsotopic,
    hT.of_freeEndIsotopic iT.freeEndIsotopic, isClassOf_mk U hU, hP⟩

end TangleB.FramedHom
