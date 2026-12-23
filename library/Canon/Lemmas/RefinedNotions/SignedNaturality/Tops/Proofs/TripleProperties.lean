/-
Properties of triples of families of circles that hold for all blocks.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.PairProperties

/-!
# Properties of triples of families of circles

A property of three families of circles is to hold for two of the triples of four joined families in
general position exactly when it holds for the two others.  If it holds for every family with
circles and a short step of them and with circles and a handleslide of them, then it holds for all
triples of joined families: two families for which it holds with every background family before them
have a property that moves keep.

## Main definitions

* `RefinedNotions.SignedNaturality.IsTripleProperty`: the properties.
* `RefinedNotions.SignedNaturality.HoldsBefore U a b`: it holds with every background family.

## Main results

* `RefinedNotions.SignedNaturality.IsTripleProperty.of_isBlock`: all triples of a block.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy
open scoped Manifold Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {E : PointedDiagram}

/-- A property of three families of circles on the surface of `E` that depends on the circles alone,
holds for two of the triples of four joined families exactly when it holds for the two others, holds
for circles and a short step of them, and holds for a handleslide up to isotopy. -/
structure IsTripleProperty (E : PointedDiagram) (U : (Fin E.d → Circle → E.Surface) →
    (Fin E.d → Circle → E.Surface) → (Fin E.d → Circle → E.Surface) → Prop) : Prop where
  /-- The property depends on the circles alone. -/
  of_range_eq {a b c a' b' c' : Fin E.d → Circle → E.Surface} : U a b c → IsDiagramFamily E a' →
    IsDiagramFamily E b' → IsDiagramFamily E c' → range (range ∘ a') = range (range ∘ a) →
    range (range ∘ b') = range (range ∘ b) → range (range ∘ c') = range (range ∘ c) → U a' b' c'
  /-- The four triples of four families. -/
  and_iff {c : Fin 4 → Fin E.d → Circle → E.Surface} (h : AreFamilies E c) : IsBlock h.multi →
    (U (c 0) (c 1) (c 2) ∧ U (c 0) (c 2) (c 3) ↔ U (c 1) (c 2) (c 3) ∧ U (c 0) (c 1) (c 3))
  /-- Circles and a short step of them. -/
  step {a c c' : Fin E.d → Circle → E.Surface} : IsWitnessedStep E a c c' → IsJoinedPair E a c →
    U a c c'
  /-- Circles and a handleslide of them. -/
  slide {v c c' : Fin E.d → Circle → E.Surface} : IsJoinedPair E v c → IsJoinedPair E v c' →
    IsSmoothHandleslide (range E.w) c c' → ∃ (b : Fin 4 → Fin E.d → Circle → E.Surface)
      (h : AreFamilies E b), IsBlock h.multi ∧ IsSmoothCircleIsotopy (range E.w) v (b 0) ∧
        IsSmoothCircleIsotopy (range E.w) c (b 1) ∧ IsSmoothCircleIsotopy (range E.w) c' (b 2) ∧
          U (b 0) (b 1) (b 2)

variable {U : (Fin E.d → Circle → E.Surface) → (Fin E.d → Circle → E.Surface) →
  (Fin E.d → Circle → E.Surface) → Prop}

/-- The property holds for the families `a` and `b` with every background family before them. -/
def HoldsBefore (U : (Fin E.d → Circle → E.Surface) → (Fin E.d → Circle → E.Surface) →
    (Fin E.d → Circle → E.Surface) → Prop) (a b : Fin E.d → Circle → E.Surface) : Prop :=
  ∀ᶠ t in backgrounds E a, U t a b

namespace IsTripleProperty

variable (hU : IsTripleProperty E U)
include hU

section Block

variable {n : ℕ} {c : Fin n → Fin E.d → Circle → E.Surface} (h : AreFamilies E c)
  (hB : IsBlock h.multi) {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
include h hB hij hjl hil

/-- The four triples of three families of a block and a background family. -/
theorem eventually_and_iff : ∀ᶠ t in backgrounds E (c i),
    (U t (c i) (c j) ∧ U t (c j) (c l) ↔ U (c i) (c j) (c l) ∧ U t (c i) (c l)) := by
  filter_upwards [h.eventually_isBlock_cons hB (hB.joined i)] with t ⟨h', hB'⟩
  have he := injective_vec₄ (Fin.succ_ne_zero i).symm ((Fin.succ_injective n).ne hij)
    (Fin.succ_ne_zero j).symm (Fin.succ_ne_zero l).symm ((Fin.succ_injective n).ne hil)
    ((Fin.succ_injective n).ne hjl)
  exact hU.and_iff (h'.comp he (by norm_num)) (hB'.face he (by norm_num))

/-- **Composition**: the third pair of a triple. -/
theorem holdsBefore_trans (h₁ : HoldsBefore U (c i) (c j)) (h₂ : HoldsBefore U (c j) (c l)) :
    U (c i) (c j) (c l) ∧ HoldsBefore U (c i) (c l) := by
  rw [HoldsBefore, ← backgrounds_eq (hB.joined i j)] at h₂
  have key := ((hU.eventually_and_iff h hB hij hjl hil).and (h₁.and h₂)).mono
    fun t ht => ht.1.1 ht.2
  have := neBot_backgrounds hB.k_eq (h.isDiagramFamily i)
  exact ⟨key.exists.choose_spec.1, key.mono fun _ ht => ht.2⟩

/-- **Division**: the first pair of a triple. -/
theorem holdsBefore_of_triple (h₁ : U (c i) (c j) (c l)) (h₂ : HoldsBefore U (c i) (c l)) :
    HoldsBefore U (c i) (c j) :=
  ((hU.eventually_and_iff h hB hij hjl hil).and h₂).mono fun _ ht => (ht.1.2 ⟨h₁, ht.2⟩).1

end Block

variable (hk : E.k = 1)
include hk

/-- Pairs with the same circles. -/
theorem holdsBefore_of_range_eq {a b a' b' : Fin E.d → Circle → E.Surface}
    (h : HoldsBefore U a b) (ha : IsDiagramFamily E a) (ha' : IsDiagramFamily E a')
    (hb' : IsDiagramFamily E b') (ea : range (range ∘ a') = range (range ∘ a))
    (eb : range (range ∘ b') = range (range ∘ b)) : HoldsBefore U a' b' := by
  rw [HoldsBefore, ← backgrounds_eq (systemsJoined_of_range_eq hk ha ha' ea)]
  filter_upwards [h, eventually_isBackground isClosed_empty (disjoint_empty _) finite_empty
    finite_empty fun _ h => absurd h (notMem_empty _)] with t h ht
  exact hU.of_range_eq h ht.isDiagramFamily ha' hb' rfl ea eb

omit hk in
/-- **A short step** has the property with every background family before it. -/
theorem holdsBefore_of_step {a c c' : Fin E.d → Circle → E.Surface} (s : IsWitnessedStep E a c c') :
    HoldsBefore U c c' := by
  obtain ⟨Q, G, r, hr, hr1, -, -, hG, h0, h1, -⟩ := s.exists_bands
  exact (eventually_isWitnessedStep s.left s.right ⟨hG.isBand, hG.eq_of_apply_eq,
    fun i p hp hp' => hG.notMem i p hp (.inl hp')⟩ h0 hr hr1 h1).mono fun t ht => hU.step ht.1 ht.2

/-- **Moves keep** the pairs that have the property with every background family before them. -/
theorem isMoveProperty : IsMoveProperty E (HoldsBefore U) where
  of_range_eq p p' ea ec h := hU.holdsBefore_of_range_eq hk h p.lower p'.lower p'.upper ea ec
  upper {a c c'} s p h := by
    obtain ⟨hF, hB⟩ := s.exists_isBlock hk p.joined
    exact (hU.holdsBefore_trans hF hB (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
      h (hU.holdsBefore_of_step s)).2
  lower {a c c'} s p h := by
    obtain ⟨hF, hB⟩ := s.symm.exists_isBlock hk (p.joined.symm.trans (s.joined hk))
    exact (hU.holdsBefore_trans hF hB (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide)
      (hU.holdsBefore_of_step s.symm) h).2
  translate {a} ha := by
    obtain ⟨G, hG, h0⟩ := exists_bands ha
    have hb : IsDiagramFamily E (bandCurve G 0) := isDiagramFamily_bandCurve hG (by simp) ha h0
    have hb' : IsDiagramFamily E (bandCurve G (1 / 2, 0)) :=
      isDiagramFamily_bandCurve hG (by norm_num) ha h0
    have hs := eventually_isWitnessedStep hb hb' hG hG.range_bandCurve_zero (r := 1 / 2)
      (by norm_num) (by norm_num) fun i =>
        (hG.range_bandCurve _ i).trans (congrArg range (by simp [wave]))
    have := neBot_backgrounds hk hb
    obtain ⟨t, s, p⟩ := hs.exists
    obtain ⟨hF, hB⟩ := s.exists_isBlock hk p.joined
    have i₀ : IsSmoothCircleIsotopy (range E.w) (bandCurve G 0) a :=
      ((isDiagramFamily_iff_isSystem hk).1 hb).isSmoothCircleIsotopy
        (congrArg range (funext fun i => (h0 i).symm))
    exact ⟨_, _, isJoinedPair_of_isBlock hF hB (i := 1) (j := 2) (by decide), i₀,
      MOV.isSmoothCircleIsotopy_trans (hG.isSmoothCircleIsotopy_bandCurve (by norm_num) (by simp))
        i₀, hU.holdsBefore_of_step s⟩
  slide {v c c'} p p' hs := by
    obtain ⟨b, hF, hB, i₀, i₁, i₂, hb⟩ := hU.slide p' p (MOV.isSmoothHandleslide_symm hs)
    have q := fun {i j : Fin 4} (hij : i ≠ j) => isJoinedPair_of_isBlock hF hB hij
    exact ⟨b 0, b 2, b 1, q (by decide), q (by decide), i₀, i₂, i₁, hU.holdsBefore_of_triple hF hB
      (by decide) (by decide) (by decide) hb⟩

omit hk in
/-- **All triples of a block** have the property. -/
theorem of_isBlock {n : ℕ} {c : Fin n → Fin E.d → Circle → E.Surface} (h : AreFamilies E c)
    (hB : IsBlock h.multi) {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    U (c i) (c j) (c l) := by
  have key := fun {i j : Fin n} (hij : i ≠ j) =>
    (hU.isMoveProperty hB.k_eq).of_isJoinedPair hB.k_eq (isJoinedPair_of_isBlock h hB hij)
  exact (hU.holdsBefore_trans h hB hij hjl hil (key hij) (key hjl)).1

end IsTripleProperty

end RefinedNotions.SignedNaturality
