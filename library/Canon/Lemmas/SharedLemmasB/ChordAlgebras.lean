/-
The algebras of chord diagrams, from linear chord diagrams and from Gauss codes.
-/
import Canon.ChordDiagram.Algebra
import Canon.Lemmas.SharedLemmasB.ChordCodes
import Canon.Lemmas.ChordDiagram.Deframing

/-!
# Two presentations of the algebras of chord diagrams

The chord diagrams on a circle modulo the four-term relations form an algebra, and so do the
unframed chord diagrams, modulo the four-term relations and the diagrams with an isolated chord.
The library presents the two algebras by linear chord diagrams, with concatenation as product, and
by Gauss codes, with the connected sum as product. Here the presentations are compared: closing
the line gives isomorphisms of algebras.

## Main results

* `SharedLemmasB.ChordCodes.exists_algEquiv_space`: the algebras modulo the four-term relations.
* `SharedLemmasB.ChordCodes.exists_algEquiv_reducedSpace`: the algebras of unframed chord diagrams.
-/

noncomputable section

namespace SharedLemmasB.ChordCodes

open LinearChordDiagram
open ChordDiagram (OnCircles Space ReducedSpace sumWords)

variable {D E : LinearChordDiagram}

/-- The Gauss code of a connected sum reads the concatenation of the linear chord diagrams. -/
theorem Reads.concat {u w : Fin 1 → List ℕ} (hu : Reads u D) (hw : Reads w E) :
    Reads (sumWords 0 u w) (D.concat E) := by
  have h0 : sumWords 0 u w 0 = (u 0).map (fun a => 2 * a + 1) ++ (w 0).map fun a => 2 * a := by
    rw [sumWords, ChordDiagram.spliceWords, ChordDiagram.prependAt_self]
  have hd : (D.concat E).degree = D.degree + E.degree := rfl
  have hl : ((u 0).map fun a => 2 * a + 1).length = 2 * D.degree := by rw [List.length_map, hu.1]
  have e₁ : ∀ i < 2 * D.degree, ∃ h : i < (u 0).length,
      (sumWords 0 u w 0)[i]? = some (2 * (u 0)[i] + 1) := fun i hi =>
    ⟨hu.1 ▸ hi, by rw [h0, List.getElem?_append_left (by omega)]; simp [hu.1, hi]⟩
  have e₂ : ∀ i, 2 * D.degree ≤ i → i < 2 * (D.concat E).degree →
      ∃ h : i - 2 * D.degree < (w 0).length,
        (sumWords 0 u w 0)[i]? = some (2 * (w 0)[i - 2 * D.degree]) := fun i hi hi' =>
    ⟨by rw [hw.1]; omega, by
      rw [h0, List.getElem?_append_right (by omega), hl]
      simp [hw.1, show i - 2 * D.degree < 2 * E.degree by omega]⟩
  refine ⟨by rw [h0, List.length_append, hl, List.length_map, hw.1]; omega, fun i hi j hj => ?_⟩
  have hp : (D.concat E).pair i =
      if i < 2 * D.degree then D.pair i else E.pair (i - 2 * D.degree) + 2 * D.degree := rfl
  rw [hp]
  rcases lt_or_ge i (2 * D.degree) with h | h <;> rcases lt_or_ge j (2 * D.degree) with h' | h'
  · obtain ⟨k, e⟩ := e₁ i h
    obtain ⟨k', e'⟩ := e₁ j h'
    have := hu.2 i h j h'
    rw [List.getElem?_eq_getElem k, List.getElem?_eq_getElem k', Option.some.injEq] at this
    rw [e, e', if_pos h, ← this, Option.some.injEq]
    omega
  · obtain ⟨k, e⟩ := e₁ i h
    obtain ⟨k', e'⟩ := e₂ j h' hj
    have := D.pair_lt_numFeet h
    rw [e, e', if_pos h, Option.some.injEq]
    omega
  · obtain ⟨k, e⟩ := e₂ i h hi
    obtain ⟨k', e'⟩ := e₁ j h'
    rw [e, e', if_neg (not_lt.2 h), Option.some.injEq]
    omega
  · obtain ⟨k, e⟩ := e₂ i h hi
    obtain ⟨k', e'⟩ := e₂ j h' hj
    have := hw.2 (i - 2 * D.degree) (by omega) (j - 2 * D.degree) (by omega)
    rw [List.getElem?_eq_getElem k, List.getElem?_eq_getElem k', Option.some.injEq] at this
    rw [e, e', if_neg (not_lt.2 h), Option.some.injEq]
    omega

variable (R : Type*) [CommRing R]

/-- The class of the linear chord diagram without chords is the unit. -/
theorem circleClass_empty : LinearChordDiagram.empty.circleClass R = 1 := by
  have h : Reads (fun _ => []) LinearChordDiagram.empty :=
    ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rw [h.circleClass_eq R, Space.ofWords_of_isCode R ChordDiagram.isCode_empty]
  rfl

/-- The class of a concatenation is the product of the classes. -/
theorem circleClass_concat (D E : LinearChordDiagram) :
    (D.concat E).circleClass R = D.circleClass R * E.circleClass R := by
  have hD := reads_namedWord D.isNaming_min
  have hE := reads_namedWord E.isNaming_min
  have cD := isCode_namedWord D.isNaming_min
  have cE := isCode_namedWord E.isNaming_min
  rw [(hD.concat hE).circleClass_eq R, hD.circleClass_eq R, hE.circleClass_eq R,
    Space.ofWords_of_isCode R cD, Space.ofWords_of_isCode R cE, Space.mul_eq_connectedSum,
    Space.connectedSum_of_mk]

/-- The homomorphism from the algebra of chord diagrams of linear diagrams to that of Gauss codes:
a linear chord diagram is closed up. -/
def toSpace : ChordDiagramAlgebra R →ₐ[R] Space R 1 :=
  RingQuot.liftAlgHom R ⟨liftMul R (circleClass R) (circleClass_empty R) (circleClass_concat R),
    fun _ _ h => h.map_eq _
      (fun _ _ _ _ h => by simpa only [liftMul_of] using circleClass_isFourTerm R h)
      fun _ _ h => by simpa only [liftMul_of] using circleClass_eq_of_isCutShift R h⟩

/-- The homomorphism sends the class of a linear chord diagram to the class of its closure. -/
theorem toSpace_mk (D : LinearChordDiagram) :
    toSpace R (RingQuot.mkAlgHom R (circleRel R) (.of R _ D)) = D.circleClass R := by
  rw [toSpace, RingQuot.liftAlgHom_mkAlgHom_apply, liftMul_of]

/-- Linear maps on a quotient of the algebra of linear chord diagrams that agree on the diagrams are
equal. -/
theorem ringQuot_hom_ext {r : MonoidAlgebra R LinearChordDiagram →
      MonoidAlgebra R LinearChordDiagram → Prop} {A : Type*} [AddCommGroup A] [Module R A]
    {φ ψ : RingQuot r →ₗ[R] A} (h : ∀ D : LinearChordDiagram,
      φ (RingQuot.mkAlgHom R r (.of R _ D)) = ψ (RingQuot.mkAlgHom R r (.of R _ D))) : φ = ψ := by
  have : φ ∘ₗ (RingQuot.mkAlgHom R r).toLinearMap = ψ ∘ₗ (RingQuot.mkAlgHom R r).toLinearMap :=
    MonoidAlgebra.lhom_ext' fun D => LinearMap.ext_ring (h D)
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R r x
  exact LinearMap.congr_fun this y

/-- A linear chord diagram with an isolated chord is zero among the unframed chord diagrams. -/
theorem toReduced_circleClass_eq_zero (h : D.HasIsolatedChord) :
    Space.toReduced R 1 (D.circleClass R) = 0 := by
  classical
  obtain ⟨i, hi, hk⟩ := h
  set p := D.pair i with hp
  have hpN : p < 2 * D.degree := by
    by_contra hpN
    have := (D.pair_eq_self p).2 (not_lt.1 hpN)
    rw [hp, D.pair_pair] at this
    omega
  have hD := reads_namedWord D.isNaming_min
  set w := D.namedWord fun j => min j (D.pair j)
  have hl := hD.1
  obtain ⟨a, ha⟩ : ∃ a, (w 0)[i]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have ha' : (w 0)[p]? = some a := ((hD.2 i (by omega) p hpN).2 (Or.inr rfl)).symm.trans ha
  set s := ((w 0).drop (i + 1)).take (p - i - 1) with hs
  have hsl : s.length = p - i - 1 := by
    rw [hs, List.length_take, List.length_drop, hl]
    omega
  have hget : ∀ x < s.length, s[x]? = (w 0)[i + 1 + x]? := fun x hx => by
    rw [hs, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  have hw : w 0 = (w 0).take i ++ (a :: (s ++ a :: (w 0).drop (p + 1))) := by
    have e : ∀ q, (w 0)[q]? = some a → (w 0).drop q = a :: (w 0).drop (q + 1) := fun q hq => by
      obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 hq
      rw [← e, List.drop_eq_getElem_cons h]
    conv_lhs => rw [← List.take_append_drop i (w 0), e i ha,
      ← List.take_append_drop (p - i - 1) ((w 0).drop (i + 1)), List.drop_drop,
      show i + 1 + (p - i - 1) = p by omega, e p ha']
  rw [hD.circleClass_eq R, Space.toReduced_ofWords]
  refine ReducedSpace.ofWords_eq_zero R (c := 0) (a := a) (s := s)
    (v := (w 0).drop (p + 1) ++ (w 0).take i) ?_ fun x hx => ?_
  · conv_lhs => rw [hw]
    simpa using List.isRotated_append (l := (w 0).take i)
      (l' := a :: (s ++ a :: (w 0).drop (p + 1)))
  · obtain ⟨k, hks, rfl⟩ := List.getElem_of_mem hx
    have hq := hk (i + 1 + k) (by omega) (by omega)
    rw [← ChordDiagram.card_filter_getElem_eq_count, Finset.card_eq_two]
    refine ⟨⟨k, hks⟩, ⟨D.pair (i + 1 + k) - (i + 1), by omega⟩, fun e => ?_, ?_⟩
    · have := D.pair_ne_of_lt (i := i + 1 + k) (by omega)
      rw [Fin.mk.injEq] at e
      omega
    · ext y
      have := hD.2 (i + 1 + k) (by omega) (i + 1 + y) (by omega)
      rw [← hget k hks, ← hget y y.2, List.getElem?_eq_getElem hks,
        List.getElem?_eq_getElem y.2, Option.some.injEq] at this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      refine eq_comm.trans (this.trans ?_)
      omega

/-- The homomorphism from the algebra of unframed chord diagrams of linear diagrams to that of Gauss
codes: a linear chord diagram is closed up. -/
def toReducedSpace : ReducedChordDiagramAlgebra R →ₐ[R] ReducedSpace R 1 :=
  RingQuot.liftAlgHom R ⟨liftMul R (fun D => Space.toReduced R 1 (D.circleClass R))
      (by rw [circleClass_empty, Space.toReduced_one])
      (fun D E => by rw [circleClass_concat, Space.toReduced_mul]),
    fun _ _ h => h.map_eq _
      (fun _ _ _ _ h => by
        simpa only [liftMul_of, map_add] using
          congrArg (Space.toReduced R 1) (circleClass_isFourTerm R h))
      (fun _ _ h => by
        simpa only [liftMul_of] using
          congrArg (Space.toReduced R 1) (circleClass_eq_of_isCutShift R h))
      fun _ h => by simpa only [liftMul_of] using toReduced_circleClass_eq_zero R h⟩

/-- The homomorphism sends the class of a linear chord diagram to the class of its closure. -/
theorem toReducedSpace_mk (D : LinearChordDiagram) :
    toReducedSpace R (RingQuot.mkAlgHom R (reducedRel R) (.of R _ D)) =
      Space.toReduced R 1 (D.circleClass R) := by
  rw [toReducedSpace, RingQuot.liftAlgHom_mkAlgHom_apply, liftMul_of]

/-- A homomorphism from a quotient of the algebra of linear chord diagrams that closes the diagrams
up is bijective if it has a linear map back on the classes of the diagrams on a circle. -/
theorem bijective_of_reads {r : MonoidAlgebra R LinearChordDiagram →
      MonoidAlgebra R LinearChordDiagram → Prop} {A : Type*} [Semiring A] [Algebra R A]
    (f : RingQuot r →ₐ[R] A) (g : A →ₗ[R] RingQuot r) (cls : OnCircles 1 → A)
    (hA : ∀ φ : A →ₗ[R] A, (∀ C, φ (cls C) = cls C) → φ = LinearMap.id)
    (hf : ∀ (D : LinearChordDiagram) (w : Fin 1 → List ℕ) (hw : ChordDiagram.IsCode w), Reads w D →
      f (RingQuot.mkAlgHom R r (.of R _ D)) = cls (.mk w hw))
    (hg : ∀ (C : OnCircles 1) (D : LinearChordDiagram), ofCode C = ChordDiagram.mk D →
      g (cls C) = RingQuot.mkAlgHom R r (.of R _ D)) : Function.Bijective f := by
  have h₁ : g ∘ₗ f.toLinearMap = LinearMap.id := ringQuot_hom_ext R fun D => by
    have hw := reads_namedWord D.isNaming_min
    have hc := isCode_namedWord D.isNaming_min
    exact (congrArg g (hf D _ hc hw)).trans (hg _ D (ofCode_mk hw hc))
  have h₂ : f.toLinearMap ∘ₗ g = LinearMap.id := hA _ fun C => by
    obtain ⟨w, hw, rfl⟩ := C.exists_mk
    obtain ⟨D, hD⟩ := exists_reads hw
    exact (congrArg f (hg _ D (ofCode_mk hD hw))).trans (hf D w hw hD)
  exact ⟨Function.LeftInverse.injective (g := g) fun x => LinearMap.congr_fun h₁ x,
    Function.RightInverse.surjective (g := g) fun x => LinearMap.congr_fun h₂ x⟩

/-- **The algebra of chord diagrams.** Closing linear chord diagrams up is an isomorphism from the
linear chord diagrams modulo the four-term relations and the choice of the cut to the Gauss codes
modulo the four-term relations. The class of a linear chord diagram goes to the class of every
Gauss code that reads it. -/
theorem exists_algEquiv_space : ∃ e : ChordDiagramAlgebra R ≃ₐ[R] Space R 1,
    ∀ (D : LinearChordDiagram) (w : Fin 1 → List ℕ) (hw : ChordDiagram.IsCode w), Reads w D →
      e (RingQuot.mkAlgHom R (circleRel R) (.of R _ D)) = Space.of R (OnCircles.mk w hw) := by
  obtain ⟨g, hg⟩ := exists_linearMap_space (R := R)
    (Quot.lift (fun D => RingQuot.mkAlgHom R (circleRel R) (.of R _ D)) fun _ _ h =>
      RingQuot.mkAlgHom_rel R (circleRel.rotate h))
    fun _ _ _ _ h => (map_add _ _ _).symm.trans
      ((RingQuot.mkAlgHom_rel R (circleRel.fourTerm h)).trans (map_add _ _ _))
  have key : ∀ (D : LinearChordDiagram) (w : Fin 1 → List ℕ) (hw : ChordDiagram.IsCode w),
      Reads w D → toSpace R (RingQuot.mkAlgHom R (circleRel R) (.of R _ D)) =
        Space.of R (OnCircles.mk w hw) := fun D w hw h => by
    rw [toSpace_mk, h.circleClass_eq R, Space.ofWords_of_isCode R hw]
  exact ⟨AlgEquiv.ofBijective (toSpace R) (bijective_of_reads R (toSpace R) g (Space.of R)
    (fun _ h => Space.hom_ext h) key fun C D h => by rw [hg, h]; rfl), key⟩

/-- **The algebra of unframed chord diagrams.** Closing linear chord diagrams up is an isomorphism
from the reduced algebra of linear chord diagrams to the space of unframed chord diagrams on a
circle with the connected sum. The class of a linear chord diagram goes to the class of every Gauss
code that reads it. -/
theorem exists_algEquiv_reducedSpace : ∃ e : ReducedChordDiagramAlgebra R ≃ₐ[R] ReducedSpace R 1,
    ∀ (D : LinearChordDiagram) (w : Fin 1 → List ℕ) (hw : ChordDiagram.IsCode w), Reads w D →
      e (RingQuot.mkAlgHom R (reducedRel R) (.of R _ D)) =
        ReducedSpace.of R (OnCircles.mk w hw) := by
  obtain ⟨g, hg⟩ := exists_linearMap_reducedSpace (R := R)
    (Quot.lift (fun D => RingQuot.mkAlgHom R (reducedRel R) (.of R _ D)) fun _ _ h =>
      RingQuot.mkAlgHom_rel R (reducedRel.rotate h))
    (fun _ _ _ _ h => (map_add _ _ _).symm.trans
      ((RingQuot.mkAlgHom_rel R (reducedRel.fourTerm h)).trans (map_add _ _ _)))
    fun _ h => (RingQuot.mkAlgHom_rel R (reducedRel.isolated h)).trans (map_zero _)
  have key : ∀ (D : LinearChordDiagram) (w : Fin 1 → List ℕ) (hw : ChordDiagram.IsCode w),
      Reads w D → toReducedSpace R (RingQuot.mkAlgHom R (reducedRel R) (.of R _ D)) =
        ReducedSpace.of R (OnCircles.mk w hw) := fun D w hw h => by
    rw [toReducedSpace_mk, h.circleClass_eq R, Space.ofWords_of_isCode R hw, Space.toReduced_of]
  exact ⟨AlgEquiv.ofBijective (toReducedSpace R) (bijective_of_reads R (toReducedSpace R) g
    (ReducedSpace.of R) (fun _ h => ReducedSpace.hom_ext h) key fun C D h => by rw [hg, h]; rfl),
    key⟩

end SharedLemmasB.ChordCodes

end
