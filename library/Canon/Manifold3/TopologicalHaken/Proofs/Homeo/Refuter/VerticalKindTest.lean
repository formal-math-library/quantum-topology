/-
The test of the vertical vertices of a code.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.AllMirrors
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.CodePresentation
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.CodeTest
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Moves
import Canon.Lemmas.LowDimensionalTopology.Fibred.OddElements
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeWitness
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CrossBundle
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallKindTest
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalModel

/-!
# The test of vertical vertices

A certificate gives a valid vertical code with an isomorphism of its presentation with that of
the vertex.  The words of each end of the model go to conjugates of the words of that end, those
of the reflections at mirrors to conjugates of the listed mirrors, the fibre to the listed fibre
or its inverse, with the listed coordinates at the ends.  The parities are those of the
reflections, the glued tori are those without mirrors and all pairs along chains are glued.  So a
passing vertex is a tested vertex.

## Main definitions

* `LowDimensionalTopology.Refuter.VerticalCert`, `LowDimensionalTopology.Refuter.verticalKindTest`,
  `LowDimensionalTopology.Refuter.verticalKind`.

## Main results

* `LowDimensionalTopology.Refuter.exists_of_verticalKindTest`: the model of a passing vertex.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.SeifertBordered
open NormalSurfaces.Conjugacy (GenWord)
open FreeGroup (invRev)

noncomputable section

-- The types of codes and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- A code, the images of an isomorphism of presentations, conjugators with derivations at the
ends and at the mirrors, and derivations for the fibre and its coordinates. -/
abbrev VerticalCert : Type :=
  (VerticalCode × IsoCert) × (List (GenWord × List Derivation) × List (GenWord × Derivation)) ×
    (Derivation × List Derivation)

/-- The words of the model end at a position of a circle. -/
def modelEndWords (C : VerticalCode) (j i : ℕ) : EndWords :=
  bif (C.circle j).isLeft then (false, C.circleWord j, [(0, true)], [])
  else (true, [(0, true)], C.reflWord j i, C.reflWord j (i + 1))

/-- A number is in a list. -/
def listedTest (l : List ℕ) (k : ℕ) : Bool := decide (l.idxOf k < l.length)

/-- The numbers of the ends and mirrors of the code are those at the vertex. -/
def numbersTest (c : PieceCode) (v : ℕ) (C : VerticalCode) : Bool :=
  (C.allEnds.all fun k =>
      decide (c.1.endNumber (v, 0) ≤ k) && decide (k < c.1.endNumber (v, 0) + c.1.numEnds v)) &&
    ((List.range (c.1.numEnds v)).all fun i => listedTest C.allEnds (c.1.endNumber (v, i))) &&
    (C.allMirrors.all fun k =>
      decide (c.mirrorOffset v ≤ k) && decide (k < c.mirrorOffset v + (c.kind v).1.length)) &&
    (List.range (c.kind v).1.length).all fun i => listedTest C.allMirrors (c.mirrorOffset v + i)

/-- The parities are those of the reflections. -/
def bitsTest (c : PieceCode) (v : ℕ) (C : VerticalCode) (f : List GenWord) : Bool :=
  (List.range C.presentation.1).all fun k =>
    decide (vertexBit c v (f.getD k []) = decide (C.genNum ≤ k))

/-- The ends at a position of a circle. -/
def endAtTest (c : PieceCode) (v : ℕ) (C : VerticalCode) (f : List GenWord)
    (es : List (GenWord × List Derivation)) (j i : ℕ) : Bool :=
  decide ((c.1.endWords (v, C.endNum j i - c.1.endNumber (v, 0))).1 = (modelEndWords C j i).1) &&
    conjImagesTest (c.1.toGraphCode.vertex v) ((modelEndWords C j i).gens.map (substitute f))
      (c.1.endWords (v, C.endNum j i - c.1.endNumber (v, 0))).gens
      (es.getD (C.endNum j i - c.1.endNumber (v, 0)) ([], []))

/-- The ends, the mirror and the gluing of a circle: the pairs along a chain are glued. -/
def circleTest (c : PieceCode) (v : ℕ) (C : VerticalCode) (f : List GenWord)
    (es : List (GenWord × List Derivation)) (ms : List (GenWord × Derivation)) (j : ℕ) : Bool :=
  ((List.range (circleEnds (C.circle j)).length).all fun i => endAtTest c v C f es j i) &&
    (bif (C.circle j).isLeft then
      decide (listedTest c.1.gluedEnds (C.endNum j 0) = !(circleMirror (C.circle j)).isSome)
    else (List.range (circleEnds (C.circle j)).length).all fun i =>
      listedTest c.1.gluedEnds (C.endNum j i)) &&
    bif (circleMirror (C.circle j)).isSome then
      conjTest (c.1.toGraphCode.vertex v) (substitute f [(C.mirrorLetter (j, 0), true)])
        ((c.kind v).1.getD ((circleMirror (C.circle j)).getD 0 - c.mirrorOffset v) [])
        (ms.getD j ([], []))
    else true

/-- The fibre is the listed one and has the listed coordinates. -/
def fibreTest (c : PieceCode) (v : ℕ) (f : List GenWord) (d : Derivation)
    (ds : List Derivation) : Bool :=
  (c.kind v).2.1.isSome &&
    (isTrivialWord (c.1.toGraphCode.vertex v)
        (substitute f [(0, true)] ++ invRev ((c.kind v).2.1.getD ([], [])).1) d ||
      isTrivialWord (c.1.toGraphCode.vertex v)
        (substitute f [(0, true)] ++ ((c.kind v).2.1.getD ([], [])).1) d) &&
    (List.range (c.1.numEnds v)).all fun i =>
      isTrivialWord (c.1.toGraphCode.vertex v)
        (Exact.coordWord (c.1.endWords (v, i)) (c.fibreCoord (v, i)) ++
          invRev ((c.kind v).2.1.getD ([], [])).1) (ds.getD i [])

/-- **The test of a vertical vertex.** -/
def verticalKindTest (c : PieceCode) (v : ℕ) (κ : VerticalCert) : Bool :=
  !c.isSmall v && κ.1.1.validTest &&
    isoTest κ.1.1.presentation (c.1.toGraphCode.vertex v) κ.1.2 &&
    numbersTest c v κ.1.1 && bitsTest c v κ.1.1 κ.1.2.1.1.1 &&
    ((List.range κ.1.1.numCircles).all
      fun j => circleTest c v κ.1.1 κ.1.2.1.1.1 κ.2.1.1 κ.2.1.2 j) &&
    fibreTest c v κ.1.2.1.1.1 κ.2.2.1 κ.2.2.2

/-- The test of listed membership is right. -/
theorem listedTest_iff {l : List ℕ} {k : ℕ} : listedTest l k = true ↔ k ∈ l := by
  simp [listedTest, List.idxOf_lt_length_iff]

variable {c : PieceCode}

/-- The model of a passing vertex: a valid code, an isomorphism with the parity of the vertex and
the fibre, and for each position the marks of the words. -/
theorem exists_of_verticalKindTest
    {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    (hχ : IsCodeParity c χ) {v : Fin c.1.toGraphCode.numVertices} {κ : VerticalCert}
    (h : verticalKindTest c v κ = true) :
    c.isSmall v = false ∧ κ.1.1.IsValid ∧
      ∃ e : κ.1.1.Group ≃* listedGroup (c.1.toGraphCode.vertex v),
        (∀ x, χ (c.1.toGraphCode.incl v (e x)) = MirrorGroup.parity _ x) ∧
        (∃ f, (c.kind v).2.1 = some f ∧
          (listedVal (c.1.toGraphCode.vertex v) f.1 = e (vIncl fibre) ∨
            listedVal (c.1.toGraphCode.vertex v) f.1 = (e (vIncl fibre))⁻¹) ∧
          ∀ i < c.1.numEnds v, listedVal (c.1.toGraphCode.vertex v)
              (Exact.coordWord (c.1.endWords ((v : ℕ), i)) (c.fibreCoord ((v : ℕ), i))) =
            listedVal (c.1.toGraphCode.vertex v) f.1) ∧
        (∀ (j : Fin κ.1.1.numCircles) (i : ℕ), i < (circleEnds (κ.1.1.circle j)).length →
          ∃ mk, MarkedCode.IsMarkOf _
              (c.1.endWords ((v : ℕ), κ.1.1.endNum j i - c.1.endNumber ((v : ℕ), 0))) mk ∧
            mk.Injective ∧
            (¬ Chained κ.1.1.full κ.1.1.len j →
              ∃ m, mk = .inl m ∧ IsConjMark m (verticalTorusEnd j) e) ∧
            ∀ i' : Fin (κ.1.1.len j), (i' : ℕ) = i → κ.1.1.full j = false →
              ∃ m, mk = .inr m ∧ IsConjMark m (verticalAnnulusEnd i'.pos (i' : ℕ)) e) ∧
        (∀ (j : Fin κ.1.1.numCircles) (k : ℕ), circleMirror (κ.1.1.circle j) = some k →
          ∀ i : Fin (κ.1.1.len j), IsConj (e (vMirror ⟨j, i⟩))
            (listedVal _ ((c.kind v).1.getD (k - c.mirrorOffset v) []))) ∧
        (∀ j : Fin κ.1.1.numCircles, (κ.1.1.circle j).isLeft = true →
          (κ.1.1.endNum j 0 ∈ c.1.gluedEnds ↔ circleMirror (κ.1.1.circle j) = none)) := by
  obtain ⟨⟨C, cert⟩, ⟨es, ms⟩, ⟨d, ds⟩⟩ := κ
  simp only [verticalKindTest, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hs, hvalid⟩, hiso⟩, -⟩, hbits⟩, hcirc⟩, hfib⟩ := h
  have hv := VerticalCode.validTest_iff.1 hvalid
  obtain ⟨E, hEf, hEc, hEm, hEa⟩ := C.exists_presentation_iso
  obtain ⟨e₁, he₁⟩ := exists_mulEquiv_of_isoTest hiso
  set e := E.trans e₁ with he
  have hval : ∀ {x : C.Group} {w : GenWord}, E x = listedVal _ w →
      e x = listedVal _ (substitute cert.1.1.1 w) := fun hx => by
    rw [he, MulEquiv.trans_apply, hx, he₁]
  dsimp only
  refine ⟨hs, hv, e, ?_, ?_, fun j i hi => ?_, fun j k hk i => ?_, fun j hj => ?_⟩
  · -- the parity
    simp only [bitsTest, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hbits
    have hgen : ∀ k < C.presentation.1, χ (c.1.toGraphCode.incl v (e₁ (Sol.gen _ k))) =
        MirrorGroup.parity _ (E.symm (Sol.gen C.presentation k)) := fun k hk => by
      rw [Sol.gen, he₁, listedVal_substitute_single, parity_listedVal hχ, hbits k hk]
      obtain ⟨a, rfl⟩ := VerticalCode.exists_letter_eq hk
      rcases a with a | p
      · have hlt := VerticalCode.letter_inl_lt (c := C) a
        rw [decide_eq_false (by omega)]
        rw [← hEa a, MulEquiv.symm_apply_apply, MirrorGroup.parity_incl]
        rfl
      · rw [decide_eq_true (show C.genNum ≤ VerticalCode.letter (c := C) (Sum.inr p) from
            Nat.le_add_right _ _),
          show E.symm (listedVal _ [(VerticalCode.letter (c := C) (Sum.inr p), true)]) =
            vMirror p from E.symm_apply_eq.2 (hEm p).symm, MirrorGroup.parity_mirror]
        rfl
    intro x
    have hall : (χ.comp (c.1.toGraphCode.incl v)).comp e₁.toMonoidHom =
        (MirrorGroup.parity _).comp E.symm.toMonoidHom := Sol.hom_ext_gen hgen
    simpa [he] using DFunLike.congr_fun hall (E x)
  · -- the fibre
    simp only [fibreTest, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
      Option.isSome_iff_exists] at hfib
    obtain ⟨⟨⟨f, hf⟩, hor⟩, hcoord⟩ := hfib
    rw [hf, Option.getD_some] at hor hcoord
    refine ⟨f, hf, ?_, fun i hi => ?_⟩
    · rcases hor with h | h <;> have h1 := eq_one_of_isTrivialWord h <;>
        rw [listedVal_append, ← hval hEf] at h1
      · rw [listedVal_invRev, mul_inv_eq_one] at h1
        exact Or.inl h1.symm
      · exact Or.inr (eq_inv_of_mul_eq_one_right h1)
    · have h1 := eq_one_of_isTrivialWord (hcoord i hi)
      rwa [listedVal_append, listedVal_invRev, mul_inv_eq_one] at h1
  · -- an end
    have h1 := hcirc j j.isLt
    simp only [circleTest, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h1
    have h2 := h1.1.1 i hi
    simp only [endAtTest, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨hkind, hconj⟩ := h2
    set w := c.1.endWords ((v : ℕ), C.endNum j i - c.1.endNumber ((v : ℕ), 0))
    set q := es.getD (C.endNum j i - c.1.endNumber ((v : ℕ), 0)) ([], [])
    have hgen := fun n => listedVal_of_conjImagesTest hconj (i := n)
    rcases hc : C.circle j with ⟨a, o⟩ | l
    · have hM : modelEndWords C j i = (false, C.circleWord j, [(0, true)], []) := by
        simp [modelEndWords, hc]
      rw [hM] at hkind hgen
      have h0 := hgen 0 (by simp [EndWords.gens])
      have h1 := hgen 1 (by simp [EndWords.gens])
      simp only [EndWords.gens, hkind, cond_false, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ, ← hval (hEc j), ← hval hEf] at h0 h1
      have hnc : ¬ Chained C.full C.len j := VerticalCode.not_chained_inl hc
      let m : TorusEnd →* listedGroup (c.1.toGraphCode.vertex v) :=
        (MulAut.conj (listedVal _ q.1)).toMonoidHom.comp (e.toMonoidHom.comp (verticalTorusEnd j))
      refine ⟨.inl m, ⟨hkind, ?_, ?_⟩, (MulAut.conj _).injective.comp (e.injective.comp
        (injective_verticalTorusEnd fun p q hpq => hv.shape.periph_fibre_indep hnc hpq)),
        fun _ => ⟨m, rfl, _, fun y => rfl⟩, fun i' _ hf => absurd ⟨hf, i'.pos⟩ hnc⟩
      · rw [h0]
        simp [m, verticalTorusEnd, periphHom, torusGen]
      · rw [h1]
        simp [m, verticalTorusEnd, periphHom, torusGen]
    · have hch : Chained C.full C.len j := VerticalCode.chained_inr hv hc
      have hlen : C.len j = l.length := by simp [VerticalCode.len, hc, circleLen]
      have hil : i < C.len j := by rw [hlen]; simpa [hc, circleEnds] using hi
      have hM : modelEndWords C j i =
          (true, [(0, true)], C.reflWord j i, C.reflWord j (i + 1)) := by
        simp [modelEndWords, hc]
      rw [hM] at hkind hgen
      have h0 := hgen 0 (by simp [EndWords.gens])
      have h1 := hgen 1 (by simp [EndWords.gens])
      have h2 := hgen 2 (by simp [EndWords.gens])
      simp only [EndWords.gens, hkind, cond_true, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ, ← hval hEf,
        ← hval (VerticalCode.reflWord_spec hEc hEm hch.2 (i := i) (by omega)),
        ← hval (VerticalCode.reflWord_spec hEc hEm hch.2 (i := i + 1) (by omega))] at h0 h1 h2
      let m : AnnulusEnd →* listedGroup (c.1.toGraphCode.vertex v) :=
        (MulAut.conj (listedVal _ q.1)).toMonoidHom.comp
          (e.toMonoidHom.comp (verticalAnnulusEnd hch.2 (i : ℤ)))
      refine ⟨.inr m, ⟨hkind, ?_, ?_, ?_⟩, (MulAut.conj _).injective.comp (e.injective.comp
        (injective_verticalAnnulusEnd hch.2 _ hv.shape.ne_zero hch.1
          (hv.shape.periph_period hch))), fun hn => absurd hch hn,
        fun i' hii _ => ⟨m, rfl, listedVal _ q.1, fun y => ?_⟩⟩
      · rw [h0]
        simp [m, annulusGen, verticalAnnulusEnd_central]
      · rw [h1]
        simp [m, verticalAnnulusEnd_sr_zero]
      · rw [h2]
        simp [m, verticalAnnulusEnd_sr_one]
      · subst hii
        rfl
  · -- a mirror
    have h1 := hcirc j j.isLt
    simp only [circleTest, Bool.and_eq_true, hk, Option.isSome_some, cond_true,
      Option.getD_some] at h1
    have hlen : C.len j = 1 := VerticalCode.len_eq_one_of_full j (by simp [VerticalCode.full, hk])
    have hi0 : (i : ℕ) = 0 := by omega
    have h2 := isConj_of_conjTest h1.2
    rw [hval (hEm ⟨j, i⟩)]
    simpa [hi0] using h2
  · -- the gluing
    have h1 := hcirc j j.isLt
    simp only [circleTest, Bool.and_eq_true, hj, cond_true, decide_eq_true_eq] at h1
    rw [← listedTest_iff, h1.1.2, Bool.not_eq_true', Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none]

/-- The numbers of a passing vertex. -/
theorem numbers_of_verticalKindTest {v : ℕ} {κ : VerticalCert}
    (h : verticalKindTest c v κ = true) :
    (∀ k, k ∈ κ.1.1.allEnds ↔ ∃ i < c.1.numEnds v, c.1.endNumber (v, i) = k) ∧
      ∀ k, k ∈ κ.1.1.allMirrors ↔ ∃ i < (c.kind v).1.length, c.mirrorOffset v + i = k := by
  simp only [verticalKindTest, Bool.and_eq_true, numbersTest, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, listedTest_iff] at h
  obtain ⟨⟨⟨⟨-, ⟨⟨hends, hends'⟩, hmir⟩, hmir'⟩, -⟩, -⟩, -⟩ := h
  refine ⟨fun k => ⟨fun hk => ?_, fun ⟨i, hi, hk⟩ => hk ▸ hends' i hi⟩,
    fun k => ⟨fun hk => ?_, fun ⟨i, hi, hk⟩ => hk ▸ hmir' i hi⟩⟩
  · obtain ⟨h1, h2⟩ := hends k hk
    refine ⟨k - c.1.endNumber (v, 0), by omega, ?_⟩
    simp only [MarkedCode.endNumber] at h1 ⊢
    omega
  · obtain ⟨h1, h2⟩ := hmir k hk
    exact ⟨k - c.mirrorOffset v, by omega, by omega⟩

/-- **The pairs along the chains of a passing vertex are glued.** -/
theorem mem_gluedEnds_of_verticalKindTest {v : ℕ} {κ : VerticalCert}
    (h : verticalKindTest c v κ = true) (j : Fin κ.1.1.numCircles)
    (hj : (κ.1.1.circle j).isLeft = false) {i : ℕ}
    (hi : i < (circleEnds (κ.1.1.circle j)).length) : κ.1.1.endNum j i ∈ c.1.gluedEnds := by
  simp only [verticalKindTest, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h1 := h.1.2 j j.isLt
  simp only [circleTest, hj, cond_false, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    listedTest_iff] at h1
  exact h1.1.2 i hi

/-- Every end of a passing vertex is the end of a position. -/
theorem exists_position_of_verticalKindTest {v : ℕ} {κ : VerticalCert}
    (h : verticalKindTest c v κ = true) {i : ℕ} (hi : i < c.1.numEnds v) :
    ∃ (j : Fin κ.1.1.numCircles) (p : ℕ), p < (circleEnds (κ.1.1.circle j)).length ∧
      κ.1.1.endNum j p - c.1.endNumber (v, 0) = i := by
  obtain ⟨x, hx, hk⟩ := List.mem_flatMap.1 ((numbers_of_verticalKindTest h).1 _ |>.2 ⟨i, hi, rfl⟩)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨p, hp, he⟩ := List.getElem_of_mem hk
  have hcj : κ.1.1.circle j = κ.1.1.2.2[j] := List.getD_eq_getElem _ _ hj
  refine ⟨⟨j, hj⟩, p, by rwa [hcj], ?_⟩
  rw [VerticalCode.endNum, hcj, List.getD_eq_getElem _ _ hp, he]
  simp [MarkedCode.endNumber]

/-- **A passing vertex is modelled on its code**, for marks with the words of the ends. -/
theorem isVerticalModel_of_verticalKindTest
    {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    (hχ : IsCodeParity c χ) {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
    (hm : c.1.HasMarks m) {v : Fin c.1.toGraphCode.numVertices} {κ : VerticalCert}
    (h : verticalKindTest c v κ = true) :
    ∃ e, IsVerticalModel κ.1.1 (c.markedVertex χ m v) e ∧
      ((c.markedVertex χ m v).fibre = e (vIncl fibre) ∨
        (c.markedVertex χ m v).fibre = (e (vIncl fibre))⁻¹) ∧
      (∀ j : Fin κ.1.1.numCircles, (κ.1.1.circle j).isLeft = true →
        (κ.1.1.endNum j 0 ∈ c.1.gluedEnds ↔ circleMirror (κ.1.1.circle j) = none)) := by
  obtain ⟨-, hv, e, hpar, ⟨f, hf, hfib, -⟩, hends, hmir, hglue⟩ := exists_of_verticalKindTest hχ h
  obtain ⟨hE, hM⟩ := numbers_of_verticalKindTest h
  have hlocal : ∀ (j : Fin κ.1.1.numCircles) {i : ℕ}, i < (circleEnds (κ.1.1.circle j)).length →
      κ.1.1.endNum j i - c.1.endNumber ((v : ℕ), 0) < c.1.numEnds v := fun j i hi => by
    obtain ⟨k, hk, hke⟩ := (hE _).1 (VerticalCode.endNum_mem j hi)
    simp only [MarkedCode.endNumber] at hke ⊢
    omega
  refine ⟨e, ⟨hv, hpar, fun k => ?_, fun k => ?_, fun j hj => ?_, fun j i hf' => ?_, hmir⟩, ?_,
    hglue⟩
  · simp only [hE, PieceCode.markedVertex, List.mem_map, List.mem_range]
  · simp only [hM, PieceCode.markedVertex, List.mem_map, List.mem_range]
  · have hlt : 0 < (circleEnds (κ.1.1.circle j)).length := by
      simp [(VerticalCode.length_circleEnds hv j).2 hj]
    obtain ⟨mk, hmk, -, htor, -⟩ := hends j 0 hlt
    obtain ⟨m', rfl, hconj⟩ := htor hj
    exact ⟨m', (hm _ (hlocal j hlt)).1.unique hmk, hconj⟩
  · have hlt : (i : ℕ) < (circleEnds (κ.1.1.circle j)).length := by
      rw [(VerticalCode.length_circleEnds hv j).1 ⟨hf', i.pos⟩]
      exact i.isLt
    obtain ⟨mk, hmk, -, -, hpair⟩ := hends j i hlt
    obtain ⟨m', rfl, hconj⟩ := hpair i rfl hf'
    exact ⟨m', (hm _ (hlocal j hlt)).1.unique hmk, hconj⟩
  · simpa [PieceCode.markedVertex, hf] using hfib

section Computability

open Primrec

/-- The words of the model ends are primitive recursive. -/
theorem primrec_modelEndWords :
    Primrec fun p : VerticalCode × ℕ × ℕ => modelEndWords p.1 p.2.1 p.2.2 := by
  have hc : Primrec fun p : VerticalCode × ℕ × ℕ => p.1 := fst
  have hj : Primrec fun p : VerticalCode × ℕ × ℕ => p.2.1 := fst.comp snd
  have hleft : Primrec fun p : VerticalCode × ℕ × ℕ => (p.1.circle p.2.1).isLeft :=
    (sumCasesOn (primrec_circle.comp hc hj) (Primrec.const true).to₂
      (Primrec.const false).to₂).of_eq fun p => by cases p.1.circle p.2.1 <;> rfl
  exact Primrec.cond hleft
    ((Primrec.const false).pair ((VerticalCode.primrec_circleWord.comp hc hj).pair
      ((Primrec.const _).pair (Primrec.const _))))
    ((Primrec.const true).pair ((Primrec.const _).pair (VerticalCode.primrec_reflWord.pair
      (VerticalCode.primrec_reflWord.comp (hc.pair (hj.pair (succ.comp (snd.comp snd))))))))

/-- The test of membership is primitive recursive. -/
theorem primrec_listedTest : Primrec₂ listedTest :=
  (Primrec.nat_lt.comp (list_idxOf.comp snd fst) (list_length.comp fst)).decide

variable {α : Type} [Primcodable α] {P : α → PieceCode} {V : α → ℕ} {C : α → VerticalCode}
  {F : α → List GenWord}

/-- The test of the numbers is primitive recursive. -/
theorem primrec_numbersTest (hP : Primrec P) (hV : Primrec V) (hC : Primrec C) :
    Primrec fun a => numbersTest (P a) (V a) (C a) := by
  have hn : Primrec fun a => (P a).1.numEnds (V a) :=
    MarkedCode.primrec_numEnds.comp (fst.comp hP) hV
  have h0 : Primrec fun a => (P a).1.endNumber (V a, 0) :=
    MarkedCode.primrec_endNumber.comp (fst.comp hP) (hV.pair (Primrec.const 0))
  have hoff : Primrec fun a => (P a).mirrorOffset (V a) := PieceCode.primrec_mirrorOffset.comp hP hV
  have hlen : Primrec fun a => ((P a).kind (V a)).1.length :=
    list_length.comp (fst.comp (PieceCode.primrec_kind.comp hP hV))
  have hends : Primrec fun a => (C a).allEnds :=
    list_flatMap (snd.comp (snd.comp hC)) (primrec_circleEnds.comp snd).to₂
  have hmirrors : Primrec fun a => (C a).allMirrors :=
    listFilterMap (snd.comp (snd.comp hC)) (primrec_circleMirror.comp snd).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (NormalSurfaces.primrec_list_all hends (Primrec.and.comp
      (Primrec.nat_le.comp (h0.comp fst) snd).decide
      (Primrec.nat_lt.comp snd (nat_add.comp (h0.comp fst) (hn.comp fst))).decide).to₂)
    (NormalSurfaces.primrec_list_all (list_range.comp hn) (primrec_listedTest.comp (hends.comp fst)
      (MarkedCode.primrec_endNumber.comp (fst.comp (hP.comp fst))
        ((hV.comp fst).pair snd))).to₂))
    (NormalSurfaces.primrec_list_all hmirrors (Primrec.and.comp
      (Primrec.nat_le.comp (hoff.comp fst) snd).decide
      (Primrec.nat_lt.comp snd (nat_add.comp (hoff.comp fst) (hlen.comp fst))).decide).to₂))
    (NormalSurfaces.primrec_list_all (list_range.comp hlen)
      (primrec_listedTest.comp (hmirrors.comp fst) (nat_add.comp (hoff.comp fst) snd)).to₂)

/-- The test of the parities is primitive recursive. -/
theorem primrec_bitsTest (hP : Primrec P) (hV : Primrec V) (hC : Primrec C) (hF : Primrec F) :
    Primrec fun a => bitsTest (P a) (V a) (C a) (F a) :=
  NormalSurfaces.primrec_list_all
    (list_range.comp (fst.comp (VerticalCode.primrec_presentation.comp hC)))
    ((Primrec.eq.comp
      (primrec_vertexBit.comp (((hP.comp fst).pair (hV.comp fst)).pair
        ((list_getD []).comp (hF.comp fst) snd)))
      (Primrec.nat_le.comp (VerticalCode.primrec_genNum.comp (hC.comp fst)) snd).decide).decide).to₂

/-- The test at a position is primitive recursive. -/
theorem primrec_endAtTest {E : α → List (GenWord × List Derivation)} {J I : α → ℕ}
    (hP : Primrec P) (hV : Primrec V) (hC : Primrec C) (hF : Primrec F) (hE : Primrec E)
    (hJ : Primrec J) (hI : Primrec I) :
    Primrec fun a => endAtTest (P a) (V a) (C a) (F a) (E a) (J a) (I a) := by
  have hloc : Primrec fun a => (C a).endNum (J a) (I a) - (P a).1.endNumber (V a, 0) :=
    nat_sub.comp (primrec_endNum.comp (hC.pair (hJ.pair hI)))
      (MarkedCode.primrec_endNumber.comp (fst.comp hP) (hV.pair (Primrec.const 0)))
  have hw : Primrec fun a =>
      (P a).1.endWords (V a, (C a).endNum (J a) (I a) - (P a).1.endNumber (V a, 0)) :=
    MarkedCode.primrec_endWords.comp (fst.comp hP) (hV.pair hloc)
  have hmodel : Primrec fun a => modelEndWords (C a) (J a) (I a) :=
    primrec_modelEndWords.comp (hC.pair (hJ.pair hI))
  have hQ : Primrec fun a => (P a).1.toGraphCode.vertex (V a) :=
    GraphCode.primrec_vertex.comp (MarkedCode.primrec_toGraphCode.comp (fst.comp hP)) hV
  have himg : Primrec fun a =>
      (modelEndWords (C a) (J a) (I a)).gens.map (substitute (F a)) :=
    list_map (primrec_endGens.comp hmodel) (primrec_substitute.comp (hF.comp fst) snd).to₂
  have hvs : Primrec fun a => ((P a).1.endWords
      (V a, (C a).endNum (J a) (I a) - (P a).1.endNumber (V a, 0))).gens :=
    primrec_endGens.comp hw
  have hcert : Primrec fun a =>
      (E a).getD ((C a).endNum (J a) (I a) - (P a).1.endNumber (V a, 0)) ([], []) :=
    (list_getD _).comp hE hloc
  exact Primrec.and.comp (Primrec.eq.comp (fst.comp hw) (fst.comp hmodel)).decide
    (primrec_conjImagesTest.comp ((hQ.pair (himg.pair hvs)).pair hcert) :)

/-- The test of a circle is primitive recursive. -/
theorem primrec_circleTest {E : α → List (GenWord × List Derivation)}
    {M : α → List (GenWord × Derivation)} {J : α → ℕ}
    (hP : Primrec P) (hV : Primrec V) (hC : Primrec C) (hF : Primrec F) (hE : Primrec E)
    (hM : Primrec M) (hJ : Primrec J) :
    Primrec fun a => circleTest (P a) (V a) (C a) (F a) (E a) (M a) (J a) := by
  have hcircle : Primrec fun a => (C a).circle (J a) := primrec_circle.comp hC hJ
  have hmirror : Primrec fun a => circleMirror ((C a).circle (J a)) :=
    primrec_circleMirror.comp hcircle
  have hleft : Primrec fun a => ((C a).circle (J a)).isLeft :=
    (sumCasesOn hcircle (Primrec.const true).to₂ (Primrec.const false).to₂).of_eq
      fun a => by cases (C a).circle (J a) <;> rfl
  have hQ : Primrec fun a => (P a).1.toGraphCode.vertex (V a) :=
    GraphCode.primrec_vertex.comp (MarkedCode.primrec_toGraphCode.comp (fst.comp hP)) hV
  have hglued : Primrec fun a => (P a).1.gluedEnds :=
    list_map (MarkedCode.primrec_glues.comp (fst.comp hP)) (fst.comp (fst.comp snd)).to₂
  have hu : Primrec fun a => substitute (F a) [((C a).mirrorLetter (J a, 0), true)] :=
    primrec_substitute.comp hF (list_cons.comp ((VerticalCode.primrec_mirrorLetter.comp hC
      (hJ.pair (Primrec.const 0))).pair (Primrec.const true)) (Primrec.const []))
  have hv : Primrec fun a => ((P a).kind (V a)).1.getD
      ((circleMirror ((C a).circle (J a))).getD 0 - (P a).mirrorOffset (V a)) [] :=
    (list_getD []).comp (fst.comp (PieceCode.primrec_kind.comp hP hV))
      (nat_sub.comp (option_getD.comp hmirror (Primrec.const 0))
        (PieceCode.primrec_mirrorOffset.comp hP hV))
  have hcert : Primrec fun a => (M a).getD (J a) ([], []) := (list_getD _).comp hM hJ
  exact Primrec.and.comp (Primrec.and.comp
    (NormalSurfaces.primrec_list_all
      (list_range.comp (list_length.comp (primrec_circleEnds.comp hcircle)))
      (primrec_endAtTest (hP.comp fst) (hV.comp fst) (hC.comp fst) (hF.comp fst) (hE.comp fst)
        (hJ.comp fst) snd).to₂)
    (Primrec.cond hleft (Primrec.eq.comp
      (primrec_listedTest.comp hglued (primrec_endNum.comp (hC.pair (hJ.pair (Primrec.const 0)))))
      (Primrec.not.comp (option_isSome.comp hmirror))).decide
      (NormalSurfaces.primrec_list_all
        (list_range.comp (list_length.comp (primrec_circleEnds.comp hcircle)))
        (primrec_listedTest.comp (hglued.comp fst)
          (primrec_endNum.comp ((hC.comp fst).pair ((hJ.comp fst).pair snd)))).to₂)))
    (Primrec.cond (option_isSome.comp hmirror)
      (primrec_conjTest.comp ((hQ.pair (hu.pair hv)).pair hcert) :) (Primrec.const true))

/-- The test of the fibre is primitive recursive. -/
theorem primrec_fibreTest {D : α → Derivation} {Ds : α → List Derivation} (hP : Primrec P)
    (hV : Primrec V) (hF : Primrec F) (hD : Primrec D) (hDs : Primrec Ds) :
    Primrec fun a => fibreTest (P a) (V a) (F a) (D a) (Ds a) := by
  have hk : Primrec fun a => ((P a).kind (V a)).2.1 :=
    fst.comp (snd.comp (PieceCode.primrec_kind.comp hP hV))
  have hw : Primrec fun a => (((P a).kind (V a)).2.1.getD ([], [])).1 :=
    fst.comp (option_getD.comp hk (Primrec.const ([], [])))
  have hQ : Primrec fun a => (P a).1.toGraphCode.vertex (V a) :=
    GraphCode.primrec_vertex.comp (MarkedCode.primrec_toGraphCode.comp (fst.comp hP)) hV
  have hf0 : Primrec fun a => substitute (F a) [(0, true)] :=
    primrec_substitute.comp hF (Primrec.const _)
  have hcoord : Primrec fun p : α × ℕ => (P p.1).fibreCoord (V p.1, p.2) :=
    (list_getD (0, 0)).comp (snd.comp (option_getD.comp (hk.comp fst) (Primrec.const ([], []))))
      snd
  have h1 : Primrec fun a => isTrivialWord ((P a).1.toGraphCode.vertex (V a))
      (substitute (F a) [(0, true)] ++ invRev (((P a).kind (V a)).2.1.getD ([], [])).1) (D a) :=
    (primrec_isTrivialWord.comp
      (hQ.pair ((list_append.comp hf0 (FreeGroup.primrec_invRev.comp hw)).pair hD)) :)
  have h2 : Primrec fun a => isTrivialWord ((P a).1.toGraphCode.vertex (V a))
      (substitute (F a) [(0, true)] ++ (((P a).kind (V a)).2.1.getD ([], [])).1) (D a) :=
    (primrec_isTrivialWord.comp (hQ.pair ((list_append.comp hf0 hw).pair hD)) :)
  have h3 : Primrec fun p : α × ℕ => isTrivialWord ((P p.1).1.toGraphCode.vertex (V p.1))
      (Exact.coordWord ((P p.1).1.endWords (V p.1, p.2)) ((P p.1).fibreCoord (V p.1, p.2)) ++
        invRev (((P p.1).kind (V p.1)).2.1.getD ([], [])).1) ((Ds p.1).getD p.2 []) :=
    (primrec_isTrivialWord.comp ((hQ.comp fst).pair
      ((list_append.comp (Exact.primrec_coordWord.comp
        (MarkedCode.primrec_endWords.comp (fst.comp (hP.comp fst)) ((hV.comp fst).pair snd))
        hcoord) (FreeGroup.primrec_invRev.comp (hw.comp fst))).pair
        ((list_getD []).comp (hDs.comp fst) snd))) :)
  exact Primrec.and.comp (Primrec.and.comp (option_isSome.comp hk) (Primrec.or.comp h1 h2))
    (NormalSurfaces.primrec_list_all
      (list_range.comp (MarkedCode.primrec_numEnds.comp (fst.comp hP) hV)) h3.to₂)

/-- The test of a vertical vertex is primitive recursive. -/
theorem primrec_verticalKindTest :
    Primrec fun q : (PieceCode × ℕ) × VerticalCert => verticalKindTest q.1.1 q.1.2 q.2 := by
  let β := (PieceCode × ℕ) × VerticalCert
  have hP : Primrec fun q : β => q.1.1 := fst.comp fst
  have hV : Primrec fun q : β => q.1.2 := snd.comp fst
  have hC : Primrec fun q : β => q.2.1.1 := fst.comp (fst.comp snd)
  have hI : Primrec fun q : β => q.2.1.2 := snd.comp (fst.comp snd)
  have hF : Primrec fun q : β => q.2.1.2.1.1.1 := fst.comp (fst.comp (fst.comp hI))
  have hE : Primrec fun q : β => q.2.2.1.1 := fst.comp (fst.comp (snd.comp snd))
  have hM : Primrec fun q : β => q.2.2.1.2 := snd.comp (fst.comp (snd.comp snd))
  have hD : Primrec fun q : β => q.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hDs : Primrec fun q : β => q.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hQ : Primrec fun q : β => q.1.1.1.toGraphCode.vertex q.1.2 :=
    GraphCode.primrec_vertex.comp (MarkedCode.primrec_toGraphCode.comp (fst.comp hP)) hV
  have hsmall : Primrec fun q : β => q.1.1.isSmall q.1.2 :=
    option_isSome.comp (snd.comp (snd.comp (PieceCode.primrec_kind.comp hP hV)))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.not.comp hsmall) (VerticalCode.primrec_validTest.comp hC))
    (primrec_isoTest.comp (((VerticalCode.primrec_presentation.comp hC).pair hQ).pair hI) :))
    (primrec_numbersTest hP hV hC)) (primrec_bitsTest hP hV hC hF))
    (NormalSurfaces.primrec_list_all
      (list_range.comp (list_length.comp (snd.comp (snd.comp hC))))
      (primrec_circleTest (hP.comp fst) (hV.comp fst) (hC.comp fst) (hF.comp fst) (hE.comp fst)
        (hM.comp fst) snd).to₂))
    (primrec_fibreTest hP hV hF hD hDs)

end Computability

/-- **The kind of vertical vertices.** -/
def verticalKind : KindTest VerticalCert where
  test := verticalKindTest
  primrec_test := primrec_verticalKindTest
  exists_mark c v κ hc h i hi := by
    obtain ⟨χ, hχ⟩ := PieceCode.exists_parityHom (PieceCode.isStandard_iff.1 hc).2.1
    obtain ⟨-, -, e, -, -, hends, -⟩ := exists_of_verticalKindTest hχ h
    obtain ⟨j, p, hp, rfl⟩ := exists_position_of_verticalKindTest h hi
    obtain ⟨mk, hmk, hinj, -⟩ := hends j p hp
    exact ⟨mk, hmk, hinj⟩
  sound c χ m v κ hc hχ hm _ h := by
    obtain ⟨hs, hv, -, -, ⟨f, hf, -, hcoord⟩, -⟩ := exists_of_verticalKindTest hχ h
    obtain ⟨e, hX, hfib, hglue⟩ := isVerticalModel_of_verticalKindTest hχ hm h
    have hsmall : ¬ c.isSmall v = true := by simp [hs]
    have hklein : (c.kind v).2.2 = none := by
      simpa [PieceCode.isSmall, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using hs
    refine ⟨isStandardVertex_verticalModel hX hsmall hfib fun j hj => ?_, ⟨?_, ?_⟩,
      fun hcu => absurd hcu (by simp [PieceCode.isCusp, hklein]), fun _ => hX.hasAllMirrors,
      fun _ => hX.hasMirrorPlaces, fun hall hpar => ?_, fun _ a b ha hao hb _ hn =>
        hX.eq_of_normalized_pair ha hao hb hn⟩
    · by_cases hjn : j < κ.1.1.numCircles
      · rcases hcase : κ.1.1.circle j with ⟨a, o⟩ | l
        · rw [hcase] at hj
          intro hmem
          have := (hglue ⟨j, hjn⟩ (by simp [hcase])).1 hmem
          rw [hcase] at this
          simp only [circleMirror, Sum.elim_inl] at this hj
          simp [this] at hj
        · simp [hcase, circleMirror] at hj
      · rw [VerticalCode.circle, List.getD_eq_default _ _ (by
          simpa [VerticalCode.numCircles] using Nat.le_of_not_lt hjn)] at hj
        simp [circleMirror] at hj
    · rintro f' hf' i hi
      rw [hf, Option.mem_def, Option.some.injEq] at hf'
      subst hf'
      rw [← hcoord i hi, Exact.listedVal_coordWord (hm ((v : ℕ), i) hi).1]
    · intro hk
      simp [hklein] at hk
    · exfalso
      by_cases hlen : ∃ j, 0 < κ.1.1.len j
      · obtain ⟨j, hj⟩ := hlen
        exact hX.parity_ne_one hj hpar
      · simp only [not_exists, Nat.not_lt, Nat.le_zero] at hlen
        have hj : 0 < κ.1.1.numCircles := hv.shape.bordered
        have hnc : ¬ Chained κ.1.1.full κ.1.1.len ⟨0, hj⟩ := fun hC => by
          have := hlen ⟨0, hj⟩
          exact absurd hC.2 (by omega)
        rcases hcase : κ.1.1.circle (⟨0, hj⟩ : Fin κ.1.1.numCircles) with ⟨a, o⟩ | l
        · have hnone : circleMirror (κ.1.1.circle (⟨0, hj⟩ : Fin κ.1.1.numCircles)) = none := by
            rw [hcase]
            cases o with
            | none => rfl
            | some b =>
              have := hlen ⟨0, hj⟩
              simp [VerticalCode.len, hcase, circleLen] at this
          exact hall _ ((hX.mem_ends _).2 (VerticalCode.endNum_zero_mem hv hnc))
            ((hglue ⟨0, hj⟩ (by simp [hcase])).2 hnone)
        · exact hnc (VerticalCode.chained_inr hv hcase)

end LowDimensionalTopology.Refuter
