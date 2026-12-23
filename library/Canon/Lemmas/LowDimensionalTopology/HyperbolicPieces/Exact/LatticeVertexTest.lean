/-
The test of a lattice vertex given by words.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.ExactPair
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LatticeMarks
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.MemberTest

/-!
# The test of a lattice vertex

A vertex is given by a presentation, the parities of the generators, the words of the ends and
the words of the mirrors.  A certificate of a lattice, of the marks of the ends, of the mirrors
being odd involutions and, for each near word, of being even, of no involution or of being
conjugate to a mirror shows that the vertex is a lattice vertex listing exactly its odd
involutions up to conjugation.  Such a vertex has a passing certificate.

## Main definitions

* `LowDimensionalTopology.Exact.LatticeVertexCert`, `LowDimensionalTopology.Exact.latticeVertexTest`.

## Main results

* `LowDimensionalTopology.Exact.exists_of_latticeVertexTest`,
  `LowDimensionalTopology.Exact.mirror_odd_of_latticeVertexTest`: soundness.
* `LowDimensionalTopology.Exact.exists_latticeVertexTest`: completeness.
* `LowDimensionalTopology.Exact.primrec_latticeVertexTest`.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel NormalSurfaces.Conjugacy
open LowDimensionalTopology.GraphSystems

noncomputable section

namespace LowDimensionalTopology

/-- Marks numbered through an injective renumbering. -/
theorem LatticeData.marks_map_iff {G J : Type*} [Group G] {D : LatticeData G J} {l : List ℕ}
    {f : ℕ → ℕ} (hf : Function.Injective f) {m : ℕ → MarkedEnd G} :
    D.Marks (l.map f) m ↔ D.Marks l (m ∘ f) := by
  constructor
  · exact fun h => ⟨fun e he => h.injective _ (List.mem_map_of_mem he),
      fun e he => h.exists_cusp _ (List.mem_map_of_mem he),
      fun e he e' he' x hx =>
          hf (h.inj _ (List.mem_map_of_mem he) _ (List.mem_map_of_mem he') x hx),
      fun j => by
        obtain ⟨_, he, x, hx⟩ := h.surj j
        obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
        exact ⟨e, he', x, hx⟩⟩
  · exact fun h => ⟨List.forall_mem_map.2 h.injective, List.forall_mem_map.2 h.exists_cusp,
      List.forall_mem_map.2 fun e he => List.forall_mem_map.2 fun e' he' x hx =>
        congrArg f (h.inj e he e' he' x hx),
      fun j => by
        obtain ⟨e, he, x, hx⟩ := h.surj j
        exact ⟨f e, List.mem_map_of_mem he, x, hx⟩⟩

/-- The words of an end determine the mark. -/
theorem MarkedCode.IsMarkOf.unique {P : Presentation} {w : EndWords}
    {m m' : MarkedEnd (listedGroup P)} (h : MarkedCode.IsMarkOf P w m)
    (h' : MarkedCode.IsMarkOf P w m') : m = m' := by
  rcases m with m | m <;> rcases m' with m' | m' <;> obtain ⟨hk, h⟩ := h <;>
    obtain ⟨hk', h'⟩ := h'
  · refine congrArg Sum.inl (MonoidHom.eq_of_eqOn_dense closure_torusGen ?_)
    rintro x (rfl | rfl)
    exacts [h.1.trans h'.1.symm, h.2.trans h'.2.symm]
  · simp [hk] at hk'
  · simp [hk] at hk'
  · refine congrArg Sum.inr (MonoidHom.eq_of_eqOn_dense closure_annulusGen ?_)
    rintro x (rfl | rfl | rfl)
    exacts [h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm]

namespace Exact

/-- A sort with a number, a place among the mirrors, a conjugator and a derivation. -/
abbrev NearCheck : Type := (ℕ × ℕ) × ℕ × GenWord × Derivation

/-- The exact matrices, the lattice code, its certificate, that of the marks, the checks of the
near words and the derivations of the squares of the mirrors. -/
abbrev LatticeVertexCert : Type :=
  (List Mat × LatticeCode) × (List Choice × RootCert) ×
    (List EndCheck × List Choice × RootCert) × List NearCheck × List Derivation

/-- The check of a near word. -/
def nearAt (cs : List NearCheck) (i : ℕ) : NearCheck := cs.getD i ((0, 0), 0, [], [])

/-- The claimed gaps of the squares of near words. -/
def squareGaps (P : Presentation) (Ms : List Mat) (L : LatticeCode) (cs : List NearCheck) :
    List Num :=
  (List.range L.nearList.length).flatMap fun i =>
    bif (nearAt cs i).1.1 == 1 then
      [wordGap P Ms (L.nearList.getD i [] ++ L.nearList.getD i []) (nearAt cs i).1.2] else []

/-- A near word is even, or its square has a claimed gap, or it is conjugate to a mirror. -/
def nearTest (P : Presentation) (s : List Bool) (us : List GenWord) (u : GenWord) (c : NearCheck) :
    Bool :=
  bif c.1.1 == 0 then !wordParity s u else bif c.1.1 == 1 then true else
    decide (c.2.1 < us.length) && conjTest P u (us.getD c.2.1 []) c.2.2

/-- The mirrors are odd, with derivations of their squares. -/
def mirrorsTest (P : Presentation) (s : List Bool) (us : List GenWord) (ds : List Derivation) :
    Bool :=
  (List.range us.length).all fun j => wordParity s (us.getD j []) &&
    isTrivialWord P (us.getD j [] ++ us.getD j []) (ds.getD j [])

/-- **The test of a lattice vertex.** -/
def latticeVertexTest (P : Presentation) (s : List Bool) (ws : List EndWords) (us : List GenWord)
    (C : LatticeVertexCert) : Bool :=
  ((List.range C.1.2.cusps.length).all fun j => !wordParity s (C.1.2.cuspAt j).fstGen) &&
    ((List.range C.1.2.nearList.length).all fun i =>
      nearTest P s us (C.1.2.nearList.getD i []) (nearAt C.2.2.2.1 i)) &&
    mirrorsTest P s us C.2.2.2.2 &&
    markTest P s C.1.2 ws C.2.2.1 &&
    latticeTest P (C.1.1, [C.1.2]) [[(([], squareGaps P C.1.1 C.1.2 C.2.2.2.1), [])]] C.2.1

variable {P : Presentation} {s : List Bool} {ws : List EndWords} {us : List GenWord} {o mo : ℕ}

/-- **A passing test gives a certificate with marks and mirrors.** -/
theorem exists_of_latticeVertexTest {χ : listedGroup P →* Multiplicative (ZMod 2)}
    (hχ : ∀ w, χ (listedVal P w) = 1 ↔ wordParity s w = false) {C : LatticeVertexCert}
    (h : latticeVertexTest P s ws us C = true) :
    ∃ (θ : ℝ) (ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
      (m : ℕ → MarkedEnd (listedGroup P)),
      (C.1.2.data θ P).IsCertificate ρ χ.ker ∧
      (∀ i < ws.length, MarkedCode.IsMarkOf P (endAt ws i) (m i) ∧
        match m i with
        | .inl f => ∀ y, χ (f y) = 1
        | .inr f => (∀ t, χ (f (t, 1)) = 1) ∧
            ∀ j, χ (f (1, DihedralGroup.sr j)) = Multiplicative.ofAdd 1) ∧
      (C.1.2.data θ P).Marks (List.range ws.length) m ∧
      ∀ g, g * g = 1 → χ g ≠ 1 → ∃ j < us.length, IsConj g (listedVal P (us.getD j [])) := by
  simp only [latticeVertexTest, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hcusp, hnear⟩, -⟩, hmark⟩, hlat⟩ := h
  obtain ⟨θ, ρ, hρ, hgaps, hcert⟩ := exists_of_latticeTest hlat
  have hK : ∀ c ∈ C.1.2.cusps, listedVal P c.fstGen ∈ χ.ker := fun c hc => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have := hcusp j hj
    rw [C.1.2.cuspAt_val ⟨j, hj⟩] at this
    exact (hχ _).2 this
  have hD := (hcert C.1.2 List.mem_cons_self χ.ker hK).isCertificate
  obtain ⟨m, hm, hmarks⟩ := exists_marks hχ hD hmark
  refine ⟨θ, ρ, m, hD, hm, hmarks, fun g hg hodd => ?_⟩
  obtain ⟨u, hu, hgu⟩ := hD.exists_isConj_nearList_of_involution hg
  obtain ⟨c, hc⟩ := isConj_iff.1 hgu
  obtain ⟨w, hw, rfl⟩ := mem_valueSet.1 hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hodd' : χ (listedVal P C.1.2.nearList[i]) ≠ 1 := by
    rw [← hc]
    simpa [map_mul] using hodd
  have ht := hnear i hi
  rw [List.getD_eq_getElem _ _ hi, nearTest] at ht
  cases h0 : (nearAt C.2.2.2.1 i).1.1 == 0 with
  | true =>
    rw [h0, cond_true, Bool.not_eq_true'] at ht
    exact absurd ((hχ _).2 ht) hodd'
  | false =>
    rw [h0, cond_false] at ht
    cases h1 : (nearAt C.2.2.2.1 i).1.1 == 1 with
    | true =>
      obtain ⟨a, ha, ⟨-, hpos⟩, -⟩ := hgaps _ List.mem_cons_self
      rw [List.mem_singleton] at ha
      subst ha
      refine absurd ?_ (hρ.ne_one_of_wordGap (w := C.1.2.nearList[i] ++ C.1.2.nearList[i])
        (hpos _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by
          rw [h1, cond_true, List.getD_eq_getElem _ _ hi]
          exact List.mem_cons_self⟩)))
      rw [listedVal_append, ← hc, show c * g * c⁻¹ * (c * g * c⁻¹) = c * (g * g) * c⁻¹ by group,
        hg, mul_one, mul_inv_cancel]
    | false =>
      rw [h1, cond_false, Bool.and_eq_true, decide_eq_true_eq] at ht
      have e := eq_one_of_isTrivialWord ht.2
      simp only [listedVal_append, listedVal_invRev, mul_inv_eq_one] at e
      exact ⟨_, ht.1, hgu.trans (isConj_iff.2 ⟨_, e⟩)⟩

/-- **The same for a vertex with these words.** -/
theorem exists_certificate_of_latticeVertexTest {X : MarkedVertex (listedGroup P)}
    (hX : IsCodedVertex P X ws us o mo)
    (hχ : ∀ w, X.parity (listedVal P w) = 1 ↔ wordParity s w = false) {C : LatticeVertexCert}
    (h : latticeVertexTest P s ws us C = true) :
    ∃ (θ : ℝ) (ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)),
      (C.1.2.data θ P).IsCertificate ρ X.parity.ker ∧
      (C.1.2.data θ P).Marks X.ends X.mark ∧
      (∀ e ∈ X.ends, match X.mark e with
        | .inl f => ∀ y, X.parity (f y) = 1
        | .inr f => (∀ t, X.parity (f (t, 1)) = 1) ∧
            ∀ j, X.parity (f (1, DihedralGroup.sr j)) = Multiplicative.ofAdd 1) ∧
      ∀ g, g * g = 1 → X.parity g ≠ 1 → ∃ j ∈ X.mirrors, IsConj g (X.mirror j) := by
  obtain ⟨θ, ρ, m, hD, hm, hmarks, hmir⟩ := exists_of_latticeVertexTest hχ h
  have he : ∀ i < ws.length, X.mark (o + i) = m i := fun i hi => (hX.mark i hi).unique (hm i hi).1
  refine ⟨θ, ρ, hD, ?_, fun e hmem => ?_, fun g hg hodd => ?_⟩
  · rw [hX.ends, LatticeData.marks_map_iff (fun a b hab => Nat.add_left_cancel hab)]
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi i' hi' x hx => ?_, fun j => ?_⟩
    · rw [Function.comp_apply, he i (List.mem_range.1 hi)]
      exact hmarks.injective i hi
    · rw [Function.comp_apply, he i (List.mem_range.1 hi)]
      exact hmarks.exists_cusp i hi
    · rw [Function.comp_apply, Function.comp_apply, he i (List.mem_range.1 hi),
        he i' (List.mem_range.1 hi')] at hx
      exact hmarks.inj i hi i' hi' x hx
    · obtain ⟨i, hi, x, hx⟩ := hmarks.surj j
      exact ⟨i, hi, x, by rw [Function.comp_apply, he i (List.mem_range.1 hi)]; exact hx⟩
  · rw [hX.ends] at hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hmem
    rw [List.mem_range] at hi
    rw [he i hi]
    exact (hm i hi).2
  · obtain ⟨j, hj, hconj⟩ := hmir g hg hodd
    exact ⟨mo + j, by rw [hX.mirrors]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩,
      by rwa [hX.mirror j hj]⟩

/-- **The mirrors of a passing vertex are odd involutions.** -/
theorem mirror_odd_of_latticeVertexTest {X : MarkedVertex (listedGroup P)}
    (hX : IsCodedVertex P X ws us o mo)
    (hχ : ∀ w, X.parity (listedVal P w) = 1 ↔ wordParity s w = false) {C : LatticeVertexCert}
    (h : latticeVertexTest P s ws us C = true) {j : ℕ} (hj : j ∈ X.mirrors) :
    X.mirror j * X.mirror j = 1 ∧ X.parity (X.mirror j) ≠ 1 := by
  simp only [latticeVertexTest, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  rw [hX.mirrors] at hj
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
  rw [List.mem_range] at hi
  have h' := h.1.1.2
  simp only [mirrorsTest, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h'
  obtain ⟨hp, ht⟩ := h' i hi
  rw [hX.mirror i hi, ← listedVal_append]
  exact ⟨eq_one_of_isTrivialWord ht, fun e => by rw [(hχ _).1 e] at hp; exact Bool.noConfusion hp⟩

/-- **A lattice vertex listing its odd involutions has a passing certificate.** -/
theorem exists_latticeVertexTest {X : MarkedVertex (listedGroup P)}
    (hX : IsCodedVertex P X ws us o mo)
    (hχ : ∀ w, X.parity (listedVal P w) = 1 ↔ wordParity s w = false)
    [X.parity.ker.FiniteIndex] (htf : ∀ g ∈ X.parity.ker, IsOfFinOrder g → g = 1)
    {J : Type*} [Finite J] {D₀ : LatticeData (listedGroup P) J}
    {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (h : D₀.IsCertificate ρ X.parity.ker)
    (htrans : ∀ (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2),
      ∀ g ∈ cuspStab (X.parity.ker.map ρ) a, (∀ x, (a (g x)).height = (a x).height) →
        ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x))
    (hm : D₀.Marks X.ends X.mark)
    (heven : ∀ e ∈ X.ends, match (generalizing := false) X.mark e with
      | .inl f => ∀ y, X.parity (f y) = 1
      | .inr f => (∀ t, X.parity (f (t, 1)) = 1) ∧
          ∀ j, X.parity (f (1, DihedralGroup.sr j)) = Multiplicative.ofAdd 1)
    (hall : ∀ g, g * g = 1 → X.parity g ≠ 1 → ∃ j ∈ X.mirrors, IsConj g (X.mirror j))
    (hinv : ∀ j ∈ X.mirrors, X.mirror j * X.mirror j = 1 ∧ X.parity (X.mirror j) ≠ 1) :
    ∃ C, latticeVertexTest P s ws us C = true := by
  classical
  obtain ⟨θ, -, hθ, -, Ms, -, -, -, σ, -, hσ, -, D, -, -, -, hD, -⟩ := exists_exact_pair
    h.injective h.injective X.parity.ker X.parity.ker (h.isTorsionFreeLattice htf)
    (h.isTorsionFreeLattice htf) htrans htrans ∅ ∅
  have hD' := hD.isCertificate
  have hck : ∀ i : Fin D.nearList.length, ∃ c : NearCheck,
      nearTest P s us D.nearList[i] c = true ∧
      (c.1.1 = 1 → 0 <
          numVal θ (wordGap P Ms (D.nearList[i] ++ D.nearList[i]) c.1.2)) := fun i => by
    by_cases hp : wordParity s D.nearList[i] = false
    · exact ⟨((0, 0), 0, [], []), by simpa [nearTest] using hp, fun e => absurd e (by simp)⟩
    by_cases hsq : listedVal P (D.nearList[i] ++ D.nearList[i]) = 1
    · rw [listedVal_append] at hsq
      obtain ⟨_, hmem, hconj⟩ := hall (listedVal P D.nearList[i]) hsq fun e => hp ((hχ _).1 e)
      rw [hX.mirrors] at hmem
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hmem
      rw [List.mem_range] at hj
      rw [hX.mirror j hj] at hconj
      obtain ⟨x, hx⟩ := isConj_iff.1 hconj
      obtain ⟨c, rfl⟩ := exists_listedVal_eq x
      obtain ⟨d, hd⟩ := exists_isTrivialWord (P := P)
        (w := c ++ D.nearList[i] ++ FreeGroup.invRev c ++ FreeGroup.invRev (us.getD j []))
        (by simp only [listedVal_append, listedVal_invRev, mul_inv_eq_one]; exact hx)
      refine ⟨((2, 0), j, c, d), ?_, fun e => absurd e (by simp)⟩
      simp only [nearTest, conjTest, hj, decide_true, Bool.true_and]
      exact hd
    · obtain ⟨k, hk⟩ := hσ.exists_wordGap_pos hD'.injective hsq
      exact ⟨((1, k), 0, [], []), by simp [nearTest], fun _ => hk⟩
  choose c hc hgap using hck
  have hget : ∀ i (hi : i < D.nearList.length), nearAt (List.ofFn c) i = c ⟨i, hi⟩ :=
    fun i hi => by simp [nearAt, hi]
  have hextra : Meets θ P [[(([], squareGaps P Ms D (List.ofFn c)), [])]] := by
    intro cl hcl
    rw [List.mem_singleton] at hcl
    subst hcl
    refine ⟨_, List.mem_cons_self, ⟨by simp, fun x hx => ?_⟩, by simp⟩
    obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    rw [List.mem_range] at hi
    rw [hget i hi, List.getD_eq_getElem _ _ hi] at hx
    cases h1 : (c ⟨i, hi⟩).1.1 == 1 with
    | false => simp [h1] at hx
    | true =>
      rw [h1, cond_true, List.mem_singleton] at hx
      exact hx ▸ hgap ⟨i, hi⟩ (beq_iff_eq.1 h1)
  obtain ⟨short, cert, hcert⟩ := exists_latticeTest hθ hσ (Ls := [D])
    (by simp only [List.forall_mem_cons]; exact ⟨⟨_, hD⟩, by simp⟩) hextra
  have hm' := h.marks_transfer htf hD' hm
  rw [hX.ends, LatticeData.marks_map_iff (fun a b hab => Nat.add_left_cancel hab)] at hm'
  have hmem : ∀ i < ws.length, o + i ∈ X.ends := fun i hi => by
    rw [hX.ends]
    exact List.mem_map_of_mem (List.mem_range.2 hi)
  obtain ⟨mc, hmc⟩ := exists_markTest hχ (fun g hg => hg) hD'
    (fun i hi => ⟨hX.mark i hi, heven (o + i) (hmem i hi)⟩) hm'
  have hus : ∀ j < us.length, X.parity (listedVal P (us.getD j [])) ≠ 1 ∧
      ∃ d, isTrivialWord P (us.getD j [] ++ us.getD j []) d = true := fun j hj => by
    obtain ⟨hsq, hodd⟩ := hinv (mo + j) (by
      rw [hX.mirrors]; exact List.mem_map_of_mem (List.mem_range.2 hj))
    rw [hX.mirror j hj] at hsq hodd
    exact ⟨hodd, exists_isTrivialWord (by rw [listedVal_append, hsq])⟩
  obtain ⟨ds, hds⟩ := exists_list_certificates (n := us.length)
    (p := fun j d => isTrivialWord P (us.getD j [] ++ us.getD j []) d) [] fun j hj => (hus j hj).2
  refine ⟨((Ms, { D with shortList := short D }), cert, mc, List.ofFn c, ds), ?_⟩
  simp only [latticeVertexTest, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true']
  refine ⟨⟨⟨⟨fun j hj => ?_, fun i hi => ?_⟩, ?_⟩, hmc⟩, hcert⟩
  · exact (congrArg (fun c : CuspCode => wordParity s c.fstGen)
      (List.getD_eq_getElem D.cusps default hj)).trans ((hχ _).1 (hD'.fstGen_mem ⟨j, hj⟩))
  · rw [List.getD_eq_getElem _ _ hi, hget i hi]
    exact hc ⟨i, hi⟩
  · simp only [mirrorsTest, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine fun j hj => ⟨?_, List.all_eq_true.1 hds j (List.mem_range.2 hj)⟩
    by_contra hp
    exact (hus j hj).1 ((hχ _).2 (by simpa using hp))

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 4096

/-- The claimed gaps are primitive recursive. -/
theorem primrec_squareGaps :
    Primrec fun q : (Presentation × List Mat) × LatticeCode × List NearCheck =>
      squareGaps q.1.1 q.1.2 q.2.1 q.2.2 := by
  let α := ((Presentation × List Mat) × LatticeCode × List NearCheck) × ℕ
  have hu : Primrec fun z : α => z.1.2.1.nearList.getD z.2 [] :=
    (list_getD []).comp (primrec_nearList.comp (fst.comp (snd.comp fst))) snd
  have hc : Primrec fun z : α => nearAt z.1.2.2 z.2 :=
    (list_getD _).comp (snd.comp (snd.comp fst)) snd
  exact list_flatMap (list_range.comp (list_length.comp (primrec_nearList.comp (fst.comp snd))))
    (Primrec.cond (Primrec.beq.comp (fst.comp (fst.comp hc)) (Primrec.const 1))
      (list_cons.comp (primrec_wordGap.comp (Primrec.pair (Primrec.pair
        (fst.comp fst) (list_append.comp hu hu)) (snd.comp (fst.comp hc))))
        (Primrec.const []))
      (Primrec.const [])).to₂

/-- The test of a near word is primitive recursive. -/
theorem primrec_nearTest :
    Primrec fun q : ((Presentation × List Bool) × List GenWord) × GenWord × NearCheck =>
      nearTest q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 := by
  let α := ((Presentation × List Bool) × List GenWord) × GenWord × NearCheck
  have hc : Primrec fun q : α => q.2.2 := snd.comp snd
  have hu : Primrec fun q : α => q.2.1 := fst.comp snd
  have hus : Primrec fun q : α => q.1.2 := snd.comp fst
  have htag : ∀ n, Primrec fun q : α => q.2.2.1.1 == n := fun n =>
    Primrec.beq.comp (fst.comp (fst.comp hc)) (Primrec.const n)
  have heven : Primrec fun q : α => !wordParity q.1.1.2 q.2.1 :=
    Primrec.not.comp (primrec_wordParity.comp (snd.comp (fst.comp fst)) hu)
  have hlt : Primrec fun q : α => decide (q.2.2.2.1 < q.1.2.length) :=
    (Primrec.nat_lt.comp (fst.comp (snd.comp hc)) (list_length.comp hus)).decide
  have hget : Primrec fun q : α => q.1.2.getD q.2.2.2.1 [] :=
    (list_getD []).comp hus (fst.comp (snd.comp hc))
  have hconj : Primrec fun q : α =>
      conjTest q.1.1.1 q.2.1 (q.1.2.getD q.2.2.2.1 []) q.2.2.2.2 :=
    (primrec_conjTest.comp (Primrec.pair (Primrec.pair (fst.comp (fst.comp fst))
      (Primrec.pair hu hget)) (snd.comp (snd.comp hc))) :)
  exact (Primrec.cond (htag 0) heven (Primrec.cond (htag 1) (Primrec.const true)
    (Primrec.and.comp hlt hconj)) :)

/-- The test of the mirrors is primitive recursive. -/
theorem primrec_mirrorsTest :
    Primrec fun q : (Presentation × List Bool) × List GenWord × List Derivation =>
      mirrorsTest q.1.1 q.1.2 q.2.1 q.2.2 :=
  have hu : Primrec fun z : ((Presentation × List Bool) × List GenWord × List Derivation) × ℕ =>
      z.1.2.1.getD z.2 [] := (list_getD []).comp (fst.comp (snd.comp fst)) snd
  primrec_all_range (list_length.comp (fst.comp snd))
    (Primrec.and.comp (primrec_wordParity.comp (snd.comp (fst.comp fst)) hu)
      (primrec_isTrivialWord.comp (Primrec.pair (fst.comp (fst.comp fst))
        (Primrec.pair (list_append.comp hu hu)
          ((list_getD []).comp (snd.comp (snd.comp fst)) snd))))).to₂

/-- **The test of a lattice vertex is primitive recursive.** -/
theorem primrec_latticeVertexTest :
    Primrec fun q : ((Presentation × List Bool) × List EndWords × List GenWord) ×
        LatticeVertexCert => latticeVertexTest q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2 := by
  let α := ((Presentation × List Bool) × List EndWords × List GenWord) × LatticeVertexCert
  have hP : Primrec fun q : α => q.1.1.1 := fst.comp (fst.comp fst)
  have hs : Primrec fun q : α => q.1.1.2 := snd.comp (fst.comp fst)
  have hws : Primrec fun q : α => q.1.2.1 := fst.comp (snd.comp fst)
  have hus : Primrec fun q : α => q.1.2.2 := snd.comp (snd.comp fst)
  have hL : Primrec fun q : α => q.2.1.2 := snd.comp (fst.comp snd)
  have hMs : Primrec fun q : α => q.2.1.1 := fst.comp (fst.comp snd)
  have hcs : Primrec fun q : α => q.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have hinv := primrec_mirrorsTest.comp (Primrec.pair (Primrec.pair hP hs)
    (Primrec.pair hus (snd.comp (snd.comp (snd.comp (snd.comp snd))))))
  have hcusp := primrec_all_range (list_length.comp (primrec_cusps.comp hL))
    (Primrec.not.comp (primrec_wordParity.comp (hs.comp fst)
      (primrec_fstGen.comp (primrec_cuspAt.comp (hL.comp fst) snd)))).to₂
  have hnear := primrec_all_range (list_length.comp (primrec_nearList.comp hL))
    (primrec_nearTest.comp (Primrec.pair (Primrec.pair (Primrec.pair (hP.comp fst) (hs.comp fst))
      (hus.comp fst)) (Primrec.pair
        ((list_getD []).comp (primrec_nearList.comp (hL.comp fst)) snd)
        ((list_getD ((0, 0), 0, [], [])).comp (hcs.comp fst) snd)))).to₂
  have hmark := primrec_markTest.comp (Primrec.pair (Primrec.pair (Primrec.pair hP hs)
    (Primrec.pair hL hws)) (fst.comp (snd.comp (snd.comp snd))))
  have hgaps := primrec_squareGaps.comp (Primrec.pair (Primrec.pair hP hMs) (Primrec.pair hL hcs))
  have hlat := primrec_latticeTest.comp (Primrec.pair (Primrec.pair
    (Primrec.pair hP (Primrec.pair hMs (list_cons.comp hL (Primrec.const []))))
    (list_cons.comp (list_cons.comp
      (Primrec.pair (Primrec.pair (Primrec.const []) hgaps) (Primrec.const []))
      (Primrec.const [])) (Primrec.const []))) (fst.comp (snd.comp snd)))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hcusp hnear) hinv)
    hmark) hlat).of_eq
    fun _ => rfl

end Computability

end Exact

end LowDimensionalTopology
