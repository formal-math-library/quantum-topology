/-
The test of the small vertices of a code.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallMirrors
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallModels
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallTransport
import Canon.Lemmas.LowDimensionalTopology.GraphCode.WitnessTests
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LatticeVertexTest
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallStandard
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexTest

/-!
# The test of small vertices

A small vertex is of Klein type or not, and its end is toral or annular, which selects the Klein,
cusp or Moebius model.  A certificate gives an isomorphism with the model that takes the words of
the model end and its reflection, off the cusps, to conjugates of the words of the end and the
mirrors, and the listed parities of the generators.  So a passing vertex is a tested vertex, a
Klein vertex lists no mirror and a Moebius vertex the first reflection of its end.

## Main definitions

* `LowDimensionalTopology.Refuter.SmallCert`, `LowDimensionalTopology.Refuter.smallKindTest`,
  `LowDimensionalTopology.Refuter.smallKind`.

## Main results

* `LowDimensionalTopology.Refuter.exists_of_smallKindTest`, `LowDimensionalTopology.Refuter.IsSmallModel`.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred
open NormalSurfaces.Conjugacy (GenWord)

noncomputable section

-- The types of codes and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- An isomorphism with the model and a conjugator with derivations. -/
abbrev SmallCert : Type := IsoCert × GenWord × List Derivation

/-- The presentation of a model, the words of its end and its mirror, and the parities of its
generators. -/
abbrev SmallModelData : Type := Presentation × List GenWord × List (ℕ × Bool)

/-- The model of a small vertex from its type and the kind of its end. -/
def smallModel (klein right : Bool) : SmallModelData :=
  bif klein then
    (kleinPresentation, [[(0, true)], [(1, true), (1, true)]], [(0, false), (1, false)])
  else bif right then
    (moebiusPresentation, [[(0, true), (0, true)], [(1, true)], [(0, true), (1, true), (0, false)],
        [(1, true)]],
      [(1, true)])
  else (cuspPresentation, [[(0, true)], [(1, true)]], [(0, false), (1, false), (2, true)])

/-- The parity of a word at a vertex. -/
def vertexBit (c : PieceCode) (v : ℕ) (w : GenWord) : Bool :=
  LowDimensionalTopology.wordParity c.1.toGraphCode.presentation.1 c.2.1 (c.1.toGraphCode.vertexWord v w)

/-- The words of the end of a vertex and, off the cusps, of its mirrors. -/
def smallTargets (c : PieceCode) (v : ℕ) (klein right : Bool) : List GenWord :=
  (c.1.endWords (v, 0)).gens ++ bif klein || right then (c.kind v).1 else []

/-- The test against a given model and its target words. -/
def modelTest (c : PieceCode) (v : ℕ) (M : SmallModelData) (vs : List GenWord) (κ : SmallCert) :
    Bool :=
  isoTest M.1 (c.1.toGraphCode.vertex v) κ.1 &&
    conjImagesTest (c.1.toGraphCode.vertex v) (M.2.1.map (substitute κ.1.1.1.1))
      vs κ.2 &&
    (List.range M.2.2.length).all fun i =>
      decide (vertexBit c v (κ.1.1.1.1.getD (M.2.2.getD i (0, false)).1 []) =
        (M.2.2.getD i (0, false)).2)

/-- **The test of a small vertex.** -/
def smallKindTest (c : PieceCode) (v : ℕ) (κ : SmallCert) : Bool :=
  c.isSmall v && (c.kind v).2.1.isNone &&
    !(decide ((c.kind v).2.2 = some true) && (c.1.endWords (v, 0)).1) &&
    modelTest c v (smallModel (decide ((c.kind v).2.2 = some true)) (c.1.endWords (v, 0)).1)
      (smallTargets c v (decide ((c.kind v).2.2 = some true)) (c.1.endWords (v, 0)).1) κ

/-- **The three models** of a small vertex with its mark. -/
def IsSmallModel (c : PieceCode)
    (χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
    (v : Fin c.1.toGraphCode.numVertices)
    (mk : MarkedEnd (listedGroup (c.1.toGraphCode.vertex v))) : Prop :=
  ((c.kind v).2.2 = some true ∧ (c.kind v).1 = [] ∧ ∃ ι a t, mk = .inl ι ∧
      IsKleinVertex ι.range a t ∧
      ι firstVec = a ∧ ι secondVec = t * t ∧ ∀ x, χ (c.1.toGraphCode.incl v x) = 1) ∨
    (c.isCusp v = true ∧ ∃ ι r, mk = .inl ι ∧ Function.Injective ι ∧
      IsMirroredCusp ι.range r ∧ ∀ x, χ (c.1.toGraphCode.incl v x) = 1 ↔ x ∈ ι.range) ∨
    ((c.kind v).2.2 = some false ∧ c.isCusp v = false ∧ ∃ ι g, mk = .inr ι ∧ IsMoebiusVertex ι g ∧
      (∀ i, χ (c.1.toGraphCode.incl v (ι (1, sr i))) ≠ 1) ∧
      ∃ w, (c.kind v).1 = [w] ∧ listedVal _ w = ι (1, sr 0))

variable {c : PieceCode}

/-- The parity of a word at a vertex. -/
theorem parity_listedVal
    {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    (hχ : IsCodeParity c χ) (v : Fin c.1.toGraphCode.numVertices) (w : GenWord) :
    χ (c.1.toGraphCode.incl v (listedVal _ w)) = parityVal (vertexBit c v w) := by
  rw [GraphCode.incl_listedVal, hχ]
  rfl

/-- A passing test gives an isomorphism with the model. -/
theorem exists_of_modelTest
    {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    (hχ : IsCodeParity c χ) {v : Fin c.1.toGraphCode.numVertices} {M : SmallModelData}
    {vs : List GenWord} {κ : SmallCert} (h : modelTest c v M vs κ = true) :
    ∃ e : listedGroup M.1 ≃* listedGroup (c.1.toGraphCode.vertex v),
      M.2.1.length = vs.length ∧
      (∀ i < M.2.1.length, e (listedVal _ (M.2.1.getD i [])) = listedVal _ (vs.getD i [])) ∧
      (∀ p ∈ M.2.2, χ (c.1.toGraphCode.incl v (e (listedVal _ [(p.1, true)]))) = parityVal p.2) ∧
      ∀ k, χ (c.1.toGraphCode.incl v (e (listedVal _ [(k, true)]))) =
        parityVal (vertexBit c v (κ.1.1.1.1.getD k [])) := by
  simp only [modelTest, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨hiso, hconj⟩, hbits⟩ := h
  obtain ⟨e, he⟩ := exists_mulEquiv_of_isoTest hiso
  have hlen : M.2.1.length = vs.length := by
    have h1 := hconj
    simp only [conjImagesTest, Bool.and_eq_true, decide_eq_true_eq, List.length_map] at h1
    exact h1.1
  have hgen : ∀ k, χ (c.1.toGraphCode.incl v
      ((e.trans (MulAut.conj (listedVal _ κ.2.1))) (listedVal _ [(k, true)]))) =
        parityVal (vertexBit c v (κ.1.1.1.1.getD k [])) := fun k => by
    rw [MulEquiv.trans_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, map_mul, map_mul,
      map_inv, mul_comm (χ _) (χ _), mul_inv_cancel_right, he, listedVal_substitute_single,
      parity_listedVal hχ]
  refine ⟨e.trans (MulAut.conj (listedVal _ κ.2.1)), hlen, fun i hi => ?_, fun p hp => ?_, hgen⟩
  · have h1 := listedVal_of_conjImagesTest hconj (i := i) (by simpa using hi)
    rw [List.getD_eq_getElem (M.2.1.map (substitute κ.1.1.1.1)) [] (by simpa using hi),
      List.getElem_map] at h1
    rw [h1, List.getD_eq_getElem _ _ hi, ← he]
    rfl
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have h1 := hbits i hi
    rw [List.getD_eq_getElem _ _ hi] at h1
    rw [hgen, h1]

/-- **A passing vertex has one of the three models.** -/
theorem exists_of_smallKindTest
    {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    (hχ : IsCodeParity c χ) {v : Fin c.1.toGraphCode.numVertices} {κ : SmallCert}
    (h : smallKindTest c v κ = true) :
    c.isSmall v = true ∧ (c.kind v).2.1 = none ∧
      ∃ mk, MarkedCode.IsMarkOf _ (c.1.endWords ((v : ℕ), 0)) mk ∧ mk.Injective ∧
        IsSmallModel c χ v mk := by
  simp only [smallKindTest, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hs, hf⟩, hkr⟩, hM⟩ := h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨e, hlen, hwords, hbits, -⟩ := exists_of_modelTest hχ hM
  refine ⟨hs, hf, ?_⟩
  have hsq : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  cases b <;> cases hr : (c.1.endWords ((v : ℕ), 0)).1
  · -- a cusp
    have hk : decide ((c.kind v).2.2 = some true) = false := by simp [hb]
    generalize hG : smallModel (decide ((c.kind v).2.2 = some true)) (c.1.endWords ((v : ℕ), 0)).1
      = M at e hlen hwords hbits
    rw [hk, hr] at hG
    subst hG
    obtain ⟨ι, h0, h1, hinj, hcusp⟩ := exists_isMirroredCusp_listed
    let f : TorusEnd →* listedGroup (c.1.toGraphCode.vertex v) := e.toMonoidHom.comp ι
    have hrange : f.range = ι.range.map e.toMonoidHom := MonoidHom.range_comp _ _
    have hcusp' : IsMirroredCusp f.range (e (listedVal _ [(2, true)])) := hrange ▸ hcusp.map e
    have hfinj : Function.Injective f := e.injective.comp hinj
    have hw0 := hwords 0 (by decide)
    have hw1 := hwords 1 (by decide)
    simp only [smallModel, smallTargets, hk, cond_false, EndWords.gens, hr, Bool.or_self,
      List.append_nil, List.getD_cons_zero, List.getD_cons_succ] at hw0 hw1
    refine ⟨.inl f, ⟨hr, ?_, ?_⟩, hfinj, Or.inr (Or.inl ⟨by simp [PieceCode.isCusp, hb, hr],
      f, _, rfl, hfinj, hcusp', fun x => ?_⟩)⟩
    · exact (congrArg e h0).trans hw0
    · exact (congrArg e h1).trans hw1
    · have hb0 := hbits (0, false) (by simp [smallModel])
      have hb1 := hbits (1, false) (by simp [smallModel])
      have hb2 := hbits (2, true) (by simp [smallModel])
      have hin : ∀ y, χ (c.1.toGraphCode.incl v (f y)) = 1 := fun y => by
        rw [Fibred.torusEnd_eq y, map_mul, map_zpow, map_zpow,
          show f firstVec = e (listedVal _ [(0, true)]) from congrArg e h0,
          show f secondVec = e (listedVal _ [(1, true)]) from congrArg e h1,
          map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, hb0, hb1]
        simp [parityVal]
      refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => hy ▸ hin y⟩
      by_contra hout
      obtain ⟨y, hy⟩ := mul_inv_mem_of_index_two hcusp'.index_eq hcusp'.not_mem hout
      have hval := congrArg (fun z => χ (c.1.toGraphCode.incl v z)) hy
      simp only [map_mul, map_inv, hin, hx, hb2, one_mul] at hval
      exact absurd hval (by decide)
  · -- a Moebius vertex
    have hk : decide ((c.kind v).2.2 = some true) = false := by simp [hb]
    generalize hG : smallModel (decide ((c.kind v).2.2 = some true)) (c.1.endWords ((v : ℕ), 0)).1
      = M at e hlen hwords hbits
    rw [hk, hr] at hG
    subst hG
    obtain ⟨ι, h0, h1, h2, hmoeb⟩ := exists_isMoebiusVertex_listed
    let f : AnnulusEnd →* listedGroup (c.1.toGraphCode.vertex v) := e.toMonoidHom.comp ι
    have hmoeb' : IsMoebiusVertex f (e (listedVal _ [(0, true)])) := hmoeb.map e
    have hw0 := hwords 0 (by decide)
    have hw1 := hwords 1 (by decide)
    have hw2 := hwords 2 (by decide)
    have hw3 := hwords 3 (by decide)
    simp only [smallModel, smallTargets, hk, cond_false, cond_true, EndWords.gens, hr,
      Bool.false_or, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ] at hlen hw0 hw1 hw2 hw3
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.1 (show (c.kind v).1.length = 1 by omega)
    rw [hw, List.getD_cons_zero] at hw3
    refine ⟨.inr f, ⟨hr, ?_, ?_, ?_⟩, hmoeb'.injective, Or.inr (Or.inr ⟨hb,
      by simp [PieceCode.isCusp, hr], f, _, rfl, hmoeb', fun i => ?_, w, hw,
      hw3.symm.trans (congrArg e h1.symm)⟩)⟩
    · exact (congrArg e (h0.trans (listedVal_append _ _).symm)).trans hw0
    · exact (congrArg e h1).trans hw1
    · exact (congrArg e h2).trans hw2
    · have hb1 := hbits (1, true) (by simp [smallModel])
      have hr0 : χ (c.1.toGraphCode.incl v (f (1, sr 0))) = parityVal true :=
        (congrArg (fun z => χ (c.1.toGraphCode.incl v (e z))) h1).trans hb1
      obtain ⟨k, hk2, hik⟩ := exists_isConj_sr i
      have hconj : IsConj (f (1, sr i)) (f (1, sr 0)) := by
        refine (f.comp (MonoidHom.inr _ _)).map_isConj hik |>.trans ?_
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · rw [Nat.cast_zero]
          exact IsConj.refl _
        · simpa [pairMap] using (hmoeb'.isConj_reflection (-1)).symm
      obtain ⟨u, hu⟩ := isConj_iff.1 hconj
      intro hone
      have hval := congrArg (fun z => χ (c.1.toGraphCode.incl v z)) hu
      simp only [map_mul, map_inv, hone, hr0, mul_one, mul_inv_cancel] at hval
      exact absurd hval (by decide)
  · -- a Klein vertex
    have hk : decide ((c.kind v).2.2 = some true) = true := by simp [hb]
    generalize hG : smallModel (decide ((c.kind v).2.2 = some true)) (c.1.endWords ((v : ℕ), 0)).1
      = M at e hlen hwords hbits
    rw [hk, hr] at hG
    subst hG
    obtain ⟨ι, h0, h1, hklein⟩ := exists_isKleinVertex_listed
    let f : TorusEnd →* listedGroup (c.1.toGraphCode.vertex v) := e.toMonoidHom.comp ι
    have hrange : f.range = ι.range.map e.toMonoidHom := MonoidHom.range_comp _ _
    have ha : f firstVec = e (listedVal _ [(0, true)]) := congrArg e h0
    have ht : f secondVec = e (listedVal _ [(1, true)]) * e (listedVal _ [(1, true)]) :=
      (congrArg e h1).trans (map_mul e _ _)
    have hklein' : IsKleinVertex f.range (e (listedVal _ [(0, true)]))
        (e (listedVal _ [(1, true)])) := hrange ▸ hklein.map e
    have hw0 := hwords 0 (by decide)
    have hw1 := hwords 1 (by decide)
    simp only [smallModel, smallTargets, hk, cond_true, EndWords.gens, hr, cond_false, Bool.true_or,
      List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.getD_cons_zero,
      List.getD_cons_succ] at hlen hw0 hw1
    refine ⟨.inl f, ⟨hr, ?_, ?_⟩, hklein'.injective ha ht, Or.inl ⟨hb,
      List.eq_nil_of_length_eq_zero (by omega), f, _, _, rfl, hklein', ha, ht, fun x => ?_⟩⟩
    · exact (congrArg e h0).trans hw0
    · exact (congrArg e (h1.trans (listedVal_append _ _).symm)).trans hw1
    · have hb0 := hbits (0, false) (by simp [smallModel])
      have hb1 := hbits (1, false) (by simp [smallModel])
      have hall : ((χ.comp (c.1.toGraphCode.incl v)).comp e.toMonoidHom) = 1 := by
        refine MonoidHom.eq_of_eqOn_dense (Exact.closure_generators kleinPresentation) ?_
        rintro _ ⟨k, hk, rfl⟩
        have hk : k < 2 := hk
        interval_cases k
        · exact hb0
        · exact hb1
      simpa using DFunLike.congr_fun hall (e.symm x)
  · simp [hb, hr] at hkr

/-- A small vertex has one end, and it is glued. -/
theorem gluedVertex_ends (hc : c.isStandard = true) {v : Fin c.1.toGraphCode.numVertices}
    (hs : c.isSmall v = true)
    {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))} :
    (c.markedVertex χ m v).ends = [c.1.endNumber (v, 0)] ∧
      c.1.endNumber (v, 0) ∈ c.1.gluedEnds ∧
      (c.gluedVertex χ m v).ends = [c.1.endNumber (v, 0)] := by
  have hone := PieceCode.numEnds_of_isSmall hc hs
  have hends : (c.markedVertex χ m v).ends = [c.1.endNumber (v, 0)] := by
    simp [PieceCode.markedVertex, hone, List.range_one]
  obtain ⟨hwf, -, hsmall, -⟩ := PieceCode.isStandard_iff.1 hc
  have h := hsmall v (by simpa [GraphCode.numVertices, MarkedCode.toGraphCode] using v.2)
  simp only [PieceCode.smallTest, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, List.mem_range] at h
  obtain ⟨-, k, hk, hkv, -⟩ := h
  rw [List.getD_eq_getElem _ _ hk] at hkv
  obtain ⟨p, hp⟩ := (PieceCode.mem_darts_iff _).1 (List.getElem_mem hk)
  have hmem := PieceCode.endNumber_mem_gluedEnds p
  obtain ⟨d, hd, hor⟩ := List.mem_flatMap.1 (List.getElem_mem hk)
  obtain ⟨hi, hj, -⟩ := MarkedCode.glueTest_iff.1 ((MarkedCode.isWellFormed_iff.1 hwf).2.1 d hd)
  have hzero : ((c.darts[k]).1.1) = ((v : ℕ), 0) := by
    refine Prod.ext hkv ?_
    have : (c.darts[k]).1.1.2 < c.1.numEnds (c.darts[k]).1.1.1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hor
      rcases hor with hor | hor <;> rw [hor]
      · exact hi
      · exact hj
    rw [hkv, hone] at this
    omega
  rw [hp, hzero] at hmem
  exact ⟨hends, hmem, by simp [PieceCode.gluedVertex, hends, hmem]⟩

section Computability

open Primrec

/-- The parity of a shifted word in a presented graph code is primitive recursive. -/
theorem primrec_shiftedParity {α : Type} [Primcodable α] {G : α → GraphCode} {B : α → List Bool}
    {V : α → ℕ} {W : α → GenWord} (hG : Primrec G) (hB : Primrec B) (hV : Primrec V)
    (hW : Primrec W) : Primrec fun a =>
      LowDimensionalTopology.wordParity (G a).presentation.1 (B a) ((G a).vertexWord (V a) (W a)) := by
  have hn : Primrec fun a => (G a).presentation.1 :=
    fst.comp (GraphCode.primrec_presentation.comp hG)
  have hv : Primrec fun a => (G a).vertexWord (V a) (W a) :=
    GraphCode.primrec_vertexWord.comp
      (g := fun a => (G a, V a, W a)) (hG.pair (hV.pair hW))
  exact PieceCode.primrec_wordParity.comp
    (g := fun a => ((G a).presentation.1, B a, (G a).vertexWord (V a) (W a)))
    (hn.pair (hB.pair hv))

/-- The parity at a vertex is primitive recursive. -/
theorem primrec_vertexBit :
    Primrec fun q : (PieceCode × ℕ) × GenWord => vertexBit q.1.1 q.1.2 q.2 :=
  primrec_shiftedParity (α := (PieceCode × ℕ) × GenWord)
    (G := fun q => q.1.1.1.toGraphCode) (B := fun q => q.1.1.2.1) (V := fun q => q.1.2)
    (W := fun q => q.2) (MarkedCode.primrec_toGraphCode.comp (fst.comp (fst.comp fst)))
    (fst.comp (snd.comp (fst.comp fst))) (snd.comp fst) snd

/-- The test against a computed model is primitive recursive. -/
theorem primrec_modelTest {α : Type} [Primcodable α] {C : α → PieceCode} {V : α → ℕ}
    {M : α → SmallModelData} {W : α → List GenWord} {K : α → SmallCert} (hC : Primrec C)
    (hV : Primrec V) (hM : Primrec M) (hW : Primrec W) (hK : Primrec K) :
    Primrec fun a => modelTest (C a) (V a) (M a) (W a) (K a) := by
  have hQ : Primrec fun a => (C a).1.toGraphCode.vertex (V a) :=
    GraphCode.primrec_vertex.comp (MarkedCode.primrec_toGraphCode.comp (fst.comp hC)) hV
  have hf : Primrec fun a => (K a).1.1.1.1 := fst.comp (fst.comp (fst.comp (fst.comp hK)))
  have hiso : Primrec fun a => isoTest (M a).1 ((C a).1.toGraphCode.vertex (V a)) (K a).1 :=
    (primrec_isoTest.comp (((fst.comp hM).pair hQ).pair (fst.comp hK)) :)
  have hus : Primrec fun a => (M a).2.1.map (substitute (K a).1.1.1.1) :=
    list_map (fst.comp (snd.comp hM)) (primrec_substitute.comp (hf.comp fst) snd).to₂
  have hconj : Primrec fun a => conjImagesTest ((C a).1.toGraphCode.vertex (V a))
      ((M a).2.1.map (substitute (K a).1.1.1.1)) (W a) (K a).2 :=
    (primrec_conjImagesTest.comp ((hQ.pair (hus.pair hW)).pair (snd.comp hK)) :)
  have hp : Primrec fun z : α × ℕ => (M z.1).2.2.getD z.2 (0, false) :=
    (list_getD _).comp (snd.comp (snd.comp (hM.comp fst))) snd
  have hbit : Primrec₂ fun (a : α) (i : ℕ) => decide
      (vertexBit (C a) (V a) ((K a).1.1.1.1.getD ((M a).2.2.getD i (0, false)).1 []) =
        ((M a).2.2.getD i (0, false)).2) :=
    ((Primrec.eq.comp (primrec_vertexBit.comp (((hC.comp fst).pair (hV.comp fst)).pair
      ((list_getD []).comp (hf.comp fst) (fst.comp hp)))) (snd.comp hp)).decide :)
  exact Primrec.and.comp (Primrec.and.comp hiso hconj)
    (NormalSurfaces.Conjugacy.primrec_all_range (list_length.comp (snd.comp (snd.comp hM))) hbit)

/-- The test of a small vertex is primitive recursive. -/
theorem primrec_smallKindTest :
    Primrec fun q : (PieceCode × ℕ) × SmallCert => smallKindTest q.1.1 q.1.2 q.2 := by
  let α := (PieceCode × ℕ) × SmallCert
  have hk : Primrec fun q : α => q.1.1.kind q.1.2 :=
    PieceCode.primrec_kind.comp (fst.comp fst) (snd.comp fst)
  have hklein : Primrec fun q : α => decide ((q.1.1.kind q.1.2).2.2 = some true) :=
    (Primrec.eq.comp (snd.comp (snd.comp hk)) (const (some true))).decide
  have hright : Primrec fun q : α => (q.1.1.1.endWords (q.1.2, 0)).1 :=
    fst.comp (MarkedCode.primrec_endWords.comp (fst.comp (fst.comp fst))
      ((snd.comp fst).pair (const 0)))
  have hM : Primrec fun q : α =>
      smallModel (decide ((q.1.1.kind q.1.2).2.2 = some true)) (q.1.1.1.endWords (q.1.2, 0)).1 :=
    Primrec.cond hklein (const _) (Primrec.cond hright (const _) (const _))
  have hsmall : Primrec fun q : α => q.1.1.isSmall q.1.2 :=
    option_isSome.comp (snd.comp (snd.comp hk))
  have hnone : Primrec fun q : α => (q.1.1.kind q.1.2).2.1.isNone :=
    (Primrec.not.comp (option_isSome.comp (fst.comp (snd.comp hk)))).of_eq
      fun _ => Option.not_isSome _
  have hgens : Primrec fun q : α => (q.1.1.1.endWords (q.1.2, 0)).gens :=
    (Primrec.cond fst
      (list_cons.comp (fst.comp snd) (list_cons.comp (fst.comp (snd.comp snd))
        (list_cons.comp (snd.comp (snd.comp snd)) (const []))))
      (list_cons.comp (fst.comp snd) (list_cons.comp (fst.comp (snd.comp snd)) (const [])))
      : Primrec fun w : EndWords => w.gens).comp
      (MarkedCode.primrec_endWords.comp (fst.comp (fst.comp fst))
        ((snd.comp fst).pair (const 0)))
  have hW : Primrec fun q : α => smallTargets q.1.1 q.1.2
      (decide ((q.1.1.kind q.1.2).2.2 = some true)) (q.1.1.1.endWords (q.1.2, 0)).1 :=
    list_append.comp hgens
      (Primrec.cond (Primrec.or.comp hklein hright) (fst.comp hk) (const []))
  have hmodel : Primrec fun q : α => modelTest q.1.1 q.1.2
      (smallModel (decide ((q.1.1.kind q.1.2).2.2 = some true)) (q.1.1.1.endWords (q.1.2, 0)).1)
      (smallTargets q.1.1 q.1.2 (decide ((q.1.1.kind q.1.2).2.2 = some true))
        (q.1.1.1.endWords (q.1.2, 0)).1) q.2 :=
    primrec_modelTest (α := α) (fst.comp fst) (snd.comp fst) hM hW snd
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hsmall hnone)
    (Primrec.not.comp (Primrec.and.comp hklein hright))) hmodel

end Computability

/-- **The kind of small vertices.** -/
def smallKind : KindTest SmallCert where
  test := smallKindTest
  primrec_test := primrec_smallKindTest
  exists_mark c v κ hc h i hi := by
    obtain ⟨χ, hχ⟩ := PieceCode.exists_parityHom (PieceCode.isStandard_iff.1 hc).2.1
    obtain ⟨hs, -, mk, hmk, hinj, -⟩ := exists_of_smallKindTest hχ h
    obtain rfl : i = 0 := by
      rw [PieceCode.numEnds_of_isSmall hc hs] at hi
      omega
    exact ⟨mk, hmk, hinj⟩
  sound c χ m v κ hc hχ hm _ h := by
    obtain ⟨hs, hf, mk, hmk, -, hmodel⟩ := exists_of_smallKindTest hχ h
    have hi : ((v : ℕ), 0).2 < c.1.numEnds v := by simp [PieceCode.numEnds_of_isSmall hc hs]
    obtain rfl : mk = m ((v : ℕ), 0) := hmk.unique (hm ((v : ℕ), 0) hi).1
    obtain ⟨hends, hglued, hgends⟩ := gluedVertex_ends (χ := χ) (m := m) hc hs
    have hmark : (c.markedVertex χ m v).mark (c.1.endNumber (v, 0)) = m ((v : ℕ), 0) :=
      PieceCode.mark_endNumber v 0
    have hfib : (c.gluedVertex χ m v).fibre = 1 := by
      simp [PieceCode.gluedVertex, PieceCode.markedVertex, hf]
    have hclosed : (∀ e ∈ (c.markedVertex χ m v).ends, e ∉ c.1.gluedEnds) →
        (c.markedVertex χ m v).parity = 1 → ∀ A : Subgroup (listedGroup (c.1.toGraphCode.vertex v)),
          (∀ a ∈ A, ∀ g, g * a * g⁻¹ ∈ A) → (∀ a ∈ A, ∀ b ∈ A, Commute a b) → A = ⊥ :=
      fun hall => absurd hglued (hall _ (by simp [hends]))
    have hpair : ∀ {p : Prop}, (∀ e ∈ (c.markedVertex χ m v).ends, e ∉ c.1.gluedEnds) → p :=
      fun hall => absurd hglued (hall _ (by simp [hends]))
    rcases hmodel with ⟨hb, -, ι, a, t, hι, hK, ha, ht, hpar⟩ | ⟨hcusp, ι, r, hι, hinj, hC, hpar⟩ |
      ⟨hb, hncusp, ι, g, hι, hM, hodd, -⟩
    · refine ⟨isStandardVertex_klein hK ha ht hs hfib hgends (hmark.trans hι) hpar, ⟨?_, ?_⟩,
        fun hcu => absurd hcu (by simp [PieceCode.isCusp, hb]),
        fun _ => hasAllMirrors_of_parity_eq_one hpar,
        fun _ x _ hx => absurd (hpar x) hx, hclosed, fun hall => hpair hall⟩
      · simp [hf]
      · intro _ z hz x y
        rw [hι] at hz ⊢
        have hval : ∀ p : ℤ × ℤ, coordVal (.inl ι) p = a ^ p.1 * (t * t) ^ p.2 := fun p => by
          simp only [coordVal]
          rw [Fibred.torusEnd_eq (Multiplicative.ofAdd ![p.1, p.2]), map_mul, map_zpow, map_zpow,
            ha, ht]
          simp
        rw [hval, hval]
        have hmem := mul_inv_mem_of_index_two hK.index_eq hK.not_mem hz
        have hP : a ^ (-x) * (t * t) ^ y ∈ ι.range := (hK.basis.mem_iff _).2 ⟨_, _, rfl⟩
        calc z * (a ^ x * (t * t) ^ y) * z⁻¹
            = z * t⁻¹ * (t * (a ^ x * (t * t) ^ y) * t⁻¹) * (z * t⁻¹)⁻¹ := by group
          _ = _ := by
            rw [hK.conj_apply, (hK.basis.commute_of_mem hmem hP).eq, mul_inv_cancel_right]
    · refine ⟨isStandardVertex_cusp hC hinj hs hfib hgends (hmark.trans hι) hpar, ⟨?_, ?_⟩,
        fun _ => ⟨ι, r, hι, hinj, hC, hpar⟩, fun h' => absurd hcusp (by simp [h']),
        fun h' => absurd hcusp (by simp [h']), hclosed, fun hall => hpair hall⟩
      · simp [hf]
      · intro hb
        simp [PieceCode.isCusp, hb] at hcusp
    · have hc' : (c.markedVertex χ m v).parity (ι (Multiplicative.ofAdd 1, 1)) = 1 := by
        rw [← hM.sq_eq, map_mul]
        exact (show ∀ a : Multiplicative (ZMod 2), a * a = 1 by decide) _
      refine ⟨isStandardVertex_moebius hM hs hfib hgends (hmark.trans hι) hodd, ⟨?_, ?_⟩,
        fun hcu => absurd hcu (by simp [hncusp]),
        fun _ => hM.hasAllMirrors_of_end (by simp [hends]) (hmark.trans hι),
        fun _ => hM.hasMirrorPlaces hc' (hodd 0), hclosed, fun hall => hpair hall⟩
      · simp [hf]
      · intro hb'
        simp [hb] at hb'

end LowDimensionalTopology.Refuter
