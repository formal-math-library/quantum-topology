/-
The test of horizontal vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.AllMirrors
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.MirrorPlaces
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Presentation
import Canon.Lemmas.LowDimensionalTopology.Fibred.OddElements
import Canon.Lemmas.LowDimensionalTopology.GraphCode.WitnessTests
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.HorizontalStandard
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexTest

/-!
# The kind of horizontal vertices

A certificate of a horizontal vertex gives the base, an isomorphism of its presentation with that
of the model, conjugators at the ends and the mirrors, and derivations for the fibre.  A passing
vertex has all its ends glued and is a horizontal vertex, so it is tested.

## Main definitions

* `LowDimensionalTopology.Refuter.horizontalTest`, `LowDimensionalTopology.Refuter.horizontalKind`.

## Main results

* `LowDimensionalTopology.Refuter.exists_horizontalModel_of_test`.
* `LowDimensionalTopology.Refuter.isHorizontalVertex_of_test`, `LowDimensionalTopology.Refuter.primrec_horizontalTest`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred DihedralGroup
open NormalSurfaces.Conjugacy (GenWord)
open LowDimensionalTopology.Sol (eval gen)

noncomputable section

-- The types of certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- A certificate of a horizontal vertex: the base with the isomorphism, the conjugators at the
ends and the mirrors, the derivations for the fibre and its coordinates. -/
abbrev HorizontalCert : Type :=
  ((Bool × ℕ) × IsoCert) × (List (GenWord × List Derivation) × List (GenWord × Derivation)) ×
    (Derivation × List Derivation)

/-- The base is large. -/
def horizontalShapeTest (b : Bool × ℕ) (n : ℕ) : Bool :=
  decide (0 < n) &&
    bif b.1 then decide (0 < b.2) || decide (3 ≤ n)
    else decide (0 < b.2) && (decide (2 ≤ b.2) || decide (2 ≤ n))

/-- The images of the generators of a vertex have their parities. -/
def horizontalParityTest (c : PieceCode) (v : ℕ) (Q : Presentation) (f : List GenWord) : Bool :=
  (List.range (c.1.toGraphCode.vertex v).1).all fun k =>
    decide (wordParity c.1.toGraphCode.presentation.1 c.2.1
        (c.1.toGraphCode.vertexWord v [(k, true)]) = wordParity Q.1 [true, true] (f.getD k []))

/-- An end is glued and marked by a conjugate of the end at its circle. -/
def horizontalEndTest (c : PieceCode) (v : ℕ) (Q : Presentation) (f : List GenWord)
    (qs : List (GenWord × List Derivation)) (i : ℕ) : Bool :=
  (c.1.endWords (v, i)).1 && decide (c.1.gluedEnds.idxOf (c.1.endNumber (v, i)) <
      c.1.gluedEnds.length) &&
    conjImagesTest Q [[(i + 2, true)], [(0, true)], [(1, true)]]
      ((c.1.endWords (v, i)).gens.map (substitute f)) (qs.getD i ([], []))

/-- The mirrors are those of the model. -/
def horizontalMirrorTest (c : PieceCode) (v : ℕ) (ε : Bool) (Q : Presentation) (f : List GenWord)
    (qs : List (GenWord × Derivation)) : Bool :=
  decide ((c.kind v).1.length = numMirrors ε) && (List.range (c.kind v).1.length).all fun k =>
    conjTest Q (substitute f ((c.kind v).1.getD k [])) [(k, true)] (qs.getD k ([], []))

/-- The fibre has the listed coordinates at an end. -/
def horizontalCoordTest (c : PieceCode) (v : ℕ) (ds : List Derivation) (i : ℕ) : Bool :=
  isTrivialWord (c.1.toGraphCode.vertex v)
    (FreeGroup.zpowWord (c.1.endWords (v, i)).2.1 (c.fibreCoord (v, i)).1 ++
      FreeGroup.zpowWord ((c.1.endWords (v, i)).2.2.1 ++ (c.1.endWords (v, i)).2.2.2)
        (c.fibreCoord (v, i)).2 ++
      FreeGroup.invRev ((c.kind v).2.1.getD ([], [])).1)
    (ds.getD i [])

/-- The presentation of the model of a certificate at a vertex. -/
abbrev modelPresentation (c : PieceCode) (v : ℕ) (κ : HorizontalCert) : Presentation :=
  horizontalPresentation κ.1.1.1 κ.1.1.2 (c.1.numEnds v)

/-- The images of the generators in a certificate. -/
abbrev modelImages (κ : HorizontalCert) : List GenWord := κ.1.2.1.1.1

/-- **The test of a horizontal vertex.** -/
def horizontalTest (c : PieceCode) (v : ℕ) (κ : HorizontalCert) : Bool :=
  (!c.isSmall v && horizontalShapeTest κ.1.1 (c.1.numEnds v)) &&
    isoTest (c.1.toGraphCode.vertex v) (modelPresentation c v κ) κ.1.2 &&
    horizontalParityTest c v (modelPresentation c v κ) (modelImages κ) &&
    ((List.range (c.1.numEnds v)).all fun i =>
      horizontalEndTest c v (modelPresentation c v κ) (modelImages κ) κ.2.1.1 i &&
        horizontalCoordTest c v κ.2.2.2 i) &&
    horizontalMirrorTest c v κ.1.1.1 (modelPresentation c v κ) (modelImages κ) κ.2.1.2 &&
    isTrivialWord (modelPresentation c v κ)
      (substitute (modelImages κ) ((c.kind v).2.1.getD ([], [])).1 ++
        FreeGroup.invRev [(0, true), (1, true)]) κ.2.2.1

/-- The shape test says that the base is large. -/
theorem horizontalShapeTest_iff {b : Bool × ℕ} {n : ℕ} :
    horizontalShapeTest b n = true ↔
      SeifertBordered.IsLarge b.1 b.2 n (Fin.elim0 : Fin 0 → ℕ) := by
  obtain ⟨ε, g⟩ := b
  constructor
  · intro h
    cases ε <;> simp [horizontalShapeTest] at h <;>
      exact ⟨h.1, fun i => i.elim0, fun e => by simp_all, fun e e' => by simp_all,
        fun e e' => by simp_all, fun _ _ _ e => absurd e (by decide)⟩
  · intro h
    have h1 := h.bordered
    cases ε
    · have := h.crosscap rfl
      have := h.projective rfl
      simp [horizontalShapeTest]
      omega
    · have := h.sphere rfl
      simp [horizontalShapeTest]
      omega

/-- The parity of the model on a word of the letters. -/
theorem parity_eval_horizontalLetter (ε : Bool) (g n : ℕ) (w : GenWord) :
    horizontalParity (eval (horizontalLetter ε g n) w) =
      parityVal (wordParity (horizontalPresentation ε g n).1 [true, true] w) := by
  rw [← PieceCode.lift_parityVal, eval]
  refine DFunLike.congr_fun (FreeGroup.ext_hom
    (horizontalParity.comp (FreeGroup.lift (horizontalLetter ε g n))) _ fun k => ?_) _
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    horizontalParity_apply]
  match k with
  | 0 => simp [horizontalLetter, horizontalPresentation, parityVal, dihedralParity]; rfl
  | 1 => simp [horizontalLetter, horizontalPresentation, parityVal, dihedralParity]; rfl
  | k + 2 =>
    rw [horizontalLetter]
    split <;> simp [parityVal]

variable {c : PieceCode} {v : Fin c.1.toGraphCode.numVertices} {κ : HorizontalCert}

/-- **A passing certificate gives the isomorphism with the model** that the test describes. -/
theorem exists_horizontalModel_of_test (h : horizontalTest c v κ = true) :
    c.isSmall v = false ∧
      SeifertBordered.IsLarge κ.1.1.1 κ.1.1.2 (c.1.numEnds v) (Fin.elim0 : Fin 0 → ℕ) ∧
      ∃ e : listedGroup (c.1.toGraphCode.vertex v) ≃*
          HorizontalGroup κ.1.1.1 κ.1.1.2 (c.1.numEnds v),
        (∀ k < (c.1.toGraphCode.vertex v).1,
          horizontalParity (e (listedVal _ [(k, true)])) = parityVal (wordParity
            c.1.toGraphCode.presentation.1 c.2.1 (c.1.toGraphCode.vertexWord v [(k, true)]))) ∧
        (∀ i : Fin (c.1.numEnds v), (c.1.endWords (v, i)).1 = true ∧
          c.1.endNumber ((v : ℕ), (i : ℕ)) ∈ c.1.gluedEnds ∧
          (∃ x, e (listedVal _ (c.1.endWords (v, i)).2.1) =
              x * horizontalEnd i annulusGen * x⁻¹ ∧
            e (listedVal _ (c.1.endWords (v, i)).2.2.1) =
              x * horizontalEnd i (1, sr 0) * x⁻¹ ∧
            e (listedVal _ (c.1.endWords (v, i)).2.2.2) =
              x * horizontalEnd i (1, sr 1) * x⁻¹) ∧
          listedVal _ (c.1.endWords (v, i)).2.1 ^ (c.fibreCoord (v, i)).1 *
              (listedVal _ (c.1.endWords (v, i)).2.2.1 *
                listedVal _ (c.1.endWords (v, i)).2.2.2) ^ (c.fibreCoord (v, i)).2 =
            listedVal (c.1.toGraphCode.vertex v) ((c.kind v).2.1.getD ([], [])).1) ∧
        (c.kind v).1.length = numMirrors κ.1.1.1 ∧
        (∀ k < numMirrors κ.1.1.1,
          IsConj (e (listedVal _ ((c.kind v).1.getD k []))) (horizontalMirror k)) ∧
        e (listedVal _ ((c.kind v).2.1.getD ([], [])).1) = horizontalFibre := by
  simp only [horizontalTest, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hsmall, hshape⟩, hiso⟩, hpar⟩, hends⟩, hmir⟩, hfib⟩ := h
  obtain ⟨e₁, he₁⟩ := exists_mulEquiv_of_isoTest hiso
  obtain ⟨e₂, he₂⟩ := exists_presentationEquiv κ.1.1.1 κ.1.1.2 (c.1.numEnds v)
  have he : ∀ w, (e₁.trans e₂) (listedVal _ w) =
      eval (horizontalLetter κ.1.1.1 κ.1.1.2 (c.1.numEnds v)) (substitute (modelImages κ) w) :=
    fun w => by rw [MulEquiv.trans_apply, he₁, he₂]
  refine ⟨hsmall, horizontalShapeTest_iff.1 hshape, e₁.trans e₂, fun k hk => ?_, fun i => ?_,
    ?_, fun k hk => ?_, ?_⟩
  · simp only [horizontalParityTest, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hpar
    rw [he, parity_eval_horizontalLetter, hpar k hk]
    simp [substitute]
  · obtain ⟨hend, hcoord⟩ := hends i i.2
    simp only [horizontalEndTest, Bool.and_eq_true, decide_eq_true_eq] at hend
    obtain ⟨⟨hann, hglue⟩, hconj⟩ := hend
    refine ⟨hann, List.idxOf_lt_length_iff.1 hglue, ?_, ?_⟩
    · obtain ⟨l0, l1, l2⟩ := horizontalEnd_letters (ε := κ.1.1.1) (g := κ.1.1.2) i
      have hv := fun (k : ℕ) (hk : k < 3) => congrArg e₂
        (listedVal_of_conjImagesTest hconj (i := k) (by simpa using hk))
      simp only [EndWords.gens, hann, cond_true, List.map_cons, List.map_nil, map_mul, map_inv,
        he₂] at hv
      refine ⟨eval (horizontalLetter κ.1.1.1 κ.1.1.2 (c.1.numEnds v))
        (κ.2.1.1.getD i ([], [])).1, ?_, ?_, ?_⟩
      · rw [he, l0]; exact hv 0 (by norm_num)
      · rw [he, l1]; exact hv 1 (by norm_num)
      · rw [he, l2]; exact hv 2 (by norm_num)
    · simp only [horizontalCoordTest] at hcoord
      have h1 := eq_one_of_isTrivialWord hcoord
      simpa only [listedVal_append, listedVal_invRev, mul_inv_eq_one, listedVal_zpowWord] using h1
  · simp only [horizontalMirrorTest, Bool.and_eq_true, decide_eq_true_eq] at hmir
    exact hmir.1
  · simp only [horizontalMirrorTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hmir
    have h2 := e₂.toMonoidHom.map_isConj (isConj_of_conjTest (hmir.2 k (hmir.1 ▸ hk)))
    simp only [MulEquiv.coe_toMonoidHom, he₂] at h2
    rw [he, ← eval_horizontalLetter_mirror (hk.trans_le (by cases κ.1.1.1 <;> simp))]
    exact h2
  · have h1 := congrArg e₂ (eq_one_of_isTrivialWord hfib)
    rw [he₂, map_one, Sol.eval_append, Sol.eval_invRev, mul_inv_eq_one,
      eval_horizontalLetter_fibre] at h1
    rw [he, h1]

/-- The mark that a passing certificate gives at an end. -/
theorem exists_mark_of_horizontalTest (h : horizontalTest c v κ = true) {i : ℕ}
    (hi : i < c.1.numEnds v) :
    ∃ m : MarkedEnd (listedGroup (c.1.toGraphCode.vertex v)),
      MarkedCode.IsMarkOf _ (c.1.endWords (v, i)) m ∧ m.Injective := by
  obtain ⟨-, hL, e, -, hends, -⟩ := exists_horizontalModel_of_test h
  obtain ⟨hann, -, ⟨x, h0, h1, h2⟩, -⟩ := hends ⟨i, hi⟩
  refine ⟨.inr (e.symm.toMonoidHom.comp
    ((MulAut.conj x).toMonoidHom.comp (horizontalEnd ⟨i, hi⟩))),
    ⟨hann, e.injective ?_, e.injective ?_, e.injective ?_⟩,
    e.symm.injective.comp ((MulAut.conj x).injective.comp (injective_horizontalEnd hL _))⟩
  · simpa using h0.symm
  · simpa using h1.symm
  · simpa using h2.symm

variable {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}

/-- **A passing vertex is a horizontal vertex**, its ends in their order and all glued, and its
fibre as listed. -/
theorem isHorizontalVertex_of_test (hχ : IsCodeParity c χ) (hm : c.1.HasMarks m)
    (h : horizontalTest c v κ = true) :
    c.isSmall v = false ∧ (c.markedVertex χ m v).ends ⊆ c.1.gluedEnds ∧ c.HasKindData m v ∧
      ∃ e, IsHorizontalVertex (c.markedVertex χ m v) κ.1.1.1 κ.1.1.2 (c.1.numEnds v)
        (c.markedVertex χ m v).ends (c.markedVertex χ m v).mirrors e := by
  obtain ⟨hsmall, hL, e, hpar, hends, hlen, hmir, hfib⟩ := exists_horizontalModel_of_test h
  have hmark : ∀ i : Fin (c.1.numEnds v), ∃ μ, m ((v : ℕ), (i : ℕ)) = .inr μ ∧
      μ annulusGen = listedVal _ (c.1.endWords (v, i)).2.1 ∧
      μ (1, sr 0) = listedVal _ (c.1.endWords (v, i)).2.2.1 ∧
      μ (1, sr 1) = listedVal _ (c.1.endWords (v, i)).2.2.2 := fun i => by
    have h' := (hm ((v : ℕ), (i : ℕ)) i.2).1
    rcases hmi : m ((v : ℕ), (i : ℕ)) with μ | μ <;> rw [hmi] at h'
    · exact absurd (hends i).1 (by simp [h'.1])
    · exact ⟨μ, rfl, h'.2⟩
  refine ⟨hsmall, ?_, ⟨fun f hf i hi => ?_, fun hk => ?_⟩, e, ?_⟩
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
    exact (hends ⟨i, List.mem_range.1 hi⟩).2.1
  · obtain ⟨-, -, -, hcoord⟩ := hends ⟨i, hi⟩
    obtain ⟨μ, hμ, w0, w1, w2⟩ := hmark ⟨i, hi⟩
    rw [Option.mem_def] at hf
    rw [hf, Option.getD_some, ← w0, ← w1, ← w2] at hcoord
    rw [hμ, ← hcoord, ← map_mul, ← map_zpow, ← map_zpow, ← map_mul]
    refine congrArg μ (Prod.ext ?_ ?_)
    · simp [annulusGen, ← ofAdd_zsmul]
    · simp only [Prod.snd_mul, Prod.pow_snd, annulusGen, one_zpow, one_mul, sr_mul_sr, sub_zero]
      exact (r_one_zpow _).symm
  · simp [PieceCode.isSmall, hk] at hsmall
  have hget : ∀ i : Fin (c.1.numEnds v),
      (c.markedVertex χ m v).ends.getD i 0 = c.1.endNumber ((v : ℕ), (i : ℕ)) := fun i => by
    rw [List.getD_eq_getElem _ _ (by simp [PieceCode.markedVertex])]
    simp [PieceCode.markedVertex]
  have hmget : ∀ k < (c.kind v).1.length, (c.markedVertex χ m v).mirror
      ((c.markedVertex χ m v).mirrors.getD k 0) = listedVal _ ((c.kind v).1.getD k []) := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by simpa [PieceCode.markedVertex] using hk)]
    simp [PieceCode.markedVertex]
  refine ⟨hL, fun y => ?_, ?_, rfl, by simp [PieceCode.markedVertex], ?_, fun i => ?_, rfl,
    by simp [PieceCode.markedVertex, hlen], ?_, fun k hk => ?_⟩
  · show χ (c.1.toGraphCode.incl v y) = horizontalParity (e y)
    refine DFunLike.congr_fun (Sol.hom_ext_gen (φ := χ.comp (c.1.toGraphCode.incl v))
      (ψ := horizontalParity.comp e.toMonoidHom) fun k hk => ?_) y
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, gen, MulEquiv.coe_toMonoidHom, hpar k hk,
      GraphCode.incl_listedVal, hχ]
  · exact hfib
  · exact List.Nodup.map (fun a b hab => by simpa [MarkedCode.endNumber] using hab)
      List.nodup_range
  · obtain ⟨μ, hμ, w0, w1, w2⟩ := hmark i
    obtain ⟨-, -, ⟨x, h0, h1, h2⟩, -⟩ := hends i
    refine ⟨μ, x, by rw [hget, PieceCode.mark_endNumber]; exact hμ, fun y => ?_⟩
    refine DFunLike.congr_fun (annulusEnd_hom_ext_pair (f := e.toMonoidHom.comp μ)
      (f' := (MulAut.conj x).toMonoidHom.comp (horizontalEnd i)) ?_ ?_ ?_) y
    · change e (μ annulusGen) = x * horizontalEnd i annulusGen * x⁻¹
      rw [w0, h0]
    · change e (μ (1, sr 0)) = x * horizontalEnd i (1, sr 0) * x⁻¹
      rw [w1, h1]
    · change e (μ (1, sr 1)) = x * horizontalEnd i (1, sr 1) * x⁻¹
      rw [w2, h2]
  · exact List.Nodup.map (fun a b hab => by simpa using hab) List.nodup_range
  · rw [hmget k (by rw [hlen]; exact hk)]
    exact hmir k hk

/-- **A passing vertex is tested.** -/
theorem isTestedVertex_of_horizontalTest (hχ : IsCodeParity c χ) (hm : c.1.HasMarks m)
    (h : horizontalTest c v κ = true) : IsTestedVertex c χ m v := by
  obtain ⟨hsmall, hglued, hkind, e, he⟩ := isHorizontalVertex_of_test hχ hm h
  have hcusp : c.isCusp v = false := by
    simp only [PieceCode.isSmall] at hsmall
    simp [PieceCode.isCusp, Option.isSome_eq_false_iff.1 hsmall |> Option.isNone_iff_eq_none.1]
  exact
    { standard := isStandardVertex_horizontal he (by simp [hsmall])
        (List.filter_subset_self _)
      kindData := hkind
      cusp := fun h' => by simp [hcusp] at h'
      allMirrors := fun _ => he.hasAllMirrors he.large.bordered he.large.crosscap
      mirrorPlaces := fun _ => he.hasMirrorPlaces
      closedVertex := fun _ hpar => absurd hpar he.parity_ne_one
      invertedPair := fun hfree => by
        obtain ⟨k, hk⟩ := List.exists_mem_of_length_pos
          (he.length_ends.symm ▸ he.large.bordered : 0 < (c.markedVertex χ m v).ends.length)
        exact absurd (hglued hk) (hfree k hk) }

section Computability

open Primrec NormalSurfaces.Conjugacy

/-- Parities of computed words are primitive recursive. -/
theorem primrec_wordParity_comp {β : Type} [Primcodable β] {N : β → ℕ} {b : β → List Bool}
    {w : β → GenWord} (hN : Primrec N) (hb : Primrec b) (hw : Primrec w) :
    Primrec fun z => wordParity (N z) (b z) (w z) :=
  PieceCode.primrec_wordParity.comp (hN.pair (hb.pair hw))

/-- The test of the shape is primitive recursive. -/
theorem primrec_horizontalShapeTest : Primrec₂ horizontalShapeTest :=
  (Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) snd).decide
    (Primrec.cond (fst.comp fst)
      (Primrec.or.comp (Primrec.nat_lt.comp (Primrec.const 0) (snd.comp fst)).decide
        (Primrec.nat_le.comp (Primrec.const 3) snd).decide)
      (Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) (snd.comp fst)).decide
        (Primrec.or.comp (Primrec.nat_le.comp (Primrec.const 2) (snd.comp fst)).decide
          (Primrec.nat_le.comp (Primrec.const 2) snd).decide)))).to₂

variable {β : Type} [Primcodable β] {C : β → PieceCode} {V : β → ℕ}

/-- Checks of computed derivations are primitive recursive. -/
theorem primrec_isTrivialWord_comp {P : β → Presentation} {w : β → GenWord}
    {d : β → Derivation} (hP : Primrec P) (hw : Primrec w) (hd : Primrec d) :
    Primrec fun z => isTrivialWord (P z) (w z) (d z) :=
  (primrec_isTrivialWord.comp (hP.pair (hw.pair hd))).of_eq fun _ => rfl

/-- Checks of computed isomorphisms are primitive recursive. -/
theorem primrec_isoTest_comp {P Q : β → Presentation} {q : β → IsoCert} (hP : Primrec P)
    (hQ : Primrec Q) (hq : Primrec q) : Primrec fun z => isoTest (P z) (Q z) (q z) :=
  (primrec_isoTest.comp ((hP.pair hQ).pair hq)).of_eq fun _ => rfl

/-- Checks of computed conjugators are primitive recursive. -/
theorem primrec_conjTest_comp {P : β → Presentation} {u w : β → GenWord}
    {q : β → GenWord × Derivation} (hP : Primrec P) (hu : Primrec u) (hw : Primrec w)
    (hq : Primrec q) : Primrec fun z => conjTest (P z) (u z) (w z) (q z) :=
  (primrec_conjTest.comp ((hP.pair (hu.pair hw)).pair hq)).of_eq fun _ => rfl

/-- The graph code of a computed code is primitive recursive. -/
theorem primrec_codeGraph (hC : Primrec C) : Primrec fun z => (C z).1.toGraphCode :=
  MarkedCode.primrec_toGraphCode.comp (fst.comp hC)

/-- The words of a computed end are primitive recursive. -/
theorem primrec_codeEnd (hC : Primrec C) (hV : Primrec V) {I : β → ℕ} (hI : Primrec I) :
    Primrec fun z => (C z).1.endWords (V z, I z) :=
  MarkedCode.primrec_endWords.comp (fst.comp hC) (hV.pair hI)

/-- The fibre of a computed vertex is primitive recursive. -/
theorem primrec_codeFibre (hC : Primrec C) (hV : Primrec V) :
    Primrec fun z => (((C z).kind (V z)).2.1.getD ([], [])) :=
  option_getD.comp (fst.comp (snd.comp (PieceCode.primrec_kind.comp hC hV)))
    (Primrec.const ([], []))

/-- The shifted letters of a computed vertex are primitive recursive. -/
theorem primrec_codeLetter {G : β → GraphCode} (hG : Primrec G) (hV : Primrec V) {K : β → ℕ}
    (hK : Primrec K) : Primrec fun z => (G z).vertexWord (V z) [(K z, true)] :=
  GraphCode.primrec_vertexWord.comp (hG.pair (hV.pair
    (list_cons.comp (hK.pair (Primrec.const true)) (Primrec.const []))))

/-- The test of the parities is primitive recursive. -/
theorem primrec_horizontalParityTest (hC : Primrec C) (hV : Primrec V) {Q : β → Presentation}
    (hQ : Primrec Q) {F : β → List GenWord} (hF : Primrec F) :
    Primrec fun z => horizontalParityTest (C z) (V z) (Q z) (F z) := by
  have hG := primrec_codeGraph hC
  exact primrec_all_range (fst.comp (GraphCode.primrec_vertex.comp hG hV)) (Primrec.eq.comp
    (primrec_wordParity_comp (fst.comp (GraphCode.primrec_presentation.comp (hG.comp fst)))
      (fst.comp (snd.comp (hC.comp fst))) (primrec_codeLetter (hG.comp fst) (hV.comp fst) snd))
    (primrec_wordParity_comp (fst.comp (hQ.comp fst)) (Primrec.const [true, true])
      ((list_getD []).comp (hF.comp fst) snd))).decide.to₂

/-- The test of an end is primitive recursive. -/
theorem primrec_horizontalEndTest (hC : Primrec C) (hV : Primrec V) {Q : β → Presentation}
    (hQ : Primrec Q) {F : β → List GenWord} (hF : Primrec F)
    {qs : β → List (GenWord × List Derivation)} (hqs : Primrec qs) {I : β → ℕ} (hI : Primrec I) :
    Primrec fun z => horizontalEndTest (C z) (V z) (Q z) (F z) (qs z) (I z) := by
  have he := primrec_codeEnd hC hV hI
  have hgl : Primrec fun z => (C z).1.gluedEnds :=
    list_map (MarkedCode.primrec_glues.comp (fst.comp hC)) (fst.comp (fst.comp snd)).to₂
  have hus : Primrec fun z => ([[(I z + 2, true)], [(0, true)], [(1, true)]] : List GenWord) :=
    list_cons.comp (list_cons.comp ((nat_add.comp hI (Primrec.const 2)).pair (Primrec.const true))
      (Primrec.const [])) (Primrec.const _)
  have hvs : Primrec fun z => ((C z).1.endWords (V z, I z)).gens.map (substitute (F z)) :=
    list_map (primrec_endGens.comp he) (primrec_substitute.comp (hF.comp fst) snd).to₂
  exact Primrec.and.comp (Primrec.and.comp (fst.comp he) (Primrec.nat_lt.comp
      (list_idxOf.comp (MarkedCode.primrec_endNumber.comp (fst.comp hC) (hV.pair hI)) hgl)
      (list_length.comp hgl)).decide)
    ((primrec_conjImagesTest.comp ((hQ.pair (hus.pair hvs)).pair
      ((list_getD _).comp hqs hI))).of_eq fun _ => rfl)

/-- The test of the coordinates is primitive recursive. -/
theorem primrec_horizontalCoordTest (hC : Primrec C) (hV : Primrec V)
    {ds : β → List Derivation} (hds : Primrec ds) {I : β → ℕ} (hI : Primrec I) :
    Primrec fun z => horizontalCoordTest (C z) (V z) (ds z) (I z) := by
  have he := primrec_codeEnd hC hV hI
  have hp : Primrec fun z => (C z).fibreCoord (V z, I z) :=
    (list_getD (0, 0)).comp (snd.comp (primrec_codeFibre hC hV)) hI
  exact primrec_isTrivialWord_comp
    (GraphCode.primrec_vertex.comp (primrec_codeGraph hC) hV)
    (list_append.comp (list_append.comp
      (primrec₂_zpowWord.comp (fst.comp (snd.comp he)) (fst.comp hp))
      (primrec₂_zpowWord.comp (list_append.comp (fst.comp (snd.comp (snd.comp he)))
        (snd.comp (snd.comp (snd.comp he)))) (snd.comp hp)))
      (primrec_invRev.comp (fst.comp (primrec_codeFibre hC hV))))
    ((list_getD []).comp hds hI)

/-- The test of the mirrors is primitive recursive. -/
theorem primrec_horizontalMirrorTest (hC : Primrec C) (hV : Primrec V) {b : β → Bool}
    (hb : Primrec b) {Q : β → Presentation} (hQ : Primrec Q) {F : β → List GenWord}
    (hF : Primrec F) {qs : β → List (GenWord × Derivation)} (hqs : Primrec qs) :
    Primrec fun z => horizontalMirrorTest (C z) (V z) (b z) (Q z) (F z) (qs z) := by
  have hk : Primrec fun z => ((C z).kind (V z)).1 := fst.comp (PieceCode.primrec_kind.comp hC hV)
  refine Primrec.and.comp (Primrec.eq.comp (list_length.comp hk)
    (Primrec.cond hb (Primrec.const 2) (Primrec.const 1))).decide
    (primrec_all_range (list_length.comp hk) ?_)
  exact (primrec_conjTest_comp (hQ.comp fst)
    (primrec_substitute.comp (hF.comp fst) ((list_getD []).comp (hk.comp fst) snd))
    (list_cons.comp (snd.pair (Primrec.const true)) (Primrec.const []))
    ((list_getD _).comp (hqs.comp fst) snd)).to₂

/-- **The test of horizontal vertices is primitive recursive.** -/
theorem primrec_horizontalTest :
    Primrec fun q : (PieceCode × ℕ) × HorizontalCert => horizontalTest q.1.1 q.1.2 q.2 := by
  let α := (PieceCode × ℕ) × HorizontalCert
  have hV : Primrec fun q : α => q.1.2 := snd.comp fst
  have hC : Primrec fun q : α => q.1.1 := fst.comp fst
  have hn : Primrec fun q : α => q.1.1.1.numEnds q.1.2 :=
    MarkedCode.primrec_numEnds.comp (fst.comp hC) hV
  have hbase : Primrec fun q : α => q.2.1.1 := fst.comp (fst.comp snd)
  have hQ : Primrec fun q : α => modelPresentation q.1.1 q.1.2 q.2 :=
    primrec_horizontalPresentation.comp (hbase.pair hn)
  have hf : Primrec fun q : α => modelImages q.2 :=
    fst.comp (fst.comp (fst.comp (snd.comp (fst.comp snd))))
  have hsmall : Primrec fun q : α => q.1.1.isSmall q.1.2 :=
    option_isSome.comp (snd.comp (snd.comp (PieceCode.primrec_kind.comp hC hV)))
  have hends : Primrec fun q : α => (List.range (q.1.1.1.numEnds q.1.2)).all fun i =>
      horizontalEndTest q.1.1 q.1.2 (modelPresentation q.1.1 q.1.2 q.2) (modelImages q.2)
          q.2.2.1.1 i &&
        horizontalCoordTest q.1.1 q.1.2 q.2.2.2.2 i :=
    primrec_all_range hn (Primrec.and.comp
      (primrec_horizontalEndTest (hC.comp fst) (hV.comp fst) (hQ.comp fst) (hf.comp fst)
        ((fst.comp (fst.comp (snd.comp snd))).comp fst) snd)
      (primrec_horizontalCoordTest (hC.comp fst) (hV.comp fst)
        ((snd.comp (snd.comp (snd.comp snd))).comp fst) snd)).to₂
  have hfib : Primrec fun q : α => isTrivialWord (modelPresentation q.1.1 q.1.2 q.2)
      (substitute (modelImages q.2) ((q.1.1.kind q.1.2).2.1.getD ([], [])).1 ++
        FreeGroup.invRev [(0, true), (1, true)]) q.2.2.2.1 :=
    primrec_isTrivialWord_comp hQ (list_append.comp (primrec_substitute.comp hf
      (fst.comp (primrec_codeFibre hC hV))) (Primrec.const _))
        (fst.comp (snd.comp (snd.comp snd)))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.not.comp hsmall) (primrec_horizontalShapeTest.comp hbase hn))
    (primrec_isoTest_comp (GraphCode.primrec_vertex.comp (primrec_codeGraph hC) hV) hQ
      (snd.comp (fst.comp snd)))) (primrec_horizontalParityTest hC hV hQ hf))
    hends) (primrec_horizontalMirrorTest hC hV (fst.comp hbase) hQ hf
      (snd.comp (fst.comp (snd.comp snd))))) hfib

end Computability

/-- **The kind of horizontal vertices.** -/
def horizontalKind : KindTest HorizontalCert where
  test := horizontalTest
  primrec_test := primrec_horizontalTest
  exists_mark _ _ _ _ h _ hi := exists_mark_of_horizontalTest h hi
  sound _ _ _ _ _ _ hχ hm _ h := isTestedVertex_of_horizontalTest hχ hm h

end LowDimensionalTopology.Refuter
