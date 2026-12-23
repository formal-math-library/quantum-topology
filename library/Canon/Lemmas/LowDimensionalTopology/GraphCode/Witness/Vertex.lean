/-
Searchable witnesses of an isomorphism of two vertices in a member.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Witness.Data
import Canon.Lemmas.LowDimensionalTopology.GraphCode.WitnessTests

/-!
# Witnesses at a vertex

A witness for two vertices of presented data is a certificate of an isomorphism of their groups,
parameters, for each end the place of its image with a matrix and a conjugator, for each mirror
the place of its image with a conjugator, a conjugator for the predicate of the place in the list
of members and one for the images in the whole groups, with derivations.

## Main definitions and results

* `LowDimensionalTopology.VertexWitness`, `LowDimensionalTopology.wordLies`.
* `LowDimensionalTopology.GraphData.vertexTest`, `LowDimensionalTopology.GraphData.memberTest`.
* `LowDimensionalTopology.GraphData.exists_of_vertexTest`, `LowDimensionalTopology.GraphData.exists_vertexTest`.
-/

open NormalSurfaces.Conjugacy (GenWord)
open Computability.IntegerSystem (eval)
open LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology

variable {P Q : Presentation}

/-- The isomorphism is the listed word map followed by a conjugation, when one is listed. -/
def wordLies (o : Option (List GenWord)) (ψ : listedGroup P ≃* listedGroup Q) : Prop :=
  ∀ e ∈ o, ∃ g, ∀ k < P.1,
    ψ (listedVal P [(k, true)]) =
      listedVal Q g * listedVal Q (e.getD k []) * (listedVal Q g)⁻¹

/-- The test that a word map is a listed one followed by a conjugation. -/
def liesTest (P Q : Presentation) (o : Option (List GenWord)) (f : List GenWord)
    (q : GenWord × List Derivation) : Bool :=
  bif o.isSome then conjHomTest P Q f (o.getD []) q else true

/-- The images of a word at a generator in a list over the generators. -/
theorem getD_map_range (l : List GenWord) {n i : ℕ} (hi : i < n) :
    ((List.range n).map fun k => l.getD k []).getD i [] = l.getD i [] := by
  simp [hi]

/-- The test is exact. -/
theorem exists_liesTest_iff {o : Option (List GenWord)} {f : List GenWord}
    {ψ : listedGroup P ≃* listedGroup Q}
    (hψ : ∀ w, ψ (listedVal P w) = listedVal Q (substitute f w)) :
    (∃ q, liesTest P Q o f q = true) ↔ wordLies o ψ := by
  cases o with
  | none => simp [liesTest, wordLies]
  | some e =>
    simp only [liesTest, wordLies, Option.isSome_some, Option.getD_some, cond_true,
      Option.mem_def, Option.some.injEq, forall_eq']
    constructor
    · rintro ⟨⟨g, ds⟩, h⟩
      refine ⟨g, fun k hk => ?_⟩
      have := listedVal_of_conjImagesTest h (i := k) (by simpa using hk)
      rw [getD_map_range _ hk, getD_map_range _ hk] at this
      rw [hψ, listedVal_substitute_single, this]
    · rintro ⟨g, hg⟩
      obtain ⟨ds, hds⟩ := exists_conjImagesTest (Q := Q)
        (us := (List.range P.1).map fun k => e.getD k [])
        (vs := (List.range P.1).map fun k => f.getD k []) g (by simp) fun i hi => by
          rw [List.length_map, List.length_range] at hi
          rw [getD_map_range _ hi, getD_map_range _ hi, ← listedVal_substitute_single f, ← hψ]
          exact hg i hi
      exact ⟨(g, ds), hds⟩

/-- An end: the place of its image, a matrix, and a conjugator with derivations. -/
abbrev EndWitness : Type := (ℕ × Constants) × GenWord × List Derivation

/-- The certificate and parameters, the ends, the mirrors, and the two conjugators. -/
abbrev VertexWitness : Type :=
  (IsoCert × List ℤ) × List EndWitness × List (ℕ × GenWord × Derivation) ×
    (GenWord × List Derivation) × (GenWord × List Derivation)

/-- The images of the generators. -/
def VertexWitness.images (W : VertexWitness) : List GenWord := W.1.1.1.1.1

/-- The witness of an end. -/
def VertexWitness.endWitness (W : VertexWitness) (i : ℕ) : EndWitness :=
  W.2.1.getD i ((0, (0, 0), (0, 0)), [], [])

/-- The witness of a mirror. -/
def VertexWitness.mirrorWitness (W : VertexWitness) (i : ℕ) : ℕ × GenWord × Derivation :=
  W.2.2.1.getD i (0, [], [])

/-- The values of an affine matrix at parameters, as constants. -/
def valueConstants (H : Entries) (x : List ℤ) : Constants :=
  ((formValue H.1.1 x, formValue H.1.2 x), (formValue H.2.1 x, formValue H.2.2 x))

/-- Constants are determined by their matrix. -/
theorem const_injective : Function.Injective const := fun g g' h => by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [const, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01 h10 h11
  exact Prod.ext (Prod.ext h00 h01) (Prod.ext h10 h11)

namespace GraphData

variable (A A' : GraphData) (v w : ℕ) (W : VertexWitness)

/-- The group data of a witness: an isomorphism that keeps the parities of the generators. -/
def vertexTest : Bool :=
  isoTest (A.pres v) (A'.pres w) W.1.1 &&
    (List.range (A.pres v).1).all fun k =>
      decide (wordParity (A'.pres w).1 (A'.bits w) (W.images.getD k []) = (A.bits v).getD k false)

/-- The end at a place is shown to go to the end at the listed place by the listed matrix. -/
def vertexEndTest (i : ℕ) : Bool :=
  decide ((W.endWitness i).1.1 < (A'.ends w).length) &&
    endTest (A'.pres w) W.images (W.endWitness i).1.2 (A.endAt v i).2
      (A'.endAt w (W.endWitness i).1.1).2 (W.endWitness i).2

/-- The number of the image of an end. -/
def endImage (e : ℕ) : ℕ :=
  (A'.endAt w (W.endWitness (((A.ends v).map Prod.fst).idxOf e)).1.1).1

/-- The matrix at an end. -/
def endMatrix (e : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  const (W.endWitness (((A.ends v).map Prod.fst).idxOf e)).1.2

/-- The ends, the parameters and the mirrors lie in the member, and the place in its predicate. -/
def memberTest (k : Member) (o : Option (List GenWord)) : Bool :=
  (List.range (A.ends v).length).all (vertexEndTest A A' v w W) &&
    k.1.1.2.all (fun e => decide (eval e.1 W.1.2 = e.2)) &&
    k.1.2.all (fun a => (List.range (A.ends v).length).any fun i =>
      decide ((A.endAt v i).1 = a.1.1) &&
        decide ((A'.endAt w (W.endWitness i).1.1).1 = a.1.2) &&
        decide ((W.endWitness i).1.2 = valueConstants a.2 W.1.2)) &&
    (List.range (A.mirrors v).length).all (fun i =>
      decide ((W.mirrorWitness i).1 < (A'.mirrors w).length) &&
        k.2.any (fun p =>
          decide (p = ((A.mirrorAt v i).1, (A'.mirrorAt w (W.mirrorWitness i).1).1))) &&
        conjTest (A'.pres w) (substitute W.images (A.mirrorAt v i).2)
          (A'.mirrorAt w (W.mirrorWitness i).1).2 (W.mirrorWitness i).2) &&
    liesTest (A.pres v) (A'.pres w) o W.images W.2.2.2.1

variable {A A' v w W} in
/-- The conditions of a member on a witness. -/
theorem memberTest_iff {k : Member} {o : Option (List GenWord)} :
    memberTest A A' v w W k o = true ↔
      (∀ i < (A.ends v).length, (W.endWitness i).1.1 < (A'.ends w).length ∧
        endTest (A'.pres w) W.images (W.endWitness i).1.2 (A.endAt v i).2
          (A'.endAt w (W.endWitness i).1.1).2 (W.endWitness i).2 = true) ∧
      (∀ e ∈ k.1.1.2, eval e.1 W.1.2 = e.2) ∧
      (∀ a ∈ k.1.2, ∃ i < (A.ends v).length, (A.endAt v i).1 = a.1.1 ∧
        (A'.endAt w (W.endWitness i).1.1).1 = a.1.2 ∧
        (W.endWitness i).1.2 = valueConstants a.2 W.1.2) ∧
      (∀ i < (A.mirrors v).length, (W.mirrorWitness i).1 < (A'.mirrors w).length ∧
        ((A.mirrorAt v i).1, (A'.mirrorAt w (W.mirrorWitness i).1).1) ∈ k.2 ∧
        conjTest (A'.pres w) (substitute W.images (A.mirrorAt v i).2)
          (A'.mirrorAt w (W.mirrorWitness i).1).2 (W.mirrorWitness i).2 = true) ∧
      liesTest (A.pres v) (A'.pres w) o W.images W.2.2.2.1 = true := by
  simp only [memberTest, vertexEndTest, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    List.any_eq_true, decide_eq_true_eq, and_assoc, exists_eq_right]

end GraphData

namespace GraphData

variable {K K' : Type} [Group K] [Group K'] {n n' : ℕ} {D D' : Type}
  {Γ : GraphGroup K (Fin n) D} {Γ' : GraphGroup K' (Fin n') D'} {A A' : GraphData}
  {X : MarkedGraph Γ fun v : Fin n => listedGroup (A.pres v)}
  {X' : MarkedGraph Γ' fun v : Fin n' => listedGroup (A'.pres v)}
  {ι : listedGroup A.whole ≃* Γ.Group} {ι' : listedGroup A'.whole ≃* Γ'.Group}
  {dartAt : Fin A.glues.length ≃ D} {dartAt' : Fin A'.glues.length ≃ D'}

variable (h : IsPresented A X ι dartAt) (h' : IsPresented A' X' ι' dartAt') {v : Fin n}
  {w : Fin n'} {W : VertexWitness}

include h h'

/-- A passing witness gives an isomorphism that keeps the parity. -/
theorem exists_of_vertexTest (ht : vertexTest A A' v w W = true) :
    ∃ ψ : listedGroup (A.pres v) ≃* listedGroup (A'.pres w),
      (∀ u, ψ (listedVal _ u) = listedVal _ (substitute W.images u)) ∧
        KeepsParity (X.vertex v) (X'.vertex w) ψ := by
  simp only [vertexTest, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at ht
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_of_isoTest ht.1
  refine ⟨ψ, hψ, DFunLike.congr_fun (listedHom_ext (φ := (X'.vertex w).parity.comp
    ψ.toMonoidHom) (ψ := (X.vertex v).parity) fun k hk => ?_)⟩
  change (X'.vertex w).parity (ψ (listedVal _ [(k, true)])) = _
  rw [hψ, listedVal_substitute_single, h'.parity_listedVal, h.parity v k hk]
  exact congrArg parityVal (ht.2 k hk)

/-- A passing end acts exactly. -/
theorem actsExactly_of_vertexEndTest {ψ : listedGroup (A.pres v) →* listedGroup (A'.pres w)}
    (hψ : ∀ u, ψ (listedVal _ u) = listedVal _ (substitute W.images u)) {i : ℕ}
    (hi : i < (A.ends v).length) (ht : vertexEndTest A A' v w W i = true) :
    (W.endWitness i).1.1 < (A'.ends w).length ∧
      MarkedEnd.ActsExactly ψ (listedVal _ (W.endWitness i).2.1)
        ((X.vertex v).mark (A.endAt v i).1)
        ((X'.vertex w).mark (A'.endAt w (W.endWitness i).1.1).1)
        (const (W.endWitness i).1.2) := by
  simp only [vertexEndTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨ht.1, actsExactly_of_endTest hψ (h.endAt_spec hi).2 (h'.endAt_spec ht.1).2 ht.2⟩

omit h' in
/-- The image and the matrix at the end of a place. -/
theorem endImage_endAt {i : ℕ} (hi : i < (A.ends v).length) :
    endImage A A' v w W (A.endAt v i).1 = (A'.endAt w (W.endWitness i).1.1).1 ∧
      endMatrix A v W (A.endAt v i).1 = const (W.endWitness i).1.2 := by
  have hidx : ((A.ends v).map Prod.fst).idxOf (A.endAt v i).1 = i := by
    have := (h.ends_nodup v).idxOf_getElem i (by simpa using hi)
    rwa [List.getElem_map, ← List.getD_eq_getElem _ (0, false, [], [], []) hi] at this
  exact ⟨by rw [endImage, hidx], by rw [endMatrix, hidx]⟩

/-- **A passing witness lies in the member and in its predicate.** -/
theorem inMember_of_memberTest {ψ : listedGroup (A.pres v) ≃* listedGroup (A'.pres w)}
    (hψ : ∀ u, ψ (listedVal _ u) = listedVal _ (substitute W.images u))
    {k : Member} {o : Option (List GenWord)} (ht : memberTest A A' v w W k o = true) :
    wordLies o ψ ∧ InMember (X.vertex v) (X'.vertex w) k ψ (endImage A A' v w W)
      (endMatrix A v W) := by
  obtain ⟨hends, heval, hfam, hmir, hlies⟩ := memberTest_iff.1 ht
  refine ⟨(exists_liesTest_iff hψ).1 ⟨_, hlies⟩, ⟨W.1.2, fun e he => heval e he, fun a ha => ?_⟩,
    fun e he => ?_, fun j hj => ?_⟩
  · obtain ⟨i, hi, h1, h2, h3⟩ := hfam a ha
    obtain ⟨e1, e2⟩ := endImage_endAt h (A' := A') (w := w) (W := W) hi
    rw [← h1]
    exact ⟨e1.trans h2, e2.trans (congrArg const h3)⟩
  · obtain ⟨i, hi, rfl⟩ := h.exists_endAt he
    obtain ⟨e1, e2⟩ := endImage_endAt h (A' := A') (w := w) (W := W) hi
    obtain ⟨hj, hact⟩ := actsExactly_of_vertexEndTest h h' (ψ := ψ.toMonoidHom) hψ hi
      (show vertexEndTest A A' v w W i = true by simp [vertexEndTest, hends i hi])
    rw [e1, e2]
    exact ⟨(h'.endAt_spec hj).1, hact.actsAt.actsBy⟩
  · rw [h.mirrors, List.mem_map] at hj
    obtain ⟨p, hp, rfl⟩ := hj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨hlt, hq, hconj⟩ := hmir i hi
    rw [mirrorAt, List.getD_eq_getElem _ _ hi] at hq hconj
    rw [mirrorAt, List.getD_eq_getElem _ _ hlt] at hq hconj
    refine ⟨_, h'.mirrors w ▸ List.mem_map_of_mem (List.getElem_mem hlt), hq, ?_⟩
    rw [h.mirror v _ hp, h'.mirror w _ (List.getElem_mem hlt), hψ]
    exact isConj_of_conjTest hconj

/-- The parities of an isomorphism that keeps them. -/
theorem vertexTest_of_keepsParity {ψ : listedGroup (A.pres v) ≃* listedGroup (A'.pres w)}
    (hψ : ∀ u, ψ (listedVal _ u) = listedVal _ (substitute W.images u))
    (hc : isoTest (A.pres v) (A'.pres w) W.1.1 = true)
    (hpar : KeepsParity (X.vertex v) (X'.vertex w) ψ) : vertexTest A A' v w W = true := by
  have hinj : Function.Injective parityVal := by decide
  simp only [vertexTest, hc, Bool.true_and, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact fun k hk => hinj (by
    rw [← h'.parity_listedVal, ← listedVal_substitute_single, ← hψ, hpar, h.parity v k hk])

/-- An action at an end has a witness there. -/
theorem exists_endWitness {f : List GenWord}
    {ψ : listedGroup (A.pres v) →* listedGroup (A'.pres w)}
    (hψ : ∀ u, ψ (listedVal _ u) = listedVal _ (substitute f u))
    {i : ℕ} (hi : i < (A.ends v).length) {e' : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (he' : e' ∈ (X'.vertex w).ends)
    (hact : ((X.vertex v).mark (A.endAt v i).1).ActsBy ψ ((X'.vertex w).mark e') M) :
    ∃ E : EndWitness, E.1.1 < (A'.ends w).length ∧ (A'.endAt w E.1.1).1 = e' ∧
      const E.1.2 = M ∧
        endTest (A'.pres w) f E.1.2 (A.endAt v i).2 (A'.endAt w E.1.1).2 E.2 = true := by
  obtain ⟨j, hj, rfl⟩ := h'.exists_endAt he'
  obtain ⟨x, hx⟩ := hact.exists_actsExactly
  obtain ⟨c, rfl⟩ := exists_listedVal_eq x
  obtain ⟨ds, hds⟩ := exists_endTest hψ (h.endAt_spec hi).2 (h'.endAt_spec hj).2 hx
  exact ⟨((j, _), (c, ds)), hj, rfl, const_entries M, hds⟩

/-- **An isomorphism in a member has passing ends and mirrors.** -/
theorem exists_memberTest {ψ : listedGroup (A.pres v) ≃* listedGroup (A'.pres w)}
    {k : Member} {o : Option (List GenWord)} {σ : ℕ → ℕ} {N : ℕ → Matrix (Fin 2) (Fin 2) ℤ}
    (hin : InMember (X.vertex v) (X'.vertex w) k ψ σ N) (hlies : wordLies o ψ)
    (hmem : ∀ a ∈ k.1.2, a.1.1 ∈ (X.vertex v).ends) :
    ∃ (c : IsoCert) (x : List ℤ) (Es : List EndWitness) (Ms : List (ℕ × GenWord × Derivation))
      (q : GenWord × List Derivation),
      (∀ u, ψ (listedVal _ u) = listedVal _ (substitute c.1.1.1 u)) ∧
        isoTest (A.pres v) (A'.pres w) c = true ∧
      ∀ p, memberTest A A' v w ((c, x), Es, Ms, q, p) k o = true ∧
        ∀ e ∈ (X.vertex v).ends, endImage A A' v w ((c, x), Es, Ms, q, p) e = σ e ∧
          endMatrix A v ((c, x), Es, Ms, q, p) e = N e := by
  obtain ⟨c, hc, hψ⟩ := exists_isoTest ψ
  obtain ⟨x, hx1, hx2⟩ := hin.agrees
  have hEs : ∀ i < (A.ends v).length, ∃ E : EndWitness,
      (decide (E.1.1 < (A'.ends w).length) &&
        endTest (A'.pres w) c.1.1.1 E.1.2 (A.endAt v i).2 (A'.endAt w E.1.1).2 E.2 &&
        decide ((A'.endAt w E.1.1).1 = σ (A.endAt v i).1) &&
        decide (E.1.2 = entries (N (A.endAt v i).1))) = true := fun i hi => by
    obtain ⟨hσ, hact⟩ := hin.actsOnEnds _ (h.endAt_spec hi).1
    obtain ⟨E, h1, h2, h3, h4⟩ := exists_endWitness h h' (ψ := ψ.toMonoidHom) hψ hi hσ hact
    exact ⟨E, by simp [h1, h2, h4, ← h3, const_injective (const_entries (const E.1.2))]⟩
  obtain ⟨Es, hEs⟩ := exists_list_certificates ((0, (0, 0), (0, 0)), [], []) hEs
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at hEs
  have hMs : ∀ i < (A.mirrors v).length, ∃ q : ℕ × GenWord × Derivation,
      (decide (q.1 < (A'.mirrors w).length) &&
        k.2.any (fun p => decide (p = ((A.mirrorAt v i).1, (A'.mirrorAt w q.1).1))) &&
        conjTest (A'.pres w) (substitute c.1.1.1 (A.mirrorAt v i).2) (A'.mirrorAt w q.1).2
          q.2) = true := fun i hi => by
    have hp : A.mirrorAt v i ∈ A.mirrors v := by
      rw [mirrorAt, List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    obtain ⟨j', hj', hk, hconj⟩ :=
      hin.mirrors _ (h.mirrors v ▸ List.mem_map_of_mem hp)
    rw [h'.mirrors, List.mem_map] at hj'
    obtain ⟨p', hp', rfl⟩ := hj'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp'
    rw [h.mirror v _ hp, h'.mirror w _ hp', hψ] at hconj
    obtain ⟨q, hq⟩ := exists_conjTest hconj
    refine ⟨(j, q), ?_⟩
    rw [show A'.mirrorAt w j = (A'.mirrors w)[j] from List.getD_eq_getElem _ _ hj]
    simp only [hj, decide_true, hq, Bool.and_true, Bool.true_and, List.any_eq_true,
      decide_eq_true_eq]
    exact ⟨_, hk, rfl⟩
  obtain ⟨Ms, hMs⟩ := exists_list_certificates (0, [], []) hMs
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, and_assoc] at hMs
  obtain ⟨q, hq⟩ := (exists_liesTest_iff hψ).2 hlies
  refine ⟨c, x, Es, Ms, q, hψ, hc, fun p => ⟨memberTest_iff.2 ⟨fun i hi => ⟨(hEs i hi).1,
    (hEs i hi).2.1⟩, hx1, fun a ha => ?_, fun i hi => ?_, hq⟩, fun e he => ?_⟩⟩
  · obtain ⟨i, hi, he⟩ := h.exists_endAt (hmem a ha)
    obtain ⟨hσ, hN⟩ := hx2 a ha
    refine ⟨i, hi, he, ((hEs i hi).2.2.1).trans (by rw [he, hσ]), ((hEs i hi).2.2.2).trans ?_⟩
    rw [he, hN]
    rfl
  · obtain ⟨h1, h2, h3⟩ := hMs i hi
    simp only [List.any_eq_true, decide_eq_true_eq, exists_eq_right] at h2
    exact ⟨of_decide_eq_true h1, h2, h3⟩
  · obtain ⟨i, hi, rfl⟩ := h.exists_endAt he
    obtain ⟨e1, e2⟩ := endImage_endAt h (A' := A') (w := w) (W := ((c, x), Es, Ms, q, p)) hi
    rw [e1, e2]
    exact ⟨(hEs i hi).2.2.1, by
      simp only [VertexWitness.endWitness]
      rw [(hEs i hi).2.2.2, const_entries]⟩

end GraphData

end LowDimensionalTopology
