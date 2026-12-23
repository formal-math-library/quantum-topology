/-
Listed data that present a marked graph of groups.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.PieceCode
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Choices

/-!
# Data that present a marked graph of groups

The data list a presentation of the whole group, the presentations of the vertices with the words
of their generators in the whole, numbered ends with the words of their marks, numbered mirrors
with their words, the parities of the generators, and each glue with the word of its dart.

## Main definitions and results

* `LowDimensionalTopology.GraphData`, `LowDimensionalTopology.GraphData.IsPresented`.
* `LowDimensionalTopology.GraphData.IsPresented.parity_listedVal`: parities of words.
-/

open NormalSurfaces.Conjugacy (GenWord)
open LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology

/-- Homomorphisms agree when they agree on the generators. -/
theorem listedHom_ext {P : Presentation} {G : Type*} [Group G] {φ ψ : listedGroup P →* G}
    (h : ∀ k < P.1, φ (listedVal P [(k, true)]) = ψ (listedVal P [(k, true)])) : φ = ψ :=
  PresentedGroup.ext fun k => by
    change φ (listedVal P [(k, true)]) = ψ (listedVal P [(k, true)])
    rcases lt_or_ge k P.1 with hk | hk
    · exact h k hk
    · rw [listedVal_of_le hk, map_one, map_one]

/-- The words of the generators in the whole, the numbered ends and mirrors with their words,
and the parities of the generators. -/
abbrev VertexData : Type :=
  List GenWord × List (ℕ × EndWords) × List (ℕ × GenWord) × List Bool

/-- The presentations, the data of the vertices and the glues with the words of their darts. -/
abbrev GraphData : Type :=
  (Presentation × List Presentation) × List VertexData × List (Glue × GenWord)

namespace GraphData

variable (A : GraphData)

/-- The presentation of the whole group. -/
def whole : Presentation := A.1.1

/-- The presentation at a vertex. -/
def pres (v : ℕ) : Presentation := A.1.2.getD v (0, [])

/-- The data at a vertex. -/
def vertexData (v : ℕ) : VertexData := A.2.1.getD v ([], [], [], [])

/-- The words of the generators of a vertex in the whole. -/
def inclWords (v : ℕ) : List GenWord := (A.vertexData v).1

/-- The numbered ends at a vertex. -/
def ends (v : ℕ) : List (ℕ × EndWords) := (A.vertexData v).2.1

/-- An end at a vertex by its place. -/
def endAt (v i : ℕ) : ℕ × EndWords := (A.ends v).getD i (0, false, [], [], [])

/-- The numbered mirrors at a vertex. -/
def mirrors (v : ℕ) : List (ℕ × GenWord) := (A.vertexData v).2.2.1

/-- A mirror at a vertex by its place. -/
def mirrorAt (v i : ℕ) : ℕ × GenWord := (A.mirrors v).getD i (0, [])

/-- The parities of the generators of a vertex. -/
def bits (v : ℕ) : List Bool := (A.vertexData v).2.2.2

/-- The glues with the words of their darts. -/
def glues : List (Glue × GenWord) := A.2.2

/-- A glue by its place. -/
def glueAt (i : ℕ) : Glue × GenWord := A.glues.getD i (((0, 0), (0, 0), (0, 0)), [])

variable {A} {K : Type} [Group K] {n : ℕ} {D : Type} {Γ : GraphGroup K (Fin n) D}

/-- **The data present the marked graph**: the isomorphism takes the words of the generators and
of the darts to the vertices and darts, and the marks, mirrors and parities are those of the
words. -/
structure IsPresented (A : GraphData) (X : MarkedGraph Γ fun v : Fin n => listedGroup (A.pres v))
    (ι : listedGroup A.whole ≃* Γ.Group) (dartAt : Fin A.glues.length ≃ D) : Prop where
  /-- The generators of a vertex go to the vertex. -/
  incl : ∀ (v : Fin n) w, ι (listedVal _ (substitute (A.inclWords v) w)) =
    Γ.vert v (X.equiv v (listedVal _ w))
  /-- The word of a glue goes to its dart. -/
  dart : ∀ i : Fin A.glues.length, ι (listedVal _ (A.glueAt i).2) = Γ.dart (dartAt i)
  /-- The glue is that of its dart. -/
  glue : ∀ i : Fin A.glues.length, (A.glueAt i).1 = X.glueOf (dartAt i)
  /-- The ends are numbered as in the graph. -/
  ends : ∀ v : Fin n, (X.vertex v).ends = (A.ends v).map Prod.fst
  /-- An end is numbered once. -/
  ends_nodup : ∀ v : Fin n, ((A.ends v).map Prod.fst).Nodup
  /-- The words give the marks. -/
  mark : ∀ v : Fin n, ∀ p ∈ A.ends v, MarkedCode.IsMarkOf _ p.2 ((X.vertex v).mark p.1)
  /-- The mirrors are numbered as in the graph. -/
  mirrors : ∀ v : Fin n, (X.vertex v).mirrors = (A.mirrors v).map Prod.fst
  /-- The words give the mirrors. -/
  mirror : ∀ v : Fin n, ∀ p ∈ A.mirrors v, (X.vertex v).mirror p.1 = listedVal _ p.2
  /-- The bits give the parities of the generators. -/
  parity : ∀ v : Fin n, ∀ k < (A.pres v).1,
    (X.vertex v).parity (listedVal _ [(k, true)]) = parityVal ((A.bits v).getD k false)

variable {X : MarkedGraph Γ fun v : Fin n => listedGroup (A.pres v)}
  {ι : listedGroup A.whole ≃* Γ.Group} {dartAt : Fin A.glues.length ≃ D}

/-- The parity of a word at a vertex. -/
theorem IsPresented.parity_listedVal (h : IsPresented A X ι dartAt) (v : Fin n) (w : GenWord) :
    (X.vertex v).parity (listedVal _ w) =
      parityVal (wordParity (A.pres v).1 (A.bits v) w) := by
  rw [← PieceCode.lift_parityVal]
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((X.vertex v).parity.comp (PresentedGroup.mk _))
    (FreeGroup.lift fun k => parityVal (decide (k < (A.pres v).1) && (A.bits v).getD k false))
    fun k => ?_) (FreeGroup.mk w)
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  change (X.vertex v).parity (listedVal _ [(k, true)]) = _
  rcases lt_or_ge k (A.pres v).1 with hk | hk
  · rw [h.parity v k hk, decide_eq_true hk, Bool.true_and]
  · rw [listedVal_of_le hk, map_one, decide_eq_false (not_lt.2 hk), Bool.false_and]
    rfl

/-- The end at a place is an end of the vertex, with its mark. -/
theorem IsPresented.endAt_spec (h : IsPresented A X ι dartAt) {v : Fin n} {i : ℕ}
    (hi : i < (A.ends v).length) : (A.endAt v i).1 ∈ (X.vertex v).ends ∧
      MarkedCode.IsMarkOf _ (A.endAt v i).2 ((X.vertex v).mark (A.endAt v i).1) := by
  have hmem : A.endAt v i ∈ A.ends v := by
    rw [endAt, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  exact ⟨h.ends v ▸ List.mem_map_of_mem hmem, h.mark v _ hmem⟩

/-- An end of a vertex has a place. -/
theorem IsPresented.exists_endAt (h : IsPresented A X ι dartAt) {v : Fin n} {e : ℕ}
    (he : e ∈ (X.vertex v).ends) : ∃ i < (A.ends v).length, (A.endAt v i).1 = e := by
  rw [h.ends, List.mem_map] at he
  obtain ⟨p, hp, rfl⟩ := he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact ⟨i, hi, by rw [endAt, List.getD_eq_getElem _ _ hi]⟩

/-- An end has one place. -/
theorem IsPresented.endAt_injective (h : IsPresented A X ι dartAt) {v : Fin n} {i j : ℕ}
    (hi : i < (A.ends v).length) (hj : j < (A.ends v).length)
    (he : (A.endAt v i).1 = (A.endAt v j).1) : i = j := by
  rw [endAt, endAt, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at he
  have := List.nodup_iff_injective_getElem.1 (h.ends_nodup v)
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using he)
  exact congrArg Fin.val this

/-- The start of a glue is the end of the start of its dart. -/
theorem IsPresented.glueAt_fst (h : IsPresented A X ι dartAt) (i : Fin A.glues.length) :
    (A.glueAt i).1.1.1 = X.num (dartAt i) ∧ (A.glueAt i).1.1.2 = X.num (Γ.rev (dartAt i)) ∧
      const (A.glueAt i).1.2 = X.mat (dartAt i) := by
  rw [h.glue]
  exact ⟨rfl, rfl, const_entries _⟩

section Computability

open Primrec

/-- The presentations of the vertices are found primitive recursively. -/
theorem primrec_pres : Primrec₂ pres :=
  ((list_getD (0, [])).comp (snd.comp (fst.comp fst)) snd).to₂

/-- The data of the vertices are found primitive recursively. -/
theorem primrec_vertexData : Primrec₂ vertexData :=
  ((list_getD ([], [], [], [])).comp (fst.comp (snd.comp fst)) snd).to₂

/-- The words of the generators are found primitive recursively. -/
theorem primrec_inclWords : Primrec₂ inclWords :=
  (fst.comp (primrec_vertexData.comp fst snd)).to₂

/-- The ends are found primitive recursively. -/
theorem primrec_ends : Primrec₂ ends :=
  (fst.comp (snd.comp (primrec_vertexData.comp fst snd))).to₂

/-- An end at a place is found primitive recursively. -/
theorem primrec_endAt : Primrec fun p : GraphData × ℕ × ℕ => p.1.endAt p.2.1 p.2.2 :=
  (list_getD _).comp (primrec_ends.comp fst (fst.comp snd)) (snd.comp snd)

/-- The mirrors are found primitive recursively. -/
theorem primrec_mirrors : Primrec₂ mirrors :=
  (fst.comp (snd.comp (snd.comp (primrec_vertexData.comp fst snd)))).to₂

/-- A mirror at a place is found primitive recursively. -/
theorem primrec_mirrorAt : Primrec fun p : GraphData × ℕ × ℕ => p.1.mirrorAt p.2.1 p.2.2 :=
  (list_getD _).comp (primrec_mirrors.comp fst (fst.comp snd)) (snd.comp snd)

/-- The parities are found primitive recursively. -/
theorem primrec_bits : Primrec₂ bits :=
  (snd.comp (snd.comp (snd.comp (primrec_vertexData.comp fst snd)))).to₂

/-- A glue at a place is found primitive recursively. -/
theorem primrec_glueAt : Primrec₂ glueAt :=
  ((list_getD _).comp (snd.comp (snd.comp fst)) snd).to₂

end Computability

end GraphData

end LowDimensionalTopology
