/-
Codes of graphs of groups with marked ends and matrices of gluings.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Basic
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Marks
import Canon.Lemmas.LowDimensionalTopology.Computability.GluingSystems
import Canon.Lemmas.NormalSurfaces.Conjugacy.TorusMatrix

/-!
# Marked codes

A marked code lists for each vertex a presentation and the words of the marks of its ends, and the
glued pairs of ends with their matrices.  Its graph code glues the generators of the first end of a
pair to their images under the matrix among the words of the second.

## Main definitions

* `LowDimensionalTopology.MarkedCode`, `LowDimensionalTopology.MarkedCode.toGraphCode`.
* `LowDimensionalTopology.MarkedCode.glues`: the glued pairs of numbered ends, in both directions.
* `LowDimensionalTopology.MarkedCode.isWellFormed`.

## Main results

* `LowDimensionalTopology.MarkedCode.primrec_toGraphCode`, `LowDimensionalTopology.MarkedCode.primrec_isWellFormed`,
  `LowDimensionalTopology.MarkedCode.primrec_glues`.
-/

open NormalSurfaces.Conjugacy (GenWord)
open Computability LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology

/-- The words of the mark of an end: whether it is annular, and two or three words. -/
abbrev EndWords : Type := Bool × GenWord × GenWord × GenWord

/-- The presentation of a vertex and the words of its ends. -/
abbrev VertexCode : Type := Presentation × List EndWords

/-- Two ends, each a vertex and a number there, and the matrix of their gluing. -/
abbrev MarkedGlue : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × Constants

/-- The marked vertices and the glued pairs. -/
abbrev MarkedCode : Type := List VertexCode × List MarkedGlue

/-- The words of the generators of the model of an end. -/
def EndWords.gens (w : EndWords) : List GenWord :=
  bif w.1 then [w.2.1, w.2.2.1, w.2.2.2] else [w.2.1, w.2.2.1]

/-- The words of their images under a matrix. -/
def EndWords.images (g : Constants) (w : EndWords) : List GenWord :=
  bif w.1 then annulusImages g w.2.1 w.2.2.1 w.2.2.2 else torusImages g w.2.1 w.2.2.1

/-- The inverse of a matrix of determinant a sign. -/
def constantsInv (g : Constants) : Constants :=
  let d := g.1.1 * g.2.2 - g.1.2 * g.2.1
  ((d * g.2.2, -(d * g.1.2)), (-(d * g.2.1), d * g.1.1))

namespace MarkedCode

variable (c : MarkedCode)

/-- The words of an end. -/
def endWords (e : ℕ × ℕ) : EndWords :=
  (c.1.getD e.1 ((0, []), [])).2.getD e.2 (false, [], [], [])

/-- The number of ends at a vertex. -/
def numEnds (v : ℕ) : ℕ := (c.1.getD v ((0, []), [])).2.length

/-- The number of an end among all ends. -/
def endNumber (e : ℕ × ℕ) : ℕ := ((c.1.take e.1).map fun x => x.2.length).sum + e.2

/-- The pairs of glued words of a glued pair. -/
def pairs (d : MarkedGlue) : List (GenWord × GenWord) :=
  (c.endWords d.1.1).gens.zip ((c.endWords d.1.2).images d.2)

/-- **The code of the graph of groups.** -/
def toGraphCode : GraphCode :=
  (c.1.map Prod.fst, c.2.map fun d => ((d.1.1.1, d.1.2.1), c.pairs d))

/-- **The glued pairs of numbered ends, in both directions.** -/
def glues : List Glue :=
  c.2.flatMap fun d => [((c.endNumber d.1.1, c.endNumber d.1.2), d.2),
    ((c.endNumber d.1.2, c.endNumber d.1.1), constantsInv d.2)]

/-- The numbers of the glued ends, each as often as it is glued. -/
def gluedEnds : List ℕ := c.glues.map fun d => d.1.1

/-- A glued pair fits: the ends exist and are of one kind with a matrix of that kind. -/
def glueTest (d : MarkedGlue) : Bool :=
  decide (d.1.1.2 < c.numEnds d.1.1.1) && decide (d.1.2.2 < c.numEnds d.1.2.1) &&
    decide ((c.endWords d.1.1).1 = (c.endWords d.1.2).1) &&
    decide ((d.2.1.1 * d.2.2.2 - d.2.1.2 * d.2.2.1).natAbs = 1) &&
    (!(c.endWords d.1.1).1 || decide (d.2.1.2 = 0) && decide (d.2.2.1 = 0))

/-- The graph code is well formed, the pairs fit and every end is glued at most once. -/
def isWellFormed : Bool :=
  c.toGraphCode.isWellFormed &&
    ((List.range c.2.length).all fun k =>
      c.glueTest (c.2.getD k (((0, 0), (0, 0)), (0, 0), (0, 0)))) &&
    (List.range c.gluedEnds.length).all fun k =>
      decide (c.gluedEnds.idxOf (c.gluedEnds.getD k 0) = k)

variable {c}

/-- The edges of the graph code. -/
theorem edge_toGraphCode {k : ℕ} (hk : k < c.2.length) :
    c.toGraphCode.edge k = (((c.2[k]).1.1.1, (c.2[k]).1.2.1), c.pairs c.2[k]) := by
  simp [toGraphCode, GraphCode.edge, hk]

/-- The vertices of the graph code. -/
theorem vertex_toGraphCode (v : ℕ) :
    c.toGraphCode.vertex v = (c.1.getD v ((0, []), [])).1 := by
  rcases lt_or_ge v c.1.length with h | h <;> simp [toGraphCode, GraphCode.vertex, h]

/-- Different ends at vertices have different numbers. -/
theorem endNumber_injective {e e' : ℕ × ℕ} (h : e.2 < c.numEnds e.1) (h' : e'.2 < c.numEnds e'.1)
    (he : c.endNumber e = c.endNumber e') : e = e' := by
  have hlt : ∀ v w, v < w → v < c.1.length →
      ((c.1.take v).map fun x => x.2.length).sum + c.numEnds v ≤
        ((c.1.take w).map fun x => x.2.length).sum := fun v w hvw hv => by
    have h1 : c.1.take (v + 1) = c.1.take v ++ [c.1[v]] := (List.take_concat_get' c.1 v hv).symm
    have h2 : ((c.1.take (v + 1)).map fun x => x.2.length).sum ≤
        ((c.1.take w).map fun x => x.2.length).sum := by
      rw [show c.1.take (v + 1) = (c.1.take w).take (v + 1) by
        rw [List.take_take, min_eq_left (Nat.succ_le_of_lt hvw)]]
      exact ((List.take_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _
    rw [h1, List.map_append, List.sum_append] at h2
    simpa [numEnds, hv] using h2
  have hv : ∀ {e : ℕ × ℕ}, e.2 < c.numEnds e.1 → e.1 < c.1.length := fun {e} h => by
    by_contra hc
    simp [numEnds, List.getElem?_eq_none (not_lt.1 hc)] at h
  rcases lt_trichotomy e.1 e'.1 with hl | hl | hl
  · have := hlt _ _ hl (hv h)
    simp only [endNumber] at he
    omega
  · simp only [endNumber, hl] at he
    exact Prod.ext hl (by omega)
  · have := hlt _ _ hl (hv h')
    simp only [endNumber] at he
    omega

/-- The conditions of a well formed marked code. -/
theorem isWellFormed_iff : c.isWellFormed = true ↔
    c.toGraphCode.isWellFormed = true ∧ (∀ d ∈ c.2, c.glueTest d = true) ∧ c.gluedEnds.Nodup := by
  simp only [isWellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    and_assoc]
  refine and_congr_right fun _ => and_congr ⟨fun h d hd => ?_, fun h k hk => ?_⟩
    ⟨fun h => List.nodup_iff_injective_getElem.2 fun a b hab => Fin.ext ?_,
      fun h k hk => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    simpa [hk] using h k hk
  · rw [List.getD_eq_getElem _ _ hk]
    exact h _ (List.getElem_mem hk)
  · have ha := h a a.2
    have hb := h b b.2
    rw [List.getD_eq_getElem _ _ a.2] at ha
    rw [List.getD_eq_getElem _ _ b.2] at hb
    rw [← ha, ← hb]
    exact congrArg (fun x => c.gluedEnds.idxOf x) hab
  · rw [List.getD_eq_getElem _ _ hk]
    exact h.idxOf_getElem k hk

/-- What the test of a glued pair says. -/
theorem glueTest_iff {d : MarkedGlue} : c.glueTest d = true ↔
    d.1.1.2 < c.numEnds d.1.1.1 ∧ d.1.2.2 < c.numEnds d.1.2.1 ∧
      (c.endWords d.1.1).1 = (c.endWords d.1.2).1 ∧ IsUnit (const d.2).det ∧
      ((c.endWords d.1.1).1 = true → d.2.1.2 = 0 ∧ d.2.2.1 = 0) := by
  simp only [glueTest, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    and_assoc, Int.isUnit_iff_natAbs_eq, const, Matrix.det_fin_two_of]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  cases (c.endWords d.1.1).1 <;> simp

section Computability

open Primrec NormalSurfaces.Conjugacy

/-- The words of an end are found primitive recursively. -/
theorem primrec_endWords : Primrec₂ endWords :=
  ((list_getD (false, [], [], [])).comp
    (snd.comp ((list_getD ((0, []), [])).comp (fst.comp fst) (fst.comp snd))) (snd.comp snd)).to₂

/-- The numbers of ends are primitive recursive. -/
theorem primrec_numEnds : Primrec₂ numEnds :=
  (list_length.comp (snd.comp ((list_getD ((0, []), [])).comp (fst.comp fst) snd))).to₂

/-- The numbering of the ends is primitive recursive. -/
theorem primrec_endNumber : Primrec₂ endNumber := by
  have h : Primrec fun p : MarkedCode × (ℕ × ℕ) =>
      (List.range p.2.1).foldl (fun s v => s + p.1.numEnds v) 0 + p.2.2 :=
    nat_add.comp (list_foldl (list_range.comp (fst.comp snd)) (const 0)
      (nat_add.comp (fst.comp snd) (primrec_numEnds.comp (fst.comp fst) (snd.comp snd))).to₂)
      (snd.comp snd)
  refine (h.of_eq (g := fun p => endNumber p.1 p.2) fun p => ?_).to₂
  simp only [endNumber, Nat.add_right_cancel_iff]
  induction p.2.1 with
  | zero => simp
  | succ v ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, List.take_add_one,
      List.map_append, List.sum_append]
    rcases lt_or_ge v p.1.1.length with hv | hv <;> simp [numEnds, hv]

/-- The inverse matrix is primitive recursive. -/
theorem primrec_constantsInv : Primrec constantsInv := by
  have hd : Primrec fun g : Constants => g.1.1 * g.2.2 - g.1.2 * g.2.1 :=
    int_sub.comp (primrec_int_mul.comp (fst.comp fst) (snd.comp snd))
      (primrec_int_mul.comp (snd.comp fst) (fst.comp snd))
  exact ((primrec_int_mul.comp hd (snd.comp snd)).pair
      (int_neg.comp (primrec_int_mul.comp hd (snd.comp fst)))).pair
    ((int_neg.comp (primrec_int_mul.comp hd (fst.comp snd))).pair
      (primrec_int_mul.comp hd (fst.comp fst)))

/-- **The graph code of a marked code is primitive recursive.** -/
theorem primrec_toGraphCode : Primrec toGraphCode := by
  have hw : Primrec fun w : EndWords => w.gens :=
    Primrec.cond fst
      (list_cons.comp (fst.comp snd) (list_cons.comp (fst.comp (snd.comp snd))
        (list_cons.comp (snd.comp (snd.comp snd)) (const []))))
      (list_cons.comp (fst.comp snd) (list_cons.comp (fst.comp (snd.comp snd)) (const [])))
  have hi : Primrec₂ EndWords.images :=
    (Primrec.cond (fst.comp snd) (primrec_annulusImages.comp (fst.pair (snd.comp snd)))
      (primrec_torusImages.comp (fst.pair
        ((fst.comp (snd.comp snd)).pair (fst.comp (snd.comp (snd.comp snd))))))).to₂
  have hz : Primrec₂ (List.zip : List GenWord → List GenWord → List (GenWord × GenWord)) := by
    have h : Primrec fun p : List GenWord × List GenWord =>
        (List.range (min p.1.length p.2.length)).map fun i => (p.1.getD i [], p.2.getD i []) :=
      list_map (list_range.comp (nat_min.comp (list_length.comp fst) (list_length.comp snd)))
        (((list_getD []).comp (fst.comp fst) snd).pair
          ((list_getD []).comp (snd.comp fst) snd)).to₂
    refine h.of_eq fun p => List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_range, lt_min_iff] at hi
    simp [hi.1, hi.2]
  have hp : Primrec₂ fun (c : MarkedCode) (d : MarkedGlue) =>
      ((d.1.1.1, d.1.2.1), c.pairs d) :=
    (((fst.comp (fst.comp (fst.comp snd))).pair (fst.comp (snd.comp (fst.comp snd)))).pair
      (hz.comp (hw.comp (primrec_endWords.comp fst (fst.comp (fst.comp snd))))
        (hi.comp (snd.comp snd) (primrec_endWords.comp fst (snd.comp (fst.comp snd)))))).to₂
  exact (list_map fst (fst.comp snd).to₂).pair (list_map snd hp)

/-- **The glued pairs of numbered ends are primitive recursive.** -/
theorem primrec_glues : Primrec glues := by
  have ha : Primrec₂ fun (c : MarkedCode) (d : MarkedGlue) => c.endNumber d.1.1 :=
    (primrec_endNumber.comp fst (fst.comp (fst.comp snd))).to₂
  have hb : Primrec₂ fun (c : MarkedCode) (d : MarkedGlue) => c.endNumber d.1.2 :=
    (primrec_endNumber.comp fst (snd.comp (fst.comp snd))).to₂
  exact list_flatMap snd (list_cons.comp (((ha.comp fst snd).pair (hb.comp fst snd)).pair
      (snd.comp snd))
    (list_cons.comp (((hb.comp fst snd).pair (ha.comp fst snd)).pair
      (primrec_constantsInv.comp (snd.comp snd))) (const []))).to₂

/-- **The test of marked codes is primitive recursive.** -/
theorem primrec_isWellFormed : Primrec isWellFormed := by
  have ht : Primrec₂ glueTest := by
    have hw : Primrec fun p : MarkedCode × MarkedGlue => (p.1.endWords p.2.1.1).1 :=
      fst.comp (primrec_endWords.comp fst (fst.comp (fst.comp snd)))
    have hdet : Primrec fun p : MarkedCode × MarkedGlue =>
        (p.2.2.1.1 * p.2.2.2.2 - p.2.2.1.2 * p.2.2.2.1).natAbs :=
      primrec_int_natAbs.comp (int_sub.comp
        (primrec_int_mul.comp (fst.comp (fst.comp (snd.comp snd)))
          (snd.comp (snd.comp (snd.comp snd))))
        (primrec_int_mul.comp (snd.comp (fst.comp (snd.comp snd)))
          (fst.comp (snd.comp (snd.comp snd)))))
    exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.nat_lt.comp (snd.comp (fst.comp (fst.comp snd)))
        (primrec_numEnds.comp fst (fst.comp (fst.comp (fst.comp snd))))).decide
      (Primrec.nat_lt.comp (snd.comp (snd.comp (fst.comp snd)))
        (primrec_numEnds.comp fst (fst.comp (snd.comp (fst.comp snd))))).decide)
      (Primrec.eq.comp hw (fst.comp (primrec_endWords.comp fst (snd.comp (fst.comp snd))))).decide)
      (Primrec.eq.comp hdet (const 1)).decide)
      (Primrec.or.comp (Primrec.not.comp hw) (Primrec.and.comp
        (Primrec.eq.comp (snd.comp (fst.comp (snd.comp snd))) (const 0)).decide
        (Primrec.eq.comp (fst.comp (snd.comp (snd.comp snd))) (const 0)).decide))).to₂
  have hends : Primrec gluedEnds :=
    list_map primrec_glues (fst.comp (fst.comp snd)).to₂
  refine Primrec.and.comp (Primrec.and.comp
    (GraphCode.primrec_isWellFormed.comp primrec_toGraphCode)
    (primrec_all_range (list_length.comp snd)
      (ht.comp fst ((list_getD _).comp (snd.comp fst) snd)).to₂))
    (primrec_all_range (list_length.comp hends) ?_)
  exact (Primrec.eq.comp (list_idxOf.comp
    ((list_getD 0).comp (hends.comp fst) snd) (hends.comp fst)) snd).decide.to₂

end Computability

end MarkedCode

end LowDimensionalTopology
