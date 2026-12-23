import Canon.Lemmas.Vassiliev.PositiveResolutionDiagram
import Canon.Lemmas.Diagram.MarkedWord
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# A positive resolution of a singular knot on one code

Every singular knot in `ℝ³` with `k` double points has a positive complete resolution whose
`2 ^ k` knots are presented by one oriented code with `k` marked negative crossings: the knot of
the sequence `ε` is presented by the code in which the marked crossings with `ε j` true are
changed, to positive crossings.  The Gauss word of the marked crossings, read along the code, is
a code of the chord diagram of the singular knot.

## Main results

* `Diagram.PD.exists_isMarking_crossingChanges`: one marked code for a cube of plane diagrams.
* `Vassiliev.exists_positiveResolution_code`: the positive resolution on one code.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ}

/-- **One marked code for a cube of plane diagrams.** In the situation of
`Diagram.PD.exists_presents_crossingChanges` the darts of one code are placed, by the same
functions, on all the plane diagrams `D ε`: on `D ε` they are the darts of the code with the
crossings `c j`, `ε j` true, changed; and the crossing `c j` lies at the point of the parameters
`p j` and `q j`. -/
theorem exists_isMarking_crossingChanges (D : (Fin k → Bool) → PlaneDiagram 1) (p q : Fin k → ℝ)
    (hfun : ∀ ε i t, D ε i t = D (fun _ => false) i t)
    (hpq : ∀ j, D (fun _ => false) 0 (p j) = D (fun _ => false) 0 (q j) ∧
      ¬ SameParam (0 : Fin 1) 0 (p j) (q j))
    (hinj : ∀ j j', D (fun _ => false) 0 (p j) = D (fun _ => false) 0 (p j') → j = j')
    (hover : ∀ ε j, (D ε).IsOver 0 (p j) ↔ ε j = true)
    (hrest : ∀ ε s, (∀ j, D (fun _ => false) 0 s ≠ D (fun _ => false) 0 (p j)) →
      ((D ε).IsOver 0 s ↔ (D fun _ => false).IsOver 0 s)) :
    ∃ (P : PD) (o : P.Orientation) (comp : P.Dart → Fin 1) (par : P.Dart → ℝ)
      (c : Fin k → P.Crossing), Function.Injective c ∧
      P.IsMarking o (D fun _ => false) comp par ∧
      (∀ j, D (fun _ => false) (comp (c j, 0)) (par (c j, 0)) = D (fun _ => false) 0 (p j)) ∧
      ∀ ε : Fin k → Bool,
        (P.crossingChanges ((Finset.univ.filter fun j => ε j = true).image c)).IsMarking
          (o.crossingChanges ((Finset.univ.filter fun j => ε j = true).image c)) (D ε)
          comp par := by
  classical
  obtain ⟨P, o, comp, par, hm⟩ := exists_marking (D fun _ => false)
  have hmark : P.IsMarking o (D fun _ => false) comp par := hm
  have hcomp : ∀ d, comp d = 0 := fun d => Subsingleton.elim _ _
  have hex : ∀ j, ∃ c : P.Crossing,
      D (fun _ => false) (comp (c, 0)) (par (c, 0)) = D (fun _ => false) 0 (p j) := by
    intro j
    have hmem : D (fun _ => false) 0 (p j) ∈ (D fun _ => false).crossings :=
      ⟨0, 0, p j, q j, rfl, (hpq j).1.symm, (hpq j).2⟩
    obtain ⟨c, -, hc⟩ := hmark.bijOn.surjOn hmem
    exact ⟨c, hc⟩
  choose c hc using hex
  have hcinj : Function.Injective c := by
    intro j j' hjj
    apply hinj
    rw [← hc j, ← hc j', hjj]
  have huniq : ∀ (x : P.Crossing) (j : Fin k),
      D (fun _ => false) (comp (x, 0)) (par (x, 0)) = D (fun _ => false) 0 (p j) → x = c j :=
    fun x j hx => hmark.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) (hx.trans (hc j).symm)
  refine ⟨P, o, comp, par, c, hcinj, hmark, hc, fun ε =>
    hmark.crossingChanges (fun i t => hfun ε i t) _ fun x => ?_⟩
  have hx1 := hmark.apply_eq x
  rw [hcomp (x, 1)] at hx1 ⊢
  by_cases hj : ∃ j, D (fun _ => false) 0 (par (x, 1)) = D (fun _ => false) 0 (p j)
  · obtain ⟨j, hj⟩ := hj
    have hxc : x = c j := huniq x j (hx1.trans hj)
    have hmemS : x ∉ (Finset.univ.filter fun j => ε j = true).image c ↔ ε j = false := by
      rw [hxc, Finset.mem_image]
      constructor
      · intro h
        by_contra h'
        exact h ⟨j, by simpa using h', rfl⟩
      · rintro h ⟨j', hj', hcc⟩
        have hjj := hcinj hcc
        subst hjj
        simp [h] at hj'
    rw [hmemS]
    rcases (D fun _ => false).no_triple hj (hpq j).1 with h3 | h3 | h3
    · have e1 : ∀ ε' : Fin k → Bool, (D ε').IsOver 0 (par (x, 1)) ↔ ε' j = true := fun ε' =>
        ((D ε').over_iff_of_sameParam h3).trans (hover ε' j)
      rw [e1 ε, e1 fun _ => false]
      cases ε j <;> simp
    · exact absurd h3 (hpq j).2
    · have e1 : ∀ ε' : Fin k → Bool, (D ε').IsOver 0 (par (x, 1)) ↔ ε' j = false := fun ε' => by
        rw [(D ε').over_iff_of_sameParam h3]
        have hxor := (D ε').isOver_xor (i := 0) (j := 0) (s := q j) (t := p j)
          (by rw [hfun ε' 0 (q j), hfun ε' 0 (p j)]; exact (hpq j).1.symm)
          (fun h => (hpq j).2 h.symm)
        rw [hxor, hover]
        cases ε' j <;> simp
      rw [e1 ε, e1 fun _ => false]
      cases ε j <;> simp
  · rw [not_exists] at hj
    have hmemS : x ∉ (Finset.univ.filter fun j => ε j = true).image c := by
      rw [Finset.mem_image]
      rintro ⟨j, -, rfl⟩
      refine hj j (hx1.symm.trans ?_)
      exact hc j
    rw [hrest ε _ hj]
    simp [hmemS]

end PD

end Diagram

namespace Vassiliev

open Knot Diagram

variable {k : ℕ}

/-- **A positive resolution on one code.** Every singular knot `K` in `ℝ³` with `k` double points
has a positive complete resolution `T`, an oriented code `(P, o)` and `k` different crossings
`c j` of `P`, all negative, such that for every sequence `ε` of truth values the code with the
crossings `c j`, `ε j` true, changed is a diagram of the knot `T ε`; and the word of the marked
crossings, read along the code from any dart at which a strand arrives, is a Gauss code of the
chord diagram of `K`. -/
theorem exists_positiveResolution_code
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (P : PD) (o : P.Orientation) (c : Fin k → P.Crossing),
      K.IsPositiveResolution T ∧ Function.Injective c ∧ (∀ j, P.sign o (c j) = -1) ∧
      (∀ ε : Fin k → Bool,
        (P.crossingChanges ((Finset.univ.filter fun j => ε j = true).image c)).IsDiagramOf
          (o.crossingChanges ((Finset.univ.filter fun j => ε j = true).image c)) (T ε)) ∧
      ∀ a : P.Dart, o.out a = false →
        ∃ hw : ChordDiagram.IsCode ![PD.markedWord c a],
          ChordDiagram.OnCircles.mk ![PD.markedWord c a] hw = K.chordDiagram := by
  classical
  obtain ⟨T, D, p, q, hT, hD, hfun, hpq, hinj, hover, hrest, hdet, hbr⟩ :=
    exists_positiveResolution_planeDiagram K
  obtain ⟨P, o, comp, par, c, hc, hmark, hcp, hP⟩ :=
    PD.exists_isMarking_crossingChanges D p q hfun hpq hinj hover hrest
  have hcomp : ∀ d, comp d = 0 := fun d => Subsingleton.elim _ _
  set D₀ := D fun _ => false with hD₀
  -- the two strands through the crossing `c j` sit at the parameters `p j` and `q j`
  have hpar : ∀ j, (SameParam (0 : Fin 1) 0 (par (c j, 0)) (p j) ∧
      SameParam (0 : Fin 1) 0 (par (c j, 1)) (q j)) ∨
      (SameParam (0 : Fin 1) 0 (par (c j, 0)) (q j) ∧
        SameParam (0 : Fin 1) 0 (par (c j, 1)) (p j)) := by
    intro j
    have h0 : D₀ 0 (par (c j, 0)) = D₀ 0 (p j) := by
      have := hcp j
      rwa [hcomp] at this
    have h1 : D₀ 0 (par (c j, 1)) = D₀ 0 (p j) := by
      have := hmark.apply_eq (c j)
      rw [hcomp, hcomp] at this
      rw [← this]
      exact h0
    have hne : ¬ SameParam (0 : Fin 1) 0 (par (c j, 0)) (par (c j, 1)) := by
      have := hmark.not_sameParam (c j)
      rwa [hcomp, hcomp] at this
    rcases D₀.no_triple h0 (hpq j).1 with h3 | h3 | h3
    · rcases D₀.no_triple h1 (hpq j).1 with h4 | h4 | h4
      · exact absurd ⟨rfl, by
          obtain ⟨-, m, hm⟩ := h3
          obtain ⟨-, m', hm'⟩ := h4
          exact ⟨m - m', by push_cast; linarith⟩⟩ hne
      · exact absurd h4 (hpq j).2
      · exact Or.inl ⟨h3, h4⟩
    · exact absurd h3 (hpq j).2
    · rcases D₀.no_triple h1 (hpq j).1 with h4 | h4 | h4
      · exact Or.inr ⟨h3, h4⟩
      · exact absurd h4 (hpq j).2
      · exact absurd ⟨rfl, by
          obtain ⟨-, m, hm⟩ := h3
          obtain ⟨-, m', hm'⟩ := h4
          exact ⟨m - m', by push_cast; linarith⟩⟩ hne
  refine ⟨T, P, o, c, hT, hc, fun j => ?_, fun ε => ⟨D ε, ⟨comp, par, hP ε⟩, hD ε⟩,
    fun a ha => ?_⟩
  · -- the marked crossings are negative
    rw [← hmark.localWrithe_eq (c j), hcp j, (hpq j).1]
    have hq : D₀.IsOver 0 (q j) := by
      have h1 := D₀.isOver_xor (i := 0) (j := 0) (s := q j) (t := p j) (hpq j).1.symm
        (fun h => (hpq j).2 h.symm)
      rw [h1, hover]
      simp
    rw [D₀.localWrithe_of_over (hpq j).1.symm (fun h => (hpq j).2 h.symm) hq, if_neg]
    rw [planeDet_swap]
    have := hdet j
    linarith
  · -- the word of the marked crossings
    have hs : ∀ j b, ∃ d : P.Dart, d.1 = c j ∧
        SameParam (0 : Fin 1) 0 (par d) (K.branch j b).2 := by
      intro j b
      obtain ⟨b', hb1, hb2⟩ := hbr j
      have hcases : (K.branch j b).2 = p j ∨ (K.branch j b).2 = q j := by
        by_cases hbb : b = b'
        · exact Or.inl (by rw [hbb, hb1])
        · right
          have : b = !b' := by cases b <;> cases b' <;> simp_all
          rw [this, hb2]
      rcases hpar j with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hcases with h | h
      · exact ⟨(c j, 0), rfl, h ▸ h0⟩
      · exact ⟨(c j, 1), rfl, h ▸ h1⟩
      · exact ⟨(c j, 1), rfl, h ▸ h1⟩
      · exact ⟨(c j, 0), rfl, h ▸ h0⟩
    have hne : ∀ j, ¬ SameParam (0 : Fin 1) 0 (K.branch j true).2 (K.branch j false).2 := by
      intro j hsame
      obtain ⟨b', hb1, hb2⟩ := hbr j
      cases b'
      · rw [← hb1, ← show q j = (K.branch j true).2 from hb2] at hsame
        exact (hpq j).2 hsame.symm
      · rw [← hb1, ← show q j = (K.branch j false).2 from hb2] at hsame
        exact (hpq j).2 hsame
    obtain ⟨hw, hmk⟩ := hmark.mk_markedWord c hc (fun j b => (K.branch j b).2) hs hne a ha
    refine ⟨hw, hmk.trans ?_⟩
    unfold MarkedSingularLink.chordDiagram
    congr 1
    funext j b
    exact Prod.ext (Subsingleton.elim _ _) rfl

end Vassiliev
