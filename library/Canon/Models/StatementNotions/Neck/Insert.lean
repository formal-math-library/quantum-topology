/-
The neck relation inside diagrams.
-/
import Canon.Models.StatementNotions.Neck.Relation

/-!
# Cutting a neck

Let a diagram arise by putting the model tube into a ball of an outer diagram and another by
putting the model discs there.  If one connected piece of the second surface holds both tips, then
in `gl₂` homology the first has twice the value of the second with one dot on that piece.

## Main results

* `StatementNotions.of_evaluate_tube_of_isPreconnected`: the relation.
-/

open scoped Manifold ContDiff Topology DirectSum
open Lasagna Lasagna.TubeNeck Set Metric Function

noncomputable section

namespace StatementNotions

open FoldModel (neckLink)

variable {k : Type} [Field k] {A : Theory.{0} k 2}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} {ι : Type} [Fintype ι] [LinearOrder ι]
  {L : ι → SphereLink} {T : SphereLink}
  {W S : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink}
  {O : Diagram (fun i : Option ι => i.elim neckLink L) T} {D D₀ : Diagram L T}

/-- Dots are numbered as the only ball. -/
local instance : LinearOrder (Option Empty) := optionOrder Empty

/-- A dot of the discs is one of the diagram they are put in. -/
theorem exists_dotted_value
    (hins : IsInsertion S O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D₀.ball) D₀.surface)
    {G : Diagram dotLinks neckLink} (hG : S.IsDottedOn G) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    ∃ F : Diagram (fun b : Option ι => b.elim roundUnknot L) T, D₀.IsDottedOn F ∧
      (F.ball none).toFun 0 = (O.ball none).toFun ((G.ball none).toFun 0) ∧
      letI := optionOrder ι
      feed A O d v (DirectSum.of (fun q => A.space neckLink q) (G.surface.degree 2 dotDegree)
          (A.evaluate G dotDegree (dotLabel x))) =
        DirectSum.of (fun q => A.space T q)
          (F.surface.degree 2 fun b : Option ι => b.elim (0, ((2 : ℕ) : ℤ) - 1) d)
          (A.evaluate F (fun b : Option ι => b.elim (0, ((2 : ℕ) : ℤ) - 1) d) fun b => match b with
            | none => x
            | some j => v j) := by
  obtain ⟨E₀, hE₀b, hE₀S⟩ : ∃ E₀, Diagram.ball E₀ =
      Sum.elim (fun e : Empty => e.elim) D₀.ball ∧ E₀.surface = D₀.surface :=
    ⟨DotSlide.withEmpty D₀, rfl, rfl⟩
  rw [← hE₀b, ← hE₀S] at hins
  obtain ⟨F₀, H, hF₀, hF₀b, hHb, hHS, hinsH⟩ := exists_insertion_dotted_inner hins hG
  let e : Option Empty ⊕ ι ≃ Option ι :=
    { toFun := fun i => match i with
        | .inl _ => none
        | .inr j => some j
      invFun := fun b => match b with
        | none => .inl none
        | some j => .inr j
      left_inv := by rintro ((_ | z) | j) <;> first | rfl | exact z.elim
      right_inv := by rintro (_ | j) <;> rfl }
  obtain ⟨F, hFb, hFS⟩ := H.exists_rename (L' := fun b : Option ι => b.elim roundUnknot L) e.symm
    (by rintro (_ | j) <;> rfl)
  have h0 : F.ball none = F₀.ball none := (hFb none).trans (hHb _)
  have hE : E₀.surface = D₀.surface := hE₀S
  refine ⟨F, ⟨fun i y hy => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hFb (some i), show e.symm (some i) = .inr i from rfl, hHb]
    exact (hF₀.ball_eq (.inr i) hy).trans
      (congrArg (fun φ : Ball (Manifold.Orientation.euclidean 4) => φ.toFun y)
        (congrFun hE₀b (.inr i)))
  · rw [h0, ← hE]; exact hF₀.inter
  · rw [hFS, hHS, h0, ← hE]; exact hF₀.carrier
  · rw [hFS, hHS, h0, ← hE]; exact hF₀.frames
  · rw [hFS, hHS, h0, ← hE]; exact hF₀.normal
  · rw [h0]; exact hF₀b (by simp)
  · let _ := optionOrder ι
    let _ := sumOrder (Option Empty) ι
    let w : ∀ i, A.space (Sum.elim dotLinks L i) (Sum.elim dotDegree d i) := fun i => match i with
      | .inl o => dotLabel x o
      | .inr j => v j
    refine (feed_value A G O H hinsH dotDegree d w).symm.trans ?_
    symm
    rw [A.of_evaluate_eq_of_renamed H F e
      (fun i y _ => by rw [hFb, Equiv.symm_apply_apply]) ⟨by rw [hFS], by rw [hFS], by rw [hFS]⟩
      (by rintro ((_ | z) | j) <;> first | rfl | exact z.elim)
      (by rintro ((_ | z) | j) <;> first | rfl | exact z.elim)
      (v := w) (by rintro ((_ | z) | j) <;> first | exact HEq.rfl | exact z.elim),
      koszulSign_of_strictMono, Units.val_one, one_smul]
    intro i j h
    have h' := DotSlide.sumOrder_lt_iff.1 h
    rcases i with (_ | z) | i <;> rcases j with (_ | z') | j
    all_goals first
      | exact z.elim
      | exact z'.elim
      | exact absurd (Sum.lex_inl_inl.1 h') (lt_irrefl _)
      | exact DotSlide.optionOrder_none_lt _
      | exact absurd h' Sum.lex_inr_inl
      | exact DotSlide.optionOrder_some_lt_iff.2 (Sum.lex_inr_inr.1 h')

/-- **A neck cut beside a connected piece** that holds both tips: twice the value with one dot on
the piece. -/
theorem of_evaluate_tube_of_isPreconnected (hA : A.HasUnlinkValues) (hx : A.IsDot x)
    (hW : IsTubeModel W) (hS : IsDiscsModel S)
    (hD : IsInsertion W O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D.ball) D.surface)
    (hD₀ : IsInsertion S O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D₀.ball) D₀.surface)
    {G : Diagram (fun b : Option ι => b.elim roundUnknot L) T} (hG : D₀.IsDottedOn G)
    {Z : Set Space} (hZ : IsPreconnected Z) (hZS : Z ⊆ D₀.surface.carrier \ D₀.surface.boundary)
    (hc : (G.ball none).toFun 0 ∈ Z) (htips : ∀ b, (O.ball none).toFun (tipPoint b) ∈ Z)
    (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    letI := optionOrder ι
    DirectSum.of (fun q => A.space T q) (D.surface.degree 2 d) (A.evaluate D d v) =
      (2 : k) • DirectSum.of (fun q => A.space T q)
        (G.surface.degree 2 fun b : Option ι => b.elim (0, ((2 : ℕ) : ℤ) - 1) d)
        (A.evaluate G (fun b : Option ι => b.elim (0, ((2 : ℕ) : ℤ) - 1) d) fun b =>
          match b with
          | none => x
          | some j => v j) := by
  choose G' hG' hG'O hG'0 hG'n using fun b => S.exists_isDottedOn
    (hS.1.superset (tipPoint_mem b)) (tipPoint_notMem_boundary b S) isOpen_univ (mem_univ _)
  choose F hF hF0 hFv using fun b => exists_dotted_value (x := x) hD₀ (hG' b) d v
  let _ := optionOrder ι
  refine (feed_value_outer A W O D hD d v).trans ?_
  rw [of_evaluate_tubeModel hA hx hW hS hG' hG'0, map_add, hFv, hFv, two_smul]
  have hs := fun b => A.of_evaluate_eq_of_slide hG (hF b) hZ hZS hc
    (show ((F b).ball none).toFun 0 ∈ Z by rw [hF0, hG'0]; exact htips b)
    (fun o : Option ι => o.elim (0, ((2 : ℕ) : ℤ) - 1) d)
  exact congrArg₂ (· + ·) (hs true _) (hs false _)

end StatementNotions

end
