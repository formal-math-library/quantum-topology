/-
The cutting of a recoloured ribbon diagram along the tails of a cutting of the diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Recolour
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord
import Canon.Lemmas.RibbonGraph.Tail.IsCut

/-!
# Cuttings of a recoloured diagram

A cutting of a ribbon diagram gives a cutting of the diagram with another colouring, along the
same tails and with the coupons in the same order (`RibbonGraphB.Diagram.Cutting.recolour`).
The two cut diagrams have the same ribbons, so the classes of their tangles have a common
member, for every splicing width that is small and fine
(`RibbonGraphB.Diagram.Cutting.exists_isClassOf_recolour`).

* `RibbonGraphB.Diagram.TailSystem.IsCut.tangleClass_eq`: the class of the tangles of a cut
  diagram does not depend on the splicing width.
* `RibbonGraphB.Diagram.Cutting.exists_tangleClass_eq`: the class of the tangles of the cut
  diagram of a cutting is the class of the diagram cut with any small fine width.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B A' B' : Boundary V} {D : Diagram A B}

namespace TailSystem

variable {τ : D.TailSystem}

/-- For a separated system of tails there are a window and a bound such that every splicing
width below the bound is fine with that window. -/
theorem exists_forall_isFine (hτ : τ.IsSeparated) :
    ∃ p : ℝ × ℝ, 0 < p.1 ∧ ∀ δ ∈ Ioo 0 p.1, τ.IsFine δ p.2 := by
  obtain ⟨η, -, h⟩ := exists_isFine hτ
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨(u, η), hu, fun δ hδ => hsub hδ⟩

namespace IsCut

variable {A₁ : Boundary V} {E E' : Diagram A₁ B}

/-- **The class of the tangles of a cut diagram does not depend on the splicing width.** Two
diagrams that are the diagram `D` cut along the same tails have the same class of tangles. -/
theorem tangleClass_eq (h : τ.IsCut E) (h' : τ.IsCut E') (hA₁ : A₁.IsCentred)
    (hB : B.IsCentred) :
    E.tangleClass h.coupons_eq_zero hA₁ hB = E'.tangleClass h'.coupons_eq_zero hA₁ hB := by
  obtain ⟨-, δ₁, h₁, δ, hδ, hE⟩ := h
  obtain ⟨-, δ₂, h₂, δ', hδ', hE'⟩ := h'
  have hall : ∀ s ∈ Ioo (0 : ℝ) (max δ₁ δ₂), ∃ F : Diagram A₁ B,
      F.HasStrands D.graph.cut (τ.cutStrand s) (τ.cutFraming s) := by
    intro s hs
    rcases lt_max_iff.1 hs.2 with hs' | hs'
    · exact h₁ s ⟨hs.1, hs'⟩
    · exact h₂ s ⟨hs.1, hs'⟩
  have hδm : δ ∈ Ioo (0 : ℝ) (max δ₁ δ₂) := ⟨hδ.1, lt_max_of_lt_left hδ.2⟩
  have hδm' : δ' ∈ Ioo (0 : ℝ) (max δ₁ δ₂) := ⟨hδ'.1, lt_max_of_lt_right hδ'.2⟩
  have hsm' : IsSmoothOn (fun _ : ℝ => τ) (Ioo 0 (max δ₁ δ₂)) :=
    ⟨fun c => ((τ c).chart_contDiff.comp contDiff_snd).contDiffOn, fun c => contDiffOn_const,
      fun c => contDiffOn_const, fun c => contDiffOn_const⟩
  have hne' : ∀ x ∈ Ioo (0 : ℝ) (max δ₁ δ₂), id x ≠ 0 := fun x hx => hx.1.ne'
  exact tangleClass_eq_of_hasStrands _ hA₁ hB _ (Γ := D.graph.cut)
    (γ := fun r p => τ.cutStrand p.1 r p.2) (ν := fun r p => τ.cutFraming p.1 r p.2)
    (fun r => hsm'.contDiffOn_cutStrand contDiffOn_id hne' r)
    (fun r => hsm'.contDiffOn_cutFraming isOpen_Ioo contDiffOn_id hne' r)
    hall hδm hδm' hE hE'

end IsCut

end TailSystem

namespace Cutting

/-- **The cut diagram of a cutting, with any small fine width.** The class of the tangles of
the cut diagram of a cutting is the class of the tangles of the diagram cut along the tails of
the cutting with any fine splicing width below a bound. -/
theorem exists_tangleClass_eq (X : D.Cutting) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ δ₁ > 0, ∀ (δ η : ℝ) (hf : X.tails.IsFine δ η), δ < δ₁ →
      X.diagram.tangleClass X.isCut.coupons_eq_zero (X.isCut.isCentred hA) hB =
        (X.tails.cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq).tangleClass rfl
          (X.isCut.isCentred hA) hB := by
  obtain ⟨δ₁, h₁, δ₀, hδ₀, -⟩ := X.isCut.exists_width
  refine ⟨δ₁, hδ₀.1.trans hδ₀.2, fun δ η hf hδ => ?_⟩
  have hcut : X.tails.IsCut
      (X.tails.cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq) :=
    ⟨X.isCut.pts_eq, δ₁, h₁, δ, ⟨hf.pos, hδ⟩,
      TailSystem.hasStrands_cutDiagram X.isClear.isSeparated hf _ X.isCut.pts_eq⟩
  exact X.isCut.tangleClass_eq hcut (X.isCut.isCentred hA) hB

variable (X : D.Cutting) (κ : D.graph.Colouring V)
  (hcov : ∀ top : Bool, ∀ a ∈ (if top then B' else A').pts,
    ∃ a₀ ∈ (if top then B else A).pts, a₀.1 = a.1)
  (hfree : ∀ top : Bool, ∀ a₀ ∈ (if top then B else A).pts, ∀ b, D.graph.IsFree b →
    D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top) →
    (a₀.1, a₀.2.1, κ.ribbon b.1, a₀.2.2.2) ∈ (if top then B' else A').pts)

/-- **The cutting of a recoloured diagram** along the tails of a cutting of the diagram, with
the coupons in the same order: its cut diagram is the recoloured diagram cut along these
tails. -/
def recolour : (D.recolour κ hcov hfree).Cutting :=
  have hτ := X.tails.recolour_isFanClear D κ hcov hfree X.isFanClear
  have hE := TailSystem.exists_isCut_bottom hτ.isClear.isSeparated
  have hr : (X.tails.recolour D κ hcov hfree).IsRightFooted := fun a ha c => by
    obtain ⟨a₀, ha₀, h⟩ := hcov false a ha
    rw [← h]
    exact X.isRightFooted a₀ ha₀ c
  { tails := X.tails.recolour D κ hcov hfree
    order := X.order
    bottom := (X.tails.recolour D κ hcov hfree).bottom hτ.isClear.isSeparated
    diagram := Classical.choose hE
    isFanClear := hτ
    isMonotone := X.isMonotone
    column_eq := X.column_eq
    isRightFooted := hr
    isFootOrder := X.isFootOrder
    isCut := Classical.choose_spec hE
    colWord_bottom := (X.tails.recolour D κ hcov hfree).colWord_eq X.isFootOrder hr rfl }

/-- The recoloured cutting is along the tails of the cutting. -/
@[simp]
theorem recolour_tails :
    (X.recolour κ hcov hfree).tails = X.tails.recolour D κ hcov hfree := rfl

/-- The recoloured cutting has the coupons in the order of the cutting. -/
@[simp]
theorem recolour_order : (X.recolour κ hcov hfree).order = X.order := rfl

/-- **The cut diagrams of a cutting and of the recoloured cutting have a common tangle.** For
some fine splicing width, the class of the tangles of the cut diagram of a cutting is the class
of the diagram cut with that width, and the tangle of the latter is a member of the class of
the tangles of the cut diagram of the recoloured cutting. -/
theorem exists_isClassOf_recolour (hA : A.IsCentred) (hB : B.IsCentred) (hA' : A'.IsCentred)
    (hB' : B'.IsCentred) :
    ∃ (δ η : ℝ) (hf : X.tails.IsFine δ η),
      X.diagram.tangleClass X.isCut.coupons_eq_zero (X.isCut.isCentred hA) hB =
        (X.tails.cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq).tangleClass rfl
          (X.isCut.isCentred hA) hB ∧
      ((X.recolour κ hcov hfree).diagram.tangleClass (X.recolour κ hcov hfree).isCut.coupons_eq_zero
        ((X.recolour κ hcov hfree).isCut.isCentred hA') hB').IsClassOf
          ((X.tails.cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq).tangle rfl
            (X.isCut.isCentred hA) hB) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := X.exists_tangleClass_eq hA hB
  obtain ⟨δ₂, hδ₂, h₂⟩ := (X.recolour κ hcov hfree).exists_tangleClass_eq hA' hB'
  obtain ⟨p, hp, hfine⟩ := TailSystem.exists_forall_isFine X.isClear.isSeparated
  have hm : 0 < min (min δ₁ δ₂) p.1 := lt_min (lt_min hδ₁ hδ₂) hp
  have hf : X.tails.IsFine (min (min δ₁ δ₂) p.1 / 2) p.2 :=
    hfine _ ⟨half_pos hm, (half_lt_self hm).trans_le (min_le_right _ _)⟩
  have hlt₁ : min (min δ₁ δ₂) p.1 / 2 < δ₁ :=
    (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt₂ : min (min δ₁ δ₂) p.1 / 2 < δ₂ :=
    (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hf' := X.tails.recolour_isFine D κ hcov hfree hf
  refine ⟨_, _, hf, h₁ _ _ hf hlt₁, ?_⟩
  rw [h₂ _ _ hf' hlt₂]
  have hs := TailSystem.hasStrands_cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq
  have hs' : ((X.recolour κ hcov hfree).tails.cutDiagram
      (X.recolour κ hcov hfree).isClear.isSeparated hf'
      (X.recolour κ hcov hfree).bottom (X.recolour κ hcov hfree).isCut.pts_eq).HasStrands
        D.graph.cut (X.tails.cutStrand (min (min δ₁ δ₂) p.1 / 2))
        (X.tails.cutFraming (min (min δ₁ δ₂) p.1 / 2)) := by
    rw [← X.tails.recolour_cutStrand D κ hcov hfree, ← X.tails.recolour_cutFraming D κ hcov hfree]
    exact TailSystem.hasStrands_cutDiagram _ hf' _ _
  exact (IsTangle.of_hasStrands hs hs' (isTangle_tangle _ rfl _ hB)).isClassOf _ _ hB'

end Cutting

end Diagram

end RibbonGraphB

end
