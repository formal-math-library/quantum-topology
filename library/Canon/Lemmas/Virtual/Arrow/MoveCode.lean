/-
The signed code of the classical crossings of a diagram under virtual moves.
-/
import Canon.Lemmas.Virtual.Arrow.ClassicalCode
import Canon.Virtual.DiagramMoves

/-!
# Virtual moves rename the classical code

The classical crossings of a virtual link diagram have a signed code, in which virtual crossings are
passed unnoticed.  Isotopies, virtual moves and mixed moves rename its crossings.

## Main definitions and results

* `Virtual.Arrow.diagramCode`: the code of the classical crossings.
* `Virtual.Arrow.iso_diagramCode_of_isPlanarIsotopic`,
  `Virtual.Arrow.iso_diagramCode_of_isVirtualMove`: the moves that rename it.
-/

open Diagram Reidemeister

namespace Reidemeister.GaussCode

variable {C C' C'' : Type*} {G : GaussCode C} {G' : GaussCode C'} {G'' : GaussCode C''}

/-- Keeping all names is a renaming. -/
theorem Iso.refl (G : GaussCode C) : G.Iso G := ⟨Equiv.refl _, rfl⟩

/-- A renaming can be undone. -/
theorem Iso.symm (h : G.Iso G') : G'.Iso G := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e.symm, ext (Equiv.ext fun p => by simp) (funext fun c => by simp) rfl⟩

/-- Two renamings one after the other are a renaming. -/
theorem Iso.trans (h : G.Iso G') (h' : G'.Iso G'') : G.Iso G'' := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨e', rfl⟩ := h'
  exact ⟨e.trans e', rfl⟩

end Reidemeister.GaussCode

namespace Virtual.Arrow

/-- The classical signed code of a diagram. -/
noncomputable def diagramCode (X : OrientedDiagram) : GaussCode X.ClassicalCrossing :=
  (gaussOfPD X.code X.orientation).classicalCode X.isVirtual

variable {X Y : OrientedDiagram}

/-- An isotopy renames the classical code. -/
theorem iso_diagramCode_of_isPlanarIsotopic (h : X.IsPlanarIsotopic Y) :
    (diagramCode X).Iso (diagramCode Y) := by
  obtain ⟨hl, e, r, hedge, hV, hover, hdir⟩ := h
  exact classicalCode_eq_map_of_erase (f := e) (cs := []) List.nodup_nil
    (fun b hb => absurd hb List.not_mem_nil) e.injective
    (fun b => iff_of_false List.not_mem_nil fun hb => hb (e.symm b) (e.apply_symm_apply b))
    hl hedge hV hover hdir

/-- Erasing virtual crossings renames the classical code. -/
theorem iso_diagramCode_of_erases {cs : List Y.code.Crossing} (hnd : cs.Nodup)
    (hvirt : ∀ b ∈ cs, Y.isVirtual b = true) (h : OrientedDiagram.Erases Y cs X) :
    (diagramCode X).Iso (diagramCode Y) := by
  obtain ⟨hl, f, r, hf, hcs, hedge, hV, hover, hdir⟩ := h
  exact classicalCode_eq_map_of_erase hnd hvirt hf hcs hl hedge hV hover hdir

/-- A triangle with two virtual crossings or three renames the classical code. -/
theorem iso_diagramCode_of_flipsAt {a b c : X.code.Dart} (hT : OrientedDiagram.IsTriangle X a b c)
    (hb : X.isVirtual b.1 = true) (hc : X.isVirtual c.1 = true)
    (h : OrientedDiagram.FlipsAt X a b c Y) : (diagramCode X).Iso (diagramCode Y) := by
  obtain ⟨hl, e, r, hedge, hV, hover, hdir⟩ := h
  obtain ⟨hab, hbc, hac, h₁, h₂, h₃⟩ := hT
  exact classicalCode_flip_invisible hab hbc hac h₁ h₂ h₃ hb hc e hl hedge hV hover hdir

/-- A virtual or mixed move renames the classical code. -/
theorem iso_diagramCode_of_isVirtualMove (h : X.IsVirtualMove Y) :
    (diagramCode X).Iso (diagramCode Y) := by
  have hcurl : ∀ {U V}, OrientedDiagram.AddsCurl true U V →
      (diagramCode U).Iso (diagramCode V) := by
    rintro U V ⟨d, -, hv, hE⟩
    exact iso_diagramCode_of_erases (List.nodup_singleton _) (fun b hb => by
      rw [List.mem_singleton.1 hb, hv]) hE
  have hbigon : ∀ {U V}, OrientedDiagram.AddsVirtualBigon U V →
      (diagramCode U).Iso (diagramCode V) := by
    rintro U V ⟨a, b, ⟨hab, -, -⟩, ha, hb, hE⟩
    refine iso_diagramCode_of_erases (by simp [hab]) (fun x hx => ?_) hE
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  have hvirt : ∀ {U V}, OrientedDiagram.FlipsVirtualTriangle U V →
      (diagramCode U).Iso (diagramCode V) := by
    rintro U V ⟨a, b, c, hT, -, hb, hc, hF⟩
    exact iso_diagramCode_of_flipsAt hT hb hc hF
  have hmixed : ∀ {U V}, OrientedDiagram.FlipsMixedTriangle U V →
      (diagramCode U).Iso (diagramCode V) := by
    rintro U V ⟨a, b, c, hT, -, hb, hc, hF⟩
    exact iso_diagramCode_of_flipsAt hT hb hc hF
  rcases h with (h | h) | (h | h) | (h | h) | (h | h)
  exacts [hcurl h, (hcurl h).symm, hbigon h, (hbigon h).symm, hvirt h, (hvirt h).symm, hmixed h,
    (hmixed h).symm]

end Virtual.Arrow
