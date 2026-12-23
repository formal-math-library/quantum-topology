/-
Virtual links are the classes of diagrams with virtual crossings and the classes of Gauss diagrams.
-/
import Canon.Bridge.Proofs.Virtual.GoussarovPolyakViro
import Canon.Lemmas.Diagram.TriangleSmoothings
import Canon.Lemmas.Links3.Proofs.Virtual.GaussMoves
import Canon.Published3.Virtual.GaussOfDiagram

/-!
# Virtual links as diagrams and as Gauss diagrams

A virtual link is a class of link diagrams with virtual crossings, or a class of Gauss diagrams.
The Gauss diagram of a diagram with its virtual crossings deleted makes the two notions one.

## Main results

* `Virtual.equivalent_iff_toVirtualLink_eq`: the theorem of Goussarov, Polyak and Viro.
* `Virtual.exists_virtualLink_equiv`: the bijection between the two kinds of classes.
-/

open Function Reidemeister Virtual.Arrow
open Published3 (gaussDiagramOf passageEquiv)
open Published3.GaussDiagram (toVirtualLink)
open Published3.Links.GaussDiagrams SharedLemmasB

namespace Virtual

/-- The Gauss diagram of all crossings has the signed Gauss code of the diagram. -/
theorem signedCode_gaussDiagramOf (P : Diagram.PD) (o : P.Orientation) :
    (linkGaussEquiv (gaussDiagramOf P o)).signedCode = gaussOfPD P o := by
  refine GaussCode.ext (Equiv.ext fun p => ?_) (funext fun c => ?_) rfl
  · obtain ⟨d, hd, rfl⟩ : ∃ d : P.Dart, o.out d = true ∧ pdPassage P d = p :=
      ⟨pdOutDart P o p, out_pdOutDart P o p, pdPassage_pdOutDart P o p⟩
    have h1 := linkGaussEquiv_next (gaussDiagramOf P o) (passageEquiv P o ⟨d, hd⟩)
    have h2 : (gaussDiagramOf P o).next (passageEquiv P o ⟨d, hd⟩) =
        ((P.edge d).1, !P.isOver (P.edge d)) := by
      rw [← P.isOver_opp (P.edge d)]
      exact congrArg (fun x : {d : P.Dart // o.out d = true} =>
        ((P.edge x.1).1, !P.isOver (P.opp (P.edge x.1))))
          ((passageEquiv P o).symm_apply_apply ⟨d, hd⟩)
    have h3 : (linkGaussEquiv (gaussDiagramOf P o)).next (d.1, !!P.isOver d) =
        ((P.edge d).1, !!P.isOver (P.edge d)) := h1.trans (congrArg _ h2)
    rw [Bool.not_not, Bool.not_not] at h3
    exact h3.trans (gaussOfPD_nxt_pdPassage P o d hd).symm
  · have h : ∀ b : Bool,
        decide ((if (if b then (1 : ℤ) else -1) = 1 then (1 : ℤˣ) else -1) = 1) = b := by decide
    exact h _

variable {X Y : OrientedDiagram} {A B : LinkGaussDiagram}

/-- A Gauss diagram is that of a diagram without its virtual crossings exactly when it has the
signed code of the classical crossings. -/
theorem isDeletion_iff_iso : (gaussDiagramOf X.code X.orientation).IsDeletion
    ({c | X.isVirtual c = true} : Finset X.code.Crossing) A ↔
      (linkGaussEquiv A).signedCode.Iso (diagramCode X) := by
  have hcl := GaussCode.classicalCode_embeds (gaussOfPD X.code X.orientation) X.isVirtual
  have hmem : ∀ c : X.code.Crossing, c ∈ GaussCode.virtualList X.isVirtual ↔
      ∀ z : X.ClassicalCrossing, z.1 ≠ c := fun c => by
    rw [GaussCode.mem_virtualList]
    refine ⟨fun h z hz => ?_, fun h => ?_⟩
    · rw [← hz, z.2] at h
      exact Bool.false_ne_true h
    · by_contra hc
      exact h ⟨c, Bool.eq_false_iff.2 hc⟩ rfl
  let S : Finset X.code.Crossing := {c | X.isVirtual c = true}
  have key := Canon.GaussDiagram.isErasure_iff_embeds
    (G := linkGaussEquiv (gaussDiagramOf X.code X.orientation)) (H := linkGaussEquiv A) (S := S)
    (cs := GaussCode.virtualList X.isVirtual) (Finset.nodup_toList _)
    fun c => (Finset.mem_filter_univ (p := fun c : X.code.Crossing => X.isVirtual c = true) c).trans
      GaussCode.mem_virtualList.symm
  rw [signedCode_gaussDiagramOf] at key
  refine (isErasure_linkGaussEquiv_iff _ _ _).symm.trans (key.trans ⟨?_, ?_⟩)
  · rintro ⟨f, h, hr⟩
    refine GaussCode.Embeds.exists_eq_map h hcl (Set.ext fun c => not_iff_not.1 ?_)
    exact not_exists.trans (((hr c).symm.trans (hmem c)).trans not_exists.symm)
  · rintro ⟨e, he⟩
    have h := embeds_map (linkGaussEquiv A).signedCode e
    rw [← he] at h
    refine ⟨_, GaussCode.Embeds.trans h hcl, fun c => (hmem c).trans ?_⟩
    exact (e.forall_congr_right (q := fun z : X.ClassicalCrossing => z.1 ≠ c)).symm

/-- **The theorem of Goussarov, Polyak and Viro.**  Two diagrams with virtual crossings represent
the same virtual link exactly when the Gauss diagrams of their classical crossings do. -/
theorem equivalent_iff_toVirtualLink_eq
    (hA : (gaussDiagramOf X.code X.orientation).IsDeletion
      ({c | X.isVirtual c = true} : Finset X.code.Crossing) A)
    (hB : (gaussDiagramOf Y.code Y.orientation).IsDeletion
      ({c | Y.isVirtual c = true} : Finset Y.code.Crossing) B) :
    X.Equivalent Y ↔ toVirtualLink A = toVirtualLink B := by
  rw [equivalent_iff_isVirtuallyEquivalent (isDeletion_iff_iso.1 hA) (isDeletion_iff_iso.1 hB),
    ← virtualLinkEquiv.apply_eq_iff_eq, virtualLinkEquiv_toVirtualLink,
    virtualLinkEquiv_toVirtualLink]
  exact (Quotient.eq (r := Canon.GaussDiagram.virtualSetoid)).symm

/-- **Virtual links.**  The classes of link diagrams with virtual crossings are the virtual links
given by Gauss diagrams: the virtual link of a diagram is that of its Gauss diagram without the
virtual crossings. -/
theorem exists_virtualLink_equiv : ∃ Φ : Quot OrientedDiagram.Equivalent ≃ VirtualLink,
    ∀ (X : OrientedDiagram) (A : LinkGaussDiagram),
      (gaussDiagramOf X.code X.orientation).IsDeletion
        ({c | X.isVirtual c = true} : Finset X.code.Crossing) A →
          Φ (Quot.mk _ X) = toVirtualLink A := by
  have h1 : ∀ X : OrientedDiagram, ∃ A : LinkGaussDiagram,
      (gaussDiagramOf X.code X.orientation).IsDeletion
        ({c | X.isVirtual c = true} : Finset X.code.Crossing) A := fun X => by
    obtain ⟨G, hG⟩ := exists_signedCode_iso X
    exact ⟨linkGaussEquiv.symm G, isDeletion_iff_iso.2 (by rwa [Equiv.apply_symm_apply])⟩
  choose A hA using h1
  refine ⟨Equiv.ofBijective (Quot.lift (fun X => toVirtualLink (A X)) fun X Y h =>
    (equivalent_iff_toVirtualLink_eq (hA X) (hA Y)).1 h) ⟨?_, ?_⟩, fun X B hB =>
      (equivalent_iff_toVirtualLink_eq (hA X) hB).1 (.refl X)⟩
  · rintro ⟨X⟩ ⟨Y⟩ h
    exact Quot.sound ((equivalent_iff_toVirtualLink_eq (hA X) (hA Y)).2 h)
  · rintro ⟨B⟩
    obtain ⟨X, hX⟩ :=
      SharedLemmas.CodeRealisation.exists_diagramCode_eq_map (linkGaussEquiv B).signedCode
    exact ⟨Quot.mk _ X,
      (equivalent_iff_toVirtualLink_eq (hA X) (isDeletion_iff_iso.2 hX)).1 (.refl X)⟩

end Virtual
