import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Bigon
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.FilledBracket
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MoveInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TriangleInvariance

/-!
# The degree of the equivalences of the moves

A renumbering, a bigon and a slid triangle give homotopy equivalences of brackets of degree zero
and a kink one of degree the change of the writhe, so equivalent codes have brackets related by an
equivalence of that degree (Bar-Natan, Theorem 4).
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open BarNatan CategoryTheory UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {k : Type*} [CommRing k]

/-- The sum of the signs of the crossings. -/
abbrev signSum (D : VirtualTangleDiagram b) : ℤ := D.numPositive - D.numNegative

/-- Renumbering keeps the sum of the signs. -/
theorem IsIso.signSum_eq (h : D.IsIso D') : D'.signSum = D.signSum := by
  obtain ⟨-, -, e, hsign, -⟩ := h
  have hcard : ∀ p, (Finset.univ.filter fun c => D'.isPositive c = p).card =
      (Finset.univ.filter fun c => D.isPositive c = p).card := fun p =>
    (Finset.card_equiv e fun c => by simp [hsign]).symm
  rw [signSum, signSum, numPositive, numPositive, numNegative, numNegative, hcard, hcard]

/-- Taking out a bigon keeps the sum of the signs. -/
theorem IsReidemeisterTwo.signSum_eq (h : D.IsReidemeisterTwo D') : D'.signSum = D.signSum := by
  obtain ⟨-, c, d, s, t, e, hk, he, hsign⟩ := h
  have hp := numPositive_of_isErasure he hsign
  have hn := numNegative_of_isErasure he hsign
  have hd := isPositive_of_isBigon hk
  rw [Finset.filter_insert, Finset.filter_singleton, hd] at hp hn
  cases hc : D.isPositive c <;> simp [hc] at hp hn <;>
    simp only [signSum] <;> omega

/-- Sliding a triangle keeps the sum of the signs. -/
theorem IsReidemeisterThree.signSum_eq (h : D.IsReidemeisterThree D') :
    D'.signSum = D.signSum := by
  obtain ⟨-, -, a, d, c, s, t, u, e, -, hsign, -⟩ := h
  have hcard : ∀ p, (Finset.univ.filter fun x => D'.isPositive x = p).card =
      (Finset.univ.filter fun x => D.isPositive x = p).card := fun p =>
    (Finset.card_equiv e fun x => by simp [hsign]).symm
  rw [signSum, signSum, numPositive, numPositive, numNegative, numNegative, hcard, hcard]

/-- Renumbering is a homotopy equivalence of degree zero. -/
theorem IsIso.exists_homotopyEquiv (h : D.IsIso D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    ∃ f : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD'),
      IsHomogeneousMap 0 f.hom ∧ IsHomogeneousMap 0 f.inv := by
  obtain ⟨hfree, -, e, hsign, hedge⟩ := h
  have he : IsRenumbering (D := D.toUnorientedVirtualTangleDiagram)
      (D' := D'.toUnorientedVirtualTangleDiagram) e := hedge
  let φ := finCongr hfree
  obtain ⟨g, hg, hg₀⟩ := exists_renumberIso (k := k) he φ hsign hD hD'
  have hr : ∀ B, (renumberState k he φ hD hD' B).hom ∈ UndottedCob.homDegree k 0 _ _ ∧
      (renumberState k he φ hD hD' B).inv ∈ UndottedCob.homDegree k 0 _ _ := fun B =>
    ⟨Submodule.smul_mem _ _
        (relabelIso_mem_homDegree _ (he.matching_eq hD hD' B)).1,
      Submodule.smul_mem _ _ (relabelIso_mem_homDegree _ (he.matching_eq hD hD' B)).2⟩
  refine ⟨HomotopyEquiv.ofIso g, fun r x B => ?_, fun r => inv_mem_homDegree
    (HomologicalComplex.Hom.isoApp g r) (renumberLayer e hsign r) _
    (fun x => (hr x.1).2) (hg r) (hg₀ r)⟩
  show g.hom.f r x B ∈ _
  by_cases hB : B = renumberLayer e hsign r x
  · subst hB
    rw [hg r x]
    exact (hr x.1).1
  · rw [hg₀ r x B hB]
    exact Submodule.zero_mem _

/-- Being planar together with brackets equivalent by maps of degree the change of the sum of
the signs. -/
def BracketEquivalentBySigns (k : Type*) [CommRing k] (D D' : VirtualTangleDiagram b) : Prop :=
  (D.IsPlanar ↔ D'.IsPlanar) ∧ ∀ (hD : D.IsPlanar) (hD' : D'.IsPlanar),
    ∃ f : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD'),
      IsHomogeneousMap (D.signSum - D'.signSum) f.hom ∧
        IsHomogeneousMap (D'.signSum - D.signSum) f.inv

/-- Being so equivalent is an equivalence relation. -/
theorem bracketEquivalentBySigns_equivalence :
    Equivalence (BracketEquivalentBySigns (b := b) k) where
  refl D := ⟨Iff.rfl, fun hD _ => ⟨HomotopyEquiv.refl _,
    by simpa [HomotopyEquiv.refl] using isHomogeneousMap_id (D.bracket k hD),
    by simpa [HomotopyEquiv.refl] using isHomogeneousMap_id (D.bracket k hD)⟩⟩
  symm h := ⟨h.1.symm, fun hD hD' =>
    let ⟨f, hf, hf'⟩ := h.2 hD' hD
    ⟨f.symm, hf', hf⟩⟩
  trans {D₁ D₂ D₃} h h' := ⟨h.1.trans h'.1, fun hD hD'' =>
    let ⟨f, hf, hf'⟩ := h.2 hD (h.1.1 hD)
    let ⟨g, hg, hg'⟩ := h'.2 (h.1.1 hD) hD''
    ⟨f.trans g,
      by simpa [HomotopyEquiv.trans] using hf.comp hg,
      by simpa [HomotopyEquiv.trans] using hg'.comp hf'⟩⟩

/-- Equivalent codes have brackets related by an equivalence of degree the change of the sum of
the signs. -/
theorem MoveEquiv.bracketEquivalentBySigns (h : D.MoveEquiv D') :
    BracketEquivalentBySigns k D D' := by
  refine h.induction bracketEquivalentBySigns_equivalence
    (fun E E' he => ⟨he.toUnoriented.isPlanar_iff, fun hE hE' => ?_⟩)
    (fun E E' hE hE' hm => ⟨iff_of_true hE hE', hm.exists_homotopyEquiv⟩)
    (fun E E' hE hE' hm => ⟨iff_of_true hE hE', fun hE hE' => ?_⟩)
    (fun E E' hE hE' hm => ⟨iff_of_true hE hE', fun hE hE' => ?_⟩)
  · rw [he.signSum_eq, sub_self]
    exact he.exists_homotopyEquiv hE hE'
  · rw [hm.signSum_eq, sub_self]
    exact hm.exists_homotopyEquiv hE hE'
  · rw [hm.signSum_eq, sub_self]
    exact hm.exists_homotopyEquiv hE hE'

end Canon.VirtualTangleDiagram

end
