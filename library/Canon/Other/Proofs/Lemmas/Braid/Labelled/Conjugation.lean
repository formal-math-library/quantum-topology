import Canon.Other.Proofs.Lemmas.Braid.Closure.Linking
import Canon.Other.Proofs.Lemmas.Braid.Closure.CrossingSumMoves
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Isotopy

/-!
# Labelled closures of conjugate braids

A labelled closure of a braid is a labelled closure, the labels carried along, of every conjugate
of it: the isotopy of the closed links keeps the labels, and the framing numbers are the sums over
the crossings between positions of one label, which conjugation keeps.

## Main results

* `Canon.BraidGroup.IsLabelledClosure.conj`
* `Canon.BraidGroup.IsFramedClosure.isIsotopic`: a braid has one framed closure up to isotopy.
-/

noncomputable section

namespace Canon.BraidGroup

open BraidWord

variable {n : ℕ} {β : BraidGroup n} {F : SpatialFramedLink} {f : Fin n → Fin F.numComponents}

/-- The framing number of a component of a labelled closure as a sum over the crossings. -/
theorem IsLabelledClosure.framingNumber_eq_crossingLabelSum {w : BraidWord n}
    (h : IsLabelledClosure (ofWord w) F f) (i : Fin F.numComponents) :
    F.framingNumber i = crossingLabelSum (fun a b : ℤ => a * b) w
      ((fun k => if k = i then 1 else 0) ∘ f) := by
  rw [h.crossingLabelSum_eq fun a b => mul_comm a b]
  simp [SpatialFramedLink.linkingMatrix]

/-- Labelled closures of conjugate braids with labels carried along have the same framing
numbers. -/
theorem IsLabelledClosure.framingNumber_eq_of_conj {v w : BraidWord n} {c : BraidGroup n}
    (h : IsLabelledClosure (ofWord v) F f) {G : SpatialFramedLink}
    {g : Fin n → Fin G.numComponents} (hG : IsLabelledClosure (ofWord w) G g)
    (hw : ofWord w = c⁻¹ * ofWord v * c) (e : Fin F.numComponents ≃ Fin G.numComponents)
    (he : ∀ p, e (f (toPerm c p)) = g p) (i : Fin F.numComponents) :
    G.framingNumber (e i) = F.framingNumber i := by
  have hf : ∀ p, f (toPerm (ofWord v) p) = f p := fun p =>
    (h.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  have hlab : (fun k => if k = e i then (1 : ℤ) else 0) ∘ g =
      ((fun k => if k = i then (1 : ℤ) else 0) ∘ f) ∘ toPerm c := by
    funext p
    simp only [Function.comp_apply, ← he p, e.injective.eq_iff]
  obtain ⟨u, hu, hsum⟩ := exists_crossingLabelSum_conj
    (G := fun a b : ℤ => a * b) (fun a b => mul_comm a b) v c
    ((fun k => if k = i then (1 : ℤ) else 0) ∘ f) fun p => by simp [hf p]
  rw [h.framingNumber_eq_crossingLabelSum, hG.framingNumber_eq_crossingLabelSum, hlab,
    crossingLabelSum_eq_of_ofWord_eq (fun a b => mul_comm a b) (hw.trans hu.symm), hsum]

/-- A labelled closure matched with a labelled blackboard closure of a conjugate word is a
labelled closure of it. -/
theorem IsLabelledClosure.of_isIsotopicMatching {v w : BraidWord n} {c : BraidGroup n}
    (h : IsLabelledClosure (ofWord v) F f) (hw : ofWord w = c⁻¹ * ofWord v * c) {L : Link}
    {g : Fin n → Fin L.numComponents} (hg : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (hC : IsLabelledClosure (ofWord w) (L.blackboard hg) g)
    (hm : F.toLink.IsIsotopicMatching L (f ∘ toPerm c) g) :
    IsLabelledClosure (ofWord w) F (f ∘ toPerm c) := by
  obtain ⟨e, ψ, r, hc, he⟩ := hm
  have hiso : F.IsIsotopicVia (L.blackboard hg) e :=
    SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (G := L.blackboard hg) e ψ r hc
      (h.framingNumber_eq_of_conj hC hw e he)
  obtain ⟨w', hw', L', hg', strand, e', hs, hl, he'⟩ := hC
  refine ⟨w', hw', L', hg', strand, e'.trans e.symm, hs, ?_, he'.trans hiso.symm⟩
  rwa [show (e'.trans e.symm).symm ∘ f ∘ toPerm c = e'.symm ∘ g from
    funext fun p => congrArg e'.symm (he p)]

/-- **A labelled closure is one of every conjugate, the labels carried along.** -/
theorem IsLabelledClosure.conj (h : IsLabelledClosure β F f) (c : BraidGroup n) :
    IsLabelledClosure (c⁻¹ * β * c) F (f ∘ toPerm c) := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨w, hw⟩ := ofWord_surjective (c⁻¹ * ofWord v * c)
  rw [← hw]
  obtain ⟨hg, hC⟩ := w.exists_isLabelledClosure_closedLink
  exact h.of_isIsotopicMatching hw hg.immersed hC
    (((h.isIsotopicMatching_closedLink (v := v) rfl).comp (toPerm c)).trans
      (isIsotopicMatching_closedLink_conj c hw))

/-- **A braid has one framed closure up to isotopy**, whatever word spells it. -/
theorem IsFramedClosure.isIsotopic {G : SpatialFramedLink} (hF : IsFramedClosure β F)
    (hG : IsFramedClosure β G) : F.IsIsotopic G := by
  obtain ⟨f, hf⟩ := isFramedClosure_iff_exists_isLabelledClosure.1 hF
  obtain ⟨g, hg⟩ := isFramedClosure_iff_exists_isLabelledClosure.1 hG
  obtain ⟨e, ψ, r, hr, he⟩ := hf.isIsotopicMatching hg
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  exact ⟨e, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq e ψ r hr
    (hf.framingNumber_eq_of_conj hg (c := 1) (by simp) e (by simpa using he))⟩

end Canon.BraidGroup
