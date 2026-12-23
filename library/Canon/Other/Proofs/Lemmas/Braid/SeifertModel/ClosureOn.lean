import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.GraphsLabels
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Isotopy
import Canon.Other.Proofs.Lemmas.Braid.Word.Level
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Ringed

/-!
# Closures on given sets

A braid has a closure on given sets of space, one for each position, when some labelled closure
has the set of each position as the component labelled by it. Ambient isotopies carry such
closures along, and two of them for one braid differ by an ambient isotopy. The meridians of two
links that correspond under an isotopy correspond under another one.

## Main definitions

* `Canon.BraidGroup.IsClosureOn`.

## Main results

* `Canon.BraidGroup.IsClosureOn.map`, `Canon.BraidGroup.IsClosureOn.exists_isotopy`;
* `Canon.BraidedGraphs.isClosureOn`;
* `Canon.Link.IsMeridianDisc.exists_isotopy`.
-/

noncomputable section

open Set Function Metric

namespace Canon

namespace BraidGroup

variable {n : ℕ} {β : BraidGroup n} {S S' : Fin n → Set (EuclideanSpace ℝ (Fin 3))}

/-- The braid has a labelled closure whose component at each position is the given set. -/
def IsClosureOn (β : BraidGroup n) (S : Fin n → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (F : SpatialFramedLink) (f : Fin n → Fin F.numComponents), β.IsLabelledClosure F f ∧
    Bijective f ∧ ∀ p, range (F.curve (f p)) = S p

/-- An ambient isotopy carries closures along. -/
theorem IsClosureOn.map (h : β.IsClosureOn S) (ψ : AmbientIsotopy) :
    β.IsClosureOn fun p => ψ.toFun 1 '' S p := by
  obtain ⟨F, f, ⟨w, hw, L, hg, strand, e, hp, hl, hiso⟩, hbij, hS⟩ := h
  have hF : F.IsIsotopicVia (F.stage ψ 1) (Equiv.refl _) :=
    ⟨ψ, fun _ => .id, fun _ _ => rfl, fun k => ((F.stage ψ 1).isFraming k).homotopic_refl⟩
  refine ⟨F.stage ψ 1, f, ⟨w, hw, L, hg, strand, e, hp, hl, ?_⟩, hbij, fun p => ?_⟩
  · have h2 := hiso.trans hF
    exact cast (congrArg _ (Equiv.trans_refl e)) h2
  · show range (ψ.toFun 1 ∘ F.curve (f p)) = ψ.toFun 1 '' S p
    rw [range_comp, hS p]

/-- Closures on the same sets. -/
theorem IsClosureOn.congr (h : β.IsClosureOn S) (hS : ∀ p, S p = S' p) : β.IsClosureOn S' :=
  funext hS ▸ h

/-- Two closures of one braid differ by an ambient isotopy that respects the positions. -/
theorem IsClosureOn.exists_isotopy (h : β.IsClosureOn S) (h' : β.IsClosureOn S') :
    ∃ ψ : AmbientIsotopy, ∀ p, ψ.toFun 1 '' S p = S' p := by
  obtain ⟨F, f, hf, -, hS⟩ := h
  obtain ⟨G, g, hg, -, hS'⟩ := h'
  obtain ⟨e, ψ, c, hc, he⟩ := hf.isIsotopicMatching hg
  refine ⟨ψ, fun p => ?_⟩
  rw [← hS p, ← hS' p, ← range_comp, ← he p]
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, (hc (f p) t).symm⟩)
    (range_subset_iff.2 fun t => ⟨(c (f p)).symm.toFun t, ?_⟩)
  exact (hc (f p) _).trans (congrArg _ ((c (f p)).toFun_symm t))

end BraidGroup

/-- Polar graphs with crossings after time zero, their strands numbered inwards at time zero, are
a closure of the product of their levels. -/
theorem BraidedGraphs.isClosureOn {n : ℕ} (G : BraidedGraphs n)
    (h0 : ∀ g ∈ G.crossings, 0 < g.time) (hw : ∀ g ∈ G.word, g.1 + 1 < n)
    (hord : ∀ p q : Fin n, p < q → G.radius q 0 < G.radius p 0) {β : BraidGroup n}
    (hβ : BraidGroup.levelProd n G.word = β) :
    β.IsClosureOn fun p => range (G.spaceCurve p) := by
  obtain ⟨w, hw', hprod⟩ := BraidGroup.exists_word_levelProd n hw
  refine ⟨G.link.blackboard G.isGeneric.immersed, id, ?_, bijective_id, fun p => rfl⟩
  rw [← hβ, ← hprod]
  refine G.isLabelledClosure hw' h0 id fun p => ?_
  rw [show (Finset.univ.filter fun j => G.radius (id p) 0 < G.radius j 0) = Finset.Iio p from
    Finset.ext fun j => ?_, Fin.card_Iio]
  simp only [id, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  refine ⟨fun h => ?_, hord j p⟩
  rcases lt_trichotomy j p with e | rfl | e
  · exact e
  · exact absurd h (lt_irrefl _)
  · exact absurd h (hord p j e).not_gt

/-- A meridian disc of a component and one of the matching component of an isotopic link have
their edges, and the links, carried onto one another by one ambient isotopy. -/
theorem Link.IsMeridianDisc.exists_isotopy {M M' : Link} {i : Fin M.numComponents}
    {η η' : ℂ → EuclideanSpace ℝ (Fin 3)} (h : M.IsMeridianDisc i η) (ψ : AmbientIsotopy)
    (e : Fin M.numComponents ≃ Fin M'.numComponents)
    (hM : ∀ k, ψ.toFun 1 '' range (M.curve k) = range (M'.curve (e k)))
    (h' : M'.IsMeridianDisc (e i) η') :
    ∃ χ : AmbientIsotopy, (∀ k, χ.toFun 1 '' range (M.curve k) = range (M'.curve (e k))) ∧
      χ.toFun 1 '' (η '' sphere 0 1) = η' '' sphere 0 1 := by
  obtain ⟨η₁, hη₁, hr⟩ := (show M.IsMeridian i fun u => η (rimPoint u) from
    ⟨η, h, by rw [← range_rimPoint, ← range_comp]; rfl⟩).map ψ e hM
  obtain ⟨G, ρ, hG, hρ, hax, hemb, hav⟩ := M'.exists_frameMap (e i)
  obtain ⟨φ, hφ, hφc⟩ := hη₁.exists_ambientIsotopy hG hax hemb hav hρ
  obtain ⟨φ', hφ', hφc'⟩ := h'.exists_ambientIsotopy hG hax hemb hav hρ
  have hinv : ∀ k t, φ'.symm.toFun 1 (φ.toFun 1 (M'.curve k t)) = M'.curve k t := fun k t => by
    show φ'.invFun 1 _ = _
    rw [hφ k t]
    conv_lhs => rw [← hφ' k t, φ'.left_inv]
  refine ⟨(ψ.trans φ).trans φ'.symm, fun k => ?_, ?_⟩
  · show (φ'.symm.toFun 1 ∘ φ.toFun 1 ∘ ψ.toFun 1) '' _ = _
    rw [← comp_assoc, image_comp, hM, ← range_comp]
    exact congrArg range (funext (hinv (e k)))
  · show (φ'.symm.toFun 1 ∘ φ.toFun 1 ∘ ψ.toFun 1) '' _ = _
    rw [image_comp, image_comp, ← range_rimPoint, ← range_comp η, ← range_comp (ψ.toFun 1),
      show range (ψ.toFun 1 ∘ η ∘ rimPoint) = η₁ '' sphere 0 1 from hr, hφc, ← hφc', ← image_comp,
      show φ'.symm.toFun 1 ∘ φ'.toFun 1 = id from funext (φ'.left_inv 1), image_id, range_rimPoint]

end Canon

end
