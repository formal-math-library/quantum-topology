import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# Isotopies that respect names of components

When components of two links are named by the elements of one type, an isotopy may be asked to
carry the component named by each element onto the component with the same name. Isotopy of links
with unnumbered components forgets this.

## Main definitions

* `Canon.Link.IsIsotopicMatching`: isotopy carrying named components onto named components.

## Main results

* `Canon.Link.isIsotopicMatching_reparam`: other parameters keep the names.
* `Canon.Link.isIsotopicMatching_of_family`: the ends of a family of links, named alike.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Link

variable {α β : Type*} {L L' L'' : Link}

/-- An ambient isotopy carries the link `L` onto `L'`, the component that `f` names by `a` onto
the component that `g` names by `a`. -/
def IsIsotopicMatching (L L' : Link) (f : α → Fin L.numComponents)
    (g : α → Fin L'.numComponents) : Prop :=
  ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (ψ : AmbientIsotopy)
    (h : Fin L.numComponents → CircleReparam),
    (∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((h i).toFun t)) ∧ ∀ a, e (f a) = g a

variable {f : α → Fin L.numComponents} {g : α → Fin L'.numComponents}
  {k : α → Fin L''.numComponents}

lemma isIsotopicMatching_refl (L : Link) (f : α → Fin L.numComponents) :
    L.IsIsotopicMatching L f f :=
  ⟨Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl, fun _ => rfl⟩

lemma IsIsotopicMatching.isIsotopic (H : L.IsIsotopicMatching L' f g) : L.IsIsotopic L' :=
  let ⟨e, ψ, h, hc, _⟩ := H
  ⟨e, ψ, h, hc⟩

lemma IsIsotopicMatching.symm (H : L.IsIsotopicMatching L' f g) :
    L'.IsIsotopicMatching L g f := by
  obtain ⟨e, ψ, h, hc, hn⟩ := H
  refine ⟨e.symm, ψ.symm, fun j => (h (e.symm j)).symm, fun j t => ?_,
    fun a => by rw [← hn, Equiv.symm_apply_apply]⟩
  have := hc (e.symm j) (((h (e.symm j)).symm).toFun t)
  rw [Equiv.apply_symm_apply, show (h (e.symm j)).toFun ((h (e.symm j)).symm.toFun t) = t from
    (h (e.symm j)).toFun_symm t] at this
  rw [← this]
  exact ψ.left_inv 1 _

lemma IsIsotopicMatching.trans (H : L.IsIsotopicMatching L' f g)
    (H' : L'.IsIsotopicMatching L'' g k) : L.IsIsotopicMatching L'' f k := by
  obtain ⟨e, φ, u, hc, hn⟩ := H
  obtain ⟨e', ψ, v, hc', hn'⟩ := H'
  refine ⟨e.trans e', φ.trans ψ, fun i => (u i).trans (v (e i)), fun i t => ?_, fun a => ?_⟩
  · show ψ.toFun 1 (φ.toFun 1 (L.curve i t)) = _
    rw [hc, hc']
    rfl
  · rw [Equiv.trans_apply, hn, hn']

/-- Other names, taken from the old ones. -/
lemma IsIsotopicMatching.comp (H : L.IsIsotopicMatching L' f g) (r : β → α) :
    L.IsIsotopicMatching L' (f ∘ r) (g ∘ r) :=
  let ⟨e, ψ, h, hc, hn⟩ := H
  ⟨e, ψ, h, hc, fun b => hn (r b)⟩

/-- Other parameters on the components keep the names. -/
lemma isIsotopicMatching_reparam (h : Fin L.numComponents → CircleReparam)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (he : ∀ i t, L'.curve (e i) t = L.curve i ((h i).toFun t)) :
    L.IsIsotopicMatching L' id e :=
  ⟨e, .refl, fun i => (h i).symm, fun i t => by
    rw [he]
    exact congrArg (L.curve i) ((h i).toFun_symm t).symm, fun _ => rfl⟩

/-- The ends of a smooth family of links over an interval are isotopic with the names that come
from the numbering of the family. -/
theorem isIsotopicMatching_of_family {n : ℕ} {H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) {a b : ℝ}
    (hfam : ∀ u ∈ uIcc a b, ∃ (M : Link) (e : Fin n ≃ Fin M.numComponents),
      ∀ i, M.curve (e i) = H i u)
    {La Lb : Link} (ea : Fin n ≃ Fin La.numComponents) (ha : ∀ i, La.curve (ea i) = H i a)
    (eb : Fin n ≃ Fin Lb.numComponents) (hb : ∀ i, Lb.curve (eb i) = H i b) :
    La.IsIsotopicMatching Lb ea eb := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_family hH hfam
  refine ⟨ea.symm.trans eb, ψ, fun _ => .id, fun j t => ?_, fun i => by simp⟩
  rw [← ea.apply_symm_apply j, ha, hψ]
  simp [hb, CircleReparam.id]

end Canon.Link

end
