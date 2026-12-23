import Canon.Lemmas.StatementNotions.Supercohomology.InvertibleClasses

/-!
# Functors that agree on classes of invertible objects

Let the invertible endomorphisms of the vertices of linear Gray categories be signs.  Two weak
equivalences agree on the classes of all invertible objects if they agree on one between any two
vertices.

## Main results

* `StatementNotions.ObjectClasses.map_eq_map`: this statement, for coherent classes.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace StatementNotions

open LinearGrayCat.Functor (IsWeakEquivalence)
open FurtherProofs CoherentSections
open FurtherProofs.MultifusionClassification (IsInvertible)

variable {k : Type w} [Field k] {ι : Type} {D₀ D D' : LinearGrayCat.{w, u} k ι}

namespace InvertibleClasses

theorem map_injective {Φ : D ⟶ D'} (hΦ : IsWeakEquivalence Φ)
    {i j : InvertibleClasses D} {f g : i ⟶ j} (h : (map Φ).map f = (map Φ).map g) : f = g := by
  obtain ⟨x, hx⟩ := f
  obtain ⟨y, hy⟩ := g
  obtain ⟨f, hf⟩ := mk_eq_mk_iff.1 h
  exact mk_eq_mk_iff.2 (exists_isEquivalence_of_map (Φ.fn i j) (hΦ.isEquivalence i j) hf)

theorem AreSigns.map_sign {κ : ∀ i : InvertibleClasses D, i ⟶ i} (h : AreSigns κ)
    {κ' : ∀ i : InvertibleClasses D', i ⟶ i} (h' : AreSigns κ') {Φ : D ⟶ D'}
    (hΦ : IsWeakEquivalence Φ) (i : InvertibleClasses D) :
    (map Φ).map (κ i) = κ' i :=
  ((h' i).2 _).resolve_left fun e => (h i).1 (map_injective hΦ (e.trans ((map Φ).map_id i).symm))

/-- Weak equivalences agree on the classes of invertible objects between two vertices if they agree
on one. -/
theorem AreSigns.map_eq_map {κ : ∀ i : InvertibleClasses D, i ⟶ i} (h : AreSigns κ)
    {κ' : ∀ i : InvertibleClasses D', i ⟶ i} (h' : AreSigns κ') {Φ Ψ : D ⟶ D'}
    (hΦ : IsWeakEquivalence Φ) (hΨ : IsWeakEquivalence Ψ) {i j : InvertibleClasses D} {g : i ⟶ j}
    (hg : (map Φ).map g = (map Ψ).map g) (f : i ⟶ j) : (map Φ).map f = (map Ψ).map f := by
  obtain ⟨s, rfl, -⟩ := h.existsUnique_power g f
  refine ((map Φ).map_comp _ _).trans (Eq.trans ?_ ((map Ψ).map_comp _ _).symm)
  rw [hg]
  refine congrArg (_ ≫ ·) ?_
  unfold power
  split
  · exact ((map Φ).map_id j).trans ((map Ψ).map_id j).symm
  · exact (h.map_sign h' hΦ j).trans (h.map_sign h' hΨ j).symm

end InvertibleClasses

open InvertibleClasses

/-- Weak equivalences that agree on the image of invertible objects agree on coherent classes. -/
theorem ObjectClasses.map_eq_map {κ : ∀ i : InvertibleClasses D, i ⟶ i} (h : AreSigns κ)
    {κ' : ∀ i : InvertibleClasses D', i ⟶ i} (h' : AreSigns κ') {Φ Ψ : D ⟶ D'}
    (hΦ : IsWeakEquivalence Φ) (hΨ : IsWeakEquivalence Ψ) (η : D₀ ⟶ D) (hη : η ≫ Φ = η ≫ Ψ)
    (h₀ : ∀ i j, ∃ x : D₀.hom i j, IsInvertible x) (c : ObjectClasses D) : c.map Φ = c.map Ψ := by
  refine ObjectClasses.ext (funext fun i => funext fun j => ?_)
  obtain ⟨x, hx⟩ := h₀ i j
  refine h.map_eq_map h' hΦ hΨ (g := InvertibleClasses.mk (hx.map η)) ?_ _
  refine mk_eq_mk_iff.2 ⟨eqToHom ?_, isEquivalence_eqToHom _⟩
  exact congrArg (fun F : D₀ ⟶ D' => F.obj i j x) hη

end StatementNotions
