import Canon.Lemmas.Subfactor.PrincipalGraphUnique

/-!
# The graphs of bimodules as isomorphism classes

A subalgebra that has a principal graph `Γ₀` has as principal graphs exactly the pointed graphs
isomorphic to `Γ₀`, and the same holds for the dual principal graph. So it is enough to find one
labelled graph to know all of them.

## Main results

* `SmallIndexSubfactors.isPrincipalGraph_iff_isomorphic`,
  `SmallIndexSubfactors.isDualPrincipalGraph_iff_isomorphic`.
-/

namespace SmallIndexSubfactors

open Subfactor

variable {M : Type*} [Ring M] [Algebra ℂ M] {N P : Subalgebra ℂ M} {V W : Type*}
  {Γ : PointedGraph V} {Γ₀ : PointedGraph W}

/-- A labelling composed with a bijection of vertices that keeps edges is a labelling. -/
theorem isLabelling_comp_equiv {X : W → Label N P} (hX : IsLabelling N P Γ₀ X) (ε : V ≃ W)
    (hε : ∀ v w, Γ₀.adj (ε v) (ε w) = Γ.adj v w) : IsLabelling N P Γ (X ∘ ε) := by
  obtain ⟨hirr, hinj, hsurj, hadj⟩ := hX
  refine ⟨fun v => hirr _, fun v w h => ε.injective (hinj _ _ h), fun L hL => ?_, fun v w => ?_⟩
  · obtain ⟨w, hw⟩ := hsurj L hL
    exact ⟨ε.symm w, by simpa using hw⟩
  · rw [← hε]
    exact hadj _ _

/-- Two labellings whose base labels are isomorphic to one label give isomorphic pointed
graphs. -/
theorem isomorphic_of_isLabelling {X : V → Label N P} {X₀ : W → Label N P}
    (hX : IsLabelling N P Γ X) (hX₀ : IsLabelling N P Γ₀ X₀) {L : Label N P}
    (hb : (X Γ.base).Iso L) (hb₀ : (X₀ Γ₀.base).Iso L) : Γ.Isomorphic Γ₀ := by
  obtain ⟨e, he, hadj⟩ := hX.exists_equiv hX₀
  exact ⟨e, hX₀.2.1 _ _ (Label.iso_trans (Label.iso_symm (he Γ.base))
    (Label.iso_trans hb (Label.iso_symm hb₀))), hadj⟩

/-- The principal graphs of a subalgebra are the pointed graphs isomorphic to one of them. -/
theorem isPrincipalGraph_iff_isomorphic (h₀ : IsPrincipalGraph N Γ₀) :
    IsPrincipalGraph N Γ ↔ Γ.Isomorphic Γ₀ := by
  obtain ⟨hfin, X₀, hX₀, hb₀⟩ := h₀
  refine ⟨fun ⟨_, X, hX, hb⟩ => isomorphic_of_isLabelling hX hX₀ hb hb₀, ?_⟩
  rintro ⟨ε, hbase, hadj⟩
  exact ⟨hfin, _, isLabelling_comp_equiv hX₀ ε hadj, by simpa [hbase] using hb₀⟩

/-- The dual principal graphs of a subalgebra are the pointed graphs isomorphic to one of them. -/
theorem isDualPrincipalGraph_iff_isomorphic (h₀ : IsDualPrincipalGraph N Γ₀) :
    IsDualPrincipalGraph N Γ ↔ Γ.Isomorphic Γ₀ := by
  obtain ⟨hfin, X₀, hX₀, hb₀⟩ := h₀
  refine ⟨fun ⟨_, X, hX, hb⟩ => isomorphic_of_isLabelling hX hX₀ hb hb₀, ?_⟩
  rintro ⟨ε, hbase, hadj⟩
  exact ⟨hfin, _, isLabelling_comp_equiv hX₀ ε hadj, by simpa [hbase] using hb₀⟩

end SmallIndexSubfactors
