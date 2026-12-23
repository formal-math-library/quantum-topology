import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StrataDensity

/-!
# Sections of constructible sheaves

A constructible sheaf has only finitely many sections over a scheme of finite type.

## Main result

* `WebsterWilliamson.finite_obj`
-/

open CategoryTheory Opposite

namespace WebsterWilliamson

open QuotientStack LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {p : LisseEtale S F}

/-- If every irreducible closed subset of a scheme has a nonempty open subset on which a sheaf is
locally constant with finite stalks, then the sheaf has finitely many sections. -/
theorem finite_obj (hK : ∀ Z : Set (PrimeSpectrum p.ring), IsClosed Z → IsIrreducible Z →
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Weil.IsLocallyConstantOn K (Z ∩ U)) :
    Finite (K.obj.obj (op p)) := by
  have : IsNoetherianRing p.ring := by
    let : Algebra F p.ring := p.structureMap.toRingHom.toAlgebra
    have : Algebra.FiniteType F p.ring := p.finiteType
    exact Algebra.FiniteType.isNoetherianRing F p.ring
  have h (y : PrimeSpectrum p.ring) :
      ∃ U, IsOpen U ∧ y ∈ U ∧ Weil.IsLocallyConstantOn K (closure {y} ∩ U) := by
    obtain ⟨U, hU, ⟨z, hz, hz'⟩, h⟩ := hK _ isClosed_closure isIrreducible_singleton.closure
    exact ⟨U, hU, (specializes_iff_mem_closure.2 hz).mem_open hU hz', h⟩
  choose U hU hU' h using h
  obtain ⟨t, ht⟩ := exists_finset_mem_closure hU hU'
  have h₁ (y : PrimeSpectrum p.ring) : ∃ (V : Type) (_ : Finite V) (φ : K.obj.obj (op p) → V),
      ∀ s s', φ s = φ s' → Weil.VanishesAt K (s - s') y := by
    have hy : y ∈ closure {y} ∩ U y := ⟨subset_closure rfl, hU' y⟩
    obtain ⟨q, g, hg, ⟨T, hT⟩, V, hV, h⟩ := h y y hy
    choose φ hφ using fun s ↦ (h q (𝟙 q) .id (K.obj.map g.op s) T (by
      rw [Category.id_comp, hT]
      exact hy)).exists
    refine ⟨V, hV, φ, fun s s' hs ↦ hT ▸ Weil.vanishesAt_of_map hg ?_⟩
    have h₁ := (Weil.vanishing K T).sub_mem (hφ s) (hφ s')
    rwa [hs, sub_sub_sub_cancel_right, ← map_sub] at h₁
  choose V hV φ hφ using h₁
  refine Finite.of_injective (fun s (y : t) ↦ φ y s) fun s s' hs ↦
    sub_eq_zero.1 (Weil.eq_zero_of_vanishesAt fun x ↦ ?_)
  obtain ⟨y, hy, hx⟩ := ht x
  refine vanishesAt_of_isLocallyConstantOn (h y) hx fun {q} g hg T hT ↦ ?_
  have hflat : g.algHom.toRingHom.Flat := by
    let : Algebra p.ring q.ring := g.algHom.toRingHom.toAlgebra
    have : Algebra.Etale p.ring q.ring := hg
    exact Algebra.Smooth.flat p.ring q.ring
  obtain ⟨T₁, hT₁, rfl⟩ := hflat.generalizingMap_comap
    ((specializes_iff_mem_closure.2 hx.1).trans (specializes_of_eq hT.symm))
  exact ⟨T₁, (PrimeSpectrum.le_iff_specializes _ _).2 hT₁, ⟨subset_closure rfl, hU' _⟩,
    Weil.vanishesAt_map g (hφ _ s s' (congrFun hs ⟨_, hy⟩))⟩

end WebsterWilliamson
