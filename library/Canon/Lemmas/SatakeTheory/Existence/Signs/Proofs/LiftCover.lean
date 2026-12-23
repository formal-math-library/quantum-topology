import Canon.Lemmas.SatakeTheory.Existence.Signs.DoubleCover
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SmoothRoots

/-!
# The double cover of two roots over a map of chains

Let the points of a prestack have a map between two chains of modifications with one run and square
roots of their relative determinants, and let an involution of the points change the sign of the
second root and keep the first.  The maps of the roots over those of the chains are a double cover:
the involution moves them, two of them agree up to sign on clopen parts, and they exist smooth
locally.

## Main definitions and results

* `SatakeTheory.isDoubleCover_liftMaps`: the maps of the roots.
* `SatakeTheory.rootMaps`, `SatakeTheory.isDoubleCover_rootMaps`: two roots of one chain.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Q : ClassicalPrestack k} {K T : Q.obj ⥤ RootedChainPoint.{u, u + 1} k H X}
  (f : K ⋙ RootedChainPoint.toChain k H X ⟶ T ⋙ RootedChainPoint.toChain k H X)
  (i : K ⋙ RootedChainPoint.toChain k H X ≅ T ⋙ RootedChainPoint.toChain k H X)
  (ε : Q.p ≅ T ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toAlgebra) {β : Q.baseCenter}
  (hK : ∀ a, K.map (β.1.app a) = 𝟙 (K.obj a))
  (hβ : ∀ a, RootedChainPoint.IsNegation (T.map (β.1.app a)))

include hK ε hβ in
/-- **The maps of roots over maps of chains are a double cover.** -/
theorem isDoubleCover_liftMaps (h : ∀ a, Subsingleton (RootSet (K.obj a).chain.operation)) :
    IsDoubleCover β (liftMaps f (factorsUniquely_toChain hH)) where
  map_ne y s hy h := by
    have h₁ := s.comp_map (factorsUniquely_toChain hH) (β.1.app y)
    rw [show s.map (factorsUniquely_toChain hH) (β.1.app y) = s from h, hK, Category.id_comp] at h₁
    exact ne_id_of_isNegation (ConcreteCategory.bijective_of_isIso (ε.hom.app y)).1.nontrivial
      (hβ y) ((factorsUniquely_toChain hH s.1 s.1 (𝟙 _) (Category.comp_id _)).unique
        ⟨(hβ y).2.2.1, h₁.symm⟩ ⟨CategoryTheory.Functor.map_id _ _, Category.comp_id _⟩)
  exists_idempotent y s t _ := by
    have := (hβ y).2.1
    have hq := factorsUniquely_toChain.{u, u + 1} (X := X) hH
    obtain ⟨α, ⟨hα, hst⟩, -⟩ := hq s.1 t.1 (𝟙 _) ((Category.comp_id _).trans (s.2.trans t.2.symm))
    obtain ⟨e, he, h⟩ := exists_idempotent_of_point hH T ε (hβ y).1 hα
    have ht {z : Q.obj} (φ : y ⟶ z) : t.1 ≫ T.map φ = s.1 ≫ α ≫ T.map φ := by
      rw [← hst, Category.assoc]
    refine ⟨e, he, fun {z} φ => ⟨fun h₁ => s.eq_map hq φ ((t.comp_map hq φ).trans
      ((ht φ).trans (congrArg (s.1 ≫ ·) ((h φ).1 h₁)))), fun h₀ => s.eq_map hq _ ?_⟩⟩
    rw [Functor.map_comp, hK, Category.comp_id, T.map_comp]
    exact (t.comp_map hq φ).trans ((ht φ).trans (congrArg (s.1 ≫ ·) ((h φ).2 h₀ _ (hβ z))))
  exists_smooth y p _ := by
    obtain ⟨z, m, l, hl, hm, hp⟩ := exists_smooth_rootMap hH T ε (fun z => (hβ z).1)
      (fun z => (hβ z).2.1) y p (f.app y)
    obtain ⟨l', ⟨h, -⟩, -⟩ := factorsUniquely_toChain hH (K.map m) l (f.app z)
      ((f.naturality m).trans hl.symm)
    exact ⟨z, m, ⟨⟨l', h⟩⟩, hm, hp⟩

/-- **The isomorphisms between two roots** of one chain. -/
@[reducible] def rootMaps : Q.obj ⥤ Type u :=
  liftMaps i.hom (factorsUniquely_toChain hH)

include hK ε hβ in
/-- **The isomorphisms between two roots of one chain are a double cover.** -/
theorem isDoubleCover_rootMaps : IsDoubleCover β (rootMaps hH i) :=
  isDoubleCover_liftMaps hH i.hom ε hK hβ fun a =>
    have : Subsingleton (RootSet (T.obj a).chain.operation) := (hβ a).2.1
    subsingleton_rootSet_of_iso (B := (T.obj a).chain) (i.app a)

end SatakeTheory

end
