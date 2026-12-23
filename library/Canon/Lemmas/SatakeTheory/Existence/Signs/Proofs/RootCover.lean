import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.LiftCover

/-!
# The double cover of a canonical root

Let chains of modifications with a property have a canonical square root of their relative
determinants.  On a prestack of such chains with one run and with any root, the isomorphisms from
the canonical root to the given one are a double cover.

## Main definitions and results

* `SatakeTheory.canonicalRoots`: the isomorphisms from the canonical root.
* `SatakeTheory.isDoubleCover_canonicalRoots`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {G : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  {κ : G.FullSubcategory ⥤ RootedChainPoint.{u, u + 1} k H X}
  (η : κ ⋙ RootedChainPoint.toChain k H X ≅ G.ι)

section Functors

variable {D : Type*} [Category* D] (T : D ⥤ RootedChainPoint.{u, u + 1} k H X)
  (hT : ∀ d, G (T.obj d).chain)

variable (κ) in
/-- The chains under chains with roots, with the canonical root. -/
@[reducible] def canonicalRoot : D ⥤ RootedChainPoint.{u, u + 1} k H X :=
  G.lift (T ⋙ RootedChainPoint.toChain k H X) hT ⋙ κ

/-- The canonical root lies over the given one. -/
@[reducible] def canonicalOver : canonicalRoot κ T hT ⋙ RootedChainPoint.toChain k H X ⟶
    T ⋙ RootedChainPoint.toChain k H X :=
  Functor.whiskerLeft (G.lift (T ⋙ RootedChainPoint.toChain k H X) hT) η.hom

/-- **The isomorphisms from the canonical root** to the given one. -/
@[reducible] def canonicalRoots : D ⥤ Type u :=
  liftMaps (canonicalOver η T hT) (factorsUniquely_toChain hH)

end Functors

section Cover

variable {Q : ClassicalPrestack k} (T : Q.obj ⥤ RootedChainPoint.{u, u + 1} k H X)
  (hT : ∀ a, G (T.obj a).chain)

/-- **The isomorphisms from the canonical root are a double cover.** -/
theorem isDoubleCover_canonicalRoots
    (ε : Q.p ≅ T ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toAlgebra) {β : Q.baseCenter}
    (hβ : ∀ a, RootedChainPoint.IsNegation (T.map (β.1.app a))) :
    IsDoubleCover β (canonicalRoots hH η T hT) :=
  isDoubleCover_rootMaps hH (K := canonicalRoot κ T hT)
    (Functor.isoWhiskerLeft (G.lift (T ⋙ RootedChainPoint.toChain k H X) hT) η) ε
    (fun a => (congrArg κ.map (ObjectProperty.hom_ext _ (hβ a).2.2.1)).trans (κ.map_id _)) hβ

/-- **Maps of points with an isomorphism from the canonical root are maps of chains.** -/
theorem existsUnique_map_of_canonicalRoots
    {a b : (ClassicalPrestack.elementsPrestack Q (canonicalRoots hH η T hT)).obj}
    (c : (T.obj a.1).chain ⟶ (T.obj b.1).chain)
    (hc : ∀ ψ : T.obj a.1 ⟶ T.obj b.1, (RootedChainPoint.toChain k H X).map ψ = c →
      ∃! φ : a.1 ⟶ b.1, T.map φ = ψ) :
    ∃! φ : a ⟶ b, (RootedChainPoint.toChain k H X).map (T.map φ.1) = c := by
  have hq := factorsUniquely_toChain.{u, u + 1} (X := X) hH
  let K := canonicalRoot κ T hT
  let c' : (⟨_, hT a.1⟩ : G.FullSubcategory) ⟶ ⟨_, hT b.1⟩ := G.homMk c
  let m : K.obj a.1 ⟶ K.obj b.1 := κ.map c'
  have hm (φ : a.1 ⟶ b.1) (h : (RootedChainPoint.toChain k H X).map (T.map φ) = c) :
      K.map φ = m := congrArg κ.map (ObjectProperty.hom_ext _ h)
  obtain ⟨ψ, ⟨hψ, hst⟩, hu⟩ := existsUnique_map_of_liftMap (canonicalOver η T hT) hq a.2 b.2 m c
    (η.hom.naturality c')
  obtain ⟨φ, rfl, hφ⟩ := hc ψ hψ
  refine ⟨CategoryOfElements.homMk _ _ φ (a.2.eq_map hq φ ?_).symm, hψ, fun φ' h => ?_⟩
  · rw [hm φ hψ]
    exact hst
  · refine CategoryOfElements.ext _ _ _ (hφ _ (hu _ ⟨h, ?_⟩))
    have h₁ := a.2.comp_map hq φ'.1
    rw [show a.2.map hq φ'.1 = b.2 from φ'.2, hm _ h] at h₁
    exact h₁

end Cover

end SatakeTheory
