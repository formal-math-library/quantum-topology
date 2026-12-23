import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.LevelWindow

/-!
# Points of a level of the Grassmannian come from its window

The points of a level of the Grassmannian over an open of the curve have, smooth locally, charts
with spinors and an isomorphism from the canonical root to their root.  The algebras need not be
reduced.

## Main results

* `SatakeTheory.exists_smooth_canonicalRoots`: isomorphisms from the canonical root.
* `SatakeTheory.OpenWindow.exists_smooth_openSchemeWindow`: points of the window.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry
open SatakeTheory.OneLabel (IsLoopClass)

namespace SatakeTheory

section Roots

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {G : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  {κ : G.FullSubcategory ⥤ RootedChainPoint.{u, u + 1} k H X}
  (η : κ ⋙ RootedChainPoint.toChain k H X ≅ G.ι)
  {Q : ClassicalPrestack k} (T : Q.obj ⥤ RootedChainPoint.{u, u + 1} k H X)
  (hT : ∀ a, G (T.obj a).chain)

/-- **Isomorphisms from the canonical root exist smooth locally**, over all algebras. -/
theorem exists_smooth_canonicalRoots
    (ε : Q.p ≅ T ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toAlgebra)
    (h : ∀ a, Nonempty (RootSet (T.obj a).chain.operation))
    (h' : ∀ a, Subsingleton (RootSet (T.obj a).chain.operation)) (y : Q.obj)
    (p : PrimeSpectrum (Q.p.obj y)) :
    ∃ (z : Q.obj) (m : y ⟶ z), Nonempty ((canonicalRoots hH η T hT).obj z) ∧
      (Q.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Q.p.map m).hom.toRingHom) := by
  have := h' y
  let i := Functor.isoWhiskerLeft (G.lift (T ⋙ RootedChainPoint.toChain k H X) hT) η
  obtain ⟨z, m, l, hl, hm, hp⟩ := exists_smooth_rootMap hH T ε h h' y p
    (A := (canonicalRoot κ T hT).obj y)
    (hA := subsingleton_rootSet_of_iso (B := (T.obj y).chain) (i.app y)) (i.hom.app y)
  obtain ⟨l', ⟨h, -⟩, -⟩ := factorsUniquely_toChain hH ((canonicalRoot κ T hT).map m) l
    (i.hom.app z) ((i.hom.naturality m).trans hl.symm)
  exact ⟨z, m, ⟨⟨l', h⟩⟩, hm, hp⟩

end Roots

namespace OpenWindow

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ) (N : ℕ)

/-- **Points of a level over an open come from its window**, smooth locally. -/
theorem exists_smooth_openSchemeWindow (A : (openGrassmannian H V).obj)
    (hA : IsLoopClass ρ N (openClass hV hs A.property))
    (p : PrimeSpectrum ((openGrassmannian H V).p.obj A)) :
    ∃ (c : (openSchemeWindow hV hs hH 𝒜 F T hρ N).source.obj) (m : A ⟶ c.1.obj.obj),
      ((openGrassmannian H V).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((openGrassmannian H V).p.map m).hom.toRingHom) := by
  obtain ⟨A₁, m₁, h₁, hm₁, q, rfl⟩ := holdsSmoothLocally_isChartedIn (𝒜 := 𝒜) (F := F) hH A p
  have hA₁ : (chartedMovingClass hV hs hH 𝒜 F).level ρ N ⟨A₁, h₁⟩ :=
    (movingClass hV hs).level_of_hom m₁ hA
  let a₁ : ((chartedMovingClass hV hs hH 𝒜 F).levelPart ρ N).obj := ⟨⟨A₁, h₁⟩, hA₁⟩
  obtain ⟨c, m, ⟨r⟩, hm, q', hq⟩ := exists_smooth_canonicalRoots hH (spinorRootChain hH 𝒜 F)
    (openLevelRooted hV hs hH 𝒜 F ρ N) (fun a => a.obj.property) (Iso.refl _)
    (fun a => (isNegation_grassmannianSign a.obj.obj.obj).1)
    (fun a => (isNegation_grassmannianSign a.obj.obj.obj).2.1) a₁ q
  let n : A₁ ⟶ c.obj.obj := m.hom.hom
  have hn : (openGrassmannian H V).p.map (m₁ ≫ n) = (openGrassmannian H V).p.map m₁ ≫
      (openGrassmannian H V).p.map n := (openGrassmannian H V).p.map_comp _ _
  have h : ((openGrassmannian H V).p.map (m₁ ≫ n)).hom.toRingHom.Smooth := by
    rw [hn]
    exact hm₁.comp hm
  have h' : PrimeSpectrum.comap ((openGrassmannian H V).p.map (m₁ ≫ n)).hom.toRingHom q' =
      PrimeSpectrum.comap ((openGrassmannian H V).p.map m₁).hom.toRingHom q := by
    rw [hn, ← hq]
    rfl
  exact ⟨⟨c, r⟩, m₁ ≫ n, h, q', h'⟩

end OpenWindow

end SatakeTheory

end
