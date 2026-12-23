import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedFibre
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus

/-!
# The locus of the chains with a frame

The chains over an operation that have a frame are open and closed among those with an optional
frame.  Over the identity of a colour of Hecke kind with one cluster they are covered by the points
of the Grassmannian.

## Main definitions and results

* `SatakeTheory.framedLocus`: the chains with a frame.
* `SatakeTheory.mem_framedLocus_iff_of_hom`: it is open and closed.
* `SatakeTheory.coversLocus_grassmannianToFramed`: the points of the Grassmannian.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.FactorisationOperation

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}}

variable (ρ) in
/-- **The chains with a frame** over an operation. -/
def framedLocus : Set (framedFibre hL ρ).obj :=
  {a | ∃ s : StartFrame a.1.1.chain, a.1.2 = ⟨some s⟩}

/-- Maps of chains over an operation keep and reflect frames. -/
theorem mem_framedLocus_iff_of_hom {a b : (framedFibre hL ρ).obj} (φ : a ⟶ b) :
    a ∈ framedLocus hL ρ ↔ b ∈ framedLocus hL ρ := by
  have h₁ : φ.1.1.chain.operation = eqToHom (a.2.trans b.2.symm) :=
    fiber_map_fst (elementBase (startFrames k H X)) φ
  have h₂ : pushFrame φ.1.1.chain a.1.2.down = b.1.2.down := congrArg ULift.down φ.1.2
  constructor
  · rintro ⟨s, hs⟩
    have h : KeepsStart φ.1.1.chain.operation := h₁ ▸ keepsStart_eqToHom _ s.isConnected.isHecke
    exact ⟨s.push _ h, ULift.ext _ _ (h₂.symm.trans (by simp [hs, pushFrame, h]))⟩
  · rintro ⟨t, ht⟩
    rcases ha : a.1.2.down with _ | s
    · exact absurd ((congrArg (pushFrame φ.1.1.chain) ha).symm.trans
        (h₂.trans (congrArg ULift.down ht))) (Option.some_ne_none t).symm
    · exact ⟨s, ULift.ext _ _ ha⟩

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {Y : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve Y.hom]
  (hY : leftFibrations (nerveMap (RootedChainPoint.toBase k H Y))) {m : ℕ}

include hH in
/-- Chains with a frame are points of the Grassmannian, for a connected reductive group. -/
theorem exists_grassmannianToFramed_of_mem
    {a : (framedFibre hY (identity (FactorisationColour.whole m true))).obj}
    (ha : a ∈ framedLocus hY _) : ∃ P, (grassmannianToFramed hY).obj P = a := by
  obtain ⟨⟨A, s₀⟩, e⟩ := a
  obtain ⟨(s : StartFrame A.chain), (rfl : s₀ = ⟨some s⟩)⟩ := ha
  exact exists_grassmannianToFramed hH hY e s

include hH in
/-- **The points of the Grassmannian cover the framed chains** over the identity of their colour. -/
theorem coversLocus_grassmannianToFramed : CoversLocus (grassmannianToFramed hY (m := m))
    {a | Nontrivial ((framedFibre hY _).p.obj a) → a ∈ framedLocus hY _} where
  mem b _ _ := ⟨grassmannianFrame b.obj, rfl⟩
  exists_smooth a ha _ p := by
    obtain ⟨P, rfl⟩ := exists_grassmannianToFramed_of_mem hH hY (ha p.nontrivial)
    refine ⟨P, 𝟙 _, ?_⟩
    rw [CategoryTheory.Functor.map_id]
    exact ⟨RingHom.Smooth.id _, p, rfl⟩

end SatakeTheory

end
