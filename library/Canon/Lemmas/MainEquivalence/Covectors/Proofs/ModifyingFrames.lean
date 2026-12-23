import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ModifyingLoops
import Canon.Lemmas.MainEquivalence.Uniformisation.FrameChanges

/-!
# Loops that modify bundles with covectors, in another frame

## Main results

* `SatakeTheory.MainEquivalence.mem_modifyingLoopsFor_act`: translates of a frame.
* `SatakeTheory.MainEquivalence.exists_arc_modifyingLoopsFor`: any two frames.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LaurentSeries Opposite
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry.ClassicalPrestack (Covector isIso_of_isIso_map)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {A : Type u} [CommRing A] [Algebra k A]
  {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {E : BunPoint X (hopfGroup k H)} {χ : A →ₐ[k] E.algebra}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) E}

omit [IsAlgClosed k] [Algebra.FiniteType k H] [IsSmoothProjectiveCurve X.hom] in
/-- Covectors of a half-twisted crystal go to covectors under maps of bundles over isomorphisms. -/
theorem IsCovectorFor.of_isMap {E' : BunPoint X (hopfGroup k H)} {u : E ⟶ E'}
    {f : E.algebra ⟶ E'.algebra} [IsIso f] (hf : u.map = f) (h : IsCovectorFor (x := E) α χ ξ)
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) E'} (hu : ξ.IsMap u ξ') :
    IsCovectorFor (x := E') α (f.hom.comp χ) ξ' := by
  subst hf
  have : IsIso ((bunStack X (hopfGroup k H)).p.map u) := ‹IsIso u.map›
  have := isIso_of_isIso_map (X := bunStack X (hopfGroup k H)) u
  exact h.of_isIso hu

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

include hG

/-- **Loops that modify a bundle with a covector, in a translate of the frame.** -/
theorem mem_modifyingLoopsFor_act {r : DiscFrame ht E} {c : ArcGroup k H E.algebra}
    {g : LoopGroup k H E.algebra} : g ∈ modifyingLoopsFor α χ (r.act c) ξ ↔
      ArcGroup.toLoopGroup k H E.algebra c * g ∈ modifyingLoopsFor α χ r ξ := by
  have : Algebra.Smooth k H := hG.1
  have : IsIso (𝟙 E.algebra) := inferInstance
  constructor
  · rintro ⟨F, ξ₁, h, hN⟩
    obtain ⟨F'⟩ := Glueing.nonempty (r.offPoint.move
      (loopSection k H E.algebra (ArcGroup.toLoopGroup k H E.algebra c * g)))
    obtain ⟨ξ₂, h'⟩ := exists_isMoved r ξ _ F' fun v => by
      rw [tangentAdjoint_mul]
      exact (loopForm_act r c ξ _).symm.trans (h.loopForm_eq_zero v)
    obtain ⟨u, hu, hu'⟩ := h.exists_isMap_act hG h'
    obtain ⟨v, hv, hv'⟩ := exists_isMap_inv hu hu'
    exact ⟨F', ξ₂, h', hN.of_isMap (hv.trans IsIso.inv_id) hv'⟩
  · rintro ⟨F', ξ₂, h', hN⟩
    obtain ⟨F⟩ := Glueing.nonempty ((r.act c).offPoint.move (loopSection k H E.algebra g))
    obtain ⟨ξ₁, h⟩ := exists_isMoved (r.act c) ξ _ F fun v => by
      refine (loopForm_act r c ξ _).trans (Eq.trans ?_ (h'.loopForm_eq_zero v))
      rw [tangentAdjoint_mul]
      rfl
    obtain ⟨u, hu, hu'⟩ := h.exists_isMap_act hG h'
    exact ⟨F, ξ₁, h, hN.of_isMap hu hu'⟩

/-- **Loops that modify a bundle with a covector, and their velocities, in another frame.** -/
theorem exists_arc_modifyingLoopsFor {K : Type u} [Field K] [Algebra k K] {χ : A →ₐ[k] K}
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
    (r r' : DiscFrame ht ⟨.of k K, T⟩)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))) :
    ∃ c : ArcGroup k H K, (∀ g, g ∈ modifyingLoopsFor α χ r' ξ ↔
        ArcGroup.toLoopGroup k H K c * g ∈ modifyingLoopsFor α χ r ξ) ∧
      ∀ g, loopForm r' ξ (velocity (derivationT k K) g) =
        loopForm r ξ (velocity (derivationT k K) (ArcGroup.toLoopGroup k H K c * g)) := by
  obtain ⟨c, rfl⟩ := r.exists_act_eq r'
  exact ⟨c, fun g => mem_modifyingLoopsFor_act hG, loopForm_act_velocity r c ξ⟩

end SatakeTheory.MainEquivalence

end
