import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.MainEquivalence.Hecke.LoopFamily
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CoveredArrows

/-!
# Direct images of crystals on families of loops

Let the points of a prestack be pairs of a point of a scheme `Z` and the class of a loop.  A crystal
supported on the loops of level `N` is one on the product of the lattice ambient of this level, a
smooth proper scheme, and `Z`; and its direct image to `Z` is that from the product.  An algebra may
act on the crystal.

## Main result

* `SatakeTheory.MainEquivalence.IsLoopFamily.exists_universal`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra DerivedGeometry LanglandsTheory
  MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry.ClassicalPrestack (ofFunctorMap restrictPointsι valueAt deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (zeroCrystals avoiding)
open SatakeTheory.OpenWindow SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- Elements at the points of a prestack after a map of functors. -/
theorem toFunctor_comp_ofFunctorMap {k : Type u} [CommRing k] {F F' : CommAlgCat.{u} k ⥤ Type u}
    {W : ClassicalPrestack k} {f : ∀ z, F.obj (W.p.obj z)}
    (hf : ∀ {z z' : W.obj} (φ : z ⟶ z'), F.map (W.p.map φ) (f z) = f z') (α : F ⟶ F')
    {G : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor F').toBasedCategory}
    (h : ∀ z, valueAt G z = α.app _ (f z)) :
    (ClassicalPrestack.toFunctor f hf).comp (ofFunctorMap α) = G :=
  ClassicalPrestack.ext_of_valueAt fun z => (Functor.map_id_apply F' _ (α.app _ (f z))).trans
    (h z).symm

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {Z : Over (Spec (CommRingCat.of k))} {W : ClassicalPrestack k}
  (π : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (.of k)).obj Z)).toBasedCategory) (c : NaturalClass H W)
  (ρ : MatrixRealisation k H) (N : ℕ)

/-- The points of level `N` over the scheme. -/
theorem loopWindow_comp :
    (loopWindow π c ρ N).comp (ofFunctorMap ((Scheme.schemePoints (.of k)).map (snd _ Z))) =
      (restrictPointsι W (c.level ρ N) c.level_of_hom).comp π :=
  toFunctor_comp_ofFunctorMap (map_pairPoint π c) _ fun a =>
    (ClassicalPrestack.valueAt_comp _ _ a).trans
      ((Functor.map_id_apply _ _ _).trans (lift_snd _ _).symm)

variable {π c ρ N} [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

include hH P X in
/-- **The direct image of a crystal on a family of loops** is that of a crystal on the product of
the lattice ambient and the scheme. -/
theorem IsLoopFamily.exists_universal (h : IsLoopFamily π c) {A : Type*} [Semiring A] [Algebra k A]
    {M : StableHomotopy (isStableCategory_qcoh W.deRham)} (α : A →ₐ[k] End M)
    (hM : M.as.as ∈ zeroCrystals W (avoiding W {a | c.level ρ N a})) {V : SchemeCrystals Z}
    (β : A →ₐ[k] End V) {η : M ⟶ (hoPull (deRhamMap π)).obj V}
    (hη : (hoPull (deRhamMap π)).IsUniversalArrowTo η)
    (hαβ : ∀ r, (α r : M ⟶ M) ≫ η = η ≫ (hoPull (deRhamMap π)).map (β r : V ⟶ V)) :
    ∃ (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ Z)) (γ : A →ₐ[k] End E)
      (ε : E ⟶ (schemeInverse (snd _ Z)).obj V)
      (j : (hoPull (deRhamMap (loopWindow π c ρ N))).obj E ≅
        (hoPull (deRhamMap (restrictPointsι W (c.level ρ N) c.level_of_hom))).obj M),
      vanishesOff (ρ.latticeAmbient N k ⊗ Z) (loopClosed Z ρ N) E ∧
        (schemeInverse (snd _ Z)).IsUniversalArrowTo ε ∧
        (∀ r, (γ r : E ⟶ E) ≫ ε = ε ≫ (schemeInverse (snd _ Z)).map (β r : V ⟶ V)) ∧
        ∀ r, (hoPull _).map (γ r : E ⟶ E) ≫ j.hom = j.hom ≫ (hoPull _).map (α r : M ⟶ M) := by
  obtain ⟨E, γ, ε, j, hE, hε, h₁, h₂⟩ := exists_action_covered (fun _ _ _ =>
      ⟨fun _ _ e => ObjectProperty.hom_ext _ e, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩)
    (h.bijective_map ρ N) (c.cutOut h.exists_loop) (coversLocus_restrictPointsι _)
    (cutOut_loopClosed Z ρ N) (h.coversLocus hH P X) (loopWindow_comp π c ρ N).symm α hM β hη hαβ
  exact ⟨E, γ, ε, j, fun R p _ _ hp d => homologyVanishes_of_mem_zeroCrystals hE hp d, hε, h₁, h₂⟩

end SatakeTheory.MainEquivalence

end
