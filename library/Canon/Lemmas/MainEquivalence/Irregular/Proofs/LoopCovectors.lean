import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.Covectors.PointCharts
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.GerbeCharts
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.RootCovectors
import Canon.Lemmas.MainEquivalence.Covectors.TangentLifts
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.SupportedCovectors
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.LocalLoops
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitCrystalValues
import Canon.Lemmas.MainEquivalence.Uniformisation.MovedCovectors

/-!
# Local points of orbit crystals

The local points of a covector of the jets of a section, for the orbit crystal of a crystal on
bundles, are loops, and the crystal has a covector at the bundle that such a loop makes.  On the
fields on jets, the covector is the linear form of this one at conjugates.

## Main results

* `SatakeTheory.MainEquivalence.exists_isCovectorOf_of_mem_localPoints`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  TensorProduct LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra LanglandsSpectral
open DerivedGeometry.Prestack (isStableCategory_qcoh schemeDeRham)
open LaurentSeries (mapCoeffAlgHom)
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory Opposite
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.MainEquivalence

/-- Over a field a line has a generator. -/
theorem exists_span_module_eq_top {k : Type u} [CommRing k] {X : ClassicalPrestack k}
    {L : StackLine X} {b : X.obj} (hb : IsField (X.p.obj b)) :
    ∃ e : L.module b, Submodule.span (X.p.obj b) {e} = ⊤ := by
  let _ : Field (X.p.obj b) := hb.toField
  have := L.invertible b
  have : Module.Free (X.p.obj b) (L.module b) := Module.Free.of_divisionRing ..
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1 this
  refine ⟨e.symm 1, Submodule.eq_top_iff'.2 fun x ↦ Submodule.mem_span_singleton.2 ⟨e x, ?_⟩⟩
  rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H] (hG : IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (T : BorelTorus k H Λ) {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {P : OffPoint (hopfGroup k H) (pointCover ht)}
  (hP : ∀ E : Glueing P, HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) E.toBun)
  {Θ : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (framedLoops H P.algebra).deRham)}
  (hΘ : IsBundleFamily P Θ) {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)}
  {m : ℕ} [Algebra.Smooth k (jetBase H P.algebra m)] {ρ : MatrixRealisation k H} {N₀ : ℕ}
  (hm : 2 * N₀ ≤ m) (hm0 : m ≠ 0)
  {E : SchemeCrystals (ρ.latticeAmbient N₀ k ⊗ testScheme (jetBase H P.algebra m))}
  {ε : A →ₐ[k] End E}
  (hE : ∀ (B C : CommAlgCat.{u} k) [IsReduced B] (g : LoopGroup k H B)
    (hg : OneLabel.HasLevel ρ N₀ g) (r : B ⟶ C) (s : jetBase H P.algebra m ⟶ C),
    IsMultipleBy (colourPullback ((schemeDeRham k).map (testHom r)))
      (fun a => (toSheafColours _).map
        ((schemeInverse (lift (testHom r ≫ loopPointOver hg) (testHom s))).map (ε a)))
      (fun a => (toSheafColours _).map ((chartRestriction (framedLoop (ofBase H P.algebra m ≫ s)
        (pointsMap k H (mapCoeffAlgHom s.hom) (jetLoop (𝟙 _)) *
          pointsMap k H (mapCoeffAlgHom r.hom) g))).map (Θ.map (α a)))))
  (hE' : vanishesOff (ρ.latticeAmbient N₀ k ⊗ testScheme (jetBase H P.algebra m))
    ((fst (ρ.latticeAmbient N₀ k) (testScheme (jetBase H P.algebra m))).left ⁻¹'
      latticeLocus ρ N₀ N₀) E)
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {z : jetBase H P.algebra m ⟶ .of k Ω}
  {χ : A →ₐ[k] CommAlgCat.of k Ω} {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj
    (testScheme (jetBase H P.algebra m))) (testHom z)}

include hG T hP hΘ hm hm0 hE hE' in
/-- **Local points of covectors of the jets** give covectors of the crystal on bundles. -/
theorem exists_isCovectorOf_of_mem_localPoints
    {s : testScheme (.of k Ω) ⟶ ρ.latticeAmbient N₀ k ⊗ testScheme (jetBase H P.algebra m)}
    (hs : s ∈ localPoints ε χ θ) :
    ∃ (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k Ω))))
      (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k Ω, T⟩ : BunPoint X (hopfGroup k H)))
      (r : DiscFrame ht ⟨.of k Ω, T⟩) (h : LoopGroup k H Ω), IsCovectorOf α ξ ∧
        ∀ (v : PointDerivation k H) (i : ℕ) (D : tangentVectors z.hom),
          (∀ p a, ∀ n < m, D.1 (jetCoordinate p n a) = if i ≤ n then
            z.hom (jetCoordinate p (n - i) (PointDerivation.leftInvariant v a)) else 0) →
          loopForm r ξ (tangentAdjoint h (loopVector Ω v i)) = θ.toFun (toPoint z) D := by
  obtain ⟨γ, hγ, hγs⟩ := exists_loop_of_mem_localPoints hG T hE' hs
  obtain ⟨M⟩ := Glueing.nonempty ((P.push (ofBase H P.algebra m ≫ z)).move
    (loopSection k H (.of k Ω) (jetLoop z * γ)))
  obtain ⟨e₀, he₀⟩ := exists_span_module_eq_top (L := L) (b := M.toBun) (Field.toIsField Ω)
  let W := squareRootGerbe L
  let y : W.obj := SquareRootPoint.ofGenerator M.toBun e₀ he₀
  have hy : IsField (W.p.obj y) := Field.toIsField Ω
  have : IsDomain (W.p.obj y) := inferInstanceAs (IsDomain Ω)
  have : IsLocalRing (W.p.obj y) := inferInstanceAs (IsLocalRing Ω)
  obtain ⟨w₁, n₁, c₁, g₁, hw₁, _⟩ := Joint.exists_chart hG y
  obtain ⟨B', w, a, r, s', u, Φ, ⟨hv, hz, hQ⟩, hΦ, hag⟩ :=
    exists_covector_of_mem_localPoints (W := W) (x := y) (α := α) (z := z) (θ := θ)
      isClosed_closure hE' hy (hasAffineDiagonal_squareRootGerbe L) hw₁ c₁ g₁
      (Q := fun B w a r s u => (Algebra.TensorProduct.productMap r.hom s.hom).toRingHom.Smooth ∧
        s ≫ W.p.map u = z ∧ ∀ (ξ : Covector (X := bunStack X (hopfGroup k H)) M.toBun)
          (D : tangentVectors (W.p.map u).hom) (v : PointDerivation k H) (i : ℕ),
            (∀ b, D.1 (r.hom b) = 0) → (∀ p a, ∀ n < m, D.1 (s.hom (jetCoordinate p n a)) =
              if i ≤ n then z.hom (jetCoordinate p (n - i) (PointDerivation.leftInvariant v a))
                else 0) → (rootCovector (L := L) (P := .ofGenerator M.toBun e₀ he₀) ξ).toFun u D =
                  M.loopForm ξ (tangentAdjoint γ⁻¹ (loopVector Ω v i))) hs
      fun B a t _ _ ha hta => by
        have h := exists_isValueAlong hP hΘ hm hm0 M he₀ hG T hE hγ B a ha t (hta.trans hγs.symm)
        exact h.elim fun f h => h.elim fun w h => h.elim fun r h => h.elim fun s h => h.elim
          fun u h => ⟨f, w, r, s, u, h.1, h.2.1, h.2.2.1, h.2.2.1.smooth, h.2.1, h.2.2.2⟩
  have : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj
    (SquareRootPoint.ofGenerator M.toBun e₀ he₀).point) := inferInstanceAs (IsLocalRing Ω)
  obtain ⟨ξ, rfl⟩ := (bijective_rootCovector (L := L) (P := .ofGenerator M.toBun e₀ he₀)
    (isUnit_iff_ne_zero.2 two_ne_zero)).2 Φ
  refine ⟨M.torsor, ξ, discFrame M, γ⁻¹, ⟨y, 𝟙 _, ξ, inferInstance, χ, hy, ξ.isMap_id, hΦ⟩,
    fun v i D' hD' => ?_⟩
  have ht := exists_tangentVector_along (k := k) (W := W) (x := y) u (r := r) (s := s')
    hv.formallySmooth (z := z) hz
  have ht := ht D'
  obtain ⟨D, hDr, hDs⟩ := ht
  exact (loopForm_discFrame M ξ _).trans ((hQ ξ D v i hDr fun p a n hn =>
    (hDs _).trans (hD' p a n hn)).symm.trans (hag D D' hDr hDs))

end SatakeTheory.MainEquivalence

end
