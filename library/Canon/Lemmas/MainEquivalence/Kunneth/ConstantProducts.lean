import Canon.Lemmas.MainEquivalence.Kunneth.FramedBundles
import Canon.Lemmas.MainEquivalence.Kunneth.RootedHoms

/-!
# Products of chains with the members of a family of bundles at constant points

The products of a chain of modifications at points that do not move with the members of a family of
bundles that has sections over discs around such points are all isomorphic, with their roots.

## Main results

* `MainEquivalence.exists_hom_zeroElement`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement FactorisationOperation

namespace MainEquivalence

variable {k : Type u} [Field k] {H₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- If a chain over a field maps to a chain, the points of the latter do not move. -/
theorem exists_forall_points_eq {K : Type u} [Field K] [Algebra k K]
    {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} (m : ChainPoint.Hom A B)
    (i : A.algebra ≅ CommAlgCat.of k K) (l : Label B.operation) :
    ∃ x, ∀ t, (B.points l).left t = x := by
  let x₀ : (testScheme (CommAlgCat.of k K)).left := IsLocalRing.closedPoint K
  have h₀ (s : (testScheme (CommAlgCat.of k K)).left) : s = x₀ :=
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  have h (t : (testScheme A.algebra).left) : t = (testHom i.hom).left x₀ := by
    rw [← h₀ ((testHom i.inv).left t), ← Scheme.Hom.comp_apply, ← Over.comp_left,
      ← PuncturedDiscData.testHom_comp, i.hom_inv_id, PuncturedDiscData.testHom_id]
    rfl
  refine ⟨(A.points (labelMap m.operation l)).left ((testHom i.hom).left x₀), fun t => ?_⟩
  rw [m.points_eq l, Over.comp_left, Scheme.Hom.comp_apply, h ((testHom m.map).left t)]

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable [IsAlgClosed k] [CharZero k] {H H₂ : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum H₁)]
  {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  (p : LieProduct φ₁ φ₂) (hH₁ : IsReductive k H₁) (hH : IsReductive k H) {R : CommAlgCat.{u} k}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)} {n : ℕ}
  (e : MvPolynomial (Fin n) k ≃ₐ[k] R)

/-- **Products of a chain at constant points with the members of a family** that has sections there
are isomorphic to that at the point zero. -/
theorem exists_hom_zeroElement (hP : HasConstantSections (⟨R, P⟩ : BunPoint X (hopfGroup k H₂)))
    {K : Type u} [Field K] [Algebra k K] {E E' : RootedChainPoint.{u, u + 1} k H₁ X} (m : E ⟶ E')
    (i : E.chain.algebra ≅ CommAlgCat.of k K) (z : (chainCoordinates k H₁ X n).obj E') :
    ∃ φ : (bundleFunctor e (p.detExtension hH₁ hH P)).obj ⟨E', z⟩ ⟶
        (bundleFunctor e (p.detExtension hH₁ hH P)).obj ((zeroElement k H₁ X n).obj E'),
      (RootedChainPoint.toBase k H X).IsHomLift
        (𝟙 ((RootedChainPoint.toBase k H₁ X).obj E')) φ := by
  have hE := exists_forall_points_eq (RootedChainPoint.Hom.chain m) i
  obtain ⟨σ⟩ := nonempty_nodeLifts hP hE (affinePoint e z.down)
  obtain ⟨τ⟩ := nonempty_nodeLifts hP hE (affinePoint e 0)
  let 𝓔 := productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P
  let T := chainBundles 𝓔 E'.chain (affinePoint e z.down)
  let S := chainBundles 𝓔 E'.chain (affinePoint e 0)
  let F := framedHomOver T S σ τ (ChainPoint.Hom.id E'.chain)
  let φ := rootedHomOver (p.detExtension hH₁ hH P) (p.detExtension hH₁ hH P)
    (RootedChainPoint.Hom.id E') F fun h => (p.isRunPushed_runDet_iff hH₁ hH T S F
      (framedHomOver_left T S σ τ (ChainPoint.Hom.id E'.chain)) h).2
  exact ⟨φ, inferInstanceAs ((RootedChainPoint.toBase k H X).IsHomLift
    ((RootedChainPoint.toBase k H X).map φ) φ)⟩

end MainEquivalence

end
