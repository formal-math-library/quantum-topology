import Canon.Lemmas.InfinityCat.ColimitSkeleta.GluingNatural
import Canon.Lemmas.MainEquivalence.Nilpotency.BundleMaps
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.LiftedMaps
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.NaturalColumns
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.ParabolicTraces
import Canon.Lemmas.MainEquivalence.NilpotentCone.Proofs.SectionsAtPoint
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.MultiplicativeBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleClasses
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.AffineDetermined

/-!
# Sections with positive weights on the reduction

Let a family of local systems of `G` on an affine prestack `S` lie over a bundle with connection
that has a reduction to `P`.  If the columns on the reduction of a section of a sheaf on `BG` have
positive weights, then the section dies in the sheaves on `BP` of representations of weight at most
zero, after restriction to an affine prestack over the local systems of `P`.

## Main results

* `SatakeTheory.MainEquivalence.isTensorPoints_map`
* `SatakeTheory.MainEquivalence.exists_map_vanishing`
-/

universe u

open CategoryTheory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack
open LanglandsStatement LanglandsSpectral SatakeTheory.Tori SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo)
open RightComodule MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

section TensorPoints

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {S E : Prestack k} {R : CommAlgCat.{u} k}
  {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}

/-- A map that keeps the initial points keeps the initial dg points. -/
theorem isStronglyInitial_dgPointsMap {r : S ⟶ E} {w : S.points _⦋0⦌} (hw : IsStronglyInitial w)
    (he : IsStronglyInitial ((Hom.points r).app (op ⦋0⦌) w)) {v : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hv : IsStronglyInitial v) : IsStronglyInitial ((dgPointsMap r).app (op ⦋0⦌) v) := by
  have := animatedAlgebras.quasicategory k
  have := E.2.innerFibration
  have : Quasicategory E.points := quasicategory_of_innerFibration E.proj
  have hT := isEquivalence_toAnimated k
  have hv' := (isEquivalence_dgPoints_fst hT S).isStronglyInitial_app hv
  exact (isEquivalence_dgPoints_fst hT E).isStronglyInitial_of_app
    (hw.app_of_app (φ := Hom.points r) he hv')

/-- Such a map keeps tensor points. -/
theorem isTensorPoints_map (hP : IsTensorPoints R P) {r : S ⟶ E} {w : S.points _⦋0⦌}
    (hw : IsStronglyInitial w) (he : IsStronglyInitial ((Hom.points r).app (op ⦋0⦌) w)) :
    IsTensorPoints R (P ≫ dgPointsMap (prod.map r (𝟙 _))) := by
  obtain ⟨⟨x, hx, hx₁, hxa⟩, ⟨y, hy₀, hy₁, hya⟩⟩ := hP
  refine ⟨⟨x ≫ dgPointsMap r, fun q => isStronglyInitial_dgPointsMap hw he (hx q), ?_, ?_⟩,
    ⟨y, hy₀, ?_, hya⟩⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dgPointsMap r) hx₁).trans ?_)
    rw [Category.assoc, Category.assoc, ← dgPointsMap_comp, ← dgPointsMap_comp, prod.map_fst]
  · rw [Category.assoc, dgPointsMap_algebra, hxa]
  · rw [hy₁, Category.assoc, ← dgPointsMap_comp, prod.map_snd, Category.comp_id]

end TensorPoints

section Vanishing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.Smooth k H] [Algebra.FiniteType k H]
  [Algebra.FiniteType k H'] {π : H →ₐc[k] H'} {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  {BG Z : Prestack k} {f : Z ⟶ BG}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints BG : SSet.{u + 1})}
  (hs : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left s)
  {s' : nerve (LocallyTrivialTorsor k H') ⟶ (dgPoints Z : SSet.{u + 1})} (a : Reduction π X)
  {S E : Prestack k} {w : S.points _⦋0⦌} (hw : IsStronglyInitial w)
  {e : E.points _⦋0⦌} (he : IsStronglyInitial e)
  {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
  (hP : IsTensorPoints a.bundle.toBunPoint.algebra P)
  {σ : S ⟶ localSystems X BG} (hσ : leftFibrations (Hom.points σ))
  {ρ : E ⟶ localSystems X Z}

omit [CharZero k] [Algebra.FiniteType k H'] in
/-- A natural transformation of columns is the identity on the rings. -/
theorem ring_app_eq {n m : ℕ} {c : Fin n → Fin n → H} {c' : Fin m → Fin m → H'}
    (G : inducedFunctor π hμ ⋙ torsorColumns c ⟶ torsorColumns c') (T : LocallyTrivialTorsor k H')
    (r : T.base) : (G.app T).ring.hom r = r :=
  ConcreteCategory.congr_hom (base_eq_id_of_natural (fun T => (G.app T).ring)
    (fun f => (congrArg RingModule.Hom.ring (G.naturality f)).symm) T) r

/-- The map to the induced torsor is the reduction. -/
theorem inducedAlong_toInduced (q : ReductionPoint X) :
    (inducedAlong π hμ ((connectionTorsors k H' X).obj (a.small, q))).toAlgHom.comp
        ((Reduction.toInduced hμ).app (a, q)).map.toAlgHom = (a.along q).toAlgHom :=
  ((inducedAlong π hμ ((Reduction.smallTorsors π X).obj (a, q))).existsUnique_lift hμ
    (a.along q)).exists.choose_spec

include hw hP hs he hσ in
/-- **The section dies** in the sheaves of weight at most zero. -/
theorem exists_map_vanishing {r : S ⟶ E} (hr : (Hom.points r).app (op ⦋0⦌) w = e)
    {θ : nerveToHo ⋙ mapHo (systemPoints P σ) ≅
      (Prod.sectR a.bundle (ReductionPoint X) ⋙ connectionTorsors k H X) ⋙ nerveToHo ⋙ mapHo s}
    (hθ : IsRealized (dgPoints.algebra BG) θ)
    {θ' : nerveToHo ⋙ mapHo (systemPoints (P ≫ dgPointsMap (prod.map r (𝟙 _))) ρ) ≅
      (Prod.sectR a.small (ReductionPoint X) ⋙ connectionTorsors k H' X) ⋙ nerveToHo ⋙ mapHo s'}
    (hθ' : IsRealized (dgPoints.algebra Z) θ')
    {β : nerveToHo ⋙ mapHo (s' ≫ dgPointsMap f) ≅ inducedFunctor π hμ ⋙ nerveToHo ⋙ mapHo s}
    (hβ : IsRealized (dgPoints.algebra BG) β) (l : H' →ₐc[k] AddMonoidAlgebra k ℤ)
    {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)
    {K : StableHomotopy (isStableCategory_qcoh BG)}
    (τ : nerveToHo ⋙ mapHo s ⋙ sheafPointHomology K.as.as ≅ torsorColumns (V.coeff b))
    (u : CoarseFunctor.unitObject (prod S (schemeDeRham X)) ⟶
      (hoPull (prod.map σ (𝟙 _) ≫ universalMap X BG)).obj K)
    {q : ReductionPoint X} (ε : q.1.obj →ₐ[k] k)
    (hu : ∑ i, (a.along q).toAlgHom
        ((pointColumn (prod.map σ (𝟙 _) ≫ universalMap X BG) θ τ q u).1 i) ⊗ₜ[k] b i ∈
      LinearMap.range ((weightsGE l (V.restrict π.toCoalgHom) 1).subtype.lTensor
        (pointRestriction a.small q).torsor.A)) :
    ∃ (v : E ⟶ S) (hv : v ≫ σ = ρ ≫ localSystemsMap X f), ∀ {M : FDComod.{u, u} k H'} {m : ℕ}
      (b' : Module.Basis (Fin m) k M) (_ : weightsGE l M 1 = ⊥)
      {K' : StableHomotopy (isStableCategory_qcoh Z)}
      (_ : nerveToHo ⋙ mapHo s' ⋙ sheafPointHomology K'.as.as ≅ torsorColumns (M.coeff b'))
      (_ : sheafClass K'.as.as ∈ bundleClasses _) (φ : (hoPull f).obj K ⟶ K')
      (x : CoarseFunctor.unitObject _ ⟶
        (hoPull (prod.map ρ (𝟙 _) ≫ universalMap X Z)).obj ((hoPull f).obj K)),
      x ≫ (hoPullComp (Eq.refl _)).hom.app K = restrictSection (prodMap_comp_eq hv) u →
        x ≫ (hoPull _).map φ = 0 := by
  obtain ⟨v, hv, hd⟩ := exists_liftedMap hμ hs a hw he hP hσ hr hθ hθ' hβ
  refine ⟨v, hv, fun {M m} b' hM {K'} τ' hK' φ x hx => ?_⟩
  obtain ⟨d, e₁, hd⟩ := hd q
  obtain ⟨G, hG⟩ := exists_natural_columns β τ φ τ'
  have key := hG (prodMap_comp_eq hv) d e₁ hx hd
  let y := ((torsorColumns (V.coeff b)).map ((pointInduced hμ a).app q)).map
    (pointColumn (prod.map σ (𝟙 _) ≫ universalMap X BG) θ τ q u)
  have hy (i : Fin n) : (inducedAlong π hμ ((connectionTorsors k H' X).obj (a.small, q))).toAlgHom
      ((show columnSections (V.coeff b) _ from y).1 i) = (a.along q).toAlgHom
        ((pointColumn (prod.map σ (𝟙 _) ≫ universalMap X BG) θ τ q u).1 i) :=
    DFunLike.congr_fun (inducedAlong_toInduced hμ a q) _
  have hu' := Eq.subst (motive := fun z => z ∈ LinearMap.range
    ((weightsGE l (V.restrict π.toCoalgHom) 1).subtype.lTensor
      (pointRestriction a.small q).torsor.A))
        (Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[k] b i) (hy i).symm) hu
  have h₀ := key.trans (map_torsorColumns_eq_zero hμ π l b b' hM G (ring_app_eq hμ G) y hu')
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  refine eq_zero_of_sectionValue_eq_zero (k := k) (isTensorPoints_map (k := k) hP hw (hr ▸ he)) ?_ ε
    (sectionValue_eq_zero_of_column (prod.map ρ (𝟙 _) ≫ universalMap X Z) θ' τ' h₀)
  exact (pullbackClass_sheafClass _ K'.as.as) ▸ pullbackClass_mem_bundleClasses _ hK'

end Vanishing

end SatakeTheory.MainEquivalence
