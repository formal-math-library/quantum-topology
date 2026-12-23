import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.IdealBaseChange
import Canon.Lemmas.MainEquivalence.PolarModel.Proofs.Basic
import Canon.Lemmas.MainEquivalence.Separated.Proofs.OpenPole

/-!
# The ideal of local systems among connections with poles

Local systems are the zero locus of the polar part of connections with poles. So their ideal is the
pullback of the ideal of the zero section of the stack of bundles with a polar part, which is
connective and has a dual.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUnitFibre_toOpenPole`: the ideal.
* `SatakeTheory.MainEquivalence.exists_poleModel_isUnitFibre`: the smooth stack and the ideal.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsStatement
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.PoleChart MonoidalCategory
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor MainEquivalence
open AlgebraicGeometry (Spec IsSmoothProjectiveCurve)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Points of a section over subalgebras.** -/
theorem factorsOver_section {k : Type u} [CommRing k] {V X : Prestack k} {A B : CommAlgCat.{u} k}
    {φ : A ⟶ B} {s : X ⟶ V} {f : V ⟶ X} (hs : s ≫ f = 𝟙 X)
    (hf : ∀ {v v' b : V.points _⦋0⦌} (c : Edge v b) (c' : Edge v' b),
      V.proj.app _ c.edge = (discreteEdge φ).edge → V.proj.app _ c'.edge = (discreteEdge φ).edge →
        (Hom.points f).app _ c.edge = (Hom.points f).app _ c'.edge →
          ∃ t : V.points _⦋2⦌, V.points.δ 0 t = c'.edge ∧ V.points.δ 1 t = c.edge ∧
            V.proj.app _ t = discreteTriangle (𝟙 A) φ) :
    FactorsOver φ s := by
  intro y l c hc
  have e₁ : ∀ {n : ℕ} (v : X.points _⦋n⦌), (Hom.points f).app _ ((Hom.points s).app _ v) = v :=
    fun v => congrArg (fun q : X ⟶ X => (Hom.points q).app _ v) hs
  have e₂ : ∀ {W W' : Prestack k} (q : W ⟶ W') {n : ℕ} (v : W.points _⦋n⦌),
      W'.proj.app _ ((Hom.points q).app _ v) = W.proj.app _ v := fun q _ v =>
    congrArg (fun q : _ ⟶ animatedAlgebras k => q.app _ v) (Hom.points_proj q)
  let e : Edge ((Hom.points f).app _ y) l := (c.map (Hom.points f)).ofEq rfl (e₁ l)
  have he : X.proj.app _ e.edge = (discreteEdge φ).edge := (e₂ f _).trans hc
  obtain ⟨t, ht₀, ht₁, ht⟩ := hf c (e.map (Hom.points s)) hc ((e₂ s _).trans he) (e₁ _).symm
  let w : Edge y ((Hom.points s).app _ ((Hom.points f).app _ y)) := Edge.mk (V.points.δ 2 t)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).trans
      ((congrArg (V.points.δ 1) ht₁).trans (Edge.src_eq _)))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).trans
      ((congrArg (V.points.δ 1) ht₀).trans (Edge.src_eq _)))
  refine ⟨_, w, e, ?_, he, ⟨Edge.CompStruct.mk t rfl ht₀ ht₁⟩⟩
  exact (δ_naturality_apply V.proj 2 t).trans ((congrArg ((animatedAlgebras k).δ 2) ht).trans
    (δ_two_discreteTriangle _ _))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X} {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) {ι : Type (u + 1)}
  {u : ι → (P.bundleStack BG).points _⦋0⦌}

include hη

omit [IsAlgClosed k] in
/-- Bundles lift injections to bundles with a polar part. -/
theorem liftsInjections_openZero :
    LiftsInjections (Hom.points (pathReplacement.proj (P.openZero BG u)))
      (P.openPolar BG u).proj := by
  obtain ⟨-, -, ψ, hψ⟩ := exists_classifyingData hη
  exact liftsInjections_of_liftsOver (P.openPolar BG u).property fun hφ =>
    (factorsOver_section (f := P.openForget BG u) (P.openZero_openForget BG u)
      fun c c' hc hc' hcc' => @exists_simplex_openForget _ _ _ _ _ _ _ _ _ _ _ _ _ _ hφ ψ hψ u _ _
        _ c c' hc hc' hcc').liftsOver

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The ideal of local systems** among bundles with a connection with poles is connective and has
a dual. -/
theorem exists_isUnitFibre_toOpenPole (hP : P.IsAdapted) (h : P.MeetsLocalSystems BG u)
    (hB : IsSmoothStack (P.openBundles BG u)) (hV : IsPerfectArtinStack (P.openPolar BG u))
    (hVs : IsSmoothStack (P.openPolar BG u))
    (hp : IsAffineMorphism (Hom.points (P.openForget BG u))) :
    ∃ Q, IsUnitFibre (pullbackColourMap hm (toOpenPole h)) Q ∧ isConnective hm _ Q ∧
      ∃ Q', Nonempty (ExactPairing Q Q') := by
  have hs : IsAffineMorphism (Hom.points (P.openZero BG u)) := by
    refine (isAffineMorphism_pathReplacement_iff _).1 (isAffineMorphism_dgPointsMap _
      (pathReplacement.leftFibrations_points _) (isEquivalence_toAnimated k)
      (isAffineMorphism_pathReplacement_proj (P.openZero BG u) _ hp ?_))
    rw [P.openZero_openForget]
    exact isAffineMorphism_of_isEquivalence (isEquivalence_of_isIso (𝟙 _))
  obtain ⟨Q, hQ, hc, Q', ⟨_⟩⟩ := exists_isUnitFibre_section (hm := hm) hV hVs hB
    (P.openZero_openForget BG u) hs hp (liftsInjections_openZero hη)
  let F := pullbackColourMap hm (P.openPolarPart BG u)
  let e := fibreProduct.lift (toOpenPole h) (ObjectProperty.homMk (openRestrictBundle h))
    (ObjectProperty.hom_ext _ (openRestrict_comm h).symm)
  have := animatedAlgebras.quasicategory k
  have he : InfinityCat.IsEquivalence (Hom.points e) := pathFibreProduct.isEquivalence_lift_symm
    (localSystems X BG).property (P.openBundles BG u).property (P.openPole BG u).property
    (P.openPolar BG u).property (openRestrict_comm h)
    (isEquivalence_openToZeroLocus h (isEquivalence_toZeroLocus hη hP))
  exact ⟨F.obj Q, (isUnitFibre_comp_iff he (fibreProduct.lift_fst _ _ _)).2
    (isUnitFibre_fst hs _ hQ), isConnective_pullback _ hc, F.obj Q',
      ⟨Functor.Monoidal.mapExactPairing F Q Q'⟩⟩

/-- **Local systems in a smooth perfect stack**: they are affine over it, and their ideal is
connective and has a dual. -/
theorem exists_poleModel_isUnitFibre [IsSmoothProjectiveCurve X.hom]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k (A := H))
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) :
    ∃ (P : PoleChart X) (_ : P.IsAdapted) (ι : Type (u + 1))
      (u : ι → (P.bundleStack BG).points _⦋0⦌) (h : P.MeetsLocalSystems BG u),
      IsPerfectArtinStack (P.openPole BG u) ∧ IsSmoothStack (P.openPole BG u) ∧
        IsAffineMorphism (Hom.points (toOpenPole h)) ∧
          ∃ Q, IsUnitFibre (pullbackColourMap hm (toOpenPole h)) Q ∧ isConnective hm _ Q ∧
            ∃ Q', Nonempty (ExactPairing Q Q') := by
  obtain ⟨P, hP, ι, u, h, hB, hV, hY, hs, ha, -⟩ := exists_polarModel (X := X) hG hη
  exact ⟨P, hP, ι, u, h, hY, hs, ha,
    exists_isUnitFibre_toOpenPole hη hP h hB.2 hV.1 hV.2.1 hV.2.2⟩

end SatakeTheory.MainEquivalence
