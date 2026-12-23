import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedFamilies
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.FamilyMaps
import Canon.Lemmas.MainEquivalence.Nilpotency.LiftedHomotopies
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.HomotopyComponents
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.SystemHomotopies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartColumns

/-!
# Maps into the stack of local systems over a family with a reduction

An affine prestack `S` over the stack of local systems at a bundle with connection `A`, a reduction
of `A` to a smaller group and an affine prestack `E` over the local systems of the smaller group at
the reduction: then `E` maps to `S` over the stack of local systems.  At the classical points of the
curve this map is the map of the torsor of the reduction to that of `A`.

## Main results

* `SatakeTheory.MainEquivalence.exists_inducedIso`: the induced torsors on the classifying stacks.
* `SatakeTheory.MainEquivalence.exists_liftedMap`: the map of the affine prestacks.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack
open LanglandsStatement LanglandsSpectral SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open RightComodule

noncomputable section

namespace SatakeTheory.MainEquivalence

section Times

variable {k : Type u} [CommRing k] {S Y B : Prestack k} {h : S.points ⊗ Δ[1] ⟶ Y.points}
  (hh : h ≫ Y.proj = fst _ _ ≫ S.proj) {g : Y ⟶ B} {h' : S.points ⊗ Δ[1] ⟶ B.points}
  (e : h ≫ Hom.points g = h') (hh' : h' ≫ B.proj = fst _ _ ≫ S.proj)

include e

/-- The homotopy of dg points followed by a map. -/
theorem dgPointsHomotopy_map :
    dgPointsHomotopy h hh ≫ dgPointsMap g = dgPointsHomotopy h' hh' := by
  subst e
  ext d ⟨z, t⟩
  rfl

/-- The homotopy of products followed by a map. -/
theorem homotopyTimes_map (C : Prestack k) :
    homotopyTimes C hh ≫ Hom.points (prod.map g (𝟙 C)) = homotopyTimes C hh' := by
  subst e
  refine Limits.pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (congrArg Hom.points (prod.map_fst g (𝟙 C)))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Hom.points g) (Limits.pullback.lift_fst _ _ _)).trans
          ((Category.assoc _ _ _).trans (Limits.pullback.lift_fst _ _ _).symm))))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg Hom.points
      ((prod.map_snd g (𝟙 C)).trans (Category.comp_id _)))).trans
        ((Limits.pullback.lift_snd _ _ _).trans (Limits.pullback.lift_snd _ _ _).symm))

end Times

section Edges

variable {k : Type u} [CommRing k] {S B : Prestack k}

/-- The edges of dg points of a homotopy of maps of the first factor. -/
theorem exists_edges_of_homotopy {E S' : Prestack k} {σ : S ⟶ S'} {v : E ⟶ S} {r : S ⟶ E}
    {H : S.points ⊗ Δ[1] ⟶ S.points} (H₀ : ι₀ ≫ H = 𝟙 _) (H₁ : ι₁ ≫ H = Hom.points (r ≫ v))
    {h : S.points ⊗ Δ[1] ⟶ S'.points} (hH : H ≫ Hom.points σ = h)
    (hh : h ≫ S'.proj = fst _ _ ≫ S.proj) (C : Prestack k) (g : prod S' C ⟶ B)
    (hg : (homotopyTimes C hh ≫ Hom.points g) ≫ B.proj = fst _ _ ≫ (prod S C).proj)
    (x : (dgPoints (prod S C) : SSet.{u + 1}) _⦋0⦌) :
    ∃ d : Edge x ((dgPointsMap (prod.map v (𝟙 C))).app (op ⦋0⦌)
        ((dgPointsMap (prod.map r (𝟙 C))).app (op ⦋0⦌) x)),
      (d.map (dgPointsMap (prod.map σ (𝟙 C) ≫ g))).edge =
        yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ dgPointsHomotopy _ hg) := by
  have hH' : H ≫ S.proj = fst _ _ ≫ S.proj := by
    rw [← hh, ← hH, Category.assoc, Hom.points_proj]
  let D := dgPointsHomotopy (homotopyTimes C hH') (homotopyTimes_proj C hH')
  have D₀ : ι₀ ≫ D = 𝟙 _ := by
    refine (lift_id_const_dgPointsHomotopy (𝟙 (prod S C)) _ _ _ ?_).trans (dgPointsMap_id _)
    exact (lift_const_homotopyTimes C hH' _ (e := 𝟙 S) H₀).trans
      (congrArg Hom.points (prod.map_id_id _ _))
  have D₁ : ι₁ ≫ D = dgPointsMap (prod.map r (𝟙 C)) ≫ dgPointsMap (prod.map v (𝟙 C)) := by
    refine (lift_id_const_dgPointsHomotopy (prod.map (r ≫ v) (𝟙 C)) _ _ _
      (lift_const_homotopyTimes C hH' _ H₁)).trans ?_
    rw [← dgPointsMap_comp, prod.map_map, Category.comp_id]
  refine ⟨MapEdge.component D D₀ D₁ x, ?_⟩
  have hD : D ≫ dgPointsMap (prod.map σ (𝟙 C) ≫ g) = dgPointsHomotopy _ hg :=
    dgPointsHomotopy_map _ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Hom.points g)
      (homotopyTimes_map hH' hH hh C))) hg
  refine (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ D)
    (dgPointsMap (prod.map σ (𝟙 C) ≫ g))).symm.trans (congrArg SSet.yonedaEquiv ?_)
  exact (Category.assoc _ _ _).trans (congrArg (lift _ _ ≫ ·) hD)

end Edges

section Values

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {S E Z B : Prestack k}
  {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}

/-- The values of a family along a map. -/
theorem systemPoints_comp (r : S ⟶ E) (ρ : E ⟶ localSystems X Z) :
    systemPoints P (r ≫ ρ) = systemPoints (P ≫ dgPointsMap (prod.map r (𝟙 _))) ρ := by
  refine (congrArg (fun g => P ≫ dgPointsMap g) (familyOfMap_comp r ρ)).trans ?_
  exact (congrArg (P ≫ ·) (dgPointsMap_comp _ _)).trans (Category.assoc _ _ _).symm

/-- The values of the image of a family under a map of the targets. -/
theorem systemPoints_localSystemsMap (ρ : S ⟶ localSystems X Z) (f : Z ⟶ B) :
    systemPoints P (ρ ≫ localSystemsMap X f) = systemPoints P ρ ≫ dgPointsMap f := by
  refine (congrArg (fun g => P ≫ dgPointsMap g) (familyOfMap_localSystemsMap ρ f)).trans ?_
  exact (congrArg (P ≫ ·) (dgPointsMap_comp _ _)).trans (Category.assoc _ _ _).symm

end Values

section Homotopy

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [LocallyOfFiniteType X.hom] {S B : Prestack k}

/-- Homotopies of the values of families of local systems come from homotopies of families. -/
theorem exists_systemHomotopy_of_eq {w : S.points _⦋0⦌} (hw : IsStronglyInitial w)
    {R : CommAlgCat.{u} k}
    {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
    (hP : IsTensorPoints R P) {f f' : S ⟶ localSystems X B}
    {G : nerve (ReductionPoint X) ⟶ (dgPoints B : SSet.{u + 1})} (hG : systemPoints P f' = G)
    {K : nerve (ReductionPoint X) ⊗ Δ[1] ⟶ (dgPoints B : SSet.{u + 1})}
    (K₀ : ι₀ ≫ K = systemPoints P f) (K₁ : ι₁ ≫ K = G)
    (hK : K ≫ dgPoints.algebra B = fst _ _ ≫ systemPoints P f ≫ dgPoints.algebra B) :
    ∃ (h : S.points ⊗ Δ[1] ⟶ (localSystems X B).points)
      (hh : h ≫ (localSystems X B).proj = fst _ _ ≫ S.proj)
      (H₀ : ι₀ ≫ systemHomotopy P hh = systemPoints P f)
      (H₁ : ι₁ ≫ systemHomotopy P hh = G),
      ι₀ ≫ h = Hom.points f ∧ ι₁ ≫ h = Hom.points f' ∧ ∀ q,
        HomotopyCategory.homMk (MapEdge.component _ H₀ H₁ q).toTruncated =
          HomotopyCategory.homMk (MapEdge.component K K₀ K₁ q).toTruncated := by
  subst hG
  exact exists_systemHomotopy hw hP K₀ K₁ hK

end Homotopy

section Core

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.Smooth k H] [Algebra.FiniteType k H]
  [Algebra.FiniteType k H'] {π : H →ₐc[k] H'} {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
  {η' : classifyingPoints k H' ⟶ Z.obj} {f : Z ⟶ BG} (hf : IsInducedClassifyingMap π η' η f)
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  (hψ : AreNaturallyEquivalentOver BG.obj.hom
    (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
  {ψ' : (ClassicalPrestack.torsors k H').animatedPoints ⟶ Z.obj}
  (hψ' : AreNaturallyEquivalentOver Z.obj.hom
    (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H') ≫ ψ').left η'.left)
  {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints BG : SSet.{u + 1})}
  (hs : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left s)
  {s' : nerve (LocallyTrivialTorsor k H') ⟶ (dgPoints Z : SSet.{u + 1})}
  (hs' : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H')) ψ'.left s')
  (a : Reduction π X)
  {S E : Prestack k} {w : S.points _⦋0⦌} (hw : IsStronglyInitial w)
  {e : E.points _⦋0⦌} (he : IsStronglyInitial e)
  {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
  (hP : IsTensorPoints a.bundle.toBunPoint.algebra P)
  {σ : S ⟶ localSystems X BG} (hσ : leftFibrations (Hom.points σ))
  {ρ : E ⟶ localSystems X Z}

omit [Algebra.FiniteType k H'] in
include hη hf hψ hψ' hs hs' in
/-- The map of classifying stacks takes a torsor to the induced torsor, on dg points. -/
theorem exists_inducedIso :
    ∃ β : nerveToHo ⋙ mapHo (s' ≫ dgPointsMap f) ≅ inducedFunctor π hμ ⋙ nerveToHo ⋙ mapHo s,
      IsRealized (dgPoints.algebra BG) β := by
  have := quasicategory_dgPoints BG
  have := quasicategory_dgAlgebra k
  have h := ((hs'.comp_right f).areNaturallyEquivalentOver_iff
    (hs.comp_left (nerveMap (inducedFunctor π hμ)))).1
      (areNaturallyEquivalentOver_inducedTorsors hμ hη hf hψ hψ')
  obtain ⟨β, hβ⟩ := exists_isRealized (leftFibrations_dgPointsAlgebra BG) h
  exact ⟨β, hβ⟩

/-- The torsors of the bundle of a reduction are induced from those of the reduction. -/
def pointInduced : Prod.sectR a.bundle (ReductionPoint X) ⋙ connectionTorsors k H X ⟶
    (Prod.sectR a.small (ReductionPoint X) ⋙ connectionTorsors k H' X) ⋙ inducedFunctor π hμ where
  app q := (Reduction.toInduced hμ).app (a, q)
  naturality q q' m := (Reduction.toInduced hμ).naturality (X := (a, q)) (Y := (a, q')) (𝟙 a, m)

/-- They are equal over the algebras. -/
theorem nerveHomotopy_pointInduced :
    InfinityCat.nerveHomotopy (pointInduced hμ a) ≫ nerveMap (LocallyTrivialTorsor.forget k H) =
      fst _ _ ≫ nerveMap (Prod.sectR a.bundle (ReductionPoint X) ⋙ connectionTorsors k H X) ≫
        nerveMap (LocallyTrivialTorsor.forget k H) := by
  refine (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).trans ?_
  exact nerveHomotopy_id _

include hw hP hs he hσ in
/-- **The map of the affine prestacks**, with its values at the classical points of the curve: up to
an edge `d` it is the map of the torsors. -/
theorem exists_liftedMap {r : S ⟶ E} (hr : (Hom.points r).app (op ⦋0⦌) w = e)
    {θ : nerveToHo ⋙ mapHo (systemPoints P σ) ≅
      (Prod.sectR a.bundle (ReductionPoint X) ⋙ connectionTorsors k H X) ⋙ nerveToHo ⋙ mapHo s}
    (hθ : IsRealized (dgPoints.algebra BG) θ)
    {θ' : nerveToHo ⋙ mapHo (systemPoints (P ≫ dgPointsMap (prod.map r (𝟙 _))) ρ) ≅
      (Prod.sectR a.small (ReductionPoint X) ⋙ connectionTorsors k H' X) ⋙ nerveToHo ⋙ mapHo s'}
    (hθ' : IsRealized (dgPoints.algebra Z) θ')
    {β : nerveToHo ⋙ mapHo (s' ≫ dgPointsMap f) ≅ inducedFunctor π hμ ⋙ nerveToHo ⋙ mapHo s}
    (hβ : IsRealized (dgPoints.algebra BG) β) :
    ∃ v : E ⟶ S, v ≫ σ = ρ ≫ localSystemsMap X f ∧ ∀ q,
      ∃ (d : Edge (P.app (op ⦋0⦌) (nerveEquiv.symm q))
          ((dgPointsMap (prod.map v (𝟙 (schemeDeRham X)))).app (op ⦋0⦌)
            ((P ≫ dgPointsMap (prod.map r (𝟙 _))).app (op ⦋0⦌) (nerveEquiv.symm q))))
        (e₁ : (dgPointsMap (prod.map σ (𝟙 _) ≫ universalMap X BG)).app (op ⦋0⦌)
          ((dgPointsMap (prod.map v (𝟙 (schemeDeRham X)))).app (op ⦋0⦌)
            ((P ≫ dgPointsMap (prod.map r (𝟙 _))).app (op ⦋0⦌) (nerveEquiv.symm q))) =
              (systemPoints (P ≫ dgPointsMap (prod.map r (𝟙 _))) ρ ≫ dgPointsMap f).app (op ⦋0⦌)
                (nerveEquiv.symm q)),
        HomotopyCategory.homMk ((d.map (dgPointsMap (prod.map σ (𝟙 _) ≫
            universalMap X BG))).ofEq rfl e₁).toTruncated ≫
              (mapHo (dgPointsMap f)).map (θ'.hom.app q) ≫ β.hom.app _ =
          θ.hom.app q ≫ (mapHo s).map (nerveToHo.map ((pointInduced hμ a).app q)) := by
  have := quasicategory_dgPoints BG
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hα : InfinityCat.nerveHomotopy (pointInduced hμ a) ≫ s ≫ dgPoints.algebra BG =
      fst _ _ ≫ nerveMap (Prod.sectR a.bundle (ReductionPoint X) ⋙ connectionTorsors k H X) ≫
        s ≫ dgPoints.algebra BG := by
    rw [hs.1]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ resolvedPoints k)
      (nerveHomotopy_pointInduced hμ a)).trans rfl)
  obtain ⟨κ, ⟨K, K₀, K₁, hK, hKκ⟩, hκ⟩ := exists_areComponents_comp
    (leftFibrations_dgPointsAlgebra BG) (dgPointsMap_algebra f) hθ hθ' hβ (pointInduced hμ a) hα
  obtain ⟨h, hh, L₀, L₁, h₀, h₁, hc⟩ := exists_systemHomotopy_of_eq hw hP
    ((systemPoints_comp r _).trans (systemPoints_localSystemsMap ρ f)) K₀ K₁ hK
  have he₁ : IsStronglyInitial ((Hom.points r).app (op ⦋0⦌) w) := hr ▸ he
  obtain ⟨v, H, hv, H₀, H₁, hH⟩ := exists_map_homotopy hσ hw he₁ _ h₀ h₁
  refine ⟨v, hv, fun q => ?_⟩
  obtain ⟨d, hd⟩ := exists_edges_of_homotopy H₀ H₁ hH hh (schemeDeRham X) (universalMap X BG)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Hom.points_proj _)).trans
      (homotopyTimes_proj (schemeDeRham X) hh))) (P.app (op ⦋0⦌) (nerveEquiv.symm q))
  let d' := MapEdge.component (systemHomotopy P hh) L₀ L₁ (nerveEquiv.symm q)
  have hdd : (d.map (dgPointsMap (prod.map σ (𝟙 _) ≫ universalMap X BG))).edge = d'.edge := by
    refine hd.trans (congrArg SSet.yonedaEquiv ?_)
    refine ((lift_whiskerRight_assoc _ _ _ _).trans (congrArg (fun m => lift m (𝟙 _) ≫ _) ?_)).symm
    exact SSet.const_comp _ _
  refine ⟨d, ?_, ?_⟩
  · refine (d.map (dgPointsMap (prod.map σ (𝟙 _) ≫ universalMap X BG))).tgt_eq.symm.trans ?_
    rw [hdd]
    exact d'.tgt_eq
  · refine Eq.trans (congrArg (· ≫ _) ?_) (hκ q)
    exact (congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated)
      (Edge.ext hdd)).trans ((hc _).trans (hKκ _))

end Core

end SatakeTheory.MainEquivalence
