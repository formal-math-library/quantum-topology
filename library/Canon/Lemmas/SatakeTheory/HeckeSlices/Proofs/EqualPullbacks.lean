import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.GerbeReduction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CovectorExtensions
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ArcModifications
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModificationMaps
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModifiedValues

/-!
# Equal pullbacks of covectors to modifications

A covector of the parameters of a bundle and a covector at the source of a modification may have the
same values on the modifications of constant class.  They have the same pullback to the
modifications with a lattice in a scheme if the tangent vectors of this scheme come from arcs and
the residue form vanishes on the conjugate arcs.

## Main results

* `SatakeTheory.HeckeSlices.HasModifiedValues.pullback_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.Transforms
open scoped PowerSeries

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {σ : DiscFrame hV hs hx b.torsor} {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} {i : Γ ⟶ ρ.latticeAmbient N k} [IsClosedImmersion i.left]
  {U : Γ.left.Opens} {L : StackLine (bunStack X (hopfGroup k H))}

/-- The map of algebras of the parameters of a modification with a root. -/
theorem universalHom_typedBase (y : (typedRoots σ i U L).obj) :
    (universalHom ((typedBase σ i U L).obj y)).1 = Hecke.paramHom y.point.obj := by
  refine Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective ?_)
  refine (Category.comp_id _).symm.trans ((universalHom ((typedBase σ i U L).obj y)).2.trans ?_)
  show (((prod.lift (testHom (Hecke.paramHom y.point.obj)) (latticePoint σ i U y.point)) ≫
    prod.map (𝟙 _) (openPartι U)) ≫ prod.fst) = testHom (Hecke.paramHom y.point.obj)
  rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, Category.comp_id]

/-- **Equal pullbacks** to the modifications with a root and a lattice in a scheme. -/
theorem HasModifiedValues.pullback_eq {w : (typedRoots σ i U L).obj}
    {ξ : Covector ((typedBase σ i U L).obj w)} {ν : Covector ((typedResult σ i U L).obj w)}
    {η : Covector (X := bunStack X (hopfGroup k H))
      (bunPoint _ (Hecke.modification w.point.obj).source)}
    (hη : ∀ ⦃v : (squareRootGerbe L).obj⦄ (g : v ⟶ (typedResult σ i U L).obj w)
      (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map g.point).hom),
        η.toFun g.point D = ν.toFun g D)
    (h : HasModifiedValues σ ξ (M := Hecke.modification w.point.obj) η)
    {g : LoopGroup k H (Hecke.heckePt w.point.obj).algebra}
    {τ : discOver k _ ⟶ (Hecke.modification w.point.obj).source.tot}
    (hτ : IsLoopFrame σ (Hecke.modification w.point.obj) g τ)
    (hg : ∀ y : testScheme (dual (Hecke.heckePt w.point.obj).algebra) ⟶ Γ,
      testHom (dualπ _) ≫ y = latticePoint σ i U w.point ≫ openPartι U →
      ∃ (a : ArcGroup k H (dual (Hecke.heckePt w.point.obj).algebra))
        (_ : pointsMap k H (PowerSeries.mapAlgHom (dualπ _).hom) a = 1)
        (h₁ : IsLoopClass ρ N (loopTorsorClass k H _ (ArcGroup.toLoopGroup k H _ a *
          pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι _).hom) g))), y ≫ i = classWindow h₁)
    (hθ : ∀ v : tangentSpace k H ((Hecke.heckePt w.point.obj).algebra : Type u)⟦X⟧,
      pointForm hV hs (le_preimage_paramTuple hx _) hτ.comp_proj η (tangentAdjoint g⁻¹
        (tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k _) v)) = 0) :
    ν.pullback (typedResult σ i U L) = ξ.pullback (typedBase σ i U L) := by
  refine Covector.toFun_injective (funext fun y => funext fun f => LinearMap.ext fun D => ?_)
  obtain ⟨d, hd, rfl⟩ := exists_dualTangent_eq D
  -- the deformation of the modification
  let M := Hecke.modification y.point.obj
  obtain ⟨n₂, hn, hp₂, hn₂⟩ := IsPushBy.exists_lift (g' := (dualπ _).hom)
    (congrArg CommAlgCat.Hom.hom hd) (isPushBy_push M d.hom) (isPushBy_modification f.point.hom)
  obtain ⟨a, ha, h₁, hcl⟩ := hg (testHom d ≫ latticePoint σ i U y.point ≫ openPartι U)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ latticePoint σ i U y.point ≫ openPartι U)
      ((testHom_comp d (dualπ _)).symm.trans (congrArg testHom hd))).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ openPartι U) (testHom_latticePoint σ i U f.point)))))
  have hc₂ : modificationClass σ (M.push d.hom) = loopTorsorClass k H _
      (ArcGroup.toLoopGroup k H _ a *
        pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι _).hom) g) := by
    refine (map_modificationClass σ d (M.isPush_push d.hom)).symm.trans
      ((classWindow_eq_iff (y.point.property.choose.map d) h₁).1 ?_)
    refine (map_classWindow y.point.property.choose d).symm.trans
      ((congrArg (testHom d ≫ ·) (latticePoint_comp σ i U y.point).symm).trans (Eq.trans ?_ hcl))
    exact ((Category.assoc _ _ _).trans (congrArg (testHom d ≫ ·) (Category.assoc _ _ _))).symm
  -- the deformation of constant class
  obtain ⟨M₁, hM₁, hc₁⟩ := exists_modificationClass_eq σ (Hecke.paramHom y.point.obj ≫ d).hom
    (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι _).hom) g)
  have hp₁ : (dualπ _).hom.comp M₁.map = (Hecke.modification w.point.obj).map :=
    (congrArg _ hM₁).trans hp₂
  have hc : modificationClass σ M₁ = (torsorGrassmannian (hopfGroup k H)).map (dualι _)
      (modificationClass σ (Hecke.modification w.point.obj)) :=
    hc₁.trans ((OneLabel.map_loopTorsorClass (dualι _) g).symm.trans
      (congrArg _ ((exists_isLoopFrame_iff σ _).1 ⟨τ, hτ⟩).symm))
  let F := torsorGrassmannian (hopfGroup k H)
  obtain ⟨_, n₁, hn₁⟩ := isPush_of_map_modificationClass σ (dualπ _) hp₁ ((congrArg _ hc).trans
    (congrArg (fun f => f (modificationClass σ (Hecke.modification w.point.obj)))
      ((F.map_comp (dualι _) (dualπ _)).symm.trans ((congrArg F.map dualι_dualπ).trans
        (F.map_id _)))))
  have hl : (ν.pullback (typedResult σ i U L)).toFun f (dualTangent d hd) = deformationValue η n₂ :=
    (hη ((typedResult σ i U L).map f) (Covector.pushTangent (typedResult σ i U L) f
      (dualTangent d hd))).symm.trans ((η.toFun_congr rfl (LinearMap.ext fun a => rfl)).trans
        (deformationValue_eq η n₂ d (.ofPullback M.source _) hd hn).symm)
  have hd₁ : (Hecke.paramHom y.point.obj ≫ d) ≫ dualπ _ =
      (universalHom ((typedBase σ i U L).obj y) ≫ (typedBase σ i U L).map f).1 :=
    (Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·) (universalHom_typedBase y).symm hd)
  have hr : (ξ.pullback (typedBase σ i U L)).toFun f (dualTangent d hd) = deformationValue η n₁ :=
    ((ξ.toFun_congr rfl (LinearMap.ext fun a => congrArg (fun φ => (d.hom (φ.hom a)).snd)
      (universalHom_typedBase y).symm)).trans (ξ.map_comp (universalHom _)
        ((typedBase σ i U L).map f) (Covector.pushTangent (typedBase σ i U L) f
          (dualTangent d hd)))).symm.trans (h _ hd₁ (CommAlgCat.hom_ext hM₁) hc hp₁ n₁ hn₁)
  exact hl.trans ((deformationValue_eq_of_arc hτ ha hM₁ hc₁ hc₂ hp₁ n₁ hn₁ hp₂ n₂ hn₂ η hθ).trans
    hr.symm)

end SatakeTheory.HeckeSlices

end
