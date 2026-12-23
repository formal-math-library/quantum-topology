import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartColumns
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FramedTuple
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RepresentationVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TupleEntries

/-!
# The vectors of a framed local system

A connection torsor with a frame at a point of the curve is a family of local systems that is
constant at this point.  Over the charts of the de Rham prestack of the curve the sections of the
bundles of representations are the columns of the torsor, and at the point the vectors of a dual
basis are the standard columns of the frame.

## Main results

* `SatakeTheory.CoarseFunctor.toPoint_framedPoint`: the value of the family at the point.
* `SatakeTheory.CoarseFunctor.exists_framedColumns`: the family and the columns.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack HopfAlgebra
open LanglandsStatement LanglandsSpectral SatakeTheory.Tori LanglandsSpectral.RankOne
open ClassicalLanglands (LocalSystemPoint)
open LanglandsTheory.CrystalPoint (finiteTypePoints schemePrestack)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo)
open DerivedGeometry.TrivialTorsors (origin)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {S B : Prestack k} [IsAlgClosed k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

omit [IsAlgClosed k] in
/-- Pullbacks along equal composites agree. -/
theorem hoPullComp_hom_app_heq {T V : Prestack k} {f : S ⟶ T} {g : T ⟶ V} {h h' : S ⟶ V}
    (w : f ≫ g = h) (w' : f ≫ g = h') (K : StableHomotopy (isStableCategory_qcoh V)) :
    (hoPullComp w).hom.app K ≍ (hoPullComp w').hom.app K := by
  subst w
  subst w'
  rfl

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Maps of torsors act on the entries of columns. -/
theorem torsorColumns_map_val {n : ℕ} {c : Fin n → Fin n → H} {T T' : LocallyTrivialTorsor k H}
    (t : T ⟶ T') {m : ((torsorColumns c).obj T).module} {y : Fin n → T.torsor.A}
    (hm : (show columnSections c T.torsor from m).1 = y) :
    (show columnSections c T'.torsor from ((torsorColumns c).map t).map m).1 =
      fun l => t.map.toAlgHom (y l) := by
  subst hm
  rfl

/-- The local system of a connection torsor and its sections over charts, with given names for the
point and for the value there. -/
theorem exists_chartColumns_of_eq (hB : IsDerivedStack B.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ B.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (Limits.pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) B.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints B : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left s)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {w : S.points _⦋0⦌}
    (hw : IsStronglyInitial w) (hw' : S.proj.app _ w =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A.toBunPoint.algebra))
    {κ : Type u} [Unique κ] {x : point k ⟶ tuplesDeRham X κ} {o : point k ⟶ spreadPrestack X B κ}
    (ho : o ≫ spreadProj X B κ = x) {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
    (hz : IsStronglyInitial z) {d : point k ⟶ schemeDeRham X} (hd : x ≫ entryPoint X default = d)
    {g : point k ⟶ B} (hg : o ≫ entryValue X B default = g) {q₀ : ReductionPoint X}
    (hq : (dgPointsMap d).app (op ⦋0⦌) z =
      (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q₀))
    {T₀ : LocallyTrivialTorsor k H}
    (c₀ : Edge ((dgPointsMap g).app (op ⦋0⦌) z) (s.app (op ⦋0⦌) (nerveEquiv.symm T₀)))
    (t : T₀ ⟶ (connectionTorsors k H X).obj (A, q₀)) :
    ∃ (f : S ⟶ localSystems X B)
      (P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1}))
      (hf : prod.snd S (point k) ≫ g = prod.map f d ≫ universalMap X B),
      f ≫ atPoint _ x ≫ restrictToTuple X B κ = toPoint S ≫ o ∧
      IsTensorPoints A.toBunPoint.algebra P ∧
      ∀ {n : ℕ} {c : Fin n → Fin n → H} {K : StableHomotopy (isStableCategory_qcoh B)}
        (τ : nerveToHo ⋙ mapHo s ⋙ sheafPointHomology K.as.as ≅ torsorColumns c),
        ∃ β : ChartColumns A c P f K, ∀ {v : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌}
            (hv : IsChartPoint (k := k) A.toBunPoint.algebra P q₀ d z v)
            (r : unitObject (point k) ⟶ (hoPull g).obj K),
            β.column hv (pullSection (prod.snd S (point k)) r ≫ (hoPullComp hf).hom.app K) =
              ((torsorColumns c).map t).map ((τ.hom.app T₀).map ((sheafValueMap K c₀).map
                ((eqToHom (sheafValue_pullback g K z)).map (sectionValue _ z r)))) := by
  subst hd hg
  obtain ⟨f, P, hf, hP, h⟩ := exists_chartColumns hB hψ hs A hw hw' ho hz hq c₀ t
  exact ⟨f, P, prodSnd_entryValue hf, hf, hP, h⟩

variable {x : (Prestack.algebraPoints X).sections} {η : classifyingPoints k H ⟶ B.obj}
  {u : point k ⟶ (framedBundles x η).obj (𝟙_ (FramedFamily x))}

omit [CharZero k] [IsAlgClosed k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Algebra.FiniteType k H] in
/-- The value at the point of a family of local systems that restricts to a framed bundle. -/
theorem toPoint_framedPoint {f : S ⟶ localSystems X B}
    (hf : f ≫ atPoint _ (FramedFamily.constantPoint (Labels.{u} 0) x) ≫
      restrictToTuple X B (Labels.{u} 0) = toPoint S ≫ framedTuple u) :
    toPoint S ≫ framedPoint u ≫ frame η = f ≫ atPoint _ (curvePoint x) ≫ universalMap X B := by
  let _ : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  have h₀ : curvePoint x = FramedFamily.constantPoint (Labels.{u} 0) x ≫ entryPoint X default :=
    congrArg (_ ≫ ·) (tupleEntry_eq_entryPoint 0)
  have h := (congrArg (· ≫ entryValue X B default) hf.symm).trans ((Category.assoc _ _ _).trans
    (congrArg (f ≫ ·) ((Category.assoc _ _ _).trans (atPoint_universalMap B _).symm)))
  rw [← framedTuple_entryValue, h₀]
  exact (Category.assoc _ _ _).symm.trans h

attribute [local instance] preadditiveColours linearColours

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The local system of a connection torsor with a frame** at a point of the curve: over the
affine prestack `S` it is a family of local systems that is constant at the point.  Its sheaves for
the representations have over charts the columns of the torsor as sections, and at the point the
vectors of a dual basis are the images of the standard columns under the frame `t₀`. -/
theorem exists_framedColumns (hη : IsClassifyingStack k H η)
    {V : RepresentationVectors (pullbackColourMap hm (frame η)) k H} (hV : HasFrameColumns V)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {w : S.points _⦋0⦌}
    (hw : IsStronglyInitial w) (hw' : S.proj.app _ w =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A.toBunPoint.algebra))
    (u : point k ⟶ (framedBundles x η).obj (𝟙_ (FramedFamily x)))
    {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z)
    {d : point k ⟶ (schemePrestack X).deRham} (hd : curvePoint x = d) {q₀ : ReductionPoint X}
    (hq : (dgPointsMap d).app (op ⦋0⦌) z =
      (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q₀))
    (t₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H)
      (pointRestriction A q₀).torsor) :
    ∃ (f : S ⟶ localSystems X B)
      (P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1}))
      (hf : prod.snd S (point k) ≫ framedPoint u ≫ frame η = prod.map f d ≫ universalMap X B),
      f ≫ atPoint _ (FramedFamily.constantPoint (Labels.{u} 0) x) ≫
        restrictToTuple X B (Labels.{u} 0) = toPoint S ≫ framedTuple u ∧
      IsTensorPoints (k := k) A.toBunPoint.algebra P ∧
      ∀ (V₀ : FDComod.{u, u} k H) {n : ℕ} (b : Module.Basis (Fin n) k V₀)
        {K : StableHomotopy (isStableCategory_qcoh B)} (i : (toColours hm B).obj K ≅ V.obj V₀),
        ∃ β : ChartColumns A (fun l i => antipode k (V₀.coeff b i l)) P f K,
          ∀ {v : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌}
            (hv : IsChartPoint (k := k) A.toBunPoint.algebra P q₀ d z v) (j : Fin n),
            (β.column hv (pullSection (prod.snd S (point k)) (pointVector hm i
              (frameVector V (framedPoint u) (b.coord j))) ≫ (hoPullComp hf).hom.app K)).1 =
              fun l => t₀.toAlgHom (V₀.coeff b j l) := by
  let _ : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  obtain ⟨ψ, hψ', hψ⟩ := exists_torsorsMap_fibrewise (isEquivalence_toAnimated k) hη
    (isInitialOver_torsorArrows_of_finiteType hη)
  have hs : ∃ s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints B : SSet.{u + 1}),
    IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left s :=
      exists_isResolvedLift (Over.w ψ)
  obtain ⟨s, hs⟩ := hs
  have hc := hV hψ' hs (framedPoint u) hz
  obtain ⟨c₀, hc₀⟩ := hc
  obtain ⟨e, he⟩ := AffineTorsor.exists_hom_trivial (B := (origin k H).base) (Algebra.ofId k _) t₀
  let t : (torsorClassifyingFunctor k H).obj (origin k H) ⟶
      (connectionTorsors k H X).obj (A, q₀) := ⟨CommAlgCat.ofHom (Algebra.ofId k _), e⟩
  have h₀ : FramedFamily.constantPoint (Labels.{u} 0) x ≫ entryPoint X default = d :=
    (congrArg (_ ≫ ·) (tupleEntry_eq_entryPoint 0).symm).trans hd
  have h := exists_chartColumns_of_eq hη.2.1 hψ hs A hw hw' (framedTuple_spreadProj u) hz h₀
    (framedTuple_entryValue u) hq c₀ t
  obtain ⟨f, P, hf₀, hf', hP, h⟩ := h
  have hf : prod.snd S (point k) ≫ framedPoint u ≫ frame η =
    prod.map f d ≫ universalMap X B := hf₀
  refine ⟨f, P, hf, hf', hP, fun V₀ n b K i => ?_⟩
  have hτ := hc₀ V₀ b i
  obtain ⟨τ, hτ⟩ := hτ
  obtain ⟨β, hβ⟩ := h τ
  have e₀ := eq_of_heq (hoPullComp_hom_app_heq hf hf₀ K)
  exact ⟨β, fun hv j => (congrArg (fun m => (β.column hv (_ ≫ m)).1) e₀).trans
    ((congrArg Subtype.val (hβ hv _)).trans ((torsorColumns_map_val t (hτ j)).trans
      (funext fun l => congrArg (fun h => h.toAlgHom (V₀.coeff b j l)) he)))⟩

end SatakeTheory.CoarseFunctor

end
