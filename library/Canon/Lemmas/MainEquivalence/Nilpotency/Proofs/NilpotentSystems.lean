import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.MainEquivalence.LocalSystems.HorizontalColumns
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.CurvePoints
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.NilpotentColumns
import Canon.Lemmas.MainEquivalence.Separated.IrreducibleSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartColumns

/-!
# Nilpotent sections over a curve with connection

Let `A` be a bundle with connection on a smooth projective curve `X` over the ground field, given by
a family of local systems over a point `S`.  A section over `S × X_dR` of the sheaf of the coadjoint
representation is a horizontal section of the coadjoint bundle of `A`.  If it acts nilpotently at
one point, then it is nilpotent.

## Main results

* `SatakeTheory.MainEquivalence.isNilpotentSection_of_columns`: sections with a nilpotent column.
* `SatakeTheory.MainEquivalence.IsRealisation.exists_isNilpotentSection`: nilpotent sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
open SatakeTheory.CoarseFunctor HopfAlgebra
open ClassicalLanglands (LocalSystemPoint)
open DeRhamCrystal (parameters)
open InfinityCat.SegalFibration (mapHo)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Columns

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {B Y : Prestack k} {n : ℕ} {c : Fin n → Fin n → H} {J : Type (u + 1)} [Category.{u} J]
  {P : nerve J ⟶ (dgPoints Y : SSet.{u + 1})} {g : Y ⟶ B}
  {F : nerve J ⟶ (dgPoints B : SSet.{u + 1})} {K : StableHomotopy (isStableCategory_qcoh B)}

/-- The values of a section of a pullback are natural. -/
theorem sheafValueMap_edgeMk (hF : P ≫ dgPointsMap g = F) (u : unitObject Y ⟶ (hoPull g).obj K)
    {q q' : J} (m : q ⟶ q')
    (e : (dgPointsMap g).app (op ⦋0⦌) (P.app (op ⦋0⦌) (nerveEquiv.symm q)) =
      F.app (op ⦋0⦌) (nerveEquiv.symm q))
    (e' : (dgPointsMap g).app (op ⦋0⦌) (P.app (op ⦋0⦌) (nerveEquiv.symm q')) =
      F.app (op ⦋0⦌) (nerveEquiv.symm q')) :
    (sheafValueMap K ((nerve.edgeMk m).map F)).map (pullbackValue g K e u) =
      pullbackValue g K e' u := by
  have h : (((nerve.edgeMk m).map P).map (dgPointsMap g)).ofEq e e' = (nerve.edgeMk m).map F :=
    Edge.ext (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋1⦌)) (nerve.edgeMk m).edge)
  rw [← h]
  exact sheafValueMap_pullbackValue g e e' ((nerve.edgeMk m).map P) u

/-- The columns of a section of a pullback are natural. -/
theorem map_sectionColumn (hF : P ≫ dgPointsMap g = F) (u : unitObject Y ⟶ (hoPull g).obj K)
    {q q' : J} {m : q ⟶ q'}
    (e : (dgPointsMap g).app (op ⦋0⦌) (P.app (op ⦋0⦌) (nerveEquiv.symm q)) =
      F.app (op ⦋0⦌) (nerveEquiv.symm q))
    (e' : (dgPointsMap g).app (op ⦋0⦌) (P.app (op ⦋0⦌) (nerveEquiv.symm q')) =
      F.app (op ⦋0⦌) (nerveEquiv.symm q')) {T T' : LocallyTrivialTorsor k H} {t : T ⟶ T'}
    {φ : sheafValue K (F.app (op ⦋0⦌) (nerveEquiv.symm q)) ⟶ (torsorColumns c).obj T}
    {φ' : sheafValue K (F.app (op ⦋0⦌) (nerveEquiv.symm q')) ⟶ (torsorColumns c).obj T'}
    (h : sheafValueMap K ((nerve.edgeMk m).map F) ≫ φ' = φ ≫ (torsorColumns c).map t) (l : Fin n) :
    t.map.toAlgHom ((sectionColumn g K e φ u).1 l) = (sectionColumn g K e' φ' u).1 l := by
  have h' := congrArg (elementColumn · (pullbackValue g K e u)) h
  exact congrArg (fun x : columnSections c T'.torsor => x.1 l)
    (h'.symm.trans (congrArg (elementColumn φ') (sheafValueMap_edgeMk hF u m e e')))

end Columns

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- **A horizontal section with a nilpotent column is nilpotent.** -/
theorem isNilpotentSection_of_columns (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    {s : A.horizontalSections (coadjointComodule k H)} {n : ℕ}
    {b : Module.Basis (Fin n) k (coadjointComodule k H)}
    {v : ∀ q : ReductionPoint X,
      columnSections ((coadjointComodule k H).coeff b) (pointRestriction A q).torsor}
    (hv : ∀ ⦃q q' : ReductionPoint X⦄ (m : q ⟶ q') (i : Fin n),
      (transportedMap (𝟙 A) m).toAlgHom ((v q).1 i) = (v q').1 i)
    (hs : ∀ q : ReductionPoint X, LanglandsStatement.IsChartPoint q →
      (evalPoint (pointRestriction A q).point).toLinearMap.rTensor _ (horizontalVector A s) =
        ∑ i, (v q).1 i ⊗ₜ b i) (x : parameters (CommAlgCat.of k k) ⟶ X)
    (h : ∀ o : (pointRestriction A (chartPoint k x)).torsor.A →ₐ[k] k, IsNilpotentCoadjoint
      (∑ i, o ((v (chartPoint k x)).1 i) ⊗ₜ[k] (b i : Module.Dual k (PointDerivation k H)))) :
    A.IsNilpotentSection s := by
  obtain ⟨q, m, hq⟩ := exists_hom_chartPoint x
  let T := (pointRestriction A (chartPoint k x)).torsor
  have hb : Function.Bijective (algebraMap k (A.toBunPoint.algebra ⊗[k] (chartPoint k x).1.obj)) :=
    (Algebra.TensorProduct.rid k k A.toBunPoint.algebra).symm.bijective.comp hA
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  have := T.isTorsor.finitePresentation
  have := T.isTorsor.faithfullyFlat
  have := hb.1.nontrivial
  have : Nontrivial T.A := (FaithfulSMul.algebraMap_injective
    (A.toBunPoint.algebra ⊗[k] (chartPoint k x).1.obj) T.A).nontrivial
  have : Algebra.FiniteType k (A.toBunPoint.algebra ⊗[k] (chartPoint k x).1.obj) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId k _) hb.2
  have : Algebra.FiniteType k T.A := Algebra.FiniteType.trans
    (S := A.toBunPoint.algebra ⊗[k] (chartPoint k x).1.obj) ‹_› inferInstance
  obtain ⟨o⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := k) (B := T.A)
  let φ := o.comp (transportedMap (𝟙 A) m).toAlgHom
  have hf : IsField A.toBunPoint.algebra :=
    (AlgEquiv.ofBijective (Algebra.ofId k _) hA).symm.toMulEquiv.isField (Field.toIsField k)
  refine _root_.MainEquivalence.isNilpotentSection_of_point hf s
    (algHomEquivSpec φ ≫ (pointRestriction A q).point) ?_
  have h₁ : (evalPoint (algHomEquivSpec φ ≫ (pointRestriction A q).point)).toLinearMap =
      φ.toLinearMap ∘ₗ (evalPoint (pointRestriction A q).point).toLinearMap :=
    LinearMap.ext fun a => evalPoint_comp φ _ a
  refine (congrArg IsNilpotentCoadjoint ?_).mpr (h o)
  refine (congrArg (fun f => f.rTensor _ (horizontalVector A s)) h₁).trans ?_
  refine (LinearMap.rTensor_comp_apply _ _ _ _).trans ((congrArg _ (hs q hq)).trans ?_)
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ =>
    congrArg (fun a => o a ⊗ₜ[k] b i) (hv m i))

attribute [local instance] preadditiveColours

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Y BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor BG : SSet.{u + 1})}
  (hG : IsRealisation η G) {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  (hψ : AreNaturallyEquivalentOver BG.obj.hom
    (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
  {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints BG : SSet.{u + 1})}
  (hs : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left s)

omit [Quasicategory (DGAlgebra k)] in
/-- The columns of a section with the values of a bundle with connection are natural. -/
theorem exists_natural_sectionColumn
    {P : nerve (ReductionPoint X) ⟶ (dgPoints Y : SSet.{u + 1})} {g : Y ⟶ BG}
    {F : nerve (ReductionPoint X) ⟶ (dgPoints BG : SSet.{u + 1})} (hF : P ≫ dgPointsMap g = F)
    (e : ∀ q : ReductionPoint X, (dgPointsMap g).app (op ⦋0⦌)
      (P.app (op ⦋0⦌) (nerveEquiv.symm q)) = F.app (op ⦋0⦌) (nerveEquiv.symm q))
    (θ : nerveToHo ⋙ mapHo F ≅ (Prod.sectR A _ ⋙ connectionTorsors k H X) ⋙ nerveToHo ⋙ mapHo s)
    {n : ℕ} {b : Module.Basis (Fin n) k (coadjointComodule k H)}
    {K : StableHomotopy (isStableCategory_qcoh BG)}
    (τ : nerveToHo ⋙ mapHo s ⋙ sheafPointHomology K.as.as ≅
      torsorColumns ((coadjointComodule k H).coeff b)) (u : unitObject Y ⟶ (hoPull g).obj K) :
    ∃ v : ∀ q, columnSections ((coadjointComodule k H).coeff b) (pointRestriction A q).torsor,
      (∀ q, v q = sectionColumn g K (e q) (valueColumns θ τ q) u) ∧
        ∀ ⦃q q' : ReductionPoint X⦄ (m : q ⟶ q') (l : Fin n),
          (transportedMap (𝟙 A) m).toAlgHom ((v q).1 l) = (v q').1 l :=
  ⟨_, fun _ => rfl, fun q q' m l =>
    map_sectionColumn hF u (e q) (e q') (valueColumns_naturality θ τ m) l⟩

include hψ hs in
/-- Sections of the coadjoint sheaf with the values of a bundle with connection that act nilpotently
at a rational point of the curve are nilpotent horizontal sections. -/
theorem IsRealisation.exists_isNilpotentSection_of_edge
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    {P : nerve (ReductionPoint X) ⟶ (dgPoints Y : SSet.{u + 1})} {g : Y ⟶ BG}
    {F : nerve (ReductionPoint X) ⟶ (dgPoints BG : SSet.{u + 1})} (hF : P ≫ dgPointsMap g = F)
    (e : ∀ q : ReductionPoint X, (dgPointsMap g).app (op ⦋0⦌)
      (P.app (op ⦋0⦌) (nerveEquiv.symm q)) = F.app (op ⦋0⦌) (nerveEquiv.symm q))
    (θ : nerveToHo ⋙ mapHo F ≅ (Prod.sectR A _ ⋙ connectionTorsors k H X) ⋙ nerveToHo ⋙ mapHo s)
    {W : FDComod.{u, u} k H} {t : coadjointComodule k H ⊗ W ⟶ W}
    (ht : ∀ l : Module.Dual k (PointDerivation k H),
      IsNilpotent (FDComod.Hom.toLinearMap t ∘ₗ TensorProduct.mk k _ W l : Module.End k W) →
        IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] l))
    {u : 𝟙_ (ColoursQCoh hm Y) ⟶ (pullbackColourMap hm g).obj
      (hG.sheaves.obj (coadjointComodule k H))} {x : point k ⟶ Y}
    (hu : IsNilpotent (End.of ((pullbackColourMap hm x).map (sectionMap
      (W := hG.sheaves ⋙ pullbackColourMap hm g) u t))))
    {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z)
    {x' : parameters (CommAlgCat.of k k) ⟶ X} (d : Edge ((dgPointsMap x).app _ z)
      (P.app (op ⦋0⦌) (nerveEquiv.symm (chartPoint k x'))))
    (j : (toColours hm Y).obj (unitObject _) ≅ 𝟙_ _) {n : ℕ}
    (b : Module.Basis (Fin n) k (coadjointComodule k H))
    {K : StableHomotopy (isStableCategory_qcoh BG)}
    (i : (toColours hm BG).obj K ≅ hG.sheaves.obj (coadjointComodule k H))
    (τ : nerveToHo ⋙ mapHo s ⋙ sheafPointHomology K.as.as ≅
      torsorColumns ((coadjointComodule k H).coeff b)) :
    ∃ v : A.horizontalSections (coadjointComodule k H), A.IsNilpotentSection v ∧
      ∀ q : ReductionPoint X, LanglandsStatement.IsChartPoint q →
        (evalPoint (pointRestriction A q).point).toLinearMap.rTensor _ (horizontalVector A v) =
          ∑ l, (sectionColumn g K (e q) (valueColumns θ τ q)
            (vectorSection hm _ j i u)).1 l ⊗ₜ b l := by
  obtain ⟨v, hv, hn⟩ := exists_natural_sectionColumn hF e θ τ (vectorSection hm _ j i u)
  obtain ⟨σ, hσ⟩ := exists_horizontalSection A b v hn
  refine ⟨σ, isNilpotentSection_of_columns hA hn hσ x' fun o => ?_, fun q hq => ?_⟩
  · have h := hG.isNilpotentCoadjoint_column hψ hs hz d
      (T := (connectionTorsors k H X).obj (A, chartPoint k x')) o (e _)
      (θ.hom.app (chartPoint k x')) ht hu j b i τ
    refine (congrArg IsNilpotentCoadjoint (Finset.sum_congr rfl fun l _ => ?_)).mp h
    exact congrArg (fun w : columnSections ((coadjointComodule k H).coeff b) _ =>
      o (w.1 l) ⊗ₜ[k] (b l : Module.Dual k (PointDerivation k H))) (hv (chartPoint k x')).symm
  · exact (hσ q hq).trans (Finset.sum_congr rfl fun l _ => congrArg (fun w => w.1 l ⊗ₜ b l) (hv q))

set_option maxHeartbeats 400000 in
-- the columns at the values of the family are compared by unfolding the points of its base
include hψ hs in
/-- **Sections of the coadjoint sheaf of a family of local systems** over a point that act
nilpotently at one point of the curve are nilpotent horizontal sections. -/
theorem IsRealisation.exists_isNilpotentSection {S : Prestack k} {f : S ⟶ localSystems X BG}
    {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    (hP : IsTensorPoints A.toBunPoint.algebra P)
    (θ : nerveToHo ⋙ mapHo (systemPoints P f) ≅
      (Prod.sectR A _ ⋙ connectionTorsors k H X) ⋙ nerveToHo ⋙ mapHo s)
    {W : FDComod.{u, u} k H} {t : coadjointComodule k H ⊗ W ⟶ W}
    (ht : ∀ l : Module.Dual k (PointDerivation k H),
      IsNilpotent (FDComod.Hom.toLinearMap t ∘ₗ TensorProduct.mk k _ W l : Module.End k W) →
        IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] l))
    {u : 𝟙_ (ColoursQCoh hm (prod S (schemeDeRham X))) ⟶
      (pullbackColourMap hm (prod.map f (𝟙 _) ≫ universalMap X BG)).obj
        (hG.sheaves.obj (coadjointComodule k H))} {x : point k ⟶ prod S (schemeDeRham X)}
    (hu : IsNilpotent (End.of ((pullbackColourMap hm x).map (sectionMap
      (W := hG.sheaves ⋙ pullbackColourMap hm (prod.map f (𝟙 _) ≫ universalMap X BG)) u t))))
    (j : (toColours hm (prod S (schemeDeRham X))).obj (unitObject _) ≅ 𝟙_ _) {n : ℕ}
    (b : Module.Basis (Fin n) k (coadjointComodule k H))
    {K : StableHomotopy (isStableCategory_qcoh BG)}
    (i : (toColours hm BG).obj K ≅ hG.sheaves.obj (coadjointComodule k H))
    (τ : nerveToHo ⋙ mapHo s ⋙ sheafPointHomology K.as.as ≅
      torsorColumns ((coadjointComodule k H).coeff b)) :
    ∃ v : A.horizontalSections (coadjointComodule k H), A.IsNilpotentSection v ∧
      ∀ q : ReductionPoint X, LanglandsStatement.IsChartPoint q →
        (evalPoint (pointRestriction A q).point).toLinearMap.rTensor _ (horizontalVector A v) =
          ∑ l, (sectionColumn (prod.map f (𝟙 _) ≫ universalMap X BG) K rfl (valueColumns θ τ q)
            (vectorSection hm _ j i u)).1 l ⊗ₜ b l := by
  obtain ⟨x', z, hz, ⟨d⟩⟩ := exists_edge_tensorPoint hP hA x
  exact hG.exists_isNilpotentSection_of_edge hψ hs hA rfl (fun _ => rfl) θ ht hu hz d j b i τ

end SatakeTheory.MainEquivalence

end
