import Canon.Lemmas.InfinityCat.CoCartesianSectionsCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SystemAtPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TensorCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TensorPointValues
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FirstPower

/-!
# The local system of a connection torsor

A connection torsor on a curve over an algebra `R` is a family of local systems over the affine
prestack of `R`.  If the torsor is trivial at a point, the family can be chosen constant there.

## Main results

* `SatakeTheory.CoarseFunctor.exists_localSystemAt`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack
open LanglandsStatement LanglandsSpectral SatakeTheory.Tori
open ClassicalLanglands (LocalSystemPoint)
open LanglandsTheory.CrystalPoint (finiteTypePoints)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {S : Prestack k}

/-- **The local system of a connection torsor** over an affine prestack `S`, with a given
restriction `o` to the point `x`.  Its values at the tensor products with the classical points are
the torsors of `A`, and at `x` the identification is given by the edge `m`. -/
theorem exists_localSystemAt [IsAlgClosed k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}
    (hB : IsDerivedStack BG.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (Limits.pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints BG : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left s)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {w : S.points _⦋0⦌}
    (hw : IsStronglyInitial w) (hw' : S.proj.app (op ⦋0⦌) w =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A.toBunPoint.algebra))
    {κ : Type u} [Unique κ] {x : point k ⟶ tuplesDeRham X κ} {o : point k ⟶ spreadPrestack X BG κ}
    (ho : o ≫ spreadProj X BG κ = x) {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
    (hz : IsStronglyInitial z) {q : ReductionPoint X}
    (hq : (dgPointsMap (x ≫ entryPoint X default)).app (op ⦋0⦌) z =
      (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q))
    (m : Edge ((dgPointsMap (o ≫ entryValue X BG default)).app (op ⦋0⦌) z)
      (s.app (op ⦋0⦌) (nerveEquiv.symm ((connectionTorsors k H X).obj (A, q))))) :
    ∃ (f : S ⟶ localSystems X BG)
      (P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1}))
      (θ : nerveToHo ⋙ mapHo (P ≫ dgPointsMap (prod.map f (𝟙 _) ≫ universalMap X BG)) ≅
        (Prod.sectR A _ ⋙ connectionTorsors k H X) ⋙ nerveToHo ⋙ mapHo s)
      (v : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌)
      (d : Edge z ((dgPointsMap (prod.snd S (point k))).app (op ⦋0⦌) v))
      (e : (dgPointsMap (o ≫ entryValue X BG default)).app _
        ((dgPointsMap (prod.snd S (point k))).app (op ⦋0⦌) v) =
        (P ≫ dgPointsMap (prod.map f (𝟙 _) ≫ universalMap X BG)).app (op ⦋0⦌) (nerveEquiv.symm q)),
      f ≫ atPoint _ x ≫ restrictToTuple X BG κ = toPoint S ≫ o ∧
      IsTensorPoints A.toBunPoint.algebra P ∧
      IsChartPoint A.toBunPoint.algebra P q (x ≫ entryPoint X default) z v ∧
      (∀ j, ∃ h, (mapHo (dgPoints.algebra BG)).map (θ.hom.app j) = eqToHom h) ∧
      HomotopyCategory.homMk
          ((d.map (dgPointsMap (o ≫ entryValue X BG default))).ofEq rfl e).toTruncated ≫
        θ.hom.app q = HomotopyCategory.homMk m.toTruncated := by
  obtain ⟨P, hP, f₀, h⟩ := exists_tensorPoints hψ hs A hw hw'
  obtain ⟨v, hv⟩ := hP.exists_isChartPoint hz hq
  have hi : prod.fst S (point k) ≫ atPoint S (x ≫ entryPoint X default) =
      prod.map (𝟙 S) (x ≫ entryPoint X default) := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, atPoint, prod.lift_fst, prod.map_fst]
    · rw [Category.assoc, atPoint, prod.lift_snd, prod.map_snd, ← Category.assoc, comp_toPoint,
        ← comp_toPoint (prod.snd S (point k))]
      exact congrArg (· ≫ x ≫ entryPoint X default) (Category.comp_id (prod.snd S (point k)))
  have := isIso_prodFst_point S
  have : IsIso (dgPointsMap (prod.fst S (point k))) := ⟨dgPointsMap (inv (prod.fst S (point k))), by
    rw [← dgPointsMap_comp, IsIso.hom_inv_id, dgPointsMap_id], by
    rw [← dgPointsMap_comp, IsIso.inv_hom_id, dgPointsMap_id]⟩
  have hv' : IsStronglyInitial ((dgPointsMap (prod.fst S (point k))).app (op ⦋0⦌) v) :=
    (isStronglyInitial_app_iff_of_isIso _ v).2 hv.isStronglyInitial
  have eQ := comp_nerveToHo_map (Prod.sectR A _ ⋙ connectionTorsors k H X) s
  have em : s.app (op ⦋0⦌) (nerveEquiv.symm ((connectionTorsors k H X).obj (A, q))) =
      (nerveMap (Prod.sectR A _ ⋙ connectionTorsors k H X) ≫ s).app (op ⦋0⦌)
        (nerveEquiv.symm q) := congrArg (s.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have ev : (dgPointsMap (toPoint S)).app (op ⦋0⦌)
        ((dgPointsMap (prod.fst S (point k))).app (op ⦋0⦌) v) =
      (dgPointsMap (prod.snd S (point k))).app (op ⦋0⦌) v :=
    (congrArg (fun f : (dgPoints (prod S (point k)) : SSet.{u + 1}) ⟶
      (dgPoints (point k) : SSet.{u + 1}) => f.app (op ⦋0⦌) v)
      (dgPointsMap_comp (prod.fst S (point k)) (toPoint S))).symm.trans
        (congrArg (fun f => (dgPointsMap f).app (op ⦋0⦌) v)
          ((comp_toPoint (prod.fst S (point k))).trans
            ((comp_toPoint (prod.snd S (point k))).symm.trans (Category.comp_id _))))
  have hP' : P.app (op ⦋0⦌) (nerveEquiv.symm q) =
      (dgPointsMap (atPoint S (x ≫ entryPoint X default))).app _
        ((dgPointsMap (prod.fst S (point k))).app (op ⦋0⦌) v) := by
    rw [← hv.map_eq, ← hi, dgPointsMap_comp]
    rfl
  obtain ⟨f, θ, d, e, hf, hθ, hm⟩ := exists_systemAt hB ho h hv' hP' (m.ofEq rfl em)
  obtain ⟨r, hr⟩ : ∃ r : nerveToHo ⋙
      mapHo (nerveMap (Prod.sectR A _ ⋙ connectionTorsors k H X) ≫ s) ≅
        (Prod.sectR A _ ⋙ connectionTorsors k H X) ⋙ nerveToHo ⋙ mapHo s,
          ∀ j, ∃ h, r.hom.app j = eqToHom h := by
    rw [eQ]
    exact ⟨Iso.refl _, fun j => ⟨rfl, rfl⟩⟩
  refine ⟨f, P, θ ≪≫ r, v, d.ofEq rfl ev, ?_, hf, hP, hv, fun j => ?_, ?_⟩
  · exact (congrArg (fun z => (dgPointsMap (o ≫ entryValue X BG default)).app (op ⦋0⦌) z)
      ev).symm.trans e
  · obtain ⟨h, hj⟩ := hθ j
    obtain ⟨h', hj'⟩ := hr j
    exact ⟨h.trans (congrArg _ h'), ((mapHo (dgPoints.algebra BG)).map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) hj ((congrArg _ hj').trans (eqToHom_map _ _))).trans (eqToHom_trans _ _))⟩
  · obtain ⟨h', hj'⟩ := hr q
    have hm' := homMk_ofEq m rfl em rfl (congrArg HomotopyCategory.mk em)
    rw [eqToHom_refl, Category.id_comp, ← hm] at hm'
    refine (Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·) hm'.symm hj').trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
      (Category.comp_id _))

end SatakeTheory.CoarseFunctor

end
