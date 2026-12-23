import Canon.Lemmas.MainEquivalence.Covectors.Proofs.GerbeCharts
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.TupleCharts
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ChartCovectors
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.Lemmas.MainEquivalence.Uniformisation.CovectorValues
import Canon.Lemmas.MainEquivalence.Uniformisation.PointsUnder
import Canon.MainEquivalence.ChangedBundle

/-!
# Covectors along the motion of a point

Points of a curve move to first order along a coordinate, with the bundle constant.  On a chart of
the bundles with a square root and a point of the curve, the values of a covector on this motion are
read off from its coordinates.

## Main results

* `SatakeTheory.MainEquivalence.exists_pointMotion`: the value on the motion of the point.
* `SatakeTheory.MainEquivalence.exists_covector_motion`: covectors of a crystal that come from a
  chart.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands LanglandsTheory LanglandsSpectral
  SatakeTheory.CoarseFunctor Opposite
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.PuncturedDiscData (testHom_comp)
open SatakeTheory.SmoothCrystalsLight (openPoint)

namespace SatakeTheory.MainEquivalence

attribute [local instance] sectionsAlgebra

section Motion

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}
  {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) {H : Type u} [CommRing H]
  [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}

include hs in
/-- Coordinates have a derivation along each point. -/
theorem exists_tangentVector_coordinate {K : Type u} [CommRing K] [Algebra k K]
    (q : Γ(X.left, V) →ₐ[k] K) : ∃ D : tangentVectors q, D.1 s = 1 := by
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin 1) Γ(X.left, V) (KaehlerDifferential k Γ(X.left, V)),
    b 0 = KaehlerDifferential.D k Γ(X.left, V) s := hs
  let d : Derivation k Γ(X.left, V) Γ(X.left, V) :=
    (b.coord 0).compDer (KaehlerDifferential.D k Γ(X.left, V))
  refine ⟨⟨q.toLinearMap ∘ₗ (d : Γ(X.left, V) →ₗ[k] Γ(X.left, V)), fun a a' => ?_⟩, ?_⟩
  · simp
  · change q (b.repr (KaehlerDifferential.D k Γ(X.left, V) s) 0) = 1
    rw [← hb, b.repr_self, Finsupp.single_eq_same, map_one]

/-- The image of the point under an algebra. -/
theorem testHom_comp_pointUnder {B R S : CommAlgCat.{u} k} (ν : testScheme B ⟶ X) (φ : B ⟶ R)
    (ψ : R ⟶ S) : testHom ψ ≫ pointUnder ν (Under.mk φ) = testHom (φ ≫ ψ) ≫ ν :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ν) (testHom_comp φ ψ).symm)

variable {P Q : SquareRootPoint L} {η : .of k Γ(X.left, V) ⟶ P.point.algebra}
  {x : testScheme Q.point.algebra ⟶ X}
  (hP : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).HasInfinitesimalLifting
    (rootWithPoint P (pointUnder (openPoint hV) (Under.mk η))))
  (Φ : Covector (rootWithPoint Q x)) (ξ : Covector (X := bunStack X (hopfGroup k H)) Q.point)
  {c : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj (rootWithPoint Q x)}
  (u : rootWithPoint P (pointUnder (openPoint hV) (Under.mk η)) ⟶ rootWithPoint Q x)
  (h : ∀ D : tangentVectors
      (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.map u).hom,
    Φ.toFun u D + c * D.1 (η.hom s) = ξ.toFun u.fst.point D)

include hs hP h in
/-- **The motion of the point** along a coordinate, with the bundle constant: a covector that is the
pullback of one at the bundle less `c ds` has the value `-c` on it. -/
theorem exists_pointMotion : ∃ (z : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj)
    (g : z ⟶ rootWithPoint Q x)
    (D : tangentVectors (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.map g).hom)
    (w : SquareRootPoint L) (n : w ⟶ z.fst),
      D.1 ∘ₗ ((squareRootGerbe L).p.map n).hom.toLinearMap = 0 ∧ Φ.toFun g D = -c := by
  let W := (squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))
  let K := Q.point.algebra
  have hu : u.fst.point.map = u.snd.1 :=
    (Category.comp_id _).symm.trans (u.w.trans (Category.id_comp _))
  have hx : testHom u.fst.point.map ≫ pointUnder (openPoint hV) (Under.mk η) = x :=
    (congrArg (testHom · ≫ _) hu).trans (congrFun u.snd.2 ⟨0⟩)
  obtain ⟨Q₁, n, hn⟩ := (squareRootGerbe L).exists_lift Q (toDualNumbers K)
  have hB : Q₁.point.algebra = dualNumbers K :=
    @IsHomLift.codomain_eq _ _ _ _ (squareRootGerbe L).p _ _ _ _ (toDualNumbers K) n hn
  obtain ⟨⟨B, T₁⟩, M, hM, sq, hsq⟩ := Q₁
  obtain rfl : B = dualNumbers K := hB
  let Q₁ : SquareRootPoint L := ⟨⟨dualNumbers K, T₁⟩, M, hM, sq, hsq⟩
  have hn' : (squareRootGerbe L).p.map n = toDualNumbers K :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (squareRootGerbe L).p Q Q₁ (toDualNumbers K) n hn).symm
  obtain ⟨q, hq, hnq⟩ := (squareRootGerbe L).exists_factor n (𝟙 Q) (ofDualNumbers K) (by
    rw [hn']
    exact (squareRootGerbe L).p.map_id Q)
  obtain ⟨D, hD⟩ := exists_tangentVector_coordinate hs (η ≫ u.fst.point.map).hom
  let η₁ : CommAlgCat.of k Γ(X.left, V) ⟶ dualNumbers K :=
    CommAlgCat.ofHom (expansionAlong (η ≫ u.fst.point.map).hom D)
  have hη₁ : η₁ ≫ ofDualNumbers K = η ≫ u.fst.point.map :=
    CommAlgCat.hom_ext (AlgHom.ext fun a => fst_expansionAlong _ D a)
  let z := rootWithPoint Q₁ (pointUnder (openPoint hV) (Under.mk η₁))
  have hf : testHom (ofDualNumbers K) ≫ pointUnder (openPoint hV) (Under.mk η₁) = x :=
    (testHom_comp_pointUnder _ _ _).trans ((congrArg (testHom · ≫ openPoint hV) hη₁).trans
      ((testHom_comp_pointUnder _ _ _).symm.trans hx))
  let f : z.snd ⟶ (rootWithPoint Q x).snd := CategoryOfElements.homMk _ _ (ofDualNumbers K)
    (funext fun _ => hf)
  obtain ⟨g, rfl, -⟩ := exists_prod_hom_of_isHomLift (P := z) (Q := rootWithPoint Q x)
    (ofDualNumbers K) q f (hq ▸ IsHomLift.map (squareRootGerbe L).p q)
    (IsHomLift.map (pointsStack X (Labels.{u} 0)).p f)
  have hg' : W.p.map g = ofDualNumbers K := hq
  let E : tangentVectors (W.p.map g).hom := ⟨(dualVector K).1, by
    rw [hg']
    exact (dualVector K).2⟩
  obtain ⟨v, hv⟩ := hP g (by
    rw [hg']
    exact fun a => ⟨.inl a, rfl⟩) (by
    rw [hg']
    exact (isSplitThickening_fstHom k K K).mul_eq_zero) u
  refine ⟨z, g, E, Q, n, ?_, ?_⟩
  · exact LinearMap.ext fun a => (congrArg (fun φ : K ⟶ dualNumbers K =>
      (φ.hom a : DualNumber K).snd) hn').trans (TrivSqZeroExt.snd_inl _ _)
  have hv' : v.fst.point.map = v.snd.1 :=
    (Category.comp_id _).symm.trans (v.w.trans (Category.id_comp _))
  have hη₂ : η ≫ v.fst.point.map = η₁ := by
    have h₁ : testHom v.fst.point.map ≫ pointUnder (openPoint hV) (Under.mk η) =
        pointUnder (openPoint hV) (Under.mk η₁) :=
      (congrArg (testHom · ≫ _) hv').trans (congrFun v.snd.2 ⟨0⟩)
    have := (algSpec.fullyFaithful (R := CommRingCat.of k)).faithful
    exact Quiver.Hom.op_inj ((algSpec (CommRingCat.of k)).map_injective
      ((cancel_mono (openPoint hV)).1 ((testHom_comp_pointUnder _ _ _).symm.trans h₁)))
  let E' : tangentVectors (W.p.map u).hom := ⟨E.1 ∘ₗ (W.p.map v).hom.toLinearMap,
    DerivedGeometry.comp_mem_tangentVectors _ E.2 fun a => by
      rw [← hv, Functor.map_comp]
      rfl⟩
  have e₁ : Φ.toFun u E' = Φ.toFun g E := Φ.toFun_eq hv fun a => rfl
  have e₂ : E'.1 (η.hom s) = 1 :=
    (congrArg (fun φ : CommAlgCat.of k Γ(X.left, V) ⟶ dualNumbers K =>
      (φ.hom s : DualNumber K).snd) hη₂).trans ((snd_expansionAlong _ D s).trans hD)
  have e₃ : ξ.toFun u.fst.point E' = 0 := by
    have a₁ : v.fst.point ≫ g.fst.point = u.fst.point :=
      congrArg (fun w => SquareRootPoint.Hom.point (FiberProductPoint.Hom.fst w)) hv
    have a₂ : ξ.toFun (n ≫ g.fst).point 0 = ξ.toFun g.fst.point E := by
      refine ξ.toFun_eq (m := n.point) rfl fun a => ?_
      exact ((congrArg (fun φ : K ⟶ dualNumbers K =>
        (φ.hom a : DualNumber K).snd) hn').trans (TrivSqZeroExt.snd_inl _ _)).symm
    exact (ξ.toFun_eq a₁ (D' := E) fun a => rfl).trans (a₂.symm.trans (map_zero _))
  have e₄ := h E'
  rw [e₁, e₂, mul_one] at e₄
  exact eq_neg_of_add_eq_zero_left (e₄.trans e₃)

end Motion

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} {U : X.left.Opens} {s : Γ(X.left, U)}
  (hU : IsAffineOpen U) (hs : IsCoordinate X.hom s)
  {P Q : SquareRootPoint L} [IsDomain Q.point.algebra] (hK : IsField Q.point.algebra) {m : P ⟶ Q}
  {η : .of k Γ(X.left, U) ⟶ P.point.algebra} {x : testScheme Q.point.algebra ⟶ X}
  (hm : testHom m.point.map ≫ pointUnder (openPoint hU) (Under.mk η) = x)
  [Algebra.Smooth k P.point.algebra]
  (hP : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).HasInfinitesimalLifting
    (rootWithPoint P (pointUnder (openPoint hU) (Under.mk η))))
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {G : StableHomotopy (isStableCategory_qcoh
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)} {β : A →ₐ[k] End G}
  {χ : A →ₐ[k] Q.point.algebra}
  {M : SchemeCrystals (testScheme P.point.algebra)} {β' : A →ₐ[k] End M}
  (hβ : IsMultipleBy (ObjectProperty.ι fun N => IsUnit (toSkeleton N))
    (fun r => (toSheafColours _).map (β' r)) (fun r => (toSheafColours _).map
      ((Joint.chartRestriction (rootWithPoint P (pointUnder (openPoint hU) (Under.mk η)))).map
        (β r))))
  {ξ : Covector (X := bunStack X (hopfGroup k H)) Q.point} {c : Q.point.algebra}
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme P.point.algebra))
    (testHom m.point.map)}
  {φ : tangentVectors m.point.map.hom → Q.point.algebra}
  (hφ : ∀ D, φ D + c * D.1 (η.hom s) = ξ.toFun m.point D)
  (hθ : ∀ D, θ.toFun (toPoint m.point.map) D = φ D)
  (h : IsSchemeCovector β' χ θ)

include hs hK hm hP hβ hφ hθ h

/-- **Covectors along the motion of the point.** Let a crystal on a chart be, up to a line, the
value of a crystal on the bundles with a root and a point of the curve. If it has the pullback of a
covector at the bundle less `c ds` as a covector, then the crystal has a covector that only vanishes
on the motion of the point if `c = 0`. -/
theorem exists_covector_motion :
    ∃ (z : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj)
      (_ : IsDomain (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj z))
      (χ' : A →ₐ[k] ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj z)
      (ζ : ClassicalPrestack.Covector z) (z' : _) (g : z' ⟶ z)
      (D' : tangentVectors
        (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.map g).hom)
      (w : (squareRootGerbe L).obj) (n : w ⟶ z'.fst),
      Joint.IsCharacteristic β χ' ζ ∧
        D'.1 ∘ₗ ((squareRootGerbe L).p.map n).hom.toLinearMap = 0 ∧ (ζ.toFun g D' = 0 → c = 0) := by
  let W := (squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))
  obtain ⟨u, rfl⟩ : ∃ u : rootWithPoint P (pointUnder (openPoint hU) (Under.mk η)) ⟶
      rootWithPoint Q x, u.fst = m := by
    let f : (rootWithPoint P (pointUnder (openPoint hU) (Under.mk η))).snd ⟶
      (rootWithPoint Q x).snd := CategoryOfElements.homMk _ _ m.point.map (funext fun _ => hm)
    obtain ⟨g, hg, -⟩ := exists_prod_hom_of_isHomLift
      (P := rootWithPoint P (pointUnder (openPoint hU) (Under.mk η))) (Q := rootWithPoint Q x)
      m.point.map m f (IsHomLift.map (squareRootGerbe L).p m)
      (IsHomLift.map (pointsStack X (Labels.{u} 0)).p f)
    exact ⟨g, hg⟩
  let _ : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  have hW : W.HasAffineDiagonal :=
    (hasAffineDiagonal_squareRootGerbe L).prod (hasAffineDiagonal_pointsStack X _)
  have : Algebra.Smooth k (W.p.obj (rootWithPoint P (pointUnder (openPoint hU) (Under.mk η)))) :=
    ‹Algebra.Smooth k P.point.algebra›
  have : IsDomain (W.p.obj (rootWithPoint Q x)) := ‹IsDomain Q.point.algebra›
  have key := exists_covector_of_isMultipleBy (W := W) (x := rootWithPoint Q x) hW hP hK (u := u)
    hβ (z := u.fst.point.map) rfl h
  obtain ⟨Φ, hΦ, hA⟩ := key
  have key := exists_pointMotion hU hs hP Φ ξ (c := c) u fun D => by
    let d : Q.point.algebra := D.1 (η.hom s)
    exact (congrArg (· + c * d) ((hA D D fun _ => rfl).trans (hθ D))).trans (hφ D)
  obtain ⟨z, g, D, w, n, hD, h'⟩ := key
  exact ⟨_, this, χ, Φ, z, g, D, w, n, hΦ, hD, fun h => neg_eq_zero.1 (h'.symm.trans h)⟩

end SatakeTheory.MainEquivalence

end
