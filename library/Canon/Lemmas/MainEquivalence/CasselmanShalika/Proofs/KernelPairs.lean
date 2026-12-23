import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.InitialPoint
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeConvolution
import Canon.Lemmas.MainEquivalence.Kernels.FramedProducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearKernels

/-!
# Satake kernels at pairs of loops

The crystals of the Satake category on pairs of points of the affine Grassmannian do not see
translations of both points. So their values at pairs of loops over an algebra depend only on the
pairs up to arcs and a common translation.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_pointsTo_natTrans`: the points under a point of a prestack.
* `SatakeTheory.MainEquivalence.nonempty_satakeKernel_iso`: values at pairs of loops.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral HopfAlgebra
  SatakeTheory.OneLabel LanglandsStatement
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

/-- The points under a point of a prestack, after a map of prestacks, depend only on the image of
the point. -/
theorem nonempty_pointsTo_natTrans {k : Type u} [CommRing k] {Z T : ClassicalPrestack k}
    (q : Z.toBasedCategory ⥤ᵇ T.toBasedCategory) {a b : Z.obj} {f : Z.p.obj a ⟶ Z.p.obj b}
    {m : q.obj a ⟶ q.obj b} (hm : T.p.IsHomLift f m) :
    Nonempty ((ofFunctorMap (coyoneda.map f.op)).comp ((pointsTo a).comp q) ⟶
      (pointsTo b).comp q) := by
  let e : (coyoneda.obj (op (Z.p.obj b))).Elements := ⟨_, 𝟙 _⟩
  let e' : (coyoneda.obj (op (Z.p.obj a))).Elements := ⟨_, f ≫ 𝟙 _⟩
  have ha : Z.p.IsHomLift (f ≫ 𝟙 _) (pointLiftHom a e') :=
    (Z.exists_lift a e'.2).choose_spec.choose_spec
  have hb : Z.p.IsHomLift (𝟙 (Z.p.obj b)) (pointLiftHom b e) :=
    (Z.exists_lift b e.2).choose_spec.choose_spec
  have ha' : T.p.IsHomLift (f ≫ 𝟙 _) (q.map (pointLiftHom a e')) := (q.isHomLift_iff _ _).2 ha
  have hb' : T.p.IsHomLift (𝟙 (Z.p.obj b)) (q.map (pointLiftHom b e)) := (q.isHomLift_iff _ _).2 hb
  have := T.isStronglyCocartesian_of_isHomLift (f ≫ 𝟙 _) (q.map (pointLiftHom a e'))
  have : T.p.IsHomLift (f ≫ 𝟙 _) (m ≫ q.map (pointLiftHom b e)) := inferInstance
  let α := Functor.IsCocartesian.map T.p (f ≫ 𝟙 _) (q.map (pointLiftHom a e'))
    (m ≫ q.map (pointLiftHom b e))
  have hα : T.p.IsHomLift (𝟙 (Z.p.obj b)) α :=
    Functor.IsCocartesian.map_isHomLift T.p (f ≫ 𝟙 _) _ _
  let F := (ofFunctorMap (coyoneda.map f.op)).comp ((pointsTo a).comp q)
  let α' : F.obj e ⟶ ((pointsTo b).comp q).obj e := α
  have : T.p.IsHomLift (𝟙 ((ofFunctor (coyoneda.obj (op (Z.p.obj b)))).p.obj e)) α' := hα
  exact ClassicalPrestack.nonempty_natTrans_of_isInitial
    (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op (Z.p.obj b)))) F _ α'

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP) (V : ρ.SatakeCategory P)

/-- **Satake kernels at pairs of loops** depend only on the pairs up to arcs and a common
translation. -/
theorem nonempty_satakeKernel_iso {A A' : CommAlgCat.{u} k} (f : A ⟶ A')
    {l : Fin 2 → LoopGroup k H A} {l' : Fin 2 → LoopGroup k H A'} (v : LoopGroup k H A')
    (h : ∀ i, (l' i)⁻¹ * v * pointsMap k H (mapCoeffAlgHom f.hom) (l i) ∈
      (ArcGroup.toLoopGroup k H A').range) :
    Nonempty ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map f.op)))).obj
        ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2) ⟨A, l⟩))).obj
          (satakeKernel L V)) ≅
      (colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2) ⟨A', l'⟩))).obj
        (satakeKernel L V)) := by
  let a : (framedChains k H 2).obj := (⟨A, l⟩ : FramedChain k H 2)
  let b : (framedChains k H 2).obj := (⟨A', l'⟩ : FramedChain k H 2)
  let m : (pointsToLoops k H 2).obj a ⟶ (pointsToLoops k H 2).obj b :=
    (⟨DiscChange.ofUnit f 1, v, fun i => by
      have h := h i
      rw [← DiscChange.loops_ofUnit_one] at h
      exact h⟩ : LoopChain.Hom (⟨A, l⟩ : LoopChain k H (Fin 2)) ⟨A', l'⟩)
  have hm : (loopPrestack k H (Fin 2)).p.IsHomLift f m :=
    IsHomLift.map (loopPrestack k H (Fin 2)).p m
  obtain ⟨t⟩ := nonempty_pointsTo_natTrans (pointsToLoops k H 2) (a := a) (b := b) hm
  obtain ⟨i⟩ := nonempty_colourPullback_iso t
  have i := i.app ((toSheafColours _).obj ((satakeCrystal L).obj V))
  rw [colourPullback_deRhamMap_comp_obj, colourPullback_deRhamMap_comp_obj,
    colourPullback_deRhamMap_comp_obj] at i
  rw [satakeKernel, lastPair_eq_pointsToLoops]
  exact ⟨i⟩

end SatakeTheory.MainEquivalence
