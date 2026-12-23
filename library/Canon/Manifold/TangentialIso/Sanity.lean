/-
Tests for isomorphisms of manifolds with tangential structure.
-/
import Canon.Manifold.TangentialIso
import Canon.Lemmas.Bordism.FramedPointModels
import Canon.Geometry.Manifold.Bordism.Corners.DualObject.Sanity
import Canon.QT.Witnesses.AlgebraicTopology.TQFT.Extended.CobordismHypothesis
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Logic.Equiv.Bool

/-!
# Tests for `Manifold.XStructure.TangentialIso`

Examples.  The identity is an isomorphism.  For every automorphism `A` of the trivial summand
the structure `S ∘ (id ⊕ A)` is isomorphic to `S` over the identity diffeomorphism, with lift
`id ⊕ A`; so every structure is isomorphic to its dual, the structure after the reflection of one
trivial summand, every object of `Bord_n` is isomorphic to its dual object, and the `-` point is
isomorphic to the `+` point.

Example with a diffeomorphism other than the identity.  The swap of the two points is an
isomorphism from `+ ⊔ -` to `- ⊔ +`.

Example with a moving map.  Framed points over `0` and over `1` of the real line, tangential
structures for the trivial bundle over `ℝ`, are isomorphic through the homotopy whose map at
time `t` is constant with value `t`.

Properties.  The lift is a continuous map of the inflated tangent bundles over the
diffeomorphism.  The map to `Y` of the first structure is homotopic to the map of the second
composed with the diffeomorphism.  For framings there is one automorphism `a` such that at every
point the two framings, compared through `dΦ ⊕ a`, differ by a linear map of positive
determinant.

Non-example.  The two points `+ ⊔ +` are not isomorphic to the two points `+ ⊔ -`: the
automorphism `a` would have to keep the framing at one point and reverse it at the other.

Isomorphisms that fix the trivial summand.  The identity is one.  None leads from the `-` point to
the `+` point, although these points are isomorphic.

In dimension one.  The line with the stable framing `Tℝ ⊕ ℝ ≃ ℝ²` is isomorphic to its dual.
The framed line sent to one point of the two-point space is not isomorphic to the framed line
sent to the other point.  The line with the framing `Tℝ ≃ ℝ¹` has no isomorphism to itself over
the flip `x ↦ -x`, whose differential reverses the framing.

Example with a lift that is not `dΦ ⊕ a`.  After rescaling the framing of the two positive
points by `2` at one point only, the structure is isomorphic to the original one with lift the
identity at one point and twice the identity at the other: the lift is joined to the identity by
a path of lifts, it is not equal to it.
-/

namespace Manifold

namespace TangentialIsoSanity

open Set Function Manifold Bundle Matrix Module XStructure ComplementaryLemmas
open scoped ContDiff

section General

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)]
  [∀ y, Module ℝ (ζ y)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]
  [Bundle.IsRankVectorBundle n ζ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Example.  The isomorphism `S ∘ (id ⊕ A) → S` over the identity diffeomorphism, for an
automorphism `A` of the trivial summand: the lift is `id ⊕ A`, which is `dΦ ⊕ a` with `a = A`,
and the homotopies are constant. -/
noncomputable def ofPrecompTrivial (S : XStructure n ζ I M)
    (A : EuclideanSpace ℝ (Fin (n - finrank ℝ E)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n - finrank ℝ E))) :
    TangentialIso (S.precompTrivial A) S where
  diffeo := Diffeomorph.refl I M ∞
  lift _ := (LinearEquiv.refl ℝ _).prodCongr A.toLinearEquiv
  exists_lift_homotopy := by
    refine ⟨A, fun _ _ => (LinearEquiv.refl ℝ _).prodCongr A.toLinearEquiv, ?_, rfl, ?_⟩
    · exact (trivialMap (n := n) (I := I) (M := M) ↑A).continuous.comp continuous_snd
    · intro x v
      simp only [Diffeomorph.coe_refl, mfderiv_id]
      rfl
  homotopy _ := S.precompTrivial A
  homotopy_zero := rfl
  homotopy_one _ _ := rfl
  continuous_homotopy := (S.precompTrivial A).toFun.continuous.comp continuous_snd
  continuous_homotopy_total :=
    ((Pullback.continuous_lift (F := EuclideanSpace ℝ (Fin n)) (E := ζ)
      (S.precompTrivial A).toFun).comp (S.precompTrivial A).continuous_toFun_total).comp
        continuous_snd

/-- Example.  The identity isomorphism: identity diffeomorphism, identity lift, constant
homotopies. -/
noncomputable def refl (S : XStructure n ζ I M) : TangentialIso S S where
  diffeo := Diffeomorph.refl I M ∞
  lift _ := LinearEquiv.refl ℝ _
  exists_lift_homotopy := by
    refine ⟨ContinuousLinearEquiv.refl ℝ _, fun _ _ => LinearEquiv.refl ℝ _, continuous_snd,
      rfl, ?_⟩
    intro x v
    simp only [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  homotopy _ := S
  homotopy_zero := rfl
  homotopy_one _ _ := rfl
  continuous_homotopy := S.toFun.continuous.comp continuous_snd
  continuous_homotopy_total :=
    ((Pullback.continuous_lift (F := EuclideanSpace ℝ (Fin n)) (E := ζ) S.toFun).comp
      S.continuous_toFun_total).comp continuous_snd

/-- Example.  The identity isomorphism fixes the trivial summand. -/
theorem fixesTrivialSummand_refl (S : XStructure n ζ I M) : FixesTrivialSummand (refl S) := by
  refine ⟨fun _ _ => LinearEquiv.refl ℝ _, continuous_snd, rfl, fun x v => ?_⟩
  simp only [refl, Diffeomorph.coe_refl, mfderiv_id]
  rfl

/-- Example.  The dual structure, which is `S` after the reflection of one trivial summand, is
isomorphic to `S`: the reflection is an admissible automorphism `a`. -/
theorem nonempty_tangentialIso_dual (S : XStructure n ζ I M) (h : finrank ℝ E < n) :
    Nonempty
      (TangentialIso (S.precompTrivial (trivialReflection h).toContinuousLinearEquiv) S) :=
  ⟨ofPrecompTrivial S (trivialReflection h).toContinuousLinearEquiv⟩

/-- Property.  The lift of an isomorphism is a continuous map of the total spaces of the inflated
tangent bundles, over the diffeomorphism. -/
theorem continuous_lift {S' : XStructure n ζ I M'} {S : XStructure n ζ I M}
    (e : TangentialIso S' S) :
    Continuous fun p : TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
        ((TangentSpace I : M' → Type _) ×ᵇ
          Trivial M' (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))) =>
      (⟨e.diffeo p.proj, e.lift p.proj p.2⟩ :
        TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
          ((TangentSpace I : M → Type _) ×ᵇ
            Trivial M (EuclideanSpace ℝ (Fin (n - finrank ℝ E))))) := by
  obtain ⟨a, L, hL, hL0, -⟩ := e.exists_lift_homotopy
  rw [← hL0]
  exact hL.comp (Continuous.prodMk continuous_const continuous_id)

/-- Property.  The underlying maps to `Y`: that of `S'` is homotopic to that of `S` composed
with the diffeomorphism. -/
theorem toFun_homotopic {S' : XStructure n ζ I M'} {S : XStructure n ζ I M}
    (e : TangentialIso S' S) :
    S'.toFun.Homotopic (S.toFun.comp ⟨e.diffeo, e.diffeo.continuous⟩) :=
  ⟨{  toFun := fun q => (e.homotopy q.1).toFun q.2
      continuous_toFun := e.continuous_homotopy
      map_zero_left := fun x => by
        show (e.homotopy 0).toFun x = S'.toFun x
        rw [e.homotopy_zero]
      map_one_left := fun x => congrArg TotalSpace.proj (e.homotopy_one x 0) }⟩

end General

section Framed

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Property.  The sign obstruction for `n`-framings, the tangential structures for the trivial
bundle `ℝⁿ` over a point.  Along a deformation of the lift to `dΦ ⊕ a` the framing of `M` at `Φ x`,
read through `dΦ ⊕ a`, and the framing of `M'` at `x` differ by a linear map of positive
determinant. -/
theorem det_pos_of_lift_homotopy
    {S' : XStructure n (Trivial Unit (EuclideanSpace ℝ (Fin n))) I M'}
    {S : XStructure n (Trivial Unit (EuclideanSpace ℝ (Fin n))) I M} (e : TangentialIso S' S)
    {a : EuclideanSpace ℝ (Fin (n - finrank ℝ E)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - finrank ℝ E))}
    {L : unitInterval → ∀ x, (TangentSpace I x × EuclideanSpace ℝ (Fin (n - finrank ℝ E))) ≃ₗ[ℝ]
      (TangentSpace I (e.diffeo x) × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))}
    (hL : Continuous fun q : unitInterval × TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
        ((TangentSpace I : M' → Type _) ×ᵇ
          Trivial M' (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))) =>
      (⟨e.diffeo q.2.proj, L q.1 q.2.proj q.2.2⟩ :
        TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
          ((TangentSpace I : M → Type _) ×ᵇ
            Trivial M (EuclideanSpace ℝ (Fin (n - finrank ℝ E))))))
    (hL0 : L 0 = e.lift) (hL1 : ∀ x v, L 1 x v = (mfderiv I I e.diffeo x v.1, a v.2)) (x : M') :
    0 < LinearMap.det
      (((S'.fiberEquiv x).symm.toLinearMap ∘ₗ (S.fiberEquiv (e.diffeo x)).toLinearMap) ∘ₗ
        ((mfderiv I I e.diffeo x).toLinearMap.prodMap a)) := by
  have : T2Space (TangentSpace I (e.diffeo x)) := inferInstanceAs (T2Space E)
  have : FiniteDimensional ℝ
      (TangentSpace I (e.diffeo x) × EuclideanSpace ℝ (Fin (n - finrank ℝ E))) :=
    (S.fiberEquiv (e.diffeo x)).symm.finiteDimensional
  have hx : ∀ v : TangentSpace I x × EuclideanSpace ℝ (Fin (n - finrank ℝ E)),
      Continuous fun t : unitInterval =>
        (t, (⟨x, v⟩ : TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
          ((TangentSpace I : M' → Type _) ×ᵇ
            Trivial M' (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))))) :=
    fun v => Continuous.prodMk continuous_id continuous_const
  -- the homotopy of structures at `x`
  have h1 := LinearEquiv.det_symm_comp_pos
    (fun t => ((e.homotopy t).fiberEquiv x : _ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))) fun v =>
      ((Trivial.isInducing_toProd Unit (EuclideanSpace ℝ (Fin n))).continuous.comp
        (e.continuous_homotopy_total.comp (hx v))).snd
  -- the homotopy of lifts at `x`
  have h2 := LinearEquiv.det_symm_comp_pos (fun t => L t x) fun v =>
    (FiberBundle.totalSpaceMk_isInducing (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
      ((TangentSpace I : M → Type _) ×ᵇ Trivial M (EuclideanSpace ℝ (Fin (n - finrank ℝ E))))
      (e.diffeo x)).continuous_iff.2 (hL.comp (hx v))
  have hz : ((e.homotopy 0).fiberEquiv x : _ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      S'.fiberEquiv x := by
    rw [e.homotopy_zero]
  have hone : ∀ v, ((e.homotopy 1).fiberEquiv x v : EuclideanSpace ℝ (Fin n)) =
      S.fiberEquiv (e.diffeo x) (e.lift x v) := fun v =>
    congrArg (fun p : TotalSpace (EuclideanSpace ℝ (Fin n))
      (Trivial Unit (EuclideanSpace ℝ (Fin n))) => (p.2 : EuclideanSpace ℝ (Fin n)))
      (e.homotopy_one x v)
  have key : ((S'.fiberEquiv x).symm.toLinearMap ∘ₗ (S.fiberEquiv (e.diffeo x)).toLinearMap) ∘ₗ
      ((mfderiv I I e.diffeo x).toLinearMap.prodMap a) =
      (((e.homotopy 0).fiberEquiv x).symm.toLinearMap ∘ₗ
        ((e.homotopy 1).fiberEquiv x).toLinearMap) ∘ₗ
        ((L 0 x).symm.toLinearMap ∘ₗ (L 1 x).toLinearMap) := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hz, hone, hL0, hL1,
      LinearEquiv.apply_symm_apply]
    rfl
  rw [key, LinearMap.det_comp]
  exact mul_pos h1 h2

/-- Property.  An isomorphism of `n`-framed manifolds comes with one automorphism `a` of the trivial
summand such that, at every point `x`, the framing of `M` at `Φ x` read through `dΦ ⊕ a` and the
framing of `M'` at `x` differ by a linear map of positive determinant. -/
theorem exists_det_pos {S' : XStructure n (Trivial Unit (EuclideanSpace ℝ (Fin n))) I M'}
    {S : XStructure n (Trivial Unit (EuclideanSpace ℝ (Fin n))) I M} (e : TangentialIso S' S) :
    ∃ a : EuclideanSpace ℝ (Fin (n - finrank ℝ E)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin (n - finrank ℝ E)),
      ∀ x, 0 < LinearMap.det
        (((S'.fiberEquiv x).symm.toLinearMap ∘ₗ (S.fiberEquiv (e.diffeo x)).toLinearMap) ∘ₗ
          ((mfderiv I I e.diffeo x).prodMap (a : _ →L[ℝ] _)).toLinearMap) := by
  obtain ⟨a, L, hL, hL0, hL1⟩ := e.exists_lift_homotopy
  exact ⟨a, det_pos_of_lift_homotopy e (a := a.toLinearEquiv.toLinearMap) hL hL0 hL1⟩

end Framed

section Points

open Bordism Bordism.OrthoFramedPoints

/-- Example.  Every object of `Bord_n`, `0 < n`, is isomorphic to its dual object. -/
theorem nonempty_tangentialIso_bordObject_dual {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)] [∀ y, Module ℝ (ζ y)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)] [Bundle.IsRankVectorBundle n ζ]
    (P : BordObject n ζ) (hn : 0 < n) :
    Nonempty (TangentialIso (P.dualObject hn).tangential P.tangential) :=
  ⟨ofPrecompTrivial P.tangential _⟩

/-- Example.  In `Bord_{ℓ+1}` the `-` point is isomorphic to the `+` point: the reflection of the
last trivial summand carries one framing to the other. -/
theorem nonempty_tangentialIso_negPoint_standardPos (ℓ : ℕ) :
    Nonempty (TangentialIso
      (framing (⟨Unit, fun _ => reflectLastFrame ℓ⟩ : OrthoFramedPoints (Fin (ℓ + 1))))
      (standardPos ℓ).framing) := by
  have h := nonempty_tangentialIso_bordObject_dual
    (⟨(standardPos ℓ).PointSpace, (standardPos ℓ).framing⟩ :
      BordObject.{0} (ℓ + 1) (Trivial Unit (EuclideanSpace ℝ (Fin (ℓ + 1))))) ℓ.succ_pos
  rw [Bordism.DualObjectSanity.dualObject_standardPos] at h
  exact h

/-- Example.  Framed points over `0` and over `1` of the real line are isomorphic: the identity
of the points with the identity lift, and the homotopy of structures whose map to the real line
at time `t` is constant with value `t`.  Here the maps to the base move along the homotopy. -/
theorem nonempty_tangentialIso_framingOver {ℓ : ℕ} (P : OrthoFramedPoints (Fin ℓ)) :
    Nonempty (TangentialIso (P.framingOver 0) (P.framingOver 1)) :=
  ⟨{  diffeo := Diffeomorph.refl (modelWithCornersEuclideanQuadrant 0) P.PointSpace ∞
      lift := fun _ => LinearEquiv.refl ℝ _
      exists_lift_homotopy :=
        ⟨ContinuousLinearEquiv.refl ℝ _, fun _ _ => LinearEquiv.refl ℝ _, continuous_snd, rfl,
          fun _ _ => Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _) rfl⟩
      homotopy := fun t => P.framingOver t
      homotopy_zero := rfl
      homotopy_one := fun _ _ => rfl
      continuous_homotopy := continuous_subtype_val.comp continuous_fst
      continuous_homotopy_total :=
        (Trivial.isInducing_toProd ℝ (EuclideanSpace ℝ (Fin ℓ))).continuous_iff.2
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (P.continuous_framing_fiberEquiv.comp continuous_snd)) }⟩

/-- Example.  The `+` point of `Bord_1` over `0` is isomorphic to the `+` point over `1`. -/
theorem nonempty_tangentialIso_standardPos_framingOver :
    Nonempty (TangentialIso ((standardPos 0).framingOver 0) ((standardPos 0).framingOver 1)) :=
  nonempty_tangentialIso_framingOver _

/-- Example with a diffeomorphism other than the identity.  The swap of the two points is an
isomorphism from `+ ⊔ -` to `- ⊔ +`, with the identity lift and constant homotopies: it carries
the point of each sign to the point of the same sign. -/
theorem exists_tangentialIso_plusMinus_minusPlus :
    ∃ e : TangentialIso plusMinus.framing minusPlus.framing, ∀ x : Bool, e.diffeo x = !x := by
  let Φ : Diffeomorph (modelWithCornersEuclideanQuadrant 0) (modelWithCornersEuclideanQuadrant 0)
      plusMinus.PointSpace minusPlus.PointSpace ∞ :=
    { toEquiv := Equiv.boolNot
      contMDiff_toFun := contMDiff_of_discreteTopology
      contMDiff_invFun := contMDiff_of_discreteTopology }
  have hD' := FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin 0))
    (TangentSpace (modelWithCornersEuclideanQuadrant 0) : plusMinus.PointSpace → Type _)
    (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
    (Trivial plusMinus.PointSpace
      (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))))
  have hD := FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin 0))
    (TangentSpace (modelWithCornersEuclideanQuadrant 0) : minusPlus.PointSpace → Type _)
    (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
    (Trivial minusPlus.PointSpace
      (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))))
  have hT' := (Trivial.isInducing_toProd plusMinus.PointSpace _).continuous.comp
    (continuous_snd.comp hD'.continuous)
  have hΦ : Continuous Φ := continuous_of_discreteTopology
  have h0 := (Bundle.contMDiff_zeroSection ℝ
    (TangentSpace (modelWithCornersEuclideanQuadrant 0) : minusPlus.PointSpace → Type _)
    (F := EuclideanSpace ℝ (Fin 0)) (IB := modelWithCornersEuclideanQuadrant 0)
    (n := ∞)).continuous
  have hlift : Continuous fun q : unitInterval × TotalSpace (EuclideanSpace ℝ (Fin 0) ×
      EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
      ((TangentSpace (modelWithCornersEuclideanQuadrant 0) : plusMinus.PointSpace → Type _) ×ᵇ
        Trivial plusMinus.PointSpace
          (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))) =>
      (⟨Φ q.2.proj, q.2.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin 0) ×
        EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
        ((TangentSpace (modelWithCornersEuclideanQuadrant 0) : minusPlus.PointSpace → Type _) ×ᵇ
          Trivial minusPlus.PointSpace
            (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))))) := by
    refine hD.continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · refine (h0.comp (hΦ.comp (hT'.fst.comp continuous_snd))).congr fun q => ?_
      simp only [Function.comp_apply, zeroSection]
      congr 1
      exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    · refine (Trivial.isInducing_toProd minusPlus.PointSpace
        (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))).continuous_iff.2 ?_
      have hT := hT'.comp (continuous_snd (X := unitInterval))
      exact (hΦ.comp hT.fst).prodMk hT.snd
  refine ⟨{ diffeo := Φ
            lift := fun _ => LinearEquiv.refl ℝ _
            exists_lift_homotopy :=
              ⟨ContinuousLinearEquiv.refl ℝ _, fun _ _ => LinearEquiv.refl ℝ _, hlift, rfl,
                fun _ _ => Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _) rfl⟩
            homotopy := fun _ => plusMinus.framing
            homotopy_zero := rfl
            homotopy_one := fun x v => ?_
            continuous_homotopy := plusMinus.framing.toFun.continuous.comp continuous_snd
            continuous_homotopy_total :=
              ((Pullback.continuous_lift (F := EuclideanSpace ℝ (Fin 1))
                (E := Trivial Unit (EuclideanSpace ℝ (Fin 1))) plusMinus.framing.toFun).comp
                  plusMinus.framing.continuous_toFun_total).comp continuous_snd },
    fun _ => rfl⟩
  have h : (plusMinus.framing.fiberEquiv x v : EuclideanSpace ℝ (Fin 1)) =
      minusPlus.framing.fiberEquiv (Φ x) v :=
    (framing_fiberEquiv_one plusMinus x v).trans
      ((congrArg (fun F : orthogonalGroup (Fin 1) ℝ =>
        (F : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • pointTrivialEquiv 1 v.2)
          (minusPlus_frame_not x).symm).trans (framing_fiberEquiv_one minusPlus (Φ x) v).symm)
  exact congrArg (TotalSpace.mk (F := EuclideanSpace ℝ (Fin 1))
    (E := Trivial Unit (EuclideanSpace ℝ (Fin 1))) ()) h

/-- Non-example.  There is no isomorphism from `+ ⊔ +` to `+ ⊔ -`: the automorphism `a` is the
same at both points, so it cannot correct the framing at one point and keep it at the other. -/
theorem isEmpty_tangentialIso_plusPlus_plusMinus :
    IsEmpty (TangentialIso plusPlus.framing plusMinus.framing) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a, ha⟩ := exists_det_pos e
  set A : EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))) →L[ℝ]
    EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := ↑a with hA
  set δ : ℝ := LinearMap.det (((pointTrivialEquiv 1).toLinearEquiv.toLinearMap ∘ₗ
    A.toLinearMap) ∘ₗ (pointTrivialEquiv 1).symm.toLinearEquiv.toLinearMap) with hδ
  have key : ∀ x : plusPlus.PointSpace, LinearMap.det
      (((plusPlus.framing.fiberEquiv x).symm.toLinearMap ∘ₗ
          (plusMinus.framing.fiberEquiv (e.diffeo x)).toLinearMap) ∘ₗ
        ((mfderiv (modelWithCornersEuclideanQuadrant 0) (modelWithCornersEuclideanQuadrant 0)
          e.diffeo x).prodMap A).toLinearMap) =
      plusMinusSign (e.diffeo x) * δ := by
    intro x
    set Sx : (TangentSpace (modelWithCornersEuclideanQuadrant 0) x ×
        EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin 1) := plusPlus.framing.fiberEquiv x with hSx
    have hsymm : ∀ w : EuclideanSpace ℝ (Fin 1),
        (Sx.symm w).2 = (pointTrivialEquiv 1).symm w := fun w => by
      apply (pointTrivialEquiv 1).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (plusPlus_fiberEquiv x (Sx.symm w)).symm.trans (Sx.apply_symm_apply w)
    rw [← LinearMap.det_conj _ Sx]
    have hconj : (Sx : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) ∘ₗ
        ((Sx.symm.toLinearMap ∘ₗ (plusMinus.framing.fiberEquiv (e.diffeo x)).toLinearMap) ∘ₗ
          ((mfderiv (modelWithCornersEuclideanQuadrant 0) (modelWithCornersEuclideanQuadrant 0)
            e.diffeo x).prodMap A).toLinearMap) ∘ₗ
        (Sx.symm : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) =
        plusMinusSign (e.diffeo x) •
          (((pointTrivialEquiv 1).toLinearEquiv.toLinearMap ∘ₗ A.toLinearMap) ∘ₗ
            (pointTrivialEquiv 1).symm.toLinearEquiv.toLinearMap) := by
      refine LinearMap.ext fun w => ?_
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.apply_symm_apply, LinearMap.smul_apply]
      rw [plusMinus_fiberEquiv (e.diffeo x)]
      have h2 : ((((mfderiv (modelWithCornersEuclideanQuadrant 0)
          (modelWithCornersEuclideanQuadrant 0) e.diffeo x).prodMap A) (Sx.symm w)).2 :
          EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))) =
          A ((pointTrivialEquiv 1).symm w) := by
        rw [← hsymm]
        rfl
      exact congrArg (fun u => plusMinusSign (e.diffeo x) • pointTrivialEquiv 1 u) h2
    rw [hconj, LinearMap.det_smul, finrank_euclideanSpace_fin, pow_one]
  obtain ⟨y₁, hy₁⟩ := exists_plusMinusSign_eq_one
  obtain ⟨y₀, hy₀⟩ := exists_plusMinusSign_eq_neg_one
  obtain ⟨x₁, rfl⟩ := e.diffeo.surjective y₁
  obtain ⟨x₀, rfl⟩ := e.diffeo.surjective y₀
  have p₁ := ha x₁
  have p₀ := ha x₀
  rw [key, show plusMinusSign (e.diffeo x₁) = 1 from hy₁, one_mul] at p₁
  rw [key, show plusMinusSign (e.diffeo x₀) = -1 from hy₀, neg_mul, one_mul] at p₀
  linarith

/-- Non-example.  No isomorphism from the `-` point of `Bord_1` to the `+` point fixes the trivial
summand: read through `dΦ ⊕ id`, one framing is the negative of the other. -/
theorem not_exists_fixesTrivialSummand_negPoint :
    ¬ ∃ e : TangentialIso
      (framing (⟨Unit, fun _ => reflectLastFrame 0⟩ : OrthoFramedPoints (Fin 1)))
      (standardPos 0).framing, FixesTrivialSummand e := by
  rintro ⟨e, L, hL, hL0, hL1⟩
  let P : OrthoFramedPoints (Fin 1) := ⟨Unit, fun _ => reflectLastFrame 0⟩
  let x : P.PointSpace := ()
  have h := det_pos_of_lift_homotopy e (a := LinearMap.id) hL hL0 hL1 x
  let F : (TangentSpace (modelWithCornersEuclideanQuadrant 0) x ×
    EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 1) := P.framing.fiberEquiv x
  have hF (v) : F v = -pointTrivialEquiv 1 v.2 := by
    refine (framing_fiberEquiv_one P x v).trans ?_
    simp [P, reflectLastFrame]
  have hneg : (F.symm.toLinearMap ∘ₗ ((standardPos 0).framing.fiberEquiv (e.diffeo x)).toLinearMap) ∘ₗ
      ((mfderiv (modelWithCornersEuclideanQuadrant 0) (modelWithCornersEuclideanQuadrant 0)
        e.diffeo x).toLinearMap.prodMap LinearMap.id) = (-1 : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun v => F.injective ?_
    refine (F.apply_symm_apply _).trans ((framing_fiberEquiv_one (standardPos 0) _ _).trans ?_)
    have h1 : F ((-1 : ℝ) • v) = pointTrivialEquiv 1 v.2 := by
      rw [map_smul, hF, neg_smul, one_smul, neg_neg]
    exact (one_smul ℝ (pointTrivialEquiv 1 v.2)).trans h1.symm
  have hfin : finrank ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 0) x ×
    EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))) = 1 :=
    F.finrank_eq.trans (finrank_euclideanSpace_fin)
  have h' := lt_of_lt_of_eq h (congrArg LinearMap.det hneg)
  rw [LinearMap.det_smul, hfin, LinearMap.det_id] at h'
  norm_num at h'

end Points

section Line

open QT.Witnesses.AlgebraicTopology.TQFT.Extended.CobordismHypothesis

/-- Example in dimension one.  The line over itself with the stable framing `Tℝ ⊕ ℝ ≃ ℝ²` is
isomorphic to its dual: the reflection of the trivial summand `ℝ` is an admissible `a`. -/
theorem nonempty_tangentialIso_lineXStructure_dual :
    Nonempty (TangentialIso
      (lineXStructure.precompTrivial
        (trivialReflection (n := 2) (by simp : finrank ℝ (EuclideanSpace ℝ (Fin 1)) < 2)
          ).toContinuousLinearEquiv)
      lineXStructure) :=
  nonempty_tangentialIso_dual lineXStructure _

/-- Non-example in dimension one.  Over the two-point space, the framed line sent to one point
is not isomorphic to the framed line sent to the other point: the maps to `Y` are not
homotopic. -/
theorem isEmpty_tangentialIso_euclideanXStructure_const :
    IsEmpty (TangentialIso
      (euclideanXStructure 1 1 le_rfl (ContinuousMap.const (EuclideanSpace ℝ (Fin 1)) true))
      (euclideanXStructure 1 1 le_rfl (ContinuousMap.const (EuclideanSpace ℝ (Fin 1)) false))) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨H⟩ := toFun_homotopic e
  have hc : Continuous fun t : unitInterval => H (t, 0) :=
    H.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  have h0 : H (0, 0) = true := H.apply_zero 0
  have h1 : H (1, 0) = false := H.apply_one 0
  have h := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  rw [h0, h1] at h
  exact Bool.noConfusion h

/-- Non-example in dimension one, through the differential.  The line with the framing
`Tℝ ≃ ℝ¹`, where there is no trivial summand, has no isomorphism to itself over the flip
`x ↦ -x`: the differential of the flip reverses the framing. -/
theorem not_exists_tangentialIso_euclideanXStructure_diffeo_eq_neg :
    ¬ ∃ e : TangentialIso
        (euclideanXStructure 1 1 le_rfl (ContinuousMap.const (EuclideanSpace ℝ (Fin 1)) ()))
        (euclideanXStructure 1 1 le_rfl (ContinuousMap.const (EuclideanSpace ℝ (Fin 1)) ())),
      e.diffeo = (ContinuousLinearEquiv.neg ℝ).toDiffeomorph := by
  rintro ⟨e, he⟩
  obtain ⟨a, ha⟩ := exists_det_pos e
  have h0 := ha 0
  have hd : mfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1))) e.diffeo 0 =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [he, mfderiv_eq_fderiv]
    have : ⇑(ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 1))).toDiffeomorph =
        fun x => -x := rfl
    rw [this]
    exact (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 1))).neg.fderiv
  rw [hd] at h0
  have hF : finrank ℝ (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 1))))) = 0 := by
    simp
  have h2 : LinearMap.det
      (LinearMap.prodMap (-LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
        ((a : EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 1)))) →L[ℝ]
          EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 1))))) :
          EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 1)))) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 1)))))) = -1 := by
    rw [LinearMap.det_prodMap, LinearMap.det_eq_one_of_finrank_eq_zero hF, mul_one,
      ← one_smul ℝ (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)),
      ← neg_smul, LinearMap.det_smul]
    simp
  have h3 : (0 : ℝ) < -1 :=
    lt_of_lt_of_eq h0 (Eq.trans (congrArg LinearMap.det (LinearMap.ext fun v =>
      (LinearEquiv.symm_apply_apply (euclideanFramingEquiv 1 1 le_rfl) _).trans rfl)) h2)
  exact absurd h3 (by norm_num)

end Line

section Rescaled

open Bordism Bordism.OrthoFramedPoints

/-- Example with a lift that is not of the form `dΦ ⊕ a`.  Rescale the framing of the two
positive points by `2` at the point `false` only.  The rescaled structure is isomorphic to the
original one over the identity, with lift the identity at `true` and twice the identity at
`false`: the straight path of scalings joins this lift to the identity, and the homotopy of
structures is constant. -/
theorem exists_tangentialIso_lift_eq_two_smul :
    ∃ (S' : XStructure 1 (Trivial Unit (EuclideanSpace ℝ (Fin 1)))
        (modelWithCornersEuclideanQuadrant 0) plusPlus.PointSpace)
      (e : TangentialIso S' plusPlus.framing),
      (∀ v, (e.lift true v).2 = v.2) ∧ ∀ v, (e.lift false v).2 = (2 : ℝ) • v.2 := by
  -- the scaling factor at time `t` and point `x`
  let d : plusPlus.PointSpace → ℝ := fun x : Bool => cond x 0 1
  let s : unitInterval × plusPlus.PointSpace → ℝ := fun q => 1 + (1 - (q.1 : ℝ)) * d q.2
  have hd : ∀ x, 0 ≤ d x := fun x => by cases x <;> simp [d]
  have hs : Continuous s :=
    continuous_const.add ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_of_discreteTopology (f := d)).comp continuous_snd))
  have hpos : ∀ q, 0 < s q := fun q => by
    have h1 : (0 : ℝ) ≤ 1 - (q.1 : ℝ) := sub_nonneg.2 q.1.2.2
    have := mul_nonneg h1 (hd q.2)
    show 0 < 1 + (1 - (q.1 : ℝ)) * d q.2
    linarith
  have hD := FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin 0))
    (TangentSpace (modelWithCornersEuclideanQuadrant 0) : plusPlus.PointSpace → Type _)
    (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
    (Trivial plusPlus.PointSpace
      (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))))
  have hT := (Trivial.isInducing_toProd plusPlus.PointSpace _).continuous.comp
    (continuous_snd.comp hD.continuous)
  -- scaling of the trivial summand by a continuous function of time and point is continuous
  have key : ∀ r : unitInterval × plusPlus.PointSpace → ℝ, Continuous r →
      Continuous fun q : unitInterval × TotalSpace (EuclideanSpace ℝ (Fin 0) ×
        EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
        ((TangentSpace (modelWithCornersEuclideanQuadrant 0) :
          plusPlus.PointSpace → Type _) ×ᵇ Trivial plusPlus.PointSpace
            (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))) =>
        (⟨q.2.proj, (q.2.2.1, r (q.1, q.2.proj) • q.2.2.2)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 0) ×
            EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
            ((TangentSpace (modelWithCornersEuclideanQuadrant 0) :
              plusPlus.PointSpace → Type _) ×ᵇ Trivial plusPlus.PointSpace
                (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))))) := by
    intro r hr
    have h1 : Continuous fun q : unitInterval × TotalSpace (EuclideanSpace ℝ (Fin 0) ×
        EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
        ((TangentSpace (modelWithCornersEuclideanQuadrant 0) :
          plusPlus.PointSpace → Type _) ×ᵇ Trivial plusPlus.PointSpace
            (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))) =>
        (⟨q.2.proj, q.2.2.1⟩ : TotalSpace (EuclideanSpace ℝ (Fin 0))
          (TangentSpace (modelWithCornersEuclideanQuadrant 0) :
            plusPlus.PointSpace → Type _)) :=
      (continuous_fst.comp hD.continuous).comp continuous_snd
    have h2 : Continuous fun q : unitInterval × TotalSpace (EuclideanSpace ℝ (Fin 0) ×
        EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
        ((TangentSpace (modelWithCornersEuclideanQuadrant 0) :
          plusPlus.PointSpace → Type _) ×ᵇ Trivial plusPlus.PointSpace
            (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))) =>
        (⟨q.2.proj, r (q.1, q.2.proj) • q.2.2.2⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
            (Trivial plusPlus.PointSpace
              (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))))) :=
      (Trivial.isInducing_toProd plusPlus.PointSpace _).continuous_iff.2
        ((hT.fst.comp continuous_snd).prodMk
          ((hr.comp (continuous_fst.prodMk (hT.fst.comp continuous_snd))).smul
            (hT.snd.comp continuous_snd)))
    exact hD.continuous_iff.2 (h1.prodMk h2)
  let L : unitInterval → ∀ x : plusPlus.PointSpace,
      (TangentSpace (modelWithCornersEuclideanQuadrant 0) x ×
        EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))) ≃ₗ[ℝ]
      (TangentSpace (modelWithCornersEuclideanQuadrant 0) x ×
        EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :=
    fun t x => (LinearEquiv.refl ℝ _).prodCongr
      (LinearEquiv.smulOfNeZero ℝ _ (s (t, x)) (hpos (t, x)).ne')
  let S' : XStructure 1 (Trivial Unit (EuclideanSpace ℝ (Fin 1)))
      (modelWithCornersEuclideanQuadrant 0) plusPlus.PointSpace :=
    plusPlus.framing.precomp (L 0)
      ((key s hs).comp ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id))
      ((key (fun q => (s (0, q.2))⁻¹)
        ((continuous_of_discreteTopology (f := fun x => (s (0, x))⁻¹)).comp continuous_snd)).comp
          ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id))
  refine ⟨S',
    { diffeo := Diffeomorph.refl (modelWithCornersEuclideanQuadrant 0) plusPlus.PointSpace ∞
      lift := L 0
      exists_lift_homotopy := ⟨ContinuousLinearEquiv.refl ℝ _, L, key s hs, rfl, fun x v =>
        Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _) (by
          show s (1, x) • v.2 = v.2
          simp [s])⟩
      homotopy := fun _ => S'
      homotopy_zero := rfl
      homotopy_one := fun x v => rfl
      continuous_homotopy := S'.toFun.continuous.comp continuous_snd
      continuous_homotopy_total :=
        ((Pullback.continuous_lift (F := EuclideanSpace ℝ (Fin 1))
          (E := Trivial Unit (EuclideanSpace ℝ (Fin 1))) S'.toFun).comp
            S'.continuous_toFun_total).comp continuous_snd }, fun v => ?_, fun v => ?_⟩
  · show s (0, true) • v.2 = v.2
    simp [s, d]
  · show s (0, false) • v.2 = (2 : ℝ) • v.2
    simp [s, d]
    norm_num

end Rescaled

end TangentialIsoSanity

end Manifold
