/-
First order deformations of the members of a versal family of torsors.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.BundleLift
import Canon.Lemmas.MainEquivalence.Connected.LiftDifference
import Canon.Lemmas.MainEquivalence.Covectors.TorsorDerivations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.DualFamily
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Versal families of torsors

The first order deformations of a torsor on a two-chart curve are glued from the trivial one by the
vertical derivations over the overlap.  In a versal family they come from derivations of the
parameters: the Kodaira-Spencer map is onto.  Smooth charts of the stack of torsors are versal.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_deformation`: the deformation of a class.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsVersalFamily.exists_isLiftDifference`
* `ClassicalLanglands.BunG.Model.isVersalFamily`
-/

noncomputable section

open HopfAlgebra TensorProduct TrivSqZeroExt
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open SatakeTheory.CoarseFunctor

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}

/-- A vertical derivation as a derivation along a map of torsors. -/
theorem isTorsorDerivation_vertical {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (g : AffineTorsor.Hom ψ P P') (κ : P'.vertical) :
    IsTorsorDerivation g 0
      ((κ.1 : P'.A →ₗ[B'] P'.A).restrictScalars k ∘ₗ g.toAlgHom.toLinearMap) where
  leibniz a b := by
    show κ.1 (g.toAlgHom (a * b)) = _
    rw [map_mul, κ.1.leibniz]
    rfl
  isEquivariant := κ.2.comp g.isEquivariant
  apply_algebraMap b := by
    show κ.1 (g.toAlgHom (algebraMap B P.A b)) = _
    rw [g.map_algebraMap, κ.1.map_algebraMap]
    simp

/-- Vertical derivations are determined by their values on the source of a map of torsors. -/
theorem _root_.HopfAlgebra.AffineTorsor.Hom.vertical_ext {B B' : Type u} [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B}
    {P' : AffineTorsor k H B'} (g : AffineTorsor.Hom ψ P P') {κ κ' : P'.vertical}
    (h : ∀ a, κ.1 (g.toAlgHom a) = κ'.1 (g.toAlgHom a)) : κ = κ' :=
  Subtype.ext (Derivation.ext fun a ↦ DFunLike.congr_fun
    ((isTorsorDerivation_vertical (AffineTorsor.Hom.id P') κ).ext_of_apply g
      (isTorsorDerivation_vertical (AffineTorsor.Hom.id P') κ') h) a)

/-- **Each vertical derivation over the overlap** is the class of a deformation over the dual
numbers. -/
theorem exists_deformation (κ : T.P.vertical) :
    ∃ (E : TwoChartTorsor H C (DualNumber R)) (q : Hom (fstHom k R R) E T),
      IsLiftDifference q ((sndHom R R).restrictScalars k) κ := by
  obtain ⟨E, s, r, hrs⟩ := exists_dualFamily T
  simp only [Hom.maps, Prod.mk.injEq] at hrs
  obtain ⟨F₁, hF₁⟩ := (isDualBase_tensorProduct k R C.A).exists_hom s.homOverlap
    (isTorsorDerivation_vertical T.ι₁ (-κ))
    (v := (Algebra.TensorProduct.map (inlAlgHom k R R) (AlgHom.id k C.A)).comp
      ((C.res₁ R).restrictScalars k)) fun b ↦ by simp
  obtain ⟨j, hj, -⟩ := s.hom₁.existsUnique_extend
    (χ := (C.res₁ (TrivSqZeroExt R R)).restrictScalars k) (fun b ↦ by
      induction b with
      | zero => simp
      | add b b' hb hb' => rw [map_add, hb, hb', ← map_add, ← map_add]
      | tmul c a => simp [TwoChartCurve.res₁]) F₁
  have hF₁' (a : T.P₁) : j.toAlgHom (s.map₁ a) = s.map (T.ι₁.toAlgHom a) +
      paramHom E.P (inr 1) * s.map ((-κ).1 (T.ι₁.toAlgHom a)) :=
    (DFunLike.congr_fun hj a).trans (hF₁ a)
  let E' : TwoChartTorsor H C (DualNumber R) := ⟨E.P₀, E.P₁, E.P, E.ι₀, j⟩
  let q : Hom (fstHom k R R) E' T := ⟨r.map₀, r.map₁, r.map, r.map_algebraMap₀, r.map_algebraMap₁,
    r.map_algebraMap, r.isEquivariant₀, r.isEquivariant₁, r.isEquivariant, r.comm₀, by
      have h₂ : r.map (paramHom E.P (inr 1)) = 0 := (r.homOverlap.apply_paramHom _).trans (by simp)
      refine congrArg AffineTorsor.Hom.toAlgHom (s.hom₁.extend_unique (T'' := T.P)
        (χ := ((C.res₁ R).restrictScalars k).comp (Algebra.TensorProduct.map (fstHom k R R)
          (AlgHom.id k C.A₁))) (e := r.homOverlap.comp j fun b ↦ ?_)
        (e' := T.ι₁.comp r.hom₁ fun _ ↦ rfl) (AlgHom.ext fun a ↦ ?_))
      · induction b with
        | zero => simp
        | add b b' hb hb' => rw [map_add, hb, hb', ← map_add, ← map_add]
        | tmul c a => simp [TwoChartCurve.res₁]
      · refine (congrArg r.map (hF₁' a)).trans ?_
        rw [map_add, map_mul, h₂, zero_mul, add_zero]
        refine (DFunLike.congr_fun hrs.2.2 _).trans ?_
        exact (congrArg T.ι₁.toAlgHom (DFunLike.congr_fun hrs.2.1 a)).symm⟩
  obtain ⟨π₀, hπ₀, hπ₀', hdec₀⟩ := (isDualBase_tensorProduct k R C.A₀).exists_part s.hom₀ r.hom₀
    fun a ↦ DFunLike.congr_fun hrs.1 a
  obtain ⟨π₁, hπ₁, hπ₁', hdec₁⟩ := (isDualBase_tensorProduct k R C.A₁).exists_part s.hom₁ r.hom₁
    fun a ↦ DFunLike.congr_fun hrs.2.1 a
  obtain ⟨π, hπ, hπ', hdec⟩ := (isDualBase_tensorProduct k R C.A).exists_part s.homOverlap
    r.homOverlap fun a ↦ DFunLike.congr_fun hrs.2.2 a
  have h₀ := (isDualBase_tensorProduct k R C.A₀).isTorsorDerivation (g := r.hom₀) s.hom₀ hπ₀ hπ₀'
    hdec₀ (AffineTorsor.Hom.id E.P₀) fun a ↦ rfl
  have h₁ := (isDualBase_tensorProduct k R C.A₁).isTorsorDerivation (g := r.hom₁) s.hom₁ hπ₁ hπ₁'
    hdec₁ (AffineTorsor.Hom.id E.P₁) fun a ↦ rfl
  have h₂ := (isDualBase_tensorProduct k R C.A).isTorsorDerivation (g := r.homOverlap)
    s.homOverlap hπ hπ' hdec (AffineTorsor.Hom.id E.P) fun a ↦ rfl
  refine ⟨E', q, fun a b ↦ by simp [TrivSqZeroExt.snd_mul, mul_comm], π₀, π₁, π, h₀, h₁, h₂,
    fun a ↦ ?_, fun a ↦ ?_⟩
  · refine (isDualBase_tensorProduct k R C.A).eq_of_epsilon_mul_eq s.homOverlap
      (add_left_cancel ((hdec (E.ι₀.toAlgHom a)).symm.trans
        ((congrArg E.ι₀.toAlgHom (hdec₀ a)).trans ?_)))
    rw [map_add, map_mul]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) (ι₀_paramHom E _) (hom_map_ι₀ s _).symm)
    exact (hom_map_ι₀ s _).symm.trans (congrArg s.map (hom_map_ι₀ r a).symm)
  · refine (isDualBase_tensorProduct k R C.A).eq_of_epsilon_mul_eq s.homOverlap ?_
    have hε : paramHom E.P (inr 1) * paramHom E.P (inr 1) = 0 := by
      rw [← map_mul, inr_mul_inr, map_zero]
    have h₃ : j.toAlgHom a = s.map (T.ι₁.toAlgHom (r.map₁ a)) + paramHom E.P (inr 1) *
        s.map (π (j.toAlgHom a)) := (hdec (j.toAlgHom a)).trans
      (congrArg (s.map · + _) (hom_map_ι₁ q a))
    have h₄ : j.toAlgHom a = j.toAlgHom (s.map₁ (r.map₁ a)) +
        paramHom E.P (inr 1) * j.toAlgHom (s.map₁ (π₁ a)) := by
      refine (congrArg j.toAlgHom (hdec₁ a)).trans ?_
      rw [map_add, map_mul]
      exact congrArg (_ + · * _) (ι₁_paramHom E' _)
    rw [hF₁', hF₁'] at h₄
    have h₅ (b : T.P) : (-κ).1 b = -κ.1 b := rfl
    rw [h₅, map_neg] at h₄
    show paramHom E.P (inr 1) * s.map (π (j.toAlgHom a) + κ.1 (T.ι₁.toAlgHom (r.map₁ a))) =
      paramHom E.P (inr 1) * s.map (T.ι₁.toAlgHom (π₁ a))
    rw [map_add]
    linear_combination h₄ - h₃ + s.map ((-κ).1 (T.ι₁.toAlgHom (π₁ a))) * hε

variable [Field K] [Algebra k K] {f : R →ₐ[k] K} {D : TwoChartTorsor H C K}

/-- **Every vertical derivation over the overlap** is the difference of lifts of a derivation of the
parameters of a versal family. -/
theorem IsVersalFamily.exists_isLiftDifference (hT : T.IsVersalFamily) (h : Hom f T D)
    (κ : D.P.vertical) : ∃ δ, IsLiftDifference h δ κ := by
  obtain ⟨E, q, hq⟩ := exists_deformation κ
  obtain ⟨x, φ, rfl, hφ⟩ := hT f D h E q
  simp only [Hom.maps, Prod.mk.injEq] at hφ
  obtain rfl : q.comp φ = h := Hom.ext hφ.1 hφ.2.1 hφ.2.2
  exact ⟨_, hq.precomp φ⟩

end ClassicalLanglands.BunG.TwoChartTorsor

namespace ClassicalLanglands.BunG.Model

open CategoryTheory AlgebraicGeometry

variable {k H S : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} [CommRing S] [Algebra k S]

/-- Smooth charts of the stack of torsors are versal. -/
theorem isVersalFamily {T : TwoChartTorsor H C.toTwoChartCurve S} (M : Model T)
    {z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hz : Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) z) (u : M.obj ⟶ z) [IsIso u] :
    T.IsVersalFamily := by
  intro K _ _ x D φ E q
  have h : IsNilpotent (RingHom.ker (fstHom k K K)) := ⟨2, kerIdeal_sq K K⟩
  have hs : Function.Surjective (fstHom k K K) := fun y ↦ ⟨inl y, rfl⟩
  exact M.exists_hom_lift hz u hs h φ q

end ClassicalLanglands.BunG.Model
