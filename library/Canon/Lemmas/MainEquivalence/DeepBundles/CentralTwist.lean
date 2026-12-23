import Canon.Lemmas.AffineGroup.TorsorLifting.Twist
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints

/-!
# Central points act on torsors

A central point of a group acts by automorphisms on all torsors under the group. On twisted points
it acts by conjugation.

## Main definitions

* `LanglandsSpectral.IsCentralPoint`: central points of an affine group.

## Main results

* `LanglandsSpectral.IsCentralPoint.exists_familyHom`: the automorphism of a family of torsors.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k H L R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  [CommRing R] [Algebra k R]

/-- A point of an affine group is central if it commutes with all points over all algebras. -/
def IsCentralPoint (c : Points k L R) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra k B] (φ : R →ₐ[k] B) (t : Points k L B),
    Commute t (pointsMap k L φ c)

namespace IsCentralPoint

variable {c : Points k L R} (hc : IsCentralPoint c) {A : Type u} [CommRing A] [Algebra k A]
include hc

/-- The inverse of a central point is central. -/
theorem inv : IsCentralPoint c⁻¹ := fun _ _ _ φ t ↦ by
  rw [map_inv]
  exact (hc _ φ t).inv_right

/-- A central point acts by automorphisms. -/
theorem isEquivariant_act (V : AffineTorsor k L A) (φ : R →ₐ[k] A) :
    V.coaction.IsEquivariant V.coaction (V.act (AlgHom.id k V.A)
      (pointsMap k L ((IsScalarTower.toAlgHom k A V.A).comp φ) c)).toLinearMap := by
  let x : V.A →ₐ[k] V.A ⊗[k] L := Algebra.TensorProduct.includeLeft
  let t : Points k L (V.A ⊗[k] L) := Points.ofAlgHom k L Algebra.TensorProduct.includeRight
  let ψ := (IsScalarTower.toAlgHom k A V.A).comp φ
  have e : V.isAlgebraCoaction.algHom.comp ψ = x.comp ψ := by
    rw [V.isAlgebraCoaction.algHom_eq_act]
    exact AlgHom.ext fun a ↦ V.act_algebraMap x t (φ a)
  refine (V.isTorsor.isEquivariant_act_iff V.isAlgebraCoaction _
    (LinearMap.ext fun a ↦ by simp) _).2 ?_
  have h := hc _ (x.comp ψ) t
  rw [← e] at h
  refine (congrArg Units.val h.eq).trans ?_
  rw [e]
  rfl

end IsCentralPoint

/-- The map from the parameters to the functions on a torsor. -/
def paramHom {A : Type u} [CommRing A] [Algebra k A] (V : AffineTorsor k L (R ⊗[k] A)) :
    R →ₐ[k] V.A :=
  (IsScalarTower.toAlgHom k (R ⊗[k] A) V.A).comp Algebra.TensorProduct.includeLeft

variable {C : TwoChartCurve k} {i : H →ₐc[k] L} {r : L →ₐc[k] H}

/-- **A central point acts on every family of torsors**, and by conjugation on twisted points. -/
theorem IsCentralPoint.exists_familyHom {c : Points k L R} (hc : IsCentralPoint c)
    (T : TwoChartTorsor L C R) :
    ∃ z : TwoChartTorsor.Hom (AlgHom.id k R) T T, ∀ g : twistedPoints i r T.P,
      Points.comap i (pointsMap k L (paramHom T.P) c) * mapTwisted z.homOverlap g =
        g * Points.comap i (pointsMap k L (paramHom T.P) c) := by
  have hid {A : Type u} [CommRing A] [Algebra k A] (V : AffineTorsor k L (R ⊗[k] A))
      (b : R ⊗[k] A) : V.act (AlgHom.id k V.A) (pointsMap k L (paramHom V) c) (algebraMap _ V.A b) =
        algebraMap _ V.A (Algebra.TensorProduct.map (AlgHom.id k R) (AlgHom.id k A) b) := by
    rw [V.act_algebraMap, Algebra.TensorProduct.map_id]
    rfl
  have hcomm {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {j : A →ₐ[k] B}
      {V : AffineTorsor k L (R ⊗[k] A)} {W : AffineTorsor k L (R ⊗[k] B)}
      (ι : AffineTorsor.Hom ((Algebra.TensorProduct.map (AlgHom.id R R) j).restrictScalars k)
        V W) : (W.act (AlgHom.id k W.A) (pointsMap k L (paramHom W) c)).comp ι.toAlgHom =
          ι.toAlgHom.comp (V.act (AlgHom.id k V.A) (pointsMap k L (paramHom V) c)) := by
    have e : ι.toAlgHom.comp (paramHom V) = paramHom W := AlgHom.ext fun a ↦
      (ι.map_algebraMap _).trans (congrArg _ (by simp))
    rw [V.comp_act, pointsMap_pointsMap_apply, e]
    exact V.isAlgebraCoaction.act_comp_of_isEquivariant W.isAlgebraCoaction ι.isEquivariant _ _
  exact ⟨⟨T.P₀.act (AlgHom.id k _) (pointsMap k L (paramHom T.P₀) c),
    T.P₁.act (AlgHom.id k _) (pointsMap k L (paramHom T.P₁) c),
    T.P.act (AlgHom.id k _) (pointsMap k L (paramHom T.P) c), hid _, hid _, hid _,
    hc.isEquivariant_act _ _, hc.isEquivariant_act _ _, hc.isEquivariant_act _ _, hcomm _,
    hcomm _⟩, fun g ↦ g.2.2 _ (AlgHom.id k T.P) (pointsMap k L (paramHom T.P) c)⟩

end LanglandsSpectral
