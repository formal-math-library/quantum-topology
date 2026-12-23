import Canon.Lemmas.LanglandsSpectral.RK1.TrivialisationPoints
import Canon.Lemmas.MainEquivalence.Chart.RootDerivations
import Canon.Lemmas.MainEquivalence.Chart.TwistedFamily
import Canon.Lemmas.MainEquivalence.Covectors.FrameForms

/-!
# Frames of trivialised torsors

A trivialisation of a torsor gives a section. In this frame the derivation over the base of a
tangent vector of the group has this tangent vector as its value. For a family of torsors on two
charts with trivialisations over the charts, the section over the overlap is a frame, also after a
twist by an automorphism over the overlap.

## Main results

* `SatakeTheory.CoarseFunctor.verticalValue_trivialSection`: values of derivations.
* `ClassicalLanglands.BunG.TwoChartTorsor.isGluedFrame_twist`: frames of twisted families.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral RightComodule TensorProduct WithConv
open HopfAlgebra.AffineTorsor (act_tangentPoint_adjointValue adjointValue rowsEquivVertical
  translateLeft unit verticalValue)

namespace SatakeTheory.CoarseFunctor

variable {k H B F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing B] [Algebra k B] [CommRing F] [Algebra k F] {P : AffineTorsor k H B}
  (σ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) P)

/-- **The derivation of a tangent vector** has this value in the frame of the trivialisation. -/
theorem verticalValue_trivialSection {κ : P.vertical} {v : tangentSpace k H B}
    (h : ∀ a, κ.1 a = (leftDerivation σ v).1 a) : verticalValue (trivialSection σ) κ = v := by
  refine Subtype.ext (LinearMap.ext fun a ↦ ?_)
  let s := trivialSection σ
  let e := Module.finBasis k (adjointComodule k H)
  obtain ⟨r, rfl⟩ := (rowsEquivVertical e P).surjective κ
  let w := adjointValue e s r
  have h₁ : verticalValue s (rowsEquivVertical e P r) = w :=
    congrArg (adjointValue e s) ((rowsEquivVertical e P).symm_apply_apply r)
  have h₂ : (P.isAlgebraCoaction.act ((TrivSqZeroExt.inlAlgHom k B B).comp s)
      (tangentPoint w : WithConv (H →ₐ[k] DualNumber B))).comp σ.toAlgHom =
        (tangentPoint w : WithConv (H →ₐ[k] DualNumber B)).ofConv := by
    have h : toConv ((TrivSqZeroExt.inlAlgHom k B B).comp (1 : WithConv (H →ₐ[k] B)).ofConv) = 1 :=
      WithConv.ext (AlgHom.ext fun x ↦ by simp [AlgHom.convOne_apply])
    rw [IsAlgebraCoaction.act_comp_of_isEquivariant (isAlgebraCoaction_regular k H)
      P.isAlgebraCoaction σ.isEquivariant, act_regular, AlgHom.comp_assoc, trivialSection_comp, h]
    exact congrArg ofConv (one_mul (M := WithConv (H →ₐ[k] DualNumber B)) _)
  have h₃ : w.1 a = s ((rowsEquivVertical e P r).1 (σ.toAlgHom a)) := by
    have h := congrArg TrivSqZeroExt.snd ((DFunLike.congr_fun h₂ a).symm.trans
      (act_tangentPoint_adjointValue e s r (σ.toAlgHom a)))
    have h' : TrivSqZeroExt.snd ((tangentPoint w : WithConv (H →ₐ[k] DualNumber B)).ofConv a) =
        w.1 a := by
      change TrivSqZeroExt.snd (tangentAlgHom _ a) = _
      simp
    simpa [h'] using h
  have h₄ : convMap s (convMap P.baseMap (toConv v.1)) = toConv v.1 :=
    WithConv.ext (LinearMap.ext fun x ↦ trivialSection_algebraMap σ _)
  have h₅ : convMap s (toConv σ.toAlgHom.toLinearMap) = 1 :=
    WithConv.ext (LinearMap.ext fun x ↦ DFunLike.congr_fun (trivialSection_comp σ) x)
  rw [h₁, h₃, h]
  refine (congrArg (fun f ↦ s (f.ofConv a)) (toConv_leftDerivation_comp σ v)).trans ?_
  change (convMap s (convMap P.baseMap (toConv v.1) * toConv σ.toAlgHom.toLinearMap)).ofConv a = _
  rw [map_mul, h₄, h₅, mul_one]

/-- The values of derivations in coordinates. -/
theorem verticalValue_cellDerivation {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    (D : CellDatum k H ι X Y) (ψ : B →ₐ[k] F) {κ : P.vertical} {c : X →+ B} {a : ι → B}
    (h : ∀ x, κ.1 x = (cellDerivation D σ (c, a)).1 x) :
    verticalValue (ψ.comp (trivialSection σ)) κ = D.tangent F ((ψ : B →+ F).comp c, ψ ∘ a) :=
  (congrArg (tangentBaseChange ψ) (verticalValue_trivialSection σ h)).trans
    (D.tangentBaseChange_tangent ψ c a)

end SatakeTheory.CoarseFunctor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : Picard.TwoChartCurve k} {T : TwoChartTorsor H C R}
  {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T.P₀}
  {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T.P₁} {g u : Points k H (R ⊗[k] C.A)}

/-- **Frames of twisted families**: trivialisations over the two charts differ over the overlap by a
point of the group, and the twist changes it by the point by which the automorphism moves the first
trivialisation. -/
theorem isGluedFrame_twist
    (hT : translateLeft g (T.ι₁.mapTrivialisation τ₁) = T.ι₀.mapTrivialisation τ₀)
    {θ : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] C.A)) T.P T.P}
    (hu : θ.mapTrivialisation (T.ι₀.mapTrivialisation τ₀) =
      translateLeft u (T.ι₀.mapTrivialisation τ₀)) :
    (T.twist θ).IsGluedFrame (trivialSection (T.ι₀.mapTrivialisation τ₀)) (u⁻¹ * g) := by
  set σ := T.ι₀.mapTrivialisation τ₀ with hσ
  refine ⟨trivialSection_algebraMap σ, ⟨trivialSection τ₀, trivialSection_algebraMap τ₀,
    trivialSection_mapTrivialisation T.ι₀ τ₀⟩, trivialSection τ₁, trivialSection_algebraMap τ₁, ?_⟩
  have h₁ : T.P.act (trivialSection σ) g = trivialSection (T.ι₁.mapTrivialisation τ₁) := by
    have h : trivialSection σ = T.P.act (trivialSection (T.ι₁.mapTrivialisation τ₁)) g⁻¹ :=
      hT ▸ trivialSection_translateLeft g _
    rw [h, ← AffineTorsor.act_mul, inv_mul_cancel, AffineTorsor.act_one]
  have h₂ : (trivialSection σ).comp θ.toAlgHom = T.P.act (trivialSection σ) u := by
    have h : (T.P.act (trivialSection σ) u⁻¹).comp θ.toAlgHom = trivialSection σ :=
      (congrArg (AlgHom.comp · θ.toAlgHom) ((congrArg trivialSection hu).trans
        (trivialSection_translateLeft u σ)).symm).trans (trivialSection_mapTrivialisation θ σ)
    rw [θ.act_comp] at h
    conv_rhs => rw [← h, ← AffineTorsor.act_mul, inv_mul_cancel, AffineTorsor.act_one]
  refine Eq.trans ?_ (trivialSection_mapTrivialisation T.ι₁ τ₁)
  have h₃ : (T.P.act (trivialSection σ) (u⁻¹ * g)).comp θ.toAlgHom =
      trivialSection (T.ι₁.mapTrivialisation τ₁) := by
    rw [θ.act_comp, h₂, ← AffineTorsor.act_mul, mul_inv_cancel_left, h₁]
  rw [← h₃]
  rfl

end ClassicalLanglands.BunG.TwoChartTorsor
