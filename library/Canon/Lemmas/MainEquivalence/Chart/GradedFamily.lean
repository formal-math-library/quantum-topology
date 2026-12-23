import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedTorsors
import Canon.Lemmas.MainEquivalence.Chart.InducedDerivations
import Canon.Lemmas.MainEquivalence.Chart.RootWeights
import Canon.Lemmas.MainEquivalence.Connected.GluedTorsor

/-!
# Bundles glued by a point of the torus

A point of a maximal torus over the overlap of two charts of a curve glues a bundle of the torus,
and the bundle of the group induced from it.  Every cocharacter acts on the latter; in the
trivialisations over the charts this action is the constant derivation of the cocharacter.

## Main results

* `LanglandsSpectral.HomAlong.existsUnique_trivialisation`: trivialisations of a reduction.
* `SatakeTheory.CoarseFunctor.eq_cellDerivation`: the action in a trivialisation.
* `SatakeTheory.CoarseFunctor.exists_gradedFamily`: the bundle with the action of a cocharacter.
-/

noncomputable section

universe u

open HopfAlgebra TensorProduct ClassicalLanglands.BunG WithConv RightComodule
open HopfAlgebra.AffineTorsor (translateLeft unit)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong)
open DerivedGeometry (pointsPrecomp)
open Multiplicative (ofAdd)

namespace LanglandsSpectral.HomAlong

variable {k H H' B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {π : H →ₐc[k] H'}
  {μ : H →ₗ[k] k}

/-- A trivialisation of a reduction of a torsor comes from one of the torsor. -/
theorem existsUnique_trivialisation [Algebra.FiniteType k H] (hμ : IsNormalizedIntegral μ)
    {T : AffineTorsor k H B} {T' : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) T T')
    (φ' : AffineTorsor.Hom (Algebra.ofId k B) (unit k H') T') :
    ∃! φ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) T,
      r.toAlgHom.comp φ.toAlgHom = φ'.toAlgHom.comp (π : H →ₐ[k] H') :=
  let u : HomAlong π (AlgHom.id k k) (unit k H) (unit k H') :=
    ⟨(π : H →ₐ[k] H'), fun a ↦ (CoalgHomClass.map_comp_comul_apply π a).symm,
      fun b ↦ (π : H →ₐ[k] H').commutes b⟩
  r.existsUnique_lift hμ (u.homComp φ' (χ := Algebra.ofId k B) fun _ ↦ rfl)

/-- The point by which trivialisations of a reduction differ is that for the torsor. -/
theorem translateLeft_eq [Algebra.FiniteType k H] (hμ : IsNormalizedIntegral μ)
    {T : AffineTorsor k H B} {T' : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) T T')
    {φ₀ φ₁ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) T}
    {φ₀' φ₁' : AffineTorsor.Hom (Algebra.ofId k B) (unit k H') T'}
    (h₀ : r.toAlgHom.comp φ₀.toAlgHom = φ₀'.toAlgHom.comp (π : H →ₐ[k] H'))
    (h₁ : r.toAlgHom.comp φ₁.toAlgHom = φ₁'.toAlgHom.comp (π : H →ₐ[k] H')) {u : Points k H' B}
    (h : translateLeft u φ₁' = φ₀') :
    translateLeft (pointsPrecomp π (CommAlgCat.of k B) u : Points k H B) φ₁ = φ₀ :=
  (r.existsUnique_trivialisation hμ φ₀').unique (h ▸ r.comp_translateLeft h₁ u) h₀

end LanglandsSpectral.HomAlong

namespace SatakeTheory.CoarseFunctor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {ι Λ Y : Type u} [Fintype ι] [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y)

/-- **The action of a cocharacter on a trivial torsor** with a reduction to the torus. -/
theorem eq_cellDerivation {π : H →ₐc[k] AddMonoidAlgebra k Λ} (hD : D.torus = π)
    {T : AffineTorsor k H B} {F : AffineTorsor k (AddMonoidAlgebra k Λ) B}
    (r : HomAlong π (AlgHom.id k B) T F) {σ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) T}
    {σ' : AffineTorsor.Hom (Algebra.ofId k B) (unit k (AddMonoidAlgebra k Λ)) F}
    (hσ : r.toAlgHom.comp σ.toAlgHom = σ'.toAlgHom.comp (π : H →ₐ[k] AddMonoidAlgebra k Λ))
    {e : Module.End k T} (he : e ∈ verticalDerivations T) {d : Module.End k F} {ν : Λ →+ ℤ}
    (hed : ∀ a, r.toAlgHom (e a) = d (r.toAlgHom a))
    (hd : ∀ a χ, F.coaction.coact a = a ⊗ₜ .single χ 1 → d a = (ν χ : k) • a) :
    e = (cellDerivation D σ ((Int.castAddHom B).comp ν, 0)).1 := by
  subst hD
  let v := D.tangent B ((Int.castAddHom B).comp ν, 0)
  refine eq_of_toConv_comp_eq (σ := σ) he (Subtype.property _) (congrArg toConv
    (r.eq_of_apply_eq (ρ := (unit k H).coaction) (he.isEquivariant.comp σ.isEquivariant)
      ((leftDerivation σ v).2.isEquivariant.comp σ.isEquivariant) fun a ↦ ?_))
  have h₁ : r.toAlgHom ((e ∘ₗ σ.toAlgHom.toLinearMap) a) = d (σ'.toAlgHom (D.torus a)) :=
    (hed _).trans (congrArg d (DFunLike.congr_fun hσ a))
  have h₂ : ((leftDerivation σ v).1 ∘ₗ σ.toAlgHom.toLinearMap) a =
      (convMap T.baseMap (toConv v.1) * toConv σ.toAlgHom.toLinearMap).ofConv a :=
    LinearMap.congr_fun (congrArg ofConv (toConv_leftDerivation_comp σ v)) a
  rw [h₁]
  refine Eq.trans ?_ (congrArg r.toAlgHom h₂).symm
  let c := (Int.castAddHom B).comp ν
  let v' : AddMonoidAlgebra k Λ →ₗ[k] B := (TrivSqZeroExt.sndHom B B).restrictScalars k ∘ₗ
    (AddMonoidAlgebra.lift k (DualNumber B) Λ (dualCharacter c)).toLinearMap
  have hv (x : H) : v.1 x = v' (D.torus x) := by
    have h : tangentPoint v = D.tor (dualCharacter c) := by
      rw [show v = D.tangent B (c, 0) from rfl, D.tangent_apply]
      simp [tangentPoint_torusTangent, CellDatum.tor]
    have := congrArg (fun p ↦ (Points.toAlgHom p x).snd) h
    simp only [toAlgHom_tangentPoint, snd_tangentAlgHom] at this
    exact this
  have key (g : AddMonoidAlgebra k Λ) : d (σ'.toAlgHom g) = LinearMap.mul' k F (TensorProduct.map
      (F.baseMap.toLinearMap ∘ₗ v') σ'.toAlgHom.toLinearMap (Coalgebra.comul g)) := by
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single x b =>
      have h₃ : F.coaction.coact (σ'.toAlgHom (.single x 1)) =
          σ'.toAlgHom (.single x 1) ⊗ₜ .single x 1 := by
        refine (σ'.isEquivariant.apply _).symm.trans ?_
        change σ'.toAlgHom.toLinearMap.rTensor _ (Coalgebra.comul (R := k) _) = _
        simp
      have h₄ : v' (.single x 1) = (ν x : B) := by simp [v', c]
      have h₅ : (AddMonoidAlgebra.single x b : AddMonoidAlgebra k Λ) = b • .single x 1 := by simp
      rw [h₅, map_smul, map_smul, map_smul, hd _ x h₃]
      simp [h₄, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  rw [key, LinearMap.convMul_apply, ← CoalgHomClass.map_comp_comul_apply D.torus a]
  generalize Coalgebra.comul (R := k) a = z
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    have h₆ : r.toAlgHom (σ.toAlgHom y) = σ'.toAlgHom (D.torus y) := DFunLike.congr_fun hσ y
    refine Eq.trans ?_ (map_mul r.toAlgHom (algebraMap B T (v.1 x)) (σ.toAlgHom y)).symm
    rw [h₆, r.map_algebraMap, hv]
    rfl

variable [CharZero k] [IsAlgClosed k] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {C : TwoChartCurve k}
  {P : BorelTorus k H Λ}

/-- **The bundle glued by a point of the torus**, with the action of a cocharacter. -/
theorem exists_gradedFamily (hG : IsReductive k H) (hD : D.torus = P.torus)
    (t : Multiplicative Λ →* C.A) (ν : Λ →+ ℤ) :
    ∃ (T₀ : TwoChartTorsor H C k) (F₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k)
      (r : FamilyAlong P.torus T₀ F₀) (e₀ : Module.End k T₀.P₀) (e₁ : Module.End k T₀.P₁)
      (e : Module.End k T₀.P) (τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀)
      (τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁),
      IsFamilyGrading T₀ e₀ e₁ e ∧
      (∀ a χ, F₀.P.coaction.coact (r.hom.toAlgHom a) = r.hom.toAlgHom a ⊗ₜ .single χ 1 →
        r.hom.toAlgHom (e a) = (ν χ : k) • r.hom.toAlgHom a) ∧
      translateLeft (overlapPoint D t k) (T₀.ι₁.mapTrivialisation τ₁) =
        T₀.ι₀.mapTrivialisation τ₀ ∧
      e = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
        ((Int.castAddHom (k ⊗[k] C.A)).comp ν, 0)).1 := by
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨_, c, σ, hc, hσ, -, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one k H
  let s : Multiplicative Λ →* k ⊗[k] C.A :=
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A).toMonoidHom.comp t
  obtain ⟨F₀, τ₀', τ₁', h⟩ := TwoChartTorsor.exists_isGluedBy (C := C) (R := k)
    (Points.ofAlgHom k (AddMonoidAlgebra k Λ) (AddMonoidAlgebra.lift k _ Λ s))
  obtain ⟨T₀, ⟨r⟩⟩ := LanglandsSpectral.exists_familyAlong P.torus hσ hc hμ htop F₀
  obtain ⟨e₀, e₁, e, d₀, d₁, d, he, hd, -, -, hed, hdχ⟩ := exists_isFamilyGrading r ν
  obtain ⟨τ₀, hτ₀, -⟩ := r.hom₀.existsUnique_trivialisation hμ τ₀'
  obtain ⟨τ₁, hτ₁, -⟩ := r.hom₁.existsUnique_trivialisation hμ τ₁'
  have h₀ : r.hom.toAlgHom.comp (T₀.ι₀.mapTrivialisation τ₀).toAlgHom =
      (F₀.ι₀.mapTrivialisation τ₀').toAlgHom.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) := by
    change r.hom.toAlgHom.comp (T₀.ι₀.toAlgHom.comp τ₀.toAlgHom) =
      (F₀.ι₀.toAlgHom.comp τ₀'.toAlgHom).comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
    rw [← AlgHom.comp_assoc, r.comm₀, AlgHom.comp_assoc, hτ₀, AlgHom.comp_assoc]
  have h₁ : r.hom.toAlgHom.comp (T₀.ι₁.mapTrivialisation τ₁).toAlgHom =
      (F₀.ι₁.mapTrivialisation τ₁').toAlgHom.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) := by
    change r.hom.toAlgHom.comp (T₀.ι₁.toAlgHom.comp τ₁.toAlgHom) =
      (F₀.ι₁.toAlgHom.comp τ₁'.toAlgHom).comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
    rw [← AlgHom.comp_assoc, r.comm₁, AlgHom.comp_assoc, hτ₁, AlgHom.comp_assoc]
  refine ⟨T₀, F₀, r, e₀, e₁, e, τ₀, τ₁, he, fun a χ h ↦ (hed a).trans (hdχ _ χ h), ?_,
    eq_cellDerivation D hD r.hom h₀ he.isGrading.mem hed hdχ⟩
  refine Eq.trans ?_ (r.hom.translateLeft_eq hμ h₀ h₁ h)
  refine congrArg (translateLeft · _) ?_
  rw [overlapPoint, CellDatum.tor, hD]
  exact Units.ext (WithConv.ext (AlgHom.ext fun _ ↦ rfl))

end SatakeTheory.CoarseFunctor
