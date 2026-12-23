import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.MainEquivalence.Covectors.TorsorDerivations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.AdjointRows

/-!
# Derivations of a trivial torsor

A trivialisation of a torsor identifies its derivations over the base with the tangent vectors at
the unit of the group, with values in the functions on the base.

## Main definitions

* `SatakeTheory.CoarseFunctor.leftDerivation`: the derivation of a tangent vector.

## Main results

* `SatakeTheory.CoarseFunctor.leftDerivation_translateLeft`: change of the trivialisation.
* `SatakeTheory.CoarseFunctor.leftDerivation_commutator`: commutators.
-/

noncomputable section

open TensorProduct WithConv TrivSqZeroExt
open HopfAlgebra
open HopfAlgebra.AffineTorsor (unit translateLeft homPoint)

universe u

namespace HopfAlgebra

variable {k H R S : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]

/-- Composition with a map of algebras, on the convolution algebras. -/
def convMap (φ : R →ₐ[k] S) : WithConv (H →ₗ[k] R) →ₐ[k] WithConv (H →ₗ[k] S) :=
  .ofLinearMap
    { toFun := fun f ↦ toConv (φ.toLinearMap ∘ₗ f.ofConv)
      map_add' := fun _ _ ↦ WithConv.ext (LinearMap.ext fun _ ↦ map_add φ _ _)
      map_smul' := fun _ _ ↦ WithConv.ext (LinearMap.ext fun _ ↦ map_smul φ _ _) }
    (WithConv.ext (LinearMap.ext fun _ ↦ φ.commutes _))
    fun f g ↦ congrArg toConv (LinearMap.algHom_comp_convMul_distrib φ f g)

@[simp]
theorem convMap_apply (φ : R →ₐ[k] S) (f : WithConv (H →ₗ[k] R)) (a : H) :
    (convMap φ f).ofConv a = φ (f.ofConv a) := rfl

/-- The adjoint action on tangent vectors is conjugation for the convolution product. -/
theorem toConv_tangentAdjoint_mul (g : Points k H R) (v : tangentSpace k H R) :
    toConv (tangentAdjoint g v).1 * g.toConvForm = g.toConvForm * toConv v.1 := by
  have h := congrArg Points.toConvForm
    (mul_inv_eq_iff_eq_mul.1 (tangentPoint_tangentAdjoint g v).symm)
  rw [Points.toConvForm_mul, Points.toConvForm_mul] at h
  refine WithConv.ext (LinearMap.ext fun a ↦ ?_)
  have h := congrArg (fun f ↦ (f.ofConv a).snd) h.symm
  simp only [LinearMap.convMul_apply] at h ⊢
  refine Eq.trans ?_ (h.trans ?_) <;>
  induction Coalgebra.comul (R := k) a with
  | zero => simp
  | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy]
  | tmul x y =>
    simp [Points.toConvForm, toAlgHom_tangentPoint, Points.toAlgHom_pointsMap, mul_comm]

end HopfAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- Vertical derivations are linear over the base. -/
theorem comp_convMap_mul {η : Module.End k P} (h : η ∈ verticalDerivations P)
    (v : WithConv (H →ₗ[k] B)) (f : WithConv (H →ₗ[k] P)) :
    toConv (η ∘ₗ (convMap P.baseMap v * f).ofConv) =
      convMap P.baseMap v * toConv (η ∘ₗ f.ofConv) := by
  refine WithConv.ext (LinearMap.ext fun a ↦ ?_)
  simp only [LinearMap.convMul_apply, LinearMap.comp_apply]
  induction Coalgebra.comul (R := k) a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [h.leibniz, h.apply_algebraMap]

variable (σ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) P)

/-- The translation of a trivialisation by the point of a tangent vector. -/
theorem translateLeft_tangentPoint_apply (v : tangentSpace k H B) (a : H) :
    (translateLeft (tangentPoint v) (P.dualHom.mapTrivialisation σ)).toAlgHom a =
      P.dualHom.toAlgHom (σ.toAlgHom a) +
        algebraMap (DualNumber B) P.dualTarget (inr 1) * P.dualHom.toAlgHom
          ((convMap P.baseMap (toConv v.1) * toConv σ.toAlgHom.toLinearMap).ofConv a) := by
  have h₁ : (translateLeft (tangentPoint v) (P.dualHom.mapTrivialisation σ)).toAlgHom a =
    (toConv (P.dualTarget.baseMap.comp (tangentAlgHom v)) *
      toConv (P.dualHom.toAlgHom.comp σ.toAlgHom)).ofConv a := rfl
  have h₂ : σ.toAlgHom a = ((1 : WithConv (H →ₗ[k] P)) *
    toConv σ.toAlgHom.toLinearMap).ofConv a := by rw [one_mul]; rfl
  rw [h₁, h₂, AlgHom.convMul_apply, LinearMap.convMul_apply, LinearMap.convMul_apply]
  induction Coalgebra.comul (R := k) a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]; abel
  | tmul x y =>
    have : tangentAlgHom v x = algebraMap k _ (Coalgebra.counit x) + inr 1 * inl (v.1 x) := by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
    refine Eq.trans (b := algebraMap (DualNumber B) P.dualTarget (tangentAlgHom v x) *
      P.dualHom.toAlgHom (σ.toAlgHom y)) (by simp) ?_
    rw [this, map_add, map_mul, add_mul, mul_assoc]
    refine congrArg₂ (· + ·) ?_ (congrArg (_ * ·) ?_)
    · rw [← IsScalarTower.algebraMap_apply k (DualNumber B) P.dualTarget]
      simp
    · simp [P.dualHom.map_algebraMap]

/-- Each tangent vector at the unit gives a derivation of a torsor with a trivialisation. -/
theorem exists_leftDerivation (v : tangentSpace k H B) : ∃ η ∈ verticalDerivations P,
    toConv (η ∘ₗ σ.toAlgHom.toLinearMap) =
      convMap P.baseMap (toConv v.1) * toConv σ.toAlgHom.toLinearMap := by
  have hD := isDualBase_dualNumber k B
  obtain ⟨p, hp, hp', hdec⟩ := hD.exists_part P.dualHom P.dualRetract P.dualRetract_dualHom
  let F := translateLeft (tangentPoint v) (P.dualHom.mapTrivialisation σ)
  have hF : ∀ a, F.toAlgHom a = _ := translateLeft_tangentPoint_apply σ v
  have hred (a : H) : P.dualRetract.toAlgHom (F.toAlgHom a) = σ.toAlgHom a := by
    rw [hF, map_add, map_mul, P.dualRetract_dualHom, P.dualRetract.map_algebraMap]
    simp
  have h := hD.isTorsorDerivation P.dualHom hp hp' hdec F hred
  obtain ⟨η, hη, hσ⟩ := h.exists_extend_along σ (e := AffineTorsor.Hom.id P) (d' := 0)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (by simp) fun b ↦ by
      simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl']
  refine ⟨η, hη, WithConv.ext (LinearMap.ext fun a ↦ (hσ a).trans ?_)⟩
  refine hD.eq_of_epsilon_mul_eq P.dualHom (add_left_cancel
    (a := P.dualHom.toAlgHom (σ.toAlgHom a)) (Eq.trans ?_ (hF a)))
  exact (congrArg (P.dualHom.toAlgHom · + _) (hred a).symm).trans (hdec (F.toAlgHom a)).symm

/-- Every derivation over the base is that of a tangent vector. -/
theorem exists_tangent_of_mem_verticalDerivations {η : Module.End k P}
    (hη : η ∈ verticalDerivations P) : ∃ v : tangentSpace k H B,
    toConv (η ∘ₗ σ.toAlgHom.toLinearMap) =
      convMap P.baseMap (toConv v.1) * toConv σ.toAlgHom.toLinearMap := by
  have hD := isDualBase_dualNumber k B
  have h : IsTorsorDerivation σ 0 (η ∘ₗ σ.toAlgHom.toLinearMap) :=
    ⟨fun a b ↦ by simp [hη.leibniz], hη.isEquivariant.comp σ.isEquivariant, fun b ↦
      (congrArg η (σ.map_algebraMap b)).trans (hη.apply_algebraMap _)⟩
  obtain ⟨F, hF⟩ := hD.exists_hom P.dualHom h (v := Algebra.ofId k (DualNumber B)) fun b ↦ by
    simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl']
  obtain ⟨g, hg, -⟩ := AffineTorsor.existsUnique_translateLeft_eq (P.dualHom.mapTrivialisation σ) F
  have h₁ : P.dualRetract.mapTrivialisation F = σ := AffineTorsor.Hom.ext <| AlgHom.ext fun a ↦ by
    refine (congrArg P.dualRetract.toAlgHom (hF a)).trans ?_
    rw [map_add, map_mul, P.dualRetract_dualHom, P.dualRetract.map_algebraMap]
    simp
  have h₂ : P.dualRetract.mapTrivialisation (P.dualHom.mapTrivialisation σ) = σ :=
    AffineTorsor.Hom.ext <| AlgHom.ext fun a ↦ P.dualRetract_dualHom _
  obtain ⟨v, rfl⟩ := exists_tangentPoint_eq (g := g) <|
    (AffineTorsor.existsUnique_translateLeft_eq σ σ).unique (by
      rw [← hg, P.dualRetract.mapTrivialisation_translateLeft, h₂] at h₁
      exact h₁) (AffineTorsor.translateLeft_one σ)
  refine ⟨v, WithConv.ext (LinearMap.ext fun a ↦ hD.eq_of_epsilon_mul_eq P.dualHom ?_)⟩
  refine add_left_cancel (a := P.dualHom.toAlgHom (σ.toAlgHom a)) ((hF a).symm.trans ?_)
  rw [← hg]
  exact translateLeft_tangentPoint_apply σ v a

variable {σ} in
/-- Derivations over the base are determined on a trivialisation. -/
theorem eq_of_toConv_comp_eq {η η' : Module.End k P} (hη : η ∈ verticalDerivations P)
    (hη' : η' ∈ verticalDerivations P) (h : toConv (η ∘ₗ σ.toAlgHom.toLinearMap) =
      toConv (η' ∘ₗ σ.toAlgHom.toLinearMap)) : η = η' :=
  IsTorsorDerivation.ext_of_apply σ hη hη' fun a ↦ LinearMap.congr_fun (congrArg ofConv h) a

variable {σ} in
/-- Maps to the functions on the base are determined after a trivialisation. -/
theorem eq_of_convMap_mul_eq {v w : WithConv (H →ₗ[k] B)}
    (h : convMap P.baseMap v * toConv σ.toAlgHom.toLinearMap =
      convMap P.baseMap w * toConv σ.toAlgHom.toLinearMap) : v = w := by
  have h₁ : toConv σ.toAlgHom.toLinearMap * ((homPoint σ)⁻¹).toConvForm = 1 := by
    rw [← Points.toConvForm_one, ← mul_inv_cancel (homPoint σ), Points.toConvForm_mul]
    rfl
  have h₂ := congrArg (· * ((homPoint σ)⁻¹).toConvForm) h
  simp only [mul_assoc, h₁, mul_one] at h₂
  exact WithConv.ext (LinearMap.ext fun a ↦
    P.injective_baseMap (LinearMap.congr_fun (congrArg ofConv h₂) a))

/-- **The derivations of a torsor over its base** are the tangent vectors at the unit with values in
the functions on the base, if the torsor has a trivialisation. -/
def leftDerivation : tangentSpace k H B ≃ₗ[k] verticalDerivations P :=
  have hs (v : tangentSpace k H B) := (exists_leftDerivation σ v).choose_spec
  .ofBijective
    { toFun := fun v ↦ ⟨(exists_leftDerivation σ v).choose, (hs v).1⟩
      map_add' := fun v w ↦ Subtype.ext <|
        eq_of_toConv_comp_eq (hs _).1 (add_mem (hs v).1 (hs w).1) <| by
          refine (hs _).2.trans (.trans ?_ (congrArg₂ (· + ·) (hs v).2 (hs w).2).symm)
          rw [← add_mul, ← map_add]
          rfl
      map_smul' := fun c v ↦ Subtype.ext <|
        eq_of_toConv_comp_eq (hs _).1 (Submodule.smul_mem _ c (hs v).1) <| by
          refine (hs _).2.trans (.trans ?_ (congrArg (c • ·) (hs v).2).symm)
          rw [← smul_mul_assoc, ← map_smul]
          rfl }
    ⟨fun v w h ↦ Subtype.ext (congrArg ofConv (eq_of_convMap_mul_eq ((hs v).2.symm.trans ((congrArg
      (fun η : verticalDerivations P ↦ toConv (η.1 ∘ₗ σ.toAlgHom.toLinearMap)) h).trans
        (hs w).2)))), fun η ↦ (exists_tangent_of_mem_verticalDerivations σ η.2).imp fun v hv ↦
          Subtype.ext (eq_of_toConv_comp_eq (hs v).1 η.2 ((hs v).2.trans hv.symm))⟩

/-- The values of the derivation of a tangent vector. -/
theorem toConv_leftDerivation_comp (v : tangentSpace k H B) :
    toConv ((leftDerivation σ v).1 ∘ₗ σ.toAlgHom.toLinearMap) =
      convMap P.baseMap (toConv v.1) * toConv σ.toAlgHom.toLinearMap :=
  (exists_leftDerivation σ v).choose_spec.2

/-- Maps of torsors carry derivations of tangent vectors to those of their images. -/
theorem apply_leftDerivation {ψ : B →ₐ[k] B'} (f : AffineTorsor.Hom ψ P P')
    (v : tangentSpace k H B) (a : P) : f.toAlgHom ((leftDerivation σ v).1 a) =
      (leftDerivation (f.mapTrivialisation σ) (tangentBaseChange ψ v)).1 (f.toAlgHom a) := by
  have h₁ := IsTorsorDerivation.postcomp (g' := f) (e := f) (fun _ ↦ rfl) (leftDerivation σ v).2
  have h₂ := IsTorsorDerivation.precomp (g := f) (e := f) (fun _ ↦ rfl)
    (leftDerivation (f.mapTrivialisation σ) (tangentBaseChange ψ v)).2
  rw [LinearMap.comp_zero] at h₁
  rw [LinearMap.zero_comp] at h₂
  refine LinearMap.congr_fun (IsTorsorDerivation.ext_of_apply σ h₁ h₂ fun a ↦ ?_) a
  refine (congrArg (fun g ↦ f.toAlgHom (g.ofConv a)) (toConv_leftDerivation_comp σ v)).trans ?_
  refine .trans ?_ (congrArg (fun g ↦ g.ofConv a)
    (toConv_leftDerivation_comp (f.mapTrivialisation σ) (tangentBaseChange ψ v))).symm
  rw [← convMap_apply, map_mul]
  have hf : convMap f.toAlgHom (convMap P.baseMap (toConv v.1)) = convMap P'.baseMap
    (toConv (tangentBaseChange ψ v).1) := WithConv.ext (LinearMap.ext fun _ ↦ f.map_algebraMap _)
  rw [hf]
  rfl

/-- **The derivation of a tangent vector for another trivialisation.** -/
theorem leftDerivation_translateLeft (g : Points k H B) (v : tangentSpace k H B) :
    leftDerivation (translateLeft g σ) (tangentAdjoint g v) = leftDerivation σ v := by
  refine Subtype.ext (eq_of_toConv_comp_eq (σ := translateLeft g σ) (Subtype.property _)
    (Subtype.property _) ((toConv_leftDerivation_comp _ _).trans ?_))
  have h₁ : toConv (translateLeft g σ).toAlgHom.toLinearMap =
    convMap P.baseMap g.toConvForm * toConv σ.toAlgHom.toLinearMap := rfl
  refine Eq.trans ?_ (comp_convMap_mul (leftDerivation σ v).2 g.toConvForm
    (toConv σ.toAlgHom.toLinearMap)).symm
  refine Eq.trans ?_ (congrArg _ (toConv_leftDerivation_comp σ v)).symm
  rw [h₁, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, toConv_tangentAdjoint_mul]

/-- **Commutators** of derivations are opposite to those of tangent vectors. -/
theorem leftDerivation_commutator {u v w : tangentSpace k H B}
    (h : toConv w.1 * toConv v.1 - toConv v.1 * toConv w.1 = toConv u.1) :
    (leftDerivation σ v).1 ∘ₗ (leftDerivation σ w).1 -
      (leftDerivation σ w).1 ∘ₗ (leftDerivation σ v).1 = (leftDerivation σ u).1 := by
  have h₁ := IsTorsorDerivation.lie (g := AffineTorsor.Hom.id P) (fun _ ↦ rfl)
    (leftDerivation σ v).2 (leftDerivation σ w).2
  rw [LinearMap.comp_zero, sub_zero] at h₁
  have h₂ (v w : tangentSpace k H B) : toConv ((leftDerivation σ v).1 ∘ₗ
      (leftDerivation σ w).1 ∘ₗ σ.toAlgHom.toLinearMap) =
        convMap P.baseMap (toConv w.1 * toConv v.1) * toConv σ.toAlgHom.toLinearMap := by
    have := comp_convMap_mul (leftDerivation σ v).2 (toConv w.1) (toConv σ.toAlgHom.toLinearMap)
    rw [← toConv_leftDerivation_comp] at this
    refine this.trans ((congrArg _ (toConv_leftDerivation_comp σ v)).trans ?_)
    rw [map_mul, mul_assoc]
  refine eq_of_toConv_comp_eq (σ := σ) h₁ (leftDerivation σ u).2 ?_
  refine (congrArg₂ (· - ·) (h₂ v w) (h₂ w v)).trans ?_
  rw [toConv_leftDerivation_comp, ← sub_mul, ← map_sub, h]

end SatakeTheory.CoarseFunctor
