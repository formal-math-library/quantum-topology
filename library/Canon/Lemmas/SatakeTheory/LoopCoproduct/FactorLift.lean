/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.PairTransport
import Canon.Lemmas.SatakeTheory.PairData.Readings

/-!
# Lifts to the family of one object

The family of an object on a window times the line restricts to the object at one point and to
classes of the object at another one. The transport of the pair of the object with the unit gives
classes of this family that restrict to the classes at the second point, and at the first one to the
inverse images of the classes of the object to the loops.

## Main results

* `LanglandsSatake.PairTransport.exists_lift`
* `SatakeTheory.IsPairReading.exists_lift`: on windows, from a reading of the pair.
-/

universe w v v' v'' u u' u'' t

open CategoryTheory Limits Abelian MonoidalCategory LanglandsSatake LanglandsSatake.PairingWindows
open scoped TensorProduct

noncomputable section

namespace LanglandsSatake

variable {K : Type t} [Field K] {HA : Type*} [AddCommGroup HA] [Module K HA] {Q₀ : Type*}
  [AddCommGroup Q₀] [Module K Q₀] [FiniteDimensional K HA] {T : FactorTransport.{t, w} K HA Q₀}
  {HU : Type*} [AddCommGroup HU] [Module K HU] [FiniteDimensional K HU]
  {PU : Type*} [AddCommGroup PU] [Module K PU] {VU : Type*} [AddCommGroup VU] [Module K VU]
  [FiniteDimensional K VU] {boxU : Q₀ ⊗[K] HU →ₗ[K] PU} {jU : VU →ₗ[K] PU}

/-- **Lifts to the family of one object**, from the transport of its pair with a line. -/
theorem PairTransport.exists_lift (SU : PairTransport T boxU jU) (one : HU)
    (hone : Function.Bijective fun r : K => r • one) (ρ : VU ≃ₗ[K] HA) (lA : HA →ₗ[K] Q₀)
    (hlift : ∀ x, jU (ρ.symm x) = boxU (lA x ⊗ₜ one))
    (hcancel : Function.Injective fun q => boxU (q ⊗ₜ one)) :
    ∃ ξ : HA →ₗ[K] T.classes, T.res₁ ∘ₗ ξ = T.source ∧ (T.res₀ ∘ₗ ξ).range = lA.range := by
  let ι : K ≃ₗ[K] HU := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K HU one) hone
  let τ : HA ≃ₗ[K] HA ⊗[K] HU := (TensorProduct.rid K HA).symm ≪≫ₗ ι.lTensor HA
  have hτ : ∀ x, τ x = x ⊗ₜ one := fun x => by
    have hι : ι 1 = one := one_smul K one
    simp [τ, hι]
  let iS := SU.box ∘ₗ (TensorProduct.mk K T.classes HU).flip (SU.sign.symm one)
  let i₀ := boxU ∘ₗ (TensorProduct.mk K Q₀ HU).flip one
  let i₁ := SU.box₁ ∘ₗ (TensorProduct.mk K T.generic HU).flip one
  have hR₀ : SU.res₀ ∘ₗ iS = i₀ ∘ₗ T.res₀ := LinearMap.ext fun x => by
    refine (LinearMap.congr_fun SU.res₀_box (x ⊗ₜ SU.sign.symm one)).trans ?_
    simp [i₀]
  have hR₁ : SU.res₁ ∘ₗ iS = i₁ ∘ₗ T.res₁ := LinearMap.ext fun x => by
    refine (LinearMap.congr_fun SU.res₁_box (x ⊗ₜ SU.sign.symm one)).trans ?_
    simp [i₁]
  obtain ⟨hU, hUimage⟩ := SU.conditions
  have hj₁ : SU.box₁ ∘ₗ T.source.rTensor HU ∘ₗ τ.toLinearMap =
      i₁ ∘ₗ T.source ∘ₗ (LinearEquiv.refl K HA).toLinearMap := LinearMap.ext fun x => by
    simp [i₁, hτ]
  rw [← LinearMap.range_comp_of_range_eq_top (SU.box₁ ∘ₗ T.source.rTensor HU) τ.range,
    LinearMap.comp_assoc, hj₁] at hUimage
  exact (lift_conditions_of_unit iS i₀ i₁ hcancel SU.res₁_injective
    T.res₁_surjective hR₀ hR₁ ρ (LinearEquiv.refl K HA)
    (LinearMap.ext fun v => by simpa [i₀] using hlift (ρ v)) rfl hU hUimage).2

end LanglandsSatake

namespace SatakeTheory

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)]
  {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k} {space : ℕ → ℕ → V} {obj : C → ∀ a b, M (space a b)}
  {mult : MultFamily E space} {psi : PsiFamily mult obj}
  {bottom : ∀ A b, F.obj A →ₗ[k] ∀ n,
    Ext.{w} ((Φ.pull (U.terminal.from (space 0 b))).obj U.O) (obj A 0 b) n}
  {hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  {h : IsAssociativeMult N mult} {he : IsEvenFamily psi} {hn : IsNaturalFamily hom psi}
  {ha : IsAssociativeFamily hom h psi} {A : C} {a b : ℕ}
  {R : FactorTransport.{t, w} k (F.obj A)
      (∀ n, Ext.{w} ((Φ.pull (U.terminal.from (space a b))).obj U.O) (obj A a b) n)}
  {r : F.obj (A ⊗ 𝟙_ C) → F.obj A ⊗[k] F.obj (𝟙_ C)}

/-- **The inverse images of the classes of an object to the loops extend to its family**, with the
classes of the object at the second point. -/
theorem IsPairReading.exists_lift [∀ A, FiniteDimensional k (F.obj A)]
    (hr : IsPairReading bottom h he hn ha (B := 𝟙_ C) R r) {one : F.obj (𝟙_ C)}
    (hone : Function.Bijective fun r : k => r • one)
    (lA : F.obj A →ₗ[k] ∀ n, Ext.{w} ((Φ.pull (U.terminal.from (space a b))).obj U.O) (obj A a b) n)
    (hlift : ∀ x, (ofFamilies U mult hom h psi he hn ha).pair k A (𝟙_ C) 0 a b
        (bottom (A ⊗ 𝟙_ C) b ((F.map (ρ_ A).inv).hom x)) =
      (ofFamilies U mult hom h psi he hn ha).box k A (𝟙_ C) 0 a b (lA x) (bottom (𝟙_ C) a one))
    (hcancel : Function.Injective fun x =>
      (ofFamilies U mult hom h psi he hn ha).box k A (𝟙_ C) 0 a b
      x (bottom (𝟙_ C) a one)) :
    ∃ ξ : F.obj A →ₗ[k] R.classes, R.res₁ ∘ₗ ξ = R.source ∧ (R.res₀ ∘ₗ ξ).range = lA.range := by
  obtain ⟨S, -, -⟩ := hr
  exact S.exists_lift one hone (F.mapIso (ρ_ A)).toLinearEquiv lA hlift hcancel

end SatakeTheory

end
