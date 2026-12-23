/-
The condition on the level for a group is the modularity of its category.
-/
import Canon.Lemmas.Dichromatic.CrossingValues
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.Lemmas.QuantumInvariant.Proofs.LevelCategory.Existence
import Canon.Lemmas.QuantumInvariant.Proofs.LevelCategory.SimpleObjects
import Canon.Lemmas.TensorCat.TransparentSimple

/-!
# Modularity at a level

For a compact group that is not simply connected the invariant at a level exists only when the
category of the group at this level is modular.  The definition `WRT.Lie.IsLevelValue` asks instead
that no weight of the level but zero is transparent, in terms of coloured Hopf links.  This is the
modularity of the category.

## Main result

* `WRT.Lie.IsLevelValue.isModular_iff`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumInvariant TensorCat
open ReshetikhinTuraev.braidClosureValue

universe v u

namespace WRT.Lie.IsLevelValue

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}
  {L : AddSubgroup (I → ℤ)} {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalCategory 𝒞] [BraidedCategory 𝒞] [RightRigidCategory 𝒞] {θ : 𝟭 𝒞 ≅ 𝟭 𝒞}
  {N : ℕ} {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)} {col : Fin N → I → ℤ} {w₀ : List I}

/-- **The condition on the level is modularity.**  No weight of the level but zero is transparent if
and only if the category of the group at the level is modular. -/
theorem isModular_iff (h : Published3.IsLevelCategory C k L θ) (hmod : IsModule C k ρ col w₀) :
    IsModular C k L ρ col (braiding C ratParam ρ ρ w₀) ↔ TensorCat.IsModular ℂ θ := by
  classical
  have hF := h.isPremodular.1
  have := SimpleClass.finite_of_isFiniteAbelian ℂ 𝒞
  have := IsLocallyFinite.hasFiniteBiproducts ℂ 𝒞
  obtain ⟨e, he, hval⟩ := h.exists_equiv_simpleClass
  obtain ⟨hdim, hval⟩ := hval hmod
  have hopf : ∀ a b : SimpleClass 𝒞, RatFunc.eval (RingHom.id ℂ) (param C k)
      (IsLinkValue.braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀)
        ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) fun j =>
          Pi.single (if j = ReshetikhinTuraev.Component.mk _ 0 then (e b : I → ℤ) else e a) 1) =
        endScalar ℂ (sPairing θ b.out a.out) := fun a b => by
    have hw := hval ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
      fun j => if j = ReshetikhinTuraev.Component.mk _ 0 then b else a
    rw [Dichromatic.colouredTrace_hopfWord, if_pos rfl, if_neg Braid.component_mk_sq_ne] at hw
    refine Eq.trans (congrArg _ (congrArg _ (funext fun j => funext fun μ => ?_))) hw.symm
    by_cases hj : j = ReshetikhinTuraev.Component.mk _ 0
    · rw [if_pos hj, if_pos hj, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    · rw [if_neg hj, if_neg hj, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
  rw [h.isPremodular.isModular_iff_exists_ne]
  constructor
  · intro H X hX hX1
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso X
    obtain ⟨ν, hν, hνL, -, hne⟩ := H _ (e (SimpleClass.mk X)).2.1 (e (SimpleClass.mk X)).2.2
      fun h0 => hX1.false (i.symm ≪≫ ((he _).1 h0).some)
    obtain ⟨b, hb⟩ := e.surjective ⟨ν, hν, hνL⟩
    obtain rfl : (e b : I → ℤ) = ν := congrArg Subtype.val hb
    refine ⟨b.out, inferInstance, fun h1 => hne ?_⟩
    rw [hopf, ← hdim, ← hdim, sPairing_congr θ (Iso.refl _) i, ribbonScalarDim_eq_of_iso ℂ θ i, h1]
  · intro H μ hμ hμL hμ0
    obtain ⟨a, ha⟩ := e.surjective ⟨μ, hμ, hμL⟩
    obtain rfl : (e a : I → ℤ) = μ := congrArg Subtype.val ha
    obtain ⟨Y, hY, hne⟩ := H a.out inferInstance ⟨fun i => hμ0 ((he a).2 ⟨i⟩)⟩
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso Y
    refine ⟨_, (e (SimpleClass.mk Y)).2.1, (e (SimpleClass.mk Y)).2.2, fun h0 => hne ?_,
      fun h1 => hne ?_⟩
    · have j := i.symm ≪≫ ((he _).1 h0).some
      have h1 : ribbonScalarDim ℂ θ (𝟙_ 𝒞) = 1 := by
        rw [ribbonScalarDim, ribbonDim_unit θ h.isPremodular.2.1.app_unit,
          endScalar_id ℂ (id_ne_zero_of_bijective_algebraMap hF.unit_end)]
      rw [sPairing_congr θ j (Iso.refl _), ribbonScalarDim_eq_of_iso ℂ θ j, sPairing_unit_left, h1,
        one_mul, ribbonScalarDim]
    · rw [hopf, ← hdim, ← hdim, sPairing_congr θ i (Iso.refl _),
        ribbonScalarDim_eq_of_iso ℂ θ i] at h1
      exact h1

end WRT.Lie.IsLevelValue

end
