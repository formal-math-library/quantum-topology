import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.FormsCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.HochschildSerre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.PullbackForms
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Exactness of forms on constant Lie algebras

Let a Lie–Rinehart ring `L` over `S` arise by extension of scalars from a Lie–Rinehart ring `G` over
`k`, for example a constant Lie algebra.  Forms on `L` and on `G` with values in the same flat
connection have the same cohomology, so exactness for `L` gives exactness for `G` and, over a field
of characteristic zero, for the product of `G` with another Lie ring.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.acyclic_forms_of_isBaseChange`
* `SatakeTheory.CoarseFunctor.Fibres.acyclic_forms_prod`
-/

universe u v w

noncomputable section

open ClassicalLanglands ClassicalLanglands.DeRhamForm

namespace SatakeTheory.CoarseFunctor.Fibres

section BaseChange

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] {G L N N' : Type*} [LieRing G]
  [Module k G] [Module.Finite k G] [Module.Free k G] [LieRingModule G k] [LieRinehartRing k G]
  [LieRing L] [Module S L] [Module k L] [IsScalarTower k S L] [LieRingModule L S]
  [LieRinehartRing S L] [AddCommGroup N] [Module S N] [Module k N] [IsScalarTower k S N]
  [LieRingModule L N] [IsFlatConnection S L N] [AddCommGroup N'] [Module k N'] [LieRingModule G N']
  [IsFlatConnection k G N'] {γ : G →ₗ[k] L} (hγ : IsBaseChange S γ)
  (hlie : ∀ x y, γ ⁅x, y⁆ = ⁅γ x, γ y⁆) (j : N ≃ₗ[k] N') (hj : ∀ x n, j ⁅γ x, n⁆ = ⁅x, j n⁆)

include hγ hlie hj

/-- **Exactness of forms on an extension of scalars** gives exactness over the smaller ring. -/
theorem acyclic_forms_of_isBaseChange (h : (formsComplex S ℤ L N).Acyclic) :
    (formsComplex k ℤ G N').Acyclic := by
  let b := (Module.Free.chooseBasis k G).reindex (Fintype.equivFin _)
  have hb := hγ.basis_apply b
  have hsurj (p : ℕ) (θ : G [⋀^Fin p]→ₗ[k] N') :
      ∃ η, Spencer.pullbackForm γ j.toLinearMap p η = θ :=
    ⟨extendForm j.symm.toLinearMap b (hγ.basis b) θ, AlternatingMap.ext fun v => by
      simp [extendForm_apply γ j.symm.toLinearMap b (hγ.basis b) hb θ v]⟩
  have hinj (p : ℕ) (η : L [⋀^Fin p]→ₗ[S] N)
      (h : Spencer.pullbackForm γ j.toLinearMap p η = 0) : η = 0 :=
    eq_of_pullForm_eq γ b (hγ.basis b) hb fun v =>
      j.injective ((DFunLike.congr_fun h v).trans (map_zero j).symm)
  have hd (p : ℕ) (η : L [⋀^Fin p]→ₗ[S] N) :
      diff p (Spencer.pullbackForm γ j.toLinearMap p η) = 0 ↔ diff p η = 0 := by
    rw [Spencer.diff_pullbackForm hlie hj]
    exact ⟨hinj _ _, fun h => by rw [h, map_zero]⟩
  rw [acyclic_forms_iff] at h ⊢
  refine ⟨fun θ hθ => ?_, fun p θ hθ => ?_⟩
  · obtain ⟨η, rfl⟩ := hsurj 0 θ
    rw [h.1 η ((hd 0 η).1 hθ), map_zero]
  · obtain ⟨η, rfl⟩ := hsurj (p + 1) θ
    obtain ⟨ζ, rfl⟩ := h.2 p η ((hd _ η).1 hθ)
    exact ⟨_, Spencer.diff_pullbackForm hlie hj p ζ⟩

end BaseChange

section Product

/-- A module over a product of Lie rings as one over the product in the other order. -/
abbrev swapLieRingModule (G H N : Type*) [LieRing G] [LieRing H] [AddCommGroup N]
    [LieRingModule (G × H) N] : LieRingModule (H × G) N where
  bracket x n := ⁅x.swap, n⁆
  add_lie x y := add_lie x.swap y.swap
  lie_add x := lie_add x.swap
  leibniz_lie x y := leibniz_lie x.swap y.swap

variable {k G H N : Type*} [Field k] [CharZero k] [LieRing G] [Module k G] [Module.Finite k G]
  [LieRing H] [Module k H] [Module.Finite k H] [LieRingModule (G × H) k] [LieRinehartRing k (G × H)]
  [LieRingModule G k] [LieRinehartRing k G] [AddCommGroup N] [Module k N] [LieRingModule (G × H) N]
  [IsFlatConnection k (G × H) N] [LieRingModule G N] [IsFlatConnection k G N]

/-- **Exactness of forms on the first factor** gives exactness on the product. -/
theorem acyclic_forms_prod (h₀ : ∀ (x : G) (a : k), ⁅x, a⁆ = 0)
    (hN : ∀ (x : G) (n : N), ⁅x, n⁆ = ⁅((x, 0) : G × H), n⁆)
    (h : (formsComplex k ℤ G N).Acyclic) : (formsComplex k ℤ (G × H) N).Acyclic := by
  let _ := swapLieRingModule G H k
  let _ := swapLieRingModule G H N
  have : LieRinehartRing k (H × G) :=
    { lie_smul_eq_mul' := fun a b x => LieRinehartRing.lie_smul_eq_mul' a b x.swap
      leibniz_mul_right' := fun x => LieRinehartRing.leibniz_mul_right' x.swap
      leibniz_smul_right' := fun x y a =>
        congrArg Prod.swap (LieRinehartRing.leibniz_smul_right' x.swap y.swap a) }
  have : IsFlatConnection k (H × G) N :=
    { smul_lie := fun a x => IsFlatConnection.smul_lie a x.swap
      lie_smul := fun x => IsFlatConnection.lie_smul x.swap }
  rw [acyclic_forms_iff] at h
  refine acyclic_forms_of_isBaseChange (γ := (LinearEquiv.prodComm k G H).toLinearMap)
    (.ofEquiv _) (fun _ _ => rfl) (LinearEquiv.refl k N) (fun _ _ => rfl)
    (acyclic_forms_iff.2 (Spencer.exact_prod (G := H) (H := G) hN h₀ h.2 h.1))

end Product

end SatakeTheory.CoarseFunctor.Fibres
