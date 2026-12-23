/-
Blocks at three points as forms of three vectors.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Reciprocity
import Canon.Lemmas.ConformalBlock.GenusZero.TwoPoint

/-!
# Blocks at three points

A form on the tensor product of three modules is a form of three vectors, and the invariance of a
block is the sum of three terms.

## Main definitions

* `CFT.Propagation.threePointForm`: a form read on three vectors.
* `CFT.Propagation.ofThreePoint`: the form with given values.

## Main results

* `CFT.Propagation.mem_conformalBlocks_iff_threePointForm`: invariance.
* `CFT.Propagation.eq_zero_of_threePointForm_eq_zero`: two generating vectors may be fixed.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open Function LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CFT.Propagation

section Forms

variable {H : Option (Option Unit) → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]

/-- Two vectors at the points `some none` and `some (some ())` as a tensor. -/
def pairTensor : H (some none) →ₗ[ℂ] H (some (some ())) →ₗ[ℂ] ⨂[ℂ] j, H (some j) :=
  (insertNone (H := fun j => H (some j))).compl₂
    (PiTensorProduct.subsingletonEquiv (R := ℂ)
      (s := fun i => H (some (some i))) ()).symm.toLinearMap

/-- **A form read on three vectors.** -/
def threePointForm : Module.Dual ℂ (⨂[ℂ] j, H j) →ₗ[ℂ]
    (H none →ₗ[ℂ] H (some none) →ₗ[ℂ] H (some (some ())) →ₗ[ℂ] ℂ) where
  toFun ψ :=
    { toFun := fun m => pairTensor.compr₂ (ψ ∘ₗ insertNone m)
      map_add' := fun m m' => LinearMap.ext₂ fun a w => by simp
      map_smul' := fun r m => LinearMap.ext₂ fun a w => by simp }
  map_add' ψ ψ' := rfl
  map_smul' r ψ := rfl

/-- The value at three vectors. -/
theorem threePointForm_apply (ψ : Module.Dual ℂ (⨂[ℂ] j, H j)) (m : H none) (a : H (some none))
    (w : H (some (some ()))) :
    threePointForm ψ m a w = ψ (insertNone m (pairTensor a w)) := rfl

/-- The form with given values on three vectors. -/
def ofThreePoint (T : H none →ₗ[ℂ] H (some none) →ₗ[ℂ] H (some (some ())) →ₗ[ℂ] ℂ) :
    Module.Dual ℂ (⨂[ℂ] j, H j) :=
  ofPartial
    { toFun := fun m => ofPartial (H := fun j => H (some j))
        { toFun := fun a => T m a ∘ₗ
            (PiTensorProduct.subsingletonEquiv (R := ℂ)
              (s := fun i => H (some (some i))) ()).toLinearMap
          map_add' := fun a a' => LinearMap.ext fun t => by simp
          map_smul' := fun r a => LinearMap.ext fun t => by simp }
      map_add' := fun m m' => ext_insertNone (H := fun j => H (some j)) fun a t => by
        rw [LinearMap.add_apply, ← LinearMap.compr₂_apply, ← LinearMap.compr₂_apply,
          ← LinearMap.compr₂_apply, ofPartial_insertNone, ofPartial_insertNone,
          ofPartial_insertNone]
        simp
      map_smul' := fun r m => ext_insertNone (H := fun j => H (some j)) fun a t => by
        rw [RingHom.id_apply, LinearMap.smul_apply, ← LinearMap.compr₂_apply,
          ← LinearMap.compr₂_apply, ofPartial_insertNone, ofPartial_insertNone]
        simp }

/-- The form with given values has them. -/
theorem threePointForm_ofThreePoint
    (T : H none →ₗ[ℂ] H (some none) →ₗ[ℂ] H (some (some ())) →ₗ[ℂ] ℂ) :
    threePointForm (ofThreePoint T) = T := by
  refine LinearMap.ext fun m => LinearMap.ext₂ fun a w => ?_
  rw [threePointForm_apply, ← LinearMap.compr₂_apply, ofThreePoint, ofPartial_insertNone]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, pairTensor, LinearMap.compl₂_apply]
  rw [← LinearMap.compr₂_apply, ofPartial_insertNone]
  simp

/-- A form is determined by its values on three vectors. -/
theorem threePointForm_injective : Injective (threePointForm (H := H)) := by
  intro ψ ψ' h
  refine ext_insertNone fun m t => ?_
  refine LinearMap.congr_fun (ext_insertNone (H := fun j => H (some j))
    (ψ := ψ ∘ₗ insertNone m) (ψ' := ψ' ∘ₗ insertNone m) fun a u => ?_) t
  obtain ⟨w, rfl⟩ :=
    (PiTensorProduct.subsingletonEquiv (R := ℂ)
      (s := fun i => H (some (some i))) ()).symm.surjective u
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h m) a) w

end Forms

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {H : Option (Option Unit) → Type*} [∀ j, AddCommGroup (H j)]
  [∀ j, Module ℂ (H j)] {P : InsertionData X (Option (Option Unit))}
  {ρ : ∀ j, AffineLaurent.LevelModule hκ hκs ℓ (H j)}

omit [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] in
/-- A tuple acts at each of the three vectors. -/
theorem apply_tupleAction_triple (ψ : Module.Dual ℂ (⨂[ℂ] j, H j))
    (c : Option (Option Unit) → LaurentSeries ℂ) (x : g) (m : H none) (a : H (some none))
    (w : H (some (some ()))) :
    ψ (tupleAction ρ c x (insertNone m (pairTensor a w))) =
      threePointForm ψ (op (ρ none) (c none) x m) a w +
        (threePointForm ψ m (op (ρ (some none)) (c (some none)) x a) w +
          threePointForm ψ m a (op (ρ (some (some ()))) (c (some (some ()))) x w)) := by
  rw [tupleAction_insertNone, map_add, threePointForm_apply, threePointForm_apply,
    threePointForm_apply]
  refine congrArg _ ?_
  rw [← map_add ψ, ← map_add (insertNone m)]
  simp only [pairTensor, LinearMap.compl₂_apply]
  rw [tupleAction_insertNone (fun j => ρ (some j))]
  refine congrArg (fun t => ψ (insertNone m (_ + insertNone a t))) ?_
  exact (LinearEquiv.eq_symm_apply _).2
    ((subsingletonEquiv_tupleAction (fun i => ρ (some (some i))) _ x _).trans
      (by rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]))

/-- **Blocks at three points**: the three terms of each function sum to zero. -/
theorem mem_conformalBlocks_iff_threePointForm {ψ : Module.Dual ℂ (⨂[ℂ] j, H j)} :
    ψ ∈ conformalBlocks P ρ ↔ ∀ c ∈ P.expansions, ∀ x m a w,
      threePointForm ψ (op (ρ none) (c none) x m) a w +
        (threePointForm ψ m (op (ρ (some none)) (c (some none)) x a) w +
          threePointForm ψ m a (op (ρ (some (some ()))) (c (some (some ()))) x w)) = 0 := by
  rw [mem_conformalBlocks_iff]
  refine ⟨fun h c hc x m a w => ?_, fun h c hc x => threePointForm_injective ?_⟩
  · rw [← apply_tupleAction_triple]
    exact LinearMap.congr_fun (h c hc x) _
  · rw [map_zero]
    refine LinearMap.ext fun m => LinearMap.ext₂ fun a w => ?_
    rw [threePointForm_apply, LinearMap.comp_apply, apply_tupleAction_triple]
    exact h c hc x m a w

/-- **Two generating vectors may be fixed**: a block vanishing with them, killed by the loops
vanishing at zero, at two of the points vanishes. -/
theorem eq_zero_of_threePointForm_eq_zero {vb : H none}
    (hvb : ∀ r, VanishesBelow 1 r → ∀ x, op (ρ none) r x vb = 0)
    (hgenB : ∀ S : Submodule ℂ (H none), vb ∈ S →
      (∀ f x, ∀ m ∈ S, op (ρ none) f x m ∈ S) → S = ⊤)
    {va : H (some none)} (hva : ∀ r, VanishesBelow 1 r → ∀ x, op (ρ (some none)) r x va = 0)
    (hgenA : ∀ S : Submodule ℂ (H (some none)), va ∈ S →
      (∀ f x, ∀ m ∈ S, op (ρ (some none)) f x m ∈ S) → S = ⊤)
    {ψ : Module.Dual ℂ (⨂[ℂ] j, H j)} (hψ : ψ ∈ conformalBlocks P ρ)
    (h : threePointForm ψ vb va = 0) : ψ = 0 := by
  have hJ := (mem_conformalBlocks_option P).1 hψ
  have hzero : IsJointBlock (fun i => ρ (some i)) P.expansions (ρ none)
      (0 : H none →ₗ[ℂ] Module.Dual ℂ (⨂[ℂ] j, H (some j))) := fun c x m => by simp
  have hb : insertNone.compr₂ ψ vb = 0 := by
    refine eq_of_insertNone_eq (Q := P) hva hgenA ?_ (zero_mem _) fun t => ?_
    · rw [mem_dualAnnihilator_tupleRelations]
      rintro c ⟨d, hd, hd1, hdc⟩ x
      have h1 := hJ ⟨d, hd⟩ x vb
      rw [show newPart P.expansions ⟨d, hd⟩ = d none from rfl, hvb _ hd1, map_zero, zero_add,
        show oldPart P.expansions ⟨d, hd⟩ = c from funext hdc] at h1
      exact h1
    · obtain ⟨w, rfl⟩ := (PiTensorProduct.subsingletonEquiv (R := ℂ)
        (s := fun i => H (some (some i))) ()).symm.surjective t
      exact (LinearMap.congr_fun h w).trans (LinearMap.zero_apply _).symm
  refine ext_insertNone fun m t => ?_
  exact LinearMap.congr_fun (LinearMap.congr_fun
    (hJ.ext P.isExpansionSpace_expansions.isExpansionIdeal
    hzero hvb hgenB (by rw [hb]; rfl)) m) t

end CFT.Propagation

end
