import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecG.SymmetricTwo
import Mathlib.Analysis.Complex.Basic

/-!
# Two functors into braided categories of graded vector spaces

The vector spaces graded by `ℤ` with the braiding scalars `2^(ab)` have the vector spaces as
Müger centre and are not a fusion category.

The vector spaces graded by the group with two elements, with the exchange of the factors as
braiding, form the symmetric category of representations of that group; forgetting the grading
is a braided functor onto vector spaces that is faithful and not full.
-/

namespace StandardForms.GaloisSignature

open CategoryTheory MonoidalCategory TensorCat groupCohomology

/-- The representations of the group with two elements, as graded vector spaces. -/
abbrev RepTwo : Type 1 :=
  VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))

/-- Vector spaces, graded by the group with one element. -/
abbrev VecOne : Type 1 :=
  VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 1)) ℂˣ))

/-- The braiding of `RepTwo` is symmetric. -/
@[implicit_reducible]
noncomputable def symmetricRepTwo : SymmetricCategory RepTwo where
  symmetry X Y := (VecG.centralize_iff X Y).2 fun _ _ => mul_one _

/-- Forgetting the grading, on the cocycles. -/
noncomputable def forgetGrading :
    VecG.AbelianCocycleHom (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 1)) ℂˣ) where
  toMonoidHom := 1
  map_cocycle _ _ _ := rfl
  map_braid _ _ := rfl

/-- Forgetting the grading is onto the Müger centre, which is everything. -/
theorem essImage_forgetGrading :
    (VecG.pushforward forgetGrading.toCocycleHom).essImage = mugerCenter VecOne := by
  rw [VecG.mugerCenter_one]
  ext X
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true, VecG.essImage_pushforward_iff]
  exact fun i => ⟨1, Subsingleton.elim _ _⟩

/-- Forgetting the grading is not full: the odd line and the even line become isomorphic. -/
theorem not_full_forgetGrading : ¬ (VecG.pushforward forgetGrading.toCocycleHom).Full := by
  intro hfull
  let one : RepTwo := VecG.single ℂ _ 1
  let gen : RepTwo := VecG.single ℂ _ (Multiplicative.ofAdd 1)
  let f : (VecG.pushforward forgetGrading.toCocycleHom).obj one ⟶
      (VecG.pushforward forgetGrading.toCocycleHom).obj gen :=
    VecG.mono (Equiv.refl PUnit) (fun _ => Subsingleton.elim _ _) fun _ => (1 : ℂ)
  obtain ⟨g, hg⟩ := hfull.map_surjective f
  have h0 : VecG.mat g PUnit.unit PUnit.unit = 0 := VecG.mat_eq_zero g (by
    change ¬ ((1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1)
    decide)
  have h1 := congrArg (fun m => VecG.mat m PUnit.unit PUnit.unit) hg
  refine one_ne_zero (α := ℂ) (Eq.trans ?_ h0)
  exact (if_pos rfl).symm.trans ((VecG.mat_mono_apply _ _ _ _ _).symm.trans h1.symm)

/-- The abelian 3-cocycle on `ℤ` with trivial associator and braiding scalars `2^(ab)`. -/
noncomputable def intCocycle : mulAbelianCocycles₃ (Multiplicative ℤ) ℂˣ :=
  mulAbelianCocycles₃.ofBicharacter
    (fun a b => Units.mk0 (2 : ℂ) two_ne_zero ^ (a.toAdd * b.toAdd))
    (fun a b d => by simp [add_mul, zpow_add]) (fun a b d => by simp [mul_add, zpow_add])

/-- Vector spaces graded by `ℤ` are not a fusion category. -/
theorem not_isFusion_intCocycle :
    ¬ IsFusion ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle intCocycle)) := by
  intro h
  have := SimpleClass.finite_of_isFiniteAbelian ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle intCocycle))
  have := Finite.of_equiv _ (VecG.simpleClassEquiv ℂ
    (mulAbelianCocycles₃.toCocycle intCocycle)).symm
  exact not_finite (Multiplicative ℤ)

/-- The vector spaces are the Müger centre of the vector spaces graded by `ℤ`. -/
theorem essImage_pointToInt :
    (VecG.pushforward (VecG.AbelianCocycleHom.ofSubsingleton VecG.pointCocycle
      intCocycle).toCocycleHom).essImage =
      mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle intCocycle)) := by
  ext X
  rw [VecG.essImage_pushforward_iff, VecG.mugerCenter_iff]
  refine forall_congr' fun i => ⟨?_, fun h => ⟨1, ?_⟩⟩
  · rintro ⟨a, ha⟩ g
    rw [← ha]
    simp [VecG.AbelianCocycleHom.ofSubsingleton, intCocycle, mulAbelianCocycles₃.ofBicharacter]
  · rw [map_one]
    have h1 := h (Multiplicative.ofAdd 1)
    simp only [intCocycle, mulAbelianCocycles₃.ofBicharacter, toAdd_ofAdd, mul_one, one_mul,
      ← zpow_add, ← Units.val_inj, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one] at h1
    have h2 := congrArg (fun z : ℂ => ‖z‖) h1
    simp only [norm_zpow, Complex.norm_ofNat, norm_one] at h2
    have h3 := (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h2
    exact Multiplicative.toAdd.injective (by rw [toAdd_one]; omega)

end StandardForms.GaloisSignature
