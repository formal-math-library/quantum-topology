import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Sheaves of modules over the `ℓ`-adic integers that a power of `ℓ` kills

An abelian group that a power of `ℓ` kills is a module over the `ℓ`-adic integers in one way. The
same holds for sheaves.

## Main results

* `WebsterWilliamson.PadicSheaf.exists_map_eq`: maps of abelian sheaves are linear.
* `WebsterWilliamson.PadicSheaf.exists_nonempty_iso`: abelian sheaves are sheaves of modules.
-/

universe v u w

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.PadicSheaf

variable {ℓ : ℕ} [Fact ℓ.Prime] {m : ℕ}

/-- Additive maps to a module that a power of `ℓ` kills are linear. -/
theorem map_smul {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ_[ℓ] M] [Module ℤ_[ℓ] N]
    (h : ∀ x : N, ℓ ^ m • x = 0) (f : M →+ N) (r : ℤ_[ℓ]) (x : M) : f (r • x) = r • f x := by
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec m r)
  have e : r = ((ℓ ^ m : ℕ) : ℤ_[ℓ]) * s + (r.appr m : ℤ_[ℓ]) := by
    rw [Nat.cast_pow, mul_comm, hs, sub_add_cancel]
  rw [e, add_smul, add_smul, map_add, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul,
    h, h]

/-- An abelian group that a power of `ℓ` kills, as a module over the `ℓ`-adic integers. -/
def torsionModule (A : Type v) [AddCommGroup A] (h : ∀ x : A, ℓ ^ m • x = 0) :
    ModuleCat.{v} ℤ_[ℓ] :=
  letI := AddCommGroup.zmodModule h
  letI := Module.compHom A (PadicInt.toZModPow (p := ℓ) m)
  .of ℤ_[ℓ] A

/-- Maps to a module that a power of `ℓ` kills are maps of abelian groups. -/
def homEquiv (E : ModuleCat.{v} ℤ_[ℓ]) {N : ModuleCat.{v} ℤ_[ℓ]} (h : ∀ x : N, ℓ ^ m • x = 0) :
    (E ⟶ N) ≃ ((forget₂ (ModuleCat.{v} ℤ_[ℓ]) AddCommGrpCat.{v}).obj E ⟶
      (forget₂ (ModuleCat.{v} ℤ_[ℓ]) AddCommGrpCat.{v}).obj N) where
  toFun f := (forget₂ _ _).map f
  invFun g := ModuleCat.ofHom ⟨g.hom.toAddHom, map_smul (M := E) h g.hom⟩

variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}

section

variable (M : Cᵒᵖ ⥤ AddCommGrpCat.{v}) (h : ∀ (U : Cᵒᵖ) (x : M.obj U), ℓ ^ m • x = 0)

/-- A presheaf of abelian groups that a power of `ℓ` kills, as a presheaf of modules over the
`ℓ`-adic integers. -/
def torsionPresheaf : Cᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ] where
  obj U := torsionModule (M.obj U) (h U)
  map {U V} f := (homEquiv (torsionModule (M.obj U) (h U)) (N := torsionModule (M.obj V) (h V))
    (h V)).symm (M.map f)
  map_id U := ModuleCat.hom_ext (LinearMap.ext fun x ↦ congr($(M.map_id U) x))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x ↦ congr($(M.map_comp f g) x))

theorem isSheaf_torsionPresheaf (hM : Presheaf.IsSheaf J M) :
    Presheaf.IsSheaf J (torsionPresheaf M h) := fun E ↦
  Presieve.isSheaf_iso J (NatIso.ofComponents fun U ↦
    (homEquiv E (N := torsionModule (M.obj U) (h U)) (h U)).symm.toIso) (hM ((forget₂ _ _).obj E))

end

variable [J.HasSheafCompose (forget₂ (ModuleCat.{v} ℤ_[ℓ]) AddCommGrpCat.{v})]

variable (ℓ J) in
/-- The abelian sheaf of a sheaf of modules over the `ℓ`-adic integers. -/
abbrev forgetModule : Sheaf J (ModuleCat.{v} ℤ_[ℓ]) ⥤ Sheaf J AddCommGrpCat.{v} :=
  sheafCompose J (forget₂ (ModuleCat.{v} ℤ_[ℓ]) AddCommGrpCat.{v})

/-- A sheaf of abelian groups that a power of `ℓ` kills is a sheaf of modules. -/
theorem exists_nonempty_iso {M : Sheaf J AddCommGrpCat.{v}} (h : ℓ ^ m • 𝟙 M = 0) :
    ∃ K, Nonempty ((forgetModule ℓ J).obj K ≅ M) := by
  have h' (U : Cᵒᵖ) (x : M.obj.obj U) : ℓ ^ m • x = 0 := congr(($h).hom.app U x)
  exact ⟨⟨torsionPresheaf M.obj h', isSheaf_torsionPresheaf M.obj h' M.property⟩,
    ⟨(fullyFaithfulSheafToPresheaf J _).preimageIso
      (NatIso.ofComponents fun U ↦ Iso.refl (M.obj.obj U))⟩⟩

/-- Maps of abelian sheaves to a sheaf of modules that a power of `ℓ` kills are linear. -/
theorem map_surjective {K L : Sheaf J (ModuleCat.{v} ℤ_[ℓ])} (h : ℓ ^ m • 𝟙 L = 0) :
    Function.Surjective ((forgetModule ℓ J).map : (K ⟶ L) → _) := fun g ↦ by
  have h' (U : Cᵒᵖ) (x : L.obj.obj U) : ℓ ^ m • x = 0 := congr(($h).hom.app U x)
  exact ⟨⟨{ app U := (homEquiv (K.obj.obj U) (h' U)).symm (g.hom.app U)
            naturality U V f := (homEquiv _ (h' V)).injective (g.hom.naturality f) }⟩, rfl⟩

end WebsterWilliamson.PadicSheaf
