/-
Extension of scalars along commutative squares of rings.
-/
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Extension of scalars along squares

A commutative square of rings `b ∘ f = f' ∘ a` and an `a`-semilinear map `φ : M → N` give the map
`B ⊗ M → B' ⊗ N` sending `1 ⊗ m` to `1 ⊗ φ m`. For a pushout square and `φ` the identity it is
invertible.
-/

open CategoryTheory

universe u

namespace ModuleCat

section Semilinear

variable {R S : Type u} [Ring R] [Ring S] {f : R →+* S} {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}

/-- A map to a restriction of scalars as an additive map between the original modules. -/
noncomputable def toSemilinearAddHom (φ : M ⟶ (restrictScalars f).obj N) : M →+ N :=
  AddMonoidHom.mk' (fun m ↦ (φ m : N)) fun m m' ↦ map_add φ.hom m m'

/-- The additive map of a map to a restriction of scalars is semilinear. -/
theorem toSemilinearAddHom_smul (φ : M ⟶ (restrictScalars f).obj N) (r : R) (m : M) :
    toSemilinearAddHom φ (r • m) = f r • toSemilinearAddHom φ m :=
  φ.hom.map_smul r m

/-- A semilinear additive map as a map to the restriction of scalars. -/
noncomputable def ofSemilinearAddHom (g : M →+ N) (hg : ∀ (r : R) (m : M), g (r • m) = f r • g m) :
    M ⟶ (restrictScalars f).obj N :=
  ofHom (Y := (restrictScalars f).obj N)
    { toFun := g, map_add' := g.map_add, map_smul' := hg }

end Semilinear

variable {A A' B B' : CommRingCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
  (w : f ≫ b = a ≫ f') {M : ModuleCat.{u} A} {N : ModuleCat.{u} A'}

/-- The semilinear map of extensions of scalars along a commutative square. -/
noncomputable def extendSquare (φ : M ⟶ (restrictScalars a.hom).obj N) :
    (extendScalars f.hom).obj M ⟶ (restrictScalars b.hom).obj ((extendScalars f'.hom).obj N) :=
  ((extendRestrictScalarsAdj f.hom).homEquiv _ _).symm
    (φ ≫ (restrictScalars a.hom).map ((extendRestrictScalarsAdj f'.hom).unit.app N) ≫
      (restrictScalarsComp' a.hom f'.hom _ rfl).inv.app _ ≫
      (restrictScalarsComp' f.hom b.hom _ (congrArg CommRingCat.Hom.hom w).symm).hom.app _)

/-- The map of extensions of scalars along a square, as an additive map. -/
noncomputable def extendSquareAddHom (φ : M ⟶ (restrictScalars a.hom).obj N) :
    (extendScalars f.hom).obj M →+ (extendScalars f'.hom).obj N :=
  toSemilinearAddHom (extendSquare w φ)

open ChangeOfRings in
/-- The value on a pure tensor. -/
theorem extendSquare_one_tmul (φ : M ⟶ (restrictScalars a.hom).obj N) (m : M) :
    extendSquare w φ ((1 : B) ⊗ₜ[A,f.hom] m) = (1 : B') ⊗ₜ[A',f'.hom] (φ m : N) := by
  refine (extendRestrictScalarsAdj_homEquiv_apply (extendSquare w φ) m).symm.trans ?_
  rw [extendSquare, Equiv.apply_symm_apply]
  rfl

open ChangeOfRings in
set_option backward.isDefEq.respectTransparency false in
/-- The value of the underlying semilinear map is determined by the ring map. -/
theorem extendSquare_tmul (φ : M ⟶ (restrictScalars a.hom).obj N) (s : B) (m : M) :
    (extendSquare w φ (s ⊗ₜ[A,f.hom] m) : (extendScalars f'.hom).obj N) =
      (b s) ⊗ₜ[A',f'.hom] (φ m : N) := by
  have h₁ : (s ⊗ₜ[A,f.hom] m : (extendScalars f.hom).obj M) =
      s • ((1 : B) ⊗ₜ[A,f.hom] m : (extendScalars f.hom).obj M) := by
    rw [ExtendScalars.smul_tmul, mul_one]
  rw [h₁, map_smul, extendSquare_one_tmul]
  exact (ExtendScalars.smul_tmul f'.hom (b s) (1 : B') (φ m : N)).trans (by rw [mul_one])

open ChangeOfRings in
/-- The additive map along a square on a pure tensor. -/
theorem extendSquareAddHom_tmul (φ : M ⟶ (restrictScalars a.hom).obj N) (s : B) (m : M) :
    extendSquareAddHom w φ (s ⊗ₜ[A,f.hom] m) =
      (b s) ⊗ₜ[A',f'.hom] toSemilinearAddHom φ m :=
  extendSquare_tmul w φ s m

/-- The additive map along a square is semilinear. -/
theorem extendSquareAddHom_smul (φ : M ⟶ (restrictScalars a.hom).obj N) (s : B)
    (z : (extendScalars f.hom).obj M) :
    extendSquareAddHom w φ (s • z) = b s • extendSquareAddHom w φ z :=
  toSemilinearAddHom_smul (extendSquare w φ) s z

open ChangeOfRings in
/-- Additive maps out of an extension of scalars agreeing on pure tensors are equal. -/
theorem extendScalars_addHom_ext {G : Type*} [AddCommGroup G]
    {α β : (extendScalars f.hom).obj M →+ G}
    (hαβ : ∀ (s : B) (m : M), α (s ⊗ₜ[A,f.hom] m) = β (s ⊗ₜ[A,f.hom] m)) : α = β := by
  refine AddMonoidHom.ext fun z ↦ ?_
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero α).trans (map_zero β).symm
  | tmul s m => exact hαβ s m
  | add z z' hz hz' =>
    exact (map_add α z z').trans ((congrArg₂ (· + ·) hz hz').trans (map_add β z z').symm)

section Lift

variable {P : ModuleCat.{u} B}

/-- The linear extension of a semilinear map, as an additive map. -/
noncomputable def liftAddHom (φ : M ⟶ (restrictScalars f.hom).obj P) :
    (extendScalars f.hom).obj M →+ P :=
  (((extendRestrictScalarsAdj f.hom).homEquiv M P).symm φ).hom.toAddMonoidHom

/-- The linear extension is linear. -/
theorem liftAddHom_smul (φ : M ⟶ (restrictScalars f.hom).obj P) (s : B)
    (z : (extendScalars f.hom).obj M) : liftAddHom φ (s • z) = s • liftAddHom φ z :=
  (((extendRestrictScalarsAdj f.hom).homEquiv M P).symm φ).hom.map_smul s z

open ChangeOfRings in
set_option backward.isDefEq.respectTransparency false in
/-- The linear extension on a pure tensor. -/
theorem liftAddHom_tmul (φ : M ⟶ (restrictScalars f.hom).obj P) (s : B) (m : M) :
    liftAddHom φ (s ⊗ₜ[A,f.hom] m) = s • toSemilinearAddHom φ m := by
  have h₁ : (s ⊗ₜ[A,f.hom] m : (extendScalars f.hom).obj M) =
      s • ((1 : B) ⊗ₜ[A,f.hom] m : (extendScalars f.hom).obj M) := by
    rw [ExtendScalars.smul_tmul, mul_one]
  have h₂ : liftAddHom φ ((1 : B) ⊗ₜ[A,f.hom] m) = toSemilinearAddHom φ m := by
    refine (extendRestrictScalarsAdj_homEquiv_apply
      (((extendRestrictScalarsAdj f.hom).homEquiv M P).symm φ) m).symm.trans ?_
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h₁, liftAddHom_smul, h₂]

end Lift

set_option backward.isDefEq.respectTransparency false in
/-- Along a pushout square extension commutes with restriction of scalars. -/
theorem bijective_extendSquare_of_isPushout (h : IsPushout f a b f') (N : ModuleCat.{u} A') :
    Function.Bijective (extendSquare h.w (𝟙 ((restrictScalars a.hom).obj N))) := by
  let : Algebra A B := f.hom.toAlgebra
  let : Algebra A A' := a.hom.toAlgebra
  let : Algebra B B' := b.hom.toAlgebra
  let : Algebra A' B' := f'.hom.toAlgebra
  let : Algebra A B' := (f ≫ b).hom.toAlgebra
  have : IsScalarTower A B B' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A A' B' :=
    .of_algebraMap_eq fun x ↦ congrArg (fun g : A ⟶ B' ↦ g.hom x) h.w
  let : Module A N := Module.compHom N a.hom
  have : IsScalarTower A A' N := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Algebra.IsPushout A B A' B' := CommRingCat.isPushout_iff_isPushout.mp h
  let e := (Algebra.IsPushout.cancelBaseChange A B A' B' N).symm
  have he : ∀ (s : B) (n : N), e (TensorProduct.tmul A s n) = TensorProduct.tmul A' (b.hom s) n :=
    fun s n ↦ Algebra.IsPushout.cancelBaseChange_symm_tmul A B A' B' N s n
  let g : TensorProduct A B N → TensorProduct A' B' N := fun z ↦
    extendSquare h.w (𝟙 ((restrictScalars a.hom).obj N)) z
  have hg : ∀ (s : B) (n : N), g (TensorProduct.tmul A s n) = TensorProduct.tmul A' (b.hom s) n :=
    fun s n ↦ extendSquare_tmul h.w (𝟙 ((restrictScalars a.hom).obj N)) s n
  have hadd : ∀ x y, g (x + y) = g x + g y := fun x y ↦
    map_add (extendSquare h.w (𝟙 ((restrictScalars a.hom).obj N))).hom x y
  have hzero : g 0 = 0 := map_zero (extendSquare h.w (𝟙 ((restrictScalars a.hom).obj N))).hom
  have hge : g = e := funext fun z ↦ by
    induction z with
    | zero => rw [hzero, map_zero]
    | add x y hx hy => rw [hadd, map_add, hx, hy]
    | tmul s n => rw [hg, he]
  change Function.Bijective g
  rw [hge]
  exact e.bijective

/-- The unit of extension of scalars, as an additive map. -/
noncomputable def extendUnitAddHom {A B : CommRingCat.{u}} (f : A ⟶ B) (M : ModuleCat.{u} A) :
    M →+ (extendScalars f.hom).obj M :=
  toSemilinearAddHom ((extendRestrictScalarsAdj f.hom).unit.app M)

open ChangeOfRings in
/-- Pure tensors are multiples of values of the unit. -/
theorem tmul_eq_smul_extendUnitAddHom {A B : CommRingCat.{u}} (f : A ⟶ B) (M : ModuleCat.{u} A)
    (s : B) (m : M) :
    (s ⊗ₜ[A,f.hom] m : (extendScalars f.hom).obj M) = s • extendUnitAddHom f M m :=
  ((ExtendScalars.smul_tmul f.hom s (1 : B) m).trans
    (congrArg (fun c : B ↦ (c ⊗ₜ[A,f.hom] m : (extendScalars f.hom).obj M)) (mul_one s))).symm

/-- The unit of extension of scalars is semilinear. -/
theorem extendUnitAddHom_smul {A B : CommRingCat.{u}} (f : A ⟶ B) (M : ModuleCat.{u} A) (r : A)
    (m : M) : extendUnitAddHom f M (r • m) = f r • extendUnitAddHom f M m :=
  toSemilinearAddHom_smul ((extendRestrictScalarsAdj f.hom).unit.app M) r m

open ChangeOfRings in
/-- Extension in stages: if the extension of `φ` is surjective and that of its composite with `ψ`
is bijective, then the extension of `ψ` is bijective. -/
theorem bijective_liftAddHom_of_comp {A B C : CommRingCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {k : A ⟶ C} (hk : f ≫ g = k) {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} C} (φ : M ⟶ (restrictScalars f.hom).obj N)
    (ψ : N ⟶ (restrictScalars g.hom).obj P) (χ : M ⟶ (restrictScalars k.hom).obj P)
    (hχ : ∀ m, toSemilinearAddHom ψ (toSemilinearAddHom φ m) = toSemilinearAddHom χ m)
    (hφ : Function.Surjective (liftAddHom φ)) (hbij : Function.Bijective (liftAddHom χ)) :
    Function.Bijective (liftAddHom ψ) := by
  let F : (extendScalars k.hom).obj M →+ (extendScalars g.hom).obj N :=
    extendSquareAddHom (f' := g) (a := f) (b := 𝟙 C) (by rw [Category.comp_id, hk]) φ
  have hF : ∀ z, liftAddHom ψ (F z) = liftAddHom χ z := DFunLike.congr_fun
    (show (liftAddHom ψ).comp F = liftAddHom χ from extendScalars_addHom_ext fun c m ↦
      (congrArg (liftAddHom ψ) (extendSquareAddHom_tmul _ φ c m)).trans
        ((liftAddHom_tmul ψ c _).trans ((congrArg (c • ·) (hχ m)).trans
          (liftAddHom_tmul χ c m).symm)))
  have hsurj : Function.Surjective F := fun w ↦ by
    suffices h : ∀ (c : C) (n : N), ∃ z, F z = c ⊗ₜ[B,g.hom] n by
      induction w using TensorProduct.induction_on with
      | zero => exact ⟨0, map_zero F⟩
      | tmul c n => exact h c n
      | add w w' hw hw' =>
        obtain ⟨z, rfl⟩ := hw
        obtain ⟨z', rfl⟩ := hw'
        exact ⟨z + z', map_add F z z'⟩
    intro c n
    obtain ⟨y, rfl⟩ := hφ n
    suffices h : ∃ z, F z = c • extendUnitAddHom g N (liftAddHom φ y) from
      h.imp fun z hz ↦ hz.trans (tmul_eq_smul_extendUnitAddHom g N c (liftAddHom φ y)).symm
    induction y using TensorProduct.induction_on with
    | zero =>
      exact ⟨0, (map_zero F).trans (((congrArg (fun n ↦ c • extendUnitAddHom g N n) (map_zero _)).trans
        ((congrArg (c • ·) (map_zero _)).trans (smul_zero c))).symm)⟩
    | tmul b m =>
      let b' : B := b
      refine ⟨(c * g b') ⊗ₜ[A,k.hom] m, ?_⟩
      refine (extendSquareAddHom_tmul _ φ (c * g b') m).trans ?_
      refine Eq.trans ?_ (congrArg (fun n ↦ c • extendUnitAddHom g N n)
        (liftAddHom_tmul φ b' m).symm)
      refine (tmul_eq_smul_extendUnitAddHom g N (c * g b') (toSemilinearAddHom φ m)).trans ?_
      let u : (extendScalars g.hom).obj N := extendUnitAddHom g N (toSemilinearAddHom φ m)
      exact (mul_smul c (g b') u).trans
        (congrArg (fun x : (extendScalars g.hom).obj N ↦ c • x)
          (extendUnitAddHom_smul g N b' (toSemilinearAddHom φ m)).symm)
    | add y y' hy hy' =>
      obtain ⟨z, hz⟩ := hy
      obtain ⟨z', hz'⟩ := hy'
      exact ⟨z + z', (map_add F z z').trans ((congrArg₂ (· + ·) hz hz').trans
        (((congrArg (fun n ↦ c • extendUnitAddHom g N n) (map_add (liftAddHom φ) y y')).trans
          ((congrArg (c • ·) (map_add _ _ _)).trans (smul_add c _ _))).symm))⟩
  refine ⟨fun w w' h ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hsurj w
    obtain ⟨z', rfl⟩ := hsurj w'
    rw [hF, hF] at h
    exact congrArg F (hbij.injective h)
  · obtain ⟨z, hz⟩ := hbij.surjective p
    exact ⟨F z, (hF z).trans hz⟩

end ModuleCat
