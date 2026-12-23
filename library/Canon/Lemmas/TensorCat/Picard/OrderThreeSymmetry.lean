/-
An extension with a lift of a symmetry of order three.
-/
import Canon.Lemmas.GroupCohomology.EvenCyclicDivisible
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ObstructionLift
import Canon.Lemmas.TensorCat.Picard.InversionLift

/-!
# An extension with a symmetry of order three

On the lines of `(ℤ/7)²`, braided by `c((x, y), (x', y')) = ζ^(x y')`, a unit `u` of `ℤ/7` acts by
`(x, y) ↦ (u x, u⁻¹ y)`; so `ℤ/3` acts through `u = 2`. The obstruction to a lift is killed by
`3` and by `7`, and the fourth one lies in `H⁴(ℤ/3, ℂ^×) = 0`; so there is an extension, and its
translation by the generator is not the one of the inverse.

* `TensorCat.OrderThreeExample.exists_translate_ne_inv`.
-/

noncomputable section

namespace TensorCat.OrderThreeExample

open CategoryTheory MonoidalCategory Functor.LaxMonoidal groupCohomology IsCategoricalGroup

/-- The group of the lines. -/
abbrev Grp : Type := Multiplicative (ZMod 7 × ZMod 7)

/-- A primitive seventh root of unity. -/
def root : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 7 (by norm_num)).isUnit (by norm_num)).unit

theorem isPrimitiveRoot_root : IsPrimitiveRoot root 7 :=
  IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp 7 (by norm_num))

/-- The character `a ↦ ζ^a` of `ℤ/7`. -/
def character : AddChar (ZMod 7) ℂˣ :=
  AddChar.zmodChar 7 isPrimitiveRoot_root.pow_eq_one

theorem character_eq_one_iff (a : ZMod 7) : character a = 1 ↔ a = 0 := by
  rw [character, AddChar.zmodChar_apply, isPrimitiveRoot_root.pow_eq_one_iff_dvd]
  revert a
  decide

/-- The braiding. -/
def cocycle : mulAbelianCocycles₃ Grp ℂˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun a b => character (a.toAdd.1 * b.toAdd.2))
    (fun a b d => by rw [toAdd_mul, Prod.fst_add, add_mul, AddChar.map_add_eq_mul])
    (fun a b d => by rw [toAdd_mul, Prod.snd_add, mul_add, AddChar.map_add_eq_mul])

/-- The pairing is non-degenerate. -/
theorem cocycle_nondegenerate (g : Grp) (h : ∀ a, cocycle.1.2 g a * cocycle.1.2 a g = 1) :
    g = 1 := by
  have h₁ := h (Multiplicative.ofAdd (1, 0))
  have h₂ := h (Multiplicative.ofAdd (0, 1))
  change character (g.toAdd.1 * 0) * character (1 * g.toAdd.2) = 1 at h₁
  change character (g.toAdd.1 * 1) * character (0 * g.toAdd.2) = 1 at h₂
  rw [mul_zero, one_mul, ← AddChar.map_add_eq_mul, zero_add, character_eq_one_iff] at h₁
  rw [mul_one, zero_mul, ← AddChar.map_add_eq_mul, add_zero, character_eq_one_iff] at h₂
  exact Multiplicative.toAdd.injective (Prod.ext h₂ h₁)

/-- The underlying cocycle. -/
abbrev lineCocycle : mulCocycles₃ Grp ℂˣ := mulAbelianCocycles₃.toCocycle cocycle

/-- The category of lines. -/
abbrev lines : FinTensorCat.{0, 0, 1} ℂ := FinTensorCat.vecG ℂ lineCocycle

/-- Its braiding. -/
@[implicit_reducible] def linesBraided : BraidedCategory lines.carrier :=
  inferInstanceAs (BraidedCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle cocycle)))

theorem lines_isFusion : IsFusion ℂ lines.carrier :=
  VecG.isFusion

theorem lines_isSemisimple : IsSemisimple lines.carrier :=
  lines_isFusion.toIsMultifusion.toIsSemisimple

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple commGroupAutUnit
  groupSkeleton

theorem lines_hasTrivialMugerCenter : HasTrivialMugerCenter lines.carrier :=
  VecG.hasTrivialMugerCenter cocycle_nondegenerate

/-- `(x, y) ↦ (u x, u⁻¹ y)`. -/
def scale (u : (ZMod 7)ˣ) : Grp →* Grp :=
  AddMonoidHom.toMultiplicative
    ((AddMonoidHom.mulLeft (u : ZMod 7)).prodMap
      (AddMonoidHom.mulLeft ((u⁻¹ : (ZMod 7)ˣ) : ZMod 7)))

theorem scale_toAdd (u : (ZMod 7)ˣ) (a : Grp) :
    (scale u a).toAdd = ((u : ZMod 7) * a.toAdd.1, ((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) * a.toAdd.2) :=
  rfl

theorem scale_mul (u v : (ZMod 7)ˣ) (a : Grp) : scale (u * v) a = scale u (scale v a) := by
  apply Multiplicative.toAdd.injective
  rw [scale_toAdd, scale_toAdd, scale_toAdd, mul_inv, Units.val_mul, Units.val_mul, mul_assoc,
    mul_assoc]

theorem scale_one (a : Grp) : scale 1 a = a := by
  apply Multiplicative.toAdd.injective
  rw [scale_toAdd, inv_one, Units.val_one, one_mul, one_mul]

/-- The scaling respects the braiding. -/
def scaleHom (u : (ZMod 7)ˣ) : VecG.AbelianCocycleHom cocycle cocycle where
  toMonoidHom := scale u
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change character ((scale u a).toAdd.1 * (scale u b).toAdd.2) = character (a.toAdd.1 * b.toAdd.2)
    rw [scale_toAdd, scale_toAdd, mul_mul_mul_comm, Units.mul_inv, one_mul]

/-- The functor of the scaling. -/
abbrev scaleFunctor (u : (ZMod 7)ˣ) : lines.carrier ⥤ lines.carrier :=
  VecG.pushforward (scaleHom u).toCocycleHom

/-- The braided autoequivalence of the scaling. -/
def scaleAut (u : (ZMod 7)ˣ) : BraidedAutGroupoid ℂ lines.carrier :=
  letI : (scaleFunctor u).Monoidal := VecG.pushforward_monoidal (scaleHom u).toCocycleHom
  ⟨⟨LaxMonoidalFunctor.of (scaleFunctor u), by
    have hs : (scaleFunctor u).EssSurj := ⟨fun X =>
      (VecG.essImage_pushforward_iff _ X).2 fun i => ⟨scale u⁻¹ (X.deg i), by
        change scale u (scale u⁻¹ (X.deg i)) = X.deg i
        rw [← scale_mul, mul_inv_cancel, scale_one]⟩⟩
    have hinj : Function.Injective (scale u) := fun a b e => by
      have := congrArg (scale u⁻¹) e
      rwa [← scale_mul, ← scale_mul, inv_mul_cancel, scale_one, scale_one] at this
    have hfaith : (scaleFunctor u).Faithful := VecG.pushforward_faithful _
    have hf : (scaleFunctor u).Full := VecG.pushforward_full _ hinj
    exact ⟨⟨inferInstanceAs (IsIso (ε (scaleFunctor u))),
        fun X Y => inferInstanceAs (IsIso (μ (scaleFunctor u) X Y))⟩,
      ⟨VecG.pushforward_additive _, VecG.pushforward_linear _⟩,
      ({} : (scaleFunctor u).IsEquivalence), fun X Y => VecG.push_braided (scaleHom u) X Y⟩⟩⟩

/-- Scalings act on the classes as a group. -/
def scaleClass : (ZMod 7)ˣ →* Skeleton (BraidedAutGroupoid ℂ lines.carrier) where
  toFun u := toSkeleton (scaleAut u)
  map_one' := by
    let χ := (scaleHom 1).toCocycleHom
    let _ : (VecG.pushforward χ).Monoidal := VecG.pushforward_monoidal χ
    exact (congr_toSkeleton_of_iso (BraidedEquivalenceGroupoid.isoMk
      (F := scaleAut 1) (G := 𝟙_ (BraidedAutGroupoid ℂ lines.carrier))
      (VecG.pushforwardIdIso χ scale_one)
      (VecG.isMonoidal_pushforwardIdIso χ scale_one))).trans Skeleton.one_eq.symm
  map_mul' u v := by
    let φ := (scaleHom v).toCocycleHom
    let ψ := (scaleHom u).toCocycleHom
    let χ := (scaleHom (u * v)).toCocycleHom
    let _ : (VecG.pushforward φ).Monoidal := VecG.pushforward_monoidal φ
    let _ : (VecG.pushforward ψ).Monoidal := VecG.pushforward_monoidal ψ
    let _ : (VecG.pushforward χ).Monoidal := VecG.pushforward_monoidal χ
    rw [← Skeleton.toSkeleton_tensorObj]
    exact (congr_toSkeleton_of_iso (BraidedEquivalenceGroupoid.isoMk
      (F := scaleAut u ⊗ scaleAut v) (G := scaleAut (u * v))
      (VecG.pushforwardCompIso φ ψ χ (scale_mul u v))
      (VecG.isMonoidal_pushforwardCompIso φ ψ χ (scale_mul u v)))).symm

/-- Isomorphism classes of invertible lines have order dividing seven. -/
theorem units_pow_seven (a : (Skeleton lines.carrier)ˣ) : a ^ 7 = 1 := by
  let x : lines.carrier := (fromSkeleton lines.carrier).obj a.1
  have ha : toSkeleton x = a.1 := toSkeleton_fromSkeleton_obj _
  have hx : IsInvertible x :=
    (exists_exactPairing_isIso_iff _).2 ((isUnit_toSkeleton_iff _).1 (ha ▸ a.isUnit))
  have : Simple (𝟙_ lines.carrier) := IsFusion.simple_unit ℂ lines.carrier
  let _ : RigidCategory lines.carrier := IsMultitensor.rigidCategory ℂ lines.carrier
  have := hx.simple_tensor_left ℂ (𝟙_ lines.carrier)
  have : Simple x := Simple.of_iso (ρ_ x).symm
  obtain ⟨i, hi⟩ := @VecG.exists_iso_single_of_simple ℂ _ _ _ lineCocycle
    (show VecG ℂ lineCocycle from x) (by assumption)
  let g : Grp := VecG.Obj.deg (show VecG ℂ lineCocycle from x) i
  let e : x ≅ (VecG.single ℂ lineCocycle g : lines.carrier) := (@asIso _ _ _ _ _ hi).symm
  have hs : ∀ p q : Grp,
      toSkeleton (VecG.single ℂ lineCocycle p : lines.carrier) *
          toSkeleton (VecG.single ℂ lineCocycle q) =
        toSkeleton (VecG.single ℂ lineCocycle (p * q)) := fun p q => by
    rw [← Skeleton.toSkeleton_tensorObj]
    exact congr_toSkeleton_of_iso
      (VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1))
  have hp : ∀ n : ℕ, toSkeleton (VecG.single ℂ lineCocycle g : lines.carrier) ^ (n + 1) =
      toSkeleton (VecG.single ℂ lineCocycle (g ^ (n + 1)) : lines.carrier) := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one, pow_one]
    | succ n ih => rw [pow_succ, ih, hs, ← pow_succ]
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, Units.val_one, ← ha,
    show toSkeleton x = toSkeleton (VecG.single ℂ lineCocycle g : lines.carrier) from
      congr_toSkeleton_of_iso e]
  refine (hp 6).trans ?_
  have hg : ∀ q : Grp, q ^ 7 = 1 := fun q => Multiplicative.toAdd.injective (by
    rw [toAdd_pow, toAdd_one]
    refine Prod.ext ?_ ?_ <;>
      simp [nsmul_eq_mul, show (7 : ZMod 7) = 0 by decide])
  rw [hg]
  rfl

/-- The group of order three. -/
abbrev Three : Type 1 := Multiplicative (ULift.{1} (ZMod 3))

/-- A generator. -/
abbrev Three.gen : Three := Multiplicative.ofAdd ⟨1⟩

/-- The generator of `ℤ/3` goes to `2`. -/
def action : Three →* (ZMod 7)ˣ where
  toFun g := (ZMod.unitOfCoprime 2 (by decide) : (ZMod 7)ˣ) ^ g.toAdd.down.val
  map_one' := rfl
  map_mul' := by decide

/-- Every element of `ℂ^×`, written additively, is three times another. -/
theorem exists_three_nsmul (v : ULift.{1} (Additive ℂˣ)) :
    ∃ u : ULift.{1} (Additive ℂˣ), Fintype.card Three • u = v := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul v.down : ℂˣ) : ℂ)
    (show 0 < 3 by decide)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact (Additive.toMul v.down).ne_zero (hz.symm.trans (zero_pow (by decide)))
  refine ⟨⟨Additive.ofMul (Units.mk0 z hz0)⟩, ?_⟩
  rw [show Fintype.card Three = 3 from rfl]
  apply ULift.down_injective
  apply Additive.toMul.injective
  exact Units.ext (by simpa using hz)

/-- **The direction of the lift.** Some lift of the symmetry of order three has an extension in
which the translation by the generator is not the image of its inverse. -/
theorem exists_translate_ne_inv :
    ∃ (L : MonoidalFunctor (Discrete Three) (BraidedAutGroupoid ℂ lines.carrier))
      (E : LiftedExtension L),
      IsEmpty ((E.extension.total.crossed.action.F Three.gen).obj
        (E.incl.obj (VecG.single ℂ lineCocycle (Multiplicative.ofAdd (1, 0)))) ≅
          E.incl.obj ((autFunctor L Three.gen⁻¹).obj
            (VecG.single ℂ lineCocycle (Multiplicative.ofAdd (1, 0))))) := by
  obtain ⟨-, -, Φ, -, -⟩ := exists_units_mulEquiv_aut_unit (k := ℂ) lines_hasTrivialMugerCenter
  have hA : ∀ a : Additive (Aut (𝟙_ (BraidedAutGroupoid ℂ lines.carrier))), 7 • a = 0 :=
    fun a => by
      refine Additive.toMul.injective ?_
      rw [toMul_nsmul, toMul_zero, ← Φ.apply_symm_apply (Additive.toMul a), ← map_pow,
        units_pow_seven, map_one]
  obtain ⟨F⟩ := (nonempty_lift_iff_obstructionClass_eq_zero (scaleClass.comp action)).2
    (groupCohomology.three_eq_zero_of_coprime hA (by decide) _)
  obtain ⟨x, -, hx⟩ :=
    exists_fourthObstruction_liftedExtension_iff F.1 lines_hasTrivialMugerCenter
  have hgen : ∀ g : Three, g ∈ Subgroup.zpowers Three.gen := fun g => by
    obtain rfl | rfl | rfl :=
      (show ∀ g : Three, g = 1 ∨ g = Three.gen ∨ g = Three.gen * Three.gen by decide) g
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
    · exact mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
  obtain ⟨E⟩ := hx.2 (groupCohomology.even_trivial_eq_zero Three.gen hgen 4 (by decide)
    exists_three_nsmul x)
  refine ⟨F.1, E, ⟨fun e => ?_⟩⟩
  let v : VecG ℂ lineCocycle := VecG.single ℂ lineCocycle (Multiplicative.ofAdd (1, 0))
  have hL : ∀ g : Three, Nonempty ((autFunctor F.1 g).obj v ≅
      VecG.single ℂ lineCocycle (scale (action g) (Multiplicative.ofAdd (1, 0)))) := fun g => by
    obtain ⟨j⟩ := _root_.Quotient.exact (F.2 g)
    have j' := (ObjectProperty.ι _).mapIso j.hom.iso
    let f : autFunctor F.1 g ≅ scaleFunctor (action g) :=
      ⟨j'.hom.hom, j'.inv.hom, congrArg (fun t => t.hom) j'.hom_inv_id,
        congrArg (fun t => t.hom) j'.inv_hom_id⟩
    exact ⟨f.app v⟩
  have := E.extension.isEquivalence
  obtain ⟨a⟩ := hL Three.gen
  obtain ⟨b⟩ := hL Three.gen⁻¹
  let i : (autFunctor F.1 Three.gen).obj v ≅ (autFunctor F.1 Three.gen⁻¹).obj v :=
    E.incl.preimageIso ((((E.extension.total.crossed.grading.component 1).ι).mapIso
      ((E.liftIso _).app _)).symm ≪≫ e)
  obtain ⟨i', hj⟩ := VecG.exists_deg_eq_of_iso (a.symm ≪≫ i ≪≫ b) PUnit.unit
  exact absurd (show scale (action Three.gen) (Multiplicative.ofAdd (1, 0)) =
    scale (action Three.gen⁻¹) (Multiplicative.ofAdd (1, 0)) from hj) (by decide)

end TensorCat.OrderThreeExample

end
