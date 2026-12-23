/-
A lift of inversion on the lines of `ℤ/3` over the group of order two.
-/
import Canon.Lemmas.CategoricalGroup.LiftTheorems
import Canon.Lemmas.GroupCohomology.CardNSMulThree
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.InvertibleAut
import Canon.Lemmas.TensorCat.Picard.InversionExample
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.PushforwardComp
import Canon.TensorCat.Picard.LiftedExtension

/-!
# A lift that is not trivial

On the lines of `ℤ/3` the group of order two acts by inversion.  The obstruction to a lift lies in
a third cohomology group killed by `2` and by `3`, so a lift exists; it moves a line, and so does
every braided `G`-crossed extension with that lift.

* `TensorCat.InversionExample.exists_lift_inversion`: the lift.
* `TensorCat.InversionExample.isEmpty_liftedExtension_of_fixes`: an extension whose translation
  fixes the lines is not an extension with that lift.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory IsCategoricalGroup

namespace VecG

variable {k : Type*} [CommRing k] {H : Type*} [Group H] {ω : groupCohomology.mulCocycles₃ H kˣ}
  (χ : CocycleHom ω ω) (h : ∀ a, χ.toMonoidHom a = a)

include h in
/-- The basis vectors keep their degrees. -/
theorem degPreserving_pushId (X : VecG k ω) :
    Obj.DegPreserving (pushObj ω χ.toMonoidHom X) X (Equiv.refl X.ι) :=
  fun i => (h (X.deg i)).symm

/-- Change of group along the identity homomorphism is the identity. -/
def pushforwardIdIso : pushforward χ ≅ 𝟭 (VecG k ω) :=
  NatIso.ofComponents
    (fun X => monoIso (Equiv.refl X.ι) (degPreserving_pushId χ h X) fun _ => 1)
    fun {X Y} f => by
      apply hom_ext
      intro (i : X.ι) (j : Y.ι)
      change mat (pushMap ω χ.toMonoidHom f ≫ mono (X := pushObj ω χ.toMonoidHom Y) (Y := Y)
          (Equiv.refl Y.ι) (degPreserving_pushId χ h Y) fun _ => ((1 : kˣ) : k)) i j =
        mat (mono (X := pushObj ω χ.toMonoidHom X) (Y := X) (Equiv.refl X.ι)
          (degPreserving_pushId χ h X) (fun _ => ((1 : kˣ) : k)) ≫ f) i j
      erw [mat_comp_mono, mat_mono_comp, Units.val_one, mul_one, one_mul]
      rfl

theorem pushforwardIdIso_hom_app (X : VecG k ω) :
    (pushforwardIdIso χ h).hom.app X =
      mono (X := pushObj ω χ.toMonoidHom X) (Y := X) (Equiv.refl X.ι)
        (degPreserving_pushId χ h X) fun _ => 1 :=
  mono_congr (he := degPreserving_pushId χ h X) (fun _ => rfl) (fun _ => Units.val_one)

/-- The isomorphism with the identity is monoidal. -/
theorem isMonoidal_pushforwardIdIso : NatTrans.IsMonoidal (pushforwardIdIso χ h).hom where
  unit := by
    rw [pushforwardIdIso_hom_app]
    change (pushε χ).hom ≫ _ = 𝟙 _
    rw [pushε_hom_eq]
    erw [mono_comp_mono, mono_refl_eq_id_iff]
    simp
  tensor X Y := by
    rw [MonoidalCategory.tensorHom_def, pushforwardIdIso_hom_app, pushforwardIdIso_hom_app,
      pushforwardIdIso_hom_app]
    change (pushμ χ X Y).hom ≫ _ = _ ≫ 𝟙 _
    rw [pushμ_hom_eq]
    erw [Category.comp_id, mono_comp_mono, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono]
    refine mono_congr (fun _ => rfl) ?_
    intro
    simp

end VecG

namespace InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple commGroupAutUnit
  groupSkeleton

/-- The 3-cocycle of the lines. -/
abbrev lineCocycle : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
  groupCohomology.mulAbelianCocycles₃.toCocycle cocycle

/-- The group of order two. -/
abbrev Two : Type 1 := Multiplicative (ULift.{1} (ZMod 2))

/-- Its nontrivial element. -/
abbrev Two.gen : Two := Multiplicative.ofAdd ⟨1⟩

/-- Isomorphism classes of invertible lines of `ℤ/3` have order dividing three. -/
theorem units_pow_three (a : (Skeleton lines.carrier)ˣ) : a ^ 3 = 1 := by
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
  let g : Multiplicative (ZMod 3) := VecG.Obj.deg (show VecG ℂ lineCocycle from x) i
  let e : x ≅ (VecG.single ℂ lineCocycle g : lines.carrier) := (@asIso _ _ _ _ _ hi).symm
  have hs : ∀ p q : Multiplicative (ZMod 3),
      toSkeleton (VecG.single ℂ lineCocycle p : lines.carrier) *
          toSkeleton (VecG.single ℂ lineCocycle q) =
        toSkeleton (VecG.single ℂ lineCocycle (p * q)) := fun p q => by
    rw [← Skeleton.toSkeleton_tensorObj]
    exact congr_toSkeleton_of_iso
      (VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1))
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, Units.val_one, ← ha,
    show toSkeleton x = toSkeleton (VecG.single ℂ lineCocycle g : lines.carrier) from
      congr_toSkeleton_of_iso e]
  erw [pow_three, hs, hs]
  have hg : ∀ q : Multiplicative (ZMod 3), q * (q * q) = 1 := by decide
  rw [hg]
  rfl

/-- Inversion is an involution. -/
theorem inversionAut_mul_self :
    (toSkeleton inversionAut : Skeleton (BraidedAutGroupoid ℂ lines.carrier)) *
      toSkeleton inversionAut = 1 := by
  let φ := inversion.toCocycleHom
  let χ : VecG.CocycleHom (k := ℂ) lineCocycle lineCocycle := ⟨MonoidHom.id _, fun _ _ _ => rfl⟩
  let _ : (VecG.pushforward φ).Monoidal := VecG.pushforward_monoidal φ
  let _ : (VecG.pushforward χ).Monoidal := VecG.pushforward_monoidal χ
  let e := VecG.pushforwardCompIso φ φ χ (fun a => (inv_inv a).symm) ≪≫
    VecG.pushforwardIdIso χ (fun _ => rfl)
  have h₁ := VecG.isMonoidal_pushforwardCompIso φ φ χ (fun a => (inv_inv a).symm)
  have h₂ := VecG.isMonoidal_pushforwardIdIso χ (fun _ => rfl)
  have he : NatTrans.IsMonoidal e.hom := inferInstanceAs (NatTrans.IsMonoidal (_ ≫ _))
  rw [← Skeleton.toSkeleton_tensorObj]
  exact (congr_toSkeleton_of_iso (BraidedEquivalenceGroupoid.isoMk
    (F := inversionAut ⊗ inversionAut) (G := 𝟙_ (BraidedAutGroupoid ℂ lines.carrier)) e he)).trans
      Skeleton.one_eq.symm

/-- **A lift of inversion**, and it moves a line. -/
theorem exists_lift_inversion :
    ∃ L : MonoidalFunctor (Discrete Two) (BraidedAutGroupoid ℂ lines.carrier),
      IsEmpty ((autFunctor L Two.gen).obj
        (VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1)) ≅
          VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1)) := by
  let s : Skeleton (BraidedAutGroupoid ℂ lines.carrier) := toSkeleton inversionAut
  have hs : s * s = 1 := inversionAut_mul_self
  let c : Two →* Skeleton (BraidedAutGroupoid ℂ lines.carrier) :=
    { toFun := fun g => if g = 1 then 1 else s
      map_one' := if_pos rfl
      map_mul' := by
        have h2 : ∀ g : Two, g = 1 ∨ g = Two.gen := by decide
        have hne : Two.gen ≠ 1 := by decide
        have hsq : (Two.gen * Two.gen) = 1 := by decide
        intro g h
        rcases h2 g with rfl | rfl <;> rcases h2 h with rfl | rfl <;> simp [hne, hsq, hs] }
  obtain ⟨-, -, Φ, -, -⟩ := exists_units_mulEquiv_aut_unit (k := ℂ) lines_hasTrivialMugerCenter
  have hA : ∀ a : Additive (Aut (𝟙_ (BraidedAutGroupoid ℂ lines.carrier))), 3 • a = 0 :=
    fun a => by
      refine Additive.toMul.injective ?_
      rw [toMul_nsmul, toMul_zero, ← Φ.apply_symm_apply (Additive.toMul a), ← map_pow,
        units_pow_three, map_one]
  obtain ⟨F⟩ := (nonempty_lift_iff_obstructionClass_eq_zero c).2
    (groupCohomology.three_eq_zero_of_coprime hA (by decide) _)
  refine ⟨F.1, ⟨fun i => ?_⟩⟩
  have hc : c Two.gen = s := (if_neg (show Two.gen ≠ 1 by decide) :
    (if Two.gen = 1 then 1 else s) = s)
  obtain ⟨j⟩ := _root_.Quotient.exact ((F.2 Two.gen).trans hc)
  have j' := (ObjectProperty.ι _).mapIso j.hom.iso
  let f : autFunctor F.1 Two.gen ≅ inversionFunctor :=
    ⟨j'.hom.hom, j'.inv.hom, congrArg (fun t => t.hom) j'.hom_inv_id,
      congrArg (fun t => t.hom) j'.inv_hom_id⟩
  have e : VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1)⁻¹ ≅
      VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1) :=
    ((f.app (VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1))).symm ≪≫ i :)
  obtain ⟨i', hj⟩ := VecG.exists_deg_eq_of_iso e PUnit.unit
  exact absurd (show (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3))⁻¹ =
    Multiplicative.ofAdd 1 from hj) (by decide)

/-- **An extension that fixes the lines has no such lift.** -/
theorem isEmpty_liftedExtension_of_fixes
    (L : MonoidalFunctor (Discrete Two) (BraidedAutGroupoid ℂ lines.carrier))
    (hL : IsEmpty ((autFunctor L Two.gen).obj
      (VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1)) ≅
        VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1)))
    (X : BraidedGCrossedExtension ℂ Two lines.carrier)
    (hX : ∀ b : lines.carrier, Nonempty ((X.total.crossed.action.F Two.gen).obj
      (X.emb.obj b).obj ≅ (X.emb.obj b).obj)) :
    IsEmpty { E : LiftedExtension L // E.extension = X } := by
  refine ⟨fun ⟨E, hE⟩ => ?_⟩
  subst hE
  obtain ⟨e⟩ := hX (VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1))
  have := E.extension.isEquivalence
  exact hL.false (E.incl.preimageIso
    ((((E.extension.total.crossed.grading.component 1).ι).mapIso
      ((E.liftIso _).app _)).symm ≪≫ e))

end InversionExample

end TensorCat

end
