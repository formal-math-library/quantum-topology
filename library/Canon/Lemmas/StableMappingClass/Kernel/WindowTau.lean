/-
The Johnson homomorphism and the extension along a choice of handles.
-/
import Canon.Lemmas.StableMappingClass.Johnson.TauValues
import Canon.Lemmas.StableMappingClass.Torelli.FirstHandles
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.StandardStabiliser
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.HandleTwist

/-!
# Windows and the Johnson homomorphism

Extension along an increasing choice `T` of handles maps the word Torelli group of the chosen
handles to that of all the handles, carries the value of `tau` along the inclusion of exponent
vectors, and carries separating twists to conjugates of separating twists.

## Main results

* `StableMappingClass.Kernel.torelliExt`: extension on the word Torelli groups.
* `StableMappingClass.Kernel.tau_torelliExt`: naturality of `tau`.
* `StableMappingClass.Kernel.mk_ext_sepTwist`: separating twists stay in a normal subgroup.
-/

open scoped commutatorElement IsMulCommutative
open Surface.Johnson (Homology wordStabilizer form expo cls)
open StableMappingClass.Johnson (tau wordTorelli isJohnsonValue_map isJohnsonValue_tau)
open StableMappingClass.Handles

noncomputable section

namespace StableMappingClass.Kernel

variable {k g : ℕ}

/-- Extension along a choice of handles, on the word Torelli groups. -/
def torelliExt (T : Fin k ↪o Fin g) : wordTorelli k →* wordTorelli g :=
  ((ext T).comp (wordTorelli k).subtype).codRestrict _ fun α => ext_mem_wordTorelli T α.2

/-- The automorphism under an extension. -/
@[simp] theorem coe_torelliExt (T : Fin k ↪o Fin g) (α : wordTorelli k) :
    (torelliExt T α : MulAut (FreeGroup (Fin g ⊕ Fin g))) = ext T α.1 :=
  rfl

/-- A generator of another handle is orthogonal to the chosen vectors. -/
theorem form_inclVec_single_eq_zero (T : Fin k ↪o Fin g) {x : Fin g ⊕ Fin g}
    (hx : Sum.elim id id x ∉ Set.range T) :
    (LinearMap.flip form (Finsupp.single x 1)) ∘ₗ Unimodular.inclVec T = 0 := by
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  have hne : ∀ i, T i ≠ Sum.elim id id x := fun i h => hx ⟨i, h⟩
  rcases x with j | j <;> rcases y with i | i <;>
    simp_all [Unimodular.inclVec, Surface.Johnson.form_single, Matrix.J]

/-- **Naturality.**  The value of an extension is the image of the value. -/
theorem tau_torelliExt (T : Fin k ↪o Fin g) (α : wordTorelli k) :
    (tau g (torelliExt T α)).toAdd =
      exteriorPower.map 3 (Unimodular.inclVec T) (tau k α).toAdd := by
  set t := exteriorPower.map 3 (Unimodular.inclVec T) (tau k α).toAdd with ht
  suffices h : tau g (torelliExt T α) = Multiplicative.ofAdd t by rw [h, toAdd_ofAdd]
  refine Johnson.tau_eq_ofAdd_of_generators _ _ fun x => ?_
  rw [coe_torelliExt]
  revert x
  refine forall_gen T (p := fun x => cls (ext T α.1 (FreeGroup.of x)) =
    Surface.Johnson.val (Johnson.displacementOf g t (Finsupp.single x 1)) * cls (FreeGroup.of x))
    (fun y => ?_) fun x hx => ?_
  · have hcls : ∀ w : FreeGroup (Fin g ⊕ Fin g), ∀ m,
        cls ((skip T m)⁻¹ * w * skip T m) = cls w := fun w m => by
      have h := Johnson.cls_conj (skip T m)⁻¹ w
      rwa [inv_inv, Surface.Johnson.expo_inv, expo_skip, neg_zero, map_zero,
        LinearMap.zero_apply, Surface.Johnson.val_zero, one_mul] at h
    have hv := isJohnsonValue_map (Unimodular.inclVec T) (k := 1) (Q' := form) rfl
      (fun a b => by rw [one_mul, Unimodular.form_inclVec]) (isJohnsonValue_tau α)
    rw [one_smul, ← ht] at hv
    obtain ⟨n, u, v, huv, hsum⟩ := hv (FreeGroup.of y)
    have hy : cls (incl T (FreeGroup.of y)) = cls (FreeGroup.of (Sum.map T T y)) := by
      rw [incl_of, inclGen]
      exact (hcls _ (T (Sum.elim id id y))).symm.trans (congrArg cls (by group))
    have himage : incl T (α.1 (FreeGroup.of y) * (FreeGroup.of y)⁻¹ *
        ((List.ofFn fun i => ⁅u i, v i⁆).prod)⁻¹) ∈
        (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 := by
      have hle : ((⊤ : Subgroup (FreeGroup (Fin k ⊕ Fin k))).map (incl T)).lowerCentralSeries 2 ≤
          (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 := by
        simp only [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
        exact Subgroup.commutator_mono (Subgroup.commutator_mono le_top le_top) le_top
      exact hle (Subgroup.map_lowerCentralSeries _ (incl T) 2 ▸ ⟨_, huv, rfl⟩)
    have e : incl T (List.ofFn fun i => ⁅u i, v i⁆).prod =
        (List.ofFn fun i => ⁅incl T (u i), incl T (v i)⁆).prod := by
      rw [map_list_prod, List.map_ofFn]
      exact congrArg List.prod (congrArg List.ofFn (funext fun i => map_commutatorElement _ _ _))
    have h1 : cls (incl T (α.1 (FreeGroup.of y))) =
        cls (List.ofFn fun i => ⁅incl T (u i), incl T (v i)⁆).prod *
          cls (incl T (FreeGroup.of y)) := by
      refine mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 ?_)
      rw [← map_inv, ← map_mul, ← map_inv, ← map_mul, ← e, ← map_inv, ← map_mul, ← map_inv,
        ← map_mul]
      exact (QuotientGroup.eq_one_iff _).2 himage
    rw [ext_apply, extHom_of_map, hcls]
    refine h1.trans ?_
    rw [hy, Johnson.cls_prod_commutator]
    congr 2
    refine congrArg (Johnson.bracketTwo g) (Subtype.ext ?_)
    simp only [Submodule.coe_sum, Unimodular.expo_incl]
    refine hsum.trans ?_
    simp [Johnson.contractThree, Unimodular.inclVec, Finsupp.mapDomain_single]
    rfl
  · rw [ext_of_notMem T α.1 hx]
    have h0 : Johnson.displacementOf g t (Finsupp.single x 1) = 0 := by
      rw [Johnson.displacementOf, LinearMap.mk₂_apply]
      refine (congrArg (Johnson.bracketTwo g) (Subtype.ext ?_)).trans (map_zero _)
      simp only [Johnson.contractThree, LinearMap.codRestrict_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, ZeroMemClass.coe_zero, ht, Johnson.coe_exteriorPower_map]
      rw [Johnson.contractLeft_map, form_inclVec_single_eq_zero T hx, map_zero,
        LinearMap.zero_apply, map_zero]
    rw [h0, Surface.Johnson.val_zero, one_mul]

/-- Extensions of separating twists lie in every normal subgroup holding the separating twists. -/
theorem mk_ext_sepTwist {K : Subgroup (wordStabilizer g)} (hK : K.Normal)
    (hsep : ∀ p q (hq : q ≤ g), Torelli.sepTwist p q hq ∈ K) (T : Fin k ↪o Fin g)
    {p q : ℕ} (hq : q ≤ k) :
    (⟨ext T (Torelli.sepTwist p q hq), ext_mem_wordStabilizer T (Torelli.sepTwist p q hq).2⟩ :
      wordStabilizer g) ∈ K := by
  have hk : k ≤ g := by simpa using Fintype.card_le_of_injective T T.injective
  obtain ⟨σ, hσ, e⟩ := exists_conj_ext_eq hk T
  convert hK.conj_mem _ (hsep p q (hq.trans hk)) ⟨σ, hσ⟩ using 1
  exact Subtype.ext ((e _).trans (by rw [Torelli.ext_firstHandles_sepTwist hk hq]; rfl))

end StableMappingClass.Kernel
