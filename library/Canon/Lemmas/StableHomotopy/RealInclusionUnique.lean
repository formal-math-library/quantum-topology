import Canon.Lemmas.FurtherNotions.CharacterDual.TorsionStems
import Canon.Lemmas.StableHomotopy.DeformationClassDegree
import Canon.Lemmas.StableHomotopy.DiscreteTorsion
import Canon.Lemmas.StableHomotopy.SwapTransfer

/-!
# Uniqueness of the inclusion of `I_{ℤ(1)}^γ` in `Hℂ`

Two equivariant maps that are the inclusion of `ℤ(1)` in `ℂ` with complex conjugation, from twists
by `γ` of spectra `I_{ℤ(1)}`, are isomorphic as arrows of the Borel homotopy category.

The identification of the sources is unique up to sign on `ℤ(1)`, and the sign extends to `ℂ`. The
resulting isomorphism of the targets commutes with the involutions on `π_0`, hence as a class, and
it comes from a unique equivariant class, as the homotopy groups are uniquely divisible.

## Main results

* `GSpectrum.exists_iso_of_conj`: the uniqueness of `Hℂ` with complex conjugation.
* `GSpectrum.IsRealExponentialInclusion.exists_iso`: the uniqueness of the inclusion.
-/

open CategoryTheory

noncomputable section

/-- An isomorphism of a group with the kernel `ℤ(1)` of the exponential is unique up to sign. -/
theorem Complex.exists_eq_zpow_of_range_eq {K : Type*} [Group K] {χ χ' : K →* Multiplicative ℂ}
    (h : Function.Injective χ)
    (hr : Set.range χ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})
    (hr' : Set.range χ' = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ ∀ z, χ' z = χ z ^ m := by
  let τ : Multiplicative ℂ := Multiplicative.ofAdd (2 * Real.pi * Complex.I)
  have hτ : τ ∈ {ζ : Multiplicative ℂ | Complex.exp (Multiplicative.toAdd ζ) = 1} :=
    Complex.exp_two_pi_mul_I
  have hgen : ∀ ζ : Multiplicative ℂ, Complex.exp (Multiplicative.toAdd ζ) = 1 →
      ∃ k : ℤ, ζ = τ ^ k := fun ζ hζ =>
    (Complex.exp_eq_one_iff.1 hζ).imp fun k hk =>
      Multiplicative.toAdd.injective (hk.trans (zsmul_eq_mul _ k).symm)
  obtain ⟨x, hx⟩ := (Set.ext_iff.1 hr τ).2 hτ
  obtain ⟨x', hx'⟩ := (Set.ext_iff.1 hr' τ).2 hτ
  have hgx (z : K) : ∃ k : ℤ, z = x ^ k := by
    obtain ⟨k, hk⟩ := hgen _ ((Set.ext_iff.1 hr _).1 ⟨z, rfl⟩)
    exact ⟨k, h (by rw [hk, map_zpow, hx])⟩
  obtain ⟨m, hm⟩ := hgen _ ((Set.ext_iff.1 hr' _).1 ⟨x, rfl⟩)
  obtain ⟨k, rfl⟩ := hgx x'
  have hmk : m * k = 1 := by
    rw [map_zpow, hm, ← zpow_mul] at hx'
    have h2 := congrArg Multiplicative.toAdd hx'
    rw [toAdd_zpow, zsmul_eq_mul] at h2
    exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero (h2.trans (one_mul _).symm)
  refine ⟨m, Int.eq_one_or_neg_one_of_mul_eq_one hmk, fun z => ?_⟩
  obtain ⟨j, rfl⟩ := hgx z
  rw [map_zpow, map_zpow, hx, hm, ← zpow_mul, ← zpow_mul, mul_comm]

namespace GSpectrum

variable {J J' : SequentialSpectrum.{0}}

/-- Isomorphic spectra have isomorphic twists by `γ`. -/
theorem nonempty_iso_gammaTwist_trivial
    (e : SequentialSpectrum.toHomotopyCategory.obj J ≅
      SequentialSpectrum.toHomotopyCategory.obj J') :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj (gammaTwist ((trivial ℤˣ).obj J)) ≅
      (toBorelHomotopyCategory ℤˣ).obj (gammaTwist ((trivial ℤˣ).obj J'))) := by
  obtain ⟨ρ, hρ⟩ := SequentialSpectrum.Roof.exists_toHom_eq e.hom
  have : IsIso ρ.toHom := hρ ▸ inferInstance
  have key {A B : SequentialSpectrum.{0}} (f : A ⟶ B) (hf : SequentialSpectrum.weakEquivalences f) :
      borelWeakEquivalences ℤˣ (signLoopMap (suspensionMap ((trivial ℤˣ).map f))) :=
    (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      (SequentialSpectrum.weakEquivalences_suspensionMap f hf)
  exact ⟨(Localization.isoOfHom (toBorelHomotopyCategory ℤˣ) (borelWeakEquivalences ℤˣ) _
      (key ρ.back ρ.back_mem)).symm ≪≫
    Localization.isoOfHom (toBorelHomotopyCategory ℤˣ) (borelWeakEquivalences ℤˣ) _
      (key ρ.fwd ρ.weakEquivalences_fwd)⟩

section Conjugation

variable {C C' : GSpectrum.{0} ℤˣ} {ι : C.toSequentialSpectrum.homotopyGroup 0 →* Multiplicative ℂ}
  {ι' : C'.toSequentialSpectrum.homotopyGroup 0 →* Multiplicative ℂ}
  (hdiv : ∀ n : ℤ, Function.Bijective fun z : C'.toSequentialSpectrum.homotopyGroup n => z ^ 2)
  (hR : C'.toSequentialSpectrum.RepresentsCharacters ι')
include hdiv hR

/-- Classes of equivariant maps into a spectrum `Hℂ` with involution are equal if they are equal on
`π_0`. -/
theorem eq_of_forall_character_eq {A : GSpectrum.{0} ℤˣ} {φ ψ : BorelHomotopyClasses A C'}
    (h : ∀ z, ι' (((SequentialSpectrum.hoHomotopyGroupCommGrp 0).map (hoForget.map φ)).hom z) =
      ι' (((SequentialSpectrum.hoHomotopyGroupCommGrp 0).map (hoForget.map ψ)).hom z)) :
    φ = ψ := by
  refine sub_eq_zero.1 (eq_zero_of_hoForget_map_eq_zero hdiv ?_)
  exact hoForget.map_sub.trans (sub_eq_zero.2 ((hR _).1 (MonoidHom.ext h)))

/-- The spectrum `Hℂ` with complex conjugation is determined, up to isomorphism in the homotopy
category, by its homotopy. -/
theorem exists_iso_of_conj (hC : C.toSequentialSpectrum.IsEilenbergMacLane ι)
    (hC' : C'.toSequentialSpectrum.IsEilenbergMacLane ι')
    (hι : ∀ z, Multiplicative.toAdd
        (ι (SequentialSpectrum.Hom.homotopyGroupMap (C.actMap (-1)) 0 z)) =
      starRingEnd ℂ (Multiplicative.toAdd (ι z)))
    (hι' : ∀ z, Multiplicative.toAdd
        (ι' (SequentialSpectrum.Hom.homotopyGroupMap (C'.actMap (-1)) 0 z)) =
      starRingEnd ℂ (Multiplicative.toAdd (ι' z))) :
    ∃ φ : (toBorelHomotopyCategory ℤˣ).obj C ≅ (toBorelHomotopyCategory ℤˣ).obj C', ∀ z, ι'
      (((SequentialSpectrum.hoHomotopyGroupCommGrp 0).map (hoForget.map φ.hom)).hom z) = ι z := by
  let P := SequentialSpectrum.toHomotopyCategory.{0}
  obtain ⟨b, hbi, hb⟩ :=
    FurtherNotions.CharacterDual.exists_isIso_of_isEilenbergMacLane (.of_divisible ℂ) hC hC'
  have hσ : P.map (C.actMap (-1)) ≫ b = b ≫ P.map (C'.actMap (-1)) := by
    refine (hR _).1 (MonoidHom.ext fun z => Multiplicative.toAdd.injective ?_)
    have h1 := congrArg ι' (SequentialSpectrum.map_comp_hom_apply
      (F := SequentialSpectrum.hoHomotopyGroupCommGrp 0) (P.map (C.actMap (-1))) b z)
    have h2 := congrArg ι' (SequentialSpectrum.map_comp_hom_apply
      (F := SequentialSpectrum.hoHomotopyGroupCommGrp 0) b (P.map (C'.actMap (-1))) z)
    exact (congrArg _ (h1.trans (hb _))).trans ((hι z).trans ((congrArg
      (fun w => starRingEnd ℂ (Multiplicative.toAdd w)) (hb z).symm).trans
        ((hι' _).symm.trans (congrArg _ h2.symm))))
  obtain ⟨φ, hφ⟩ := exists_hoForget_map_eq hdiv b hσ
  have : IsIso (hoForget.map φ) := hφ ▸ hbi
  have : IsIso φ := isIso_of_isIso_hoForget_map φ
  exact ⟨asIso φ, fun z => (congrArg (fun g : SequentialSpectrum.HomotopyClasses _ _ =>
    ι' (((SequentialSpectrum.hoHomotopyGroupCommGrp 0).map g).hom z)) hφ).trans (hb z)⟩

end Conjugation

/-- The inclusion of `I_{ℤ(1)}^γ` in `Hℂ` is unique up to isomorphism in the homotopy category. -/
theorem IsRealExponentialInclusion.exists_iso {C C' : GSpectrum.{0} ℤˣ}
    {i : gammaTwist ((trivial ℤˣ).obj J) ⟶ C} {i' : gammaTwist ((trivial ℤˣ).obj J') ⟶ C'}
    (h : IsRealExponentialInclusion J 0 i) (h' : IsRealExponentialInclusion J' 0 i')
    (e : SequentialSpectrum.toHomotopyCategory.obj J ≅
      SequentialSpectrum.toHomotopyCategory.obj J') :
    ∃ (a : (toBorelHomotopyCategory ℤˣ).obj (gammaTwist ((trivial ℤˣ).obj J)) ≅
        (toBorelHomotopyCategory ℤˣ).obj (gammaTwist ((trivial ℤˣ).obj J')))
      (b : (toBorelHomotopyCategory ℤˣ).obj C ≅ (toBorelHomotopyCategory ℤˣ).obj C'),
      (toBorelHomotopyCategory ℤˣ).map i ≫ b.hom =
        a.hom ≫ (toBorelHomotopyCategory ℤˣ).map i' := by
  have key {J : SequentialSpectrum.{0}} {C : GSpectrum.{0} ℤˣ}
      {i : gammaTwist ((trivial ℤˣ).obj J) ⟶ C} (h : IsRealExponentialInclusion J 0 i) :
      J.IsAndersonDual 0 ∧
        (∀ k : ℤ, k ≠ 0 → Subsingleton (C.toSequentialSpectrum.homotopyGroup k)) ∧
        Complex.IsPeriodInclusion (SequentialSpectrum.Hom.homotopyGroupMap (C.actMap (-1)) 0)
          (SequentialSpectrum.Hom.homotopyGroupMap i.hom 0) := h
  have hdiv := h'.bijective_pow 2 two_pos
  obtain ⟨hJ, hC, ι, hι, hconj, hinj, hr⟩ := key h
  obtain ⟨-, hC', ι', hι', hconj', -, hr'⟩ := key h'
  obtain ⟨a⟩ := nonempty_iso_gammaTwist_trivial e
  let α := SequentialSpectrum.homotopyGroupMulEquivOfIso (hoForget.mapIso a) 0
  -- the two identifications of `π_0 J` with `ℤ(1)` differ by a sign
  obtain ⟨m, hm, hχ⟩ := Complex.exists_eq_zpow_of_range_eq
    (χ := ι.comp (SequentialSpectrum.Hom.homotopyGroupMap i.hom 0))
    (χ' := (ι'.comp (SequentialSpectrum.Hom.homotopyGroupMap i'.hom 0)).comp α.toMonoidHom)
    (hι.1.comp hinj) hr ((α.surjective.range_comp _).trans hr')
  have hpow : Function.Bijective fun ζ : Multiplicative ℂ => ζ ^ m := by
    rcases hm with rfl | rfl
    · simpa using! Function.bijective_id
    · simpa using (Equiv.inv (Multiplicative ℂ)).bijective
  -- the isomorphism of `Hℂ` that extends it
  have hR := FurtherNotions.CharacterDual.representsCharacters_of_isEilenbergMacLane
    (fun _ hj => FurtherNotions.CharacterDual.isMulTorsion_of_isAndersonDual hJ hj) ⟨hι', hC'⟩
  obtain ⟨φ, hφ⟩ := exists_iso_of_conj hdiv hR (ι := (zpowGroupHom m).comp ι) ⟨hpow.comp hι, hC⟩
    ⟨hι', hC'⟩ (fun z => (toAdd_zpow _ _).trans ((congrArg (m • ·) (hconj z)).trans
      ((map_zsmul (starRingEnd ℂ) _ _).symm.trans (congrArg _ (toAdd_zpow _ _).symm)))) hconj'
  refine ⟨a, φ, eq_of_forall_character_eq hdiv hR fun z => ?_⟩
  let Q := toBorelHomotopyCategory ℤˣ
  exact (congrArg ι' (hoForget_map_comp_apply (Q.map i) φ.hom 0 z)).trans ((hφ _).trans
    ((hχ z).symm.trans (congrArg ι' (hoForget_map_comp_apply a.hom (Q.map i') 0 z).symm)))

end GSpectrum
