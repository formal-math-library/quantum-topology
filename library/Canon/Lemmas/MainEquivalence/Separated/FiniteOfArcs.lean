/-
Finiteness of algebras, tested on formal arcs.
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Disc
import Canon.Lemmas.MainEquivalence.Separated.FormalArcs
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Formal arcs detect finiteness

Let `B` be an algebra of finite type over an algebraically closed field `K` of characteristic zero
and `C` a `B`-algebra of finite type.  Suppose that a map from `C` to `K⸨X⸩` has its values in
`K⟦X⟧` as soon as its restriction to `B` has.  Then `C` is a finite `B`-module.

## Main result

* `MainEquivalence.finite_of_arcs`
-/

universe u

open AlgebraicGeometry CategoryTheory
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] {B C : Type u} [CommRing B]
  [CommRing C] [Algebra K B] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
  [Algebra.FiniteType K B] [Algebra.FiniteType B C]

/-- If some valuation ring does not contain the values of an extension, some formal arc does not
either. -/
theorem exists_arc_of_notMem {V L : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [Field L]
    [Algebra V L] [IsFractionRing V L] {β : B →+* V} {φ : C →+* L}
    (hφ : ∀ b, φ (algebraMap B C b) = algebraMap V L (β b)) {c : C}
    (hc : φ c ∉ Set.range (algebraMap V L)) :
    ∃ (f : B →ₐ[K] K⟦X⟧) (g : C →ₐ[K] K⸨X⸩) (y : C),
      (∀ b, g (algebraMap B C b) = algebraMap K⟦X⟧ K⸨X⸩ (f b)) ∧
        g y ∉ Set.range (algebraMap K⟦X⟧ K⸨X⸩) := by
  classical
  let _ : Algebra K L := (φ.comp (algebraMap K C)).toAlgebra
  let φ' : C →ₐ[K] L := { φ with commutes' := fun _ => rfl }
  let v := ValuationRing.valuation V L
  have hv (x : L) : v x ≤ 1 ↔ x ∈ Set.range (algebraMap V L) := ValuationRing.mem_integer_iff V L x
  have hB (b : B) : v (φ (algebraMap B C b)) ≤ 1 := (hv _).2 ⟨β b, (hφ b).symm⟩
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := B) (A := C)
  obtain ⟨t', ht'⟩ := Algebra.FiniteType.out (R := K) (A := B)
  -- a generator of largest value
  obtain ⟨y₀, hy₀, hy₀v⟩ : ∃ y ∈ t, ¬ v (φ y) ≤ 1 := by
    by_contra! h
    refine hc ((hv _).1 ?_)
    have hc' : c ∈ Algebra.adjoin B (t : Set C) := ht ▸ Algebra.mem_top
    clear hc
    induction hc' using Algebra.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap r => exact hB r
    | add x y _ _ hx hy => exact φ.map_add x y ▸ v.map_add_le hx hy
    | mul x y _ _ hx hy => exact φ.map_mul x y ▸ v.map_mul (φ x) (φ y) ▸ mul_le_one' hx hy
  obtain ⟨y, -, hyt⟩ := t.exists_max_image (fun y => v (φ y)) ⟨y₀, hy₀⟩
  have hyv : 1 < v (φ y) := (not_le.1 hy₀v).trans_le (hyt y₀ hy₀)
  have hy0 : φ y ≠ 0 := fun h => by simp [h] at hyv
  -- the functions regular at the centre of the valuation
  let A : Subalgebra K L := Algebra.adjoin K
    ((fun b => φ (algebraMap B C b)) '' t' ∪ ({(φ y)⁻¹} ∪ (fun z => φ z * (φ y)⁻¹) '' t))
  have : Algebra.FiniteType K A := (Subalgebra.fg_iff_finiteType _).1
    (Subalgebra.fg_def.2 ⟨_, (t'.finite_toSet.image _).union
      ((Set.finite_singleton _).union (t.finite_toSet.image _)), rfl⟩)
  have hs : (φ y)⁻¹ ∈ A := Algebra.subset_adjoin (.inr (.inl rfl))
  have hAv {x : L} (hx : x ∈ A) : v x ≤ 1 := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨b, -, rfl⟩ | rfl | ⟨z, hz, rfl⟩
      · exact hB b
      · rw [map_inv₀]
        exact inv_le_one_of_one_le₀ hyv.le
      · rw [map_mul, map_inv₀]
        exact mul_inv_le_one_of_le₀ (hyt z hz) zero_le
    | algebraMap r =>
      change v (φ (algebraMap K C r)) ≤ 1
      exact IsScalarTower.algebraMap_apply K B C r ▸ hB _
    | add x y _ _ hx hy => exact v.map_add_le hx hy
    | mul x y _ _ hx hy => exact v.map_mul x y ▸ mul_le_one' hx hy
  let s : A := ⟨_, hs⟩
  have hs0 : s ≠ 0 := fun h => inv_ne_zero hy0 (congrArg Subtype.val h)
  have hsu : ¬IsUnit s := fun h => by
    obtain ⟨a, ha⟩ := h.exists_right_inv
    have ha' : (φ y)⁻¹ * a = 1 := congrArg Subtype.val ha
    rw [inv_mul_eq_one₀ hy0] at ha'
    exact hyv.not_ge (ha' ▸ hAv a.2)
  obtain ⟨γ, hγ, hγX⟩ := exists_arc K hs0 hsu
  -- the extension to the functions with a pole at the centre
  have hBA (b : B) : φ (algebraMap B C b) ∈ A := by
    have h : (φ'.comp (IsScalarTower.toAlgHom K B C)).range ≤ A := by
      rw [← Algebra.map_top, ← ht', AlgHom.map_adjoin]
      exact Algebra.adjoin_mono Set.subset_union_left
    exact h ⟨b, rfl⟩
  let f : B →ₐ[K] A := (φ'.comp (IsScalarTower.toAlgHom K B C)).codRestrict A hBA
  let D := Localization.Away s
  have hsD {y : Submonoid.powers s} : (y : A) ≠ 0 := by
    obtain ⟨_, n, rfl⟩ := y
    exact pow_ne_zero n hs0
  let ι : D →ₐ[K] L := IsLocalization.liftAlgHom (M := Submonoid.powers s) (f := A.val)
    fun y => isUnit_iff_ne_zero.2 fun h => hsD (Subtype.ext h)
  have hιA (a : A) : ι (algebraMap A D a) = a := IsLocalization.lift_eq _ a
  have hγ' : algebraMap K⟦X⟧ K⸨X⸩ (γ s) ≠ 0 := fun h =>
    hγ (FaithfulSMul.algebraMap_injective K⟦X⟧ K⸨X⸩ (h.trans (map_zero _).symm))
  let δ : D →ₐ[K] K⸨X⸩ := IsLocalization.liftAlgHom (M := Submonoid.powers s)
    (f := (IsScalarTower.toAlgHom K K⟦X⟧ K⸨X⸩).comp γ) fun ⟨_, n, h⟩ => h ▸ by
      simpa using (isUnit_iff_ne_zero.2 hγ').pow n
  have hδA (a : A) : δ (algebraMap A D a) = algebraMap K⟦X⟧ K⸨X⸩ (γ a) :=
    IsLocalization.lift_eq _ a
  have hι : Function.Injective ι := by
    refine (injective_iff_map_eq_zero ι).2 fun d hd => ?_
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s d
    have ha0 : a = 0 := Subtype.ext <| by rw [← hιA, ← ha, map_mul, hd, zero_mul]; rfl
    have hu : IsUnit (algebraMap A D s ^ n) := (IsLocalization.Away.algebraMap_isUnit s).pow n
    rwa [ha0, map_zero, hu.mul_left_eq_zero] at ha
  have hιy : ι (IsLocalization.Away.invSelf s) = φ y := by
    have h := congrArg ι (IsLocalization.Away.mul_invSelf (S := D) s)
    rw [map_mul, hιA, map_one] at h
    exact (inv_mul_eq_one₀ hy0).1 h ▸ rfl
  have hC (c : C) : φ' c ∈ ι.range := by
    have hc' : c ∈ Algebra.adjoin B (t : Set C) := ht ▸ Algebra.mem_top
    induction hc' using Algebra.adjoin_induction with
    | mem x hx =>
      have hxA : φ x * (φ y)⁻¹ ∈ A := Algebra.subset_adjoin (.inr (.inr ⟨x, hx, rfl⟩))
      have h := ι.range.mul_mem ⟨_, hιA ⟨_, hxA⟩⟩ ⟨_, hιy⟩
      rwa [inv_mul_cancel_right₀ hy0] at h
    | algebraMap r => exact ⟨_, hιA ⟨_, hBA r⟩⟩
    | add x y _ _ hx hy => exact map_add φ' x y ▸ ι.range.add_mem hx hy
    | mul x y _ _ hx hy => exact map_mul φ' x y ▸ ι.range.mul_mem hx hy
  let g : C →ₐ[K] K⸨X⸩ :=
    δ.comp ((AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (φ'.codRestrict ι.range hC))
  have hg {c : C} {d : D} (h : ι d = φ c) : g c = δ d := by
    change δ ((AlgEquiv.ofInjective ι hι).symm ⟨φ' c, hC c⟩) = δ d
    rw [(AlgEquiv.symm_apply_eq _).2 (Subtype.ext h.symm)]
  refine ⟨γ.comp f, g, y, fun b => (hg (hιA (f b))).trans (hδA _), ?_⟩
  rintro ⟨p, hp⟩
  rw [hg hιy] at hp
  have h := congrArg δ (IsLocalization.Away.mul_invSelf (S := D) s)
  rw [map_mul, hδA, map_one, ← hp, ← map_mul, ← map_one (algebraMap K⟦X⟧ K⸨X⸩)] at h
  have h' := FaithfulSMul.algebraMap_injective K⟦X⟧ K⸨X⸩ h
  exact PowerSeries.X_prime.not_isUnit (isUnit_of_dvd_one (h' ▸ hγX.mul_right p))

/-- **Formal arcs detect finiteness** of an algebra of finite type. -/
theorem finite_of_arcs
    (h : ∀ (f : B →ₐ[K] K⟦X⟧) (g : C →ₐ[K] K⸨X⸩),
      (∀ b, g (algebraMap B C b) = algebraMap K⟦X⟧ K⸨X⸩ (f b)) →
        ∀ c, g c ∈ Set.range (algebraMap K⟦X⟧ K⸨X⸩)) : Module.Finite B C := by
  suffices hi : (algebraMap B C).IsIntegral by
    have : Algebra.IsIntegral B C := ⟨hi⟩
    exact Algebra.IsIntegral.finite
  change (CommRingCat.ofHom (algebraMap B C)).hom.IsIntegral
  rw [← IsIntegralHom.SpecMap_iff, IsIntegralHom.iff_universallyClosed_and_isAffineHom]
  refine ⟨.of_valuativeCriterion _ fun S => ?_, inferInstance⟩
  obtain ⟨V, L, i₁, i₂, ⟨w⟩⟩ := S
  obtain ⟨φ, rfl⟩ := Spec.map_surjective i₁
  obtain ⟨β, rfl⟩ := Spec.map_surjective i₂
  have hφ (b : B) : φ.hom (algebraMap B C b) = algebraMap V L (β.hom b) := by
    rw [← Spec.map_comp, ← Spec.map_comp] at w
    exact congrArg (fun f => f.hom b) (Spec.map_injective w)
  have hV (c : C) : φ.hom c ∈ (algebraMap V L).range := by
    by_contra hc
    obtain ⟨f, g, y, hfg, hy⟩ := exists_arc_of_notMem K hφ hc
    exact hy (h f g hfg y)
  let e : V ≃+* (algebraMap V L).range := .ofBijective (algebraMap V L).rangeRestrict
    ⟨fun x y h => IsFractionRing.injective V L (congrArg Subtype.val h),
      (algebraMap V L).rangeRestrict_surjective⟩
  let ψ : C →+* V := e.symm.toRingHom.comp (φ.hom.codRestrict _ hV)
  have hψ (c : C) : algebraMap V L (ψ c) = φ.hom c :=
    congrArg Subtype.val (e.apply_symm_apply ⟨φ.hom c, hV c⟩)
  refine ⟨⟨⟨Spec.map (CommRingCat.ofHom ψ), ?_, ?_⟩⟩⟩
  · rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hψ))
  · rw [← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b => ?_))
    exact IsFractionRing.injective V L ((hψ _).trans (hφ b))

end MainEquivalence
