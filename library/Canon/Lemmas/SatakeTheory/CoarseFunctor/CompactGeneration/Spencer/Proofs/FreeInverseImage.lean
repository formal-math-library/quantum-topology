import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.TensorConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.InjectiveForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.TransferHom

/-!
# Maps out of the inverse image of the free module

Let `S → C` be a smooth map of smooth algebras over a field of characteristic zero.  The inverse
image of the operators of `S` is the transfer module.  Maps out of it are the elements killed by the
derivations over `S`, so its extensions are the cohomology of the forms along the fibres.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.exists_lift_closedForm`: closed forms lift to injective modules.
* `SatakeTheory.CoarseFunctor.Spencer.ext_transferOperators_eq_zero`: extensions by forms.
* `SatakeTheory.CoarseFunctor.Spencer.subsingleton_hom_of_forms`: **maps out of the inverse image.**
-/

universe u w

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm DerivedGeometry
open SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Point

namespace SatakeTheory.CoarseFunctor.Spencer

section Lift

variable {k h D : Type*} {M J M' : Type w} [Field k] [LieRing h] [Module k h] [LieRingModule h k]
  [LieRinehartRing k h] [Ring D] (ρ : FieldAction k h D) [AddCommGroup M] [Module D M]
  [AddCommGroup J] [Module D J] [AddCommGroup M'] [Module D M'] {i : M →ₗ[D] J}
  (hi : Function.Injective i) {π : J →ₗ[D] M'} (hπ : Function.Surjective π)
  (hiπ : Function.Exact i π) {q : ℕ}
  (hM : ∀ θ : h [⋀^Fin (q + 1)]→ₗ[k] ρ.Connection M, diff (q + 1) θ = 0 → ∃ η, diff q η = θ)

include hi hπ hiπ hM in
/-- **Closed forms lift along a quotient** if the closed forms of the next degree with values in the
kernel are exact. -/
theorem exists_lift_closedForm {θ : h [⋀^Fin q]→ₗ[k] ρ.Connection M'} (hθ : diff q θ = 0) :
    ∃ η : h [⋀^Fin q]→ₗ[k] ρ.Connection J,
      diff q η = 0 ∧ (ρ.map π).compAlternatingMap η = θ := by
  obtain ⟨s, hs⟩ := (ρ.map π).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  obtain ⟨t, ht⟩ := (ρ.map i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  set η := s.compAlternatingMap θ
  have h₁ : (ρ.map π).compAlternatingMap η = θ :=
    AlternatingMap.ext fun v => LinearMap.congr_fun hs (θ v)
  have h₂ : (ρ.map i).compAlternatingMap (t.compAlternatingMap (diff q η)) = diff q η := by
    refine AlternatingMap.ext fun v => ?_
    obtain ⟨m, hm⟩ := (hiπ (diff q η v)).1 <| by
      have := DFunLike.congr_fun (diff_compAlternatingMap (ρ.map_lie π) q η) v
      rw [h₁, hθ] at this
      exact this.symm
    have hm : ρ.map i m = diff q η v := hm
    rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, ← hm]
    exact congrArg (ρ.map i) (LinearMap.congr_fun ht m)
  obtain ⟨ζ, hζ⟩ := hM (t.compAlternatingMap (diff q η)) <| by
    have h := diff_compAlternatingMap (ρ.map_lie i) (q + 1) (t.compAlternatingMap (diff q η))
    rw [h₂, diff_diff] at h
    exact AlternatingMap.ext fun v => hi (DFunLike.congr_fun h.symm v |>.trans (map_zero i).symm)
  refine ⟨η - (ρ.map i).compAlternatingMap ζ, ?_, ?_⟩
  · rw [map_sub, diff_compAlternatingMap (ρ.map_lie i), hζ, h₂, sub_self]
  · refine AlternatingMap.ext fun v => ?_
    have h : ρ.map π (ρ.map i (ζ v)) = 0 := hiπ.apply_apply_eq_zero (ζ v)
    rw [LinearMap.compAlternatingMap_apply, AlternatingMap.sub_apply, map_sub]
    exact (congrArg₂ (· - ·) (DFunLike.congr_fun h₁ v) h).trans (sub_zero _)

end Lift

section Extensions

open Abelian Limits

variable {k S C h : Type u} [Field k] [CharZero k] [CommRing S] [Algebra k S] [Algebra.Smooth k S]
  [CommRing C] [Algebra k C] [Algebra S C] [IsScalarTower k S C] [Algebra.Smooth S C]
  [LieRing h] [Module k h] [FiniteDimensional k h] [LieRingModule h k] [LieRinehartRing k h]
  {ρ : FieldAction k h (differentialOperators k C)}
  (hρ : ∀ a, ρ.coeff a = algebraMap k (differentialOperators k C) a)
  {κ : h →ₗ[k] Derivation S C C} (hκ : IsBaseChange C κ)
  (hρκ : ∀ y, ρ.field y = relativeOperator k S C (κ y))

include hκ hρκ in
/-- Maps out of the transfer module lift along a quotient if the closed forms of degree one along
the fibres with values in the kernel are exact. -/
theorem exists_lift_transferHom {T : ShortComplex (ModuleCat.{u} (differentialOperators k C))}
    (hT : T.ShortExact) (hM : ∀ θ : h [⋀^Fin 1]→ₗ[k] ρ.Connection T.X₁, diff 1 θ = 0 →
      ∃ η, diff 0 η = θ)
    (c : ModuleCat.of (differentialOperators k C) (transferOperators k S C) ⟶ T.X₃) :
    ∃ b, b ≫ T.g = c := by
  have hc (y : h) : ρ.field y • c.hom (transferUnit k S C) = 0 := by
    rw [← map_smul, hρκ]
    exact (congrArg c.hom (Subtype.ext (LinearMap.ext fun s => (κ y).map_algebraMap s))).trans
      (map_zero _)
  obtain ⟨η, hη, hηθ⟩ := exists_lift_closedForm ρ ((ModuleCat.mono_iff_injective T.f).1 hT.mono_f)
    ((ModuleCat.epi_iff_surjective T.g).1 hT.epi_g)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).1 hT.exact) hM
    (θ := AlternatingMap.constOfIsEmpty k h (Fin 0) (ρ.toConnection (c.hom (transferUnit k S C))))
    (AlternatingMap.ext_curryLeft fun y => by
      rw [curryLeft_diff_zero]
      refine AlternatingMap.ext fun v => ?_
      rw [Subsingleton.elim v ![], lieDeriv_zero_apply]
      exact hc y)
  obtain ⟨b, hb, -⟩ := existsUnique_transferHom hκ hρκ T.X₂ (x := ρ.toConnection.symm (η ![]))
    fun y => by
      have := DFunLike.congr_fun (curryLeft_diff_zero y η) ![]
      rw [lieDeriv_zero_apply, hη] at this
      exact this.symm
  refine ⟨ModuleCat.ofHom b, ModuleCat.hom_ext ((existsUnique_transferHom hκ hρκ T.X₃ hc).unique ?_
    rfl)⟩
  exact (congrArg T.g.hom hb).trans (DFunLike.congr_fun hηθ ![])

include hρ hκ hρκ in
/-- **Extensions of the transfer module by forms**: they vanish in a positive degree if the closed
forms of this degree along the fibres are exact. -/
theorem ext_transferOperators_eq_zero [HasExt.{w} (ModuleCat.{u} (differentialOperators k C))]
    (p : ℕ) (M : ModuleCat.{u} (differentialOperators k C))
    (hM : ∀ θ : h [⋀^Fin (p + 1)]→ₗ[k] ρ.Connection M, diff (p + 1) θ = 0 → ∃ η, diff p η = θ)
    (e : Ext (ModuleCat.of (differentialOperators k C) (transferOperators k S C)) M (p + 1)) :
    e = 0 := by
  induction p generalizing M with
  | zero =>
    let T := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    obtain ⟨c, rfl⟩ := Ext.covariant_sequence_exact₁ _ hT e (Ext.eq_zero_of_injective _)
      (zero_add 1)
    obtain ⟨c, rfl⟩ := Ext.homEquiv₀.symm.surjective c
    obtain ⟨b, rfl⟩ := exists_lift_transferHom hκ hρκ hT hM c
    rw [Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hT.comp_extClass]
    exact Ext.comp_zero ..
  | succ p ih =>
    let T := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    obtain ⟨c, rfl⟩ := Ext.covariant_sequence_exact₁ _ hT e (Ext.eq_zero_of_injective _) rfl
    refine (congrArg (fun a => Ext.comp a _ _) (ih _ (fun θ hθ => ?_) c)).trans (Ext.zero_comp ..)
    obtain ⟨η, hη, rfl⟩ := exists_lift_closedForm ρ
      ((ModuleCat.mono_iff_injective T.f).1 hT.mono_f)
      ((ModuleCat.epi_iff_surjective T.g).1 hT.epi_g)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).1 hT.exact) hM hθ
    obtain ⟨ζ, rfl⟩ := exists_diff_eq_of_injective hρ hκ hρκ (Injective.under M) hη
    exact ⟨_, diff_compAlternatingMap (ρ.map_lie T.g.hom) p ζ⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (M : ModuleCat.{u} (differentialOperators k C)) {p : ℕ}
  (hM : ∀ θ : h [⋀^Fin (p + 1)]→ₗ[k] ρ.Connection M, diff (p + 1) θ = 0 → ∃ η, diff p η = θ)

include hρ hκ hρκ hM in
/-- **Maps out of the inverse image of the free module**: they are forms along the fibres.  If the
closed forms of a positive degree with values in a module over the operators are exact, there are no
extensions of this degree of the inverse image of the free module by it. -/
theorem subsingleton_hom_of_forms :
    Subsingleton ((derivedPullback (IsScalarTower.toAlgHom k S C)).obj
      ((DerivedCategory.singleFunctor _ ((p : ℤ) + 1)).obj
        (ModuleCat.of (differentialOperators k S) (differentialOperators k S))) ⟶
      (DerivedCategory.singleFunctor _ 0).obj M) := by
  have : Algebra.Smooth k C := .comp k S C
  have := HasExt.standard (ModuleCat.{u} (differentialOperators k C))
  have hP := isInverseImageAlong_derivedPullback (IsScalarTower.toAlgHom k S C)
  obtain ⟨G, -, -, -, e, -, hG⟩ := exists_derivedInverseImage (k := k) S C
  obtain ⟨a⟩ := hP.nonempty_iso hG.isInverseImageAlong
  obtain ⟨b⟩ := hP.nonempty_shift_iso ((DerivedCategory.singleFunctor _ ((p : ℤ) + 1)).obj
    (ModuleCat.of (differentialOperators k S) (differentialOperators k S))) ((p + 1 : ℕ) : ℤ)
  let c := ((DerivedCategory.singleFunctors (ModuleCat.{u} (differentialOperators k S))).shiftIso
    ((p + 1 : ℕ) : ℤ) 0 ((p : ℤ) + 1) (by simp)).app (ModuleCat.of _ (differentialOperators k S))
  have h₁ : Subsingleton (Ext (ModuleCat.of (differentialOperators k C) (transferOperators k S C)) M
    (p + 1)) := subsingleton_of_forall_eq 0 (ext_transferOperators_eq_zero hρ hκ hρκ p M hM)
  have h₂ : Subsingleton (transferObject k S C ⟶
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦((p + 1 : ℕ) : ℤ)⟧) :=
    Ext.homEquiv.symm.subsingleton
  exact ⟨fun f g => (shiftFunctor _ ((p + 1 : ℕ) : ℤ)).map_injective ((cancel_epi (e.inv ≫
    a.inv.app _ ≫ (derivedPullback _).map c.inv ≫ b.hom)).1 (h₂.elim _ _))⟩

end Extensions

end SatakeTheory.CoarseFunctor.Spencer

end
