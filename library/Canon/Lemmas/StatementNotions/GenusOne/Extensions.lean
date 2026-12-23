/-
Maps out of a resolution of a module without extensions by itself.
-/
import Canon.Lemmas.StatementNotions.GenusOne.HomComplex
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Extensions and resolutions

Lemmas only: the extensions of a module `Y` by itself, computed by a finite resolution.

## Main results

* `StatementNotions.GenusOne.hasProjectiveDimensionLT_of_restrictScalars`: the projective dimension
  over an algebra is the projective dimension over its base, if projectivity can be tested there.
* `StatementNotions.GenusOne.IsTotalResolution.exists_eq_comp_add_comp`: **the maps from the
  resolution to `Y`**, if `Y` has no higher extensions by itself.
-/

universe u

open CategoryTheory LinearMap Abelian

namespace StatementNotions.GenusOne

/-- If a finite module over `A` is projective as soon as it is projective over `R`, then the
projective dimension of a finite module over `A` is at most the one over `R`. -/
theorem hasProjectiveDimensionLT_of_restrictScalars {R A : Type u} [CommRing R] [Ring A]
    [Algebra R A] [IsNoetherianRing R] [Module.Finite R A] [Module.Projective R A]
    (hA : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
      [Module.Finite R M] [Module.Projective R M], Module.Projective A M)
    (m : ℕ) (M : Type u) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [Module.Finite R M] (hM : HasProjectiveDimensionLT (ModuleCat.of R M) (m + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of A M) (m + 1) := by
  induction m generalizing M with
  | zero =>
    have : Module.Projective R M := (IsProjective.iff_projective M).mpr inferInstance
    have := (IsProjective.iff_projective M).mp (hA M)
    infer_instance
  | succ m ih =>
    have : Module.Finite A M := .of_restrictScalars_finite R A M
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' A M
    have : Module.Projective R (Fin r → A) :=
      .of_equiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := fun _ : Fin r => A))
    have : Module.Finite R (ker f) := inferInstanceAs (Module.Finite R (ker (f.restrictScalars R)))
    have hR := shortExact_shortComplexKer (f := f.restrictScalars R) hf
    exact ((shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff m
      ((IsProjective.iff_projective (Fin r → A)).mp inferInstance)).mpr (ih (ker f)
        ((hR.hasProjectiveDimensionLT_X₃_iff m
          ((IsProjective.iff_projective (Fin r → A)).mp inferInstance)).mp hM))

variable {B : Type u} [Ring B] {N P Y : Type u} [AddCommGroup N] [Module B N] [AddCommGroup P]
  [Module B P] [AddCommGroup Y] [Module B Y]

/-- If an endomorphism `T` of `N` is exact, if `N` has no extensions by `Y` and if the range of `T`
has finite projective dimension, then every map from the range of `T` to `Y` extends to `N`. -/
theorem exists_extension {T : N →ₗ[B] N} (hT : Function.Exact T T)
    (hN : ∀ i, 0 < i → ∀ e : Ext (ModuleCat.of B N) (ModuleCat.of B Y) i, e = 0) {k : ℕ}
    (hk : HasProjectiveDimensionLT (ModuleCat.of B (range T)) k) (F : range T →ₗ[B] Y) :
    ∃ G : N →ₗ[B] Y, ∀ x : range T, G x = F x := by
  have hS := shortExact_shortComplexKer T.surjective_rangeRestrict
  let φ : ker T.rangeRestrict ≃ₗ[B] range T :=
    .ofEq _ _ (T.ker_rangeRestrict.trans (LinearMap.exact_iff.mp hT))
  let φ' : ModuleCat.of B (ker T.rangeRestrict) ≅ ModuleCat.of B (range T) := φ.toModuleIso
  have h₁ : ∀ j i, 0 < i → k ≤ i + j →
      ∀ e : Ext (ModuleCat.of B (range T)) (ModuleCat.of B Y) i, e = 0 := fun j => by
    induction j with
    | zero => exact fun i _ hi e => e.eq_zero_of_hasProjectiveDimensionLT k hi
    | succ j ih =>
      intro i hi hij e
      obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS _
        ((Ext.mk₀ φ'.hom).comp e (zero_add i)) rfl (ih (1 + i) (by lia) (by lia) _)
      rw [hN i hi x, Ext.comp_zero] at hx
      rw [← Ext.mk₀_id_comp e, ← φ'.inv_hom_id, ← Ext.mk₀_comp_mk₀_assoc, ← hx, Ext.comp_zero]
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS _
    (Ext.mk₀ (ModuleCat.ofHom (F ∘ₗ φ.toLinearMap))) rfl (h₁ k 1 one_pos (by lia) _)
  obtain ⟨G, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [Ext.mk₀_comp_mk₀] at hx
  have h₂ := (Ext.mk₀_bijective _ _).1 hx
  exact ⟨G.hom, fun x => congrArg (fun f => f.hom (φ.symm x)) h₂⟩

/-- If `Y` has no extensions by itself, then every map from the resolution to `Y` that vanishes on
the boundaries comes from an endomorphism of `Y` and from a map of the boundaries. -/
theorem IsTotalResolution.exists_eq_comp_add_comp [Module.Projective B P] {γ d : P →ₗ[B] P}
    {ε : P →ₗ[B] Y} {π : ℕ → P →ₗ[B] P} {m : ℕ} (H : IsTotalResolution γ d ε π m)
    (hY : ∀ i, 0 < i → Subsingleton (Ext (ModuleCat.of B Y) (ModuleCat.of B Y) i))
    (hP : ∀ M : Submodule B (Y × P), ∃ k, HasProjectiveDimensionLT (ModuleCat.of B M) k)
    (f : P →ₗ[B] Y) (hf : ∀ p, f (d p) = 0) :
    ∃ (v : Y →ₗ[B] Y) (g : P →ₗ[B] Y), ∀ p, f p = v (ε p) + g (d p) := by
  let T : Y × P →ₗ[B] Y × P := (ε.prod d) ∘ₗ snd B Y P
  have hT : Function.Exact T T := fun x => by
    refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => ?_⟩
    · obtain ⟨q, hq, hqx⟩ := H.exact x.2 (congrArg Prod.snd hx) (congrArg Prod.fst hx)
      obtain ⟨q', hq', hqx'⟩ := H.surjective x.1
      exact ⟨(0, q + q'), by simp [T, hq, hqx, hq', hqx']⟩
    · simp [T, ← hy, H.differential_differential, H.augmentation_differential]
  have hN : ∀ i, 0 < i → ∀ e : Ext (ModuleCat.of B (Y × P)) (ModuleCat.of B Y) i, e = 0 := by
    intro i hi e
    have h₁ : 𝟙 (ModuleCat.of B (Y × P)) =
        ModuleCat.ofHom (fst B Y P) ≫ ModuleCat.ofHom (inl B Y P) +
          ModuleCat.ofHom (snd B Y P) ≫ ModuleCat.ofHom (inr B Y P) := by
      ext x <;> simp
    have : Projective (ModuleCat.of B P) := (IsProjective.iff_projective P).mp inferInstance
    rw [← Ext.mk₀_id_comp e, h₁, Ext.mk₀_add, Ext.add_comp, ← Ext.mk₀_comp_mk₀_assoc,
      ← Ext.mk₀_comp_mk₀_assoc, (hY i hi).elim ((Ext.mk₀ _).comp e _) 0,
      ((Ext.mk₀ (ModuleCat.ofHom (inr B Y P))).comp e _).eq_zero_of_hasProjectiveDimensionLT 1 hi,
      Ext.comp_zero, Ext.comp_zero, add_zero]
  obtain ⟨k, hk⟩ := hP (range T)
  have hF : ker T.rangeRestrict ≤ ker (f ∘ₗ snd B Y P) := fun x hx => by
    obtain ⟨y, rfl⟩ := (hT x).mp (congrArg Subtype.val hx)
    simp [T, hf]
  let q := T.rangeRestrict.quotKerEquivOfSurjective T.surjective_rangeRestrict
  obtain ⟨G, hG⟩ := exists_extension hT hN hk ((ker _).liftQ _ hF ∘ₗ q.symm.toLinearMap)
  refine ⟨G ∘ₗ inl B Y P, G ∘ₗ inr B Y P, fun p => ?_⟩
  have h₁ : q.symm (T.rangeRestrict (0, p)) = Submodule.Quotient.mk (0, p) := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  have h₂ := hG (T.rangeRestrict (0, p))
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h₁] at h₂
  refine h₂.symm.trans ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
  exact congrArg G (by simp [T])

end StatementNotions.GenusOne
