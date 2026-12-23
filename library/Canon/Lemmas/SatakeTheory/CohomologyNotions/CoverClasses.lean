import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.MayerVietoris
import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtMap

/-!
# Classes of a module on a space with two open charts

The Mayer–Vietoris sequence of two opens without classes in positive degrees: the classes of the
whole are those of the overlap, one degree lower.

## Main results

* `SatakeTheory.finrank_ext_of_cover`
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Abelian Limits LanglandsStatement TopologicalSpace

namespace SatakeTheory

section Sequence

variable (k : Type*) [Field k] {C : Type*} [Category C] [Abelian C] [Linear k C] [HasExt.{w} C]

/-- The classes out of a sum of two objects. -/
def extBiprodLinearEquiv (A B M : C) (n : ℕ) : Ext (A ⊞ B) M n ≃ₗ[k] Ext A M n × Ext B M n where
  __ := Ext.biprodAddEquiv
  map_smul' r x := Prod.ext (Ext.comp_smul _ x (zero_add n) r) (Ext.comp_smul _ x (zero_add n) r)

/-- The classes out of the last term of a short exact sequence whose middle term has a plane of maps
and no classes in positive degrees, if the maps out of the first term are a line and one of them
extends to the middle term. -/
theorem finrank_ext_of_shortExact {A B D M : C} {f : A ⟶ B} {g : B ⟶ D} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hB : Module.finrank k (Ext B M 0) = 2)
    (hB' : ∀ n, Subsingleton (Ext B M (n + 1))) (hA : Module.finrank k (Ext A M 0) = 1)
    (φ : B ⟶ M) (hφ : f ≫ φ ≠ 0) :
    Module.finrank k (Ext D M 0) = 1 ∧ Subsingleton (Ext D M 1) ∧
      ∀ n, Nonempty (Ext D M (n + 2) ≃ₗ[k] Ext A M (n + 1)) := by
  let α := (Ext.mk₀ g).precompOfLinear k M (zero_add 0)
  let β := (Ext.mk₀ f).precompOfLinear k M (zero_add 0)
  have hβ : Function.Surjective β := surjective_of_nonzero_of_finrank_eq_one hA fun h =>
    hφ ((Ext.mk₀_bijective _ _).1 ((Ext.mk₀_comp_mk₀ f φ).symm.trans
      ((LinearMap.congr_fun h (Ext.mk₀ φ)).trans (Ext.mk₀_zero _ _).symm)))
  refine ⟨?_, subsingleton_of_forall_eq 0 fun x => ?_, fun n => ?_⟩
  · have := hS.epi_g
    have hα : Function.Injective α := Ext.precomp_mk₀_injective_of_epi M g
    have hαβ : LinearMap.range α = LinearMap.ker β := by
      ext x
      refine ⟨?_, fun hx => Ext.contravariant_sequence_exact₂ hS M x hx⟩
      rintro ⟨y, rfl⟩
      change (Ext.mk₀ f).comp ((Ext.mk₀ g).comp y (zero_add 0)) (zero_add 0) = 0
      simp [w]
    have := Module.finite_of_finrank_pos (hB ▸ two_pos)
    have h := β.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hβ, finrank_top, hA, hB, ← hαβ,
      ← (LinearEquiv.ofInjective α hα).finrank_eq] at h
    omega
  · obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS M x ((hB' 0).elim _ _) (add_zero 1)
    obtain ⟨y, rfl⟩ := hβ y
    change hS.extClass.comp ((Ext.mk₀ f).comp y (zero_add 0)) (add_zero 1) = 0
    rw [← Ext.comp_assoc_of_second_deg_zero, hS.extClass_comp, Ext.zero_comp]
  · have hn : 1 + (n + 1) = n + 2 := by omega
    refine ⟨(LinearEquiv.ofBijective (hS.extClass.precompOfLinear k M hn)
      ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
        fun x => Ext.contravariant_sequence_exact₃ hS M x ((hB' _).elim _ _) hn⟩).symm⟩
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS M x hn hx
    rw [(hB' n).elim y 0, Ext.comp_zero]

end Sequence

attribute [local instance] SheafOfModules.hasExt

variable (k : Type*) [Field k] {X : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]

/-- **The classes of a module on the union of two opens** if its endomorphisms on both opens and on
their overlap are a line and the opens have no classes in positive degrees. -/
theorem finrank_ext_of_cover (M : SheafOfModules.{u} R) {U V : Opens X} (hUV : U ⊔ V = ⊤)
    (hU : Module.finrank k (Ext (sectionsSupportedIn M U) M 0) = 1)
    (hU' : ∀ n, Subsingleton (Ext (sectionsSupportedIn M U) M (n + 1)))
    (hV : Module.finrank k (Ext (sectionsSupportedIn M V) M 0) = 1)
    (hV' : ∀ n, Subsingleton (Ext (sectionsSupportedIn M V) M (n + 1)))
    (h : Module.finrank k (Ext (sectionsSupportedIn M (U ⊓ V)) M 0) = 1) :
    Module.finrank k (Ext M M 0) = 1 ∧ Subsingleton (Ext M M 1) ∧
      ∀ n, Nonempty (Ext M M (n + 2) ≃ₗ[k] Ext (sectionsSupportedIn M (U ⊓ V)) M (n + 1)) := by
  have := isIso_sectionsSupportedInι M hUV
  let e (n : ℕ) : Ext M M n ≃ₗ[k] Ext (sectionsSupportedIn M (U ⊔ V)) M n :=
    StatementNotions.EtaleCohomology.extCongr k (asIso (sectionsSupportedInι M (U ⊔ V))).symm
      (Iso.refl M) n
  let e' (n : ℕ) := extBiprodLinearEquiv k (sectionsSupportedIn M U) (sectionsSupportedIn M V) M n
  have hι : mayerVietorisLift U V M ≫ biprod.fst ≫ sectionsSupportedInι M U ≠ 0 := by
    intro h0
    have h1 : sectionsSupportedInι M (U ⊓ V) = 0 := by
      simpa [mayerVietorisLift, sectionsSupportedInOfLE_ι] using h0
    have : Subsingleton (Ext (sectionsSupportedIn M (U ⊓ V)) M 0) :=
      subsingleton_of_forall_eq 0 fun x => by
        rw [← Ext.mk₀_id_comp x, show 𝟙 (sectionsSupportedIn M (U ⊓ V)) = 0 from
          (cancel_mono (sectionsSupportedInι M (U ⊓ V))).1 (by rw [h1, comp_zero, comp_zero]),
          Ext.mk₀_zero, Ext.zero_comp]
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  have hfin : Module.finrank k (Ext (sectionsSupportedIn M U ⊞ sectionsSupportedIn M V) M 0) =
      2 := by
    have := Module.finite_of_finrank_pos (hU ▸ one_pos)
    have := Module.finite_of_finrank_pos (hV ▸ one_pos)
    rw [(e' 0).finrank_eq, Module.finrank_prod, hU, hV]
  obtain ⟨h₀, h₁, h₂⟩ := finrank_ext_of_shortExact k (shortExact_mayerVietoris U V M) hfin
    (fun n => (e' (n + 1)).toEquiv.subsingleton) h _ hι
  exact ⟨(e 0).finrank_eq.trans h₀, @Equiv.subsingleton _ _ (e 1).toEquiv h₁,
    fun n => (h₂ n).map (e (n + 2)).trans⟩

end SatakeTheory

end
