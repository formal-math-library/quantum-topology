import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Lemmas.Category.FGModuleCat
import Mathlib.Algebra.Category.FGModuleCat.Colimits

/-!
# Finite-dimensional vector spaces form a finite category
-/

universe u

namespace Canon.FGModuleCat

open CategoryTheory Limits

variable (k : Type u) [Field k]

theorem finrank_lt_of_subobject_lt {V : FGModuleCat.{u} k} {S T : Subobject V} (h : S < T) :
    Module.finrank k (S : FGModuleCat.{u} k) < Module.finrank k (T : FGModuleCat.{u} k) := by
  let f := Subobject.ofLE S T h.le
  have hinj := (mono_iff_injective f).mp inferInstance
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun he => h.ne ?_
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj
  have : IsIso f := (LinearEquiv.ofBijective f.hom.hom ⟨hinj, hsurj⟩).toFGModuleCatIso.isIso_hom
  exact Subobject.eq_of_comm (asIso f) (Subobject.ofLE_arrow h.le)

theorem finrank_subobject_le {V : FGModuleCat.{u} k} (S : Subobject V) :
    Module.finrank k (S : FGModuleCat.{u} k) ≤ Module.finrank k V :=
  LinearMap.finrank_le_finrank_of_injective ((mono_iff_injective S.arrow).mp inferInstance)

instance isArtinianObject (V : FGModuleCat.{u} k) : IsArtinianObject V := by
  rw [isArtinianObject_iff_not_strictAnti]
  intro f hf
  exact not_strictAnti_of_wellFoundedLT _
    (show StrictAnti fun n => Module.finrank k (f n : FGModuleCat.{u} k) from
      fun _ _ h => finrank_lt_of_subobject_lt k (hf h))

instance isNoetherianObject (V : FGModuleCat.{u} k) : IsNoetherianObject V := by
  rw [isNoetherianObject_iff_not_strictMono]
  intro f hf
  have hmono : StrictMono fun n => Module.finrank k (f n : FGModuleCat.{u} k) :=
    fun _ _ h => finrank_lt_of_subobject_lt k (hf h)
  have h₁ := hmono.le_apply (x := Module.finrank k V + 1)
  have h₂ := finrank_subobject_le k (f (Module.finrank k V + 1))
  omega

theorem projective (V : FGModuleCat.{u} k) : Projective V := by
  constructor
  intro E X f e he
  have := (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_epi e
  obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom
    ((ModuleCat.epi_iff_surjective _).mp this)
  exact ⟨FGModuleCat.ofHom g, by ext x; exact LinearMap.congr_fun hg x⟩

instance isFiniteCategory : IsFiniteCategory k (FGModuleCat.{u} k) where
  finiteDimensional_hom _ _ := inferInstance
  hasFiniteLength _ := ⟨inferInstance, inferInstance⟩
  enoughProjectives := ⟨fun V => ⟨{ p := V, projective := projective k V, f := 𝟙 V }⟩⟩
  finite_simpleClass :=
    have : Subsingleton (SimpleClass (FGModuleCat.{u} k)) :=
      ⟨fun s t => (simpleClass_eq s).trans (simpleClass_eq t).symm⟩
    inferInstance

end Canon.FGModuleCat
