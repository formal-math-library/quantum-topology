/-
The linear structure of the categories of bimodules.
-/
import Canon.Morita.BimoduleCat
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Bimodules form a linear category

The maps between two bimodules are a submodule of the linear maps, and composition is bilinear, so
that `Morita.BimoduleCat k A B` is a `k`-linear category.
-/

universe u

open CategoryTheory

namespace Morita.BimoduleCat

variable {k : Type u} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The maps of bimodules, as a submodule of the linear maps. -/
def homSubmodule (M N : BimoduleCat k A B) : Submodule k (M.carrier →ₗ[k] N.carrier) where
  carrier := {f | Bimodule.IsHom M.str N.str f}
  zero_mem' := ⟨fun a x => by simp, fun b x => by simp⟩
  add_mem' hf hg := ⟨fun a x => by simp [hf.1 a x, hg.1 a x],
    fun b x => by simp [hf.2 b x, hg.2 b x]⟩
  smul_mem' c f hf := ⟨fun a x => by simp [hf.1 a x], fun b x => by simp [hf.2 b x]⟩

/-- The maps between two bimodules form an abelian group and composition is biadditive. -/
instance instPreadditive : Preadditive (BimoduleCat k A B) where
  homGroup M N := inferInstanceAs (AddCommGroup (homSubmodule M N))
  add_comp _ _ _ f f' g := Hom.ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Hom.ext (LinearMap.add_comp f.1 g'.1 g.1)

/-- The maps between two bimodules form a module over `k` and composition is bilinear. -/
instance instLinear : Linear k (BimoduleCat k A B) where
  homModule M N := inferInstanceAs (Module k (homSubmodule M N))
  smul_comp _ _ _ r f g := Hom.ext (LinearMap.comp_smul g.1 r f.1)
  comp_smul _ _ _ f r g := Hom.ext (LinearMap.smul_comp r g.1 f.1)

/-- A sum of maps of bimodules is taken pointwise. -/
theorem add_apply {M N : BimoduleCat k A B} (f g : M ⟶ N) (x : M.carrier) :
    (f + g) x = f x + g x :=
  rfl

/-- A multiple of a map of bimodules is taken pointwise. -/
theorem smul_apply {M N : BimoduleCat k A B} (r : k) (f : M ⟶ N) (x : M.carrier) :
    (r • f) x = r • f x :=
  rfl

end Morita.BimoduleCat
