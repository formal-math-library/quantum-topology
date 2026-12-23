/-
The extension of scalars of a multifusion category.
-/
import Canon.Lemmas.CategoryTheory.KaroubiMultifusion
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.Dual.SemisimpleGenerator
import Canon.Lemmas.TensorCat.ScalarExt.Biproducts
import Canon.Lemmas.TensorCat.ScalarExt.Regular
import Canon.Lemmas.TensorCat.ScalarExt.Rigid

/-!
# The extension of scalars of a multifusion category

Let `k` be a field of characteristic zero, `K` a field extension of `k`, and `C` a multifusion
category over `k`. The extension of scalars `TensorCat.ScalarExt k K C` is a rigid `K`-linear
monoidal category with finite biproducts, but its idempotents need not split. Its Karoubi
envelope, with the monoidal structure `Karoubi.monoidalCategory` and the linear structure
`Karoubi.linear`, is a multifusion category over `K`
(`TensorCat.ScalarExt.isMultifusion_karoubi`).

The proof checks the hypotheses of `Karoubi.isMultifusion_of_regular`: the morphisms of the
extension of scalars are von Neumann regular (`TensorCat.ScalarExt.exists_comp_comp_eq`, which
is where characteristic zero enters), its morphism spaces are finite dimensional over `K`, and
the image of a generator of `C` precedes every non-zero morphism without making it zero.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Idempotents

universe w w' v u

namespace TensorCat.ScalarExt

/-- **The extension of scalars of a multifusion category.** Let `C` be a multifusion category
over a field `k` of characteristic zero and `K` a field extension of `k`. The Karoubi envelope
of the extension of scalars of `C` to `K` is a multifusion category over `K`. -/
theorem isMultifusion_karoubi (k : Type w) [Field k] [CharZero k] (K : Type w') [Field K]
    [Algebra k K] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultifusion k C] :
    letI := Karoubi.monoidalCategory (C := ScalarExt k K C)
    letI : Linear K (Karoubi (ScalarExt k K C)) := Karoubi.linear K
    IsMultifusion K (Karoubi (ScalarExt k K C)) := by
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  obtain ⟨g, hg, -⟩ := IsFiniteAbelian.exists_separable_generator k C
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ h : Y ⟶ X, f ≫ h ≫ f = f := by
    obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact fun f => exists_comp_comp_eq_of_isSemisimple k f
  have hbi : HasFiniteBiproducts C := by
    obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact Abelian.hasFiniteBiproducts
  exact Karoubi.isMultifusion_of_regular K (fun f => exists_comp_comp_eq hfin hreg f)
    (fun X Y => haveI := hfin X.obj Y.obj; inferInstance)
    (fun _ : Unit => (embedding k K C).obj g) (fun {X Y} f hf => by
      obtain ⟨n, a, b, hab⟩ := hg X.obj
      obtain ⟨c, hc⟩ := (embedding k K C).exists_map_comp_ne_zero a b hab f hf
      exact ⟨(), (embedding k K C).map c, hc⟩)

end TensorCat.ScalarExt
