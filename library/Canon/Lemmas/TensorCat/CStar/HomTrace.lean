import Canon.Lemmas.TensorCat.CStar.Defs
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# The trace of the action on the morphisms out of a fixed object

In a locally finite `ℂ`-linear category, `TensorCat.homTrace S Y x` is the trace of `u ↦ u ≫ x` on
the morphisms from `S` to `Y`. No dagger is used in this file.

* `TensorCat.homTrace_comp_comm`: the trace is tracial across objects,
  `homTrace S X (f ≫ g) = homTrace S Y (g ≫ f)`.
* `TensorCat.homTrace_id`: the trace of an identity is the dimension of the space of morphisms.
* `TensorCat.homTrace_out_of_simple`: on a simple object `T`, the trace seen from the chosen
  object of a class `i` is the scalar of the endomorphism when `i` is the class of `T`, and zero
  otherwise.
-/

universe v u

open CategoryTheory

namespace TensorCat

section HomTrace

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]

/-- The trace of the action on the morphisms out of `S` is tracial across objects. -/
theorem homTrace_comp_comm (S : D) {X Y : D} (f : X ⟶ Y) (g : Y ⟶ X) :
    homTrace S X (f ≫ g) = homTrace S Y (g ≫ f) := by
  have := fun A B : D => IsLocallyFinite.finite_hom (k := ℂ) A B
  have h1 : Linear.rightComp ℂ S (f ≫ g) = Linear.rightComp ℂ S g ∘ₗ Linear.rightComp ℂ S f := by
    ext u
    simp
  have h2 : Linear.rightComp ℂ S (g ≫ f) = Linear.rightComp ℂ S f ∘ₗ Linear.rightComp ℂ S g := by
    ext u
    simp
  show LinearMap.trace ℂ (S ⟶ X) (Linear.rightComp ℂ S (f ≫ g))
    = LinearMap.trace ℂ (S ⟶ Y) (Linear.rightComp ℂ S (g ≫ f))
  rw [h1, h2]
  exact LinearMap.trace_comp_comm' _ _

/-- The trace of the action of the identity of `Y` on the morphisms from `S` to `Y` is the
dimension of that space. -/
theorem homTrace_id (S Y : D) :
    homTrace S Y (𝟙 Y) = (Module.finrank ℂ (S ⟶ Y) : ℂ) := by
  have := fun A B : D => IsLocallyFinite.finite_hom (k := ℂ) A B
  have h1 : Linear.rightComp ℂ S (𝟙 Y) = 1 := by
    ext u
    simp
  show LinearMap.trace ℂ (S ⟶ Y) (Linear.rightComp ℂ S (𝟙 Y)) = _
  rw [h1]
  exact LinearMap.trace_one ℂ (S ⟶ Y)

/-- In a locally finite category over the complex numbers, every endomorphism of a simple object
is a multiple of the identity. -/
theorem exists_eq_smul_id_of_simple_complex (X : D) (_hX : Simple X) (f : X ⟶ X) :
    ∃ c : ℂ, f = c • 𝟙 X := by
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ X) f
  exact ⟨c, hc.symm⟩

open Classical in
/-- The trace of the action of an endomorphism `x` of a simple object `T` on the morphisms from
the chosen object of a class `i` to `T`: the scalar of `x` when `i` is the class of `T`, and zero
otherwise. -/
theorem homTrace_out_of_simple (i : SimpleClass D) (T : D) [Simple T] (x : End T) :
    homTrace i.out T x = if i = SimpleClass.mk T then endScalar ℂ x else 0 := by
  have hb := IsLocallyFinite.bijective_algebraMap_end ℂ T
  have hx : x = endScalar ℂ x • (𝟙 T : End T) := (endScalar_smul_id_eq hb x).symm
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso T
  have hrank : Module.finrank ℂ (i.out ⟶ T) = if i = SimpleClass.mk T then 1 else 0 := by
    rw [← (Linear.homCongr ℂ (Iso.refl i.out) e).finrank_eq]
    exact SimpleClass.finrank_hom_out ℂ exists_eq_smul_id_of_simple_complex i (SimpleClass.mk T)
  conv_lhs => rw [hx]
  rw [map_smul, homTrace_id, hrank, smul_eq_mul]
  split_ifs <;> simp

end HomTrace

end TensorCat
