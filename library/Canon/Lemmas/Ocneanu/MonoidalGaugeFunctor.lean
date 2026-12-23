/-
Tensor structures on the identity functor in Mathlib's sense, and monoidal unit gauges.
-/
import Canon.Lemmas.Ocneanu.MonoidalGauge

/-!
# Tensor structures on the identity functor and monoidal unit gauges

A tensor structure on the identity functor of a monoidal category `C`, in Mathlib's sense a term
`M : (𝟭 C).Monoidal`, consists of isomorphisms `μ X Y : X ⊗ Y ⟶ X ⊗ Y`, natural in `X` and `Y`,
and `ε : 𝟙 ⟶ 𝟙`, subject to the associativity and the unit axioms.  Its components form a unit
of the algebra of gauges which is monoidal (`TensorCat.Ocneanu.Gauge.IsMonoidal`), and a
rescaling (`TensorCat.Ocneanu.rescaleAct`) of the gauges of two such structures by a unit `s` of
the natural endomorphisms of the identity functor makes `s` a monoidal natural isomorphism
between them.

Mathlib has a default tensor structure on the identity functor, so the structures are passed
here as explicit terms.

* `TensorCat.Ocneanu.Gauge.ofMonoidal`: the unit gauge of a tensor structure on the identity
  functor.
* `TensorCat.Ocneanu.Gauge.isMonoidal_ofMonoidal`: it is monoidal.
* `TensorCat.Ocneanu.Gauge.exists_iso_isMonoidal_of_rescaleAct`: if the gauge of `M'` is the
  rescaling by a unit `s` of the gauge of `M`, then `s` is a monoidal isomorphism from the
  identity functor with the structure `M` to the identity functor with the structure `M'`.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The unit of the algebra of gauges given by a tensor structure `M` on the identity functor:
its components are the tensorator `μ X Y` and the unit morphism `ε` of `M`, those of its inverse
are `δ X Y` and `η`. -/
def Gauge.ofMonoidal (M : (𝟭 C).Monoidal) : (Gauge C)ˣ where
  val :=
    { m := fun X Y => M.μ X Y
      e := M.ε
      m_naturality := fun f g =>
        @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ (𝟭 C) M.toLaxMonoidal _ _ _ _ f g }
  inv :=
    { m := fun X Y => M.δ X Y
      e := M.η
      m_naturality := fun f g =>
        (@Functor.OplaxMonoidal.δ_natural _ _ _ _ _ _ (𝟭 C) M.toOplaxMonoidal _ _ _ _ f g).symm }
  val_inv := Gauge.ext (funext fun X => funext fun Y => M.μ_δ X Y) M.ε_η
  inv_val := Gauge.ext (funext fun X => funext fun Y => M.δ_μ X Y) M.η_ε

/-- The component at two objects of the gauge of a tensor structure is its tensorator. -/
@[simp]
theorem Gauge.ofMonoidal_val_m (M : (𝟭 C).Monoidal) (X Y : C) :
    ((Gauge.ofMonoidal M : (Gauge C)ˣ) : Gauge C).m X Y = M.μ X Y := rfl

/-- The component at the unit object of the gauge of a tensor structure is its unit morphism. -/
@[simp]
theorem Gauge.ofMonoidal_val_e (M : (𝟭 C).Monoidal) :
    ((Gauge.ofMonoidal M : (Gauge C)ˣ) : Gauge C).e = M.ε := rfl

/-- The component at two objects of the inverse of the gauge of a tensor structure is its
cotensorator. -/
@[simp]
theorem Gauge.ofMonoidal_inv_m (M : (𝟭 C).Monoidal) (X Y : C) :
    (((Gauge.ofMonoidal M)⁻¹ : (Gauge C)ˣ) : Gauge C).m X Y = M.δ X Y := rfl

/-- The component at the unit object of the inverse of the gauge of a tensor structure is its
counit morphism. -/
@[simp]
theorem Gauge.ofMonoidal_inv_e (M : (𝟭 C).Monoidal) :
    (((Gauge.ofMonoidal M)⁻¹ : (Gauge C)ˣ) : Gauge C).e = M.η := rfl

/-- The gauge of a tensor structure on the identity functor is monoidal. -/
theorem Gauge.isMonoidal_ofMonoidal (M : (𝟭 C).Monoidal) :
    ((Gauge.ofMonoidal M : (Gauge C)ˣ) : Gauge C).IsMonoidal where
  associativity X Y Z := M.associativity X Y Z
  left_unitality X := (M.left_unitality X).symm
  right_unitality X := (M.right_unitality X).symm

/-- If the gauge of the tensor structure `M'` is the rescaling of the gauge of `M` by a unit `s`
of the natural endomorphisms of the identity functor, then `s` is a monoidal natural isomorphism
from the identity functor with the structure `M` to the identity functor with the structure
`M'`. -/
theorem Gauge.exists_iso_isMonoidal_of_rescaleAct (M M' : (𝟭 C).Monoidal) (s : (End (𝟭 C))ˣ)
    (h : ((Gauge.ofMonoidal M' : (Gauge C)ˣ) : Gauge C) =
      rescaleAct ((s : End (𝟭 C)), ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)),
        ((Gauge.ofMonoidal M : (Gauge C)ˣ) : Gauge C))) :
    ∃ a : 𝟭 C ≅ 𝟭 C,
      @NatTrans.IsMonoidal C _ _ C _ _ (𝟭 C) (𝟭 C) a.hom M.toLaxMonoidal M'.toLaxMonoidal := by
  refine ⟨⟨(s : End (𝟭 C)), ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), s.inv_mul, s.mul_inv⟩, ?_⟩
  refine @NatTrans.IsMonoidal.mk C _ _ C _ _ (𝟭 C) (𝟭 C) _ M.toLaxMonoidal M'.toLaxMonoidal ?_ ?_
  · exact (congrArg Gauge.e h).symm
  · intro X Y
    have hm : M'.μ X Y = idApp ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)) X ▷ Y ≫
        X ◁ idApp ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)) Y ≫ M.μ X Y ≫
          idApp (s : End (𝟭 C)) (X ⊗ Y) :=
      congrArg (fun g : Gauge C => g.m X Y) h
    change M.μ X Y ≫ idApp (s : End (𝟭 C)) (X ⊗ Y) =
      (idApp (s : End (𝟭 C)) X ⊗ₘ idApp (s : End (𝟭 C)) Y) ≫ M'.μ X Y
    rw [hm, ← tensorHom_def_assoc, tensorHom_comp_tensorHom_assoc, idApp_units_comp_inv,
      idApp_units_comp_inv, tensorHom_id, id_whiskerRight, Category.id_comp]

end TensorCat.Ocneanu
