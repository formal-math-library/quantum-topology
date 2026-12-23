import Canon.Lemmas.StatementNotions.ModuliSpace.Cartesian
import Canon.Lemmas.StatementNotions.ModuliSpace.ConstantMap
import Canon.StatementNotions.ModuliSpace

/-!
# S-equivalent objects

Isomorphic objects are S-equivalent, and S-equivalent objects have the same image in every scheme.

## Main results

* `StatementNotions.isSEquivalent_of_iso`: isomorphic objects.
* `StatementNotions.isSEquivalent_of_eq`: objects with the same map to a universal family.
* `StatementNotions.eq_of_isSEquivalent`: the images of S-equivalent objects.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry

namespace StatementNotions

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {K : Type u} [Field K]
  {b : Spec (CommRingCat.of K) ⟶ B} {x y z : CostructuredArrow π (Over.mk b)}

/-- The base of an object over a field is integral. -/
theorem isIntegral_of_isIso [IsIso x.hom] : IsIntegral (π.obj x.left).left := by
  let e : (π.obj x.left).left ≅ Spec (CommRingCat.of K) := (Over.forget B).mapIso (asIso x.hom)
  have : Nonempty (π.obj x.left).left := ⟨e.inv default⟩
  exact isIntegral_of_isOpenImmersion e.hom

/-- An object over a field is a degeneration of every object to which it has a cartesian map. -/
theorem isDegeneration_of_hom [IsIso x.hom] [IsIso y.hom] (f : y ⟶ x)
    [π.IsStronglyCartesian (π.map f.left) f.left] : IsDegeneration x y := by
  have h : π.IsStronglyCartesian (π.map (𝟙 x : x ⟶ x).left) (𝟙 x : x ⟶ x).left :=
    Functor.IsStronglyCartesian.of_isIso π _ (𝟙 x.left)
  have hx : IsIntegral (π.obj x.left).left := isIntegral_of_isIso
  refine ⟨inferInstance, inferInstance, x, x, 𝟙 x, 𝟙 x, f, h, h, inferInstance, hx, ?_,
    inferInstance⟩
  rw [CostructuredArrow.id_left, π.map_id]
  exact inferInstanceAs (IsOpenImmersion (𝟙 _))

/-- Isomorphic objects over a field are S-equivalent. -/
theorem isSEquivalent_of_iso [IsIso x.hom] [IsIso y.hom] (e : x ≅ y) : IsSEquivalent x y := by
  have : IsIso e.inv.left := inferInstance
  have : π.IsStronglyCartesian (π.map e.inv.left) e.inv.left :=
    Functor.IsStronglyCartesian.of_isIso π _ _
  exact .rel _ _ (isDegeneration_of_hom e.inv)

/-- Two objects over a field that are the inverse images of one family under the same map of bases
are S-equivalent. -/
theorem isSEquivalent_of_eq [IsIso x.hom] [IsIso y.hom] {t : Y} (f : x.left ⟶ t) (g : y.left ⟶ t)
    [π.IsStronglyCartesian (π.map f) f] [π.IsStronglyCartesian (π.map g) g]
    (h : inv x.hom ≫ π.map f = inv y.hom ≫ π.map g) : IsSEquivalent x y := by
  obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := existsUnique_of_isStronglyCartesian (p := π) f g (y.hom ≫ inv x.hom)
    (by rw [Category.assoc, h, IsIso.hom_inv_id_assoc])
  let m : y ⟶ x := CostructuredArrow.homMk χ (by rw [h₁]; simp)
  have : π.IsStronglyCartesian (π.map χ ≫ π.map f) (χ ≫ f) := by
    rw [h₂, ← π.map_comp, h₂]
    infer_instance
  have : π.IsStronglyCartesian (π.map m.left) m.left :=
    Functor.IsStronglyCartesian.of_comp (φ := χ) (ψ := f) (f := π.map χ) (g := π.map f) π
  exact .rel _ _ (isDegeneration_of_hom m)

/-- An object and its degenerations have the same image in every scheme. -/
theorem eq_of_isDegeneration (c : Cocone π) [IsIso x.hom] [IsIso y.hom] (h : IsDegeneration x y) :
    inv x.hom ≫ c.ι.app x.left = inv y.hom ≫ c.ι.app y.left := by
  obtain ⟨-, -, f, u, i, p, j, -, -, -, _, _, _⟩ := h
  have w {v w : CostructuredArrow π (Over.mk b)} (t : v ⟶ w) :
      π.map t.left ≫ c.ι.app w.left = c.ι.app v.left := c.w t.left
  have e : c.ι.app f.left = f.hom ≫ inv x.hom ≫ c.ι.app x.left := by
    refine Over.OverMorphism.ext ?_
    refine eq_comp_of_constant_on_open (k := K) _ _ _ (π.map i.left).left ?_
    have h₁ : π.map i.left ≫ c.ι.app f.left =
        π.map i.left ≫ f.hom ≫ inv x.hom ≫ c.ι.app x.left := by
      rw [w i, ← w p, CostructuredArrow.w_assoc i, ← CostructuredArrow.w_assoc p,
        IsIso.hom_inv_id_assoc]
    exact congrArg CommaMorphism.left h₁
  rw [← w j, e, CostructuredArrow.w_assoc, IsIso.inv_hom_id_assoc]

/-- An object that is S-equivalent to one over a field is one over this field. -/
theorem IsSEquivalent.isIso_iff (h : IsSEquivalent x y) : IsIso x.hom ↔ IsIso y.hom := by
  induction h with
  | rel x y h => exact iff_of_true h.1 h.2.1
  | refl x => exact Iff.rfl
  | symm x y _ h => exact h.symm
  | trans x y z _ _ h h' => exact h.trans h'

/-- S-equivalent objects have the same image in every scheme. -/
theorem eq_of_isSEquivalent (c : Cocone π) [IsIso x.hom] [IsIso y.hom] (h : IsSEquivalent x y) :
    inv x.hom ≫ c.ι.app x.left = inv y.hom ≫ c.ι.app y.left := by
  have key : ∀ (_ : IsIso x.hom) (_ : IsIso y.hom),
      inv x.hom ≫ c.ι.app x.left = inv y.hom ≫ c.ι.app y.left := by
    induction h with
    | rel x y h => exact fun _ _ => eq_of_isDegeneration c h
    | refl x => exact fun _ _ => rfl
    | symm x y _ h => exact fun hy hx => (h hx hy).symm
    | trans x y z h _ h₁ h₂ =>
      intro hx hz
      have hy := (IsSEquivalent.isIso_iff h).1 hx
      exact (h₁ hx hy).trans (h₂ hy hz)
  exact key _ _

end StatementNotions
