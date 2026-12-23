import Canon.Lemmas.TensorCat.VecG.CharacterHalfBraiding

/-!
# Half-braidings of the unit object of graded vector spaces are those of characters

An object of the category `Vec_G^ω` of graded vector spaces is a sum of one-dimensional
objects, so a family of endomorphisms of all objects that commutes with every morphism is
known from its values on the one-dimensional objects. Hence a half-braiding of the unit object
that is `χ g` times the unit isomorphisms on the one-dimensional object of degree `g`, for a
character `χ` of `G`, is the unit isomorphisms with the automorphism of `χ` between them on
every object.

## Main statements

* `TensorCat.VecG.mat_apply_of_naturality`: the matrix of a natural family of endomorphisms.
* `TensorCat.VecG.halfBraiding_unit_hom_of_single`: a half-braiding of the unit object with
  the values of a character on the one-dimensional objects.
* `TensorCat.VecG.halfBraiding_unit_hom_comp_of_mul_eq_one`: the half-braidings of two
  characters with trivial product cancel.
-/

universe v u

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- A family of endomorphisms of the objects of `Vec_G^ω` that commutes with every morphism
and is the scalar `c g` on the one-dimensional object of degree `g` has a diagonal matrix on
every object, with the values of `c` at the degrees on the diagonal. -/
theorem mat_apply_of_naturality (t : ∀ X : VecG k ω, X ⟶ X)
    (ht : ∀ {X Y : VecG k ω} (f : X ⟶ Y), t X ≫ f = f ≫ t Y) (c : G → k)
    (hc : ∀ g, t (single k ω g) = c g • 𝟙 (single k ω g)) (X : VecG k ω) (i j : X.ι) :
    mat (t X) i j = if i = j then c (X.deg i) else 0 := by
  let f : single k ω (X.deg i) ⟶ X := ofMat (fun _ l => if i = l then 1 else 0) fun _ l h =>
    if_neg fun hl => h (congrArg X.deg hl)
  have h : mat (t (single k ω (X.deg i)) ≫ f) PUnit.unit j = mat (f ≫ t X) PUnit.unit j :=
    congrArg (fun m => mat m PUnit.unit j) (ht f)
  rw [hc, Linear.smul_comp, Category.id_comp, mat_smul_apply, mat_comp_apply] at h
  have hf : ∀ l, mat f PUnit.unit l = if i = l then 1 else 0 := fun _ => rfl
  simp only [hf, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    mul_ite, mul_one, mul_zero] at h
  exact h.symm

/-- A half-braiding of the unit object of `Vec_G^ω` that is `χ g` times the unit isomorphisms
on the one-dimensional object of degree `g`, for a character `χ` of `G`, is the unit
isomorphisms with the automorphism of `χ` between them on every object. -/
theorem halfBraiding_unit_hom_of_single (β : HalfBraiding (𝟙_ (VecG k ω))) (χ : G →* kˣ)
    (hβ : ∀ g, (β.β (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (X : VecG k ω) :
    (β.β X).hom = (λ_ X).hom ≫ (characterAut χ X).hom ≫ (ρ_ X).inv := by
  have key : (λ_ X).inv ≫ (β.β X).hom ≫ (ρ_ X).hom = (characterAut χ X).hom := by
    refine hom_ext fun i j => ?_
    rw [mat_characterAut_hom]
    refine mat_apply_of_naturality (fun Z => (λ_ Z).inv ≫ (β.β Z).hom ≫ (ρ_ Z).hom)
      (fun {Z W} f => ?_) (fun g => ((χ g : kˣ) : k)) (fun g => ?_) X i j
    · simp only [Category.assoc]
      rw [← rightUnitor_naturality, ← β.naturality_assoc, leftUnitor_inv_naturality_assoc]
    · rw [hβ g, Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Iso.inv_hom_id]
  rw [← key, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

/-- The automorphisms of two characters of `G` whose product is trivial are inverse to each
other on every object of `Vec_G^ω`. -/
theorem characterAut_hom_comp_of_mul_eq_one {χ χ' : G →* kˣ} (h : χ * χ' = 1)
    (X : VecG k ω) : (characterAut χ X).hom ≫ (characterAut χ' X).hom = 𝟙 X := by
  refine hom_ext fun i j => ?_
  rw [mat_comp_apply, mat_id_apply]
  simp only [mat_characterAut_hom, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  split_ifs with hij
  · rw [← Units.val_mul, ← MonoidHom.mul_apply, h, MonoidHom.one_apply, Units.val_one]
  · rw [mul_zero]

/-- Half-braidings of the unit object of `Vec_G^ω` with the values of two characters whose
product is trivial cancel: on every object their composite through the unit isomorphisms is
the unit isomorphisms. -/
theorem halfBraiding_unit_hom_comp_of_mul_eq_one (β β' : HalfBraiding (𝟙_ (VecG k ω)))
    {χ χ' : G →* kˣ}
    (hβ : ∀ g, (β.β (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (hβ' : ∀ g, (β'.β (single k ω g)).hom =
      ((χ' g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (h : χ * χ' = 1) (X : VecG k ω) :
    (β.β X).hom ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ (β'.β X).hom = (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [halfBraiding_unit_hom_of_single β χ hβ, halfBraiding_unit_hom_of_single β' χ' hβ']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% characterAut_hom_comp_of_mul_eq_one h X]

end VecG

end TensorCat
