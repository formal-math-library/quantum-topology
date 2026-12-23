import Canon.Lemmas.FusionMat.Braiding

/-!
# Ring homomorphisms applied to the matrix model of a fusion category

A ring homomorphism `σ` applied to the entries of all matrices is a functor from the matrix model
of a fusion category to itself. It takes the tensor product, the associativity isomorphisms and
the braiding built from F-symbols and R-symbols to those built from their images under `σ`.

* `Published5.scalarHom σ f`: the morphism `f` with `σ` applied to the entries of its matrix.
* `Published5.scalarMap σ`: the functor that does this to every morphism.
* `Published5.scalarMapMonoidal`: its monoidal structure.
-/

universe u v

open CategoryTheory

namespace Published5

open FusionMat

open scoped Classical

variable {k : Type v} [CommRing k] {S : Type u} (σ : k →+* k)

attribute [local instance] Obj.fintype

/-- A morphism of the matrix model with a ring homomorphism applied to the entries of its
matrix. -/
noncomputable def scalarHom {X Y : Obj k S} (f : X ⟶ Y) : X ⟶ Y :=
  ⟨f.1.map σ, fun i j h => by rw [Matrix.map_apply, f.2 i j h, map_zero]⟩

/-- The entries of a morphism to which a ring homomorphism was applied. -/
theorem scalarHom_val {X Y : Obj k S} (f : X ⟶ Y) (i : X.1) (j : Y.1) :
    (scalarHom σ f).1 i j = σ (f.1 i j) :=
  rfl

/-- An identity matrix is kept by a ring homomorphism. -/
theorem scalarHom_id (X : Obj k S) : scalarHom σ (𝟙 X) = 𝟙 X :=
  hom_ext fun i j => by
    rw [scalarHom_val, id_val, apply_ite σ, map_one, map_zero]

/-- The functor on the matrix model that applies a ring homomorphism to the entries of every
morphism. -/
noncomputable def scalarMap : Obj k S ⥤ Obj k S where
  obj X := X
  map f := scalarHom σ f
  map_id X := scalarHom_id σ X
  map_comp _ _ := Subtype.ext Matrix.map_mul

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]

/-- A ring homomorphism applied to a tensor product of morphisms. -/
theorem scalarHom_tensorHom {X X' Y Y' : Obj k S} (f : X ⟶ X') (g : Y ⟶ Y') :
    scalarHom σ (tensorHom N f g) = tensorHom N (scalarHom σ f) (scalarHom σ g) := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨i', j', u'⟩
  rw [scalarHom_val, tensorHom_val, tensorHom_val, tensorMat_apply, tensorMat_apply,
    apply_ite σ, map_mul, map_zero, scalarHom_val, scalarHom_val]

/-- A ring homomorphism applied to an associativity morphism is applied to the F-symbols. -/
theorem scalarHom_assocHom (F : S → S → S → S → S → S → k) (X Y Z : Obj k S) :
    scalarHom σ (assocHom N F X Y Z) =
      assocHom N (fun s t u v x y => σ (F s t u v x y)) X Y Z := by
  apply hom_ext
  rintro ⟨⟨i, j, x⟩, l, v⟩ ⟨i', ⟨j', l', y⟩, v'⟩
  rw [scalarHom_val, assocHom_val, assocHom_val, assocMat_apply, assocMat_apply,
    apply_ite σ, map_zero]
  congr 1
  rcases X.2.2 i with _ | s
  · exact map_zero σ
  rcases Y.2.2 j with _ | t
  · exact map_zero σ
  rcases Z.2.2 l with _ | u
  · exact map_zero σ
  simp only [adm]
  rw [apply_ite σ, map_zero]

/-- The left unit morphisms are kept by a ring homomorphism. -/
theorem scalarHom_lUnitorHom (e : S) (X : Obj k S) :
    scalarHom σ (lUnitorHom N e X) = lUnitorHom N e X := by
  apply hom_ext
  rintro ⟨a, i, u⟩ i'
  rw [scalarHom_val, lUnitorHom_val, apply_ite σ, map_zero, map_one]

/-- The right unit morphisms are kept by a ring homomorphism. -/
theorem scalarHom_rUnitorHom (e : S) (X : Obj k S) :
    scalarHom σ (rUnitorHom N e X) = rUnitorHom N e X := by
  apply hom_ext
  rintro ⟨i, a, u⟩ i'
  rw [scalarHom_val, rUnitorHom_val, apply_ite σ, map_zero, map_one]

variable {N}

/-- A ring homomorphism applied to a braiding morphism is applied to the R-symbols. -/
theorem scalarHom_braidHom (hN : SymmFusion N) (R : S → S → S → k) (X Y : Obj k S) :
    scalarHom σ (braidHom hN R X Y) = braidHom hN (fun s t u => σ (R s t u)) X Y := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨j', i', u'⟩
  rw [scalarHom_val, braidHom_apply, braidHom_apply, apply_ite σ, map_zero]
  congr 1
  rcases X.2.2 i with _ | s
  · exact map_zero σ
  rcases Y.2.2 j with _ | t
  · exact map_zero σ
  rw [admR_some, admR_some, apply_ite σ, map_zero]

/-- When `σ` takes the F-symbols `F` to the F-symbols `F'`, applying it to all matrices is a
monoidal functor between the monoidal categories built from `F` and from `F'`. -/
@[reducible] noncomputable def scalarMapMonoidal {F G F' G' : S → S → S → S → S → S → k} {e : S}
    (h : Coherent N F G e) (h' : Coherent N F' G' e)
    (hF : ∀ s t u v x y, σ (F s t u v x y) = F' s t u v x y) :
    @Functor.Monoidal (Obj k S) _ (monoidalCategory N F G e h) (Obj k S) _
      (monoidalCategory N F' G' e h') (scalarMap σ) :=
  letI c := monoidalCategory N F G e h
  letI c' := monoidalCategory N F' G' e h'
  have hn {X X' Y Y' : Obj k S} (f : X ⟶ X') (g : Y ⟶ Y') :
      tensorHom N (scalarHom σ f) (scalarHom σ g) ≫ 𝟙 _ =
        𝟙 _ ≫ scalarHom σ (tensorHom N f g) := by
    rw [Category.comp_id, Category.id_comp, scalarHom_tensorHom]
  have ha (X Y Z : Obj k S) : tensorHom N (𝟙 (tensorObj N X Y)) (𝟙 Z) ≫ 𝟙 _ ≫
        scalarHom σ (assocHom N F X Y Z) =
      assocHom N F' X Y Z ≫ tensorHom N (𝟙 X) (𝟙 (tensorObj N Y Z)) ≫ 𝟙 _ := by
    rw [tensorHom_id, tensorHom_id, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id, scalarHom_assocHom]
    simp only [hF]
  have hl (X : Obj k S) : lUnitorHom N e X =
      tensorHom N (𝟙 (unitObj e)) (𝟙 X) ≫ 𝟙 _ ≫ scalarHom σ (lUnitorHom N e X) := by
    rw [tensorHom_id, Category.id_comp, Category.id_comp, scalarHom_lUnitorHom]
  have hr (X : Obj k S) : rUnitorHom N e X =
      tensorHom N (𝟙 X) (𝟙 (unitObj e)) ≫ 𝟙 _ ≫ scalarHom σ (rUnitorHom N e X) := by
    rw [tensorHom_id, Category.id_comp, Category.id_comp, scalarHom_rUnitorHom]
  @Functor.CoreMonoidal.toMonoidal (Obj k S) _ c (Obj k S) _ c' (scalarMap σ)
    (@Functor.CoreMonoidal.mk (Obj k S) _ c (Obj k S) _ c' (scalarMap σ)
      (Iso.refl (unitObj e)) (fun X Y => Iso.refl (tensorObj N X Y))
      (fun {X Y} f Z => (congrArg (tensorHom N (scalarHom σ f) · ≫ 𝟙 _)
        (scalarHom_id σ Z)).symm.trans (hn f (𝟙 Z)))
      (fun {X Y} Z f => (congrArg (tensorHom N · (scalarHom σ f) ≫ 𝟙 _)
        (scalarHom_id σ Z)).symm.trans (hn (𝟙 Z) f))
      ha hl hr)

end Published5
