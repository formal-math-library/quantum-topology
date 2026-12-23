import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.PunctureMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Frames

/-!
# Trivial gerbes

The product of a quotient stack with the classifying stack of the multiplicative group has a new
character. Every character of the quotient stack gives a section of the projection. The section is
the line bundle of a character of the product, without its zero section.

## Main definitions

* `WebsterWilliamson.QuotientStack.gerbe`: the product with the classifying stack.
* `WebsterWilliamson.QuotientStack.gerbe.character`: the new character.
* `WebsterWilliamson.QuotientStack.gerbe.splitting`: the section of a character.
* `WebsterWilliamson.QuotientStack.gerbe.map`: the map of products that a map defines.

## Main results

* `WebsterWilliamson.QuotientStack.gerbe.isPuncture_splitting`: the section as a line bundle without
  its zero section.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [CommRing k]

section Characters

variable {S : QuotientStack k}

@[ext]
theorem Character.ext {χ χ' : Character S}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A), χ.value A g = χ'.value A g) :
    χ = χ' := by
  obtain ⟨v, hv⟩ := χ
  obtain ⟨v', hv'⟩ := χ'
  obtain rfl : @v = @v' := by
    funext A _ _
    exact MonoidHom.ext (h A)
  rfl

instance : CommGroup (Character S) where
  mul χ χ' := ⟨fun A _ _ ↦ χ.value A * χ'.value A, fun f g ↦ by
    rw [MonoidHom.mul_apply, map_mul, χ.map_value, χ'.map_value, MonoidHom.mul_apply]⟩
  one := ⟨fun _ _ _ ↦ 1, fun _ _ ↦ map_one _⟩
  inv χ := ⟨fun A _ _ ↦ (χ.value A)⁻¹, fun f g ↦ by
    rw [MonoidHom.inv_apply, map_inv, χ.map_value, MonoidHom.inv_apply]⟩
  mul_assoc _ _ _ := Character.ext fun _ _ _ _ ↦ mul_assoc _ _ _
  one_mul _ := Character.ext fun _ _ _ _ ↦ one_mul _
  mul_one _ := Character.ext fun _ _ _ _ ↦ mul_one _
  inv_mul_cancel _ := Character.ext fun _ _ _ _ ↦ inv_mul_cancel _
  mul_comm _ _ := Character.ext fun _ _ _ _ ↦ mul_comm _ _

end Characters

variable (S : QuotientStack k)

/-- The product of a quotient stack with the classifying stack of the multiplicative group. -/
def gerbe : QuotientStack k :=
  QuotientStack.mk
    { obj A := .of (S.group.obj A × Aˣ)
      map f := GrpCat.ofHom
        ((S.group.map f).hom.prodMap (Units.map f.hom.toRingHom.toMonoidHom))
      map_id A := by
        ext x
        · exact congr(($(S.group.map_id A)).hom x.1)
        · rfl
      map_comp f g := by
        ext x
        · exact congr(($(S.group.map_comp f g)).hom x.1)
        · rfl }
    S.space
    (fun A ↦ letI := S.2.2.2.1 A; .compHom (S.space.obj A) (MonoidHom.fst (S.group.obj A) Aˣ))
    (fun f g x ↦ S.space_map_smul f g.1 x)

namespace gerbe

/-- The projection to the quotient stack. -/
def projection : Map S.gerbe S where
  onGroup A _ _ := MonoidHom.fst (S.Group A) Aˣ
  onPoints x := x
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

theorem isSmooth_projection : (projection S).IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g hg
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hx B I hI y f ((g, 1) : S.Group (B ⧸ I) × (B ⧸ I)ˣ) hg
  exact ⟨f', (g' : S.Group B × Bˣ).1, h₁, congrArg Prod.fst h₂, h₃⟩

/-- The new character. -/
def character : Character S.gerbe where
  value A _ _ := MonoidHom.snd (S.Group A) Aˣ
  map_value _ _ := rfl

variable {S}

/-- The section that a character of the quotient stack defines. -/
def splitting (χ : Character S) : Map S S.gerbe where
  onGroup A _ _ := (MonoidHom.id (S.Group A)).prod (χ.value A)
  onPoints x := x
  onGroup_mapGroup f g := Prod.ext rfl (χ.map_value f g).symm
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

theorem isAffineBundle_projection_comp_splitting (χ : Character S) :
    ((projection S).comp (splitting χ)).IsAffineBundle Empty :=
  Map.isAffineBundle_of_bijective (fun _ ↦ Function.bijective_id) fun _ ↦ Function.bijective_id

theorem character_pullback_splitting (χ : Character S) :
    (character S).pullback (splitting χ) = χ :=
  rfl

theorem pullback_projection_splitting (χ χ' : Character S) :
    (χ'.pullback (projection S)).pullback (splitting χ) = χ' :=
  rfl

/-- The section is the line bundle of a character without its zero section. -/
theorem isPuncture_splitting (χ : Character S) :
    (splitting χ).IsPuncture (character S / χ.pullback (projection S)) := by
  refine .of_section (fun A _ _ ↦ Function.bijective_id) (fun A _ _ g ↦ ?_)
    (fun {A} _ _ u ↦ ((1, u) : S.Group A × Aˣ))
    (fun f u ↦ Prod.ext (map_one (mapGroup f)) rfl) fun {A} _ _ u ↦ ?_
  · obtain ⟨g, u⟩ : S.Group A × Aˣ := g
    refine div_eq_one.trans ⟨fun h ↦ ⟨g, Prod.ext rfl h.symm, fun _ h ↦ congrArg Prod.fst h⟩, ?_⟩
    rintro ⟨g', h, -⟩
    obtain rfl : g' = g := congrArg Prod.fst h
    exact (congrArg Prod.snd h).symm
  · exact (congrArg (u / ·) (map_one (χ.value A))).trans (div_one u)

variable {T : QuotientStack k}

/-- The map of the products that a map of quotient stacks defines. -/
def map (φ : Map S T) : Map S.gerbe T.gerbe where
  onGroup A _ _ := (φ.onGroup A).prodMap (MonoidHom.id Aˣ)
  onPoints x := φ.onPoints x
  onGroup_mapGroup f g := Prod.ext (φ.onGroup_mapGroup f (g : S.Group _ × _ˣ).1) rfl
  onPoints_mapPoint f x := φ.onPoints_mapPoint f x
  onPoints_smul g x := φ.onPoints_smul (g : S.Group _ × _ˣ).1 x

theorem character_pullback_map (φ : Map S T) : (character T).pullback (map φ) = character S :=
  rfl

theorem isPuncture_map_splitting (χ : Character S) : (map (splitting χ)).IsPuncture
    ((character S / χ.pullback (projection S)).pullback (projection S.gerbe)) := by
  refine .of_section (fun A _ _ ↦ Function.bijective_id) (fun A _ _ g ↦ ?_)
    (fun {A} _ _ u ↦ (((1, u), 1) : (S.Group A × Aˣ) × Aˣ))
    (fun f u ↦ Prod.ext (Prod.ext (map_one (mapGroup f)) rfl)
      (map_one (Units.map f.toRingHom.toMonoidHom))) fun {A} _ _ u ↦ ?_
  · obtain ⟨⟨g, u⟩, v⟩ : (S.Group A × Aˣ) × Aˣ := g
    refine div_eq_one.trans ⟨fun h ↦ ⟨((g, v) : S.Group A × Aˣ), Prod.ext (Prod.ext rfl h.symm) rfl,
      fun _ h ↦ Prod.ext (congrArg (fun x : (S.Group A × Aˣ) × Aˣ ↦ x.1.1) h)
        (congrArg (fun x : (S.Group A × Aˣ) × Aˣ ↦ x.2) h)⟩, ?_⟩
    rintro ⟨g', h, -⟩
    obtain ⟨g', v'⟩ : S.Group A × Aˣ := g'
    obtain rfl : g' = g := congrArg (fun x ↦ x.1.1) h
    exact (congrArg (fun x ↦ x.1.2) h).symm
  · exact (congrArg (u / ·) (map_one (χ.value A))).trans (div_one u)

variable (S)

/-- The first of the two new characters of an iterated trivial gerbe. -/
def fst : Character S.gerbe.gerbe := (character S).pullback (projection S.gerbe)

theorem fst_pullback_splitting (χ : Character S.gerbe) :
    (fst S).pullback (splitting χ) = character S :=
  rfl

theorem isPuncture_splitting_one : (splitting (1 : Character S)).IsPuncture (character S) := by
  convert isPuncture_splitting (1 : Character S)
  exact (div_one _).symm

theorem isPuncture_fst : (map (splitting (1 : Character S))).IsPuncture (fst S) := by
  convert isPuncture_map_splitting (1 : Character S)
  exact congrArg (Character.pullback · _) (div_one _).symm

theorem isPuncture_diagonal : (splitting (character S)).IsPuncture (character S.gerbe / fst S) :=
  isPuncture_splitting (character S)

variable {S}

/-- Two characters give a smooth map to the iterated trivial gerbe. -/
theorem isSmooth_splitting_comp (χ χ' : Character S) :
    ((splitting (χ'.pullback (projection S))).comp (splitting χ)).IsSmooth :=
  Map.IsSmooth.comp (isPuncture_splitting _).isSmooth (isPuncture_splitting χ).isSmooth

end gerbe

end WebsterWilliamson.QuotientStack
