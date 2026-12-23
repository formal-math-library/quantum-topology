import Canon.CategoryTheory.Dagger.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

namespace CategoryTheory.GradedLine

open MonoidalCategory

variable {G : Type} [Group G]

/-- The objects: the lines `δ_g`, one for each element `g` of the group. -/
@[ext] structure GLine (G : Type) [Group G] where
  /-- The degree. -/
  deg : G

/-- A morphism `δ_g ⟶ δ_h`: a proof that `g = h` and a complex number. -/
structure GHom (X Y : GLine G) where
  /-- The degrees agree. -/
  eq : X.deg = Y.deg
  /-- The number. -/
  val : ℂ

/-- Morphisms agree when their numbers agree. -/
theorem GHom.ext' {X Y : GLine G} {f g : GHom X Y} (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

/-- The category of graded lines: composition multiplies the numbers. -/
scoped instance category : Category (GLine G) where
  Hom X Y := GHom X Y
  id _ := ⟨rfl, 1⟩
  comp f g := ⟨f.eq.trans g.eq, f.val * g.val⟩
  id_comp f := GHom.ext' (one_mul f.val)
  comp_id f := GHom.ext' (mul_one f.val)
  assoc f g h := GHom.ext' (mul_assoc f.val g.val h.val)

/-- The number of a morphism. -/
abbrev val {X Y : GLine G} (f : X ⟶ Y) : ℂ := GHom.val f

/-- Morphisms of `GLine G` agree when their numbers agree. -/
theorem hom_ext {X Y : GLine G} {f g : X ⟶ Y} (h : val f = val g) : f = g := GHom.ext' h

/-- The number of an identity is `1`. -/
theorem val_id (X : GLine G) : val (𝟙 X) = 1 := rfl

/-- The number of a composite is the product. -/
theorem val_comp {X Y Z : GLine G} (f : X ⟶ Y) (g : Y ⟶ Z) : val (f ≫ g) = val f * val g := rfl

/-- The structure isomorphism `δ_g ≅ δ_h` for `g = h`, of number `1`. -/
def eqIso {X Y : GLine G} (h : X.deg = Y.deg) : X ≅ Y where
  hom := ⟨h, 1⟩
  inv := ⟨h.symm, 1⟩
  hom_inv_id := GHom.ext' (one_mul 1)
  inv_hom_id := GHom.ext' (one_mul 1)

/-- The tensor data: `δ_g ⊗ δ_h = δ_{gh}`, `a ⊗ b = a b`, coherence isomorphisms of number `1`. -/
scoped instance tensorStruct : MonoidalCategoryStruct (GLine G) where
  tensorObj X Y := ⟨X.deg * Y.deg⟩
  whiskerLeft X _ _ f := ⟨congrArg (X.deg * ·) f.eq, f.val⟩
  whiskerRight f Y := ⟨congrArg (· * Y.deg) f.eq, f.val⟩
  tensorHom f g := ⟨congrArg₂ (· * ·) f.eq g.eq, f.val * g.val⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := eqIso (mul_assoc X.deg Y.deg Z.deg)
  leftUnitor X := eqIso (one_mul X.deg)
  rightUnitor X := eqIso (mul_one X.deg)

/-- `GLine G` is a monoidal category; every law is an identity between products of numbers. -/
scoped instance monoidal : MonoidalCategory (GLine G) where
  tensorHom_def _ _ := GHom.ext' rfl
  id_tensorHom_id _ _ := GHom.ext' (one_mul 1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := GHom.ext' (mul_mul_mul_comm f₁.val f₂.val g₁.val g₂.val)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := GHom.ext' (by
    change f₁.val * f₂.val * f₃.val * 1 = 1 * (f₁.val * (f₂.val * f₃.val))
    ring)
  leftUnitor_naturality f := GHom.ext' (by
    change f.val * 1 = 1 * f.val
    ring)
  rightUnitor_naturality f := GHom.ext' (by
    change f.val * 1 = 1 * f.val
    ring)
  pentagon _ _ _ _ := GHom.ext' (by
    change (1 : ℂ) * (1 * 1) = 1 * 1
    ring)
  triangle _ _ := GHom.ext' (by
    change (1 : ℂ) * 1 = 1
    ring)

/-- Scoped: the dagger of `GLine G` is complex conjugation of the number. -/
scoped instance instDagger : DaggerCategory (GLine G) where
  dagger f := ⟨(GHom.eq f).symm, (starRingEnd ℂ) (GHom.val f)⟩
  dagger_id _ := GHom.ext' (map_one (starRingEnd ℂ))
  dagger_comp f g := GHom.ext' (by
    change (starRingEnd ℂ) (f.val * g.val) = (starRingEnd ℂ) g.val * (starRingEnd ℂ) f.val
    rw [map_mul, mul_comm])
  dagger_dagger f := GHom.ext' (Complex.conj_conj f.val)

/-- The number of `f†` is the conjugate of that of `f`. -/
theorem val_dagger {X Y : GLine G} (f : X ⟶ Y) : val f† = (starRingEnd ℂ) (val f) := rfl

/-- Axiom (a): `(f ⊗ g)† = f† ⊗ g†`, since conjugation is multiplicative. -/
theorem dagger_tensorHom {X₁ Y₁ X₂ Y₂ : GLine G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g)† = f† ⊗ₘ g† :=
  GHom.ext' (map_mul (starRingEnd ℂ) f.val g.val)

/-- A structure isomorphism of number `1` is unitary. -/
theorem isUnitary_eqIso {X Y : GLine G} (h : X.deg = Y.deg) : IsUnitary (eqIso h).hom :=
  ⟨GHom.ext' (by
    change (1 : ℂ) * (starRingEnd ℂ) 1 = 1
    rw [map_one, mul_one]),
   GHom.ext' (by
    change (starRingEnd ℂ) 1 * (1 : ℂ) = 1
    rw [map_one, mul_one])⟩

/-- Axiom (b): the associator is unitary. -/
theorem isUnitary_associator (X Y Z : GLine G) : IsUnitary (α_ X Y Z).hom :=
  isUnitary_eqIso _

/-- Axiom (b): the left unitor is unitary. -/
theorem isUnitary_leftUnitor (X : GLine G) : IsUnitary (λ_ X).hom := isUnitary_eqIso _

/-- Axiom (b): the right unitor is unitary. -/
theorem isUnitary_rightUnitor (X : GLine G) : IsUnitary (ρ_ X).hom := isUnitary_eqIso _

/-- The slide: for a scalar `h : δ_1 ⟶ δ_1` both `ρ (A ⊗ h) ρ⁻¹` and `λ (h ⊗ A) λ⁻¹` are
multiplication by the number of `h`. -/
theorem slide (A : GLine G) (h : 𝟙_ (GLine G) ⟶ 𝟙_ (GLine G)) :
    (ρ_ A).inv ≫ A ◁ h ≫ (ρ_ A).hom = (λ_ A).inv ≫ h ▷ A ≫ (λ_ A).hom :=
  GHom.ext' rfl

/-- The number of `ρ (A ⊗ h) ρ⁻¹` is the number of `h`. -/
theorem val_slide (A : GLine G) (h : 𝟙_ (GLine G) ⟶ 𝟙_ (GLine G)) :
    val ((ρ_ A).inv ≫ A ◁ h ≫ (ρ_ A).hom) = val h := by
  change 1 * (GHom.val h * 1) = GHom.val h
  rw [mul_one, one_mul]

/-- If `g h ≠ h g`, then `δ_g ⊗ δ_h` and `δ_h ⊗ δ_g` are not isomorphic. -/
theorem isEmpty_iso_tensor_swap (g h : G) (hgh : g * h ≠ h * g) :
    IsEmpty ((⟨g⟩ : GLine G) ⊗ ⟨h⟩ ≅ ⟨h⟩ ⊗ ⟨g⟩) :=
  ⟨fun e => hgh (GHom.eq e.hom)⟩

/-- If `G` is not commutative, `GLine G` carries no braiding. -/
theorem isEmpty_braided (g h : G) (hgh : g * h ≠ h * g) : IsEmpty (BraidedCategory (GLine G)) :=
  ⟨fun B => (isEmpty_iso_tensor_swap g h hgh).false (@BraidedCategory.braiding _ _ _ B ⟨g⟩ ⟨h⟩)⟩

/-- Two transpositions of `Fin 3` that do not commute: `S₃` is not commutative. -/
theorem swap_mul_swap_ne :
    (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1 := by
  decide

end CategoryTheory.GradedLine
