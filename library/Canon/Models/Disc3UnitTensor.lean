import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Models.Disc3Unit

namespace Disc3Unit

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

section Trans

variable {X : Type*} [Bicategory X] {F G : X ⥤ᵖ Disc3}

/-- A strong transformation into `Disc3` between pseudofunctors that agree on objects (up to an
equation), on 2-cells and on their structure cells; its naturality cells are `0`. -/
def transOfEq (hc : ∀ a, F.obj a = G.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), v (F.map₂ η) = v (G.map₂ η))
    (hid : ∀ a : X, v (F.mapId a).hom = v (G.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      v (F.mapComp f g).hom = v (G.mapComp f g).hom) : F ⟶ G where
  app a := ⟨hc a⟩
  naturality _ := isoOf 0
  naturality_naturality η := by
    change v (F.map₂ η) + 0 = 0 + v (G.map₂ η)
    rw [h₂, add_zero, zero_add]
  naturality_id a := by
    change (0 : ZMod 3) + v (G.mapId a).hom = v (F.mapId a).hom + (0 + -0)
    rw [hid]
    simp
  naturality_comp f g := by
    change (0 : ZMod 3) + v (G.mapComp f g).hom =
      v (F.mapComp f g).hom + (0 + (0 + (-0 + (0 + 0))))
    rw [hcomp]
    simp

/-- An equivalence of pseudofunctors into `Disc3` that agree on objects (up to an equation), on
2-cells and on their structure cells. -/
def equivOfEq (F G : X ⥤ᵖ Disc3) (hc : ∀ a, F.obj a = G.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), v (F.map₂ η) = v (G.map₂ η))
    (hid : ∀ a : X, v (F.mapId a).hom = v (G.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      v (F.mapComp f g).hom = v (G.mapComp f g).hom) : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := transOfEq hc h₂ hid hcomp)
    (g := transOfEq (fun a => (hc a).symm) (fun η => (h₂ η).symm) (fun a => (hid a).symm)
      fun f g => (hcomp f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ => rfl)

end Trans

/-- Tensor `+` and associator of `Disc3`, with structure cells `0`. -/
def disc3S : TensorAssociator Disc3 :=
  ⟨tensor, equivOfEq _ _ (fun _ => Disc3.ext (add_assoc _ _ _))
    (fun η => add_assoc (v η.1.1) (v η.1.2) (v η.2)) (fun _ => rfl) fun _ _ => rfl⟩

/-- The unit object `0` of `Disc3` with its unitors, structure cells `0`. -/
def disc3U : TensorUnit disc3S :=
  ⟨⟨0⟩,
    equivOfEq _ _ (fun _ => Disc3.ext (zero_add _)) (fun η => zero_add (v η))
      (fun _ => rfl) fun _ _ => rfl,
    equivOfEq _ _ (fun _ => Disc3.ext (add_zero _)) (fun η => add_zero (v η))
      (fun _ => rfl) fun _ _ => rfl⟩

open TensorAssociator TensorUnit

/-- The tensor of `disc3S` adds the values of 2-cells. -/
@[simp] theorem v_disc3S_map₂ {x y : Disc3 × Disc3} {f g : x ⟶ y} (θ : f ⟶ g) :
    v (disc3S.tensor.map₂ θ) = v θ.1 + v θ.2 := rfl

/-- The tensor of two invertible 2-cells has the sum of their values. -/
@[simp] theorem v_tensorHomIso_hom {X X' Y Y' : Disc3} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (e₁ : f ≅ f') (e₂ : g ≅ g') :
    v (disc3S.tensorHomIso e₁ e₂).hom = v e₁.hom + v e₂.hom := rfl

/-- The inverse of the tensor of two invertible 2-cells. -/
@[simp] theorem v_tensorHomIso_inv {X X' Y Y' : Disc3} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (e₁ : f ≅ f') (e₂ : g ≅ g') :
    v (disc3S.tensorHomIso e₁ e₂).inv = v e₁.inv + v e₂.inv := rfl

/-- The tensorator of `disc3S` has value `0`. -/
@[simp] theorem v_tensorator_hom {a a' a'' b b' b'' : Disc3} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') : v (tensorator disc3S.tensor f f' g g').hom = 0 := neg_zero

/-- The inverse tensorator of `disc3S` has value `0`. -/
@[simp] theorem v_tensorator_inv {a a' a'' b b' b'' : Disc3} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') : v (tensorator disc3S.tensor f f' g g').inv = 0 := rfl

/-- The comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` of `disc3S` has value `0`. -/
@[simp] theorem v_tensorIdIso_hom (X Y : Disc3) : v (disc3S.tensorIdIso X Y).hom = 0 := rfl

/-- The inverse comparison `𝟙 ≅ 𝟙 ⊗ 𝟙` of `disc3S` has value `0`. -/
@[simp] theorem v_tensorIdIso_inv (X Y : Disc3) : v (disc3S.tensorIdIso X Y).inv = 0 := neg_zero

/-- The pseudonaturality cells of the associator of `disc3S` have value `0`. -/
@[simp] theorem v_assocNat_hom {X Y Z X' Y' Z' : Disc3} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') : v (disc3S.assocNat f g h).hom = 0 := rfl

/-- The inverse pseudonaturality cells of the associator of `disc3S` have value `0`. -/
@[simp] theorem v_assocNat_inv {X Y Z X' Y' Z' : Disc3} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') : v (disc3S.assocNat f g h).inv = 0 := neg_zero

/-- The pseudonaturality cells of the left unitor of `disc3U` have value `0`. -/
@[simp] theorem v_lNat_hom {X X' : Disc3} (x : X ⟶ X') : v (disc3U.lNat x).hom = 0 := rfl

/-- The pseudonaturality cells of the right unitor of `disc3U` have value `0`. -/
@[simp] theorem v_rNat_hom {X X' : Disc3} (x : X ⟶ X') : v (disc3U.rNat x).hom = 0 := rfl

/-- A pasted naturality square has the sum of the values of its two squares. -/
@[simp] theorem v_pasteNat_hom {a b c a' b' c' : Disc3} {u : a ⟶ a'} {v' : b ⟶ b'}
    {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    (n₁ : u ≫ x₁' ≅ x₁ ≫ v') (n₂ : v' ≫ x₂' ≅ x₂ ≫ w) :
    v (pasteNat n₁ n₂).hom = v n₁.hom + v n₂.hom := by
  simp [pasteNat]

/-- The naturality square of an identity transformation has value `0`. -/
@[simp] theorem v_idNat_hom {a b : Disc3} (f : a ⟶ b) : v (idNat f).hom = 0 := by
  simp [idNat]

/-- The tensor of two naturality squares has the sum of their values. -/
@[simp] theorem v_tensorNat_hom {a b a' b' c d c' d' : Disc3} {u : a ⟶ a'} {u' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v₁ : c ⟶ c'} {v₂ : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    (σ : u ≫ x' ≅ x ≫ u') (τ : v₁ ≫ y' ≅ y ≫ v₂) :
    v (disc3S.tensorNat σ τ).hom = v σ.hom + v τ.hom := by
  simp [tensorNat]

/-- The tensor of two pentagon-shaped invertible 2-cells has the sum of their values. -/
@[simp] theorem v_tensorIso3_hom {a b c d b' a' e f g e' : Disc3} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
    {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e} {z₂ : e ⟶ f} {z₃ : f ⟶ g}
    {w₁ : a' ⟶ e'} {w₂ : e' ⟶ g} (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    v (disc3S.tensorIso3 π₁ π₂).hom = v π₁.hom + v π₂.hom := by
  simp [tensorIso3]

/-- The pentagonator with component `π_{A,B,C,D} = f A B C D`; any `f` is one, as every 1-cell
of `Disc3` is an identity. -/
def pentOf (f : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3) : Pentagonator disc3S where
  app A B C D := isoOf (f A.pt B.pt C.pt D.pt)
  naturality := by
    intro A B C D A' B' C' D' a b c d
    obtain ⟨ha⟩ := a
    obtain ⟨hb⟩ := b
    obtain ⟨hc⟩ := c
    obtain ⟨hd⟩ := d
    subst ha hb hc hd
    apply hom₂_ext
    simp [pentagonTargetNat, pentagonSourceNat]

/-- The components of `pentOf f` have the values of `f`. -/
@[simp] theorem v_pentOf_app_hom (f : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3)
    (A B C D : Disc3) : v ((pentOf f).app A B C D).hom = f A.pt B.pt C.pt D.pt := rfl

/-- The 2-unitors whose inverse components `λ⁻¹`, `μ⁻¹`, `ρ⁻¹` at `(A, B)` are `l`, `m`, `r`; any
three functions are 2-unitors, as every 1-cell of `Disc3` is an identity. -/
def nuOf (l m r : ZMod 3 → ZMod 3 → ZMod 3) : TwoUnitors disc3U :=
  TwoUnitors.ofInverse
    (leftApp := fun A B => isoOf (l A.pt B.pt))
    (left_naturality := by
      intro A B A' B' a b
      obtain ⟨ha⟩ := a
      obtain ⟨hb⟩ := b
      subst ha hb
      apply hom₂_ext
      simp)
    (middleApp := fun A B => isoOf (m A.pt B.pt))
    (middle_naturality := by
      intro A B A' B' a b
      obtain ⟨ha⟩ := a
      obtain ⟨hb⟩ := b
      subst ha hb
      apply hom₂_ext
      simp)
    (rightApp := fun A B => isoOf (r A.pt B.pt))
    (right_naturality := by
      intro A B A' B' a b
      obtain ⟨ha⟩ := a
      obtain ⟨hb⟩ := b
      subst ha hb
      apply hom₂_ext
      simp)

/-- The components of `λ⁻¹` (`leftApp`) in `nuOf l m r`. -/
@[simp] theorem v_nuOf_leftApp_hom (l m r : ZMod 3 → ZMod 3 → ZMod 3) (A B : Disc3) :
    v ((nuOf l m r).leftApp A B).hom = l A.pt B.pt := rfl

/-- The components of `λ` in `nuOf l m r`, as the inverses of `leftApp`. -/
@[simp] theorem v_nuOf_leftApp_inv (l m r : ZMod 3 → ZMod 3 → ZMod 3) (A B : Disc3) :
    v ((nuOf l m r).leftApp A B).inv = -l A.pt B.pt := rfl

/-- The components of `μ⁻¹` (`middleApp`) in `nuOf l m r`. -/
@[simp] theorem v_nuOf_middleApp_hom (l m r : ZMod 3 → ZMod 3 → ZMod 3) (A B : Disc3) :
    v ((nuOf l m r).middleApp A B).hom = m A.pt B.pt := rfl

/-- The components of `μ` in `nuOf l m r`, as the inverses of `middleApp`. -/
@[simp] theorem v_nuOf_middleApp_inv (l m r : ZMod 3 → ZMod 3 → ZMod 3) (A B : Disc3) :
    v ((nuOf l m r).middleApp A B).inv = -m A.pt B.pt := rfl

/-- The components of `ρ⁻¹` (`rightApp`) in `nuOf l m r`. -/
@[simp] theorem v_nuOf_rightApp_hom (l m r : ZMod 3 → ZMod 3 → ZMod 3) (A B : Disc3) :
    v ((nuOf l m r).rightApp A B).hom = r A.pt B.pt := rfl

/-- The unit object of `disc3U` is `0`. -/
@[simp] theorem disc3U_unit_pt : disc3U.unit.pt = 0 := rfl

/-- Objects of `disc3S` tensor by `+`. -/
@[simp] theorem disc3S_tensorObj_pt (X Y : Disc3) : (disc3S.tensorObj X Y).pt = X.pt + Y.pt :=
  rfl

/-- The pentagonator values `π(a,b,c,d) = abcd + 1`: a multilinear part plus a constant, both
4-cocycles on `ℤ/3` with values in `ℤ/3`; the value is `1 ≠ 0` wherever a slot is the unit. -/
def prismF (a b c d : ZMod 3) : ZMod 3 := a * b * c * d + 1

/-- The values `λ⁻¹(c,d) = d + 1` of the inverse left 2-unitor. -/
def prismL (_c d : ZMod 3) : ZMod 3 := d + 1

/-- The values `μ⁻¹(a,c) = a + c` of the inverse middle 2-unitor. -/
def prismM (a c : ZMod 3) : ZMod 3 := a + c

/-- The values `ρ⁻¹(a,b) = a + 1` of the inverse right 2-unitor. -/
def prismR (a _b : ZMod 3) : ZMod 3 := a + 1

/-- The pentagonator of the model: `π_{A,B,C,D} = abcd + 1`. -/
def prismPent : Pentagonator disc3S := pentOf prismF

/-- The 2-unitors of the model: `λ⁻¹_{C,D} = d + 1`, `μ⁻¹_{A,C} = a + c`, `ρ⁻¹_{A,B} = a + 1`. -/
def prismNu : TwoUnitors disc3U := nuOf prismL prismM prismR

/-- The left 2-unitor with the side reversed, `-(d + 1)`: the value of `λ` in place
of that of `λ⁻¹`. -/
def prismLFlip (c d : ZMod 3) : ZMod 3 := -prismL c d

/-- The right 2-unitor with the side reversed, `-(a + 1)`: the value of `ρ` in place of `ρ⁻¹`. -/
def prismRFlip (a b : ZMod 3) : ZMod 3 := -prismR a b

/-- The 2-unitors of the model with `λ` replaced by its inverse. -/
def prismNuFlipL : TwoUnitors disc3U := nuOf prismLFlip prismM prismR

/-- The 2-unitors of the model with `ρ` replaced by its inverse. -/
def prismNuFlipR : TwoUnitors disc3U := nuOf prismL prismM prismRFlip

/-- The zero pentagonator on `disc3S`. -/
def zeroPent : Pentagonator disc3S := pentOf fun _ _ _ _ => 0

end Disc3Unit
