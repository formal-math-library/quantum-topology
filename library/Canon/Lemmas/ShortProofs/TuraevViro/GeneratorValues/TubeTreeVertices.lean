/-
The vertex of a tube between two discs with one side each.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNet

/-!
# A tube between two discs with one side each

When the two discs of a tube have one side each, the tube has four sides and its vertex is the
crossing of the two disc vertices inside the new strand, read on these four sides.

## Main results

* `walk_tubeMap_single`: the four sides.
* `hollowVertex_tubeVertices`: the vertex.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F}

/-- The sides of a tube between two discs with one side each. -/
theorem walk_tubeMap_single (h : f ≠ g) {i j : D} (hi : walk M (base.1 f) = [i])
    (hj : walk M (base.1 g) = [j]) :
    walk (tubeMap M base h) ((tubeBase M base h).1 ⟨f, h⟩) =
      [Sum.inl i, Sum.inr false, Sum.inl j, Sum.inr true] := by
  refine (walk_tubeMap M base h).trans ?_
  rw [hi, hj]
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The word of two single legs joined by two single legs. -/
theorem tubeListIso_single {ι : Type t} (B : ι → C) {L L₁ L₂ : List ι} {i j p q : ι}
    (h₁ : L₁ = [i]) (h₂ : L₂ = [j]) (hl : L = L₁ ++ p :: (L₂ ++ [q]))
    (e : listObj B L = listObj B [i, p, j, q]) :
    (tubeListIso B hl).hom ≫ eqToHom e =
      ((eqToHom (congrArg (listObj B) h₁) ≫ (ρ_ (B i)).hom) ⊗ₘ
          B p ◁ ((eqToHom (congrArg (listObj B) h₂) ≫ (ρ_ (B j)).hom) ▷ B q)) ≫
        B i ◁ B p ◁ B j ◁ (ρ_ (B q)).inv := by
  subst h₁ h₂ hl
  simp only [tubeListIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, castIso_refl,
    eqToHom_refl, Category.id_comp, Category.comp_id, Iso.refl_inv]
  simp only [appIso, List.cons_append, List.nil_append, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv]
  dsimp only [listObj]
  monoidal

variable [RigidCategory C] [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C]
  (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
  (o : Orientation M) (h : f ≠ g) (Y : F → Option (Center C))
  {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂) (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))

/-- The vertex of a disc with one side, read at its colour and on that side. -/
def sideVertex (X : E → C) {a : F} {z : Center C} (hz : Y a = some z) (i : D)
    (φ : discSource (leftDualColours Y a) ⟶ boundaryWord M o base.1 X a) :
    𝟙_ C ⟶ z.1 ⊗ leg M o X i :=
  stateVertex k (Y a) φ ≫ eqToHom (congrArg (discWord · (boundaryWord M o base.1 X a)) hz) ≫
    z.1 ◁ sideTo (leg M o X) i (walk M (base.1 a))

open Classical in
/-- **The vertex of a tube between two discs with one side each.** -/
theorem hollowVertex_tubeVertices (X : E ⊕ PUnit.{t + 1} → C) {i j : D}
    (hi : walk M (base.1 f) = [i]) (hj : walk M (base.1 g) = [j])
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶
      boundaryWord M o base.1 (fun e => X (Sum.inl e)) a)
    (p : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X
        ⟨f, h⟩ = listObj (leg (tubeMap M base h) (tubeOrientation base o h) X)
          [Sum.inl i, Sum.inr false, Sum.inl j, Sum.inr true]) :
    hollowVertex (leftDualColours (tubeColours f g Y)) (tubeVertices o h Y k hf hg π X φ) ⟨f, h⟩ ≫
        eqToHom p =
      crossCup (z₂.2.β (X (Sum.inr PUnit.unit))).inv
          (contractLeg (A := z₁.1) (B := z₂.1) π.f
            (sideVertex k o Y (fun e => X (Sum.inl e)) hf i (φ f)))
          (η_ (X (Sum.inr PUnit.unit)) ((X (Sum.inr PUnit.unit))ᘁ : C))
          (sideVertex k o Y (fun e => X (Sum.inl e)) hg j (φ g)) ≫
        leg M o (fun e => X (Sum.inl e)) i ◁ (X (Sum.inr PUnit.unit) ◁
          leg M o (fun e => X (Sum.inl e)) j ◁ (ρ_ ((X (Sum.inr PUnit.unit))ᘁ : C)).inv) := by
  have hn : leftDualColours (tubeColours f g Y) ⟨f, h⟩ = none := by
    simp [leftDualColours, tubeColours]
    rfl
  have hu : ∀ {a : F} {z : Center C} (hz : Y a = some z) (i : D),
      sideVertex k o Y (fun e => X (Sum.inl e)) hz i (φ a) =
        (stateVertex k (Y a) (φ a) ≫ eqToHom (congrArg
          (discWord · (boundaryWord M o base.1 (fun e => X (Sum.inl e)) a)) hz)) ≫
          z.1 ◁ sideTo (leg M o fun e => X (Sum.inl e)) i (walk M (base.1 a)) := fun hz i =>
    (Category.assoc _ _ _).symm
  rw [hu hf i, hu hg j]
  erw [contractLeg_comp_whiskerLeft]
  erw [crossCup_natural_legs]
  rw [hollowVertex_of_eq _ hn]
  simp only [tubeVertices, dif_pos, tubeVertex, circleVertex, tubeWordIso, tubeMapWordIso,
    Iso.trans_hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  refine congrArg (crossCup _ _ _ _ ≫ ·) ?_
  have hside : ∀ (B : D → C) (l : List D) (x : D) (hl : l = [x]) {P : C}
      (q₁ : listObj B l = P) (q₂ : P = B x ⊗ 𝟙_ C),
      eqToHom q₁ ≫ eqToHom q₂ ≫ (ρ_ (B x)).hom = sideTo B x l := by
    rintro B l x rfl P rfl q₂
    simp [sideTo]
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
    (tubeListIso_single _ (by rw [hi]; rfl) (by rw [hj]; rfl) _ _))).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  simp only [tensorIso_hom, whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.hom]
  refine (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) (hside _ _ _ hi _ _) ?_)
  exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (_ ◁ ·)
    ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ _) (hside _ _ _ hj _ _))))

end ShortProofs.TuraevViroExtended
