import Canon.Lemmas.LanglandsSatake.Semisimple.SemisimpleQuotient
import Canon.Lemmas.MainEquivalence.Kernels.PointValues
import Canon.MainEquivalence.ShiftedProducts

/-!
# Two monoidal structures on values at points

Let a monoidal functor have values of maps at points, and let objects on the left permute the
points.  The change between its monoidal structure and a second one has values that are natural
automorphisms of products.  They are associative up to the permutations, so they are products that
depend on a degree.

## Main definitions

* `CategoryTheory.Functor.CoreMonoidal.tensorChange`: the change between two monoidal structures.
* `CategoryTheory.PointValues.changeAt`: its value at a point.

## Main results

* `MainEquivalence.exists_shiftedProducts`: for representations of a monoid in a group.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal FDComod

namespace CategoryTheory

section Change

variable {C 𝒜 : Type*} [Category* C] [Category* 𝒜] [MonoidalCategory C] [MonoidalCategory 𝒜]
  {F : C ⥤ 𝒜} [F.Monoidal] (t : F.CoreMonoidal)

namespace Functor.CoreMonoidal

/-- **The change between two monoidal structures** of a functor. -/
abbrev tensorChange (V W : C) : F.obj (V ⊗ W) ≅ F.obj (V ⊗ W) :=
  (Functor.Monoidal.μIso F V W).symm ≪≫ t.μIso V W

theorem tensorChange_natural {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
    F.map (f ⊗ₘ g) ≫ (t.tensorChange V' W').hom = (t.tensorChange V W).hom ≫ F.map (f ⊗ₘ g) := by
  have h₁ := (δ_natural F f g).symm
  have h₂ : (F.map f ⊗ₘ F.map g) ≫ (t.μIso V' W').hom = (t.μIso V W).hom ≫ F.map (f ⊗ₘ g) := by
    simp [tensorHom_def]
  simp [reassoc_of% h₁, h₂]

theorem tensorChange_assoc (V W Z : C) :
    (δ F (V ⊗ W) Z ≫ (t.tensorChange V W).hom ▷ F.obj Z ≫ μ F (V ⊗ W) Z) ≫
        (t.tensorChange (V ⊗ W) Z).hom =
      F.map (α_ V W Z).hom ≫ (δ F V (W ⊗ Z) ≫ F.obj V ◁ (t.tensorChange W Z).hom ≫
        μ F V (W ⊗ Z)) ≫ (t.tensorChange V (W ⊗ Z)).hom ≫ F.map (α_ V W Z).inv := by
  have h := Functor.OplaxMonoidal.associativity F V W Z
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Iso.trans_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_inv, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← reassoc_of% h, ← t.associativity_assoc]
  simp

end Functor.CoreMonoidal

end Change

namespace PointValues

variable {C D 𝒜 : Type*} [Category* C] [Category* D] [Category* 𝒜] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory 𝒜] [Preadditive D] [Preadditive 𝒜] {F : C ⥤ D} {G : D ⥤ 𝒜}
  [F.Monoidal] [G.Monoidal] {B : Type*} (v : PointValues G B)

theorem map_comp_values {X Y Z : D} (f : X ⟶ Y) (e : G.obj Y ⟶ G.obj Z) (b : B) :
    f ≫ v.values Y Z e b = v.values X Z (G.map f ≫ e) b := by
  rw [v.values_comp, v.values_map]

theorem values_comp_map {X Y Z : D} (e : G.obj X ⟶ G.obj Y) (f : Y ⟶ Z) (b : B) :
    v.values X Y e b ≫ f = v.values X Z (e ≫ G.map f) b := by
  rw [v.values_comp, v.values_map]

variable {b : B}

/-- The value of a product with an object on the right. -/
theorem map_whiskerRight_eq {V V' : C} {f : V ⟶ V'} {e : (F ⋙ G).obj V ⟶ (F ⋙ G).obj V'}
    (h : F.map f = v.values _ _ e b) (W : C) : F.map (f ▷ W) =
      v.values _ _ (δ (F ⋙ G) V W ≫ e ▷ (F ⋙ G).obj W ≫ μ (F ⋙ G) V' W) b := by
  rw [Functor.Monoidal.map_whiskerRight, h, ← v.values_whiskerRight, values_comp_map,
    map_comp_values]
  simp

/-- The value of a product with an object on the left that permutes the points. -/
theorem map_whiskerLeft_eq {V W W' : C} {γ : Equiv.Perm B} (hV : v.moves γ (F.obj V)) {f : W ⟶ W'}
    {e : (F ⋙ G).obj W ⟶ (F ⋙ G).obj W'} (h : F.map f = v.values _ _ e (γ b)) : F.map (V ◁ f) =
      v.values _ _ (δ (F ⋙ G) V W ≫ (F ⋙ G).obj V ◁ e ≫ μ (F ⋙ G) V W') b := by
  rw [Functor.Monoidal.map_whiskerLeft, h, ← hV, values_comp_map, map_comp_values]
  simp

variable (t : (F ⋙ G).CoreMonoidal) [F.Full] [F.Faithful]

/-- **The value at a point** of the change between two monoidal structures. -/
def changeAt (b : B) (V W : C) : V ⊗ W ≅ V ⊗ W :=
  F.preimageIso
    { hom := v.values _ _ (t.tensorChange V W).hom b
      inv := v.values _ _ (t.tensorChange V W).inv b
      hom_inv_id := by
        rw [← v.values_comp, Iso.hom_inv_id]
        exact (congrArg (v.values _ _ · b) (G.map_id _).symm).trans (v.values_map _ b)
      inv_hom_id := by
        rw [← v.values_comp, Iso.inv_hom_id]
        exact (congrArg (v.values _ _ · b) (G.map_id _).symm).trans (v.values_map _ b) }

theorem map_changeAt (b : B) (V W : C) :
    F.map (v.changeAt t b V W).hom = v.values _ _ (t.tensorChange V W).hom b :=
  F.map_preimage _

theorem changeAt_natural (b : B) {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ (v.changeAt t b V' W').hom = (v.changeAt t b V W).hom ≫ (f ⊗ₘ g) := by
  apply F.map_injective
  rw [F.map_comp, F.map_comp, map_changeAt, map_changeAt, map_comp_values, values_comp_map]
  exact congrArg (v.values _ _ · b) (t.tensorChange_natural f g)

/-- **The values are associative** up to the permutations of the points. -/
theorem changeAt_assoc {V : C} {γ : Equiv.Perm B} (hV : v.moves γ (F.obj V)) (b : B) (W W' : C) :
    (v.changeAt t b (V ⊗ W) W').hom ≫ (v.changeAt t b V W).hom ▷ W' = (α_ V W W').hom ≫
      (v.changeAt t b V (W ⊗ W')).hom ≫ V ◁ (v.changeAt t (γ b) W W').hom ≫ (α_ V W W').inv := by
  have h₁ := v.changeAt_natural t b (v.changeAt t b V W).hom (𝟙 W')
  have h₂ := v.changeAt_natural t b (𝟙 V) (v.changeAt t (γ b) W W').hom
  rw [tensorHom_id] at h₁
  rw [id_tensorHom] at h₂
  rw [← h₁, ← reassoc_of% h₂]
  apply F.map_injective
  simp only [F.map_comp]
  rw [v.map_whiskerRight_eq (v.map_changeAt t b V W), map_changeAt,
    v.map_whiskerLeft_eq hV (v.map_changeAt t (γ b) W W'), map_changeAt, ← v.values_comp,
    v.values_comp_map _ (F.map (α_ V W W').inv), ← v.values_comp, map_comp_values]
  exact congrArg (v.values _ _ · b) (t.tensorChange_assoc V W W')

end PointValues

end CategoryTheory

namespace MainEquivalence

variable {k S L : Type u} [Field k] [CommRing S] [Bialgebra k S] [CommRing L] [HopfAlgebra k L]
  {i : S →ₐc[k] L} (hi : Function.Injective i) {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Preadditive 𝒜]
  [MonoidalCategory 𝒜] {G : FDComod k L ⥤ 𝒜} [G.Monoidal] {B : Type*} (v : PointValues G B)

include hi in
/-- **Products of values that depend on a degree.**  A second monoidal structure `t` on the values
at representations of a monoid gives products up to automorphisms, the values at the images of a
point `b` under the permutations `φ γ`. -/
theorem exists_shiftedProducts (t : (corestrict i.toCoalgHom ⋙ G).CoreMonoidal) {Γ : Type*}
    [AddCommGroup Γ] {deg : Γ → ObjectProperty (FDComod k S)} (φ : Γ → Equiv.Perm B)
    (hφ : ∀ γ γ', φ (γ + γ') = φ γ * φ γ')
    (hdeg : ∀ γ V, deg γ V → v.moves (φ γ) ((corestrict i.toCoalgHom).obj V)) (b : B) :
    ∃ E : ShiftedProducts deg, ∀ γ V W, (corestrict i.toCoalgHom).map (E.iso γ V W).hom =
      v.values _ _ (δ (corestrict i.toCoalgHom ⋙ G) V W ≫ (t.μIso V W).hom) (φ γ b) := by
  have := LanglandsSatake.full_corestrict i.toCoalgHom hi
  have := LanglandsSatake.faithful_corestrict i.toCoalgHom
  refine ⟨⟨fun γ => v.changeAt t (φ γ b), fun γ => v.changeAt_natural t (φ γ b),
    fun γ {γ' V} hV W W' => ?_⟩, fun γ => v.map_changeAt t (φ γ b)⟩
  rw [add_comm γ γ', hφ]
  exact v.changeAt_assoc t (hdeg γ' V hV) (φ γ b) W W'

end MainEquivalence

end
