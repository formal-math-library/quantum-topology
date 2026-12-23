import Canon.Lemmas.Links3.ModularExtension.GluingAlgebra

/-!
# Algebra maps from the canonical algebra

Let `L = ⨁ᵢ E (X' i, X i)` be the canonical algebra of a braided category `B` for a monoidal functor
`E : B × B ⥤ P`, and `G : P ⥤ Q` an additive monoidal functor. The algebra maps from `G L` to an
algebra `R` are the families of morphisms `G (E (x, y)) ⟶ R`, one for each morphism `x ⊗ y ⟶ 𝟙`,
that are natural, unital and multiplicative: `Published3.GluingAlgebra.exists_map_coendObj`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Functor.LaxMonoidal

namespace Published3.GluingAlgebra

open TensorCat TensorCat.CanonicalAlgebra

universe w v₁ v₂ v₃ u₁ u₂ u₃ w'

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B] [RightRigidCategory B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [MonoidalPreadditive P]
  [Linear k P] {E : B × B ⥤ P} [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')] (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)
  {Q : Type u₃} [Category.{v₃} Q] [Preadditive Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
  (G : P ⥤ Q) [G.Monoidal] [G.Additive] {R : Q} [MonObj R]

include hE

omit [E.Monoidal] [BraidedCategory B] [MonoidalCategory P] [MonoidalPreadditive P]
  [MonoidalPreadditive Q] [MonoidalCategory Q] [MonObj R] [G.Monoidal] in
/-- A natural family of morphisms from the values of `E` extends to the canonical algebra. -/
theorem exists_map_toCoend_comp
    (φ : ∀ {x y : B}, (x ⊗ y ⟶ 𝟙_ B) → (G.obj (E.obj (x, y)) ⟶ R))
    (hφ : ∀ {x x' y y' : B} (a : x ⟶ x') (b : y ⟶ y') (f : x' ⊗ y' ⟶ 𝟙_ B),
      φ ((a ⊗ₘ b) ≫ f) = G.map (emap E a b) ≫ φ f) :
    ∃ ψ : G.obj (coendObj E X X') ⟶ R, ∀ {x y : B} (f : x ⊗ y ⟶ 𝟙_ B),
      G.map (toCoend E X' h f) ≫ ψ = φ f := by
  refine ⟨∑ i, G.map (prj E X X' i) ≫ φ (ε_ (X i) (X' i)), fun {x y} f => ?_⟩
  have h5 := map_iota_desc X' G hE h (fun Z Z' _ => φ (ε_ Z Z')) (by
    intro Z Z' W W' _ _ g
    rw [← hφ, ← hφ, tensorHom_id, id_tensorHom, rightMate_evaluation]) y yᘁ
  rw [toCoend, G.map_comp, Category.assoc, h5, ← hφ, bend_tensorHom_id_comp_evaluation]

/-- **Algebra maps from the canonical algebra.** A natural, unital and multiplicative family of
morphisms from the values of `E` to an algebra `R` extends to an algebra map. -/
theorem exists_map_coendObj
    (φ : ∀ {x y : B}, (x ⊗ y ⟶ 𝟙_ B) → (G.obj (E.obj (x, y)) ⟶ R))
    (hφ : ∀ {x x' y y' : B} (a : x ⟶ x') (b : y ⟶ y') (f : x' ⊗ y' ⟶ 𝟙_ B),
      φ ((a ⊗ₘ b) ≫ f) = G.map (emap E a b) ≫ φ f)
    (h₁ : ε (E ⋙ G) ≫ φ (λ_ (𝟙_ B)).hom = MonObj.one)
    (h₂ : ∀ {x x' y y' : B} (f : x ⊗ y ⟶ 𝟙_ B) (g : x' ⊗ y' ⟶ 𝟙_ B),
      μ (E ⋙ G) (x, y) (x', y') ≫ φ ((@tensorμ B _ _ (reverseBraiding B) x x' y y') ≫
        (f ⊗ₘ g) ≫ (λ_ (𝟙_ B)).hom) = (φ f ⊗ₘ φ g) ≫ MonObj.mul) :
    ∃ ψ : G.obj (coendObj E X X') ⟶ R,
      (∀ {x y : B} (f : x ⊗ y ⟶ 𝟙_ B), G.map (toCoend E X' h f) ≫ ψ = φ f) ∧
      ε G ≫ G.map (one E X' h) ≫ ψ = MonObj.one ∧
      μ G _ _ ≫ G.map (mul E X' h) ≫ ψ = (ψ ⊗ₘ ψ) ≫ MonObj.mul := by
  obtain ⟨ψ, hψ⟩ := exists_map_toCoend_comp X' hE h G φ hφ
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [← ε_comp_toCoend X' hE h, G.map_comp, Category.assoc, hψ, ← h₁]
    exact (Category.assoc _ _ _).symm
  · have h5 (i : ι) : inj E X X' i = toCoend E X' h (ε_ (X i) (X' i)) := by
      have h6 := tensorHom_comp_iota X' hE h (𝟙 (X' i)) (𝟙 (X i))
      rw [emap_id, Category.id_comp, iota_family X' hE h] at h6
      rw [h6, id_tensorHom_id, Category.id_comp]
    have hext {T : Q} {u v : G.obj (coendObj E X X') ⊗ G.obj (coendObj E X X') ⟶ T}
        (huv : ∀ a b, (G.map (inj E X X' a) ⊗ₘ G.map (inj E X X' b)) ≫ u =
          (G.map (inj E X X' a) ⊗ₘ G.map (inj E X X' b)) ≫ v) : u = v := by
      refine map_coendObj_hom_ext X' (G ⋙ tensorLeft (G.obj (coendObj E X X'))) fun b => ?_
      refine map_coendObj_hom_ext X' (G ⋙ tensorRight (G.obj (E.obj (X' b, X b)))) fun a => ?_
      have := huv a b
      simp only [tensorHom_def, Category.assoc] at this
      exact this
    refine hext fun a b => ?_
    rw [h5, h5, μ_natural_assoc, ← G.map_comp_assoc, toCoend_tensorHom_mul X' hE h, G.map_comp,
      Category.assoc, hψ, tensorHom_comp_tensorHom_assoc, hψ, hψ, ← h₂]
    exact (Category.assoc _ _ _).symm

/-- **Characters of the canonical algebra.** Let `(x, y) ↦ G (E (x, y))` be monoidally isomorphic to
`(x, y) ↦ S (x ⊗ y)` for a monoidal functor `S`. Then `G L` has an algebra map to the unit object
that is given on `G (E (x, y))` by the values of `S` at the morphisms `x ⊗ y ⟶ 𝟙`. -/
theorem exists_character (S : B ⥤ Q) [S.Monoidal] (ψ : E ⋙ G ≅ tensor B ⋙ S)
    [NatTrans.IsMonoidal ψ.hom] : ∃ e : G.obj (coendObj E X X') ⟶ 𝟙_ Q,
      (∀ {x y : B} (f : x ⊗ y ⟶ 𝟙_ B), G.map (toCoend E X' h f) ≫ e =
        ψ.hom.app (x, y) ≫ S.map f ≫ Functor.OplaxMonoidal.η S) ∧
      ε G ≫ G.map (one E X' h) ≫ e = 𝟙 (𝟙_ Q) ∧
      μ G _ _ ≫ G.map (mul E X' h) ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ Q)).hom := by
  refine exists_map_coendObj X' hE h G (R := 𝟙_ Q)
    (fun {x y} f => ψ.hom.app (x, y) ≫ S.map f ≫ Functor.OplaxMonoidal.η S)
    (fun {x x' y y'} a b f => ?_) ?_ fun {x x' y y'} f g => ?_
  · have h1 := ψ.hom.naturality (Prod.mkHom a b)
    have h2 : G.map (emap E a b) ≫ ψ.hom.app (x', y') = ψ.hom.app (x, y) ≫ S.map (a ⊗ₘ b) := h1
    rw [S.map_comp, Category.assoc, reassoc_of% h2]
  · have h1 : ε (E ⋙ G) ≫ ψ.hom.app (𝟙_ B, 𝟙_ B) = ε S ≫ S.map (λ_ (𝟙_ B)).inv :=
      NatTrans.IsMonoidal.unit (τ := ψ.hom)
    rw [reassoc_of% h1, ← S.map_comp_assoc, Iso.inv_hom_id, S.map_id, Category.id_comp]
    exact Functor.Monoidal.ε_η S
  · have h1 : μ (E ⋙ G) (x, y) (x', y') ≫ ψ.hom.app (x ⊗ x', y ⊗ y') =
        (ψ.hom.app (x, y) ⊗ₘ ψ.hom.app (x', y')) ≫ μ S (x ⊗ y) (x' ⊗ y') ≫
          S.map (tensorμ x y x' y') :=
      NatTrans.IsMonoidal.tensor (τ := ψ.hom) (x, y) (x', y')
    have h2 : tensorμ x y x' y' ≫ @tensorμ B _ _ (reverseBraiding B) x x' y y' = 𝟙 _ :=
      tensorμ_tensorδ x y x' y'
    have h3 : μ S (𝟙_ B) (𝟙_ B) ≫ S.map (λ_ (𝟙_ B)).hom ≫ Functor.OplaxMonoidal.η S =
        (Functor.OplaxMonoidal.η S ⊗ₘ Functor.OplaxMonoidal.η S) ≫ (λ_ (𝟙_ Q)).hom := by
      rw [← cancel_epi (ε S ▷ S.obj (𝟙_ B)), ← Functor.LaxMonoidal.left_unitality_assoc,
        whiskerRight_comp_tensorHom_assoc, Functor.Monoidal.ε_η, id_tensorHom,
        leftUnitor_naturality]
    rw [reassoc_of% h1, ← S.map_comp_assoc, reassoc_of% h2, S.map_comp, Category.assoc,
      ← μ_natural_assoc, h3]
    simp only [tensorHom_comp_tensorHom_assoc]
    rfl

end Published3.GluingAlgebra
