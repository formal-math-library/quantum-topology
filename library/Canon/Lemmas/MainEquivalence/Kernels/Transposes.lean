import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Monoidal functors and transposes

Let `K'` and `K` be dual objects of a monoidal category.  Arrows from `N` to `M ⊗ K` are the same as
arrows from `N ⊗ K'` to `M`.  Monoidal functors respect this.

## Main results

* `CategoryTheory.Functor.Monoidal.tensorRightHomEquiv_symm_square_iff`: transposes in a square.
* `CategoryTheory.Functor.Monoidal.exists_tensorRight_iso`: tensor products with a pulled back
  kernel, in squares.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Functor.Monoidal

section Transposes

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] {K' K N M : C} [ExactPairing K' K] {R G : D}

/-- Monoidal functors commute with transposes of arrows to tensor products. -/
theorem μ_comp_map_tensorRightHomEquiv_symm (v : N ⟶ M ⊗ K) :
    letI := mapExactPairing F K' K
    μ F N K' ≫ F.map ((tensorRightHomEquiv N K' K M).symm v) =
      (tensorRightHomEquiv _ (F.obj K') (F.obj K) _).symm (F.map v ≫ δ F M K) := by
  change μ F N K' ≫ F.map (v ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ _ _ ≫ (ρ_ _).hom) =
    (F.map v ≫ δ F M K) ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (μ F K K' ≫ F.map (ε_ K' K) ≫ η F) ≫ (ρ_ _).hom
  simp only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator, map_rightUnitor,
    Category.assoc, μ_δ_assoc]
  simp

/-- **Transposes in a square** with a monoidal functor. -/
theorem tensorRightHomEquiv_symm_square_iff {α : F.obj N ⟶ R} {β : F.obj M ⟶ G} {v : N ⟶ M ⊗ K}
    {w : R ⟶ G ⊗ F.obj K} :
    letI := mapExactPairing F K' K
    F.map ((tensorRightHomEquiv N K' K M).symm v) ≫ β =
        (δ F N K' ≫ α ▷ F.obj K') ≫ (tensorRightHomEquiv _ (F.obj K') (F.obj K) _).symm w ↔
      F.map v ≫ δ F M K ≫ β ▷ F.obj K = α ≫ w := by
  let _ := mapExactPairing F K' K
  rw [← cancel_epi (μ F N K'), ← Category.assoc, μ_comp_map_tensorRightHomEquiv_symm,
    Category.assoc, μ_δ_assoc, ← tensorRightHomEquiv_symm_naturality, Equiv.eq_symm_apply,
    tensorRightHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc]

end Transposes

variable {U U' V V' : Type*} [Category* U] [Category* U'] [Category* V] [Category* V']
  [MonoidalCategory U] [MonoidalCategory U'] [MonoidalCategory V] [MonoidalCategory V'] {g : V ⥤ U}
  {P : U ⥤ U'} {P' : V ⥤ V'} {g' : V' ⥤ U'} [g.Monoidal] [P.Monoidal] [P'.Monoidal] [g'.Monoidal]

/-- Tensor products in a square: the tensor product of an arrow `c` with an object, pulled back
along a square of monoidal functors. -/
theorem map_tensor_square (κ : g ⋙ P ≅ P' ⋙ g') [NatTrans.IsMonoidal κ.hom] {X K : V} {X' : V'}
    {c : P'.obj X ⟶ X'} {Z : U} {Z' : U'} {ρ : Z ≅ g.obj X} {ρ' : Z' ≅ g'.obj X'}
    {d : P.obj Z ⟶ Z'} (h : d ≫ ρ'.hom = P.map ρ.hom ≫ κ.hom.app X ≫ g'.map c) :
    P.map (δ g X K ≫ ρ.inv ▷ g.obj K) ≫ δ P Z (g.obj K) ≫ d ▷ P.obj (g.obj K) =
      (κ.hom.app (X ⊗ K) ≫ g'.map (δ P' X K ≫ c ▷ P'.obj K)) ≫
        δ g' X' (P'.obj K) ≫ ρ'.inv ▷ _ ≫ Z' ◁ κ.inv.app K := by
  have hd : d = P.map ρ.hom ≫ κ.hom.app X ≫ g'.map c ≫ ρ'.inv := by
    rw [← cancel_mono ρ'.hom, h]
    simp
  subst hd
  have h₁ : κ.hom.app (X ⊗ K) ≫ g'.map (δ P' X K) ≫ δ g' _ _ =
      P.map (δ g X K) ≫ δ P _ _ ≫ (κ.hom.app X ⊗ₘ κ.hom.app K) := by
    simpa using NatTrans.IsMonoidal.app_tensor_comp_δ κ.hom X K
  have h₂ : P.map (ρ.inv ▷ g.obj K) ≫ P.map (ρ.hom ▷ g.obj K) = 𝟙 _ := by
    rw [← P.map_comp, ← MonoidalCategory.comp_whiskerRight, ρ.inv_hom_id, id_whiskerRight, P.map_id]
  have h₃ : Z' ◁ κ.hom.app K ≫ Z' ◁ κ.inv.app K = 𝟙 (Z' ⊗ P.obj (g.obj K)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app]
    exact MonoidalCategory.whiskerLeft_id _ _
  simp only [Functor.map_comp, Category.assoc, ← δ_natural_left_assoc, reassoc_of% h₁]
  simp only [MonoidalCategory.comp_whiskerRight, δ_natural_left_assoc,
    MonoidalCategory.tensorHom_def, Category.assoc]
  rw [reassoc_of% h₂, whisker_exchange_assoc, whisker_exchange_assoc, h₃, Category.comp_id]

variable {T T' : Type*} [Category* T] [Category* T'] {Q : T ⥤ V} {Q' : T' ⥤ V'} {r : T ⥤ U}
  {r' : T' ⥤ U'} {N : T ⥤ T'}

/-- **Products with a pulled back kernel**: tensor product with `K` after `Q`, pulled back along
`g`, is tensor product with the pullback of `K` after the composite.  This is natural in squares
that commute strictly. -/
theorem exists_tensorRight_iso {ρ : r ≅ Q ⋙ g} (hρ : ∀ M, ∃ h, ρ.hom.app M = eqToHom h)
    {ρ' : r' ≅ Q' ⋙ g'} (hρ' : ∀ M, ∃ h, ρ'.hom.app M = eqToHom h) {κ : g ⋙ P ≅ P' ⋙ g'}
    [NatTrans.IsMonoidal κ.hom] (hκ : ∀ M, ∃ h, κ.hom.app M = eqToHom h) (K : V) :
    ∃ (E : (Q ⋙ tensorRight K) ⋙ g ≅ r ⋙ tensorRight (g.obj K))
      (E' : (Q' ⋙ tensorRight (P'.obj K)) ⋙ g' ≅ r' ⋙ tensorRight (P.obj (g.obj K))),
      ∀ {M : T} {M' : T'} (b : N.obj M ⟶ M') (h₁ : P.obj (r.obj M) = r'.obj (N.obj M))
        (h₂ : P'.obj (Q.obj M) = Q'.obj (N.obj M))
        (h₃ : P.obj (g.obj (Q.obj M ⊗ K)) = g'.obj (P'.obj (Q.obj M ⊗ K))),
        P.map (E.hom.app M) ≫ δ P (r.obj M) (g.obj K) ≫
            (eqToHom h₁ ≫ r'.map b) ▷ P.obj (g.obj K) =
          (eqToHom h₃ ≫ g'.map (δ P' (Q.obj M) K ≫ (eqToHom h₂ ≫ Q'.map b) ▷ P'.obj K)) ≫
            E'.hom.app M' := by
  refine ⟨Functor.isoWhiskerLeft Q (commTensorRight g K).symm ≪≫
      Functor.isoWhiskerRight ρ.symm (tensorRight (g.obj K)),
    Functor.isoWhiskerLeft Q' (commTensorRight g' (P'.obj K)).symm ≪≫
      Functor.isoWhiskerRight ρ'.symm (tensorRight (g'.obj (P'.obj K))) ≪≫
        Functor.isoWhiskerLeft r' ((tensoringRight U').mapIso (κ.app K).symm),
    fun {M M'} b h₁ h₂ h₃ => ?_⟩
  obtain ⟨p₁, hp₁⟩ := hρ M
  obtain ⟨p₂, hp₂⟩ := hρ' (N.obj M)
  obtain ⟨p₃, hp₃⟩ := hκ (Q.obj M)
  obtain ⟨p₄, hp₄⟩ := hκ (Q.obj M ⊗ K)
  have hn := ρ'.hom.naturality b
  dsimp only [Functor.comp_map] at hn
  have h := map_tensor_square κ (K := K) (c := eqToHom h₂ ≫ Q'.map b) (ρ := ρ.app M)
    (ρ' := ρ'.app M') (d := eqToHom h₁ ≫ r'.map b) (by
      rw [Iso.app_hom, Iso.app_hom, Category.assoc, hn, hp₁, hp₂, hp₃]
      simp [eqToHom_map])
  rwa [hp₄] at h

end CategoryTheory.Functor.Monoidal
