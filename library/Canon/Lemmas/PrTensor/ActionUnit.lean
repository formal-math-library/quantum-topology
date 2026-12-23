/-
The unit constraint of the action through the Drinfeld centre, and the monoidal functors that are
compatible with two such actions.
-/
import Canon.Lemmas.PrTensor.CenterBalancing

/-!
# Monoidal functors compatible with actions through the Drinfeld centre

Let `Ρ : A ⥤ Center M` be a monoidal functor. The action functor `(m, a) ↦ m ⊗ Ρ a` from `M × A`
to `M` is monoidal (`PrTensorLemmas.actFunctorMonoidal`) and `m ⊗ Ρ 𝟙 ≅ m`, naturally and
monoidally (`PrTensorLemmas.actFunctorUnit`). Hence a monoidal functor `G : M ⥤ M` that carries one
such action functor to another, up to a monoidal isomorphism, is monoidally isomorphic to the
identity (`PrTensorLemmas.UnitConstraint.μ_comp_compare`), and so it carries the braiding of a
braided category `M` to the braiding. If `G` moreover carries the braiding of an object `x` to a
half-braiding `b` of `x`, then `b` is the braiding
(`PrTensorLemmas.UnitConstraint.halfBraiding_eq_braiding`).
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalRightAction

universe v₁ v₂ u₁ u₂

variable {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]

/-- An isomorphism of `m ↦ B (m, 𝟙)` with the identity of `M`, natural and monoidal, for a monoidal
functor `B` from `M × A` to `M`. -/
structure UnitConstraint (B : M × A ⥤ M) [B.Monoidal] where
  /-- The isomorphism `B (m, 𝟙) ≅ m`. -/
  iso (m : M) : B.obj (m, 𝟙_ A) ≅ m
  /-- The isomorphism is natural. -/
  naturality {m m' : M} (f : m ⟶ m') :
    B.map (Prod.mkHom f (𝟙 (𝟙_ A))) ≫ (iso m').hom = (iso m).hom ≫ f
  /-- The isomorphism is monoidal. -/
  μ_iso (m m' : M) :
    μ B (m, 𝟙_ A) (m', 𝟙_ A) ≫ B.map (Prod.mkHom (𝟙 (m ⊗ m')) (λ_ (𝟙_ A)).hom) ≫
      (iso (m ⊗ m')).hom = (iso m).hom ⊗ₘ (iso m').hom

namespace UnitConstraint

variable {B B' : M × A ⥤ M} [B.Monoidal] [B'.Monoidal] (u : UnitConstraint B)
  (u' : UnitConstraint B') (G : M ⥤ M) (θ : B ⋙ G ≅ B')

/-- The isomorphism `G m ≅ m` for a functor `G` that carries `B` to `B'`. -/
def compare (m : M) : G.obj m ≅ m :=
  G.mapIso (u.iso m).symm ≪≫ θ.app (m, 𝟙_ A) ≪≫ u'.iso m

/-- The isomorphism `G m ≅ m` is natural. -/
theorem map_comp_compare {m m' : M} (f : m ⟶ m') :
    G.map f ≫ (u.compare u' G θ m').hom = (u.compare u' G θ m).hom ≫ f := by
  have h1 : f ≫ (u.iso m').inv = (u.iso m).inv ≫ B.map (Prod.mkHom f (𝟙 (𝟙_ A))) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, u.naturality]
  have h2 := θ.hom.naturality (Prod.mkHom f (𝟙 (𝟙_ A)))
  simp only [Functor.comp_map] at h2
  simp only [compare, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
    Category.assoc]
  rw [← u'.naturality f, ← reassoc_of% h2, ← Functor.map_comp_assoc, h1, Functor.map_comp_assoc]

/-- The isomorphism `G m ≅ m` is monoidal. -/
theorem μ_comp_compare [G.Monoidal] [NatTrans.IsMonoidal θ.hom] (m m' : M) :
    μ G m m' ≫ (u.compare u' G θ (m ⊗ m')).hom =
      (u.compare u' G θ m).hom ⊗ₘ (u.compare u' G θ m').hom := by
  have h1 : (u.iso (m ⊗ m')).inv = ((u.iso m).inv ⊗ₘ (u.iso m').inv) ≫
      μ B (m, 𝟙_ A) (m', 𝟙_ A) ≫ B.map (Prod.mkHom (𝟙 (m ⊗ m')) (λ_ (𝟙_ A)).hom) := by
    rw [← cancel_mono (u.iso (m ⊗ m')).hom, Category.assoc, Category.assoc, u.μ_iso,
      tensorHom_comp_tensorHom]
    simp
  have h2 := θ.hom.naturality (Prod.mkHom (𝟙 (m ⊗ m')) (λ_ (𝟙_ A)).hom)
  have h3 := NatTrans.IsMonoidal.tensor (τ := θ.hom) (m, 𝟙_ A) (m', 𝟙_ A)
  rw [Functor.LaxMonoidal.comp_μ] at h3
  simp only [Functor.comp_map] at h2
  simp only [compare, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
  rw [h1, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, ← u'.μ_iso m m']
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h3, reassoc_of% h2, ← Functor.LaxMonoidal.μ_natural_assoc]
  rfl

include u u' θ in
/-- If a monoidal functor `G` carries `B` to `B'`, and the braiding of an object `x` of a braided
category `M` to a half-braiding `b` of `x`, then `b` is the braiding. -/
theorem halfBraiding_eq_braiding [BraidedCategory M] [G.Monoidal] [NatTrans.IsMonoidal θ.hom]
    {x : M} (b : HalfBraiding x) (e : G.obj x ≅ x)
    (h : ∀ q : M, e.hom ▷ G.obj q ≫ (b.β (G.obj q)).hom =
      μ G x q ≫ G.map (β_ x q).hom ≫ δ G q x ≫ G.obj q ◁ e.hom) (q : M) :
    (b.β q).hom = (β_ x q).hom := by
  have h1 : μ G x q ≫ G.map (β_ x q).hom ≫ δ G q x = (β_ (G.obj x) (G.obj q)).hom := by
    have h2 : Mono (μ G q x ≫ (u.compare u' G θ (q ⊗ x)).hom) := inferInstance
    rw [← cancel_mono (μ G q x ≫ (u.compare u' G θ (q ⊗ x)).hom)]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    rw [u.map_comp_compare, ← Category.assoc, u.μ_comp_compare, u.μ_comp_compare,
      BraidedCategory.braiding_naturality]
  have h3 : (b.β (G.obj q)).hom = (β_ x (G.obj q)).hom := by
    rw [← cancel_epi (e.hom ▷ G.obj q), h q, reassoc_of% h1,
      BraidedCategory.braiding_naturality_left]
  rw [← cancel_epi (x ◁ (u.compare u' G θ q).hom), b.naturality, h3,
    BraidedCategory.braiding_naturality_right]

end UnitConstraint

section ActFunctor

/-- The tensor constraint of the action of the Drinfeld centre at an object over the unit object is
compatible with the isomorphism `m ⊗ 𝟙 ≅ m`. -/
theorem actCenterμ_comp_rightUnitor (m m' : M) (z : Center M) (e : z ⟶ 𝟙_ (Center M)) :
    (actCenterμ m z m' z ≫ (m ⊗ m') ◁ (e.f ⊗ₘ e.f)) ≫
        (m ⊗ m') ◁ (λ_ (𝟙_ M)).hom ≫ (ρ_ (m ⊗ m')).hom =
      (m ◁ e.f ≫ (ρ_ m).hom) ⊗ₘ (m' ◁ e.f ≫ (ρ_ m').hom) := by
  have h1 := actCenterμ_natural (𝟙 m) e (𝟙 m') e
  simp only [id_tensorHom] at h1
  rw [MonoidalCategory.whiskerLeft_id, id_tensorHom] at h1
  refine Eq.trans ?_ (tensorHom_comp_tensorHom _ _ _ _)
  rw [← h1, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  simp only [actCenterμ, Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
  monoidal

/-- A monoidal functor at the unit object: multiply and then forget is forget and then multiply. -/
theorem μ_comp_map_leftUnitor_comp_η {N : Type*} [Category N] [MonoidalCategory N] (F : A ⥤ N)
    [F.Monoidal] :
    μ F (𝟙_ A) (𝟙_ A) ≫ F.map (λ_ (𝟙_ A)).hom ≫ η F = (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ N)).hom := by
  have h := Functor.LaxMonoidal.left_unitality F (𝟙_ A)
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, h]
  simp [← comp_whiskerRight_assoc]

/-- Two factorizations of one morphism agree after whiskering. -/
theorem whiskerLeft_comp_three {g x₁ x₂ x₃ x₄ x₂' y y' : M} (p : y ⟶ g ⊗ x₁) (r : x₁ ⟶ x₂)
    (s : x₂ ⟶ x₃) (t : x₃ ⟶ x₄) (q : g ⊗ x₄ ⟶ y') {v : x₁ ⟶ x₂'} {w : x₂' ⟶ x₄}
    (h : r ≫ s ≫ t = v ≫ w) :
    (p ≫ g ◁ r) ≫ g ◁ s ≫ g ◁ t ≫ q = (p ≫ g ◁ v) ≫ g ◁ w ≫ q := by
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]

variable (Ρ : A ⥤ Center M) [Ρ.Monoidal]

/-- The action through a monoidal functor `Ρ` to the Drinfeld centre has a unit constraint:
`m ⊗ Ρ 𝟙 ≅ m`. -/
noncomputable def actFunctorUnit :
    letI := centralRightAction Ρ
    letI := actFunctorMonoidal Ρ
    UnitConstraint (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip) :=
  letI := centralRightAction Ρ
  letI := actFunctorMonoidal Ρ
  { iso := fun m =>
      whiskerLeftIso m ((Center.forget M).mapIso (Functor.Monoidal.εIso Ρ)).symm ≪≫ ρ_ m
    naturality := fun {m m'} f => by
      refine (congrArg (· ≫ _) (actFunctor_map_fst Ρ f (𝟙_ A))).trans ?_
      refine (whisker_exchange_assoc f (η Ρ).f (ρ_ m').hom).symm.trans ?_
      exact (congrArg (_ ≫ ·) (rightUnitor_naturality f)).trans (Category.assoc _ _ _).symm
    μ_iso := fun m m' =>
      (congrArg₂ (fun s t => s ≫ t ≫ _) (actFunctorMonoidal_μ Ρ m (𝟙_ A) m' (𝟙_ A))
        (actFunctor_map_snd Ρ (m ⊗ m') (λ_ (𝟙_ A)).hom)).trans
        ((whiskerLeft_comp_three _ _ _ (η Ρ).f (ρ_ (m ⊗ m')).hom
          (congrArg Center.Hom.f (μ_comp_map_leftUnitor_comp_η Ρ))).trans
          (actCenterμ_comp_rightUnitor m m' (Ρ.obj (𝟙_ A)) (η Ρ))) }

end ActFunctor

end PrTensorLemmas
