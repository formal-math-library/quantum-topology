import Canon.Lemmas.FurtherTheorems.RelativeProduct.PairingAlgebra
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.GluingData

/-!
# The functor of pairs of a Deligne product

For functors `K₁ : B ⥤ C` and `K₂ : B ⥤ D` and a functor `G` from pairs of objects of `C` and `D`
that respects the braidings, the functor `(x, y) ↦ G (K₁ x, K₂ y)` is the tensor product of the two
factors `G (K₁ x, 𝟙)` and `G (𝟙, K₂ y)`, as a monoidal functor.

* `factorIso`, `isMonoidal_factorIso`: the comparison.
* `isPairingAlgebra_of_iso`: the pairing algebra depends on the functor up to isomorphism.
-/

namespace Published3.Links.GluingAlgebra

open CategoryTheory MonoidalCategory Canon
open FurtherTheorems (IsPairingAlgebra)
open Functor.LaxMonoidal (ε μ)

universe v u v' u' v₁ u₁ v₂ u₂

section Pairs

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- The componentwise braiding of pairs. -/
@[instance_reducible]
def prodBraiding : BraidedCategory (C × D) where
  braiding p q := (β_ p.1 q.1).prod (β_ p.2 q.2)
  braiding_naturality_right p _ _ f :=
    Prod.ext (BraidedCategory.braiding_naturality_right p.1 f.1)
      (BraidedCategory.braiding_naturality_right p.2 f.2)
  braiding_naturality_left f r :=
    Prod.ext (BraidedCategory.braiding_naturality_left f.1 r.1)
      (BraidedCategory.braiding_naturality_left f.2 r.2)
  hexagon_forward p q r :=
    Prod.ext (BraidedCategory.hexagon_forward p.1 q.1 r.1)
      (BraidedCategory.hexagon_forward p.2 q.2 r.2)
  hexagon_reverse p q r :=
    Prod.ext (BraidedCategory.hexagon_reverse p.1 q.1 r.1)
      (BraidedCategory.hexagon_reverse p.2 q.2 r.2)

/-- A braided functor takes an exchange of the middle two of four objects to such an exchange. -/
theorem tensorμ_comp_tensorHom_μ {E : Type u} [Category.{v} E] [MonoidalCategory E]
    [BraidedCategory E] {Q : Type u'} [Category.{v'} Q] [MonoidalCategory Q] [BraidedCategory Q]
    (G : E ⥤ Q) [G.LaxBraided] {a a' b b' c d e e' k : E} {m : a ⊗ a' ⟶ c} {n : b ⊗ b' ⟶ d}
    {r : a ⊗ b ⟶ e} {r' : a' ⊗ b' ⟶ e'} {s : c ⊗ d ⟶ k} {l : e ⊗ e' ⟶ k}
    (h : tensorμ a b a' b' ≫ (m ⊗ₘ n) ≫ s = (r ⊗ₘ r') ≫ l) :
    tensorμ (G.obj a) (G.obj b) (G.obj a') (G.obj b') ≫
        ((μ G a a' ≫ G.map m) ⊗ₘ (μ G b b' ≫ G.map n)) ≫ μ G c d ≫ G.map s =
      ((μ G a b ≫ G.map r) ⊗ₘ (μ G a' b' ≫ G.map r')) ≫ μ G e e' ≫ G.map l := by
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    Functor.LaxMonoidal.μ_natural_assoc, Functor.LaxMonoidal.μ_natural_assoc,
    tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc, ← G.map_comp, ← G.map_comp, ← G.map_comp, h]

/-- The product of two images of the unit. -/
theorem tensorHom_ε_comp_μ {E : Type u} [Category.{v} E] [MonoidalCategory E]
    {Q : Type u'} [Category.{v'} Q] [MonoidalCategory Q] (G : E ⥤ Q) [G.LaxMonoidal]
    {a b c : E} {p : 𝟙_ E ⟶ a} {q : 𝟙_ E ⟶ b} {r : a ⊗ b ⟶ c} {s : 𝟙_ E ⟶ c}
    (h : (λ_ (𝟙_ E)).inv ≫ (p ⊗ₘ q) ≫ r = s) :
    (λ_ (𝟙_ Q)).inv ≫ ((ε G ≫ G.map p) ⊗ₘ (ε G ≫ G.map q)) ≫ μ G a b ≫ G.map r =
      ε G ≫ G.map s := by
  have h1 : (λ_ (𝟙_ Q)).inv ≫ (ε G ⊗ₘ ε G) ≫ μ G (𝟙_ E) (𝟙_ E) = ε G ≫ G.map (λ_ (𝟙_ E)).inv := by
    rw [← cancel_mono (G.map (λ_ (𝟙_ E)).hom), tensorHom_def']
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.left_unitality]
    simp [← Functor.map_comp]
  rw [← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural_assoc, ← G.map_comp,
    reassoc_of% h1, ← G.map_comp, h]

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]
  {Q : Type u'} [Category.{v'} Q] [MonoidalCategory Q] [BraidedCategory Q]
  (K₁ : B ⥤ C) [K₁.Monoidal] (K₂ : B ⥤ D) [K₂.Monoidal] (G : C × Reversed D ⥤ Q) [G.Monoidal]

/-- The tensor product of the two factors is the functor of pairs. -/
noncomputable def factorIso :
    (K₁ ⋙ GluingData.leftImage G).prod (K₂ ⋙ GluingData.rightImage G) ⋙ tensor Q ≅
      TensorAlgebra.pairs K₁ K₂ G :=
  NatIso.ofComponents
    (fun x => Functor.Monoidal.μIso G (K₁.obj x.1, 𝟙_ (Reversed D))
      (𝟙_ C, (Reversed.lift K₂).obj x.2) ≪≫
        G.mapIso (Iso.prod (ρ_ (K₁.obj x.1)) (λ_ ((Reversed.lift K₂).obj x.2))))
    (fun {x y} f => by
      change (G.map (Prod.mkHom (K₁.map f.1) (𝟙 (𝟙_ (Reversed D)))) ⊗ₘ
          G.map (Prod.mkHom (𝟙 (𝟙_ C)) ((Reversed.lift K₂).map f.2))) ≫
            μ G (K₁.obj y.1, 𝟙_ (Reversed D)) (𝟙_ C, (Reversed.lift K₂).obj y.2) ≫
              G.map (Prod.mkHom (ρ_ (K₁.obj y.1)).hom (λ_ ((Reversed.lift K₂).obj y.2)).hom) =
        (μ G (K₁.obj x.1, 𝟙_ (Reversed D)) (𝟙_ C, (Reversed.lift K₂).obj x.2) ≫
          G.map (Prod.mkHom (ρ_ (K₁.obj x.1)).hom (λ_ ((Reversed.lift K₂).obj x.2)).hom)) ≫
            G.map (Prod.mkHom (K₁.map f.1) ((Reversed.lift K₂).map f.2))
      rw [Functor.LaxMonoidal.μ_natural_assoc, Category.assoc, ← G.map_comp, ← G.map_comp]
      congr 2
      exact Prod.ext (by simp) (by simp))

/-- The comparison is monoidal when the functor respects the braidings. -/
theorem isMonoidal_factorIso (hG : ∀ X Y : C × Reversed D,
    μ G X Y ≫ G.map (X := X ⊗ Y) (Y := Y ⊗ X) ((β_ X.1 Y.1).hom, (β_ X.2 Y.2).hom) =
      (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X) :
    NatTrans.IsMonoidal (factorIso K₁ K₂ G).hom := by
  let : BraidedCategory (C × Reversed D) := prodBraiding
  let : G.LaxBraided := { braided := hG }
  refine ⟨?_, fun x y => ?_⟩
  · have hS : ε (K₁ ⋙ GluingData.leftImage G) =
        ε G ≫ G.map (Prod.mkHom (ε K₁) (𝟙 (𝟙_ (Reversed D)))) := by
      rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Category.assoc]
      exact congrArg (ε G ≫ ·) ((G.map_comp _ _).symm.trans
        (congrArg G.map (Prod.ext (Category.id_comp _) (Category.id_comp _))))
    have hT : ε (K₂ ⋙ GluingData.rightImage G) =
        ε G ≫ G.map (Prod.mkHom (𝟙 (𝟙_ C)) (ε (Reversed.lift K₂))) := by
      rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Category.assoc]
      refine congrArg (ε G ≫ ·) ((G.map_comp _ _).symm.trans (congrArg G.map (Prod.ext ?_ ?_)))
      · exact (Category.comp_id _).trans (Category.comp_id _)
      · exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Category.id_comp _)
    refine (Category.assoc _ _ _).trans ?_
    change (λ_ (𝟙_ Q)).inv ≫ (ε (K₁ ⋙ GluingData.leftImage G) ⊗ₘ
      ε (K₂ ⋙ GluingData.rightImage G)) ≫ _ = _
    rw [hS, hT]
    refine tensorHom_ε_comp_μ G (Prod.ext ?_ ?_)
    · change (λ_ (𝟙_ C)).inv ≫ (ε K₁ ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (K₁.obj (𝟙_ B))).hom = ε K₁
      rw [tensorHom_id, rightUnitor_naturality, ← unitors_equal]
      simp
    · change (λ_ (𝟙_ (Reversed D))).inv ≫ (𝟙 (𝟙_ (Reversed D)) ⊗ₘ ε (Reversed.lift K₂)) ≫
        (λ_ ((Reversed.lift K₂).obj (𝟙_ B))).hom = ε (Reversed.lift K₂)
      simp
  · have hS : μ (K₁ ⋙ GluingData.leftImage G) x.1 y.1 =
        μ G (K₁.obj x.1, 𝟙_ (Reversed D)) (K₁.obj y.1, 𝟙_ (Reversed D)) ≫
          G.map (Prod.mkHom (μ K₁ x.1 y.1) (λ_ (𝟙_ (Reversed D))).hom) := by
      rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc]
      exact congrArg (μ G _ _ ≫ ·) ((G.map_comp _ _).symm.trans
        (congrArg G.map (Prod.ext (Category.id_comp _) (Category.comp_id _))))
    have hT : μ (K₂ ⋙ GluingData.rightImage G) x.2 y.2 =
        μ G (𝟙_ C, (Reversed.lift K₂).obj x.2) (𝟙_ C, (Reversed.lift K₂).obj y.2) ≫
          G.map (Prod.mkHom (λ_ (𝟙_ C)).hom (μ (Reversed.lift K₂) x.2 y.2)) := by
      rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc]
      refine congrArg (μ G _ _ ≫ ·) ((G.map_comp _ _).symm.trans (congrArg G.map (Prod.ext ?_ ?_)))
      · exact (Category.comp_id _).trans (Category.comp_id _)
      · exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Category.id_comp _)
    refine (Category.assoc _ _ _).trans ?_
    change tensorμ _ _ _ _ ≫ (μ (K₁ ⋙ GluingData.leftImage G) x.1 y.1 ⊗ₘ
      μ (K₂ ⋙ GluingData.rightImage G) x.2 y.2) ≫ _ = _
    rw [hS, hT]
    refine tensorμ_comp_tensorHom_μ G (Prod.ext ?_ ?_)
    · change tensorμ (K₁.obj x.1) (𝟙_ C) (K₁.obj y.1) (𝟙_ C) ≫ (μ K₁ x.1 y.1 ⊗ₘ (λ_ (𝟙_ C)).hom) ≫
        (ρ_ (K₁.obj (x.1 ⊗ y.1))).hom =
          ((ρ_ (K₁.obj x.1)).hom ⊗ₘ (ρ_ (K₁.obj y.1)).hom) ≫ μ K₁ x.1 y.1
      rw [rightUnitor_monoidal, tensorHom_def']
      simp
    · change tensorμ (𝟙_ (Reversed D)) ((Reversed.lift K₂).obj x.2) (𝟙_ (Reversed D))
        ((Reversed.lift K₂).obj y.2) ≫ ((λ_ (𝟙_ (Reversed D))).hom ⊗ₘ
          μ (Reversed.lift K₂) x.2 y.2) ≫ (λ_ ((Reversed.lift K₂).obj (x.2 ⊗ y.2))).hom =
            ((λ_ ((Reversed.lift K₂).obj x.2)).hom ⊗ₘ (λ_ ((Reversed.lift K₂).obj y.2)).hom) ≫
              μ (Reversed.lift K₂) x.2 y.2
      rw [leftUnitor_monoidal, tensorHom_def]
      simp

end Pairs

section Congr

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {Q : Type u'} [Category.{v'} Q] [MonoidalCategory Q] {L : Q} [MonObj L]

/-- The pairing algebra depends on the monoidal functor up to isomorphism. -/
theorem isPairingAlgebra_of_iso {F F' : B × B ⥤ Q} [F.Monoidal] [F'.Monoidal] (i : F ≅ F')
    [NatTrans.IsMonoidal i.hom] (h : IsPairingAlgebra F L) : IsPairingAlgebra F' L := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  refine ⟨fun x y => (φ x y).trans (i.app (x, y)).homFromEquiv, fun {x x' y y'} a b f => ?_, ?_,
    fun {x x' y y'} f g => ?_, fun u v h => h4 u v fun x y f => ?_⟩
  · change i.inv.app (x, y) ≫ φ x y ((a ⊗ₘ b) ≫ f) = _ ≫ i.inv.app (x', y') ≫ φ x' y' f
    rw [h1, i.inv.naturality_assoc]
  · change ε F' ≫ i.inv.app (𝟙_ (B × B)) ≫ φ _ _ _ = _
    rw [← h2, NatTrans.IsMonoidal.unit_assoc]
  · change μ F' (x, y) (x', y') ≫ i.inv.app ((x, y) ⊗ (x', y')) ≫ φ _ _ _ =
      ((i.inv.app (x, y) ≫ φ x y f) ⊗ₘ (i.inv.app (x', y') ≫ φ x' y' g)) ≫ _
    rw [NatTrans.IsMonoidal.tensor_assoc, h3, tensorHom_comp_tensorHom_assoc]
  · have := h x y f
    change (i.inv.app (x, y) ≫ φ x y f) ≫ u = (i.inv.app (x, y) ≫ φ x y f) ≫ v at this
    rwa [Category.assoc, Category.assoc, cancel_epi] at this

end Congr

end Published3.Links.GluingAlgebra
