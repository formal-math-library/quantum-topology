import Canon.Other.Proofs.Lemmas.Category.Center.Factorizable

/-!
# Every object of the centre of a non-degenerate braided fusion category comes from pairs

When the Müger centre is trivial, in characteristic zero, the morphisms of the centre into
`pairingObj` are the morphisms of the category to the unit, so every object of the centre is a
direct summand of a sum of products of the two images of the category.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Functor.LaxMonoidal

namespace Canon.DrinfeldCenter

universe w u

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {C : Type u} [Category.{w} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- Maps to `U ⊗ Z` that agree after a natural family moved past an object give, transposed,
maps to `Z` whose difference the family kills past that object. -/
theorem transpose_whiskerRight_comp_eq_zero {Z W U U' : C} [ExactPairing U U']
    (θ : tensorLeft Z ⟶ 𝟭 C) (a b : W ⟶ U ⊗ Z) {x : C}
    (hd : a ▷ x ≫ (α_ U Z x).hom ≫ U ◁ θ.app x = b ▷ x ≫ (α_ U Z x).hom ≫ U ◁ θ.app x) :
    (tensorLeftHomEquiv W U U' Z).symm (a - b) ▷ x ≫ θ.app x = 0 := by
  generalize hη : θ.app x = η at hd ⊢
  let η' : Z ⊗ x ⟶ x := η
  change (tensorLeftHomEquiv W U U' Z).symm (a - b) ▷ x ≫ η' = 0
  change a ▷ x ≫ (α_ U Z x).hom ≫ U ◁ η' = b ▷ x ≫ (α_ U Z x).hom ≫ U ◁ η' at hd
  have hs : (a - b) ▷ x = a ▷ x - b ▷ x := (tensorRight x).map_sub
  have hd' : (a - b) ▷ x ≫ (α_ U Z x).hom ≫ U ◁ η' = 0 := by
    rw [hs, Preadditive.sub_comp, hd, sub_self]
  generalize a - b = d at hd' ⊢
  calc
    _ = 𝟙 _ ⊗≫ U' ◁ d ▷ x ⊗≫ (ε_ U U' ▷ (Z ⊗ x) ≫ 𝟙_ C ◁ η') ⊗≫ 𝟙 _ := by
      simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
      monoidal
    _ = 𝟙 _ ⊗≫ U' ◁ (d ▷ x ≫ (α_ U Z x).hom ≫ U ◁ η') ⊗≫ ε_ U U' ▷ x ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 0 := by simp [monoidalComp, hd']

end

variable (k : Type w) [Field k] {C : Type u} [Category.{w} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Finite (SimpleClass C)] [IsAlgClosed k] [CharZero k]
  [IsFusionCategory k C] (hC : HasTrivialMuegerCentre C)
include k hC

/-- A morphism of the centre into `pairingObj` is exactly a morphism of the category from the
underlying object to the unit. -/
theorem existsUnique_comp_pairingCounit (Z : DrinfeldCenter C) (φ : Z.1 ⟶ 𝟙_ C) :
    ∃! g : Z ⟶ pairingObj C, g.f ≫ pairingCounit C = φ := by
  let I : DrinfeldCenter C := pairingObj C
  let θ : tensorLeft I.1 ⟶ 𝟭 C := crossing I (pairingCounit C)
  have hθ : ∀ (g : Z ⟶ I), g.f ≫ pairingCounit C = φ →
      ∀ x, g.f ▷ x ≫ θ.app x = (crossing Z φ).app x := by
    intro g hg x
    rw [← hg]
    simp only [θ, crossing_app]
    rw [reassoc_of% (g.comm x), MonoidalCategory.whiskerLeft_comp, Category.assoc]
  obtain ⟨f, hf⟩ := (bijective_crossing_pairingCounit k hC
    (fun _ i _ => isSplitMono_of_charZero k i) Z.1).2 (crossing Z φ)
  have hf' : ∀ x, f ▷ x ≫ θ.app x = (crossing Z φ).app x := fun x =>
    congrArg (fun u : tensorLeft Z.1 ⟶ 𝟭 C => u.app x) hf
  have hcomm : ∀ U, f ▷ U ≫ (I.2.β U).hom = (Z.2.β U).hom ≫ U ◁ f := fun U => by
    rw [← sub_eq_zero]
    refine (tensorLeftHomEquiv (Z.1 ⊗ U) U (Uᘁ : C) I.1).symm.injective ?_
    refine (eq_zero_of_crossing_pairingCounit k hC (fun _ i _ => isSplitMono_of_charZero k i) _
      fun x =>
      transpose_whiskerRight_comp_eq_zero θ _ _ ?_).trans (by simp [tensorLeftHomEquiv, I])
    have h := hf' (U ⊗ x)
    rw [crossing_app_tensor Z φ,
      show θ.app (U ⊗ x) = _ from crossing_app_tensor I (pairingCounit C) U x,
      ← hf' x, MonoidalCategory.whiskerLeft_comp] at h
    calc
      _ = (α_ _ _ _).hom ≫ f ▷ (U ⊗ x) ≫ (α_ _ _ _).inv ≫ (I.2.β U).hom ▷ x ≫
          (α_ _ _ _).hom ≫ U ◁ θ.app x := by simp
      _ = _ := by rw [h]; simp
  have h1 : f ≫ pairingCounit C = φ := by
    have h := hf' (𝟙_ C)
    rw [crossing_app_unit Z φ,
      show θ.app (𝟙_ C) = _ from crossing_app_unit I (pairingCounit C)] at h
    rw [← cancel_epi (ρ_ Z.1).hom, ← h, rightUnitor_naturality_assoc]
  refine ⟨⟨f, hcomm⟩, h1, fun g hg => hom_ext ?_⟩
  exact (bijective_crossing_pairingCounit k hC (fun _ i _ => isSplitMono_of_charZero k i) Z.1).1
    (NatTrans.ext (funext fun x => (hθ g hg x).trans (hf' x).symm))

/-- Every object of the centre is a direct summand of a sum of products of an object crossed by
the braiding with a simple object crossed by the inverse braiding. -/
theorem nonempty_retract_sum_pairs (Z : DrinfeldCenter C) :
    Nonempty (Retract Z (⨁ fun s : SimpleClass C =>
      (ofBraided C).obj (Z.1 ⊗ (s.repᘁ : C)) ⊗ (ofBraidedInv C).obj s.rep)) := by
  let := Fintype.ofFinite (SimpleClass C)
  let := mapExactPairing (ofBraided C) Z.1 (Z.1ᘁ : C)
  let x : DrinfeldCenter C := (ofBraided C).obj Z.1
  let xd : DrinfeldCenter C := (ofBraided C).obj (Z.1ᘁ : C)
  have hη : (η_ x xd).f = η_ Z.1 (Z.1ᘁ : C) := by
    change 𝟙 _ ≫ η_ Z.1 (Z.1ᘁ : C) ≫ 𝟙 _ = _
    simp
  obtain ⟨g, hg, -⟩ := existsUnique_comp_pairingCounit k hC (xd ⊗ Z) (ε_ Z.1 (Z.1ᘁ : C))
  let u : Z ⟶ x ⊗ pairingObj C := (λ_ Z).inv ≫ η_ x xd ▷ Z ≫ (α_ x xd Z).hom ≫ x ◁ g
  have hu : u.f ≫ Z.1 ◁ pairingCounit C ≫ (ρ_ Z.1).hom = 𝟙 Z.1 := by
    have h : u.f = (λ_ Z.1).inv ≫ η_ Z.1 (Z.1ᘁ : C) ▷ Z.1 ≫ (α_ Z.1 (Z.1ᘁ : C) Z.1).hom ≫
        Z.1 ◁ g.f := by
      rw [← hη]
      simp [u, x, xd]
    have gen : ∀ {P : C} (g : (Z.1ᘁ : C) ⊗ Z.1 ⟶ P) (c : P ⟶ 𝟙_ C),
        g ≫ c = ε_ Z.1 (Z.1ᘁ : C) →
        ((λ_ Z.1).inv ≫ η_ Z.1 (Z.1ᘁ : C) ▷ Z.1 ≫ (α_ _ _ _).hom ≫ Z.1 ◁ g) ≫
          Z.1 ◁ c ≫ (ρ_ Z.1).hom = 𝟙 Z.1 := fun g c hg => by
      simp only [Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hg,
        ExactPairing.evaluation_coevaluation_assoc]
      simp
    exact (congrArg (· ≫ _) h).trans (gen g.f (pairingCounit C) hg)
  obtain ⟨r, hr⟩ := exists_retraction k u (Z.1 ◁ pairingCounit C ≫ (ρ_ Z.1).hom) hu
  let F := fun s : SimpleClass C =>
    (ofBraided C).obj (Z.1 ⊗ (s.repᘁ : C)) ⊗ (ofBraidedInv C).obj s.rep
  let e : ∀ s, x ⊗ pairingSummand C s ≅ F s := fun s =>
    (α_ _ _ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.μIso (ofBraided C) Z.1 (s.repᘁ : C)) _
  let i : x ⊗ pairingObj C ⟶ ⨁ F :=
    biproduct.lift fun s => x ◁ biproduct.π (pairingSummand C) s ≫ (e s).hom
  let p : ⨁ F ⟶ x ⊗ pairingObj C :=
    biproduct.desc fun s => (e s).inv ≫ x ◁ biproduct.ι (pairingSummand C) s
  have hip : i ≫ p = 𝟙 (x ⊗ pairingObj C) := by
    have h : ∑ s, biproduct.π F s ≫ biproduct.ι F s = 𝟙 (⨁ F) :=
      IsBilimit.total (biproduct.isBilimit F)
    have h1 : i ≫ p = ∑ s, (i ≫ biproduct.π F s) ≫ biproduct.ι F s ≫ p := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc (biproduct.π F _), ← Preadditive.sum_comp, h, Category.id_comp]
    refine h1.trans ((Finset.sum_congr rfl fun s _ => ?_).trans
      ((whiskerLeft_sum x _ fun s =>
        biproduct.π (pairingSummand C) s ≫ biproduct.ι (pairingSummand C) s).symm.trans
          ((congrArg (x ◁ ·) (IsBilimit.total (biproduct.isBilimit (pairingSummand C)))).trans
            (MonoidalCategory.whiskerLeft_id _ _))))
    simp [i, p]
    rfl
  exact ⟨⟨u ≫ i, p ≫ r, by rw [Category.assoc, ← Category.assoc i, hip, Category.id_comp, hr]⟩⟩

end Canon.DrinfeldCenter
