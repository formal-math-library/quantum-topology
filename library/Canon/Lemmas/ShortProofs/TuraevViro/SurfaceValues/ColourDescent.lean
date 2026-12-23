/-
A family of linear maps natural in the colours of circles is composition with one morphism.
-/
import Canon.Lemmas.Bicategory.ComparisonEquivalence
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Transport
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.DelignePseudomonoid.Extension
import Canon.TuraevViro.ExtendedTheory
import Canon.Lemmas.Bicategory.LiftComparison

/-!
# Descent along the colours of circles

For a homomorphism `Z` on the bordism bicategory and an equivalence `e` of the centre with the
category of the circle, the objects of the dualised colours of `n` circles generate the category
of their union under sums and summands, and the morphisms between two of them are combinations
of morphisms of colours.  A family of linear maps from the spaces at one object to those at
another which is natural in the colours is therefore composition with exactly one morphism: this
is how state sums become 2-cells.

## Main results

* `ShortProofs.TuraevViroExtended.generatesSummands_colourObject`,
  `ShortProofs.TuraevViroExtended.mem_span_colourHom`: generation by objects and morphisms of
  colours.
* `ShortProofs.TuraevViroExtended.existsUnique_comp_eq`: the descent along a generating family.
* `ShortProofs.TuraevViroExtended.existsUnique_colouring_comp_eq`: the descent along the colours.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open Supplements (circleProduct)
open scoped CategoryTheory.Prod

universe w v u v' u' t t'

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Descent

variable {E : Type u} [Category.{v} E] [Preadditive E] {J : Type t} {G : J → E}

/-- A family whose members include the members of a generating family up to isomorphism
generates. -/
theorem generatesSummands_of_iso (hG : GeneratesSummands G) {I : Type t'} {H : I → E}
    (h : ∀ j, ∃ i, Nonempty (G j ≅ H i)) : GeneratesSummands H := fun Z => by
  choose i hi using h
  obtain ⟨n, j, p, s, hps⟩ := hG Z
  exact ⟨n, fun l => i (j l), fun l => p l ≫ (hi (j l)).some.hom,
    fun l => (hi (j l)).some.inv ≫ s l, by simpa using hps⟩

/-- An essentially surjective additive functor carries a generating family to one. -/
theorem generatesSummands_map {E' : Type u'} [Category.{v'} E'] [Preadditive E'] (F : E ⥤ E')
    [F.Additive] [F.EssSurj] (hG : GeneratesSummands G) :
    GeneratesSummands fun j => F.obj (G j) := fun Z => by
  obtain ⟨n, j, p, s, hps⟩ := hG (F.objPreimage Z)
  refine ⟨n, j, fun l => (F.objObjPreimageIso Z).inv ≫ F.map (p l),
    fun l => F.map (s l) ≫ (F.objObjPreimageIso Z).hom, ?_⟩
  calc ∑ l, ((F.objObjPreimageIso Z).inv ≫ F.map (p l)) ≫
        F.map (s l) ≫ (F.objObjPreimageIso Z).hom
      = (F.objObjPreimageIso Z).inv ≫ F.map (∑ l, p l ≫ s l) ≫
          (F.objObjPreimageIso Z).hom := by
        simp [F.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 Z := by simp [hps]

/-- A family of additive maps from the morphisms into `a` to the morphisms into `b`, on a
generating family and natural for its morphisms, is composition with exactly one morphism. -/
theorem existsUnique_comp_eq (hG : GeneratesSummands G) {a b : E}
    (L : ∀ j, (G j ⟶ a) →+ (G j ⟶ b))
    (hL : ∀ (j j' : J) (φ : G j ⟶ G j') (x : G j' ⟶ a), L j (φ ≫ x) = φ ≫ L j' x) :
    ∃! t : a ⟶ b, ∀ j x, L j x = x ≫ t := by
  obtain ⟨n, j, p, s, hps⟩ := hG a
  refine ⟨∑ l, p l ≫ L (j l) (s l), fun i x => ?_, fun t ht => ?_⟩
  · calc L i x = L i (∑ l, (x ≫ p l) ≫ s l) := by
          simp only [Category.assoc, ← Preadditive.comp_sum, hps, Category.comp_id]
      _ = ∑ l, (x ≫ p l) ≫ L (j l) (s l) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun l _ => hL _ _ _ _
      _ = x ≫ ∑ l, p l ≫ L (j l) (s l) := by simp [Preadditive.comp_sum]
  · simp only [ht, ← Category.assoc, ← Preadditive.sum_comp, hps, Category.id_comp]

end Descent

section Colours

variable {k : Type w} [Field k] {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v', u'} k}
  {A : FinSemisimpleLinCat.{w, v', u'} k} {X : ℕ → FinSemisimpleLinCat.{w, v', u'} k}
  (u : V.monoidal.tensorUnit.unit ⟶ X 0) (t : ∀ n, V.monoidal.tensorObj A (X n) ⟶ X (n + 1))

/-- The objects of colours from a generating family generate, when the functors `u` and `t n`
are essentially surjective. -/
theorem generatesSummands_colourObject {J : Type t'} {y : J → A} (hy : GeneratesSummands y)
    (hu : u.functor.EssSurj) (ht : ∀ n, (t n).functor.EssSurj) :
    ∀ n, GeneratesSummands fun c : Fin n → J => colourObject u t n fun l => y (c l)
  | 0 => generatesSummands_of_iso (generatesSummands_map u.functor V.generates_unitObj)
      fun _ => ⟨Fin.elim0, ⟨Iso.refl _⟩⟩
  | n + 1 =>
    have := ht n
    generatesSummands_of_iso (generatesSummands_map (t n).functor
        (V.box.generates_pure_of hy (generatesSummands_colourObject hy hu ht n)))
      fun p => ⟨Fin.cons p.1 p.2, ⟨Iso.refl _⟩⟩

/-- The morphism `f ⊠ g` followed by a linear functor, linearly in `g`. -/
def mapPureHomRight {B C D : FinSemisimpleLinCat.{w, v', u'} k}
    (F : V.monoidal.tensorObj B C ⟶ D) {x x' : B} {y y' : C} (f : x ⟶ x') :
    (y ⟶ y') →ₗ[k] (F.functor.obj (V.box.pure x y) ⟶ F.functor.obj (V.box.pure x' y')) where
  toFun g := F.functor.map (V.box.pureHom f g)
  map_add' g g' := (congrArg F.functor.map (V.box.pureHom_add_right f g g')).trans
    F.functor.map_add
  map_smul' r g := by
    obtain ⟨e, he⟩ := (V.box.isDeligneProduct B C).exists_homEquiv x x' y y'
    refine (congrArg F.functor.map ?_).trans (F.functor.map_smul _ _)
    exact (he f (r • g)).symm.trans ((congrArg e (TensorProduct.tmul_smul r f g)).trans
      ((map_smul e r _).trans (congrArg (r • ·) (he f g))))

/-- Every morphism between objects of colours is a combination of morphisms of colours, when
the functors `u` and `t n` are full. -/
theorem mem_span_colourHom (hu : u.functor.Full) (ht : ∀ n, (t n).functor.Full) :
    ∀ n {x y : Fin n → A} (φ : colourObject u t n x ⟶ colourObject u t n y),
      φ ∈ Submodule.span k (Set.range fun g : ∀ l, x l ⟶ y l => colourHom u t n g)
  | 0, x, y, φ => by
    obtain ⟨ψ, rfl⟩ := u.functor.map_surjective φ
    obtain ⟨a, rfl⟩ := V.exists_eq_smul ψ
    rw [show u.functor.map (a • 𝟙 V.unitObj) = a • 𝟙 (u.functor.obj V.unitObj) from
      (u.functor.map_smul _ _).trans (congrArg (a • ·) (u.functor.map_id _))]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨fun l => l.elim0, rfl⟩)
  | n + 1, x, y, φ => by
    have := ht n
    obtain ⟨ψ, rfl⟩ := (t n).functor.map_surjective φ
    induction ψ using V.box.pure_induction with
    | zero =>
      rw [Functor.map_zero]
      exact zero_mem _
    | pure f g =>
      have hsub : Submodule.span k (Set.range fun g : ∀ l, x l.succ ⟶ y l.succ =>
          colourHom u t n g) ≤
          (Submodule.span k (Set.range fun g : ∀ l, x l ⟶ y l =>
            colourHom u t (n + 1) g)).comap (mapPureHomRight (t n) f) :=
        Submodule.span_le.2 fun _ ⟨g', hg'⟩ => hg' ▸
          Submodule.subset_span ⟨Fin.cases f g', rfl⟩
      exact hsub (mem_span_colourHom hu ht n g)
    | add φ ψ hφ hψ =>
      rw [Functor.map_add]
      exact add_mem hφ hψ

end Colours

section Circles

variable {k : Type w} [Field k] {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v', u'} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (e : C ≌ (V.imageObj Z TuraevViro.circleObj).carrier)

/-- The comparison with the unit is an equivalence of categories. -/
theorem isEquivalence_unitMap : (unitMap Z).functor.IsEquivalence :=
  BordismPresentation.Classification.isEquivalence_functor
    (g := unitMap Z) ⟨Z.ι.inv, ⟨Z.ι.unit⟩, ⟨Z.ι.counit⟩⟩

/-- The comparison with a tensor product is an equivalence of categories. -/
theorem isEquivalence_tensorMap (a b : (BordismBicat 1).carrier) :
    (tensorMap Z a b).functor.IsEquivalence :=
  BordismPresentation.Classification.isEquivalence_functor
    (g := tensorMap Z a b)
    (MonoidalHomomorphismData.isEquivalence_χApp (G := Z.toMonoidalHomomorphismData) a b)

/-- The images of the right duals generate the category of the circle. -/
theorem generatesSummands_dual :
    GeneratesSummands fun Y : C => e.functor.obj (Yᘁ) := fun W =>
  ⟨1, fun _ => (ᘁ(e.inverse.obj W) : C),
    fun _ => (e.counitIso.app W).inv ≫
      e.functor.map
        (rightDualIso (X := (ᘁ(e.inverse.obj W) : C)) inferInstance inferInstance).hom,
    fun _ => e.functor.map
        (rightDualIso (X := (ᘁ(e.inverse.obj W) : C)) inferInstance inferInstance).inv ≫
      (e.counitIso.app W).hom,
    by simp [← Functor.map_comp_assoc]⟩

/-- **Descent along the colours.**  A family of linear maps between the spaces at two objects of
the category of `n` circles, natural in the colours, is composition with exactly one morphism. -/
theorem existsUnique_colouring_comp_eq {n : ℕ} {a b : (V.imageObj Z (circles n)).carrier}
    (L : ∀ Y : Fin n → C,
      ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ a) →ₗ[k]
      ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ b))
    (hL : ∀ (Y Y' : Fin n → C) (g : ∀ j, Y j ⟶ Y' j)
      (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ a),
      L Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ x) =
        (circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ L Y x) :
    ∃! t : a ⟶ b, ∀ Y x, L Y x = x ≫ t := by
  have hu := isEquivalence_unitMap Z
  have ht : ∀ m, (tensorMap Z TuraevViro.circleObj (circles m)).functor.IsEquivalence :=
    fun m => isEquivalence_tensorMap Z _ _
  refine existsUnique_comp_eq (generatesSummands_colourObject (unitMap Z)
    (fun m => tensorMap Z TuraevViro.circleObj (circles m)) (generatesSummands_dual Z e)
    hu.essSurj (fun m => (ht m).essSurj) n) (fun Y => (L Y).toAddMonoidHom)
    fun Y Y' φ x => ?_
  have hφ := mem_span_colourHom (unitMap Z)
    (fun m => tensorMap Z TuraevViro.circleObj (circles m)) hu.full (fun m => (ht m).full) n φ
  change L Y (φ ≫ x) = φ ≫ L Y' x
  induction hφ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨h, rfl⟩ := hψ
    have hh : ∀ j, ∃ g : Y' j ⟶ Y j, e.functor.map (gᘁ) = h j := fun j => by
      obtain ⟨h', hh'⟩ := e.functor.map_surjective (h j)
      obtain ⟨g, hg⟩ := rightAdjointMate_surjective h'
      exact ⟨g, hg ▸ hh'⟩
    choose g hg using hh
    obtain rfl : (fun j => e.functor.map ((g j)ᘁ)) = h := funext hg
    exact hL Y' Y g x
  | zero => exact (congrArg (L Y) Limits.zero_comp).trans ((map_zero _).trans Limits.zero_comp.symm)
  | add φ ψ _ _ hφ hψ =>
    exact (congrArg (L Y) (Preadditive.add_comp _ _ _ φ ψ x)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hφ hψ).trans (Preadditive.add_comp _ _ _ φ ψ _).symm))
  | smul r φ _ hφ =>
    exact (congrArg (L Y) (Linear.smul_comp _ _ _ r φ x)).trans ((map_smul _ _ _).trans
      ((congrArg (r • ·) hφ).trans (Linear.smul_comp _ _ _ r φ _).symm))

end Circles

end ShortProofs.TuraevViroExtended

end
