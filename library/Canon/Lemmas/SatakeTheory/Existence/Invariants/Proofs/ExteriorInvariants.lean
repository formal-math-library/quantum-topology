import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts

/-!
# Pushforward from products with a stack with few global sections

Let `W` be a perfect stack.  If its structure sheaf has the ground field as complex of global
sections, then pullback from a prestack `D` to `W × D` is fully faithful.  If a sheaf on `W` has no
global sections, then there are no maps from sheaves pulled back from `D` to its exterior products
with sheaves on `D`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `SatakeTheory.fullyFaithful_pullback_prodSnd`: pullback from a factor.
* `SatakeTheory.subsingleton_hom_exterior`: maps to exterior products.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityFoundations LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {W : Prestack k}
  {R₀ : ColoursQCoh hq W ⥤ ColoursQCoh hq (point k)}
  (adj₀ : pullbackColourMap hq (toPoint W) ⊣ R₀)

/-- The inclusion of the only summand of a coproduct is invertible. -/
theorem isIso_of_isColimit_cofan {C : Type*} [Category* C] {X Y : C} {m : X ⟶ Y} {J : Type*}
    [Unique J] (h : IsColimit (Cofan.mk Y fun _ : J => m)) : IsIso m := by
  let c := Cofan.isColimitMkOfUnique (Iso.refl X) J
  have e : (c.coconePointUniqueUpToIso h).hom = m := by
    have := c.comp_coconePointUniqueUpToIso_hom h ⟨default⟩
    exact (Category.id_comp _).symm.trans this
  rw [← e]
  infer_instance

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours

/-- Pullback to the product with a perfect stack has a right adjoint. -/
theorem isLeftAdjoint_pullback_prodSnd (hW : IsPerfectArtinStack W) (D : Prestack k) :
    (pullbackColourMap hq (prod.snd W D)).IsLeftAdjoint := by
  obtain ⟨_, adj, -⟩ := Tori.exists_projectionFormula_prodSnd (hq := hq) hW D
  exact isLeftAdjoint_colourFunctor (C := qcohMonoidal hq D) (D := qcohMonoidal hq (prod W D))
    (isSymMonFunctor_pullback hq (prod.snd W D)) adj

include adj₀

/-- **Pullback to the product with a perfect stack whose functions are the ground field** is fully
faithful. -/
theorem fullyFaithful_pullback_prodSnd (hW : IsPerfectArtinStack W)
    (h : IsIso (adj₀.unit.app (𝟙_ _))) (D : Prestack k) :
    (pullbackColourMap hq (prod.snd W D)).Full ∧
      (pullbackColourMap hq (prod.snd W D)).Faithful := by
  have := isLeftAdjoint_pullback_prodSnd (hq := hq) hW D
  let adj := Adjunction.ofIsLeftAdjoint (pullbackColourMap hq (prod.snd W D))
  let P := pullbackColourMap hq (toPoint W)
  have h₀ : IsIso (adj₀.homEquiv _ _ (η P ≫ 𝟙 _)) := by
    rw [Category.comp_id, adj₀.homEquiv_unit]
    infer_instance
  have key := fun N => Tori.nonempty_isColimit_exteriorSections hW adj₀ adj (A := PUnit)
    (v := fun _ => 𝟙 _) ⟨Cofan.isColimitMkOfUnique (asIso _) PUnit⟩ N
  have : ∀ N, IsIso (adj.unit.app N) := fun N => by
    obtain ⟨hN⟩ := key N
    have := isIso_of_isColimit_cofan hN
    rw [adj.homEquiv_unit] at this
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (adj.unit.app N) _ inferInstance this
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  exact ⟨adj.fullyFaithfulLOfIsIsoUnit.full, adj.fullyFaithfulLOfIsIsoUnit.faithful⟩

/-- **Maps to the exterior product with a sheaf without global sections** from sheaves pulled back
from the other factor vanish. -/
theorem subsingleton_hom_exterior (hW : IsPerfectArtinStack W) {F : ColoursQCoh hq W}
    (hF : IsZero (R₀.obj F)) {D : Prestack k} (N N' : ColoursQCoh hq D) :
    Subsingleton ((pullbackColourMap hq (prod.snd W D)).obj N' ⟶
      (pullbackColourMap hq (prod.snd W D)).obj N ⊗
        (pullbackColourMap hq (prod.fst W D)).obj F) := by
  have := isLeftAdjoint_pullback_prodSnd (hq := hq) hW D
  let adj := Adjunction.ofIsLeftAdjoint (pullbackColourMap hq (prod.snd W D))
  obtain ⟨h⟩ := Tori.nonempty_isColimit_exteriorSections hW adj₀ adj (A := PEmpty) (F := F)
    (v := fun a => a.elim) ⟨Cofan.IsColimit.mk _ (fun s => hF.to_ _) (fun _ a => a.elim)
      fun _ _ _ => hF.eq_of_src _ _⟩ N
  have := (IsZero.iff_id_eq_zero _).2 (h.hom_ext (f := 𝟙 _) (f' := 0) fun a => a.as.elim)
  exact ⟨fun f g => (adj.homEquiv _ _).injective (this.eq_of_tgt _ _)⟩

end SatakeTheory

end
