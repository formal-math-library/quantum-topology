import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra
import Canon.Lemmas.ModularExtension.Mext.EquivalenceCenter
import Canon.Lemmas.ModularExtension.Mext.ProductSide
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.FreeMod.Central
import Canon.Lemmas.TensorCat.FreeMod.UnitaryCenter

/-!
# Equivalent extensions from a boson of the centralizer of the central functor

Let `ι : B ⥤ N` and `ι' : B ⥤ N'` be minimal extensions of a braided fusion category `B`
whose transparent simple objects are the unit object and an object `ψ` of order two.  Let
`T : N × N' ⥤ P` exhibit `P` as a Deligne product, braided for the reverse braiding of `N` and
the braiding of `N'`, and let `L` be a commutative algebra of `P` such that the free module
functor is full and faithful on the objects `T (x, 𝟙)` and on the objects `T (𝟙, y)`, and such
that the free modules on `T (ι b, 𝟙)` and `T (𝟙, ι' b)` are isomorphic, naturally and
monoidally in `b` (the canonical algebra of `B` has these properties).  In the Drinfeld centre
of the category of retracts of free `L`-modules, let `K'` be the centralizer of the image of
the central functor.  If `K'` contains an object over the free module on `T (ι ψ, 𝟙)` and a
boson, an object `e` with `e ⊗ e ≅ 𝟙` and trivial braiding with itself, whose double braiding
with that object is `-1`, then `ι` and `ι'` are equivalent extensions of `B`.

## Main results

* `TensorCat.ProjMod.forget_map_μ_central`, `TensorCat.ProjMod.forget_map_ε_central`: the
  monoidal structure of the central functor lies over that of the free module functor.
* `TensorCat.isEquivalentExtension_of_boson_centralizer_central`: the equivalence of
  extensions, by `TensorCat.isEquivalentExtension_of_center_of_isFusion`.
-/

universe v v₁ u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal Idempotents

namespace TensorCat

namespace ProjMod

variable {P : Type u₄} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P] {L : P}
  [MonObj L] [IsCommMonObj L]

/-- The tensorator of the central functor lies over that of the free module functor. -/
theorem forget_map_μ_central (X Y : P) :
    (DrinfeldCenter.forget (ProjMod L)).map (μ (central L) X Y) = μ (free L) X Y := by
  apply Karoubi.Hom.ext
  change (𝟙 _ ≫ 𝟙 _) ≫ μ (FreeMod.free L) X Y = 𝟙 _ ≫ μ (FreeMod.free L) X Y
  rw [Category.id_comp]

/-- The unit morphism of the central functor lies over that of the free module functor. -/
theorem forget_map_ε_central :
    (DrinfeldCenter.forget (ProjMod L)).map (ε (central L)) = ε (free L) := by
  apply Karoubi.Hom.ext
  change (𝟙 _ ≫ 𝟙 _) ≫ ε (FreeMod.free L) = 𝟙 _ ≫ ε (FreeMod.free L)
  rw [Category.id_comp]

/-- The tensorator of a monoidal functor followed by the central functor lies over its
tensorator followed by the free module functor. -/
theorem μ_comp_central_comp_forget {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
    (H : M ⥤ P) [H.Monoidal] (x x' : M) :
    μ ((H ⋙ central L) ⋙ DrinfeldCenter.forget (ProjMod L)) x x' = μ (H ⋙ free L) x x' := by
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ,
    Functor.map_comp, forget_map_μ_central]
  exact Category.id_comp _

/-- The unit morphism of a monoidal functor followed by the central functor lies over its
unit morphism followed by the free module functor. -/
theorem ε_comp_central_comp_forget {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
    (H : M ⥤ P) [H.Monoidal] :
    ε ((H ⋙ central L) ⋙ DrinfeldCenter.forget (ProjMod L)) = ε (H ⋙ free L) := by
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε,
    Functor.map_comp, forget_map_ε_central]
  exact Category.id_comp _

end ProjMod

section Wiring

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {N' : Type u₃} [Category.{v} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N']
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]

/-- **Equivalent extensions from a boson of the centralizer of the central functor.**  Let
`ι : B ⥤ N` and `ι' : B ⥤ N'` be minimal extensions of a braided fusion category whose
transparent simple objects are the unit object and `ψ`, with `ψ ⊗ ψ ≅ 𝟙`.  Let `T` exhibit `P`
as the Deligne product of `N` with the reverse braiding and `N'`, and let `L` be a commutative
algebra of `P` such that `x ↦ free (T (x, 𝟙))` and `y ↦ free (T (𝟙, y))` are full and faithful
functors to the retracts of free `L`-modules and `b ↦ free (T (ι b, 𝟙))`,
`b ↦ free (T (𝟙, ι' b))` are isomorphic monoidal functors.  Let `G` and `e` be objects of the
Drinfeld centre of the retracts of free `L`-modules that centralize the image of the central
functor, `G` with underlying object isomorphic to `free (T (ι ψ, 𝟙))` and `e` with `e ⊗ e ≅ 𝟙`
and trivial braiding with itself, such that the double braiding of `G` and `e` is `-1`.  Then
`ι` and `ι'` are equivalent extensions of `B`. -/
theorem isEquivalentExtension_of_boson_centralizer_central (ι : B ⥤ N) [ι.Braided]
    (ι' : B ⥤ N') [ι'.Braided] (hι : IsMinimalExtension ι) (hι' : IsMinimalExtension ι')
    (T : RevBraided N × N' ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (hb : IsProdBraided T) {L : P} [MonObj L] [IsCommMonObj L]
    [(fstFunctor T ⋙ ProjMod.free L).Full] [(fstFunctor T ⋙ ProjMod.free L).Faithful]
    [(sndFunctor T ⋙ ProjMod.free L).Full] [(sndFunctor T ⋙ ProjMod.free L).Faithful]
    (κ : RevBraided.toRev ι ⋙ fstFunctor T ⋙ ProjMod.free L ≅
      ι' ⋙ sndFunctor T ⋙ ProjMod.free L) (hκ : NatTrans.IsMonoidal κ.hom)
    {ψ : B} (eψ : ψ ⊗ ψ ≅ 𝟙_ B)
    (hψ : ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ))
    (G : DrinfeldCenter (ProjMod L))
    (u : (DrinfeldCenter.forget (ProjMod L)).obj G ≅
      (ProjMod.free L).obj (T.obj (ι.obj ψ, 𝟙_ N')))
    (hG : centralizer (ProjMod.central L).essImage G)
    (e : DrinfeldCenter (ProjMod L)) (he : centralizer (ProjMod.central L).essImage e)
    (εe : e ⊗ e ≅ 𝟙_ (DrinfeldCenter (ProjMod L))) (hβ : (β_ e e).hom = 𝟙 (e ⊗ e))
    (hGe : (β_ G e).hom ≫ (β_ e G).hom = -𝟙 (G ⊗ e)) :
    IsEquivalentExtension ι ι' := by
  have := hι.isFusion
  have := hι'.isFusion
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  have := hT.additive_sndFunctor
  have := hT.linear_sndFunctor
  let A₁ : N ⥤ DrinfeldCenter (ProjMod L) :=
    RevBraided.toRev (𝟭 N) ⋙ fstFunctor T ⋙ ProjMod.central L
  let A₂ : N' ⥤ DrinfeldCenter (ProjMod L) := sndFunctor T ⋙ ProjMod.central L
  have hμA₁ : ∀ x x' : N, μ A₁ x x' = μ (fstFunctor T ⋙ ProjMod.central L) x x' :=
    fun x x' => by
      rw [Functor.LaxMonoidal.comp_μ]
      exact (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  have hεA₁ : ε A₁ = ε (fstFunctor T ⋙ ProjMod.central L) := by
    rw [Functor.LaxMonoidal.comp_ε]
    exact (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  have hA₁ : ∀ x x' : N,
      μ A₁ x x' ≫ A₁.map (β_ x' x).inv = (β_ (A₁.obj x) (A₁.obj x')).hom ≫ μ A₁ x' x := by
    intro x x'
    rw [hμA₁, hμA₁]
    exact Functor.LaxBraided.braided (F := fstFunctor T ⋙ ProjMod.central L) x x'
  have i1 : (A₁ ⋙ DrinfeldCenter.forget (ProjMod L)).Full :=
    inferInstanceAs (fstFunctor T ⋙ ProjMod.free L).Full
  have i2 : (A₁ ⋙ DrinfeldCenter.forget (ProjMod L)).Faithful :=
    inferInstanceAs (fstFunctor T ⋙ ProjMod.free L).Faithful
  have i3 : (A₁ ⋙ DrinfeldCenter.forget (ProjMod L)).Additive :=
    inferInstanceAs (fstFunctor T ⋙ ProjMod.free L).Additive
  have i4 : (A₁ ⋙ DrinfeldCenter.forget (ProjMod L)).Linear ℂ :=
    inferInstanceAs ((fstFunctor T ⋙ ProjMod.free L).Linear ℂ)
  have j1 : (A₂ ⋙ DrinfeldCenter.forget (ProjMod L)).Full :=
    inferInstanceAs (sndFunctor T ⋙ ProjMod.free L).Full
  have j2 : (A₂ ⋙ DrinfeldCenter.forget (ProjMod L)).Faithful :=
    inferInstanceAs (sndFunctor T ⋙ ProjMod.free L).Faithful
  have j3 : (A₂ ⋙ DrinfeldCenter.forget (ProjMod L)).Additive :=
    inferInstanceAs (sndFunctor T ⋙ ProjMod.free L).Additive
  have j4 : (A₂ ⋙ DrinfeldCenter.forget (ProjMod L)).Linear ℂ :=
    inferInstanceAs ((sndFunctor T ⋙ ProjMod.free L).Linear ℂ)
  have hκ' : NatTrans.IsMonoidal (F₁ := ι ⋙ A₁ ⋙ DrinfeldCenter.forget (ProjMod L))
      (F₂ := ι' ⋙ A₂ ⋙ DrinfeldCenter.forget (ProjMod L)) κ.hom := by
    have hμ₁ : ∀ a a' : B, μ (ι ⋙ A₁ ⋙ DrinfeldCenter.forget (ProjMod L)) a a' =
        μ (RevBraided.toRev ι ⋙ fstFunctor T ⋙ ProjMod.free L) a a' := fun a a' => by
      rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ (RevBraided.toRev ι),
        Functor.LaxMonoidal.comp_μ A₁, hμA₁]
      exact congrArg (· ≫ _) (ProjMod.μ_comp_central_comp_forget (fstFunctor T) _ _)
    have hε₁ : ε (ι ⋙ A₁ ⋙ DrinfeldCenter.forget (ProjMod L)) =
        ε (RevBraided.toRev ι ⋙ fstFunctor T ⋙ ProjMod.free L) := by
      rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε (RevBraided.toRev ι),
        Functor.LaxMonoidal.comp_ε A₁, hεA₁]
      exact congrArg (· ≫ _) (ProjMod.ε_comp_central_comp_forget (fstFunctor T))
    have hμ₂ : ∀ a a' : B, μ (ι' ⋙ A₂ ⋙ DrinfeldCenter.forget (ProjMod L)) a a' =
        μ (ι' ⋙ sndFunctor T ⋙ ProjMod.free L) a a' := fun a a' => by
      rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ ι']
      exact congrArg (· ≫ _) (ProjMod.μ_comp_central_comp_forget (sndFunctor T) _ _)
    have hε₂ : ε (ι' ⋙ A₂ ⋙ DrinfeldCenter.forget (ProjMod L)) =
        ε (ι' ⋙ sndFunctor T ⋙ ProjMod.free L) := by
      rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε ι']
      exact congrArg (· ≫ _) (ProjMod.ε_comp_central_comp_forget (sndFunctor T))
    exact
      { unit := by
          rw [hε₁, hε₂]
          exact hκ.unit
        tensor := fun a a' => by
          rw [hμ₁, hμ₂]
          exact hκ.tensor a a' }
  refine isEquivalentExtension_of_center_of_isFusion ι ι' A₁ hA₁ A₂
    (fun x y => Centralize.map (ProjMod.central L)
      (hb.centralize_obj_obj (centralize_unit_right (C := RevBraided N) x)
        (centralize_unit_left y)))
    e εe hβ (fun x => (he _ (Functor.obj_mem_essImage _ _)).symm)
    (fun y => (he _ (Functor.obj_mem_essImage _ _)).symm)
    (Functor.Monoidal.μIso ι ψ ψ ≪≫ ι.mapIso eψ ≪≫ (Functor.Monoidal.εIso ι).symm) G u
    (fun x => hG _ (Functor.obj_mem_essImage _ _)) (fun y => hG _ (Functor.obj_mem_essImage _ _))
    hGe (Functor.Monoidal.μIso ι' ψ ψ ≪≫ ι'.mapIso eψ ≪≫ (Functor.Monoidal.εIso ι').symm) G
    (u ≪≫ κ.app ψ) (fun x => hG _ (Functor.obj_mem_essImage _ _))
    (fun y => hG _ (Functor.obj_mem_essImage _ _)) hGe ?_ ?_ ?_ κ hκ'
  · intro S _ hS
    obtain ⟨b, ⟨i⟩⟩ := hι.essImage_of_centralize hψ hS
    exact ⟨ι'.obj b, ⟨(A₁ ⋙ DrinfeldCenter.forget (ProjMod L)).mapIso i.symm ≪≫ κ.app b⟩⟩
  · intro S _ hS
    obtain ⟨b, ⟨i⟩⟩ := hι'.essImage_of_centralize hψ hS
    exact ⟨ι.obj b,
      ⟨(A₂ ⋙ DrinfeldCenter.forget (ProjMod L)).mapIso i.symm ≪≫ (κ.app b).symm⟩⟩
  · intro M hM hM0
    obtain ⟨p, ⟨ret⟩⟩ := ProjMod.exists_retract_forget_central M
    obtain ⟨ri, rr, hret⟩ : ∃ (ri : M ⟶ (ProjMod.free L).obj p)
        (rr : (ProjMod.free L).obj p ⟶ M), ri ≫ rr = 𝟙 M := ⟨ret.i, ret.r, ret.retract⟩
    obtain ⟨n, X, Y, b, ⟨hbl⟩, ⟨i⟩⟩ := hT.exists_biproduct p
    obtain ⟨j, r, s, hrs⟩ := DegreeEquivalence.exists_retract_of_bicone (ProjMod.free L) hM hM0
      b hbl (ri ≫ (ProjMod.free L).map i.inv) ((ProjMod.free L).map i.hom ≫ rr) (by
        rw [Category.assoc, ← Functor.map_comp_assoc, i.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp, hret])
    obtain ⟨w⟩ := nonempty_obj_iso_tensor_obj_unit T (X j) (Y j)
    obtain ⟨wh, wi, hw⟩ : ∃ (wh : (ProjMod.free L).obj (T.obj (X j, Y j)) ⟶
        (DrinfeldCenter.forget (ProjMod L)).obj (A₁.obj (X j)) ⊗
          (DrinfeldCenter.forget (ProjMod L)).obj (A₂.obj (Y j)))
        (wi : (DrinfeldCenter.forget (ProjMod L)).obj (A₁.obj (X j)) ⊗
          (DrinfeldCenter.forget (ProjMod L)).obj (A₂.obj (Y j)) ⟶
            (ProjMod.free L).obj (T.obj (X j, Y j))), wh ≫ wi = 𝟙 _ :=
      ⟨((ProjMod.free L).mapIso w ≪≫ (Functor.Monoidal.μIso (ProjMod.free L) _ _).symm).hom,
        ((ProjMod.free L).mapIso w ≪≫ (Functor.Monoidal.μIso (ProjMod.free L) _ _).symm).inv,
        Iso.hom_inv_id _⟩
    exact ⟨X j, Y j, r ≫ wh, wi ≫ s, by rw [Category.assoc, reassoc_of% hw, hrs]⟩

end Wiring

end TensorCat
