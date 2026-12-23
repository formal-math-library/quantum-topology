/-
Khovanov homology of cables as a functor on the annular Bar-Natan category.
-/
import Canon.Lemmas.CategoryTheory.GradedModuleObject
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Annular
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Satellites
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.Homology

/-!
# Cabling in Khovanov homology

The homology of the satellites of a framed link is a functor of tuples of shifted tensor powers of
the essential circle, linear in each of them.  So it extends to tuples of objects of the annular
Bar-Natan category, which are formal sums of such powers, and in one way only.

## Main results

* `RefinedNotions.nonempty_iso_of_restriction`: functors of tuples of formal sums are determined by
  their restrictions.
* `RefinedNotions.exists_annularFunctor`: **the functor of a framed link** on the annular Bar-Natan
  category, with the homology of the directed cables as values.
-/

open CategoryTheory CategoryTheory.Limits FoamCat

noncomputable section

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

namespace RefinedNotions

variable {r : ℕ}

/-- **Functors of tuples of formal sums** that are additive in each entry are isomorphic if their
restrictions to tuples of objects are. -/
theorem nonempty_iso_of_restriction {C E : Type*} [Category C] [Preadditive C] [Category E]
    [Preadditive E] {G G' : (Fin r → Mat_ C) ⥤ E} (hG : AdditiveInEach G) (hG' : AdditiveInEach G')
    (e : (Functor.pi fun _ : Fin r => Mat_.embedding C) ⋙ G ≅
      (Functor.pi fun _ : Fin r => Mat_.embedding C) ⋙ G') : Nonempty (G ≅ G') := by
  obtain ⟨β, hβ⟩ := (hG.whiskerLeft_mat_bijective hG').2 e.hom
  obtain ⟨γ, hγ⟩ := (hG'.whiskerLeft_mat_bijective hG).2 e.inv
  refine ⟨⟨β, γ, (hG.whiskerLeft_mat_bijective hG).1 ?_,
    (hG'.whiskerLeft_mat_bijective hG').1 ?_⟩⟩
  · exact (Functor.whiskerLeft_comp _ β γ).trans
      ((congrArg₂ (· ≫ ·) hβ hγ).trans (e.hom_inv_id.trans (Functor.whiskerLeft_id' _).symm))
  · exact (Functor.whiskerLeft_comp _ γ β).trans
      ((congrArg₂ (· ≫ ·) hγ hβ).trans (e.inv_hom_id.trans (Functor.whiskerLeft_id' _).symm))

/-- A functor of tuples of objects of the annular Bar-Natan category is additive in each entry if it
is so in every bidegree. -/
theorem additiveInEach_of_eval {k : Type} [CommRing k] {Kh : (Fin r → AnnularBarNatan k) ⥤
      GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (h : ∀ i Y p, (Prod.sectR Y (AnnularBarNatan k) ⋙ colourInsert i ⋙ Kh ⋙
      GradedObject.eval p).Additive) :
    AdditiveInEach (C := AnnularBarNatan k) Kh :=
  additiveInEach_of_lines fun i Y => ⟨fun {_ _ f g} => funext fun p => (h i Y p).map_add (f := f)
    (g := g)⟩

/-- Homology is additive. -/
instance additive_tautologicalHomology (k : Type) [CommRing k] :
    (tautologicalHomology k).Additive :=
  ⟨funext fun _ => ((linearCoyoneda k (TangleHomotopyCategory k 0)).obj _).map_add⟩

/-- Homology is linear. -/
instance linear_tautologicalHomology (k : Type) [CommRing k] :
    (tautologicalHomology k).Linear k :=
  ⟨fun f c => funext fun _ => ((linearCoyoneda k (TangleHomotopyCategory k 0)).obj _).map_smul c f⟩

variable {k : Type} [Field k] [CharZero k] {T : FramedTangle r [] []} {ν : Option (ℤ → ℤ × ℤ)}

variable (k T ν) in
/-- **Cabling in Khovanov homology**: the homology of the satellites of a framed link is a functor
of tuples of objects of the annular Bar-Natan category, linear in each of them.  Restricted to
tuples of shifted powers of the essential circle, it is the homology of every satellite functor. -/
theorem exists_annularFunctor : ∃ Kh : (Fin r → AnnularBarNatan k) ⥤
      GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
    (∀ i Y p, (Prod.sectR Y (AnnularBarNatan k) ⋙ colourInsert i ⋙ Kh ⋙
        GradedObject.eval p).Additive ∧
      (Prod.sectR Y (AnnularBarNatan k) ⋙ colourInsert i ⋙ Kh ⋙ GradedObject.eval p).Linear k) ∧
    ∀ Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0, IsSatelliteFunctor T Φ ν →
      Nonempty ((Functor.pi fun _ => Mat_.embedding (ShiftedDottedTL k)) ⋙ Kh ≅
        Φ ⋙ tautologicalHomology k) := by
  have := GradedModuleObject.hasFiniteBiproducts (k := k) (I := ℤ × ℤ)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0,
      IsSatelliteFunctor T Φ ν := exists_isSatelliteFunctor_normalised k T ν
  obtain ⟨Kh, hKh, ⟨e⟩⟩ := linear_iff_exists_matExtension.1
    (LinearInEach.comp (Φ := Φ) hΦ.1 (tautologicalHomology k))
  refine ⟨Kh, fun i Y p => ⟨⟨fun {_ _ f g} => congrFun ((hKh i Y).1.map_add (f := f) (g := g)) p⟩,
    ⟨fun f c => congrFun ((hKh i Y).2.map_smul f c) p⟩⟩, fun Φ' hΦ' => ?_⟩
  · obtain ⟨α⟩ := hΦ.nonempty_iso_normalised (.refl T) hΦ'
    exact ⟨e ≪≫ Functor.isoWhiskerRight α _⟩

/-- **There is only one such functor** for each framed link up to framed isotopy. -/
theorem annularFunctor_unique {T' : FramedTangle r [] []} (hT : T.IsFramedIsotopic T')
    {Kh Kh' : (Fin r → AnnularBarNatan k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (h : ∀ i Y p, (Prod.sectR Y (AnnularBarNatan k) ⋙ colourInsert i ⋙ Kh ⋙
      GradedObject.eval p).Additive)
    (h' : ∀ i Y p, (Prod.sectR Y (AnnularBarNatan k) ⋙ colourInsert i ⋙ Kh' ⋙
      GradedObject.eval p).Additive)
    {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0}
    (hΦ : IsSatelliteFunctor T Φ ν) (hΦ' : IsSatelliteFunctor T' Φ' ν)
    (e : (Functor.pi fun _ => Mat_.embedding (ShiftedDottedTL k)) ⋙ Kh ≅
      Φ ⋙ tautologicalHomology k)
    (e' : (Functor.pi fun _ => Mat_.embedding (ShiftedDottedTL k)) ⋙ Kh' ≅
      Φ' ⋙ tautologicalHomology k) : Nonempty (Kh ≅ Kh') := by
  obtain ⟨α⟩ := hΦ.nonempty_iso_normalised hT hΦ'
  exact nonempty_iso_of_restriction (additiveInEach_of_eval h) (additiveInEach_of_eval h')
    (e ≪≫ Functor.isoWhiskerRight α _ ≪≫ e'.symm)

end RefinedNotions

end
