import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators

/-!
# Commutators of maps of Hecke colours as sums

A map of the Hecke colours of two sheaves for one label acts first or second beside the colour of
another sheaf.  Where the map acts second it is the map of a product of Hecke colours, and this is
the sum of the map that acts first and of the commutator.

## Main results

* `SatakeTheory.MainEquivalence.hoSatakeHom_add`: maps of images are sums as their Hecke colours are.
* `SatakeTheory.MainEquivalence.IsCommutator.exists_add`: **the sum.**
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement LanglandsSpectral
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra additiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hG : HopfAlgebra.IsReductive k H}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S)} {n : ℕ}

/-- Maps of the images of sheaves are sums as those of their Hecke colours are. -/
theorem hoSatakeHom_add
    [Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
    {U C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n)))}
    {A A' : sheafColours (spreadPrestack X BG (Labels.{u} n))}
    (a : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).obj U ≅ A)
    (c : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).obj C ≅ A')
    (κ κ' : (hoSatake hG hS n).obj U ⟶ (hoSatake hG hS n).obj C) :
    hoSatakeHom hG hS hΦ a c (κ + κ') =
      hoSatakeHom hG hS hΦ a c κ + hoSatakeHom hG hS hΦ a c κ' := by
  simp [hoSatakeHom, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

variable {A A' : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
  {U C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
  {B B' : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} (n + 1))))}
  {a : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj U ≅ A}
  {c : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C ≅ A'}
  {κ : (hoSatake hG hS 0).obj U ⟶ (hoSatake hG hS 0).obj C}

/-- **Commutators give sums**: where `κ` acts second, its map is the sum of that where `κ` acts
first and of the commutator. -/
theorem IsCommutator.exists_add
    [Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} (n + 1)))]
    {V : sheafColours (spreadPrestack X BG (Labels.{u} n))} {d}
    (hd : IsCommutator hΦ V (areJointlySurjective_succ n) (hoSatakeHom hG hS hΦ a c κ) d)
    (b : (toSheafColours (spreadPrestack X BG (Labels.{u} (n + 1)))).obj B ≅ _)
    (b' : (toSheafColours (spreadPrestack X BG (Labels.{u} (n + 1)))).obj B' ≅ _) :
    ∃ (v : (heckeColours k H X n) _⦋0⦌) (D : heckeColours k H X 0 ⟶ heckeColours k H X (n + 1))
      (_ : IsColourProduct Fin.succ (fun _ => 0) (SSet.const v) (𝟙 _) D)
      (E : SheafPair (spreadReading X BG) A V) (E' : SheafPair (spreadReading X BG) A' V)
      (g : (hoSatake hG hS (n + 1)).obj B ⟶ (hoSatake hG hS (n + 1)).obj B')
      (p : (hoSatake hG hS (n + 1)).obj B ≅
        (StableHomotopy.map _ (isStableCategory_fibre_automorphicFamily hG _) D).obj _)
      (q : (StableHomotopy.map _ (isStableCategory_fibre_automorphicFamily hG _) D).obj _ ≅
        (hoSatake hG hS (n + 1)).obj B'),
      (E.image hΦ (areJointlySurjective_succ n) (Equiv.refl _)).IsMap
        (E'.image hΦ (areJointlySurjective_succ n) (Equiv.refl _)) (hoSatakeHom hG hS hΦ a c κ)
          (hoSatakeHom hG hS hΦ b b' g) ∧
      g + (hoSatakeHom hG hS hΦ b b').symm ((colourImage (spreadReading X BG) hΦ (n + 1)).map d) =
        p.hom ≫ (StableHomotopy.map _
          (isStableCategory_fibre_automorphicFamily hG _) D).map κ ≫ q.hom := by
  have hA := isCoCartesianFibration_automorphicFamily X hG
  have := hA.1
  have hQ := hasTuples_automorphicFamily hG hA
  let v : (heckeColours k H X n) _⦋0⦌ :=
    ⟨((mapHo S).obj (((spreadReading X BG).colour n).obj V)).as.as,
      mem_fibre_of_obj_eq ((colourImage (spreadReading X BG) hΦ n).obj V).2⟩
  obtain ⟨D, hD⟩ := exists_isColourProduct hG hA (fun j => (areJointlySurjective_succ n j).symm)
    (SSet.const v) (𝟙 (heckeColours k H X 0))
  obtain ⟨E, E', f₁, f₂, h₁, h₂, hd⟩ := hd
  obtain ⟨F, hF⟩ := hD.exists_joins_first hA.1 hQ (areJointlySurjective_succ n)
  let G := StableHomotopy.map (isStableCategory_fibre_automorphicFamily (X := X) hG _)
    (isStableCategory_fibre_automorphicFamily (X := X) hG _) D
  obtain ⟨p, q, h⟩ : ∃ (p : _ ≅ (hoToFiber X hG (n + 1)).obj (G.obj _))
      (q : (hoToFiber X hG (n + 1)).obj (G.obj _) ≅ _),
        f₁ = p.hom ≫ (hoToFiber X hG (n + 1)).map (G.map κ) ≫ q.hom :=
    h₁.exists_eq_comp hQ (hF κ) (heckeImageIso hG hS hΦ a) (heckeImageIso hG hS hΦ c)
      ((Iso.eq_inv_comp _).1 (Iso.homCongr_apply _ _ _)).symm
  refine ⟨v, D, hD, E, E', (hoSatakeHom hG hS hΦ b b').symm f₂,
    (hoToFiber X hG (n + 1)).preimageIso (heckeImageIso hG hS hΦ b ≪≫ p),
    (hoToFiber X hG (n + 1)).preimageIso (q ≪≫ (heckeImageIso hG hS hΦ b').symm),
    ((hoSatakeHom hG hS hΦ b b').apply_symm_apply f₂).symm ▸ h₂,
    (hoSatakeHom hG hS hΦ b b').injective ?_⟩
  rw [hoSatakeHom_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hd, add_sub_cancel, h]
  simp [hoSatakeHom, G]

end SatakeTheory.MainEquivalence

end
