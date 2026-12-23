import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PointColours

/-!
# Colours from two stacks of local systems

A family `σ` over `T` of local systems with values in `BP` gives families `q` with values in `BG` and
`s` with values in `BL`.  The colours of products of sheaves from `BG` and `BL` are built from inverse
images of compact colours on the two stacks of local systems.

## Main results

* `SatakeTheory.MainEquivalence.IsColour.prop_of_localSystems`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

section Colours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {T BP BG BL : Prestack k} {σ : prod T (schemeDeRham X) ⟶ BP}

/-- The class of a colour on a family of local systems. -/
theorem IsColour.sheafClass_eq {ι : Type u} [Fintype ι] {p : BP ⟶ BG} {q : T ⟶ localSystems X BG}
    (hq : prod.map q (𝟙 _) ≫ Tori.universalMap X BG = σ ≫ p) {c : ι → SheafClasses BG}
    {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι))}
    {E : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (h : IsColour (Tori.universalMap X BG) c N E) {F : StableHomotopy (isStableCategory_qcoh T)}
    (hF : IsColour σ (fun i => pullbackClass p (c i)) N F) :
    sheafClass F.as.as = pullbackClass q (sheafClass E.as.as) := by
  obtain ⟨a, ha⟩ := isColour_comp_iff.2 hF
  obtain ⟨b, hb⟩ := hq ▸ h.pullback q
  exact (sheafClass_eq_iff.2 (nonempty_iso_of_isUniversalArrowTo (Iso.refl _) ha hb)).trans
    (pullbackClass_sheafClass q E.as.as).symm

variable {m : ℕ} {p : BP ⟶ BG} {r : BP ⟶ BL} {q : T ⟶ localSystems X BG} {s : T ⟶ localSystems X BL}
  (hq : prod.map q (𝟙 _) ≫ Tori.universalMap X BG = σ ≫ p)
  (hs : prod.map s (𝟙 _) ≫ Tori.universalMap X BL = σ ≫ r) {c : Labels.{u} m → SheafClasses BG}
  {χ : Labels.{u} m → SheafClasses BL}

include hq hs

/-- A localizing subcategory contains the colours of products if it contains the products of inverse
images of compact colours on two stacks of local systems. -/
theorem IsColour.prop_of_localSystems {N : StableHomotopy (isStableCategory_qcoh
      (tuplesDeRham X (Labels.{u} m)))} {E : StableHomotopy (isStableCategory_qcoh T)}
    (h : IsColour σ (fun i => pullbackClass p (c i) * pullbackClass r (χ i)) N E)
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) [𝒢.IsLocalizing.{u}]
    (h𝒢 : ∀ (N₁ : Labels.{u} m → StableHomotopy (isStableCategory_qcoh
        (tuplesDeRham X (Labels.{u} 0))))
      (E₁ : Labels.{u} m → (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
      (N₂ : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))) K,
      (∀ i, Triangulated.CompactThick.factorsFiniteSums.{u} _ (N₁ i)) →
      (∀ i, IsColour (Tori.universalMap X BG) (fun _ : Labels.{u} 0 => c i) (N₁ i)
        (hoObj (E₁ i))) →
      Triangulated.CompactThick.factorsFiniteSums.{u} _ N₂ →
      IsColour (Tori.universalMap X BL) χ N₂ K →
      ∀ M : StableHomotopy (isStableCategory_qcoh T), sheafClass M.as.as =
        pullbackClass s (sheafClass K.as.as) * pullbackClass q (∏ i, sheafClass (E₁ i)) → 𝒢 M) :
    𝒢 E := by
  refine IsColour.prop_of_points (v := fun i => pullbackClass p (c i))
    (w := fun i => pullbackClass r (χ i)) h 𝒢 fun N₁ E₁ N₂ E₂ hN₁ hE₁ hN₂ hE₂ => ?_
  choose F hF using fun i => exists_isColour (Tori.universalMap X BG) (fun _ => c i) (N₁ i)
  obtain ⟨K, hK⟩ := exists_isColour (Tori.universalMap X BL) χ N₂
  refine h𝒢 N₁ (fun i => (F i).as.as) N₂ K hN₁ hF hN₂ hK _ ?_
  refine (sheafClass_hoTensor _ E₂).trans (congrArg₂ (· * ·) (hK.sheafClass_eq hs hE₂) ?_)
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (hF i).sheafClass_eq hq (hE₁ i)

end Colours

end SatakeTheory.MainEquivalence

end
