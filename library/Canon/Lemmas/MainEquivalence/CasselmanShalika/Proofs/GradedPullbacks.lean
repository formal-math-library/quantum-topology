import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.GradedMaps
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedElements
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.BundlePairs

/-!
# Maps with a degree at several points

Maps between crystals on the affine Grassmannian with a degree, products of degrees and composites
can be pulled back to any of several points, and again to some of these.

## Main results

* `SatakeTheory.MainEquivalence.GradedMap.pullMul_pull`,
  `SatakeTheory.MainEquivalence.DegreeProduct.pullMul_pull`: pullbacks of pullbacks.
* `SatakeTheory.MainEquivalence.IsComposite.pull`: composites at three of several points.
* `SatakeTheory.MainEquivalence.DegreeProduct.pull_assoc`: associative products at four points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral HopfAlgebra
  SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n p : ℕ}

/-- The loop of two points. -/
theorem pairLoop_zero_one : pairLoop k H (0 : Fin 2) 1 = deRhamMap (lastPair k H) := by
  have h : (![0, 1] : Fin 2 → Fin 2) = id := funext fun i => by fin_cases i <;> rfl
  have h' : deRhamMap (framedRestrict k H (id : Fin 2 → Fin 2)) = 𝟙 _ := deRhamMap_id _
  rw [pairLoop, h, h', Category.id_comp]

/-- Loops of some of several points. -/
theorem deRhamMap_framedRestrict_comp_pairLoop (φ : Fin p → Fin n) (i j : Fin p) :
    deRhamMap (framedRestrict k H φ) ≫ pairLoop k H i j = pairLoop k H (φ i) (φ j) := by
  rw [pairLoop, ← Category.assoc, ← deRhamMap_comp']
  exact congrArg (fun φ => deRhamMap (framedRestrict k H φ) ≫ _)
    (funext fun l => by fin_cases l <;> rfl)

/-- One of some of several points. -/
theorem deRhamMap_framedRestrict_comp_point (φ : Fin p → Fin n) (i : Fin p) :
    deRhamMap (framedRestrict k H φ) ≫ deRhamMap (framedRestrict k H ![i]) =
      deRhamMap (framedRestrict k H ![φ i]) := by
  rw [← deRhamMap_comp']
  exact congrArg (fun φ => deRhamMap (framedRestrict k H φ)) (funext fun _ => by simp)

/-- The loops of several points are those of their bundles. -/
theorem deRhamMap_pointsToLoops_comp_bundlePair (i j : Fin n) :
    deRhamMap (pointsToLoops k H n) ≫ deRhamMap (bundlePair k H i j) = pairLoop k H i j := by
  rw [pairLoop, lastPair_eq_pointsToLoops]
  exact (deRhamMap_comp' _ _).symm.trans (deRhamMap_comp' _ _)

variable [CharZero k] {N N' N₁ N₂ N₃ N₁₂ N₂₃ : sheafColours (loopPrestack k H (Fin 2)).deRham}
  {A K K' : sheafColours (framedChains k H 1).deRham}

/-- A map with a degree at two of some of several points. -/
theorem GradedMap.pullMul_pull (x : GradedMap N A K) (φ : Fin p → Fin n) (i j : Fin p) :
    (PullbackComp.sheaves k).pullMul (deRhamMap_framedRestrict_comp_pairLoop φ i j)
      (deRhamMap_framedRestrict_comp_point φ j) (deRhamMap_framedRestrict_comp_point φ i)
        (x.pull i j) = x.pull (φ i) (φ j) :=
  (PullbackComp.sheaves k).pullMul_pullMul _ _ _ _ _ _ (by
    rw [← deRhamMap_comp']
    exact congrArg (fun φ => deRhamMap (framedRestrict k H φ))
      (funext fun i => by fin_cases i <;> rfl)) _ _ _ x

/-- A product of degrees at three of some of several points. -/
theorem DegreeProduct.pullMul_pull (m : DegreeProduct N₁ N₂ N) (φ : Fin p → Fin n)
    (i j l : Fin p) :
    (PullbackComp.sheaves k).pullMul (deRhamMap_framedRestrict_comp_pairLoop φ i j)
      (deRhamMap_framedRestrict_comp_pairLoop φ j l) (deRhamMap_framedRestrict_comp_pairLoop φ i l)
        (m.pull i j l) = m.pull (φ i) (φ j) (φ l) :=
  (PullbackComp.sheaves k).pullMul_pullMul _ _ _ _ _ _ (by
    rw [← Category.assoc, ← deRhamMap_comp']
    exact congrArg (fun φ => deRhamMap (framedRestrict k H φ) ≫ _)
      (funext fun i => by fin_cases i <;> rfl)) _ _ _ m

/-- A product of degrees at three of several bundles, and at points. -/
theorem DegreeProduct.pullMul_pointsToLoops (m : DegreeProduct N₁ N₂ N) (i j l : Fin n) :
    (PullbackComp.sheaves k).pullMul (deRhamMap_pointsToLoops_comp_bundlePair i j)
      (deRhamMap_pointsToLoops_comp_bundlePair j l) (deRhamMap_pointsToLoops_comp_bundlePair i l)
        ((PullbackComp.sheaves k).pullMul (deRhamMap_restrict_bundlePair ![i, j, l] 0 1 rfl rfl)
          (deRhamMap_restrict_bundlePair ![i, j, l] 1 2 rfl rfl)
          (deRhamMap_restrict_bundlePair ![i, j, l] 0 2 rfl rfl) m) = m.pull i j l :=
  (PullbackComp.sheaves k).pullMul_pullMul _ _ _ _ _ _
    ((deRhamMap_comp' _ _).symm.trans (deRhamMap_comp' _ _)) _ _ _ m

/-- **Composites at three of several points.** -/
theorem IsComposite.pull {m : DegreeProduct N₁ N₂ N} {x : GradedMap N₂ A K} {y : GradedMap N₁ K K'}
    {z : GradedMap N A K'} (h : IsComposite m x y z) (φ : Fin 3 → Fin n) :
    m.pull (φ 0) (φ 1) (φ 2) ▷ _ ≫ z.pull (φ 0) (φ 2) =
      (α_ _ _ _).hom ≫ _ ◁ x.pull (φ 1) (φ 2) ≫ y.pull (φ 0) (φ 1) := by
  have h := (PullbackComp.sheaves k).pullMul_assoc (deRhamMap_framedRestrict_comp_pairLoop φ 0 1)
    (deRhamMap_framedRestrict_comp_pairLoop φ 1 2) (deRhamMap_framedRestrict_comp_point φ 2)
    (deRhamMap_framedRestrict_comp_pairLoop φ 0 2) (deRhamMap_framedRestrict_comp_point φ 1)
    (deRhamMap_framedRestrict_comp_point φ 0) h
  rwa [DegreeProduct.pullMul_pull, GradedMap.pullMul_pull, GradedMap.pullMul_pull,
    GradedMap.pullMul_pull] at h

/-- **Associative products of degrees** at four points. -/
theorem DegreeProduct.pull_assoc {m₁ : DegreeProduct N₁ N₂ N₁₂} {m₂ : DegreeProduct N₁₂ N₃ N}
    {m₃ : DegreeProduct N₂ N₃ N₂₃} {m₄ : DegreeProduct N₁ N₂₃ N'} {θ : N ⟶ N'}
    (h : (PullbackComp.sheaves k).pullMul
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 2] 0 1 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 2] 1 2 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 2] 0 2 rfl rfl) m₁ ▷ _ ≫
      (PullbackComp.sheaves k).pullMul
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 2, 3] 0 1 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 2, 3] 1 2 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 2, 3] 0 2 rfl rfl) m₂ ≫
          (colourPullback _).map θ =
    (α_ _ _ _).hom ≫
      _ ◁ (PullbackComp.sheaves k).pullMul
        (deRhamMap_restrict_bundlePair ![(1 : Fin 4), 2, 3] 0 1 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(1 : Fin 4), 2, 3] 1 2 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(1 : Fin 4), 2, 3] 0 2 rfl rfl) m₃ ≫
      (PullbackComp.sheaves k).pullMul
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 3] 0 1 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 3] 1 2 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 3] 0 2 rfl rfl) m₄) :
    m₁.pull (0 : Fin 4) 1 2 ▷ _ ≫ m₂.pull (0 : Fin 4) 2 3 ≫ (colourPullback _).map θ =
      (α_ _ _ _).hom ≫ _ ◁ m₃.pull (1 : Fin 4) 2 3 ≫ m₄.pull (0 : Fin 4) 1 3 := by
  let κ := PullbackComp.sheaves k
  have w := deRhamMap_pointsToLoops_comp_bundlePair (k := k) (H := H) (n := 4)
  exact (congrArg₂ (fun a b => a ▷ _ ≫ b) (m₁.pullMul_pointsToLoops (0 : Fin 4) 1 2).symm
    (((κ.pullMul_comp _ _ (w 0 3) _ _ _).trans (congrArg₂ (· ≫ ·)
      (m₂.pullMul_pointsToLoops (0 : Fin 4) 2 3) (κ.pullHom_map _ θ))).symm)).trans
    ((κ.pullMul_assoc (w 0 1) (w 1 2) (w 2 3) (w 0 2) (w 1 3) (w 0 3) h).trans
      (congrArg₂ (fun a b => (α_ _ _ _).hom ≫ _ ◁ a ≫ b)
        (m₃.pullMul_pointsToLoops (1 : Fin 4) 2 3) (m₄.pullMul_pointsToLoops (0 : Fin 4) 1 3)))

end SatakeTheory.MainEquivalence

end
