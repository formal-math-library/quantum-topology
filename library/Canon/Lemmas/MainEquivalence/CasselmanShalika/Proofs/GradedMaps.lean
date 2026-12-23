import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedKernels
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.PulledSheaves

/-!
# Maps between crystals on the affine Grassmannian with a degree

A sheaf `N` on pairs of bundles acts on crystals on the affine Grassmannian.  A map of degree `N`
from `A` to `K` is a map from the product of `N` with `A` at one of two points to `K` at the other
one.  A product of two degrees composes such maps.

## Main definitions

* `SatakeTheory.MainEquivalence.GradedMap`: maps with a degree.
* `SatakeTheory.MainEquivalence.DegreeProduct`: products of degrees.
* `SatakeTheory.MainEquivalence.IsComposite`: composites under such a product.

## Main results

* `SatakeTheory.MainEquivalence.IsComposite.comap`: changes of the degrees.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral HopfAlgebra
  SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

variable (k H) in
/-- The loop from the second of two points to the first one. -/
abbrev pairLoop (i j : Fin n) : (framedChains k H n).deRham ⟶ (loopPrestack k H (Fin 2)).deRham :=
  deRhamMap (framedRestrict k H ![i, j]) ≫ deRhamMap (lastPair k H)

/-- The first of two points. -/
theorem deRhamMap_framedRestrict_fst (i j : Fin n) :
    deRhamMap (framedRestrict k H ![i, j]) ≫ deRhamMap (framedRestrict k H ![(0 : Fin 2)]) =
      deRhamMap (framedRestrict k H ![i]) := by
  rw [← deRhamMap_comp']
  exact congrArg (fun φ => deRhamMap (framedRestrict k H φ)) (funext fun _ => by simp)

/-- The second of two points. -/
theorem deRhamMap_framedRestrict_snd (i j : Fin n) :
    deRhamMap (framedRestrict k H ![i, j]) ≫ deRhamMap (framedRestrict k H ![(1 : Fin 2)]) =
      deRhamMap (framedRestrict k H ![j]) := by
  rw [← deRhamMap_comp']
  exact congrArg (fun φ => deRhamMap (framedRestrict k H φ)) (funext fun _ => by simp)

/-- The loops of three points. -/
theorem pairLoop_eq (φ : Fin 3 → Fin n) (i j : Fin 3) :
    (deRhamMap (framedRestrict k H φ) ≫ deRhamMap (pointsToLoops k H 3)) ≫
      deRhamMap (bundlePair k H i j) = pairLoop k H (φ i) (φ j) := by
  rw [Category.assoc, deRhamMap_pointsToLoops, ← Category.assoc, ← deRhamMap_comp']
  exact congrArg (fun φ => deRhamMap (framedRestrict k H φ) ≫ _)
    (funext fun l => by fin_cases l <;> rfl)

variable [CharZero k]

/-- **Maps of degree `N`** from `A` to `K`, for a sheaf `N` on pairs of bundles: maps from the
product of `N` with `A` at the second of two points to `K` at the first one. -/
abbrev GradedMap (N : sheafColours (loopPrestack k H (Fin 2)).deRham)
    (A K : sheafColours (framedChains k H 1).deRham) : Type _ :=
  (colourPullback (deRhamMap (lastPair k H))).obj N ⊗
    (colourPullback (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))).obj A ⟶
      (colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))).obj K

variable {N N' N'' N₁ N₁' N₂ N₂' : sheafColours (loopPrestack k H (Fin 2)).deRham}
  {A K K' : sheafColours (framedChains k H 1).deRham}

namespace GradedMap

/-- A map with a degree at two of several points. -/
def pull (x : GradedMap N A K) (i j : Fin n) : (colourPullback (pairLoop k H i j)).obj N ⊗
    (colourPullback (deRhamMap (framedRestrict k H ![j]))).obj A ⟶
      (colourPullback (deRhamMap (framedRestrict k H ![i]))).obj K :=
  (PullbackComp.sheaves k).pullMul rfl (deRhamMap_framedRestrict_snd i j)
    (deRhamMap_framedRestrict_fst i j) x

/-- The degree may be changed along a map. -/
abbrev comap (f : N' ⟶ N) (x : GradedMap N A K) : GradedMap N' A K :=
  (colourPullback (deRhamMap (lastPair k H))).map f ▷ _ ≫ x

theorem comap_id (x : GradedMap N A K) : x.comap (𝟙 N) = x := by
  simp [comap]

theorem comap_comap (f : N' ⟶ N) (f' : N'' ⟶ N') (x : GradedMap N A K) :
    (x.comap f).comap f' = x.comap (f' ≫ f) := by
  simp [comap]

theorem pull_comap (f : N' ⟶ N) (x : GradedMap N A K) (i j : Fin n) :
    (x.comap f).pull i j = (colourPullback (pairLoop k H i j)).map f ▷ _ ≫ x.pull i j := by
  let κ := PullbackComp.sheaves k
  have := κ.tensor_comp_pullMul rfl (deRhamMap_framedRestrict_snd i j)
    (deRhamMap_framedRestrict_fst i j) rfl (deRhamMap_framedRestrict_snd i j)
    ((colourPullback _).map f) (𝟙 _) x
  rw [κ.pullHom_map, κ.pullHom_id, tensorHom_id, tensorHom_id] at this
  exact this

end GradedMap

/-- Products of sheaves on pairs of bundles. -/
abbrev DegreeProduct (N₁ N₂ N : sheafColours (loopPrestack k H (Fin 2)).deRham) : Type _ :=
  (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj N₁ ⊗
      (colourPullback (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj N₂ ⟶
        (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj N

/-- A product of degrees at three of several points. -/
def DegreeProduct.pull (m : DegreeProduct N₁ N₂ N) (i j l : Fin n) :
    (colourPullback (pairLoop k H i j)).obj N₁ ⊗ (colourPullback (pairLoop k H j l)).obj N₂ ⟶
      (colourPullback (pairLoop k H i l)).obj N :=
  (PullbackComp.sheaves k).pullMul (pairLoop_eq ![i, j, l] 0 1) (pairLoop_eq ![i, j, l] 1 2)
    (pairLoop_eq ![i, j, l] 0 2) m

/-- Naturality of products of degrees, at three of several points. -/
theorem DegreeProduct.pull_naturality {m : DegreeProduct N₁ N₂ N} {m' : DegreeProduct N₁' N₂' N'}
    {f₁ : N₁' ⟶ N₁} {f₂ : N₂' ⟶ N₂} {f : N' ⟶ N}
    (h : ((colourPullback _).map f₁ ⊗ₘ (colourPullback _).map f₂) ≫ m =
      m' ≫ (colourPullback _).map f) (i j l : Fin n) :
    ((colourPullback (pairLoop k H i j)).map f₁ ⊗ₘ (colourPullback (pairLoop k H j l)).map f₂) ≫
      m.pull i j l = m'.pull i j l ≫ (colourPullback (pairLoop k H i l)).map f := by
  let κ := PullbackComp.sheaves k
  have hm := congrArg (κ.pullMul (pairLoop_eq ![i, j, l] 0 1) (pairLoop_eq ![i, j, l] 1 2)
    (pairLoop_eq ![i, j, l] 0 2)) h
  rw [κ.tensor_comp_pullMul (pairLoop_eq ![i, j, l] 0 1) (pairLoop_eq ![i, j, l] 1 2),
    κ.pullMul_comp _ _ (pairLoop_eq ![i, j, l] 0 2), κ.pullHom_map, κ.pullHom_map,
    κ.pullHom_map] at hm
  exact hm

/-- `z` is the composite of `x` and `y` under the product `m` of their degrees. -/
def IsComposite (m : DegreeProduct N₁ N₂ N) (x : GradedMap N₂ A K) (y : GradedMap N₁ K K')
    (z : GradedMap N A K') : Prop :=
  m.pull (0 : Fin 3) 1 2 ▷ _ ≫ z.pull 0 2 = (α_ _ _ _).hom ≫ _ ◁ x.pull 1 2 ≫ y.pull 0 1

/-- **Composites and changes of the degrees.** -/
theorem IsComposite.comap {m : DegreeProduct N₁ N₂ N} {m' : DegreeProduct N₁' N₂' N'}
    {f₁ : N₁' ⟶ N₁} {f₂ : N₂' ⟶ N₂} {f : N' ⟶ N}
    (h : ((colourPullback _).map f₁ ⊗ₘ (colourPullback _).map f₂) ≫ m =
      m' ≫ (colourPullback _).map f) {x : GradedMap N₂ A K} {y : GradedMap N₁ K K'}
    {z : GradedMap N A K'} (hz : IsComposite m x y z) :
    IsComposite m' (x.comap f₂) (y.comap f₁) (z.comap f) := by
  unfold IsComposite at hz ⊢
  rw [GradedMap.pull_comap, GradedMap.pull_comap, GradedMap.pull_comap, ← comp_whiskerRight_assoc,
    ← DegreeProduct.pull_naturality h, comp_whiskerRight_assoc, hz,
    MonoidalCategory.tensorHom_def']
  simp [whisker_exchange_assoc]

end SatakeTheory.MainEquivalence

end
