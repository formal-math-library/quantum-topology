/-
The chain homotopy from the identity to straightening.
-/
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Cone
import Canon.Lemmas.SingularHomology.SmallChainMap

/-!
# Straightening is chain homotopic to the identity

Straightening is a chain map of the singular chains of hyperbolic 3-space. A chain homotopy to
the identity is built by induction on the degree: the value on a simplex is the geodesic cone,
from the first vertex of the simplex, over what the lower degrees leave. All the operators
commute with every isometry, so that they descend to quotients by groups of isometries.

## Main results

* `Manifold3.Straighten.sbdry_straightenChain`: straightening is a chain map.
* `Manifold3.Straighten.sbdry_homotopy`: the homotopy identity.
* `Manifold3.Straighten.push_homotopy`: the homotopy commutes with isometries.
-/

open Finsupp Hyperbolic SingularSubdivision

noncomputable section

namespace Manifold3.Straighten

variable {n : ℕ}

/-- Straightening of singular chains. -/
def straightenChain (n : ℕ) : SChain UpperHalfSpace n →ₗ[ℤ] SChain UpperHalfSpace n :=
  lmapDomain ℤ ℤ straighten

/-- Straightening of one simplex. -/
theorem straightenChain_single (σ : C(Splx n, UpperHalfSpace)) (a : ℤ) :
    straightenChain n (single σ a) = single (straighten σ) a := by
  simp [straightenChain, lmapDomain_apply, mapDomain_single]

/-- Straightening is a chain map. -/
theorem sbdry_straightenChain (c : SChain UpperHalfSpace (n + 1)) :
    sbdry UpperHalfSpace n (straightenChain (n + 1) c) =
      straightenChain n (sbdry UpperHalfSpace n c) := by
  suffices h : sbdry UpperHalfSpace n ∘ₗ straightenChain (n + 1) =
      straightenChain n ∘ₗ sbdry UpperHalfSpace n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, straightenChain_single, sbdry_single, map_sum, map_smul,
    straighten_comp_face]

/-- Straightening leaves points alone. -/
theorem straightenChain_zero : straightenChain 0 = LinearMap.id :=
  schain_hom_ext fun σ => by rw [straightenChain_single, straighten_eq_self, LinearMap.id_apply]

/-- Straightening of chains commutes with isometries. -/
theorem push_straightenChain (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (c : SChain UpperHalfSpace n) :
    push (isometryMap g) n (straightenChain n c) =
      straightenChain n (push (isometryMap g) n c) := by
  suffices h : push (isometryMap g) n ∘ₗ straightenChain n =
      straightenChain n ∘ₗ push (isometryMap g) n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, straightenChain_single, push_single, comp_straighten]

/-- The geodesic cone on singular chains. -/
def coneChain (b : UpperHalfSpace) (n : ℕ) :
    SChain UpperHalfSpace n →ₗ[ℤ] SChain UpperHalfSpace (n + 1) :=
  lmapDomain ℤ ℤ (cone b)

/-- The cone on one simplex. -/
theorem coneChain_single (b : UpperHalfSpace) (σ : C(Splx n, UpperHalfSpace)) (a : ℤ) :
    coneChain b n (single σ a) = single (cone b σ) a := by
  simp [coneChain, lmapDomain_apply, mapDomain_single]

/-- The boundary of a cone over a chain of positive degree. -/
theorem sbdry_coneChain (b : UpperHalfSpace) (c : SChain UpperHalfSpace (n + 1)) :
    sbdry UpperHalfSpace (n + 1) (coneChain b (n + 1) c) =
      c - coneChain b n (sbdry UpperHalfSpace n c) := by
  suffices h : sbdry UpperHalfSpace (n + 1) ∘ₗ coneChain b (n + 1) =
      LinearMap.id - coneChain b n ∘ₗ sbdry UpperHalfSpace n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, coneChain_single,
    sbdry_single, map_sum, map_smul]
  rw [Fin.sum_univ_succ, cone_comp_face_zero, Fin.val_zero, pow_zero, one_smul,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by
    rw [cone_comp_face_succ, Fin.val_succ, pow_succ', neg_one_mul, neg_smul])

/-- An isometry maps a cone over a chain to the cone over the image. -/
theorem push_coneChain (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (b : UpperHalfSpace)
    (c : SChain UpperHalfSpace n) :
    push (isometryMap g) (n + 1) (coneChain b n c) =
      coneChain (g b) n (push (isometryMap g) n c) := by
  suffices h : push (isometryMap g) (n + 1) ∘ₗ coneChain b n =
      coneChain (g b) n ∘ₗ push (isometryMap g) n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, coneChain_single, push_single, comp_cone]

/-- The homotopy from the identity to straightening: zero on points, and on a simplex of positive
degree the cone from its first vertex over what the lower degrees leave. -/
def homotopy : ∀ n, SChain UpperHalfSpace n →ₗ[ℤ] SChain UpperHalfSpace (n + 1)
  | 0 => 0
  | n + 1 => Finsupp.linearCombination ℤ fun σ : C(Splx (n + 1), UpperHalfSpace) =>
      coneChain (σ (stdSimplex.vertex 0)) (n + 1) (single (straighten σ) 1 - single σ 1 -
        homotopy n (sbdry UpperHalfSpace n (single σ 1)))

/-- The homotopy on one simplex of positive degree. -/
theorem homotopy_single (σ : C(Splx (n + 1), UpperHalfSpace)) :
    homotopy (n + 1) (single σ 1) = coneChain (σ (stdSimplex.vertex 0)) (n + 1)
      (single (straighten σ) 1 - single σ 1 -
        homotopy n (sbdry UpperHalfSpace n (single σ 1))) := by
  simp [homotopy]

/-- **The homotopy identity**: `∂ P + P ∂ = straightening - 1` in positive degrees. -/
theorem sbdry_homotopy (c : SChain UpperHalfSpace (n + 1)) :
    sbdry UpperHalfSpace (n + 1) (homotopy (n + 1) c) +
        homotopy n (sbdry UpperHalfSpace n c) =
      straightenChain (n + 1) c - c := by
  suffices h : sbdry UpperHalfSpace (n + 1) ∘ₗ homotopy (n + 1) +
      homotopy n ∘ₗ sbdry UpperHalfSpace n = straightenChain (n + 1) - LinearMap.id from
    LinearMap.congr_fun h c
  induction n with
  | zero =>
    refine schain_hom_ext fun σ => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      homotopy_single, sbdry_coneChain, straightenChain_single]
    have hcycle : sbdry UpperHalfSpace 0 (single (straighten σ) 1 - single σ 1) = 0 := by
      rw [map_sub, ← straightenChain_single, sbdry_straightenChain, straightenChain_zero,
        LinearMap.id_apply, sub_self]
    simp [homotopy, hcycle]
  | succ n ih =>
    refine schain_hom_ext fun σ => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      homotopy_single (n := n + 1), sbdry_coneChain, straightenChain_single]
    have hprev : ∀ d, sbdry UpperHalfSpace (n + 1) (homotopy (n + 1) d) +
        homotopy n (sbdry UpperHalfSpace n d) = straightenChain (n + 1) d - d :=
      fun d => LinearMap.congr_fun (ih d) d
    have hcycle : sbdry UpperHalfSpace (n + 1) (single (straighten σ) 1 - single σ 1 -
        homotopy (n + 1) (sbdry UpperHalfSpace (n + 1) (single σ 1))) = 0 := by
      have h := hprev (sbdry UpperHalfSpace (n + 1) (single σ 1))
      rw [sbdry_sbdry, map_zero, add_zero] at h
      rw [map_sub, map_sub, ← straightenChain_single, sbdry_straightenChain, h, sub_self]
    rw [hcycle, map_zero, sub_zero, sub_add_cancel]

/-- The homotopy commutes with isometries. -/
theorem push_homotopy (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∀ {n : ℕ} (c : SChain UpperHalfSpace n),
      push (isometryMap g) (n + 1) (homotopy n c) = homotopy n (push (isometryMap g) n c)
  | 0, c => by simp [homotopy]
  | n + 1, c => by
    suffices h : push (isometryMap g) (n + 2) ∘ₗ homotopy (n + 1) =
        homotopy (n + 1) ∘ₗ push (isometryMap g) (n + 1) from LinearMap.congr_fun h c
    refine schain_hom_ext fun σ => ?_
    simp only [LinearMap.comp_apply, homotopy_single, push_single, push_coneChain, map_sub,
      push_homotopy g, push_sbdry, comp_straighten]
    rfl

end Manifold3.Straighten
