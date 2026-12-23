/-
A piece that is virtually boundary and has a commutative group is a product.
-/
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Fillings.Slopes
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.BoundaryIndex
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel

/-!
# Commutative pieces that are virtually boundary

Let a toral piece have connected boundary with a group of index two in a commutative group.  The
squares give two classes of the piece which restrict to twice the coordinates of the boundary
torus.  Their determinant is not zero, although at most half of the classes of a boundary torus
extend.  So the piece is the product of the torus with the interval.

## Main results

* `LowDimensionalTopology.Chambers.nonempty_homeomorph_torus_prod_of_commute`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open NormalSurfaces.TorusUniqueness (IsToralPiece IsVirtuallyBoundary)

namespace LowDimensionalTopology.Chambers

/-- **A piece that is virtually boundary with a commutative group is a product.** -/
theorem nonempty_homeomorph_torus_prod_of_commute {X : Type} [TopologicalSpace X]
    (hX : IsToralPiece X) (hvb : IsVirtuallyBoundary X) {x : X}
    (hc : ∀ a b : FundamentalGroup X x, Commute a b) :
    Nonempty (X ≃ₜ (Circle × Circle) × I) := by
  refine (hvb.product_or_index_eq_two hX).resolve_right fun ⟨hconn, hidx⟩ => ?_
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨z, hz⟩ := hX.boundary_nonempty
  obtain ⟨τ⟩ := hX.nonempty_torus z hz
  let φ : Canon.manifoldBoundary 3 X ≃ₜ Circle × Circle :=
    ((Homeomorph.setCongr (hconn.isPreconnected.connectedComponentIn hz)).symm).trans τ
  let ι : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let φ₀ : C(Circle × Circle, Canon.manifoldBoundary 3 X) := φ.symm
  let j : C(Circle × Circle, X) := ι.comp φ₀
  -- the group of the torus has index two in the commutative group
  let jm := FundamentalGroup.map j (1, 1)
  have hcomp : ∀ a, jm a = FundamentalGroup.map ι (φ₀ (1, 1))
      (FundamentalGroup.map φ₀ (1, 1) a) := fun a => by
    induction a using Path.Homotopic.Quotient.ind with | mk l => rfl
  have hφ := Canon.bijective_fundamentalGroup_map_homeomorph φ.symm (1, 1)
  have hjm : Injective jm := fun a b h => by
    rw [hcomp, hcomp] at h
    exact hφ.1 (hX.isPi1Injective _ h)
  have hP : jm.range.index = 2 := by
    rw [show jm.range = (FundamentalGroup.map ι (φ.symm (1, 1))).range from le_antisymm
      (fun g ⟨a, ha⟩ => ⟨_, (hcomp a).symm.trans ha⟩) fun g ⟨b, hb⟩ => by
        obtain ⟨a, rfl⟩ := hφ.2 b
        exact ⟨a, (hcomp a).trans hb⟩]
    exact hidx _
  have hcomm : ∀ a b : FundamentalGroup X (j (1, 1)), a * b = b * a := fun a b =>
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (j (1, 1)) x)).injective (by
        rw [map_mul, map_mul]
        exact (hc _ _).eq)
  let sq : FundamentalGroup X (j (1, 1)) →* jm.range :=
    MonoidHom.mk' (fun a => ⟨a * a, Subgroup.mul_self_mem_of_index_two hP a⟩) fun a b =>
      Subtype.ext (Commute.mul_mul_mul_comm (hcomm b a) a b)
  let half := (MonoidHom.ofInjective hjm).symm.toMonoidHom.comp sq
  have hhalf : ∀ a, half (jm a) = a * a := fun a => by
    show (MonoidHom.ofInjective hjm).symm (sq (jm a)) = a * a
    rw [MulEquiv.symm_apply_eq]
    exact Subtype.ext (map_mul jm a a).symm
  -- a smooth model
  obtain ⟨Y, _, _, _, ⟨e⟩⟩ := hX.isIrreducible.exists_halfSpaceModel hX.isOrientableManifold
  have := e.compactSpace
  have : ConnectedSpace Y := e.surjective.connectedSpace e.continuous
  have hor := hX.isOrientableManifold.of_homeomorph e
  have := hor.1.t2Space
  have := hor.1.secondCountable
  obtain ⟨o⟩ := Bridge.isOrientableB_halfSpace_of_isOrientableManifold hor
  let T : Manifold3.BoundaryTori Y 1 :=
    { torus := fun _ => e ∘ j
      isEmbedding := fun _ => e.isEmbedding.comp (IsEmbedding.subtypeVal.comp φ.symm.isEmbedding)
      disjoint := Subsingleton.pairwise
      iUnion_range := by
        rw [iUnion_const, ← Canon.manifoldBoundary_eq_boundary, range_comp,
          ← Canon.image_manifoldBoundary e]
        congr 1
        exact (range_comp Subtype.val φ.symm).trans (by
          rw [φ.symm.surjective.range_eq, image_univ, Subtype.range_val]) }
  let E : FundamentalGroup X (j (1, 1)) ≃* FundamentalGroup Y (e (j (1, 1))) :=
    MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph e (j (1, 1)))
  let δ : ℤ × ℤ → Path ((1 : Circle), (1 : Circle)) (1, 1) := fun v =>
    { toFun := fun s : I => ((Circle.exp (2 * Real.pi * (v.1 * s)) : Circle),
        (Circle.exp (2 * Real.pi * (v.2 * s)) : Circle))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [mul_comm (2 * Real.pi)] }
  have hδ : ∀ v, E (jm (FundamentalGroup.fromPath (qmk (δ v)))) =
      FundamentalGroup.fromPath (qmk (Canon.SpherePair.torusPath T v)) := fun v => rfl
  let coord : (Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ) →
      Additive (Abelianization (FundamentalGroup Y (T.torus 0 (1, 1)))) →+ ℤ := fun π =>
    MonoidHom.toAdditiveLeft (Abelianization.lift (π.comp ((FundamentalGroup.torusEquiv
      (1 : Circle) 1).toMonoidHom.comp (half.comp E.symm.toMonoidHom))))
  have hval : ∀ π v, coord π (Canon.SpherePair.torusClass T v) =
      (π (Multiplicative.ofAdd v.1, Multiplicative.ofAdd v.2) *
        π (Multiplicative.ofAdd v.1, Multiplicative.ofAdd v.2)).toAdd := fun π v => by
    show Multiplicative.toAdd (π (FundamentalGroup.torusEquiv (1 : Circle) 1 (half (E.symm
      (FundamentalGroup.fromPath (qmk (Canon.SpherePair.torusPath T v))))))) = _
    rw [← hδ, MulEquiv.symm_apply_apply, hhalf, map_mul, map_mul,
      (FundamentalGroup.torusEquiv_apply_eq_iff (δ v)
        ⟨fun s => 2 * Real.pi * (v.1 * s), by fun_prop⟩
        ⟨fun s => 2 * Real.pi * (v.2 * s), by fun_prop⟩ (fun _ => rfl) (fun _ => rfl) v.1 v.2).2
        (by simp [mul_comm (2 * Real.pi)])]
  have hdet := Canon.SpherePair.restriction_det_eq_zero o T (coord (MonoidHom.fst _ _))
    (coord (MonoidHom.snd _ _))
  simp only [hval] at hdet
  simp at hdet

end LowDimensionalTopology.Chambers

end
