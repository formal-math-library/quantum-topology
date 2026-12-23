import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopFamily
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopCharts

/-!
# The points of the affine Grassmannian that a family of loops reaches

A loop over an algebra gives points of the affine Grassmannian over all algebras under it.  Loops
that agree up to arcs reach the same points, and the values of a loop reach fewer points than the
loop.

## Main definitions and results

* `SatakeTheory.OneLabel.reachedBy`: the points.
* `SatakeTheory.OneLabel.reachedBy_subset`: loops that agree up to arcs.
* `SatakeTheory.OneLabel.reachedBy_map_subset`: values.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra SatakeTheory.MainEquivalence
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {A : CommAlgCat.{u} k}

/-- Points of the affine Grassmannian that agree up to arcs with values of a loop. -/
theorem LoopFamily.nonempty_point_hom (g : LoopGroup k H A) (Q : FramedChain k H 1)
    (f : A ⟶ Q.base) (h : (pointsMap k H (mapCoeffAlgHom f.hom) g)⁻¹ * Q.loop 0 ∈
      (ArcGroup.toLoopGroup k H Q.base).range) :
    Nonempty ((LoopFamily.ofLoop g).point.obj ⟨Q.base, f⟩ ⟶ Q) := by
  refine ⟨(⟨𝟙 Q.base, fun i => ?_⟩ :
    FramedChain.Hom ((LoopFamily.ofLoop g).point.obj ⟨Q.base, f⟩) Q)⟩
  have h := inv_mem h
  rw [mul_inv_rev, inv_inv, ← DiscChange.loops_ofUnit_one] at h
  have e (g : LoopGroup k H Q.base) : (DiscChange.ofUnit (𝟙 Q.base) 1).loops H g = g := by
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id]
  rw [Subsingleton.elim i 0]
  exact (congrArg ((Q.loop 0)⁻¹ * · ∈ (ArcGroup.toLoopGroup k H Q.base).range) (e _)).mpr h

/-- The pullbacks of a point of the affine Grassmannian. -/
theorem LoopFamily.point_obj_eq_push (Q : FramedChain k H 1) {R : CommAlgCat.{u} k}
    (φ : Q.base ⟶ R) : (LoopFamily.ofLoop (Q.loop 0)).point.obj ⟨R, φ⟩ = Q.push φ :=
  congrArg (FramedChain.mk R) (funext fun i => by
    rw [Subsingleton.elim i 0]
    rfl)

/-- The points of the affine Grassmannian that a loop over an algebra reaches. -/
def reachedBy (g : LoopGroup k H A) : Set (framedChains k H 1).obj :=
  {Q | ∃ z, Nonempty ((LoopFamily.ofLoop g).point.obj z ⟶ Q)}

/-- They are closed under maps. -/
theorem mem_reachedBy_of_hom {g : LoopGroup k H A} {Q Q' : (framedChains k H 1).obj} (f : Q ⟶ Q')
    (hQ : Q ∈ reachedBy g) : Q' ∈ reachedBy g :=
  hQ.imp fun _ ⟨h⟩ => ⟨h ≫ f⟩

/-- **The values of a loop** reach fewer points. -/
theorem reachedBy_map_subset {A' : CommAlgCat.{u} k} (f : A →ₐ[k] A') (g : LoopGroup k H A) :
    reachedBy (A := A') (pointsMap k H (mapCoeffAlgHom f) g) ⊆ reachedBy g := by
  rintro Q ⟨⟨R, φ⟩, h⟩
  refine ⟨⟨R, CommAlgCat.ofHom f ≫ φ⟩, ?_⟩
  have e : (LoopFamily.ofLoop (A := A') (pointsMap k H (mapCoeffAlgHom f) g)).point.obj ⟨R, φ⟩ =
      (LoopFamily.ofLoop g).point.obj ⟨R, CommAlgCat.ofHom f ≫ φ⟩ :=
    congrArg (FramedChain.mk R) (funext fun _ => by
      refine (DiscChange.loops_ofUnit_one _ _).trans
        (Eq.trans ?_ (DiscChange.loops_ofUnit_one _ _).symm)
      exact pointsMap_pointsMap _ _ _)
  rwa [← e]

/-- **Loops that agree up to arcs** reach the same points. -/
theorem reachedBy_subset {g g' : LoopGroup k H A}
    (h : g⁻¹ * g' ∈ (ArcGroup.toLoopGroup k H A).range) : reachedBy g' ⊆ reachedBy g := by
  rintro Q ⟨⟨R, φ⟩, ⟨f⟩⟩
  have e : (LoopFamily.ofLoop g').loop ⟨R, φ⟩ = pointsMap k H (mapCoeffAlgHom φ.hom) g' :=
    DiscChange.loops_ofUnit_one _ _
  obtain ⟨f'⟩ := LoopFamily.nonempty_point_hom g ((LoopFamily.ofLoop g').point.obj ⟨R, φ⟩) φ (by
    have := map_mem_range_toLoopGroup h φ.hom
    rw [map_mul, map_inv, ← e] at this
    exact this)
  exact ⟨_, ⟨f' ≫ f⟩⟩

end SatakeTheory.OneLabel
