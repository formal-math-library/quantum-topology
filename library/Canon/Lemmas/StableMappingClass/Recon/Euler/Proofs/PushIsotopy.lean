/-
A point push of a closed surface as an isotopy.
-/
import Canon.Lemmas.StableMappingClass.Closing.Excision.Pairing
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.PointedAction

/-!
# The isotopy of a point push

Let a diffeomorphism `F` of a closed surface keep `x` and act on the loops at `x` as conjugation.
By Baer it is isotopic to the identity, and along any such isotopy the track of `x` conjugates.

## Main results

* `StableMappingClass.Recon.mapOfEq_eq_conj_track`: the track conjugates.
* `StableMappingClass.Recon.smoothIsotopicThrough_of_conj`: the isotopy of a point push.
* `StableMappingClass.Recon.exists_exponent`: a loop with non-zero exponent.
-/

open scoped Manifold ContDiff Topology
open Path.Homotopic.Quotient renaming mk → pathClass
open FundamentalGroup (fromPath mapOfEq)
open Surface (surfaceGroup diffeoGroup)

noncomputable section

namespace StableMappingClass.Recon

/-- Some loop has exponent one along a homomorphism to the integers. -/
theorem exists_exponent {g : ℕ} (hg : 1 ≤ g) :
    ∃ (a : surfaceGroup g) (ξ : surfaceGroup g →* Multiplicative ℤ), (ξ a).toAdd = 1 :=
  ⟨PresentedGroup.of (Sum.inl ⟨0, hg⟩), Closing.handleExp (Sum.inl ⟨0, hg⟩), by
    rw [Closing.handleExp_of, if_pos rfl]⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {o : Manifold.Orientation (𝓡 2) X}

variable {x : X} {g : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] in
/-- A loop along which a map homotopic to the identity moves the base point conjugates: for a
homotopy from the identity to `f` with track `q` at the fixed point `x`, the map of loops induced
by `f` is conjugation by `q`. -/
theorem mapOfEq_eq_conj_track {f : C(X, X)} (H : ContinuousMap.Homotopy (ContinuousMap.id X) f)
    (hfx : f x = x) (q : Path x x) (hq : ∀ t, q t = H (t, x)) (b : FundamentalGroup X x) :
    mapOfEq f hfx b = MulAut.conj (fromPath (pathClass q)) b := by
  obtain ⟨r, rfl⟩ : ∃ r : Path x x, fromPath (pathClass r) = b :=
    Path.Homotopic.Quotient.mk_surjective b
  have key : (q.trans ((r.map f.continuous).cast hfx.symm hfx.symm)).Homotopic (r.trans q) := by
    obtain ⟨L⟩ := Path.Homotopic.map_trans_evalAt H r
    refine ⟨((L.pathCast rfl hfx.symm).cast ?_ ?_).symm⟩ <;>
      (ext t; rw [Path.cast_coe]; erw [Path.trans_apply, Path.trans_apply]; split <;>
        first | rfl | exact (hq _).symm)
  rw [MulAut.conj_apply]
  refine (eq_mul_inv_iff_mul_eq (G := FundamentalGroup X x)).2 ?_
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.mapOfEq_apply,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact (Path.Homotopic.Quotient.eq.2 key :)

/-- **The isotopy of a point push**: a diffeomorphism of a closed surface of positive genus
keeping `x` and acting on its loops as a conjugation is isotopic to the identity. -/
theorem smoothIsotopicThrough_of_conj (hX : Surface.IsOfType X g 0 0) (hg : 1 ≤ g)
    (ν : FundamentalGroup X x ≃* surfaceGroup g) (F : diffeoGroup o ({x} : Set X))
    (a : surfaceGroup g) (hF : pointedAction ν (QuotientGroup.mk F) = MulAut.conj a) :
    Surface.SmoothIsotopicThrough (𝓡 2) (diffeoGroup o (∅ : Set X)) 1 (F : X ≃ₜ X) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let F₀ : diffeoGroup o (∅ : Set X) := ⟨F, diffeoGroup_le_empty o _ F.2⟩
  have hFx : (F : X ≃ₜ X) x = x := Surface.apply_eq_of_mem_diffeoGroup_singleton F.2
  refine (Surface.Mod.mk_eq_mk_iff.1 (Eq.trans ?_ (QuotientGroup.mk_one _).symm :
    (QuotientGroup.mk F₀ : Surface.Mod o (∅ : Set X)) = QuotientGroup.mk 1)).symm
  refine injective_closedAction hX hg ν ?_
  rw [map_one]
  refine (closedAction_mk_eq_of_fixed ν F₀ hFx (MulAut.conj a) fun b => ?_).trans
    ((QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩)
  rw [← hF, pointedAction_mk_apply]

end StableMappingClass.Recon
