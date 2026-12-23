/-
The multicurve induced by a 2–3 move in singular homology.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.BipyramidFlux
import Canon.Lemmas.ThreeDIndex.Moves.Proofs.Displacement
import Canon.Published3.ThreeDIndex.TwoThreeHomeomorph

/-!
# A 2–3 move and the homology of the boundary

The homeomorphism of a 2–3 move is the identity outside the bipyramid and on its outer faces.  The
multicurve that the move induces crosses these faces as the given one does, so its class is the
image of the class of the given one.

## Main results

* `TuraevViro.GluedTetrahedra.TwoThreeMove.IsInduced.isImageClass_homologyClass`
-/

noncomputable section

open SpineCalculus Published3 Equiv

universe u v

namespace TuraevViro.GluedTetrahedra.TwoThreeMove

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {N : Type v} [TopologicalSpace N]
  {T' : GluedTetrahedra N}

/-- A 2–3 move from the image of a triangulation under a homeomorphism. -/
def transport (m : TwoThreeMove T T') (f : M ≃ₜ N) :
    TwoThreeMove (SpineCalculus.transport T f) T' where
  oldTet := m.oldTet
  oldTet_injective := m.oldTet_injective
  newTet := m.newTet
  newTet_injective := m.newTet_injective
  keep := m.keep
  oldOrder := m.oldOrder
  sign_oldOrder := m.sign_oldOrder
  newOrder := m.newOrder
  sign_newOrder := m.sign_newOrder
  glue_old := m.glue_old
  glue_new := m.glue_new
  glue_outer := m.glue_outer
  ideal_keep := m.ideal_keep
  ideal_bipyramid := m.ideal_bipyramid

/-- The flux of a multicurve out of a side is the signed number of its crossings. -/
theorem sideFlux_eq_signedCount (γ : T.NormalMulticurve) (t : T.Tet) {π : Perm (Fin 4)}
    (hπ : Perm.sign π = 1) : T.sideFlux γ.cornerTurning t (π 0) (π 1) =
      signedCount (sideCrossings γ.arcs t π) := by
  rw [sideFlux_eq _ _ _ hπ, sideCrossings, signedCount_append, signedCount_reverse_not]
  rfl

/-- The induced multicurve has the same flux through the outer sides of the bipyramid. -/
theorem IsInduced.sideFlux_outer {m : TwoThreeMove T T'} {γ : T.NormalMulticurve}
    {γ' : T'.NormalMulticurve} (h : m.IsInduced γ γ') (j : Fin 2) (k : Fin 3) {v : Fin 5}
    (hj : v ≠ missedOld j) (hk : v ≠ missedNew k) :
    T'.sideFlux γ'.cornerTurning (m.newTet k) (m.newVertex k v) (m.newVertex k (missedOld j)) =
      T.sideFlux γ.cornerTurning (m.oldTet j) (m.oldVertex j v) (m.oldVertex j (missedNew k)) := by
  have hv := m.oldLabel_oldVertex hj
  have hn := m.oldLabel_oldVertex (missedOld_ne_missedNew j k).symm
  obtain ⟨π, hπ, h0, h1⟩ := exists_even_ordering (m.oldVertex j v) (m.oldVertex j (missedNew k))
    fun e => hk (by rw [← hv, e, hn])
  have e0 : m.newVertex k v = (m.outerMap j k * π) 0 := m.newLabel_injective k (by
    rw [m.newLabel_newVertex hk, Perm.mul_apply, h0, newLabel_outerMap, hv,
      swap_apply_of_ne_of_ne hj hk])
  have e1 : m.newVertex k (missedOld j) = (m.outerMap j k * π) 1 := m.newLabel_injective k (by
    rw [m.newLabel_newVertex (missedOld_ne_missedNew j k), Perm.mul_apply, h1, newLabel_outerMap,
      hn, swap_apply_right])
  rw [e0, e1, ← h0, ← h1, sideFlux_eq_signedCount γ _ hπ,
    sideFlux_eq_signedCount γ' _ (by rw [Perm.sign_mul, sign_outerMap, hπ, one_mul])]
  exact congrArg signedCount (h.2.1 _ _ _ (m.sideCorr_outer hn) π hπ h1)

/-- **The multicurve induced by a 2–3 move represents the image of the given class** under the
homeomorphism `f` of the move, in the homology of the boundary. -/
theorem IsInduced.isImageClass_homologyClass [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] {r : ℕ} (hN : Nonempty (Manifold3.BoundaryTori N r))
    (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal) {m : TwoThreeMove T T'} {f : M ≃ₜ N}
    (hf : IsTwoThreeHomeomorph m f) {γ : T.NormalMulticurve} {γ' : T'.NormalMulticurve}
    (h : m.IsInduced γ γ') : T.IsImageClass f T' γ.homologyClass γ'.homologyClass := by
  let φ : (SpineCalculus.transport T f).peripheralCycles :=
    ⟨T.sideFlux γ.cornerTurning, γ.sideFlux_mem_peripheralCycles⟩
  let φ' : T'.peripheralCycles := ⟨T'.sideFlux γ'.cornerTurning, γ'.sideFlux_mem_peripheralCycles⟩
  refine isImageClass_refl_of_displacementOn_eq hN (T := SpineCalculus.transport T f) hT hT'
    (φ := φ) (φ' := φ') fun ℓ => ?_
  refine TwoThree.displacementOn_eq (m.transport f) hT.1 hT'.1 (truncationSurface_eq_boundary _)
    (truncationSurface_eq_boundary _) ℓ (fun t a x => ?_) (fun y hy hy' => ?_) (fun t a b => ?_)
    fun j k v => h.sideFlux_outer j k
  · exact (hf.keep t x.1 _ _).symm
  · obtain ⟨j, hj⟩ := TwoThree.exists_missedOld ⟨y, hy⟩
    obtain ⟨k, hk⟩ := TwoThree.exists_missedNew ⟨y, hy'⟩
    rw [TwoThree.landOld_eq _ _ j hj, TwoThree.landNew_eq _ _ k hk]
    have p := (TwoThree.oldPiece (m.transport f) j ⟨y, hy⟩ hj).2
    have p' := (TwoThree.newPiece m k ⟨y, hy'⟩ hk).2
    have e := hf.cone j k y hj hk ⟨p.1, fun a _ => p.2 a trivial⟩ 1 ⟨zero_le_one, le_rfl⟩
    simp only [AffineMap.lineMap_apply_one] at e
    exact (e ⟨p.1, fun a _ => p.2 a trivial⟩ ⟨p'.1, fun a _ => p'.2 a trivial⟩).symm
  · have e : γ'.cornerTurning (m.keep t).1 = γ.cornerTurning t.1 :=
      funext fun a => funext fun c => congrArg signedCount (h.1 t a c)
    show T'.sideFlux γ'.cornerTurning (m.keep t).1 a b = T.sideFlux γ.cornerTurning t.1 a b
    simp only [sideFlux, e]

end TuraevViro.GluedTetrahedra.TwoThreeMove

end
