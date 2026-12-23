/-
The finitary oriented surfaces without boundary are the oriented manifolds of dimension two.
-/
import Canon.FactorizationHomology.SurfaceFinitary
import Canon.Lemmas.SharedLemmasB.SurfaceDiscs.Discs
import Canon.Lemmas.FactorizationHomology.OrthantBoundary
import Canon.Lemmas.Manifold.OverVectorSpace

/-!
# Finitary oriented surfaces

`OrientedMfld 2` and the part `FactorizationHomology.Mfld2Op.finitary false` of the category of
oriented surfaces both ask for a finite good cover.  The functor `toSurface` from the first to
oriented surfaces, which is a bijection on embeddings, has as its values, up to isomorphism, exactly
the finitary surfaces without boundary.

## Main results

* `SharedLemmasB.SurfaceDiscs.exists_tangentOrientation_eq`: every orientation of the tangent spaces
  is given by signs.
* `SharedLemmasB.SurfaceDiscs.isFinitary_toSurface`, `range_mfldOpToSurface_le`: the oriented
  manifolds of dimension two are finitary surfaces.
* `SharedLemmasB.SurfaceDiscs.exists_iso_of_isFinitary`: every finitary oriented surface without
  boundary is obtained.
-/

open CategoryTheory FactorizationHomology Module TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.SurfaceDiscs

/-- Every orientation has a sign against a given one. -/
theorem exists_signedOrientation_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (o w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ s : SignType, s ≠ 0 ∧ signedOrientation o s = w := by
  rcases _root_.Orientation.eq_or_eq_neg w o (Fintype.card_fin _) with rfl | rfl
  · exact ⟨1, by decide, if_pos rfl⟩
  · exact ⟨-1, by decide, if_neg (by decide)⟩

variable {n : ℕ}

/-- Every orientation of the tangent spaces of a finitary manifold is given by signs. -/
theorem exists_tangentOrientation_eq (M : SmoothMfld n)
    (O : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) :
    ∃ o : SmoothMfld.Orientation M, tangentOrientation ⟨M, o⟩ = O := by
  choose s hs hO using fun x : M.carrier => exists_signedOrientation_eq
    (E := EuclideanSpace ℝ (Fin n)) ((Manifold.Orientation.euclidean n).toFun 0) (O.toFun x)
  refine ⟨⟨s, hs, fun φ => (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ => ?_⟩,
    Manifold.Orientation.ext hO⟩
  let J (y : EuclideanSpace ℝ (Fin n)) : SignType :=
    SmoothMfld.jacobianSign (M := SmoothMfld.euclidean n) φ y
  have hJ (y : EuclideanSpace ℝ (Fin n)) : J y ≠ 0 := jacobianSign_hom_ne_zero φ y
  have key (y : EuclideanSpace ℝ (Fin n)) :
      (Manifold.Orientation.euclidean n).PreservesAt O φ y ↔ s (φ y) = J y := by
    have h := carriesOrientation_signed_iff (E := EuclideanSpace ℝ (Fin n))
      ((Manifold.Orientation.euclidean n).toFun 0) (s := 1) (by decide) (hs (φ y))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ y)
    rw [hO, one_mul] at h
    exact h
  have hsq (a b : SignType) (ha : a ≠ 0) (hb : b ≠ 0) :
      a * b = if a = b then 1 else -1 := by
    revert a b
    decide
  have hφ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 φ y₀ :=
    (φ.2.2.contMDiff.of_le (by simp)).contMDiffAt
  have hev : ∀ᶠ y in 𝓝 y₀, s (φ y) = J y ↔ s (φ y₀) = J y₀ := by
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean n) O
      (φ.2.2.mfderivToContinuousLinearEquiv (by simp) y₀).bijective with h | h
    · filter_upwards [h.eventually hφ] with y hy
      exact iff_of_true ((key y).1 hy) ((key y₀).1 h)
    · filter_upwards [h.eventually hφ] with y hy
      exact iff_of_false (fun h' => ((key y).2 h').not_neg hy) fun h' => ((key y₀).2 h').not_neg h
  filter_upwards [hev] with y hy
  change s (φ y) * J y = s (φ y₀) * J y₀
  rw [hsq _ _ (hs _) (hJ y), hsq _ _ (hs _) (hJ y₀), if_congr hy rfl rfl]

section Opens

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- A diffeomorphism restricts to the preimage of an open subset. -/
def preimageDiffeomorph (Φ : M ≃ₘ^∞⟮I, J⟯ N) (U : Opens N) :
    Opens.comap ⟨Φ, Φ.continuous⟩ U ≃ₘ^∞⟮I, J⟯ U where
  toFun x := ⟨Φ x, x.2⟩
  invFun y := ⟨Φ.symm y, (congrArg (· ∈ U) (Φ.apply_symm_apply y.1)).mpr y.2⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    (Φ.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    (Φ.symm.contMDiff.comp contMDiff_subtype_val)

end Opens

/-- An open subset of a surface without boundary is diffeomorphic to a model disk only when this
is the plane. -/
theorem eq_empty_of_diffeomorph (S : Surface.{0} false) [BoundarylessManifold S.corners S]
    {V : Opens S} {σ : Finset (Fin 2)}
    (e : V ≃ₘ^∞⟮S.corners, (Surface.disk.{0} false σ).corners⟯ Surface.disk.{0} false σ) :
    σ = ∅ := by
  by_contra h
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 h
  have h1 := ((e.symm.isLocalDiffeomorph _).isBoundaryPoint_iff (by simp)).1
    (ModelDisk.isBoundaryPoint_orthant_zero.{0} hi)
  have h2 := ((isLocalDiffeomorph_opens_val (I := S.corners) V _).isBoundaryPoint_iff
    (by simp)).1 h1
  exact (S.corners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    BoundarylessManifold.isInteriorPoint h2

/-- A finitary surface without boundary, as a finitary manifold of dimension two. -/
def overPlane (S : Surface.{0} false) [BoundarylessManifold S.corners S] (h : S.IsFinitary) :
    SmoothMfld 2 where
  carrier := Manifold.OverVectorSpace S.corners S
  isFinitary := by
    obtain ⟨m, U, hU, hd⟩ := h
    let Ψ := (Manifold.OverVectorSpace.diffeomorph S.corners S ∞).symm
    let f : C(Manifold.OverVectorSpace S.corners S, S) := ⟨Ψ, Ψ.continuous⟩
    refine ⟨Fin m, inferInstance, fun i => Opens.comap f (U i), ?_, fun t ht hne => ?_⟩
    · exact (map_iSup (Opens.comap f) U).symm.trans ((congrArg _ hU).trans (map_top _))
    · have h1 : (t.inf fun i => Opens.comap f (U i)) = Opens.comap f (t.inf U) :=
        (map_finset_inf (Opens.comap f) t U).symm
      rw [h1] at hne ⊢
      obtain ⟨x, hx⟩ := hne
      obtain ⟨σ, ⟨e⟩⟩ := hd t ht ⟨f x, hx⟩
      obtain rfl := eq_empty_of_diffeomorph S e
      exact ⟨((preimageDiffeomorph Ψ (t.inf U)).trans e).trans planeDiffeomorph⟩

/-- An oriented manifold of dimension two is a finitary surface. -/
theorem isFinitary_toSurface (M : OrientedMfld 2) : (toSurface.obj M).IsFinitary := by
  obtain ⟨ι, _, U, hU, hd⟩ := M.isFinitary
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => U (e.symm i), (e.symm.iSup_comp (g := U)).trans hU,
    fun t ht hne => ⟨∅, ?_⟩⟩
  have h1 : (t.inf fun i => U (e.symm i)) = (t.map e.symm.toEmbedding).inf U := by
    rw [Finset.inf_map]
    rfl
  have h2 := hd _ (ht.map (f := e.symm.toEmbedding))
  rw [← h1] at h2
  obtain ⟨Φ⟩ := h2 hne
  exact ⟨Φ.trans planeDiffeomorph.symm⟩

/-- An oriented manifold of dimension two has no boundary as a surface. -/
theorem boundaryless_toSurface (M : OrientedMfld 2) :
    BoundarylessManifold (toSurface.obj M).corners (toSurface.obj M) :=
  inferInstanceAs (BoundarylessManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M.carrier)

/-- Every finitary oriented surface without boundary is, up to isomorphism, an oriented manifold of
dimension two. -/
theorem exists_iso_of_isFinitary (S : Surface.{0} false) [BoundarylessManifold S.corners S]
    (h : S.IsFinitary) : ∃ M : OrientedMfld 2, Nonempty (toSurface.obj M ≅ S) := by
  obtain ⟨o, ho⟩ := exists_tangentOrientation_eq (overPlane S h)
    (Manifold.OverVectorSpace.orientation (M := S.carrier) S.orientation)
  obtain ⟨e, -⟩ := Surface.exists_iso_of_oriented S (surfaceOf ⟨overPlane S h, o⟩)
    (Manifold.OverVectorSpace.diffeomorph S.corners S ∞) (by
      have h1 := Manifold.OverVectorSpace.preserves_equiv S.orientation
      rw [← ho] at h1
      exact h1)
  exact ⟨⟨overPlane S h, o⟩, ⟨e.symm⟩⟩

/-- The map of symmetric monoidal ∞-categories takes the oriented manifolds of dimension two to the
finitary surfaces. -/
theorem range_mfldOpToSurface_le :
    SSet.Subcomplex.range mfldOpToSurface ≤ Mfld2Op.finitary.{0} false := by
  rintro Δ _ ⟨x, rfl⟩ v
  rw [← NatTrans.naturality_apply mfldOpToSurface v.op x]
  exact fun i => isFinitary_toSurface _

end SharedLemmasB.SurfaceDiscs
