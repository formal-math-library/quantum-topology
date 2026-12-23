/-
Smoothness of an ideal triangulation of an open subset whose faces are sub-triangles of the
faces of a smooth ideal triangulation.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Surface.IdealRealization.Chart
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Surface.IdealTriangulation.Smooth

/-!
# Smooth triangulations of open subsets by sub-triangles

A smooth ideal triangulation asks each face, read in the plane, to be smooth up to its sides
with a positively oriented differential (`Surface.IdealTriangulation.IsSmooth`); nothing is
asked across the edges.  So a face may be replaced by smaller triangles: if every face of an
ideal triangulation `T'` of an open subset `U` of the surface is a face of a smooth ideal
triangulation `T` of the surface after a map of the triangle into itself which, read in the
plane, is smooth with positive Jacobian determinant, then `T'` is smooth.

## Main statements

* `Surface.IdealTriangulation.exists_basis_comp_of_det_pos`: a positively oriented frame stays
  one after a plane map of positive Jacobian determinant.
* `Surface.IdealTriangulation.exists_basis_opens_of_coe_eq`: a positively oriented frame of a
  map into an open subset, from one of the same map into the surface.
* `Surface.IdealTriangulation.IsSmooth.of_coe_faceMap_eq`: the criterion for triangulations of
  open subsets.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
/-- **A positively oriented frame stays one after a plane map of positive Jacobian.**  Let `g`
be a map from the plane to `S` which is differentiable within the set `D` at `G p`, and whose
differential there sends the standard basis of the plane to a basis of the tangent space with
the orientation `θ`.  Let `G` be a map of the plane to itself which maps `D` to `D` and is
differentiable at `p` with positive Jacobian determinant.  Then the differential of `g ∘ G`
within `D` at `p` sends the standard basis to a basis with the orientation `θ`. -/
theorem exists_basis_comp_of_det_pos {g : EuclideanSpace ℝ (Fin 2) → S}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {D : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (hu : UniqueDiffWithinAt ℝ D p) (hmaps : Set.MapsTo G D D)
    (hgd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g D (G p))
    (hGd : DifferentiableAt ℝ G p) (hdet : 0 < (fderiv ℝ G p).det)
    (hdim : finrank ℝ E' = 2)
    {θ : Orientation ℝ (TangentSpace I (g (G p))) (Fin (finrank ℝ E'))}
    (hb : ∃ b : Basis (Fin 2) ℝ (TangentSpace I (g (G p))),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g D (G p)
        (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr hdim.symm)).orientation = θ) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace I (g (G p))),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun q => g (G q)) D p
        (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr hdim.symm)).orientation = θ := by
  obtain ⟨b, hb, hbo⟩ := hb
  set Λ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fderiv ℝ G p with hΛ
  set d : EuclideanSpace ℝ (Fin 2) →L[ℝ] TangentSpace I (g (G p)) :=
    mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g D (G p) with hd
  have hτ : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) G D p =
      Λ := by
    rw [mfderivWithin_eq_fderivWithin, hGd.fderivWithin hu]
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun q => g (G q)) D p =
      d.comp Λ := by
    rw [← hτ]
    exact mfderivWithin_comp p hgd hGd.mdifferentiableAt.mdifferentiableWithinAt hmaps
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
  -- the differential of `g`, as a linear equivalence from the plane to the tangent space
  let e₂ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have he₂ : ∀ i, e₂ i = EuclideanSpace.single i (1 : ℝ) := fun i => by
    simp [e₂]
  let δ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace I (g (G p)) := e₂.equiv b (Equiv.refl _)
  have hδ : ∀ v, δ v = d v := by
    intro v
    have h : (δ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] TangentSpace I (g (G p))) =
        (d : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] TangentSpace I (g (G p))) := by
      refine e₂.ext fun i => ?_
      change δ (e₂ i) = d (e₂ i)
      rw [Basis.equiv_apply, Equiv.refl_apply, hb i, he₂]
      rfl
    exact LinearMap.congr_fun h v
  let Λe : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.equivOfDetNeZero (Λ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      hdet.ne'
  have hΛe : ∀ v, Λe v = Λ v := fun v => rfl
  let L : TangentSpace I (g (G p)) ≃ₗ[ℝ] TangentSpace I (g (G p)) := (δ.symm.trans Λe).trans δ
  refine ⟨b.map L, fun i => ?_, ?_⟩
  · rw [Basis.map_apply, hchain]
    change δ (Λe (δ.symm (b i))) = d (Λ (EuclideanSpace.single i (1 : ℝ)))
    have : δ.symm (b i) = EuclideanSpace.single i (1 : ℝ) := by
      rw [LinearEquiv.symm_apply_eq, ← he₂, Basis.equiv_apply, Equiv.refl_apply]
    rw [this, hΛe, hδ]
  · have e : (b.map L).reindex (finCongr hdim.symm) =
        (b.reindex (finCongr hdim.symm)).map L :=
      Basis.eq_of_apply_eq fun i => by simp
    rw [e, Basis.orientation_map, hbo]
    have : FiniteDimensional ℝ (TangentSpace I (g (G p))) := Module.Finite.of_basis b
    refine (_root_.Orientation.map_eq_iff_det_pos _ L (Fintype.card_fin _)).2 ?_
    have hL : (L : TangentSpace I (g (G p)) →ₗ[ℝ] TangentSpace I (g (G p))) =
        (δ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] TangentSpace I (g (G p))) ∘ₗ
          (Λ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
          (δ.symm : TangentSpace I (g (G p)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl
    rw [hL, LinearMap.det_conj]
    exact hdet

/-- **A positively oriented frame of a map into an open subset.**  Let `U` be an open subset of
the oriented manifold `S`, with an orientation `o'` which the inclusion carries to the
orientation `o` of `S`.  Let `φ'` be a map from the plane to `U`, differentiable within `D` at
`p`, which agrees on `D` with a map `φ` into `S` whose differential within `D` at `p` sends the
standard basis to a basis positively oriented for `o`.  Then the differential of `φ'` within `D`
at `p` sends the standard basis to a basis positively oriented for `o'`. -/
theorem exists_basis_opens_of_coe_eq {U : TopologicalSpace.Opens S}
    {o : Manifold.Orientation I S} {o' : Manifold.Orientation I U}
    (ho' : o'.Preserves o (Subtype.val : U → S)) {φ' : EuclideanSpace ℝ (Fin 2) → U}
    {φ : EuclideanSpace ℝ (Fin 2) → S} {D : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ D) (hu : UniqueDiffWithinAt ℝ D p)
    (hφ' : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I φ' D p)
    (heq : ∀ q ∈ D, (φ' q : S) = φ q) (hdim : finrank ℝ E' = 2)
    (hb : ∃ b : Basis (Fin 2) ℝ (TangentSpace I (φ p)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I φ D p
        (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr hdim.symm)).orientation = o.toFun (φ p)) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace I (φ' p)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I φ' D p
        (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr hdim.symm)).orientation = o'.toFun (φ' p) := by
  obtain ⟨b, hb, hbo⟩ := hb
  obtain ⟨A, hA, hAo⟩ := (Manifold.Orientation.preserves_iff o' o Subtype.val).1 ho' (φ' p)
  -- the tangent spaces of `S` at `φ p` and at the point `φ' p` are the same space
  let B : TangentSpace I (φ p) ≃ₗ[ℝ] TangentSpace I (φ' p) := A.symm
  have hval : MDifferentiableAt I I (Subtype.val : U → S) (φ' p) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (Subtype.val ∘ φ') D p =
      (mfderiv I I (Subtype.val : U → S) (φ' p)).comp
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I φ' D p) :=
    mfderiv_comp_mfderivWithin p hval hφ' (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
  have hcongr : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (Subtype.val ∘ φ') D p =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I φ D p :=
    mfderivWithin_congr (fun q hq => heq q hq) (heq p hp)
  have hor : ∀ s s' : S, s = s' →
      (o.toFun s : Orientation ℝ E' (Fin (finrank ℝ E'))) = o.toFun s' := by
    rintro s _ rfl
    rfl
  refine ⟨b.map B, fun i => ?_, ?_⟩
  · have hcomb : (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I φ D p :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] E') =
        (mfderiv I I (Subtype.val : U → S) (φ' p) : E' →L[ℝ] E').comp
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I φ' D p :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] E') := hcongr.symm.trans hchain
    have key := DFunLike.congr_fun hcomb (EuclideanSpace.single i (1 : ℝ))
    rw [Basis.map_apply, hb i]
    exact (LinearEquiv.symm_apply_eq A).2 (key.trans (hA _).symm)
  · have e : (b.map B).reindex (finCongr hdim.symm) =
        (b.reindex (finCongr hdim.symm)).map B :=
      Basis.eq_of_apply_eq fun i => by simp
    rw [e, Basis.orientation_map, hbo]
    change _root_.Orientation.map (Fin (finrank ℝ E')) A.symm (o.toFun (φ p)) = _
    rw [hor (φ p) (φ' p : S) (heq p hp).symm, ← hAo, ← _root_.Orientation.map_symm]
    exact (_root_.Orientation.map (Fin (finrank ℝ E')) A).symm_apply_apply _

/-- **A triangulation of an open subset by sub-triangles of the faces is smooth.**  Let `T` be
a smooth ideal triangulation of the oriented surface `S`, and `T'` an ideal triangulation of an
open subset `U` of `S`, oriented so that the inclusion preserves the orientations.  Suppose that
every face `f` of `T'` is, as a map into `S`, the face `β f` of `T` after a map `Φ f` of the
ideal triangle into itself, and that `Φ f` is read in the plane, through
`Surface.planeToTriangle`, by a map `G f` of the plane which is smooth with positive Jacobian
determinant at every point of the plane triangle minus its vertices.  Then `T'` is smooth. -/
theorem IsSmooth.of_coe_faceMap_eq {U : TopologicalSpace.Opens S} {o : Manifold.Orientation I S}
    {o' : Manifold.Orientation I U} (ho' : o'.Preserves o (Subtype.val : U → S))
    {T : IdealTriangulation S F E} (h : T.IsSmooth I o) {F₁ E₁ : Type*}
    {T' : IdealTriangulation U F₁ E₁} (β : F₁ → F) (Φ : F₁ → idealTriangle → idealTriangle)
    (G : F₁ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hface : ∀ f x, (T'.faceMap f x : S) = T.faceMap (β f) (Φ f x))
    (hG : ∀ f (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      planeToTriangle (G f p) = Φ f ⟨planeToTriangle p, hp⟩)
    (hsm : ∀ f (p : EuclideanSpace ℝ (Fin 2)), planeToTriangle p ∈ idealTriangle →
      ContDiffAt ℝ ∞ (G f) p ∧ 0 < (fderiv ℝ (G f) p).det) :
    T'.IsSmooth I o' := by
  classical
  obtain ⟨hdim, hg⟩ := h
  refine ⟨hdim, fun f => ?_⟩
  obtain ⟨g, hgf, hgs, hgb⟩ := hg (β f)
  have hmaps : Set.MapsTo (G f) (planeToTriangle ⁻¹' idealTriangle)
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp => by
    change planeToTriangle (G f p) ∈ idealTriangle
    rw [hG f p hp]
    exact (Φ f _).2
  -- the face of `T'` read in the plane
  let g' : EuclideanSpace ℝ (Fin 2) → U := fun p =>
    if hp : planeToTriangle p ∈ idealTriangle then T'.faceMap f ⟨planeToTriangle p, hp⟩
    else T'.faceMap f IdealRealization.centre
  have hg' : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      g' p = T'.faceMap f ⟨planeToTriangle p, hp⟩ := fun p hp => dif_pos hp
  have hval : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, (g' p : S) = g (G f p) := by
    intro p hp
    rw [hg' p hp, hface, hgf (G f p) (hmaps hp)]
    congr 1
    exact Subtype.ext (hG f p hp).symm
  have hGs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (G f)
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp =>
    (hsm f p hp).1.contMDiffAt.contMDiffWithinAt
  have hcomp : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ (fun p => g (G f p))
      (planeToTriangle ⁻¹' idealTriangle) := hgs.comp hGs hmaps
  have hsm' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g'
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U g' _ p).1
      ((hcomp p hp).congr (fun q hq => hval q hq) (hval p hp))
  refine ⟨g', hg', hsm', fun p hp => ?_⟩
  have hu := uniqueDiffOn_planeTriangle p hp
  exact exists_basis_opens_of_coe_eq ho' hp hu ((hsm' p hp).mdifferentiableWithinAt (by simp))
    hval hdim (exists_basis_comp_of_det_pos hu hmaps
      ((hgs _ (hmaps hp)).mdifferentiableWithinAt (by simp))
      ((hsm f p hp).1.differentiableAt (by simp)) (hsm f p hp).2 hdim (hgb (G f p) (hmaps hp)))

end IdealTriangulation

end Surface
