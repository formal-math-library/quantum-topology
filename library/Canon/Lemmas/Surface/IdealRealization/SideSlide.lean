/-
Sliding the points of one side of the ideal triangle, and smooth triangulations
re-parametrised face by face.
-/
import Canon.Lemmas.QuantumTrace.Reindex.SideExtension
import Canon.Lemmas.Surface.IdealRealization.FaceIsotopy
import Canon.Lemmas.Surface.IdealRealization.RotatedSmooth

/-!
# Sliding a side of the ideal triangle

An increasing diffeomorphism `σ` of the open interval from `0` to `1` moves the points of one
side of the ideal triangle, in the parameter of that side.  This file extends such a motion of
the side `k` to a homeomorphism of the triangle which fixes every point of the two other sides,
keeps every side, and is, read in the plane, smooth with positive Jacobian at every point of
the triangle, the points of the sides included.  For the side `0` this is
`Surface.exists_homeomorph_idealTriangle_of_side`; the two other sides follow by the rotation of
the triangle.

Such maps re-parametrise the faces of a smooth ideal triangulation: composing every face map
with a map of the triangle which is smooth with positive Jacobian in the plane keeps the
triangulation smooth for the same orientation.  Applied to the face of a boundary side, the
slide changes the parametrisation of that side by `σ` and nothing else: the faces, the edges
and the parameters of the points of all the other sides stay the same.

## Main statements

* `Surface.exists_homeomorph_idealTriangle_slide`: the extension of a motion of the side `k`.
* `Surface.IdealTriangulation.IsSmooth.of_planeMap`: re-parametrising the faces by maps of the
  triangle that are smooth with positive Jacobian keeps smoothness and the orientation.
* `Surface.IdealTriangulation.IsSmooth.exists_slide`: a boundary side of a smooth ideal
  triangulation can be re-parametrised by any increasing diffeomorphism of the interval.
-/

open Set Module
open scoped ContDiff Manifold

noncomputable section

namespace Surface

/-- Conjugating a map of the plane by the rotation `Surface.planeRotate` of the plane triangle
does not change its Jacobian determinant: the linear part of the rotation has determinant `1`. -/
theorem det_fderiv_planeRotate_conj {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hG : DifferentiableAt ℝ G (planeRotate (planeRotate p))) :
    (fderiv ℝ (fun q => planeRotate (G (planeRotate (planeRotate q)))) p).det =
      (fderiv ℝ G (planeRotate (planeRotate p))).det := by
  have h12 := (hasFDerivAt_planeRotate (planeRotate p)).comp p (hasFDerivAt_planeRotate p)
  have h3 := (hasFDerivAt_planeRotate _).comp p (hG.hasFDerivAt.comp p h12)
  have hL : planeRotateLinear.toContinuousLinearMap.det = 1 := by
    rw [SideExtension.det_eq]
    simp [planeRotateLinear]
  have h := h3.fderiv
  simp only [Function.comp_def] at h
  rw [h, SideExtension.det_comp_eq, SideExtension.det_comp_eq, SideExtension.det_comp_eq, hL]
  ring

open IdealTriangulation in
/-- **Sliding a side of the ideal triangle.**  Let `σ` be an increasing diffeomorphism of the
open interval from `0` to `1`: a smooth map with positive derivative of the interval onto
itself.  Then there is a homeomorphism `Φ` of the ideal triangle which moves the points of the
side `k` by `σ`, in the parameter `x ↦ x (k + 1)` of that side, which fixes every point of the
two other sides, and which maps every side into itself and its complement into its complement.
Read in the plane through `Surface.planeToTriangle`, `Φ` is a map `G` which is smooth with
positive Jacobian determinant at every point of the plane triangle minus its vertices. -/
theorem exists_homeomorph_idealTriangle_slide (k : Fin 3) {σ : ℝ → ℝ}
    (hσ : ContDiffOn ℝ ∞ σ (Ioo 0 1)) (hσ' : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv σ t)
    (hmaps : MapsTo σ (Ioo 0 1) (Ioo 0 1)) (hsurj : SurjOn σ (Ioo 0 1) (Ioo 0 1)) :
    ∃ (Φ : idealTriangle ≃ₜ idealTriangle)
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 →
        (Φ x : Fin 3 → ℝ) (k + 1) = σ ((x : Fin 3 → ℝ) (k + 1))) ∧
      (∀ x : idealTriangle, (x : Fin 3 → ℝ) k = 0 ∨ (x : Fin 3 → ℝ) (k + 1) = 0 → Φ x = x) ∧
      (∀ (x : idealTriangle) (i : Fin 3), (Φ x : Fin 3 → ℝ) i = 0 ↔ (x : Fin 3 → ℝ) i = 0) ∧
      (∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        planeToTriangle (G p) = Φ ⟨planeToTriangle p, hp⟩) ∧
      ∀ p : EuclideanSpace ℝ (Fin 2), planeToTriangle p ∈ idealTriangle →
        ContDiffAt ℝ ∞ G p ∧ 0 < (fderiv ℝ G p).det := by
  induction k using Fin.induction with
  | zero =>
    obtain ⟨β, g, U, N, hU, hAU, hg, hdet, hβg, hβside, -, -, -, -, hβfix⟩ :=
      exists_homeomorph_idealTriangle_of_side hσ hσ' hmaps hsurj
    -- a point which `β` sends to the side `0` is the point of that side with the same image
    have hback : ∀ x : idealTriangle, (β x : Fin 3 → ℝ) 2 = 0 → (x : Fin 3 → ℝ) 2 = 0 := by
      intro x hx
      have hpos := (idealTriangle_pos_of_side (β x).2 (k := 0) hx).2
      have hlt := idealTriangle_lt_one (β x).2 1
      obtain ⟨s, hs, hsx⟩ := hsurj (show (β x : Fin 3 → ℝ) 1 ∈ Ioo (0 : ℝ) 1 from ⟨hpos, hlt⟩)
      obtain ⟨hy2, hy1⟩ := hβside ⟨![1 - s, s, 0], sideZero_mem hs.1 hs.2⟩ rfl
      have hsum := idealTriangle_sum_three (β x).2
      have hsum' := idealTriangle_sum_three (β ⟨![1 - s, s, 0], sideZero_mem hs.1 hs.2⟩).2
      have hy1' : (β ⟨![1 - s, s, 0], sideZero_mem hs.1 hs.2⟩ : Fin 3 → ℝ) 1 =
          (β x : Fin 3 → ℝ) 1 := hy1.trans hsx
      have he : β ⟨![1 - s, s, 0], sideZero_mem hs.1 hs.2⟩ = β x :=
        idealTriangle_ext (by linarith) hy1' (hy2.trans hx.symm)
      rw [← β.injective he]
      rfl
    refine ⟨β, g, fun x hx => (hβside x hx).2, hβfix, fun x i => ?_, fun p hp => ?_,
      fun p hp => ⟨hg.contDiffAt (hU.mem_nhds (hAU hp)), hdet p (hAU hp)⟩⟩
    · fin_cases i
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [← β.injective (hβfix (β x) (Or.inl h))]
          exact h
        · rw [hβfix x (Or.inl h)]
          exact h
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [← β.injective (hβfix (β x) (Or.inr h))]
          exact h
        · rw [hβfix x (Or.inr h)]
          exact h
      · exact ⟨hback x, fun h => (hβside x h).1⟩
    · have h := hβg ⟨planeToTriangle p, hp⟩
      rw [triangleToPlane_planeToTriangle] at h
      rw [← h, planeToTriangle_triangleToPlane (β _).2]
  | succ i ih =>
    rw [← Fin.coeSucc_eq_succ]
    generalize i.castSucc = k at ih ⊢
    obtain ⟨Φ, G, h1, h2, h3, h4, h5⟩ := ih
    have e1 : ∀ k : Fin 3, k + 2 + 1 = k + 1 + 2 := by decide
    have e2 : ∀ k : Fin 3, k + 1 + 1 + 2 = k + 1 := by decide
    have e3 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
    have e4 : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
    have hmem : ∀ p : EuclideanSpace ℝ (Fin 2), planeToTriangle p ∈ idealTriangle →
        planeToTriangle (planeRotate (planeRotate p)) ∈ idealTriangle := fun p hp =>
      planeRotate_mem (planeRotate_mem hp)
    refine ⟨rotate.symm.trans (Φ.trans rotate),
      fun p => planeRotate (G (planeRotate (planeRotate p))), fun x hx => ?_, fun x hx => ?_,
      fun x i => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · have hy : (rotate.symm x : Fin 3 → ℝ) (k + 2) = 0 := by
        rw [rotate_symm_apply, e1]
        exact hx
      change (rotate (Φ (rotate.symm x)) : Fin 3 → ℝ) (k + 1 + 1) = σ ((x : Fin 3 → ℝ) (k + 1 + 1))
      rw [rotate_apply, e2, h1 _ hy, rotate_symm_apply]
    · change rotate (Φ (rotate.symm x)) = x
      rw [h2 (rotate.symm x) hx, Homeomorph.apply_symm_apply]
    · change (rotate (Φ (rotate.symm x)) : Fin 3 → ℝ) i = 0 ↔ (x : Fin 3 → ℝ) i = 0
      rw [rotate_apply, h3, rotate_symm_apply, e3]
    · have hx : (⟨planeToTriangle (planeRotate (planeRotate p)), hmem p hp⟩ : idealTriangle) =
          rotate.symm ⟨planeToTriangle p, hp⟩ := by
        apply Subtype.ext
        funext i
        change planeToTriangle (planeRotate (planeRotate p)) i = planeToTriangle p (i + 1)
        rw [planeToTriangle_planeRotate, planeToTriangle_planeRotate, e4]
      funext i
      change planeToTriangle (planeRotate (G (planeRotate (planeRotate p)))) i =
        (rotate (Φ (rotate.symm ⟨planeToTriangle p, hp⟩)) : Fin 3 → ℝ) i
      rw [planeToTriangle_planeRotate, h4 _ (hmem p hp), hx, rotate_apply]
    · obtain ⟨hc, hd⟩ := h5 _ (hmem p hp)
      refine ⟨?_, ?_⟩
      · exact contDiff_planeRotate.contDiffAt.comp p
          (hc.comp p (contDiff_planeRotate.comp contDiff_planeRotate).contDiffAt)
      · rw [det_fderiv_planeRotate_conj (hc.differentiableAt (by simp))]
        exact hd

namespace IdealTriangulation

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Re-parametrising the faces keeps smoothness and the orientation.**  Let `T` be an ideal
triangulation that is smooth for the orientation `o`, and let `T'` be an ideal triangulation
whose face maps are those of `T` composed, face by face, with maps `Φ f` of the ideal triangle.
If every `Φ f`, read in the plane through `Surface.planeToTriangle`, is a map `G f` which is
smooth with positive Jacobian determinant at every point of the plane triangle minus its
vertices, then `T'` is smooth for the same orientation. -/
theorem IsSmooth.of_planeMap {o : Manifold.Orientation I S} {T T' : IdealTriangulation S F E}
    (h : T.IsSmooth I o) (Φ : F → idealTriangle → idealTriangle)
    (G : F → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hface : ∀ f x, T'.faceMap f x = T.faceMap f (Φ f x))
    (hG : ∀ f (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      planeToTriangle (G f p) = Φ f ⟨planeToTriangle p, hp⟩)
    (hsm : ∀ f (p : EuclideanSpace ℝ (Fin 2)), planeToTriangle p ∈ idealTriangle →
      ContDiffAt ℝ ∞ (G f) p ∧ 0 < (fderiv ℝ (G f) p).det) : T'.IsSmooth I o := by
  obtain ⟨hfin, hg⟩ := h
  refine ⟨hfin, fun f => ?_⟩
  obtain ⟨g, hgf, hgs, hgb⟩ := hg f
  have hmaps : Set.MapsTo (G f) (planeToTriangle ⁻¹' idealTriangle)
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp => by
    change planeToTriangle (G f p) ∈ idealTriangle
    rw [hG f p hp]
    exact (Φ f _).2
  refine ⟨fun p => g (G f p), fun p hp => ?_, ?_, fun p hp => ?_⟩
  · change g (G f p) = _
    rw [hgf (G f p) (hmaps hp), hface]
    congr 1
    exact Subtype.ext (hG f p hp)
  · exact hgs.comp (fun p hp => (hsm f p hp).1.contMDiffAt.contMDiffWithinAt) hmaps
  · obtain ⟨b, hb, hbo⟩ := hgb (G f p) (hmaps hp)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (planeToTriangle ⁻¹' idealTriangle) p :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp)
    have hgd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
        (planeToTriangle ⁻¹' idealTriangle) (G f p) :=
      (hgs _ (hmaps hp)).mdifferentiableWithinAt (by simp)
    have hτd : DifferentiableAt ℝ (G f) p := (hsm f p hp).1.differentiableAt (by simp)
    obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        D = fderiv ℝ (G f) p := ⟨_, rfl⟩
    have hDdet : 0 < D.det := hD ▸ (hsm f p hp).2
    have hτ : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (G f) (planeToTriangle ⁻¹' idealTriangle) p = D := by
      rw [mfderivWithin_eq_fderivWithin, hτd.fderivWithin (uniqueDiffOn_planeTriangle p hp), hD]
    have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun p => g (G f p))
        (planeToTriangle ⁻¹' idealTriangle) p =
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (planeToTriangle ⁻¹' idealTriangle)
          (G f p)).comp D := by
      rw [← hτ]
      exact mfderivWithin_comp p hgd hτd.mdifferentiableAt.mdifferentiableWithinAt hmaps hu
    -- the matrix of the differential of `G f` in the standard basis of the plane
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    have hM : 0 < M.det := by
      rwa [ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis] at hDdet
    let L : TangentSpace I (g (G f p)) ≃ₗ[ℝ] TangentSpace I (g (G f p)) :=
      Matrix.toLinearEquiv b M hM.ne'.isUnit
    have hL : ∀ i, L (b i) = ∑ j, M j i • b j := fun i => Matrix.toLin_self b b M i
    have hDe : ∀ i : Fin 2, D (EuclideanSpace.single i (1 : ℝ)) =
        ∑ j, M j i • EuclideanSpace.single j (1 : ℝ) := by
      intro i
      ext k
      fin_cases i <;> fin_cases k <;> simp [M, LinearMap.toMatrix_apply]
    have key : ∀ (Ψ : EuclideanSpace ℝ (Fin 2) →L[ℝ] TangentSpace I (g (G f p))) (i : Fin 2),
        Ψ (D (EuclideanSpace.single i (1 : ℝ))) =
          ∑ j, M j i • Ψ (EuclideanSpace.single j (1 : ℝ)) := by
      intro Ψ i
      rw [hDe, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    refine ⟨b.map L, fun i => ?_, ?_⟩
    · rw [Basis.map_apply, hL, hchain]
      exact (Finset.sum_congr rfl fun j _ => congrArg (M j i • ·) (hb j)).trans (key _ i).symm
    · have e : (b.map L).reindex (finCongr hfin.symm) =
          (b.reindex (finCongr hfin.symm)).map L :=
        Basis.eq_of_apply_eq fun i => by simp
      rw [e, Basis.orientation_map, hbo]
      have : FiniteDimensional ℝ (TangentSpace I (g (G f p))) := Module.Finite.of_basis b
      refine (_root_.Orientation.map_eq_iff_det_pos _ L (Fintype.card_fin _)).2 ?_
      change 0 < LinearMap.det (Matrix.toLin b b M)
      rw [LinearMap.det_toLin]
      exact hM

/-- **Sliding a boundary side of a smooth ideal triangulation.**  Let `T` be an ideal
triangulation that is smooth for the orientation `o`, let the side `k₁` of the face `f₁` lie on
a boundary edge, and let `σ` be an increasing diffeomorphism of the open interval from `0` to
`1`.  Then there is an ideal triangulation `T'`, smooth for `o`, with the same faces, sides and
edges, in which the point at the parameter `t` of the side `k₁` of `f₁` is the point which has
the parameter `σ t` on that side in `T`, while the points of all the other sides keep their
parameters. -/
theorem IsSmooth.exists_slide {o : Manifold.Orientation I S} {T : IdealTriangulation S F E}
    (h : T.IsSmooth I o) {f₁ : F} {k₁ : Fin 3} (hb : T.IsBoundaryEdge (T.side f₁ k₁))
    {σ : ℝ → ℝ} (hσ : ContDiffOn ℝ ∞ σ (Ioo 0 1)) (hσ' : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv σ t)
    (hmaps : MapsTo σ (Ioo 0 1) (Ioo 0 1)) (hsurj : SurjOn σ (Ioo 0 1) (Ioo 0 1)) :
    ∃ T' : IdealTriangulation S F E, T'.IsSmooth I o ∧ T'.side = T.side ∧
      (∀ f, T'.faceSet f = T.faceSet f) ∧ (∀ e, T'.edgeSet e = T.edgeSet e) ∧
      (∀ t s, T'.IsSidePoint f₁ k₁ t s → T.IsSidePoint f₁ k₁ (σ t) s) ∧
      ∀ (f : F) (k : Fin 3), (f, k) ≠ (f₁, k₁) →
        ∀ t s, T'.IsSidePoint f k t s ↔ T.IsSidePoint f k t s := by
  classical
  obtain ⟨Φ, G, h1, h2, h3, h4, h5⟩ :=
    exists_homeomorph_idealTriangle_slide k₁ hσ hσ' hmaps hsurj
  -- the slide on the face `f₁`, the identity on the other faces
  let e : F → idealTriangle ≃ₜ idealTriangle := fun f =>
    if f = f₁ then Φ else Homeomorph.refl _
  have he1 : e f₁ = Φ := if_pos rfl
  have he2 : ∀ f, f ≠ f₁ → e f = Homeomorph.refl _ := fun f hf => if_neg hf
  have hzero : ∀ (f : F) (i : Fin 3) (x : idealTriangle),
      (e f x : Fin 3 → ℝ) i = 0 ↔ (x : Fin 3 → ℝ) i = 0 := by
    intro f i x
    by_cases hf : f = f₁
    · subst hf
      rw [he1]
      exact h3 x i
    · rw [he2 f hf]
      rfl
  -- the points of the other sides are fixed
  have hfix : ∀ (f : F) (k : Fin 3) (x : idealTriangle), (f, k) ≠ (f₁, k₁) →
      (x : Fin 3 → ℝ) (k + 2) = 0 → e f x = x := by
    intro f k x hne hx
    by_cases hf : f = f₁
    · subst hf
      rw [he1]
      have hk : k ≠ k₁ := fun hk => hne (by rw [hk])
      have key : ∀ k k₁ : Fin 3, k ≠ k₁ → k + 2 = k₁ ∨ k + 2 = k₁ + 1 := by decide
      refine h2 x ?_
      rcases key k k₁ hk with h | h
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
    · rw [he2 f hf]
      rfl
  -- the slide respects the gluing: a glued side is not the boundary side
  have hglue : ∀ p q : (_ : F) × idealTriangle, SideGlued T.side p q →
      SideGlued T.side ⟨p.1, e p.1 p.2⟩ ⟨q.1, e q.1 q.2⟩ := by
    rintro ⟨f, x⟩ ⟨g, y⟩ ⟨k, l, hne, hs, hx, hy, h1', h2'⟩
    obtain ⟨p₀, -, huniq⟩ := hb
    have hfk : (f, k) ≠ (f₁, k₁) := by
      intro hfk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfk
      exact hne ((huniq (f, k) rfl).trans (huniq (g, l) hs.symm).symm)
    have hgl : (g, l) ≠ (f₁, k₁) := by
      intro hgl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgl
      exact hne ((huniq (f, k) hs).trans (huniq (g, l) rfl).symm)
    change SideGlued T.side ⟨f, e f x⟩ ⟨g, e g y⟩
    rw [hfix f k x hfk hx, hfix g l y hgl hy]
    exact ⟨k, l, hne, hs, hx, hy, h1', h2'⟩
  have hglue' : ∀ p q : (_ : F) × idealTriangle, SideGlued T.side p q →
      SideGlued T.side ⟨p.1, (e p.1).symm p.2⟩ ⟨q.1, (e q.1).symm q.2⟩ := fun p q hpq =>
    IdealRealization.sideGlued_symm_apply T.sideLeTwo (fun f => (e f).toEquiv)
      (fun f k x hx => (hzero f k x).1 hx) hglue hpq
  let T' : IdealTriangulation S F E :=
    { side := T.side
      finite_faces := T.finite_faces
      side_surjective := T.side_surjective
      side_le_two := T.side_le_two
      toHomeomorph := (IdealRealization.faceHomeomorph e hglue hglue').trans T.toHomeomorph }
  have hface : ∀ f x, T'.faceMap f x = T.faceMap f (e f x) := fun f x => rfl
  refine ⟨T', ?_, rfl, fun f => ?_, fun e' => ?_, ?_, fun f k hne t s => ?_⟩
  · refine h.of_planeMap (fun f => e f) (fun f => if f = f₁ then G else id) hface ?_ ?_
    · intro f p hp
      by_cases hf : f = f₁
      · subst hf
        rw [if_pos rfl, he1]
        exact h4 p hp
      · rw [if_neg hf, he2 f hf]
        rfl
    · intro f p hp
      by_cases hf : f = f₁
      · rw [if_pos hf]
        exact h5 p hp
      · rw [if_neg hf]
        refine ⟨contDiffAt_id, ?_⟩
        rw [fderiv_id, ContinuousLinearMap.det]
        simp
  · ext s
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e f x, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(e f).symm y, by rw [hface, Homeomorph.apply_symm_apply]⟩
  · ext s
    constructor
    · rintro ⟨f, k, x, he', hx, rfl⟩
      exact ⟨f, k, e f x, he', (hzero f _ x).2 hx, rfl⟩
    · rintro ⟨f, k, y, he', hy, rfl⟩
      refine ⟨f, k, (e f).symm y, he', (hzero f _ _).1 ?_, ?_⟩
      · rw [Homeomorph.apply_symm_apply]
        exact hy
      · rw [hface, Homeomorph.apply_symm_apply]
  · rintro t s ⟨x, hx2, hx1, rfl⟩
    refine ⟨Φ x, (h3 x _).2 hx2, ?_, ?_⟩
    · rw [h1 x hx2, hx1]
    · rw [hface, he1]
  · constructor
    · rintro ⟨x, hx2, hx1, rfl⟩
      exact ⟨x, hx2, hx1, by rw [hface, hfix f k x hne hx2]⟩
    · rintro ⟨x, hx2, hx1, rfl⟩
      exact ⟨x, hx2, hx1, by rw [hface, hfix f k x hne hx2]⟩

end IdealTriangulation

end Surface
