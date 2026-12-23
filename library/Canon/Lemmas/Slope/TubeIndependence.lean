/-
The boundary slopes of a knot of the 3-sphere do not depend on the tubular neighbourhood.
-/
import Canon.Slope.BoundarySlope
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TorusCoordDegree
import Canon.Lemmas.Knot.TorusCoordHomology
import Canon.Lemmas.Knot.TubeUniqueHomotopy
import Canon.Lemmas.Manifold3.EssentialSurfaceImage
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Lemmas.Slope.SlopeCurveLoop
import Canon.Lemmas.Slope.SlopeCurveOfLoop

/-!
# Boundary slopes do not depend on the tube

The boundary slopes of a knot are read in the exterior of a tube that is zero-framed and
preserves orientation.  For a knot of the 3-sphere the choice of the tube does not matter.

Let `T` and `T'` be two such tubes.  There is a homeomorphism `h` of the sphere that fixes the
knot, carries the exterior and the boundary torus of `T` onto those of `T'`, and moves the
closed curves of the boundary torus by homotopies in the complement of the knot
(`Knot.Tube.exists_homeomorph_image_eq_homotopic`).  A curve of slope `p/q` on the boundary
torus of `T` goes `q` times along the knot and `p` times around it.  The first number is kept by
`h` because `h` fixes the knot and carries the solid torus of `T` onto that of `T'`
(`Knot.Tube.degree_fst_eq_of_apply_eq`).  The second is the class of the curve in the first
homology of the complement, where the meridians of the two tubes agree and their parallels
vanish (`Knot.Tube.degree_snd_eq_of_homotopic`).  So `h` carries curves of slope `p/q` to curves
of slope `p/q`, and the surfaces of boundary slope `p/q` in the exterior of `T` to surfaces of
boundary slope `p/q` in the exterior of `T'`, essential ones to essential ones.

## Main statements

* `Knot.Tube.IsSlopeCurve.image_of_homotopic`: the slope of the image of a curve.
* `Knot.Tube.HasSlopeCurves.eq_zero_of_nullhomologous`: boundary curves that are null-homologous
  in the complement of the knot have slope `0`.
* `Knot.Tube.exists_homeomorph_exterior_hasBoundarySlope`: the exteriors of two canonical tubes
  are homeomorphic by a map that keeps the boundary slopes of the surfaces.
* `Knot.Tube.IsSlopeSurface.exists_of_tube`: an essential surface of boundary slope `p/q` in the
  exterior of one canonical tube gives one in the exterior of any other.
* `Knot.Tube.hasBoundarySlope_preimage_iff_of_solidTorus_eq`: two canonical tubes with the same
  solid torus give the same boundary slopes to the surfaces of their exterior.
* `Knot.isBoundarySlope_iff_forall_tube`: `a/b` is a boundary slope of a knot of the 3-sphere
  exactly when every canonical tube carries an essential surface of that slope.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The slope of a curve does not depend on the tube.**  In the 3-sphere, let `T` and `T'` be
zero-framed tubes of a link that preserve the same orientation, and let `h` be a homeomorphism
of the sphere that fixes the `i`-th component pointwise, carries the `i`-th solid torus and
boundary torus of `T` onto those of `T'`, and moves the closed curves of the boundary torus by
homotopies in the complement of the component.  Then `h` carries simple closed curves of slope
`p/q` on the boundary torus of `T` to simple closed curves of slope `p/q` on that of `T'`. -/
theorem IsSlopeCurve.image_of_homotopic {T T' : Tube L}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o) (h0 : T.IsZeroFramed)
    (h0' : T'.IsZeroFramed) {i : Fin n}
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hfix : ∀ t, h (L i t) = L i t)
    (hsolid : h '' (T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
      T' i '' (univ ×ˢ closedBall (0 : ℂ) 1))
    (hbd : h '' T.boundaryTorus i = T'.boundaryTorus i)
    (hhom : ∀ c c' : C(Circle, ↥(Set.range (L i))ᶜ),
      (∀ z, (c z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus i) →
      (∀ z, (c' z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = h (c z)) → c'.Homotopic c)
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {p q : ℤ}
    (hC : T.IsSlopeCurve i C p q) : T'.IsSlopeCurve i (h '' C) p q := by
  obtain ⟨γ, hγinj, hγC, hγq, hγp⟩ := hC.exists_loop
  -- the angular coordinates of `T'` are an embedding of the torus
  have hemb : Topology.IsEmbedding (T'.torusCoord i) :=
    ((T'.torusCoord i).continuous.isClosedEmbedding (T'.injective_torusCoord i)).isEmbedding
  -- the image curve, read in the angular coordinates of `T'`
  have hex : ∀ z : Circle, ∃ x : Circle × Circle,
      (T'.torusCoord i x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        h (T.torusCoord i (γ z)) := by
    intro z
    have h1 : h (T.torusCoord i (γ z)) ∈ T'.boundaryTorus i := by
      rw [← hbd]
      refine mem_image_of_mem h ?_
      rw [← T.range_coe_torusCoord i]
      exact mem_range_self _
    rw [← T'.range_coe_torusCoord i] at h1
    exact h1
  choose g hg using hex
  have hnot : ∀ z : Circle, h (T.torusCoord i (γ z)) ∈ (Set.range (L i))ᶜ := fun z => by
    rw [← hg z]
    exact (T'.torusCoord i (g z)).2
  have hgc : Continuous g := by
    rw [hemb.continuous_iff]
    have h1 : ⇑(T'.torusCoord i) ∘ g =
        fun z => (⟨h (T.torusCoord i (γ z)), hnot z⟩ : ↥(Set.range (L i))ᶜ) :=
      funext fun z => Subtype.ext (hg z)
    rw [h1]
    exact Continuous.subtype_mk (h.continuous.comp
      (continuous_subtype_val.comp ((T.torusCoord i).continuous.comp γ.continuous))) _
  let γ' : C(Circle, Circle × Circle) := ⟨g, hgc⟩
  have hγ' : ∀ z, h (T i (Complex.arg ((γ z).1 : ℂ), ((γ z).2 : ℂ))) =
      T' i (Complex.arg ((γ' z).1 : ℂ), ((γ' z).2 : ℂ)) := fun z => (hg z).symm
  have hγ'inj : Function.Injective γ' := by
    intro z z' hzz
    have h1 : h (T.torusCoord i (γ z)) = h (T.torusCoord i (γ z')) := by
      rw [← hg z, ← hg z']
      exact congrArg (fun x => (T'.torusCoord i x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) hzz
    exact hγinj (T.injective_torusCoord i (Subtype.ext (h.injective h1)))
  have hq' : Circle.degree (ContinuousMap.fst.comp γ') = q := by
    rw [← hγq]
    refine degree_fst_eq_of_apply_eq T T' i h.continuous hfix (fun t w hw => ?_) γ γ' hγ'
    have h1 : h (T i (t, w)) ∈ T' i '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
      rw [← hsolid]
      exact mem_image_of_mem h ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
    exact image_subset_range _ _ h1
  have hp' : Circle.degree (ContinuousMap.snd.comp γ') = p := by
    rw [← hγp]
    refine degree_snd_eq_of_homotopic T T' hT hT' h0 h0' i γ γ' (hhom _ _ (fun z => ?_) hg)
    rw [← T.range_coe_torusCoord i]
    exact mem_range_self _
  have key := T'.isSlopeCurve_of_loop i hC.isCoprime γ' hγ'inj hq' hp'
  have hset : h '' C = range fun u : Circle =>
      T' i (Complex.arg ((γ' u).1 : ℂ), ((γ' u).2 : ℂ)) := by
    rw [← hγC]
    ext y
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, (hγ' u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u, rfl⟩, hγ' u⟩
  rw [hset]
  exact key

/-- A homeomorphism of the 3-sphere as in `Knot.Tube.IsSlopeCurve.image_of_homotopic`, for the
zero-framed tubes `T` and `T'` of a knot that preserve the same orientation, carries a set that
meets the boundary torus of `T` in curves of slope `p/q` to a set that meets the boundary torus
of `T'` in curves of slope `p/q`. -/
theorem HasSlopeCurves.image_of_homotopic
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T T' : Tube K}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o) (h0 : T.IsZeroFramed)
    (h0' : T'.IsZeroFramed)
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hfix : ∀ t, h (K 0 t) = K 0 t)
    (hsolid : h '' (T 0 '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
      T' 0 '' (univ ×ˢ closedBall (0 : ℂ) 1))
    (hbd : h '' T.boundaryTorus 0 = T'.boundaryTorus 0)
    (hhom : ∀ c c' : C(Circle, ↥(Set.range (K 0))ᶜ),
      (∀ z, (c z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus 0) →
      (∀ z, (c' z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = h (c z)) → c'.Homotopic c)
    {D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {p q : ℤ}
    (hD : T.HasSlopeCurves D p q) : T'.HasSlopeCurves (h '' D) p q := by
  obtain ⟨hne, hall⟩ := hD
  have hint : h '' D ∩ T'.boundaryTorus 0 = h '' (D ∩ T.boundaryTorus 0) := by
    rw [← hbd, image_inter h.injective]
  rw [HasSlopeCurves, hint]
  refine ⟨hne.image h, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← h.image_connectedComponentIn hx]
  exact IsSlopeCurve.image_of_homotopic hT hT' h0 h0' h hfix hsolid hbd hhom (hall x hx)

/-- **Boundary curves that are null-homologous in the complement have slope `0`.**  In the
3-sphere, let a set meet the boundary torus of a zero-framed tube of a knot in curves of slope
`p/q`.  If every closed curve of the intersection is null-homologous in the complement of the
knot, that is, if the elements of the fundamental groups of the complement that represent it
have trivial class in the abelianised group, then `p = 0`: the curves do not turn around the
meridian. -/
theorem HasSlopeCurves.eq_zero_of_nullhomologous
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    (h0 : T.IsZeroFramed) {D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {p q : ℤ}
    (hD : T.HasSlopeCurves D p q)
    (hnull : ∀ c : C(Circle, ↥(Set.range (K 0))ᶜ),
      (∀ z, (c z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ D ∩ T.boundaryTorus 0) →
        ∀ (x : ↥(Set.range (K 0))ᶜ) (g : FundamentalGroup ↥(Set.range (K 0))ᶜ x),
          FundamentalGroup.RepresentsLoop g c → Abelianization.of g = 1) : p = 0 := by
  obtain ⟨⟨x, hx⟩, hall⟩ := hD
  obtain ⟨γ, -, hγC, -, hγp⟩ := (hall x hx).exists_loop
  have hsub : ∀ z, (((T.torusCoord 0).comp γ) z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      D ∩ T.boundaryTorus 0 := fun z =>
    connectedComponentIn_subset _ _ (hγC ▸ mem_range_self z)
  have h1 := hnull _ hsub _ _ (T.representsLoop_framingLoop 0 γ)
  rw [T.fromPath_framingLoop 0 (T.coe_framingBase' 0) (T.parallelLoop 0) (T.meridianLoop 0)
    (fun _ => rfl) (fun _ => rfl), map_mul, map_zpow, map_zpow] at h1
  change T.parallelHomology 0 ^ _ * T.meridianHomology 0 ^ _ = 1 at h1
  rw [h0 0, one_zpow, one_mul] at h1
  have h3 := T.meridianHomology_zpow_injective_sphere 0 (h1.trans (zpow_zero _).symm)
  rw [hγp] at h3
  exact h3

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **The boundary slope of a surface does not depend on the tube.**  Let `T` and `T'` be
zero-framed tubes of a knot of the 3-sphere that preserve the orientation `o`.  There is a
homeomorphism of the exterior of `T` onto the exterior of `T'`, the restriction of a
homeomorphism of the sphere that fixes the knot, which carries every surface of boundary slope
`p/q` to a surface of boundary slope `p/q`, and essential surfaces to essential surfaces. -/
theorem exists_homeomorph_exterior_hasBoundarySlope {T T' : Tube K} (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation o) (h0' : T'.IsZeroFramed) (hT' : T'.PreservesOrientation o) :
    ∃ e : ↥T.exterior ≃ₜ ↥T'.exterior, ∀ S : Set ↥T.exterior,
      (Manifold3.IsEssentialSurface S → Manifold3.IsEssentialSurface (e '' S)) ∧
        ∀ p q : ℤ, T.HasBoundarySlope o S p q → T'.HasBoundarySlope o (e '' S) p q := by
  obtain ⟨h, hfix, hsolid, -, -, hext, hbd, hhom⟩ := exists_homeomorph_image_eq_homotopic T T'
  let e : ↥T.exterior ≃ₜ ↥T'.exterior := (h.image T.exterior).trans (Homeomorph.setCongr hext)
  have he : ∀ x : ↥T.exterior, (e x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = h x :=
    fun _ => rfl
  have hval : ∀ S : Set ↥T.exterior, Subtype.val '' (e '' S) = h '' (Subtype.val '' S) := by
    intro S
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, ⟨x, hx, rfl⟩, (he x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, he x⟩
  refine ⟨e, fun S => ⟨fun hS => hS.image e, fun p q hS => ?_⟩⟩
  refine ⟨h0', hT', hS.isProperSubmanifold.image_homeomorph e, ?_⟩
  rw [hval]
  exact hS.hasSlopeCurves.image_of_homotopic hT hT' h0 h0' h (hfix 0) (hsolid 0) (hbd 0) (hhom 0)

/-- **The boundary slopes of the essential surfaces do not depend on the tube.**  Let `T` and
`T'` be zero-framed tubes of a knot of the 3-sphere that preserve the orientation `o`.  If the
exterior of `T` contains an essential surface of boundary slope `p/q`, so does the exterior of
`T'`. -/
theorem IsSlopeSurface.exists_of_tube {T T' : Tube K} (h0' : T'.IsZeroFramed)
    (hT' : T'.PreservesOrientation o) {S : Set ↥T.exterior} {p q : ℤ}
    (hS : T.IsSlopeSurface o S p q) : ∃ S' : Set ↥T'.exterior, T'.IsSlopeSurface o S' p q := by
  obtain ⟨e, he⟩ := exists_homeomorph_exterior_hasBoundarySlope hS.isZeroFramed
    hS.preservesOrientation h0' hT'
  exact ⟨e '' S, (he S).1 hS.isEssentialSurface, (he S).2 p q hS.hasBoundarySlope⟩

/-- **The boundary slope of a surface does not depend on the parametrization of the tube.**  Let
`T` and `T'` be zero-framed tubes of a knot of the 3-sphere that preserve the orientation `o` and
have the same solid torus.  Then they have the same exterior, and a subset of the sphere cuts
out of it a surface of boundary slope `p/q` with respect to `T` exactly when it does so with
respect to `T'`. -/
theorem hasBoundarySlope_preimage_iff_of_solidTorus_eq {T T' : Tube K} (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation o) (h0' : T'.IsZeroFramed) (hT' : T'.PreservesOrientation o)
    (hsolid : T 0 '' (univ ×ˢ closedBall (0 : ℂ) 1) = T' 0 '' (univ ×ˢ closedBall (0 : ℂ) 1))
    (D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (p q : ℤ) :
    T.HasBoundarySlope o (Subtype.val ⁻¹' D) p q ↔
      T'.HasBoundarySlope o (Subtype.val ⁻¹' D) p q := by
  have key : ∀ {A B : Tube K}, A.IsZeroFramed → A.PreservesOrientation o → B.IsZeroFramed →
      B.PreservesOrientation o →
      A 0 '' (univ ×ˢ closedBall (0 : ℂ) 1) = B 0 '' (univ ×ˢ closedBall (0 : ℂ) 1) →
      A.HasBoundarySlope o (Subtype.val ⁻¹' D) p q →
        B.HasBoundarySlope o (Subtype.val ⁻¹' D) p q := by
    intro A B hA0 hA hB0 hB hAB hS
    have hs : ∀ i, (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ''
        (A i '' (univ ×ˢ closedBall (0 : ℂ) 1)) = B i '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
      intro i
      rw [Subsingleton.elim i 0]
      simpa using hAB
    obtain ⟨-, -, hext, hbd⟩ := image_eq_of_image_solidTorus_eq _ hs
    have hext' : A.exterior = B.exterior := by simpa using hext
    have hbd' : A.boundaryTorus 0 = B.boundaryTorus 0 := by simpa using hbd 0
    have hproper : ∀ s s' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), s = s' →
        TopManifold.IsProperSubmanifold 3 2 (Subtype.val ⁻¹' D : Set ↥s) →
          TopManifold.IsProperSubmanifold 3 2 (Subtype.val ⁻¹' D : Set ↥s') := by
      rintro s _ rfl hs
      exact hs
    refine ⟨hB0, hB, hproper _ _ hext' hS.isProperSubmanifold, ?_⟩
    have h1 := hS.hasSlopeCurves.image_of_homotopic hA hB hA0 hB0 (Homeomorph.refl _)
      (fun _ => rfl) (by simpa using hAB) (by simpa using hbd') (fun c c' _ hcc' => by
        have : c' = c := ContinuousMap.ext fun z => Subtype.ext (hcc' z)
        rw [this])
    rw [Subtype.image_preimage_coe] at h1 ⊢
    rw [← hext']
    simpa using h1
  exact ⟨key h0 hT h0' hT' hsolid, key h0' hT' h0 hT hsolid.symm⟩

end Knot.Tube

namespace Knot

/-- **The boundary slopes of a knot of the 3-sphere can be read in any canonical tube.**  The
ratio `a/b` is a boundary slope of the knot `K` if and only if `a`, `b` are not both zero and
the exterior of every zero-framed tube of `K` that preserves the orientation contains an
essential surface of boundary slope `p/q`, for a pair `(p, q)` of coprime integers proportional
to `(a, b)`. -/
theorem isBoundarySlope_iff_forall_tube
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (a b : ℤ) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K a b ↔
      (a ≠ 0 ∨ b ≠ 0) ∧ ∀ T : Tube K, T.IsZeroFramed →
        T.PreservesOrientation (Manifold.sphereOrientation 3) →
          ∃ p q : ℤ, IsCoprime p q ∧ a * q = b * p ∧ ∃ S : Set ↥T.exterior,
            T.IsSlopeSurface (Manifold.sphereOrientation 3) S p q := by
  constructor
  · rintro ⟨hab, p, q, hco, hpq, T, S, hS⟩
    exact ⟨hab, fun T' h0' hT' => ⟨p, q, hco, hpq, hS.exists_of_tube h0' hT'⟩⟩
  · rintro ⟨hab, hall⟩
    obtain ⟨T, h0, hT, -⟩ :=
      Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (subset_univ _)
    obtain ⟨p, q, hco, hpq, S, hS⟩ := hall T h0 hT
    exact ⟨hab, p, q, hco, hpq, T, S, hS⟩

end Knot
