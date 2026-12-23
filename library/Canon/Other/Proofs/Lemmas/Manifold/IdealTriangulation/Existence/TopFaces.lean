import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.TriangleBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscParam
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PlaneWindow
import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation

/-!
# Ideal triangulations from topological faces

Smooth edges and continuous characteristic maps of the triangle, injective inside and of either
orientation, that cut a marked surface as an ideal triangulation does give one with the same
edges: each face is smoothed inside without changing it on the sides, and turned over if needed.

## Main results

* `Canon.exists_idealTriangulation_of_topFaces`
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {S : MarkedSurface}

/-- A topological triangle can be smoothed inside. -/
theorem exists_smooth_triangle {G : EuclideanPlane → S.carrier}
    (hG : ContinuousOn G stdTriangle) (hi : InjOn G stdTriangleInterior)
    (hint : MapsTo G stdTriangleInterior S.interior) :
    ∃ g : EuclideanPlane → S.carrier, ContinuousOn g stdTriangle ∧
      EqOn g G (stdTriangle \ stdTriangleInterior) ∧ InjOn g stdTriangleInterior ∧
      g '' stdTriangleInterior = G '' stdTriangleInterior ∧
      ∀ z ∈ stdTriangleInterior,
        IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ∞ g z := by
  obtain ⟨F, hFc, hFi, hFb, -, hFcl, hFs, hFd, -⟩ :=
    BoundaryCollar.exists_straightening (fun i : Empty => i.elim)
      isJordanDomain_complexTriangleInterior (fun i => i.elim)
  rw [closure_complexTriangleInterior] at hFcl
  set e := planeToComplex
  set P : ℂ → EuclideanPlane := fun w => e.symm (F w)
  have hPc : ContinuousOn P (closedBall 0 1) := e.symm.continuous.comp_continuousOn hFc
  have hPcl : P '' closedBall 0 1 = stdTriangle := by
    rw [show P = ⇑e.symm ∘ F from rfl, image_comp, hFcl, complexTriangle]
    exact e.toEquiv.symm_image_image stdTriangle
  have hPb : P '' ball 0 1 = stdTriangleInterior := by
    rw [show P = ⇑e.symm ∘ F from rfl, image_comp, hFb, complexTriangleInterior]
    exact e.toEquiv.symm_image_image stdTriangleInterior
  have hPi : InjOn P (closedBall 0 1) := e.symm.injective.comp_injOn hFi
  obtain ⟨G', hG'c, hG's, hG'i, hG'im, hG'd⟩ := exists_smooth_disc (M := S.carrier)
    (G := G ∘ P) (hG.comp hPc (mapsTo_iff_image_subset.2 hPcl.le))
    (hi.comp (hPi.mono ball_subset_closedBall) (mapsTo_iff_image_subset.2 hPb.le))
    (hint.comp (mapsTo_iff_image_subset.2 hPb.le))
  set Q := invFunOn P (closedBall 0 1)
  have hQP : ∀ w ∈ closedBall (0 : ℂ) 1, Q (P w) = w := fun w hw => hPi.leftInvOn_invFunOn hw
  have hQb : Q '' stdTriangleInterior = ball 0 1 := by
    rw [← hPb, image_image]
    exact (image_congr fun w hw => hQP w (ball_subset_closedBall hw)).trans (image_id' _)
  have hQm : MapsTo Q stdTriangle (closedBall 0 1) := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hPcl.superset hz
    rwa [hQP w hw]
  have hQc : ContinuousOn Q stdTriangle := by
    have := continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hPc hPi
    rwa [hPcl] at this
  refine ⟨G' ∘ Q, hG'c.comp hQc hQm, fun z hz => ?_, ?_, ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hPcl.superset hz.1
    rw [comp_apply, hQP w hw, hG's (mem_sphere_zero_iff_norm.2
      ((mem_closedBall_zero_iff.1 hw).eq_of_not_lt fun h =>
        hz.2 (hPb ▸ mem_image_of_mem P (mem_ball_zero_iff.2 h)))), comp_apply]
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := hPb.superset ha
    obtain ⟨v, hv, rfl⟩ := hPb.superset hb
    rw [comp_apply, comp_apply, hQP u (ball_subset_closedBall hu),
      hQP v (ball_subset_closedBall hv)] at hab
    rw [hG'i hu hv hab]
  · rw [image_comp, hQb, hG'im, image_comp, hPb]
  · obtain ⟨w, hw, rfl⟩ := hPb.superset hz
    have hF : ∀ u ∈ ball (0 : ℂ) 1, IsRegularAt F u := fun u hu =>
      IsRegularAt.of_injective rfl (hFs.contDiffAt (isOpen_ball.mem_nhds hu))
        ((injective_iff_map_eq_zero _).2 fun v hv => by
          have hw := hFd u hu
          set A := fderiv ℝ F u
          have he : (v.re : ℝ) • A 1 + (v.im : ℝ) • A Complex.I = 0 := by
            rw [← map_smul, ← map_smul, ← map_add]
            convert hv using 2
            apply Complex.ext <;> simp
          have hre := congrArg Complex.re he
          have him := congrArg Complex.im he
          simp only [planeWedge, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
            Complex.add_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.zero_re, Complex.zero_im] at hw hre him
          have h1 : v.re * ((A 1).re * (A Complex.I).im + -(A 1).im * (A Complex.I).re) = 0 := by
            linear_combination (A Complex.I).im * hre - (A Complex.I).re * him
          have h2 : v.im * ((A 1).re * (A Complex.I).im + -(A 1).im * (A Complex.I).re) = 0 := by
            linear_combination (A 1).re * him - (A 1).im * hre
          exact Complex.ext ((mul_eq_zero.1 h1).resolve_right hw.ne')
            ((mul_eq_zero.1 h2).resolve_right hw.ne'))
    have hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanPlane) ∞ P w :=
      (isLocalDiffeomorphAt_of_isRegularAt isOpen_ball hF hw).comp (K := 𝓘(ℝ, EuclideanPlane))
        (P := EuclideanPlane)
        ⟨e.symm.toDiffeomorph.toPartialDiffeomorph, mem_univ _, fun _ _ => rfl⟩
    refine hP.of_comp_right ((hG'd w hw).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    rw [comp_apply, comp_apply, hQP u (ball_subset_closedBall hu)]

/-- The interchange of the coordinates, which turns the standard triangle over. -/
def triangleSwap : EuclideanPlane ≃ₗᵢ[ℝ] EuclideanPlane :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

lemma triangleSwap_apply (z : EuclideanPlane) (i : Fin 2) :
    triangleSwap z i = z (Equiv.swap 0 1 i) := rfl

lemma mapsTo_triangleSwap :
    MapsTo triangleSwap stdTriangle stdTriangle ∧
      MapsTo triangleSwap stdTriangleInterior stdTriangleInterior ∧
      ∀ k, triangleSwap '' stdTriangleSide k = stdTriangleSide (2 - k) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun k => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hz
    exact ⟨h1, h0, by simp only [triangleSwap_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]; linarith⟩
  · obtain ⟨h0, h1, h2⟩ := hz
    exact ⟨h1, h0, by simp only [triangleSwap_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]; linarith⟩
  · have hv : ∀ j, triangleSwap (stdTriangleVertex j) = stdTriangleVertex (-j) := fun j => by
      ext i
      fin_cases i <;> fin_cases j <;> simp [triangleSwap_apply, stdTriangleVertex]
    have h := image_openSegment ℝ triangleSwap.toLinearEquiv.toLinearMap.toAffineMap
      (stdTriangleVertex k) (stdTriangleVertex (k + 1))
    rw [stdTriangleSide, stdTriangleSide]
    refine h.trans ?_
    show openSegment ℝ (triangleSwap (stdTriangleVertex k))
      (triangleSwap (stdTriangleVertex (k + 1))) = _
    rw [hv, hv, openSegment_symm]
    congr 1 <;> congr 1 <;> fin_cases k <;> rfl

/-- A smooth triangle in the interior is positive, possibly after being turned over. -/
theorem exists_positive_triangle {g : EuclideanPlane → S.carrier}
    (hd : ∀ z ∈ stdTriangleInterior,
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ∞ g z) :
    ∃ τ : EuclideanPlane ≃ₗᵢ[ℝ] EuclideanPlane,
      (τ = LinearIsometryEquiv.refl ℝ EuclideanPlane ∨ τ = triangleSwap) ∧
      ∀ z ∈ stdTriangleInterior, MarkedSurface.IsPositiveFrame (g (τ z))
        (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g ∘ τ) z (EuclideanSpace.single 0 (1 : ℝ)))
        (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g ∘ τ) z (EuclideanSpace.single 1 (1 : ℝ))) := by
  let D : ∀ z, EuclideanPlane →L[ℝ] EuclideanPlane := fun z =>
    mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) g z
  have hb : ∀ z ∈ stdTriangleInterior, Bijective (D z) := fun z hz =>
    ((hd z hz).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hconv : IsPreconnected stdTriangleInterior := by
    rw [← interior_stdTriangle]; exact convex_stdTriangle.interior.isPreconnected
  by_cases hpos : ∃ z ∈ stdTriangleInterior, MarkedSurface.IsPositiveFrame (g z)
      (D z (EuclideanSpace.single 0 (1 : ℝ))) (D z (EuclideanSpace.single 1 (1 : ℝ)))
  · obtain ⟨z₀, hz₀, hp⟩ := hpos
    refine ⟨LinearIsometryEquiv.refl ℝ EuclideanPlane, .inl rfl, fun z hz => ?_⟩
    have h := PreservesOrientationAt.of_isPreconnected hconv
      (fun y hy => (hd y hy).contMDiffAt.of_le (by simp)) hb hz₀
      ((MarkedSurface.isPositiveFrame_iff_preservesOrientationAt (hb z₀ hz₀).1).1 hp) hz
    exact (MarkedSurface.isPositiveFrame_iff_preservesOrientationAt (hb z hz).1).2 h
  · push Not at hpos
    refine ⟨triangleSwap, .inr rfl, fun z hz => ?_⟩
    have hz' := mapsTo_triangleSwap.2.1 hz
    have hli : LinearIndependent ℝ ![D (triangleSwap z) (EuclideanSpace.single 0 (1 : ℝ)),
        D (triangleSwap z) (EuclideanSpace.single 1 (1 : ℝ))] := by
      have h := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent).map'
        (D (triangleSwap z)).toLinearMap (LinearMap.ker_eq_bot.2 (hb _ hz').1)
      convert h using 1 <;> try rfl
      funext i
      fin_cases i <;> simp
    have hswap :=
      ((MarkedSurface.isPositiveFrame_or_swap (x := g (triangleSwap z)) hli).resolve_left
      fun h => hpos _ hz' h.1).2
    have hτ : ∀ i : Fin 2, mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g ∘ triangleSwap) z
        (EuclideanSpace.single i (1 : ℝ)) =
          D (triangleSwap z) (EuclideanSpace.single (Equiv.swap 0 1 i) (1 : ℝ)) := fun i => by
      have hc : HasMFDerivAt 𝓘(ℝ, EuclideanPlane) 𝓘(ℝ, EuclideanPlane) triangleSwap z
          (triangleSwap.toContinuousLinearEquiv : EuclideanPlane →L[ℝ] EuclideanPlane) :=
        hasMFDerivAt_iff_hasFDerivAt.2 triangleSwap.toContinuousLinearEquiv.hasFDerivAt
      rw [(((hd _ hz').mdifferentiableAt (by simp)).hasMFDerivAt.comp z hc).mfderiv]
      refine congrArg (D (triangleSwap z)) ?_
      ext j
      show (EuclideanSpace.single i (1 : ℝ) : EuclideanPlane) (Equiv.swap 0 1 j) = _
      fin_cases i <;> fin_cases j <;> simp
    rw [hτ 0, hτ 1, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hswap

/-- Edges and topological faces of either orientation that cut the surface as an ideal
triangulation does give one with the same edges. -/
theorem exists_idealTriangulation_of_topFaces {m n : ℕ} (edge : Fin m → IdealArc S)
    (side : Fin n → Fin 3 → Fin m) (face : Fin n → EuclideanPlane → S.carrier)
    (hc : ∀ f, ContinuousOn (face f) stdTriangle)
    (hi : ∀ f, InjOn (face f) stdTriangleInterior)
    (hint : ∀ f, MapsTo (face f) stdTriangleInterior (S.interior \ S.marked))
    (hside : ∀ f k, BijOn (face f) (stdTriangleSide k) (edge (side f k)).inner)
    (hee : Pairwise fun i j => Disjoint (edge i).inner (edge j).inner)
    (hff : Pairwise fun f g =>
      Disjoint (face f '' stdTriangleInterior) (face g '' stdTriangleInterior))
    (hef : ∀ i f, Disjoint (edge i).inner (face f '' stdTriangleInterior))
    (hcov : ∀ x, x ∈ S.marked ∨ (∃ i, x ∈ (edge i).inner) ∨
      ∃ f, x ∈ face f '' stdTriangleInterior)
    (h1 : ∀ i, (edge i).IsBoundary → {p : Fin n × Fin 3 | side p.1 p.2 = i}.ncard = 1)
    (h2 : ∀ i, (edge i).IsInterior → {p : Fin n × Fin 3 | side p.1 p.2 = i}.ncard = 2) :
    ∃ T : IdealTriangulation S, ∃ h : T.numEdges = m, ∀ i, T.edge i = edge (Fin.cast h i) := by
  choose g hgc hgb hgi hgim hgd using fun f =>
    exists_smooth_triangle (hc f) (hi f) fun z hz => (hint f hz).1
  choose τ hτ hpos using fun f => exists_positive_triangle (hgd f)
  have hgside : ∀ f k, BijOn (g f) (stdTriangleSide k) (edge (side f k)).inner := fun f k =>
    (hside f k).congr fun z hz => (hgb f (stdTriangleSide_subset_boundary k hz)).symm
  -- where the sides go under the turn
  have hturn : ∀ f, ∃ σ : Equiv.Perm (Fin 3), (∀ k, τ f '' stdTriangleSide k =
      stdTriangleSide (σ k)) ∧ MapsTo (τ f) stdTriangle stdTriangle ∧
      τ f '' stdTriangleInterior = stdTriangleInterior := fun f => by
    rcases hτ f with h | h <;> rw [h]
    · exact ⟨Equiv.refl _, fun k => image_id _, mapsTo_id _, image_id _⟩
    · refine ⟨Equiv.subLeft 2, mapsTo_triangleSwap.2.2, mapsTo_triangleSwap.1,
        subset_antisymm (mapsTo_iff_image_subset.1 mapsTo_triangleSwap.2.1) fun z hz =>
          ⟨triangleSwap z, mapsTo_triangleSwap.2.1 hz, ?_⟩⟩
      ext i
      fin_cases i <;> simp [triangleSwap_apply]
  choose σ hσ hτT hτI using hturn
  have himg : ∀ f, (g f ∘ τ f) '' stdTriangleInterior = face f '' stdTriangleInterior := fun f =>
    by rw [image_comp, hτI f, hgim f]
  have hτm : ∀ f, MapsTo (τ f) stdTriangleInterior stdTriangleInterior := fun f =>
    mapsTo_iff_image_subset.2 (hτI f).le
  have hcount : ∀ i, {p : Fin n × Fin 3 | side p.1 (σ p.1 p.2) = i}.ncard =
      {p : Fin n × Fin 3 | side p.1 p.2 = i}.ncard := fun i =>
    ncard_congr (fun p _ => (p.1, σ p.1 p.2)) (fun p hp => hp)
      (fun p q _ _ h => by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        exact Prod.ext h₁ ((σ p.1).injective (by rw [h₂, h₁])))
      fun p hp => ⟨(p.1, (σ p.1).symm p.2), by simpa using hp, by simp⟩
  exact ⟨{ numEdges := m
           numFaces := n
           edge := edge
           side := fun f k => side f (σ f k)
           face := fun f => g f ∘ τ f
           face_continuousOn := fun f => (hgc f).comp (τ f).continuous.continuousOn (hτT f)
           face_injOn := fun f => (hgi f).comp (τ f).injective.injOn (hτm f)
           face_contMDiffOn := fun f z hz =>
             ((hgd f _ (hτm f hz)).contMDiffAt.comp z
               ((τ f).toContinuousLinearEquiv.contDiff.contMDiff z)).contMDiffWithinAt
           face_positive := fun f z hz => hpos f z hz
           face_side := fun f k => (hgside f (σ f k)).comp
             (hσ f k ▸ ((τ f).injective.injOn.bijOn_image :
               BijOn (τ f) (stdTriangleSide k) (τ f '' stdTriangleSide k)))
           notMem_marked := fun f z hz => by
             obtain ⟨w, hw, h⟩ := (himg f).subset (mem_image_of_mem (g f ∘ τ f) hz)
             rw [← h]
             exact (hint f hw).2
           edge_disjoint := hee
           face_disjoint := fun f f' h => by
             show Disjoint _ _
             rw [himg f, himg f']
             exact hff h
           edge_face_disjoint := fun i f => (himg f).symm ▸ hef i f
           cover := fun x => by simpa only [himg] using hcov x
           ncard_boundary := fun i h => (hcount i).trans (h1 i h)
           ncard_interior := fun i h => (hcount i).trans (h2 i h) }, rfl, fun i => rfl⟩

end Canon

end
