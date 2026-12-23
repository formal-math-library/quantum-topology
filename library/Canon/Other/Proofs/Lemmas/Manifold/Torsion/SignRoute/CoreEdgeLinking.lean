import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CoreEdgeValue
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CoreLinking
import Canon.Other.Proofs.Manifold.Triangulation.Smooth

/-!
# The surface of a component linking all once at the new cores

In a setup of a surgery with a further component linking the components once, the linking values
of the further component weight the fundamental cycle of a triangulation; the boundary of the
weighted cycle runs back along each carried new core once.

## Main results

* `Canon.Link.IsOpenTubeFamily.linkingNumber_reversedCurve_of_notMem`
* `Canon.SpatialFramedLink.weightedChain_weightedChain_eq_neg_of_linking`
-/

noncomputable section

open Set Topology Function AffineMap ComplexConjugate
open scoped Manifold ContDiff Real

namespace Canon

open SolidTorus (coverManifoldOrientation)
open BasedChainComplex (weightedChain)

/-- Squeezing the discs of the solid torus keeps its orientation at the points of the core. -/
theorem preservesOrientationAt_squeeze_axis {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    PreservesOrientationAt coverManifoldOrientation coverManifoldOrientation
      (fun p : ℝ × ℂ => (p.1, squeeze δ p.2)) (x, 0) := by
  have hs : HasFDerivAt (squeeze δ) (δ • ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hc : DifferentiableAt ℝ (fun z : ℂ => δ * (√(1 + ‖z‖ ^ 2))⁻¹) 0 := by
      have h : DifferentiableAt ℝ (fun z : ℂ => ‖z‖ ^ 2) 0 := differentiableAt_id.norm_sq ℝ
      exact ((h.const_add 1).sqrt (by simp)).inv (by simp) |>.const_mul δ
    refine ((hc.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv (by simp)
      ).congr_of_eventuallyEq (.of_forall fun z => squeeze_eq hδ z)
  let D : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((δ • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hD : HasFDerivAt (fun p : ℝ × ℂ => (p.1, squeeze δ p.2)) D (x, 0) :=
    hasFDerivAt_fst.prodMk (hs.comp (x, (0 : ℂ)) hasFDerivAt_snd)
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) _ (x, 0)).toLinearMap
    SolidTorus.coverOrientation SolidTorus.coverOrientation
  rw [show differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p : ℝ × ℂ => (p.1, squeeze δ p.2)) (x, 0) = D
    from mfderiv_eq_fderiv.trans hD.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [← LinearMap.det_toMatrix SolidTorus.coverBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, SolidTorus.coverBasis, D]
  positivity

/-- A closed curve off a thin tube links the curves parallel to the core, run backwards, minus as
often as the core. -/
theorem Link.IsOpenTubeFamily.linkingNumber_reversedCurve_of_notMem {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {i : Fin L.numComponents}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} {z : ℂ} (h : L.IsOpenTubeFamily τ) (hz : ‖z‖ < δ)
    (hoff : ∀ t w, ‖w‖ < δ → ∀ s, c s ≠ τ i (t, w))
    (hc : AreDisjointLoops (L.curve i) c) :
    ∃ hd : AreDisjointLoops (fun t => τ i (-t, z)) c,
      Canon.linkingNumber hd = -Canon.linkingNumber hc := by
  let R : ℝ → ℂ := fun u => ((1 - (projIcc 0 1 zero_le_one u : ℝ) : ℝ) : ℂ) * z
  have hR : ∀ u, ‖R u‖ < δ := fun u => by
    obtain ⟨v, hv⟩ : ∃ v : Icc (0 : ℝ) 1, v = projIcc 0 1 zero_le_one u := ⟨_, rfl⟩
    have := v.2.1
    have := v.2.2
    simp only [R, ← hv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 v.2.2)]
    nlinarith [norm_nonneg z]
  have h1 : AreDisjointLoops c fun t => τ i (t, z) :=
    { contDiff_left := hc.contDiff_right
      contDiff_right :=
        ((h.smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      periodic_left := hc.periodic_right
      periodic_right := fun t => h.periodic i t _
      apply_ne := fun s t => hoff t z hz s }
  have key : Canon.linkingNumber h1 = Canon.linkingNumber hc.symm :=
    GridPolygon.linkingNumber_eq_of_deformation h1 hc.symm (H := fun u t => τ i (t, R u))
      ((h.smooth i).continuous.comp (continuous_snd.prodMk
        (((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp
          continuous_projIcc))).mul continuous_const).comp continuous_fst)))
      (fun u => by simpa using h.periodic i 0 (R u)) (fun t => by simp [R])
      (fun t => by simp [R, h.core]) fun u t s => hoff _ _ (hR u) s
  refine ⟨(AreDisjointLoops.comp_neg_right h1).symm, ?_⟩
  rw [← linkingNumber_comm (AreDisjointLoops.comp_neg_right h1).symm, ← linkingNumber_comm hc,
    linkingNumber_comp_neg_right h1, key]

namespace SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] (T : SmoothTriangulation 3 M)

/-- A simplex is where the barycentric coordinates are those of the simplex. -/
theorem simplex_eq_preimage_closedSimplex (Q : Finset (Fin T.numVertices)) : T.simplex Q =
    (fun p => (T.homeo.symm p : Fin T.numVertices → ℝ)) ⁻¹' closedSimplex Q := by
  ext p
  refine ⟨?_, fun hp => ⟨T.homeo.symm p, hp, T.homeo.apply_symm_apply p⟩⟩
  rintro ⟨y, hy, rfl⟩
  show (T.homeo.symm (T.homeo y) : Fin T.numVertices → ℝ) ∈ closedSimplex Q
  rw [T.homeo.symm_apply_apply]
  exact hy

variable [CWComplex (univ : Set M)]
  {face : ∀ n, Cell M n → Finset (Fin T.numVertices)}
  (hs : IsSimplicialCells (fun p => (T.homeo.symm p : Fin T.numVertices → ℝ)) face)

include hs

/-- The vertices of a cell of a triangulation are those of a simplex of its complex. -/
theorem exists_faces_eq_face (k : ℕ) (a : Cell M k) :
    ∃ r : {s // s ∈ T.complex.faces}, r.1 = face k a := by
  classical
  have hb := simplexBarycentre_mem_openSimplex (s := face k a)
    (Finset.card_pos.1 (by rw [hs.card_face]; omega))
  obtain ⟨p, -, hp'⟩ := (hs.image_openCell k a).ge hb
  obtain ⟨s, hs', hps⟩ := mem_iUnion₂.1 (T.homeo.symm p).2
  obtain ⟨r, hrs, hr0, hr⟩ := exists_subset_mem_openSimplex hps
  exact ⟨⟨r, (T.complex.isRelLowerSet_faces hs').2 hrs hr0⟩,
    eq_of_mem_openSimplex hr (by
      rw [show (T.homeo.symm p : Fin T.numVertices → ℝ) = _ from hp']
      exact hb)⟩

/-- A simplex of the complex has the vertices of a cell. -/
theorem exists_face_eq_faces (r : {s // s ∈ T.complex.faces}) : ∃ k a, face k a = r.1 := by
  classical
  have hb := simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces r.2).1
  let p := T.homeo ⟨_, mem_iUnion₂.2 ⟨r.1, r.2, hb.1⟩⟩
  obtain ⟨k, a, hp'⟩ : ∃ (k : ℕ) (a : Cell M k), p ∈ RelCWComplex.openCell k a := by
    simpa using (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set M))).ge (mem_univ p)
  refine ⟨k, a, eq_of_mem_openSimplex ((hs.image_openCell k a).le (mem_image_of_mem _ hp')) ?_⟩
  show (T.homeo.symm (T.homeo _) : Fin T.numVertices → ℝ) ∈ _
  rw [T.homeo.symm_apply_apply]
  exact hb

end SmoothTriangulation

namespace SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)] [Fintype (Cell M 3)]
  [DecidableEq (Cell M 2)] {o : ManifoldOrientation (𝓡 3) M}

/-- Where a component links the curve of a new core once, the boundary of the fundamental cycle
weighted by its linking values is minus the direction of the edges along the carried core. -/
theorem weightedChain_weightedChain_eq_neg_of_linking {F : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin F.numComponents → ℝ × ℂ → M} (gl : F.toLink.IsSurgeryGluing o τ ψ σ)
    {b : Fin F.numComponents}
    (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ b) p)
    {δ : ℝ} (hδ : 0 < δ) {h : M ≃ₜ M} (hh : (h : C(M, M)).Homotopic (ContinuousMap.id M))
    (T : SmoothTriangulation 3 M) [Fintype {s // s ∈ T.complex.faces}]
    {face : ∀ n, Cell M n → Finset (Fin T.numVertices)}
    (hs : IsSimplicialCells (fun p => (T.homeo.symm p : Fin T.numVertices → ℝ)) face)
    {n : Cell M 3 → ℤ}
    (hcyc : ∀ F', ∑ t, ∑ k : Fin 4, (if hs.facet t k = F' then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hfund : IsFundamentalCycle o (∑ t, n t • (hs.simplexOf t).toChain))
    {d : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℤ}
    (hd : ∀ r s, d r s = simplexIncidence r.1 s.1) {μ : {s // s ∈ T.complex.faces} → ℝ}
    (hμ : ∀ t r, r.1 = face 3 t → μ r = n t)
    (hμ₀ : ∀ r : {s // s ∈ T.complex.faces}, μ r ≠ 0 → r.1.card = 4)
    {C Qb : Finset (Fin T.numVertices)} (hQC : Qb ⊆ C)
    (hC : ∀ r : {s // s ∈ T.complex.faces}, r.1 ⊆ C → r.1.card ≤ 2) {L : Link}
    (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) {Φ : C(ℝ × ℂ, M)}
    (hΦ : ∀ p, Φ p = h (σ b (p.1, squeeze δ p.2)))
    (hper : ∀ (p : ℝ × ℂ) (k : ℤ), Φ (p.1 + k, p.2) = Φ p) (hopen : IsOpenMap Φ)
    (hinj : ∀ p q, Φ p = Φ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hoffC : ∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ p ∉ T.simplex C)
    (hcore : range (fun t : ℝ => Φ (t, 0)) = T.simplex Qb)
    (hstar : ∀ s : {s // s ∈ T.complex.faces}, (∃ v ∈ s.1, v ∈ Qb) →
      T.simplex s.1 ⊆ range Φ)
    (hsymm : ∀ (t u r : ℝ) (y : ↥(T.simplex C)ᶜ), 0 < r →
      (y : M) = h (σ b (t, r * unitPoint u)) →
        (e.symm y : SphereThree) = toSphereThree (τ b (u, r * unitPoint t)))
    {j : Fin L.numComponents}
    (hj : ∃ hd : AreDisjointLoops (F.curve b) (L.curve j), Canon.linkingNumber hd = 1)
    {g : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℝ}
    (hg : ∀ r s : {s // s ∈ T.complex.faces}, r.1 ⊆ s.1 → ¬r.1 ⊆ C →
      ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
        (x : M) = T.homeo ⟨simplexBarycentre s.1, mem_iUnion₂.2 ⟨s.1, s.2,
          (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces s.2).1).1⟩⟩ →
        (y : M) = T.homeo ⟨simplexBarycentre r.1, mem_iUnion₂.2 ⟨r.1, r.2,
          (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces r.2).1).1⟩⟩ →
        (∀ t : unitInterval, (γ t : M) ∈ T.simplex s.1) →
          g r s = (L.linkingCocycle j (Hurewicz.pathSimplex (γ.map e.symm.continuous)) : ℝ))
    {E : {s // s ∈ T.complex.faces} → ℝ}
    (hE₀ : ∀ t : {s // s ∈ T.complex.faces}, ¬(t.1.card = 2 ∧ t.1 ⊆ Qb) → E t = 0)
    (hE : ∀ (t : {s // s ∈ T.complex.faces}) v w, v < w → t.1 = {v, w} → t.1 ⊆ Qb →
      ∀ θ : C(unitInterval, ℝ),
        (∀ (c : unitInterval) (z : geometricRealization T.complex),
          (z : Fin T.numVertices → ℝ) = lineMap (Pi.single v 1 : Fin T.numVertices → ℝ)
            (Pi.single w 1 : Fin T.numVertices → ℝ) (c : ℝ) → Φ (θ c, 0) = T.homeo z) →
          E t = if θ 0 < θ 1 then 1 else -1)
    {t : {s // s ∈ T.complex.faces}} (ht : t.1.card = 2)
    (htQ : ∃ x : {s // s ∈ T.complex.faces}, x.1.card = 1 ∧ x.1 ⊆ Qb ∧ d x t ≠ 0) :
    weightedChain d 1 (weightedChain d g μ) t = -E t := by
  have hT := gl.tubes
  let q : M → Fin T.numVertices → ℝ := fun p => (T.homeo.symm p : Fin T.numVertices → ℝ)
  have hsimp : ∀ Q, T.simplex Q = q ⁻¹' closedSimplex Q := T.simplex_eq_preimage_closedSimplex
  let ι' : ↥(q ⁻¹' closedSimplex C)ᶜ ≃ₜ ↥(T.simplex C)ᶜ := Homeomorph.setCongr (by rw [hsimp])
  let c : C(↥(q ⁻¹' closedSimplex C)ᶜ, ↥(L.sphereImage)ᶜ) := ι'.trans e.symm
  -- a point of the tube off the core
  have hsq : ∀ w : ℂ, squeeze δ (conj w) = conj (squeeze δ w) := fun w => by
    rw [squeeze_eq hδ, squeeze_eq hδ, Complex.norm_conj, Complex.real_smul, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
  have hu : ∀ s, unitPoint s ≠ 0 := fun s => Circle.coe_ne_zero _
  obtain ⟨hc, hc1⟩ := hj
  -- the component misses the tube
  have hmiss : ∀ t z, ‖z‖ < δ → ∀ s, L.curve j s ≠ τ b (t, z) := by
    intro t z hz s hs
    by_cases hz0 : z = 0
    · subst hz0
      rw [hT.core] at hs
      exact hc.apply_ne t s hs.symm
    obtain ⟨ρ, θ, hρ, hρz, hzθ⟩ := exists_mul_unitPoint_eq hz0
    have hn : ‖(ρ : ℂ) * unitPoint t‖ = ρ := by
      rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
    obtain ⟨w, hw⟩ := exists_squeeze_eq hδ (hn.trans_lt (hρz ▸ hz))
    have hw0 : w ≠ 0 := fun e' => by
      rw [e', squeeze_zero] at hw
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (hu t) hw.symm
    have hy := hsymm θ t ρ ⟨Φ (θ, w), hoffC _ hw0⟩ hρ (by rw [← hw]; exact hΦ (θ, w))
    rw [← hzθ, ← hs] at hy
    refine (e.symm ⟨Φ (θ, w), hoffC _ hw0⟩).2 ?_
    rw [hy]
    exact mem_image_of_mem toSphereThree (mem_iUnion.2 ⟨j, s, rfl⟩)
  let Φ₀ : C(ℝ × ℂ, M) := (gl.reflectedTube b).comp
    ⟨fun p => (p.1, squeeze δ p.2), continuous_fst.prodMk
      (OpenPartialHomeomorph.contDiff_univBall (n := 0) |>.continuous.comp continuous_snd)⟩
  have hΦ₀ : ∀ p, Φ₀ p = σ b (p.1, conj (squeeze δ p.2)) := fun p => rfl
  have hpos : ∀ x, IsPositiveTubeAt o Φ₀ x := fun x => by
    have hd₁ := (gl.isLocalDiffeomorph_reflectedTube b (x, squeeze δ 0)).mdifferentiableAt
      (by simp)
    have hd₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
        (fun p : ℝ × ℂ => (p.1, squeeze δ p.2)) (x, 0) :=
      (isLocalDiffeomorphAt_squeeze hδ (x, 0)).mdifferentiableAt (by simp)
    have h1 := preservesOrientationAt_neg_neg_iff.2
      (gl.preservesOrientationAt_solid_neg b hp (discReflection (x, squeeze δ 0)))
    rw [neg_neg] at h1
    have h2 : PreservesOrientationAt coverManifoldOrientation o (gl.reflectedTube b)
        (x, squeeze δ 0) :=
      h1.comp (preservesOrientationAt_neg_cover det_discReflection_neg _)
        ((gl.isSurgeryExchange.target_tubes.isLocalDiffeomorph b _).mdifferentiableAt (by simp))
        (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
    exact isPositiveTubeAt_of_preservesOrientationAt
        (MDifferentiableAt.comp (f := fun p : ℝ × ℂ => (p.1, squeeze δ p.2)) (x, (0 : ℂ)) hd₁ hd₂)
      (PreservesOrientationAt.comp (f := fun p : ℝ × ℂ => (p.1, squeeze δ p.2)) (x := (x, 0)) h2
        (preservesOrientationAt_squeeze_axis hδ x) hd₁ hd₂)
  obtain ⟨x₁, hx₁, hxQ, hdx⟩ := htQ
  obtain ⟨v, hv, hvt⟩ : ∃ v ∈ t.1, v ∈ Qb := by
    rw [hd] at hdx
    obtain ⟨u, -, hu'⟩ := exists_erase_of_simplexIncidence_ne_zero hdx
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (hx₁ ▸ Nat.one_pos)
    exact ⟨v, Finset.mem_of_mem_erase (hu' ▸ hv), hxQ hv⟩
  refine (hs.weightedChain_weightedChain_eq_neg_mul hh hcyc hfund
    (fc := fun s : {s // s ∈ T.complex.faces} => s.1) Subtype.val_injective ?_ ?_ hd hμ hμ₀ hQC hC
    (Φ := Φ) (Φ₀ := Φ₀) (fun p => by rw [hΦ, hΦ₀, hsq]) hpos hper hopen hinj
    (fun p hp' => hsimp C ▸ hoffC p hp') (hcore.trans (hsimp Qb))
    (fun s hv' => (hsimp s.1).symm.trans_subset (hstar s hv'))
    (v := 1) (f₀ := fun s => L.linkingCocycle j (c.comp s)) ?_ ?_ ?_ hE₀ ?_ ht ⟨v, hv, hvt⟩).trans
      (by rw [Int.cast_one, neg_one_mul])
  · exact T.exists_faces_eq_face hs
  · exact T.exists_face_eq_faces hs
  · intro w
    have e' : evalChain (fun s => L.linkingCocycle j (c.comp s)) =
        (evalChain (L.linkingCocycle j)).comp (pushChain c 1) :=
      singularChains_addHom_ext fun s => by simp [evalChain_toChain, pushChain_toChain]
    rw [e', AddMonoidHom.comp_apply, pushChain_singularBoundary,
      L.evalChain_linkingCocycle_boundary]
  · intro y γ hγ
    have hrz : ∀ s, squeeze δ (unitPoint s) = ((δ / √2 : ℝ) : ℂ) * unitPoint s := fun s =>
      squeeze_ofReal_mul hδ (by rw [unitPoint, Circle.norm_coe])
    have hr0 : 0 < δ / √2 := div_pos hδ (Real.sqrt_pos.2 two_pos)
    have hn : ‖((δ / √2 : ℝ) : ℂ) * unitPoint y‖ < δ := by
      rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, div_lt_iff₀ (Real.sqrt_pos.2 two_pos)]
      exact lt_mul_of_one_lt_right hδ Real.one_lt_sqrt_two
    obtain ⟨hd', hlk⟩ := hT.linkingNumber_reversedCurve_of_notMem hn
      (fun t w hw => hmiss t w hw) hc
    refine Eq.trans ?_ (hlk.trans (by rw [hc1]))
    exact L.linkingCocycle_eq_linkingNumber j (c.comp γ) hd' fun s =>
      hsymm y (-(s : ℝ)) _ (ι' (γ s)) hr0 (by
        show (γ s : M) = _
        rw [hγ, hΦ, hrz])
  · intro r s hrs hr x y γ hx hy hγ
    have hpt : ∀ (p : M) (s : {s // s ∈ T.complex.faces}), q p = simplexBarycentre s.1 →
        p = T.homeo ⟨simplexBarycentre s.1, mem_iUnion₂.2 ⟨s.1, s.2,
          (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces s.2).1).1⟩⟩ :=
      fun p s hp' => T.homeo.symm.injective
        (Subtype.ext (hp'.trans (by rw [T.homeo.symm_apply_apply])))
    exact hg r s hrs hr (ι' x) (ι' y) (γ.map ι'.continuous) (hpt _ _ hx) (hpt _ _ hy)
      fun u => (hsimp s.1).ge (hγ u)
  · exact fun t v w hvw htp htq θ hθ => hE t v w hvw htp htq θ fun a z hz =>
      hθ a (T.homeo z) (by
        show (T.homeo.symm (T.homeo z) : Fin T.numVertices → ℝ) = _
        rw [T.homeo.symm_apply_apply]
        exact hz)

end SpatialFramedLink

end Canon

end
