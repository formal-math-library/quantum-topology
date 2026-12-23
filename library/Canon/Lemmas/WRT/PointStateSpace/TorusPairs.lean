/-
Links in the two solid tori of the 3-sphere and their values.
-/
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Kirby.HopfDiagram
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Kirby.HopfSurgery
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.LinkPoly.HopfCable
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.TubeBand
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.WRT.PointStateSpace.BandPair
import Canon.Lemmas.WRT.PointStateSpace.TorusGluing
import Canon.Manifold.Orientation.ModelChange
import Canon.WRT.LinkTrace
import Canon.WRT.Pair

/-!
# The cores of the two solid tori of the 3-sphere

Bands around the cores of the two solid tori which glue to the 3-sphere are framed links in the
tori.  Each band alone is an unknot in the sphere and the two together are a Hopf link, so their
values of `θ_p` are known: with `δ = -A² - A⁻²` they are `η δ`, `η δ` and
`η δ (-A⁴ - A⁻⁴)`, times powers of the twist factor `-A³`.

## Main results

* `WRT.exists_torusCores_of_isGluing`: the bands in the pieces of any such gluing.
* `WRT.exists_torusCores`: the two bands and the three values.
-/

open scoped Manifold ContDiff
open BordismB Set Metric Function Polynomial WRT.Clifford

noncomputable section

namespace WRT

namespace TorusCores

/-- The two solid tori of the complex Hopf link, each squeezed to a disc of radius `1/2` before
it is mapped. -/
def thinFun (i : Fin 2) (q : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  Kirby.hopfTubeFun 0 i (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) q.2)

/-- A tube of the complex Hopf link with each solid torus off the Clifford torus. -/
def thinTube : Knot.Tube Kirby.complexHopf where
  toFun i := Set.codRestrict (thinFun i) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    fun _ => Kirby.hopfTubeFun_mem_sphere 0 i _
  contMDiff' i := Knot.SphereTube.contMDiff_codRestrict
    (Kirby.contDiff_comp_univBall (Kirby.contDiff_hopfTubeFun 0 i) _) _
  periodic' i _ _ := Subtype.ext (Kirby.hopfTubeFun_add_two_pi 0 i _ _)
  mfderiv_injective' i q := Knot.SphereTube.mfderiv_codRestrict_injective
    (Kirby.contDiff_comp_univBall (Kirby.contDiff_hopfTubeFun 0 i) _) _ q
    (Kirby.fderiv_comp_univBall_injective (Kirby.contDiff_hopfTubeFun 0 i) (by norm_num) q
      (Kirby.fderiv_hopfTubeFun_injective 0 i _))
  injective' i j s t w w' h := by
    obtain ⟨h1, h2, h3⟩ := Kirby.hopfTubeFun_injective 0 i j s t _ _ (congrArg Subtype.val h)
    exact ⟨h1, ThinTube.injective_univBall h2, h3⟩
  core' i t := by
    refine Subtype.ext ?_
    show thinFun i (t, 0) = Kirby.hopfTubeFun 0 i (t, 0)
    rw [thinFun, OpenPartialHomeomorph.univBall_apply_zero]

/-- The first solid torus of the tube lies on the side `|w| < |z|` of the Clifford torus. -/
theorem normSq₂_thinTube_zero (q : ℝ × ℂ) :
    normSq₂ (thinTube 0 q : EuclideanSpace ℝ (Fin 4)) < 1 / 2 := by
  show normSq₂ (thinFun 0 q) < 1 / 2
  rw [thinFun, Kirby.hopfTubeFun_zero, ← norm_coord₂_sq]
  show ‖Knot.SphereTube.wCoord _‖ ^ 2 < 1 / 2
  rw [Kirby.norm_wCoord_tubeFun]
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) (√2)
    (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) q.2) with hv
  have hw : ‖OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) q.2‖ < 1 / 2 :=
    Kirby.norm_univBall_lt (by norm_num) q.2
  have hv2 : ‖v‖ ^ 2 < 1 := by
    rw [hv, Kirby.norm_univBall_sqrt_two_sq, div_lt_one (by positivity)]
    nlinarith [norm_nonneg (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) q.2)]
  rw [mul_pow, inv_pow, Knot.SphereTube.rho, Real.sq_sqrt (by positivity),
    inv_mul_lt_iff₀ (by positivity)]
  show ‖v‖ ^ 2 < (1 + ‖v‖ ^ 2) * (1 / 2)
  linarith

/-- The second solid torus of the tube lies on the side `|z| < |w|` of the Clifford torus. -/
theorem normSq₂_thinTube_one (q : ℝ × ℂ) :
    1 / 2 < normSq₂ (thinTube 1 q : EuclideanSpace ℝ (Fin 4)) := by
  show 1 / 2 < normSq₂ (thinFun 1 q)
  rw [thinFun, Kirby.hopfTubeFun_one, ← norm_coord₂_sq]
  show 1 / 2 < ‖Knot.SphereTube.wCoord _‖ ^ 2
  rw [Kirby.norm_wCoord_coTubeFun]
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2)
    (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) q.2) with hv
  have hw : ‖v‖ < 1 / 2 := Kirby.norm_univBall_lt (by norm_num) _
  rw [inv_pow, Knot.SphereTube.rho, Real.sq_sqrt (by positivity), lt_inv_comm₀ (by norm_num)
    (by positivity)]
  show 1 + ‖v‖ ^ 2 < _
  nlinarith [norm_nonneg v]

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- Each component of the complex Hopf link is isotopic to the trivial knot. -/
theorem isotopic_sublink_unlink (i : Fin 2) (ι : Fin 1 ↪ Fin 2) (hι : ι 0 = i) :
    (Kirby.complexHopf.sublink ι).IsotopicB (Knot.unlink 1).toSphere := by
  rw [← Kirby.greatCircle_eq_unlink_one_toSphere]
  revert i
  refine Fin.forall_fin_two.2 ⟨fun hι => ?_, fun hι => ?_⟩
  · rw [show Kirby.complexHopf.sublink ι = Knot.SphereTube.greatCircle from
      Knot.Link.ext fun j t => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        show Kirby.complexHopf (ι 0) t = _
        rw [hι, Kirby.complexHopf_zero]]
    exact Knot.Link.IsotopicB.refl _
  · refine (Kirby.isotopic_rotate_swapPairs _).trans ?_
    rw [show (Kirby.complexHopf.sublink ι).rotate Manifold.swapPairs =
        Knot.SphereTube.greatCircle from Knot.Link.ext fun j t => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        refine Subtype.ext ?_
        rw [Knot.Link.coe_rotate_apply]
        show Manifold.swapPairs (Kirby.complexHopf (ι 0) t : EuclideanSpace ℝ (Fin 4)) = _
        rw [hι, Kirby.coe_complexHopf_one, Knot.SphereTube.coe_greatCircle,
          Manifold.swapPairs_apply]
        simp]
    exact Knot.Link.IsotopicB.refl _

/-- The band of one component of the thin tube has a value `η μ^a δ`. -/
theorem isPairValue_band_one (p : ℕ) (A : ℂˣ) (ι : Fin 1 ↪ Fin 2) :
    IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) (thinTube.band ι)
      (eta p A * (((twistFactor A 1 ^ (thinTube.corePair (ι 0)).sphereLinkingNumber 0 1 : ℂˣ) : ℂ) *
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) := by
  let D : Diagram.PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, 1⟩
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨K, P, comp, par, e, hK, hP, hm, hc, -⟩ :=
    Diagram.PD.isFramedDiagramOfSphere_unknot 0 o
  have hi := isotopic_sublink_unlink (ι 0) ι rfl
  let T : Knot.Tube (Kirby.complexHopf.sublink ι) := thinTube.sublink ι
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have h := isPairValue_band (m := 1) p A T D o e fun fr =>
    ⟨e.bijective, K, P, comp, par, hi.trans hK, hP, hm, hc, fun s => rfl⟩
  have hband : T.band (Fin.natAddEmb 0 (m := 1)) = thinTube.band ι := by
    refine Skein.FramedLink.ext ?_
    show Skein.bandSet (fun (j : Fin 1) (q : ℝ × ℝ) =>
        thinTube (ι (Fin.natAdd 0 j)) (q.1, (q.2 : ℂ))) =
      Skein.bandSet fun (j : Fin 1) (q : ℝ × ℝ) => thinTube (ι j) (q.1, (q.2 : ℂ))
    refine congrArg Skein.bandSet (funext fun j => funext fun q => ?_)
    rw [(Subsingleton.elim _ _ : (Fin.natAdd 0 j : Fin 1) = j)]
  rw [hband] at h
  convert h using 2
  have : Unique D.Component := e.unique
  rw [LinkPoly.multiBracketAt_of_numCrossings_eq_zero A D rfl, Fintype.prod_unique,
    D.linking_of_numCrossings_eq_zero o rfl, sub_zero,
    (Subsingleton.elim _ _ : (e default : Fin 1) = 0)]
  have hcp : T.corePair 0 = thinTube.corePair (ι 0) := Knot.Link.ext fun _ _ => rfl
  simp [hcp]

open LinkPoly.HomflyExample in
/-- The two bands of the thin tube have a value `η μ^a μ^b (-A⁴ - A⁻⁴) δ`. -/
theorem isPairValue_band_two (p : ℕ) (A : ℂˣ) :
    IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) (thinTube.band (Function.Embedding.refl (Fin 2)))
      (eta p A * (((twistFactor A 1 ^ (thinTube.corePair 0).sphereLinkingNumber 0 1 : ℂˣ) : ℂ) *
        (-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
        (((twistFactor A 1 ^ (thinTube.corePair 1).sphereLinkingNumber 0 1 : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) := by
  have h := isPairValue_band (m := 2) p A (K := Kirby.complexHopf) thinTube hopf
    Kirby.flatHopfOrientation Kirby.hopfLabel fun fr =>
    ⟨Kirby.hopfLabel_bijective, Kirby.flatHopf, Kirby.flatHopfDiagram, Kirby.flatHopfComp,
      Kirby.flatHopfPar, Kirby.isotopic_complexHopf_flatHopf,
      Kirby.flatHopfDiagram_isProjectionOf, Kirby.isMarking_hopf, Kirby.hopfLabel_componentOf,
      fun s => rfl⟩
  have hband : thinTube.band (Fin.natAddEmb 0 (m := 2)) =
      thinTube.band (Function.Embedding.refl (Fin 2)) := by
    refine Skein.FramedLink.ext ?_
    show Skein.bandSet (fun (j : Fin 2) (q : ℝ × ℝ) =>
        thinTube (Fin.natAdd 0 j) (q.1, (q.2 : ℂ))) =
      Skein.bandSet fun (j : Fin 2) (q : ℝ × ℝ) => thinTube j (q.1, (q.2 : ℂ))
    refine congrArg Skein.bandSet (funext fun j => funext fun q => ?_)
    rw [show Fin.natAdd 0 j = j from Fin.ext (by simp)]
  rw [hband] at h
  convert h using 2
  have h0 : Kirby.hopfLabel (hopf.componentOf (hopfCrossing 0, 0)) = 0 := if_pos rfl
  have h1 : Kirby.hopfLabel (hopf.componentOf (hopfCrossing 0, 1)) = 1 :=
    if_neg fun h => hopf_component.1 h.symm
  rw [LinkPoly.multiBracketAt_hopf_of_support_subset_one A _
    (support_C_mul_X_subset _), h0, h1]
  simp [Kirby.linking_flatHopfOrientation]

end TorusCores

/-- A family of bands of `X` whose maps stay in the image of the part of `M` off the boundary,
under an injective map which is a local diffeomorphism there, comes from a framed link of `M`. -/
theorem exists_framedLink_preimage {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {HM HX : Type*} [TopologicalSpace HM]
    [TopologicalSpace HX] {I : ModelWithCorners ℝ E HM} {I' : ModelWithCorners ℝ E' HX}
    {M X : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold I ∞ M]
    [TopologicalSpace X] [ChartedSpace HX X] [IsManifold I' ∞ X] {j : M → X} (hj : Injective j)
    (hloc : ∀ w, w ∉ I.boundary M → IsLocalDiffeomorphAt I I' ∞ j w)
    {n : ℕ} {b : Fin n → ℝ × ℝ → X} (hb : Skein.IsBandFamily I' b)
    (hmem : ∀ i q, ∃ w, w ∉ I.boundary M ∧ j w = b i q) :
    ∃ L : Skein.FramedLink I M, j '' (L : Set M) = Skein.bandSet b := by
  choose b' hb' hjb using hmem
  obtain ⟨hsm, hper, himm, hinj, -⟩ := hb
  have hsm' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b' i) := fun i q => by
    obtain ⟨Ψ, hq, heq⟩ := hloc _ (hb' i q)
    have ht : b i q ∈ Ψ.target := by rw [← hjb, heq hq]; exact Ψ.map_source hq
    refine ((Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds ht)).comp q
      (hsm i q)).congr_of_eventuallyEq ?_
    filter_upwards [(hsm i).continuous.continuousAt.preimage_mem_nhds
      (Ψ.open_target.mem_nhds ht)] with y hy
    refine hj ?_
    rw [hjb, Function.comp_apply]
    exact ((heq (Ψ.map_target hy)).trans (Ψ.right_inv hy)).symm
  refine ⟨⟨Skein.bandSet b', n, b', ⟨hsm', fun i s t => hj (by rw [hjb, hjb, hper]),
    fun i s t ht => ?_, fun i k s t s' t' ht ht' h => hinj i k s t s' t' ht ht'
      (by rw [← hjb, ← hjb, h]), fun i s t _ => ?_⟩, rfl⟩, ?_⟩
  · have hjd : MDifferentiableAt I I' j (b' i (s, t)) :=
      (hloc _ (hb' i (s, t))).contMDiffAt.mdifferentiableAt (by norm_num)
    have hc := mfderiv_comp (s, t) hjd ((hsm' i).mdifferentiable (by norm_num) (s, t))
    rw [show j ∘ b' i = b i from funext fun q => hjb i q] at hc
    intro u v huv
    refine himm i s t ht ?_
    rw [hc]
    exact congrArg (mfderiv I I' j (b' i (s, t))) huv
  · exact (I.isInteriorPoint_or_isBoundaryPoint _).resolve_right (hb' i (s, t))
  · ext x
    constructor
    · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, (hjb i (s, t)).symm⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨b' i (s, t), ⟨i, s, t, ht, rfl⟩, hjb i (s, t)⟩

open TorusCores in
/-- Two pieces gluing to the 3-sphere along a torus, the first cut out as `normSq₂ ≤ 1/2`, contain
framed links around their cores with the values of the unknots and of the Hopf link; the first
link is the image of a link under every parametrisation of the inside of the first piece. -/
theorem exists_torusCores_of_isGluing (p : ℕ) (A : ℂˣ)
    {H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended}
    {N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty}
    {j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier}
    {j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier}
    (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂)
    (hr : range j₁ =
      {x | normSq₂ (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2})
    (hbd : ∀ w, w ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier ↔
      normSq₂ (CGP.UnitBall.s3Diffeo.symm (j₁ w) : EuclideanSpace ℝ (Fin 4)) = 1 / 2) :
    ∃ (L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier)
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
      (Λ₁ Λ₂ Λ₃ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (a b : ℤ),
      (L : Set H.toBordismB.carrier).Nonempty ∧
      (∀ (F : Type) [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
        [IsManifold (𝓡 2) ∞ F] (ι : F × ℝ → H.toBordismB.carrier),
        IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι → Injective ι →
        range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ →
        ∃ L' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), ι '' (L' : Set (F × ℝ)) = L) ∧
      CGP.UnitBall.s3Diffeo '' Λ₁ = j₁ '' L ∧ CGP.UnitBall.s3Diffeo '' Λ₂ = j₂ '' K ∧
      CGP.UnitBall.s3Diffeo '' Λ₃ = j₁ '' L ∪ j₂ '' K ∧
      IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ₁
        (eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) ∧
      IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ₂
        (eta p A * (((twistFactor A 1 ^ b : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) ∧
      IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ₃
        (eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) * (-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
          (((twistFactor A 1 ^ b : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) := by
  have hg : BordismB.IsGluing H.toBordismB N.toBordismB (BordismB.sphere 2) j₁ j₂ := hG.1
  let ι₀ : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  let ι₁ : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩
  let a := (thinTube.corePair 0).sphereLinkingNumber 0 1
  let b := (thinTube.corePair 1).sphereLinkingNumber 0 1
  have ha := isPairValue_band_one p A ι₀
  have hb := isPairValue_band_one p A ι₁
  have hab := isPairValue_band_two p A
  have hψ : ∀ (i : Fin 2) (q : ℝ × ℂ),
      CGP.UnitBall.s3Diffeo.symm (CGP.UnitBall.s3Diffeo (thinTube i q)) = thinTube i q :=
    fun i q => CGP.UnitBall.s3Diffeo.symm_apply_apply _
  have hband : ∀ i : Fin 2, Skein.IsBandFamily (𝓡∂ (2 + 1)) fun (_ : Fin 1) (q : ℝ × ℝ) =>
      CGP.UnitBall.s3Diffeo (thinTube i (2 * Real.pi * q.1, (q.2 : ℂ))) := fun i =>
    Skein.IsBandFamily.comp_of_preserves (o := Manifold.sphereOrientation (2 + 1))
      (o' := (BordismB.sphere 2).orientation)
      (thinTube.isBandFamily (ι := fun _ : Fin 1 => i) fun _ _ _ => Subsingleton.elim _ _)
      CGP.UnitBall.s3Diffeo.contMDiff CGP.UnitBall.s3Diffeo.injective
      (Manifold.ModelChange.preserves_equiv _ _ _)
  obtain ⟨L, hL⟩ := exists_framedLink_preimage (BordismB.IsGluing.injective_left hg)
    (fun w hw => (hg.2.2.2.1 w fun h => hw (H.toBordismB.boundary_eq ▸ Or.inr h)).1)
    (hband 0) fun _ q => by
      have hlt := normSq₂_thinTube_zero (2 * Real.pi * q.1, (q.2 : ℂ))
      obtain ⟨w, hw⟩ : CGP.UnitBall.s3Diffeo (thinTube 0 (2 * Real.pi * q.1, (q.2 : ℂ))) ∈
          range j₁ := by
        rw [hr, mem_ofPred_eq, hψ]
        exact hlt.le
      refine ⟨w, fun h => ?_, hw⟩
      have h' := (hbd w).1 h
      rw [hw, hψ] at h'
      exact hlt.ne h'
  obtain ⟨K, hK⟩ := exists_framedLink_preimage hg.2.1.2
    (fun w hw => (hg.2.2.2.2.1 w fun h => hw (N.toBordismB.boundary_eq ▸ Or.inl h)).1)
    (hband 1) fun _ q => by
      have hlt := normSq₂_thinTube_one (2 * Real.pi * q.1, (q.2 : ℂ))
      obtain ⟨w, hw⟩ | ⟨w, hw⟩ := (eq_univ_iff_forall.1 hg.2.2.1.1)
        (CGP.UnitBall.s3Diffeo (thinTube 1 (2 * Real.pi * q.1, (q.2 : ℂ))))
      · have hm := mem_range_self (f := j₁) w
        rw [hw, hr, mem_ofPred_eq, hψ] at hm
        linarith
      · refine ⟨w, fun h => ?_, hw⟩
        rw [N.toBordismB.boundary_eq] at h
        rcases h with ⟨⟨t, y⟩, ht, rfl⟩ | ⟨⟨t, y⟩, -, -⟩
        · have ht' : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext
            (ht.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
          subst ht'
          have hj : j₁ (H.toBordismB.outCollar (Manifold.halfLineMk 0, y)) =
              j₂ (N.toBordismB.inCollar (Manifold.halfLineMk 0, y)) :=
            (hg.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩
          have hB : H.toBordismB.outCollar (Manifold.halfLineMk 0, y) ∈
              (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier := by
            rw [H.toBordismB.boundary_eq]
            exact Or.inr ⟨_, ht, rfl⟩
          have h' := (hbd _).1 hB
          rw [hj, hw, hψ] at h'
          exact hlt.ne' h'
        · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
  have himage : ∀ (i : Fin 2) (ι : Fin 1 ↪ Fin 2), ι 0 = i →
      Skein.bandSet (fun (_ : Fin 1) (q : ℝ × ℝ) =>
        CGP.UnitBall.s3Diffeo (thinTube i (2 * Real.pi * q.1, (q.2 : ℂ)))) =
      CGP.UnitBall.s3Diffeo '' (thinTube.band ι : Set _) := fun i ι hi => by
    show _ = CGP.UnitBall.s3Diffeo ''
      Skein.bandSet (fun (j : Fin 1) (q : ℝ × ℝ) => thinTube (ι j) (q.1, (q.2 : ℂ)))
    rw [← thinTube.bandSet_rescale ι]
    ext x
    constructor
    · rintro ⟨j, s, t, ht, rfl⟩
      exact ⟨_, ⟨0, s, t, ht, rfl⟩, by beta_reduce; rw [hi]⟩
    · rintro ⟨_, ⟨j, s, t, ht, rfl⟩, rfl⟩
      exact ⟨0, s, t, ht, by beta_reduce; rw [Subsingleton.elim j 0, hi]⟩
  have h₁ : CGP.UnitBall.s3Diffeo '' (thinTube.band ι₀ : Set _) = j₁ '' L :=
    (himage 0 ι₀ rfl).symm.trans hL.symm
  have h₂ : CGP.UnitBall.s3Diffeo '' (thinTube.band ι₁ : Set _) = j₂ '' K :=
    (himage 1 ι₁ rfl).symm.trans hK.symm
  have hne : (L : Set H.toBordismB.carrier).Nonempty := by
    refine Set.Nonempty.of_image (f := j₁) ?_
    rw [hL]
    exact ⟨_, 0, 0, 0, by simp, rfl⟩
  refine ⟨L, K, _, _, _, a, b, hne, fun F _ _ _ _ ι hι hι' hιr => ?_, h₁, h₂, ?_, ha, hb, hab⟩
  · obtain ⟨L', hL'⟩ := exists_framedLink_preimage (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (j := j₁ ∘ ι)
      ((BordismB.IsGluing.injective_left hg).comp hι')
      (fun w _ => (hι w).comp _ _ (hg.isLocalDiffeomorphAt_left _ fun h => by
        have : ι w ∈ range ι := mem_range_self w
        rw [hιr, mem_compl_iff, H.toBordismB.boundary_eq] at this
        exact this (Or.inr h))) (hband 0) fun _ q => by
      have hlt := normSq₂_thinTube_zero (2 * Real.pi * q.1, (q.2 : ℂ))
      obtain ⟨w, hw⟩ : CGP.UnitBall.s3Diffeo (thinTube 0 (2 * Real.pi * q.1, (q.2 : ℂ))) ∈
          range j₁ := by
        rw [hr, mem_ofPred_eq, hψ]
        exact hlt.le
      have hwb : w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier := fun h => by
        have h' := (hbd w).1 h
        rw [hw, hψ] at h'
        exact hlt.ne h'
      obtain ⟨u, rfl⟩ : w ∈ range ι := hιr ▸ hwb
      exact ⟨u, fun h => (ModelWithCorners.Boundaryless.boundary_eq_empty (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
        (M := F × ℝ) ▸ h : u ∈ (∅ : Set (F × ℝ))), hw⟩
    refine ⟨L', (BordismB.IsGluing.injective_left hg).image_injective ?_⟩
    show j₁ '' (ι '' (L' : Set (F × ℝ))) = j₁ '' L
    rw [image_image, hL]
    exact hL'
  rw [← h₁, ← h₂, ← image_union]
  congr 1
  show Skein.bandSet (fun (j : Fin 2) (q : ℝ × ℝ) => thinTube j (q.1, (q.2 : ℂ))) =
    Skein.bandSet (fun (j : Fin 1) (q : ℝ × ℝ) => thinTube (ι₀ j) (q.1, (q.2 : ℂ))) ∪
      Skein.bandSet (fun (j : Fin 1) (q : ℝ × ℝ) => thinTube (ι₁ j) (q.1, (q.2 : ℂ)))
  ext x
  constructor
  · rintro ⟨j, s, t, ht, rfl⟩
    revert j
    exact Fin.forall_fin_two.2 ⟨Or.inl ⟨0, s, t, ht, rfl⟩, Or.inr ⟨0, s, t, ht, rfl⟩⟩
  · rintro (⟨j, s, t, ht, rfl⟩ | ⟨j, s, t, ht, rfl⟩)
    · exact ⟨0, s, t, ht, rfl⟩
    · exact ⟨1, s, t, ht, rfl⟩

/-- The 3-sphere of weight `0` is glued from two solid tori which contain framed links `L` and
`K`, around their cores, such that for some integers `a`, `b`, with `μ = -A³` and
`δ = -A² - A⁻²`, the link `L` alone has the value `η μ^a δ`, the link `K` alone `η μ^b δ`, and
their union `η μ^a (-A⁴ - A⁻⁴) μ^b δ`.  The link `L` is not empty. -/
theorem exists_torusCores (p : ℕ) (A : ℂˣ) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty)
      (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier)
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
      (Λ₁ Λ₂ Λ₃ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (a b : ℤ),
      H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂ ∧ (L : Set H.toBordismB.carrier).Nonempty ∧
      CGP.UnitBall.s3Diffeo '' Λ₁ = j₁ '' L ∧ CGP.UnitBall.s3Diffeo '' Λ₂ = j₂ '' K ∧
      CGP.UnitBall.s3Diffeo '' Λ₃ = j₁ '' L ∪ j₂ '' K ∧
      IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ₁
        (eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) ∧
      IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ₂
        (eta p A * (((twistFactor A 1 ^ b : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) ∧
      IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ₃
        (eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) * (-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
          (((twistFactor A 1 ^ b : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) := by
  obtain ⟨H, N, j₁, j₂, hG, -, hr, hbd⟩ := exists_torusGluing
  obtain ⟨L, K, Λ₁, Λ₂, Λ₃, a, b, hne, -, h⟩ := exists_torusCores_of_isGluing p A hG hr hbd
  exact ⟨H, N, j₁, j₂, L, K, Λ₁, Λ₂, Λ₃, a, b, hG, hne, h⟩

end WRT

end
