import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceBall
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceInward
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceParity
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceTrivialisation

/-!
# The spin structure of the trace of an even framed link

The trace of a link with even framings has trivial tangent bundle, extending the one of the ball,
so it has a spin structure. Read on a framed knot off the link it is one more than the framing
number: it restricts at the boundary to the spin structure of the empty sublink.

## Main results

* `Canon.Bordism.exists_isSpinExtension`
* `Canon.RokhlinTrace.exists_isSpinExtension_traceBordism`
-/

noncomputable section

open Set Function Topology Metric Module Quaternion
open Canon.Manifold
open scoped Quaternion Real Manifold ContDiff

namespace Canon

/-- A spin structure of a bordism restricts to the incoming boundary. -/
theorem Bordism.exists_isSpinExtension {M : ClosedOrientedManifold 3}
    (W : Bordism M (ClosedOrientedManifold.empty 3)) (τ : ManifoldSpinStructure W.orientation 4) :
    ∃ s : ManifoldSpinStructure M.orientation 3, W.IsSpinExtension τ s := by
  have hι : Continuous (tangentMap (𝓡 3) (collarModel 3) fun x => W.inCollar (x, 0)) :=
    (W.isLocalDiffeomorph_inCollar.contMDiff.comp
      (contMDiff_id.prodMk contMDiff_const)).continuous_tangentMap (by simp)
  have hw : Continuous fun x : M.carrier => W.collarTangent ⟨x, 0⟩ 1 := by
    have hc : Continuous (tangentMap (collarModel 3) (collarModel 3) W.inCollar) :=
      W.isLocalDiffeomorph_inCollar.contMDiff.continuous_tangentMap (by simp)
    exact hc.comp ((contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3)) (n := 0) (IB := 𝓡 3)).continuous.prodMk
        continuous_const))
  have heq : ∀ e : PositiveFrames M.orientation 3,
      Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) (fun x => W.inCollar (x, 0)) (e.1 i))
        (W.collarTangent ⟨PositiveFrames.foot M.orientation 3 e, 0⟩ 1) = W.boundaryTuple e.1 :=
          fun e => by
    simp only [tangentMap_inCollar_zero]
    rfl
  have hpos : ∀ e : PositiveFrames M.orientation 3, IsPositiveTangentFrame W.orientation
      (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) (fun x => W.inCollar (x, 0)) (e.1 i))
        ((⟨_, hw⟩ : C(M.carrier, _)) (PositiveFrames.foot M.orientation 3 e))) := fun e => by
    show IsPositiveTangentFrame W.orientation (Fin.snoc _ (W.collarTangent _ 1))
    rw [heq]
    exact W.isPositiveTangentFrame_boundaryTuple e.2
  have hΦ : completion hι ⟨_, hw⟩ hpos = W.boundaryFrame :=
    ContinuousMap.ext fun e => Subtype.ext (heq e)
  exact ⟨⟨finrank_euclideanSpace_fin, τ.monodromy.comp (singularHomologyMap 1 W.boundaryFrame),
    fun γ hγ => by
      rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, ← hΦ]
      exact τ.monodromy_planeTurn _ (isPlaneTurn_completion hγ)⟩, rfl⟩

namespace SpinBall

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : ManifoldOrientation I M} {L : M → E →L[ℝ] ℍ[ℝ]}

/-- The monodromy of the structure of a trivialisation is one exactly when the images of the
first three vectors turn oddly. -/
theorem monodromy_spinStructureOfTrivialization
    (hL : Continuous fun v : TangentBundle I M => L v.proj v.2) (hd : ∀ x, Bijective (L x))
    (hE : finrank ℝ E = 4) (γ : C(Circle, PositiveFrames o 4)) :
    (spinStructureOfTrivialization (o := o) hL hd hE).monodromy (closedCurveClass γ) = 1 ↔
      HasOddTurn fun t => (frameImage L (γ (Circle.exp (2 * π * t))) 0,
        frameImage L (γ (Circle.exp (2 * π * t))) 1,
          frameImage L (γ (Circle.exp (2 * π * t))) 2) := by
  show parity (singularHomologyMap 1 (frameMapPair hL hd) (closedCurveClass γ)) = 1 ↔ _
  rw [singularHomologyMap_closedCurveClass]
  constructor
  · exact fun h => ⟨(frameMapPair hL hd).comp γ, fun t => rfl, h⟩
  · rintro ⟨δ, hδ, h⟩
    rwa [show (frameMapPair hL hd).comp γ = δ from ContinuousMap.ext fun z => by
      obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      rw [show a = 2 * π * (a / (2 * π)) by field_simp]
      exact Subtype.ext (hδ _).symm]

/-- The segment from the last of three vectors to a vector independent of them keeps the three
independent. -/
theorem linearIndependent_segment {a b c r : ℍ[ℝ]} {s : ℝ}
    (h : ∀ x y z w : ℝ, x • a + y • b + z • c + w • r = 0 → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) :
    LinearIndependent ℝ ![a, b, (1 - s) • c + s • r] := by
  refine linearIndependent_triple_iff.2 fun x y z e => ?_
  obtain ⟨hx, hy, hz, hw⟩ := h x y (z * (1 - s)) (z * s)
    (by linear_combination (norm := module) e)
  exact ⟨hx, hy, by linear_combination hz + hw⟩

end SpinBall

namespace RokhlinTrace

open SpinBall

variable {L : Link} [NeZero L.numComponents]
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : L.IsOpenTubeFamily τ)

open scoped Classical in
/-- A point of four-space in the ball piece. -/
def ballLift (L : Link) (x : V) : ballPart L :=
  if hx : x ∈ ballPart L then ⟨x, hx⟩ else ⟨0, zero_mem_ballPart⟩

omit [NeZero L.numComponents] in
theorem coe_ballLift {x : V} (hx : x ∈ ballPart L) : (ballLift L x : V) = x := by
  simp [ballLift, hx]

/-- Four-space, where it is the ball piece, in the interior of the trace. -/
def ballEmbedding (x : V) : TraceInterior h :=
  OpenGluing.left (gluingMap h) (ballLift L x)

omit [NeZero L.numComponents] in
theorem isLocalDiffeomorphAt_ballLift {x : V} (hx : x ∈ ballPart L) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (ballLift L) x := by
  have he : Subtype.val ∘ ballLift L =ᶠ[𝓝 x] id := by
    filter_upwards [(ballPart L).isOpen.mem_nhds hx] with y hy using coe_ballLift hy
  refine ((ballPart L).isLocalDiffeomorph_val _).of_comp ?_
    (((Diffeomorph.refl 𝓘(ℝ, V) V ∞).isLocalDiffeomorph x).congr_of_eventuallyEq he)
  exact IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_id.congr he.symm)

theorem isLocalDiffeomorphAt_ballEmbedding {x : V} (hx : x ∈ ballPart L) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (ballEmbedding h) x :=
  (isLocalDiffeomorphAt_ballLift hx).comp (K := 𝓘(ℝ, V)) (P := TraceInterior h)
    (OpenGluing.isLocalDiffeomorph_left _)

variable (T : TraceInterior h → V →L[ℝ] ℍ[ℝ])

/-- A trivialisation of the trace read on the ball piece. -/
def spaceReading (x : V) : V →L[ℝ] ℍ[ℝ] :=
  (T (ballEmbedding h x)).comp (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (ballEmbedding h) x)

theorem bijective_spaceReading (hb : ∀ x, Bijective (T x)) {x : V} (hx : x ∈ ballPart L) :
    Bijective (spaceReading h T x) :=
  (hb _).comp (bijective_differential (isLocalDiffeomorphAt_ballEmbedding h hx) (by simp))

/-- The reading on the ball piece is continuous. -/
theorem continuous_spaceReading
    (hT : Continuous fun v : TangentBundle 𝓘(ℝ, V) (TraceInterior h) => T v.proj v.2)
    {X : Type*} [TopologicalSpace X] {x v : X → V} (hx : Continuous x) (hv : Continuous v)
    (hmem : ∀ p, x p ∈ ballPart L) : Continuous fun p => spaceReading h T (x p) (v p) := by
  have hU : IsOpen (ballPart L : Set V) := (ballPart L).isOpen
  have hm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) 1 (ballEmbedding h) (ballPart L : Set V) := fun y hy =>
    ((isLocalDiffeomorphAt_ballEmbedding h hy).contMDiffAt.of_le (by simp)).contMDiffWithinAt
  have ht := hm.continuousOn_tangentMapWithin le_rfl hU.uniqueMDiffOn
  have hxv : Continuous fun p => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm (x p, v p) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp (hx.prodMk hv)
  refine (hT.comp (ht.comp_continuous hxv fun p => hmem p)).congr fun p => ?_
  show T (ballEmbedding h (x p))
    (mfderivWithin 𝓘(ℝ, V) 𝓘(ℝ, V) (ballEmbedding h) (ballPart L : Set V) (x p) (v p)) = _
  rw [mfderivWithin_of_isOpen hU (hmem p)]
  rfl

/-- Near the centre the reading is the fixed equivalence. -/
theorem spaceReading_of_norm_lt {e : V ≃L[ℝ] ℍ[ℝ]}
    (hTe : ∀ a : ballPart L, ‖(a : V)‖ < Real.exp (-1) → ∀ v : V,
      T (OpenGluing.left (gluingMap h) a)
          (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (OpenGluing.left (gluingMap h)) a v) =
        e (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : ballPart L → V) a v))
    {x : V} (hx : ‖x‖ < Real.exp (-1)) (v : V) : spaceReading h T x v = e v := by
  have hmem : x ∈ ballPart L := .inl (hx.trans (Real.exp_lt_one_iff.2 (by norm_num)))
  have hd := (isLocalDiffeomorphAt_ballLift hmem).mdifferentiableAt (by simp)
  have h₁ : differential 𝓘(ℝ, V) 𝓘(ℝ, V) (ballEmbedding h) x v =
      differential 𝓘(ℝ, V) 𝓘(ℝ, V) (OpenGluing.left (gluingMap h)) (ballLift L x)
        (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (ballLift L) x v) :=
    mfderiv_comp_apply x ((OpenGluing.isLocalDiffeomorph_left _).mdifferentiableAt (by simp)) hd v
  have h₂ : differential 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : ballPart L → V) (ballLift L x)
      (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (ballLift L) x v) = v := by
    refine ((mfderiv_comp_apply x
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hd v).symm).trans ?_
    have he : Subtype.val ∘ ballLift L =ᶠ[𝓝 x] id := by
      filter_upwards [(ballPart L).isOpen.mem_nhds hmem] with y hy using coe_ballLift hy
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  show T _ (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (ballEmbedding h) x v) = _
  rw [h₁]
  refine (hTe (ballLift L x) (by rwa [coe_ballLift hmem]) _).trans ?_
  rw [h₂]

variable {E : SpatialFramedLink}

theorem _root_.Canon.Link.isClosed_image (L : Link) : IsClosed L.image := by
  have := L.isClosed_sphereImage.preimage continuous_toSphereThree
  rwa [Link.sphereImage, preimage_image_eq _ toSphereThree_injective] at this

theorem toSphereThree_notMem_sphereImage {L : Link} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∉ L.image) : toSphereThree y ∉ L.sphereImage :=
  fun ⟨_, hz, h'⟩ => hy (toSphereThree_injective h' ▸ hz)

omit [NeZero L.numComponents] in
/-- The point at a height over a point of space off the link is in the ball piece. -/
theorem smul_spherePoint_mem {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∉ L.image) (r : ℝ) :
    Real.exp r • spherePoint y ∈ ballPart L := by
  have hm : polarChart (toSphereThree y, r) ∈ ballPart L :=
    polarChart_mem_ballPart.2 (Or.inr (toSphereThree_notMem_sphereImage hy))
  have he : polarChart (toSphereThree y, r) = Real.exp r • spherePoint y := rfl
  exact he ▸ hm

/-- The scaled triple that moves down to the sphere turns as that of the sphere. -/
theorem hasOddTurn_descended_iff (K : SpatialFramedLink) (i : Fin K.numComponents) {c : ℝ}
    (hc : 0 < c) :
    HasOddTurn (fun t =>
      (southEquiv (c • fderiv ℝ spherePoint (K.curve i t) (deriv (K.curve i) t)),
        southEquiv (c • fderiv ℝ spherePoint (K.curve i t) (K.framing i t)),
        southEquiv (-spherePoint (K.curve i t)))) ↔ Even (K.framingNumber i) := by
  rw [← hasOddTurn_sphereTriple_iff K i]
  set T₃ := fun t => sphereTriple (K.curve i t) (deriv (K.curve i) t) (K.framing i t)
  have hS3 : Continuous T₃ := continuous_sphereTriple (K.smooth i).continuous
    ((K.smooth i).continuous_deriv (by simp)) (K.isFraming i).smooth.continuous
  have hper : Periodic T₃ 1 := fun t => by
    simp only [T₃, K.periodic i t, GaussIntegral.periodic_deriv (K.periodic i) t,
      (K.isFraming i).periodic t]
  set u := fun t => (T₃ t).1
  set v := fun t => (T₃ t).2.1
  set w := fun t => (T₃ t).2.2
  have hu1 : Periodic u 1 := fun t => congrArg Prod.fst (hper t)
  have hv1 : Periodic v 1 := fun t => congrArg (fun p => p.2.1) (hper t)
  have hw1 : Periodic w 1 := fun t => congrArg (fun p => p.2.2) (hper t)
  have hi : ∀ t, LinearIndependent ℝ ![u t, v t, w t] := fun t =>
    linearIndependent_sphereTriple (K.linearIndependent_deriv_framing i t)
  have hi' : ∀ t, LinearIndependent ℝ ![v t, w t, u t] := fun t =>
    linearIndependent_triple_iff.2 fun p q r e => by
      obtain ⟨h1, h2, h3⟩ := linearIndependent_triple_iff.1 (hi t) r p q
        (by linear_combination (norm := module) e)
      exact ⟨h2, h3, h1⟩
  have hi'' : ∀ t, LinearIndependent ℝ ![u t, w t, -v t] := fun t =>
    linearIndependent_triple_iff.2 fun p q r e => by
      obtain ⟨h1, h2, h3⟩ := linearIndependent_triple_iff.1 (hi t) p (-r) q
        (by linear_combination (norm := module) e)
      exact ⟨h1, h3, neg_eq_zero.1 h2⟩
  have hvc : Continuous v := hS3.snd.fst
  have hwc : Continuous w := hS3.snd.snd
  have huc : Continuous u := hS3.fst
  have s₁ := hasOddTurn_scale hvc hwc huc hv1 hw1 hu1 hi' hc hc one_pos
  have s₂ : HasOddTurn (fun t => (v t, w t, u t)) ↔ HasOddTurn fun t => (u t, w t, -v t) := by
    simpa using hasOddTurn_outerTurn hvc hwc huc hv1 hw1 hu1 hi' (π / 2)
  have s₃ : HasOddTurn (fun t => (u t, v t, w t)) ↔ HasOddTurn fun t => (u t, w t, -v t) := by
    simpa using hasOddTurn_tailTurn huc hS3.snd.fst hwc hu1 hv1 hw1 hi (π / 2)
  rw [show T₃ = fun t => (u t, v t, w t) from rfl, s₃, ← s₂, s₁]
  simp [u, v, w, T₃, sphereTriple]

/-- Vectors tangent to a sphere about the origin and a radial one stay independent. -/
theorem eq_zero_of_spherePoint_combination {y a b : EuclideanSpace ℝ (Fin 3)}
    (hab : LinearIndependent ℝ ![a, b]) {k p q r : ℝ} (hk : k ≠ 0)
    (e : p • (k • fderiv ℝ spherePoint y a) + q • (k • fderiv ℝ spherePoint y b) +
      r • (-spherePoint y) = 0) : p = 0 ∧ q = 0 ∧ r = 0 := by
  have h' := linearIndependent_triple_iff.1 (linearIndependent_sphereTriple (x := y) hab) r (p * k)
    (q * k) (by
      rw [← map_zero southEquiv, ← e]
      simp only [sphereTriple, map_add, map_smul]
      module)
  exact ⟨by simpa [hk] using h'.2.1, by simpa [hk] using h'.2.2, h'.1⟩

/-- The triple of a framed knot and a tangent third vector, read over the sphere of height `η`,
turns oddly exactly when the framing number is even. -/
theorem hasOddTurn_spaceReading_iff
    (hT : Continuous fun v : TangentBundle 𝓘(ℝ, V) (TraceInterior h) => T v.proj v.2)
    (hTb : ∀ x, Bijective (T x))
    (hTe : ∀ a : ballPart L, ‖(a : V)‖ < Real.exp (-1) → ∀ v : V,
      T (OpenGluing.left (gluingMap h) a)
          (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (OpenGluing.left (gluingMap h)) a v) =
        southEquiv (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : ballPart L → V) a v))
    (K : SpatialFramedLink) (i : Fin K.numComponents) (hoff : ∀ t, K.curve i t ∉ L.image)
    (η : ℝ) (C : ℝ → ℍ[ℝ]) (hC : Continuous C) (hC1 : Periodic C 1)
    (hCt : ∀ t, ∃ c, C t = spaceReading h T (Real.exp η • spherePoint (K.curve i t))
      (Real.exp η • fderiv ℝ spherePoint (K.curve i t) c))
    (h3 : ∀ t, LinearIndependent ℝ ![
      spaceReading h T (Real.exp η • spherePoint (K.curve i t))
        (Real.exp η • fderiv ℝ spherePoint (K.curve i t) (deriv (K.curve i) t)),
      spaceReading h T (Real.exp η • spherePoint (K.curve i t))
        (Real.exp η • fderiv ℝ spherePoint (K.curve i t) (K.framing i t)), C t]) :
    HasOddTurn (fun t =>
      (spaceReading h T (Real.exp η • spherePoint (K.curve i t))
        (Real.exp η • fderiv ℝ spherePoint (K.curve i t) (deriv (K.curve i) t)),
      spaceReading h T (Real.exp η • spherePoint (K.curve i t))
        (Real.exp η • fderiv ℝ spherePoint (K.curve i t) (K.framing i t)), C t)) ↔
      Even (K.framingNumber i) := by
  set a := deriv (K.curve i) with ha'
  set b := K.framing i with hb'
  have hx : Continuous (K.curve i) := (K.smooth i).continuous
  have ha : Continuous a := (K.smooth i).continuous_deriv (by simp)
  have hb : Continuous b := (K.isFraming i).smooth.continuous
  have hab := K.linearIndependent_deriv_framing i
  let r : ℝ × ℝ → ℝ := fun p => (1 - p.1) * η + p.1 * -2
  have hr : Continuous r := by fun_prop
  let P : ℝ × ℝ → V := fun p => Real.exp (r p) • spherePoint (K.curve i p.2)
  have hPm : ∀ p, P p ∈ ballPart L := fun p => smul_spherePoint_mem (hoff p.2) _
  have hPc : Continuous P := (Real.continuous_exp.comp hr).smul
    (contDiff_spherePoint.continuous.comp (hx.comp continuous_snd))
  let A : ℝ × ℝ → ℍ[ℝ] := fun p => spaceReading h T (P p)
    (Real.exp (r p) • fderiv ℝ spherePoint (K.curve i p.2) (a p.2))
  let B : ℝ × ℝ → ℍ[ℝ] := fun p => spaceReading h T (P p)
    (Real.exp (r p) • fderiv ℝ spherePoint (K.curve i p.2) (b p.2))
  let R : ℝ × ℝ → ℍ[ℝ] := fun p => spaceReading h T (P p) (-spherePoint (K.curve i p.2))
  have hD : ∀ v : ℝ → EuclideanSpace ℝ (Fin 3), Continuous v → Continuous fun p : ℝ × ℝ =>
      Real.exp (r p) • fderiv ℝ spherePoint (K.curve i p.2) (v p.2) := fun v hv =>
    (Real.continuous_exp.comp hr).smul
      (((contDiff_spherePoint.continuous_fderiv (by simp)).comp (hx.comp continuous_snd)).clm_apply
        (hv.comp continuous_snd))
  have hA : Continuous A := continuous_spaceReading h T hT hPc (hD a ha) hPm
  have hB : Continuous B := continuous_spaceReading h T hT hPc (hD b hb) hPm
  have hR : Continuous R := continuous_spaceReading h T hT hPc
    (contDiff_spherePoint.continuous.comp (hx.comp continuous_snd)).neg hPm
  have hinj : ∀ p, Injective (spaceReading h T (P p)) := fun p =>
    (bijective_spaceReading h T hTb (hPm p)).1
  have hper : ∀ s t, A (s, t + 1) = A (s, t) ∧ B (s, t + 1) = B (s, t) ∧ R (s, t + 1) = R (s, t) :=
    fun s t => by
      simp only [A, B, R, P, r, ha', hb', K.periodic i t,
        GaussIntegral.periodic_deriv (K.periodic i) t,
        (K.isFraming i).periodic t, and_self]
  have hr0 : ∀ t, r (0, t) = η := fun t => by simp [r]
  -- the inward radius replaces the last vector
  have hseg := hasOddTurn_iff_of_homotopy
    (F := fun p : ℝ × ℝ => (A (0, p.2), B (0, p.2), (1 - p.1) • C p.2 + p.1 • R (0, p.2)))
    (by fun_prop) (fun p => ?_) fun s t => by simp only [(hper 0 t).1, (hper 0 t).2, hC1 t]
  rotate_left
  · obtain ⟨c, hc⟩ := hCt p.2
    have h3' := h3 p.2
    refine linearIndependent_segment fun u v w m e => ?_
    have e' : u • (Real.exp η • fderiv ℝ spherePoint (K.curve i p.2) (a p.2)) +
        v • (Real.exp η • fderiv ℝ spherePoint (K.curve i p.2) (b p.2)) +
        w • (Real.exp η • fderiv ℝ spherePoint (K.curve i p.2) c) +
        m • (-spherePoint (K.curve i p.2)) = 0 :=
      hinj (0, p.2) (by simpa [A, B, R, P, hr0, hc] using e)
    have hm : m = 0 := by
      have := congrArg (inner ℝ (spherePoint (K.curve i p.2))) e'
      simpa [inner_add_right, inner_smul_right, inner_spherePoint_fderiv, inner_neg_right,
        norm_spherePoint] using this
    rw [hm, zero_smul, add_zero] at e
    obtain ⟨hu, hv, hw⟩ := linearIndependent_triple_iff.1 h3' u v w (by
      simpa [A, B, P, hr0] using e)
    exact ⟨hu, hv, hw, hm⟩
  -- the point moves down into the ball
  have hdown := hasOddTurn_iff_of_homotopy (F := fun p => (A p, B p, R p))
    (hA.prodMk (hB.prodMk hR)) (fun p => linearIndependent_triple_iff.2 fun u v w e =>
      eq_zero_of_spherePoint_combination (hab p.2) (Real.exp_pos (r p)).ne'
        (hinj p (by simpa [A, B, R] using e))) fun s t => by simp only [hper s t]
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at hseg
  have hlt : ∀ t, ‖Real.exp (-2) • spherePoint (K.curve i t)‖ < Real.exp (-1) := fun t => by
    rw [norm_smul, norm_spherePoint, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_exp.2 (by norm_num)
  simp only [A, B, R, P, hr0] at hseg
  refine hseg.trans ?_
  simp only [A, B, R, P, hr0, show ∀ t, r (1, t) = -2 from fun t => by simp [r],
    spaceReading_of_norm_lt h T hTe (hlt _)] at hdown
  exact hdown.trans (hasOddTurn_descended_iff K i (Real.exp_pos _))

variable {M : ClosedOrientedManifold 3} [NeZero E.numComponents]
  {τE : Fin E.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M.carrier} {σ : Fin E.numComponents → ℝ × ℂ → M.carrier}

/-- A trivialisation of the interior pulled back to the trace. -/
def pullTrivialization {g : E.toLink.IsSurgeryGluing M.orientation τE ψ σ}
    (T : TraceInterior g.tubes → V →L[ℝ] ℍ[ℝ]) (j : (traceBordism g).carrier →
      TraceInterior g.tubes)
    (x : (traceBordism g).carrier) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℍ[ℝ] :=
  (T (j x)).comp (differential (collarModel 3) 𝓘(ℝ, V) j x)

/-- On the boundary, off the link, the pulled back trivialisation reads space at height `η`. -/
theorem pullTrivialization_collarTangent (g : E.toLink.IsSurgeryGluing M.orientation τE ψ σ)
    (T : TraceInterior g.tubes → V →L[ℝ] ℍ[ℝ])
    {j : (traceBordism g).carrier → TraceInterior g.tubes}
      (hj : ContMDiff (collarModel 3) 𝓘(ℝ, V) 1 j)
    {η : ℝ} (hjη : ∀ q (hq : q ∉ E.toLink.sphereImage),
      j ((traceBordism g).inCollar (ψ q, 0)) = OpenGluing.left (gluingMap g.tubes)
        ⟨polarChart (q, η), polarChart_mem_ballPart.2 (.inr hq)⟩)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∉ E.toLink.image) (v : EuclideanSpace ℝ (Fin 3))
    {u : TangentBundle (collarModel 3) (traceBordism g).carrier}
    (hu : u = (traceBordism g).collarTangent
      (tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) ⟨y, v⟩) 0) :
    pullTrivialization T j u.proj u.2 = spaceReading g.tubes T (Real.exp η • spherePoint y)
      (Real.exp η • fderiv ℝ spherePoint y v) := by
  subst hu
  rw [← Bordism.tangentMap_inCollar_zero]
  let ι := fun z => (traceBordism g).inCollar (z, (0 : EuclideanHalfSpace 1))
  have hι : MDifferentiable (𝓡 3) (collarModel 3) ι :=
    ((traceBordism g).isLocalDiffeomorph_inCollar.contMDiff.comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) y :=
    ((g.exterior_localDiffeomorph _ (toSphereThree_notMem_sphereImage hy)).mdifferentiableAt
      (by simp)).comp _ ((contMDiff_toSphereThree y).mdifferentiableAt (by simp))
  have hjd : MDifferentiable (collarModel 3) 𝓘(ℝ, V) j := hj.mdifferentiable (by simp)
  have hk : HasFDerivAt (fun z => Real.exp η • spherePoint z)
      (Real.exp η • fderiv ℝ spherePoint y) y :=
    ((contDiff_spherePoint.differentiable (by simp)) y).hasFDerivAt.const_smul (Real.exp η)
  have hcomp : j ∘ ι ∘ (ψ ∘ toSphereThree) =ᶠ[𝓝 y]
      ballEmbedding g.tubes ∘ fun z => Real.exp η • spherePoint z := by
    filter_upwards [E.toLink.isClosed_image.isOpen_compl.mem_nhds hy] with z hz
    refine (hjη (toSphereThree z) (toSphereThree_notMem_sphereImage hz)).trans
      (congrArg (OpenGluing.left _) (Subtype.ext ?_))
    exact (coe_ballLift (smul_spherePoint_mem hz η)).symm
  show T (j (ι ((ψ ∘ toSphereThree) y))) (differential (collarModel 3) 𝓘(ℝ, V) j _
    (differential (𝓡 3) (collarModel 3) ι _
      (differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) y v))) = _
  have e₁ := mfderiv_comp_apply y ((hjd _).comp _ (hι _)) hψd v
  have e₂ := mfderiv_comp_apply ((ψ ∘ toSphereThree) y) (hjd _) (hι _)
    (differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) y v)
  have e₃ := mfderiv_comp_apply y
    ((isLocalDiffeomorphAt_ballEmbedding g.tubes (smul_spherePoint_mem hy η)).mdifferentiableAt
      (by simp)) hk.differentiableAt.mdifferentiableAt v
  rw [show j (ι ((ψ ∘ toSphereThree) y)) =
    ballEmbedding g.tubes (Real.exp η • spherePoint y) from hcomp.eq_of_nhds]
  refine congrArg (T _) ?_
  refine (e₂.symm.trans e₁.symm).trans ?_
  rw [show (j ∘ ι) ∘ ψ ∘ toSphereThree = j ∘ ι ∘ (ψ ∘ toSphereThree) from rfl, hcomp.mfderiv_eq]
  refine e₃.trans ?_
  rw [mfderiv_eq_fderiv, hk.fderiv]
  rfl

/-- The trace of a link with even framings has a spin structure, which restricts to one with the
parity of the empty sublink. -/
theorem exists_isSpinExtension_traceBordism
    (hτ : E.toLink.HasTubeFramings τE E.framingNumber)
    (g : E.toLink.IsSurgeryGluing M.orientation τE ψ σ) (heven : ∀ i, Even (E.framingNumber i)) :
    ∃ (τW : ManifoldSpinStructure (traceBordism g).orientation 4)
      (s : ManifoldSpinStructure M.orientation 3),
      (traceBordism g).IsSpinExtension τW s ∧ E.HasSublinkParity ∅ s ψ := by
  choose Q hQc hQb hQ using fun i => exists_handleData hτ i (heven i)
  obtain ⟨T, hT, hTb, hTe⟩ := exists_trivialization g.tubes southEquiv Q hQc hQb hQ
  obtain ⟨jm, η, hj, hjb, -, -, -, hjη⟩ := exists_inwardMap g
  have hLW : Continuous fun v : TangentBundle (collarModel 3) (traceBordism g).carrier =>
      pullTrivialization T jm v.proj v.2 :=
    hT.comp (hj.continuous_tangentMap le_rfl)
  have hLb : ∀ x, Bijective (pullTrivialization T jm x) := fun x => (hTb _).comp (hjb x)
  set τW := spinStructureOfTrivialization (o := (traceBordism g).orientation) hLW hLb (by simp)
  obtain ⟨s, hs⟩ := (traceBordism g).exists_isSpinExtension τW
  refine ⟨τW, s, hs, fun K i hoff γ hγ lk _ => ?_⟩
  rw [Finset.sum_empty, add_zero]
  have hjη0 : ∀ q (hq : q ∉ E.toLink.sphereImage),
      jm ((traceBordism g).inCollar (ψ q, 0)) = OpenGluing.left (gluingMap g.tubes)
        ⟨polarChart (q, η 0), polarChart_mem_ballPart.2 (.inr hq)⟩ := fun q hq => by
    rw [← hjη q hq 0 le_rfl, show halfLineMk 0 = (0 : EuclideanHalfSpace 1) from
      halfLineCoord_injective (by simp)]
  set δ := (traceBordism g).boundaryFrame.comp γ
  have hker : s.monodromy (closedCurveClass γ) = τW.monodromy (closedCurveClass δ) := by
    rw [← hs, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  have hfr : ∀ (t : ℝ) (k : Fin 3), (δ (Circle.exp (2 * π * t))).1 k.castSucc =
      (traceBordism g).collarTangent ((γ (Circle.exp (2 * π * t))).1 k) 0 := fun t k => by
    show (traceBordism g).boundaryTuple (γ _).1 k.castSucc = _
    rw [Bordism.boundaryTuple, Fin.snoc_castSucc]
  have himg : ∀ (t : ℝ) (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
      (γ (Circle.exp (2 * π * t))).1 k = tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
        (ψ ∘ toSphereThree) ⟨K.curve i t, v⟩ →
      frameImage (pullTrivialization T jm) (δ (Circle.exp (2 * π * t))) k.castSucc =
        spaceReading g.tubes T (Real.exp (η 0) • spherePoint (K.curve i t))
          (Real.exp (η 0) • fderiv ℝ spherePoint (K.curve i t) v) := fun t k v hv =>
    pullTrivialization_collarTangent g T hj hjη0 (hoff t) v
      (u := (δ (Circle.exp (2 * π * t))).1 k.castSucc) (by rw [hfr, hv])
  have h2c : ∀ t, ∃ c, (γ (Circle.exp (2 * π * t))).1 2 = tangentMap
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) ⟨K.curve i t, c⟩ := fun t => by
    obtain ⟨y₀, -, hy₀, -⟩ := (γ (Circle.exp (2 * π * t))).2
    have hfoot : ((γ (Circle.exp (2 * π * t))).1 2).proj = (ψ ∘ toSphereThree) (K.curve i t) := by
      rw [hy₀ 2, ← hy₀ 0, (hγ t).1]
      rfl
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (ψ ∘ toSphereThree)
        (K.curve i t) :=
      (isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
        toSphereThree_injective.injOn
        (fun z _ => (preservesOrientationAt_toSphereThree z).bijective) (mem_univ _)).comp _ _
          (g.exterior_localDiffeomorph _ (toSphereThree_notMem_sphereImage (hoff t)))
    obtain ⟨c, hc⟩ := (bijective_differential hloc (by simp)).2
      (show EuclideanSpace ℝ (Fin 3) from ((γ (Circle.exp (2 * π * t))).1 2).2)
    exact ⟨c, Bundle.TotalSpace.ext hfoot (heq_of_eq hc.symm)⟩
  have hA := fun t => himg t 0 _ (hγ t).1
  have hB := fun t => himg t 1 _ (hγ t).2
  have hone : τW.monodromy (closedCurveClass δ) = 1 ↔ Even (K.framingNumber i) := by
    refine (monodromy_spinStructureOfTrivialization hLW hLb _ δ).trans ?_
    have hfun : (fun t : ℝ => (frameImage (pullTrivialization T jm) (δ (Circle.exp (2 * π * t))) 0,
        frameImage (pullTrivialization T jm) (δ (Circle.exp (2 * π * t))) 1,
        frameImage (pullTrivialization T jm) (δ (Circle.exp (2 * π * t))) 2)) = fun t =>
        (spaceReading g.tubes T (Real.exp (η 0) • spherePoint (K.curve i t))
          (Real.exp (η 0) • fderiv ℝ spherePoint (K.curve i t) (deriv (K.curve i) t)),
        spaceReading g.tubes T (Real.exp (η 0) • spherePoint (K.curve i t))
          (Real.exp (η 0) • fderiv ℝ spherePoint (K.curve i t) (K.framing i t)),
        frameImage (pullTrivialization T jm) (δ (Circle.exp (2 * π * t))) 2) := funext fun t =>
      Prod.ext (hA t) (Prod.ext (hB t) rfl)
    rw [hfun]
    refine hasOddTurn_spaceReading_iff g.tubes T hT hTb hTe K i hoff (η 0)
      (fun t => frameImage (pullTrivialization T jm) (δ (Circle.exp (2 * π * t))) 2)
      ((continuous_frameImage hLW 2).comp (δ.continuous.comp
        (Circle.exp.continuous.comp (continuous_const.mul continuous_id))))
      (fun t => by simp [mul_add, Circle.exp_add]) (fun t => ?_) fun t => ?_
    · obtain ⟨c, hc⟩ := h2c t
      exact ⟨c, himg t 2 c hc⟩
    · have h3 := linearIndependent_frameImage (o := (traceBordism g).orientation) hLb
        (δ (Circle.exp (2 * π * t)))
      rwa [show frameImage (pullTrivialization T jm) (δ (Circle.exp (2 * π * t))) 0 = _ from hA t,
        show frameImage (pullTrivialization T jm) (δ (Circle.exp (2 * π * t))) 1 = _ from hB t]
          at h3
  rw [hker]
  rcases Int.even_or_odd (K.framingNumber i) with he | ho
  · rw [hone.2 he, ZMod.intCast_eq_zero_iff_even.2 he, add_zero]
  · have h1 : τW.monodromy (closedCurveClass δ) ≠ 1 := fun h1 =>
      (Int.not_even_iff_odd.2 ho) (hone.1 h1)
    rw [ZMod.intCast_eq_one_iff_odd.2 ho, show (1 : ZMod 2) + 1 = 0 from rfl]
    exact ((by decide : ∀ m : ZMod 2, m ≠ 1 → m = 0) _) h1

end RokhlinTrace

end Canon

end
