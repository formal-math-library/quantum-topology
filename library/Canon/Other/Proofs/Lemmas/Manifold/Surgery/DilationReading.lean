import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideCongruence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.JoinTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse

/-!
# Surgery in the product of circle and sphere read in the sphere

Surgery on a link in the window of the shell is surgery on the link carried beside the unit
circle, together with that circle run clockwise and framed zero. The carried link has the
linking numbers and framing numbers of the given one and does not link the circle.

## Main definitions

* `Canon.CircleSurgery.windowMap`: the map from the window in the shell to the one beside the
  circle.

## Main results

* `Canon.CircleSurgery.IsDilationGluing.shrink`
* `Canon.CircleSurgery.IsDilationGluing.exists_isSurgeryGluing`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric Real Function Matrix

namespace Canon.CircleSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The window in the shell carried beside the unit circle. -/
def windowMap (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  boxSpace (invFun boxShell v)

lemma windowMap_boxShell (x : EuclideanSpace ℝ (Fin 3)) : windowMap (boxShell x) = boxSpace x :=
  congrArg boxSpace (leftInverse_invFun boxShell_injective x)

lemma windowMap_injOn : InjOn windowMap (range boxShell) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  rw [windowMap_boxShell, windowMap_boxShell] at h
  rw [boxSpace_injective h]

lemma isLocalDiffeomorphAt_windowMap {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ range boxShell) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ windowMap v := by
  obtain ⟨x, rfl⟩ := hv
  exact IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorphAt_boxShell x)
    ((isLocalDiffeomorphAt_boxSpace x).congr_of_eventuallyEq (.of_forall windowMap_boxShell))

/-- In zero surgery a point of the window goes to the class of the point it comes from. -/
lemma flatExterior_windowMap {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ range boxShell) :
    flatExterior (toSphereThree (windowMap v)) = shellProj v := by
  obtain ⟨x, rfl⟩ := hv
  rw [windowMap_boxShell]
  exact (flatExterior_boxSpace x).2

lemma boxSpace_notMem_unlink (x : EuclideanSpace ℝ (Fin 3)) :
    boxSpace x ∉ (Link.unlink 1).image := fun hm =>
  (flatExterior_boxSpace x).1 ((sphereImage_unlink_one).subset (mem_image_of_mem toSphereThree hm))

/-- The new core of zero surgery is outside the window. -/
lemma core_ne_shellProj_boxShell (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    stereoProd 1 (t, 0) ≠ shellProj (boxShell x) := fun h =>
  isSurgeryGluing_flat.core_notMem ⟨0, Nat.zero_lt_one⟩ t
    ⟨toSphereThree (boxSpace x), fun hm => boxSpace_notMem_unlink x
      (toSphereThree_injective.mem_set_image.1 hm), (flatExterior_boxSpace x).2.trans h.symm⟩

/-- Squeezing keeps rays. -/
private lemma squeeze_real_mul {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : 0 < a) (v : ℝ) :
    squeeze δ ((a : ℂ) * unitPoint v) =
      ((δ * (√(1 + a ^ 2))⁻¹ * a : ℝ) : ℂ) * unitPoint v := by
  have hn : ‖(a : ℂ) * unitPoint v‖ = a := by
    rw [unitPoint, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg ha.le]
  rw [squeeze_eq hδ, hn]
  simp [Complex.real_smul, mul_assoc]

/-- The transversal velocities of tubes with given framings have these framing numbers. -/
private lemma framingNumber_tubeVector {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {f : Fin L.numComponents → ℤ}
    (h : L.HasTubeFramings τ f) (i : Fin L.numComponents) :
    (⟨L, Link.tubeVector τ, h.1.isFraming_tubeVector⟩ : SpatialFramedLink).framingNumber i =
      f i :=
  SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ _ (h.hasPushOffLinking i)

/-- The inverse of the chart of the window is a local diffeomorphism there. -/
private lemma isLocalDiffeomorphAt_invFun {v : E3} (hv : v ∈ range boxShell) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFun boxShell) v := by
  obtain ⟨y, rfl⟩ := hv
  exact IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorphAt_boxShell y)
    (((Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph y).congr_of_eventuallyEq
      (.of_forall fun x => leftInverse_invFun boxShell_injective x))

/-- Loops in the window have the same linking number beside the circle. -/
private lemma gaussLinkingIntegral_windowMap {γ δ : ℝ → E3} (h : AreDisjointLoops γ δ)
    (hγ : ∀ s, γ s ∈ range boxShell) (hδ : ∀ s, δ s ∈ range boxShell) :
    gaussLinkingIntegral (fun s => windowMap (γ s)) (fun s => windowMap (δ s)) =
      gaussLinkingIntegral γ δ := by
  have hpre : ∀ {c : ℝ → E3}, ContDiff ℝ 1 c → (∀ s, c s ∈ range boxShell) →
      ContDiff ℝ 1 fun s => invFun boxShell (c s) := by
    intro c hc hcm
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    have h1 := isLocalDiffeomorphAt_invFun (hcm s)
    exact ((contMDiffAt_iff_contDiffAt.1 h1.contMDiffAt).of_le (by simp)).comp s hc.contDiffAt
  have hb : ∀ {c : ℝ → E3}, (∀ s, c s ∈ range boxShell) →
      (fun s => boxShell (invFun boxShell (c s))) = c := fun hcm =>
    funext fun s => invFun_eq (hcm s)
  have h' : AreDisjointLoops (fun s => invFun boxShell (γ s)) fun s => invFun boxShell (δ s) :=
    ⟨hpre h.contDiff_left hγ, hpre h.contDiff_right hδ, h.periodic_left.comp (invFun boxShell),
      h.periodic_right.comp (invFun boxShell), fun s u e => h.apply_ne s u (by
        rw [← invFun_eq (hγ s), ← invFun_eq (hδ u), e])⟩
  have key := gaussLinkingIntegral_window h'
  rwa [hb hγ, hb hδ] at key

/-- A loop in the image of a map of all of space does not link a loop off that image. -/
private lemma gaussLinkingIntegral_comp_eq_zero {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) {c δ : ℝ → E3}
    (hc : ContDiff ℝ 1 c)
    (hcp : Periodic c 1) (hδ : ContDiff ℝ 1 δ) (hδp : Periodic δ 1)
    (hd : ∀ x s, φ x ≠ δ s) :
    gaussLinkingIntegral (fun s => φ (c s)) δ = 0 := by
  have hG : ∀ u : ℝ, ContDiff ℝ 1 fun s => φ (u • c s) := fun u =>
    (hφ.of_le (by simp)).comp (hc.const_smul u)
  have hderiv : ∀ (u s : ℝ), deriv (fun s => φ (u • c s)) s =
      fderiv ℝ φ (u • c s) (u • deriv c s) := fun u s =>
    ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hc.differentiable one_ne_zero s).hasDerivAt.fun_const_smul u)).deriv
  have hu : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hg : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ) • c p.2 :=
    hu.smul (hc.continuous.comp continuous_snd)
  have hg' : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ) • deriv c p.2 :=
    hu.smul ((hc.continuous_deriv le_rfl).comp continuous_snd)
  have h1 : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => φ ((p.1 : ℝ) • c p.2) :=
    hφ.continuous.comp hg
  have hD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have h2 : Continuous fun p : Icc (0 : ℝ) 1 × ℝ =>
      deriv (fun s => φ ((p.1 : ℝ) • c s)) p.2 :=
    ((hD.comp hg).clm_apply hg').congr fun p => (hderiv p.1 p.2).symm
  have hdj : ∀ u : Icc (0 : ℝ) 1,
      AreDisjointLoops (fun s => φ ((u : ℝ) • c s)) δ := fun u =>
    ⟨hG _, hδ, fun s => congrArg (fun q => φ ((u : ℝ) • q)) (hcp s), hδp,
      fun s v => hd _ v⟩
  have h := gaussLinkingIntegral_eq_of_homotopy (X := Icc (0 : ℝ) 1)
    (Γ := fun u s => φ ((u : ℝ) • c s)) (Δ := fun _ s => δ s) h1 h2
    (hδ.continuous.comp continuous_snd) ((hδ.continuous_deriv le_rfl).comp continuous_snd)
    hdj ⟨1, zero_le_one, le_rfl⟩ ⟨0, le_rfl, zero_le_one⟩
  simp only [one_smul, zero_smul] at h
  rw [h]
  simp [gaussLinkingIntegral, Matrix.det_fin_three]

namespace IsDilationGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {E : CircleTimesSphere → M}

/-- Squeezed tubes and solid tori give the same surgery. -/
theorem shrink {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (h : IsDilationGluing o L τ E σ)
    {δ : Fin L.numComponents → ℝ} (hδ : ∀ i, 0 < δ i) :
    IsDilationGluing o L (fun i p => τ i (p.1, squeeze (δ i) p.2)) E
      fun i p => σ i (p.1, squeeze (δ i) p.2) where
  tubes := h.tubes.shrink hδ
  tube_mem i p := h.tube_mem i _
  exterior_localDiffeomorph := h.exterior_localDiffeomorph
  exterior_injOn := h.exterior_injOn
  exterior_oriented := h.exterior_oriented
  solid_localDiffeomorph i p :=
    (isLocalDiffeomorphAt_squeeze (hδ i) p).comp (hg := h.solid_localDiffeomorph i _)
  solid_periodic i t z := h.solid_periodic i t _
  gluing i t u a ha := by
    simp only [squeeze_real_mul (hδ i) ha]
    exact h.gluing i t u _ (mul_pos (mul_pos (hδ i) (by positivity)) ha)
  core_eq_imp i j s t e := h.core_eq_imp i j s t (by simpa [squeeze_zero] using e)
  core_notMem i t := by simpa [squeeze_zero] using h.core_notMem i t
  cover y := by simpa [squeeze_zero] using h.cover y

/-- **The reading in the sphere.** Surgery on a link in the window is surgery in the sphere on the
link carried beside the unit circle and on that circle, run clockwise and framed zero: the
exterior map is that of zero surgery followed by the given one. The signs of the linking matrix
are those of the link. -/
theorem exists_isSurgeryGluing {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {σ : Fin L.numComponents → ℝ × ℂ → M}
    (h : IsDilationGluing o L.toLink τ E σ)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) (hL : L.toLink.image ⊆ range boxShell) :
    ∃ (L' U : SpatialFramedLink) (hap : L'.IsApart U) (hn : L'.numComponents = L.numComponents)
      (τ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → M),
      U.numComponents = 1 ∧ U.toLink.image = (Link.unlink 1).image ∧
      (∀ k s, U.curve k s = !₂[cos (2 * π * s), -sin (2 * π * s), 0]) ∧
      (∀ k, U.framingNumber k = 0) ∧
      (∀ i s, L'.curve i s = windowMap (L.curve (Fin.cast hn i) s)) ∧
      (∀ i, L'.framingNumber i = L.framingNumber (Fin.cast hn i)) ∧
      (L'.join U hap).toLink.HasTubeFramings τ' (L'.join U hap).framingNumber ∧
      (L'.join U hap).toLink.IsSurgeryGluing o τ' (E ∘ flatExterior) σ' ∧
      (∀ i s, σ' (Fin.castAdd U.numComponents i) (s, 0) = σ (Fin.cast hn i) (s, 0)) ∧
      (∀ k s, σ' (Fin.natAdd L'.numComponents k) (s, 0) = E (stereoProd 1 (-s, 0))) ∧
      (L'.join U hap).sigmaPos = L.sigmaPos ∧ (L'.join U hap).sigmaNeg = L.sigmaNeg := by
  classical
  -- thin tubes in a compact part of the window
  have hcpt : IsCompact (boxShell ⁻¹' L.toLink.image) := by
    rw [show boxShell ⁻¹' L.toLink.image = invFun boxShell '' L.toLink.image from Set.ext fun x =>
      ⟨fun hx => ⟨_, hx, leftInverse_invFun boxShell_injective x⟩, by
        rintro ⟨v, hv, rfl⟩
        rwa [mem_preimage, invFun_eq (hL hv)]⟩]
    refine L.toLink.isCompact_image.image_of_continuousOn fun v hv => ?_
    exact (isLocalDiffeomorphAt_invFun (hL hv)).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_ball (0 : E3)
  have hopen : IsOpen (boxShell '' ball 0 R) :=
    (isLocalDiffeomorph_iff.2 isLocalDiffeomorphAt_boxShell).isLocalHomeomorph.isOpenMap _
      isOpen_ball
  have hLB : ∀ z ∈ L.toLink.image, z ∈ boxShell '' ball 0 R := fun z hz => by
    obtain ⟨x, rfl⟩ := hL hz
    exact mem_image_of_mem _ (hR hz)
  choose δ hδ hthin using fun i => h.tubes.exists_thin i hopen.isClosed_compl fun s =>
    not_not_intro (hLB _ (mem_iUnion.2 ⟨i, s, rfl⟩))
  set τ₁ := fun i (p : ℝ × ℂ) => τ i (p.1, squeeze (δ i) p.2)
  set σ₁ := fun i (p : ℝ × ℂ) => σ i (p.1, squeeze (δ i) p.2)
  have h₁ : IsDilationGluing o L.toLink τ₁ E σ₁ := h.shrink hδ
  have hτ₁ : L.toLink.HasTubeFramings τ₁ L.framingNumber := hτ.shrink hδ
  have hσ₁ : ∀ i s, σ₁ i (s, 0) = σ i (s, 0) := fun i s => by simp [σ₁, squeeze_zero]
  have hmem : ∀ i p, τ₁ i p ∈ boxShell '' ball 0 R := fun i p =>
    not_not.1 (hthin i _ _ (norm_squeeze_lt (hδ i) _))
  have hrange : ∀ i p, τ₁ i p ∈ range boxShell := fun i p => image_subset_range _ _ (hmem i p)
  -- the carried link
  have hsys : IsTubeSystem fun i p => windowMap (τ₁ i p) :=
    { isLocalDiffeomorph := fun i p => (hτ₁.1.isLocalDiffeomorphAt_apply i p).comp
        (hg := isLocalDiffeomorphAt_windowMap (hrange i p))
      periodic := fun i s z => congrArg windowMap (hτ₁.1.periodic i s z)
      eq_imp := fun i j p q e =>
        hτ₁.1.eq_imp i j p q (windowMap_injOn (hrange i p) (hrange j q) e) }
  set τ₂ := fun i (p : ℝ × ℂ) => windowMap (τ₁ i p)
  have hfam : hsys.coreLink.IsOpenTubeFamily τ₂ := hsys.isOpenTubeFamily
  have hframe : hsys.coreLink.HasTubeFramings τ₂ L.framingNumber := by
    refine ⟨hfam, fun (i : Fin L.numComponents) => ?_⟩
    obtain ⟨hd, hl⟩ := hτ₁.2 i
    refine ⟨by simpa using hfam.areDisjointLoops i (c := 1) one_ne_zero, ?_⟩
    rw [← hl]
    refine congrArg round (Eq.trans ?_ (gaussLinkingIntegral_windowMap hd (fun s => ?_) fun s =>
      hrange i (s, 1)))
    · congr 1
      funext s
      exact congrArg windowMap (hτ₁.1.core i s)
    · rw [← hτ₁.1.core i s]
      exact hrange i (s, 0)
  let L' : SpatialFramedLink := ⟨hsys.coreLink, Link.tubeVector τ₂, hfam.isFraming_tubeVector⟩
  have hcurve : ∀ (i : Fin L'.numComponents) s, L'.curve i s = windowMap (L.curve i s) :=
    fun i s => congrArg windowMap (hτ₁.1.core i s)
  have hfn : ∀ i : Fin L'.numComponents, L'.framingNumber i = L.framingNumber i :=
    fun i => framingNumber_tubeVector hframe i
  have hτ₂ : L'.toLink.HasTubeFramings τ₂ L'.framingNumber := by
    refine ⟨hfam, fun i => ?_⟩
    rw [hfn]
    exact hframe.2 i
  -- the circle
  set D := boxSpace '' closedBall (0 : E3) R
  have hD : IsCompact D := (isCompact_closedBall _ _).image contDiff_boxSpace.continuous
  have hflat₀ : (Link.unlink 1).HasTubeFramings (fun _ => circleTube 0) fun _ => 0 :=
    ⟨isOpenTubeFamily_circleTube _, fun k => by
      obtain rfl : k = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
      rw [curve_unlink_one]
      exact linkingNumber_circleTube (Or.inl rfl)⟩
  set K := (Link.unlink 1).reverseComponents fun _ => true
  obtain ⟨τR, σR, hτR, hR, hσR⟩ :=
    isSurgeryGluing_flat.exists_reverseComponents hflat₀ fun _ => true
  have hKimg : K.image = (Link.unlink 1).image := Link.image_reverseComponents_eq _
  choose η hη hηoff using fun k => hR.tubes.exists_thin k hD.isClosed fun s => by
    rintro ⟨x, -, hx⟩
    exact boxSpace_notMem_unlink x (hKimg ▸ hx ▸ mem_iUnion.2 ⟨k, s, rfl⟩)
  set τU := fun k (p : ℝ × ℂ) => τR k (p.1, squeeze (η k) p.2)
  set σU := fun k (p : ℝ × ℂ) => σR k (p.1, squeeze (η k) p.2)
  have hflat := hR.shrink hη
  have hτU₀ : K.HasTubeFramings τU fun _ => 0 := Link.HasTubeFramings.shrink hτR hη
  let U : SpatialFramedLink := ⟨K, Link.tubeVector τU, hτU₀.1.isFraming_tubeVector⟩
  have hU₀ : ∀ k s, σU k (s, 0) = stereoProd 1 (-s, 0) := fun k s => by
    simpa [σU, squeeze_zero] using hσR k s
  have hfU : ∀ k : Fin U.numComponents, U.framingNumber k = 0 :=
    fun k => framingNumber_tubeVector hτU₀ k
  have hτU : U.toLink.HasTubeFramings τU U.framingNumber := by
    refine ⟨hτU₀.1, fun k => ?_⟩
    rw [hfU]
    exact hτU₀.2 k
  have hτUoff : ∀ k p, τU k p ∉ D := fun k p => hηoff k _ _ (norm_squeeze_lt (hη k) _)
  have hd : ∀ i k p q, τ₂ i p ≠ τU k q := fun i k p q e => by
    obtain ⟨x, hx, hxe⟩ := hmem i p
    refine hτUoff k q ⟨x, ball_subset_closedBall hx, ?_⟩
    rw [← e]
    show _ = windowMap (τ₁ i p)
    rw [← hxe, windowMap_boxShell]
  have hap : L'.IsApart U := fun i k s u e => hd i k (s, 0) (u, 0) (by
    rw [show τU k (u, 0) = U.curve k u from hτU.1.core k u,
      show τ₂ i (s, 0) = L'.curve i s from hτ₂.1.core i s]
    exact e)
  set J := L'.join U hap
  have hτJ : J.toLink.HasTubeFramings (Fin.append τ₂ τU) J.framingNumber :=
    SpatialFramedLink.hasTubeFramings_join hap hτ₂ hτU hd
  -- points off the two parts
  have himg : ∀ z, z ∈ J.toLink.image ↔ z ∈ L'.toLink.image ∨ z ∈ (Link.unlink 1).image := by
    intro z
    constructor
    · intro hz
      obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hz
      induction a using Fin.addCases with
      | left i =>
        rw [SpatialFramedLink.join_curve_left]
        exact .inl (mem_iUnion.2 ⟨i, s, rfl⟩)
      | right k =>
        rw [SpatialFramedLink.join_curve_right]
        exact .inr (hKimg ▸ mem_iUnion.2 ⟨k, s, rfl⟩)
    · rintro (hz | hz)
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨Fin.castAdd _ i, s, by rw [SpatialFramedLink.join_curve_left]⟩
      · obtain ⟨k, s, rfl⟩ := mem_iUnion.1 (hKimg.symm ▸ hz)
        exact mem_iUnion.2 ⟨Fin.natAdd _ k, s, by rw [SpatialFramedLink.join_curve_right]⟩
  set Z := shellProj '' L.toLink.image
  have hflatZ : ∀ q, q ∉ (Link.unlink 1).sphereImage → flatExterior q ∈ Z →
      ∃ i s, q = toSphereThree (L'.curve i s) := by
    rintro q hq ⟨v, hv, e⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hv
    obtain ⟨y, hy⟩ := hL hv
    refine ⟨i, s, ?_⟩
    rw [show L'.curve i s = windowMap (L.curve i s) from hcurve i s, ← hy, windowMap_boxShell]
    exact (flatExterior_injOn (flatExterior_boxSpace y).1
      (fun h0 => hq (sphereImage_unlink_one.symm ▸ h0))
      (by rw [(flatExterior_boxSpace y).2, hy]; exact e)).symm
  have hpre : ∀ q, q ∉ J.toLink.sphereImage →
      q ∉ (Link.unlink 1).sphereImage ∧ flatExterior q ∉ Z := fun q hq => by
    have hU : q ∉ (Link.unlink 1).sphereImage := fun ⟨z, hz, e⟩ =>
      hq ⟨z, (himg z).2 (.inr hz), e⟩
    refine ⟨hU, fun hm => ?_⟩
    obtain ⟨i, s, rfl⟩ := hflatZ q hU hm
    exact hq ⟨_, (himg _).2 (.inl (mem_iUnion.2 ⟨i, s, rfl⟩)), rfl⟩
  have hKs : K.sphereImage = (Link.unlink 1).sphereImage := by
    rw [Link.sphereImage, Link.sphereImage, hKimg]
  have hcoreZ : ∀ s, stereoProd 1 (s, 0) ∉ Z := fun s ⟨v, hv, e⟩ => by
    obtain ⟨y, rfl⟩ := hL hv
    exact core_ne_shellProj_boxShell s y e.symm
  have hsolidZ : ∀ k p, σU k p ∉ Z := fun k p hm => by
    obtain ⟨s, z⟩ := p
    rcases eq_or_ne z 0 with rfl | hz
    · exact hcoreZ (-s) (hU₀ k s ▸ hm)
    obtain ⟨u, hu⟩ : ∃ u : ℝ, z = (‖z‖ : ℝ) * unitPoint u := by
      refine ⟨Complex.arg z / (2 * π), ?_⟩
      rw [unitPoint, mul_div_cancel₀ _ two_pi_pos.ne', Circle.coe_exp]
      exact (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [hu] at hm
    have hgl := hflat.gluing k s u ‖z‖ (norm_pos_iff.2 hz)
    simp only [σU] at hgl hm
    rw [hgl] at hm
    have hoffU : toSphereThree (τU k (u, (‖z‖ : ℂ) * unitPoint s)) ∉
        (Link.unlink 1).sphereImage := hKs ▸ fun hm' => by
      obtain ⟨j, v, hv⟩ := mem_iUnion.1 (toSphereThree_injective.mem_set_image.1 hm')
      have := ((hflat.tubes.eq_imp k j (u, (‖z‖ : ℂ) * unitPoint s) (v, 0)
        ((hflat.tubes.core j v).trans hv).symm).2.1)
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) (Circle.coe_ne_zero _)
        this
    obtain ⟨i, v, hv⟩ := hflatZ _ hoffU hm
    exact hd i k (v, 0) (u, (‖z‖ : ℂ) * unitPoint s)
      ((hτ₂.1.core i v).trans (toSphereThree_injective hv).symm)
  -- the gluing
  let σ₂ : Fin J.numComponents → ℝ × ℂ → M :=
    Fin.append σ₁ fun k p => E (σU k p)
  have hσL : ∀ i, σ₂ (Fin.castAdd U.numComponents i) = σ₁ i := fun i => Fin.append_left _ _ i
  have hσU : ∀ k, σ₂ (Fin.natAdd L'.numComponents k) =
      fun p => E (σU k p) := fun k => Fin.append_right _ _ k
  have hg : J.toLink.IsSurgeryGluing o (Fin.append τ₂ τU) (E ∘ flatExterior) σ₂ := by
    refine
      { tubes := hτJ.1
        exterior_localDiffeomorph := fun q hq => (hflat.exterior_localDiffeomorph q
          (hKs ▸ (hpre q hq).1)).comp (hg := h.exterior_localDiffeomorph _ (hpre q hq).2)
        exterior_injective := fun p hp q hq e => hflat.exterior_injective (hKs ▸ (hpre p hp).1)
          (hKs ▸ (hpre q hq).1) (h.exterior_injOn (hpre p hp).2 (hpre q hq).2 e)
        exterior_oriented := fun z hz => ?_
        solid_localDiffeomorph := fun a p => ?_
        solid_periodic := fun a s w => ?_
        gluing := fun a s u c hc => ?_
        core_eq_imp := fun a b s u e => ?_
        core_notMem := fun a s hm => ?_
        cover := fun y => ?_ }
    · obtain ⟨hU, hZ⟩ := hpre (toSphereThree z) fun hm =>
        hz (toSphereThree_injective.mem_set_image.1 hm)
      have hw : (toSphereThree z).wCoord ≠ 0 := fun h0 => hU (sphereImage_unlink_one.symm ▸ h0)
      have hF := isLocalDiffeomorphAt_flatExterior hw
      have hT := isLocalDiffeomorphAt_toSphereThree z
      refine isPositiveFrame_differential_single (f := (E ∘ flatExterior) ∘ toSphereThree) ?_
      refine ((h.exterior_oriented _ hZ).comp (preservesOrientationAt_flatExterior hw)
        ((h.exterior_localDiffeomorph _ hZ).mdifferentiableAt (by simp))
        (hF.mdifferentiableAt (by simp))).comp (preservesOrientationAt_toSphereThree z) ?_
        (hT.mdifferentiableAt (by simp))
      exact (hF.comp (hg := h.exterior_localDiffeomorph _ hZ)).mdifferentiableAt (by simp)
    · induction a using Fin.addCases with
      | left i => rw [hσL]; exact h₁.solid_localDiffeomorph i p
      | right k =>
        rw [hσU]
        exact (hflat.solid_localDiffeomorph k p).comp
          (hg := h.exterior_localDiffeomorph _ (hsolidZ k p))
    · induction a using Fin.addCases with
      | left i => rw [hσL]; exact h₁.solid_periodic i s w
      | right k => rw [hσU]; exact congrArg E (hflat.solid_periodic k s w)
    · induction a using Fin.addCases with
      | left i =>
        erw [hσL, Fin.append_left]
        exact (h₁.gluing i s u c hc).trans
          (congrArg E (flatExterior_windowMap (hrange i _)).symm)
      | right k =>
        erw [hσU, Fin.append_right]
        exact congrArg E (hflat.gluing k s u c hc)
    · induction a using Fin.addCases with
      | left i =>
        induction b using Fin.addCases with
        | left j =>
          rw [hσL, hσL] at e
          exact ⟨congrArg _ (h₁.core_eq_imp i j s u e).1, (h₁.core_eq_imp i j s u e).2⟩
        | right k =>
          rw [hσL, hσU] at e
          exact (h₁.core_notMem i s ⟨_, hU₀ k u ▸ hcoreZ (-u), e.symm⟩).elim
      | right k =>
        induction b using Fin.addCases with
        | left j =>
          rw [hσL, hσU] at e
          exact (h₁.core_notMem j u ⟨_, hU₀ k s ▸ hcoreZ (-s), e⟩).elim
        | right l =>
          rw [hσU, hσU] at e
          obtain ⟨hkl, hn⟩ := hflat.core_eq_imp k l s u
            (h.exterior_injOn (hsolidZ k _) (hsolidZ l _) e)
          exact ⟨congrArg _ hkl, hn⟩
    · obtain ⟨q, hq, e⟩ := hm
      obtain ⟨hU, hZ⟩ := hpre q hq
      induction a using Fin.addCases with
      | left i =>
        rw [hσL] at e
        exact h₁.core_notMem i s ⟨_, hZ, e⟩
      | right k =>
        rw [hσU] at e
        exact hflat.core_notMem k s
          ⟨q, hKs ▸ hU, h.exterior_injOn hZ (hsolidZ k _) e⟩
    · rcases h₁.cover y with ⟨p, hp, rfl⟩ | ⟨i, s, rfl⟩
      · rcases hflat.cover p with ⟨q, hq, rfl⟩ | ⟨k, s, rfl⟩
        · refine .inl ⟨q, ?_, rfl⟩
          rintro ⟨z, hz, rfl⟩
          rcases (himg z).1 hz with hz | hz
          · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
            refine hp ⟨L.curve i s, mem_iUnion.2 ⟨i, s, rfl⟩, ?_⟩
            rw [hcurve, flatExterior_windowMap (hL (mem_iUnion.2 ⟨i, s, rfl⟩))]
          · exact hq (hKs.symm ▸ mem_image_of_mem _ hz)
        · refine .inr ⟨Fin.natAdd _ k, s, ?_⟩
          rw [hσU]
      · exact .inr ⟨Fin.castAdd _ i, s, congrFun (hσL i) _⟩
  -- the signs
  have hUcurve : ∀ k s, U.curve k s = !₂[cos (2 * π * s), -sin (2 * π * s), 0] := fun k s => by
    show (Link.unlink 1).curve k (-s) = _
    obtain rfl : k = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
    refine (congrFun curve_unlink_one (-s)).trans ?_
    simp [HopfPair.horizontalCircle]
  let g : Fin L'.numComponents ⊕ Fin U.numComponents ≃ Fin J.numComponents := finSumFinEquiv
  have hne : ∀ a u, g (.inl a) ≠ g (.inr u) := fun a u => g.injective.ne Sum.inl_ne_inr
  have hself : ∀ {F : SpatialFramedLink} (i), F.linkingMatrix i i = F.framingNumber i :=
    fun i => dif_pos rfl
  have hll : ∀ i k : Fin L'.numComponents,
      L'.linkingMatrix i k = (L.linkingMatrix i k : ℤ) := fun i k => by
    rcases eq_or_ne i k with rfl | hik
    · exact (hself i).trans ((hfn i).trans (hself (F := L) i).symm)
    · refine (dif_neg hik).trans (Eq.trans ?_ (dif_neg hik).symm)
      refine congrArg round (Eq.trans ?_ (gaussLinkingIntegral_windowMap
        (L.toLink.areDisjointLoops (i := i) (j := k) hik) (fun s => hL (mem_iUnion.2 ⟨i, s, rfl⟩))
        fun s => hL (mem_iUnion.2 ⟨k, s, rfl⟩)))
      exact congrArg₂ _ (funext (hcurve i)) (funext (hcurve k))
  have hzero : ∀ a u, J.linkingMatrix (g (.inl a)) (g (.inr u)) = 0 := fun a u => by
    refine (dif_neg (hne a u)).trans ?_
    refine (congrArg round (?_ : gaussLinkingIntegral (J.curve (Fin.castAdd _ a))
      (J.curve (Fin.natAdd _ u)) = 0)).trans round_zero
    rw [SpatialFramedLink.join_curve_left, SpatialFramedLink.join_curve_right]
    have hc : ∀ s, L.curve a s ∈ range boxShell := fun s => hL (mem_iUnion.2 ⟨a, s, rfl⟩)
    rw [show L'.curve a = fun s => boxSpace (invFun boxShell (L.curve a s)) from
      funext fun s => hcurve a s]
    refine gaussLinkingIntegral_comp_eq_zero contDiff_boxSpace
      (contDiff_iff_contDiffAt.2 fun s => ?_)
      (fun s => congrArg (invFun boxShell) (L.periodic a s)) ((U.smooth u).of_le (by simp))
      (U.periodic u) fun x s e => boxSpace_notMem_unlink x (hKimg ▸ e ▸ mem_iUnion.2 ⟨u, s, rfl⟩)
    have h1 := isLocalDiffeomorphAt_invFun (hc s)
    exact ((contMDiffAt_iff_contDiffAt.1 h1.contMDiffAt).comp s
      (L.smooth a).contDiffAt).of_le (by simp)
  have hblocks : J.linkingMatrix.submatrix g g = fromBlocks L'.linkingMatrix 0 0 0 := by
    ext (a | u) (a' | u')
    · rw [fromBlocks_apply₁₁]
      exact SpatialFramedLink.linkingMatrix_eq_of_curves (by simp [g.injective.eq_iff])
        (SpatialFramedLink.join_curve_left hap a) (SpatialFramedLink.join_curve_left hap a')
        (SpatialFramedLink.join_framing_left hap a)
    · exact hzero a u'
    · rw [submatrix_apply, J.isSymm_linkingMatrix.apply]
      exact hzero a' u
    · obtain rfl : u = u' := Subsingleton.elim (α := Fin 1) u u'
      rw [submatrix_apply, fromBlocks_apply₂₂, Matrix.zero_apply, hself]
      exact (SpatialFramedLink.framingNumber_join_right hap u).trans (hfU u)
  refine ⟨L', U, hap, rfl, Fin.append τ₂ τU, σ₂, rfl, hKimg, hUcurve, hfU, hcurve, hfn, hτJ, hg,
    fun i s => (congrFun (hσL i) _).trans (hσ₁ _ s),
    fun k s => (congrFun (hσU k) _).trans (congrArg E (hU₀ k s)), ?_⟩
  have hJ := IntegralForm.equivalent_realForm_reindex g.symm J.linkingMatrix
  rw [show Matrix.reindex g.symm g.symm J.linkingMatrix = _ from hblocks] at hJ
  have hsig : L'.sigmaPos = L.sigmaPos ∧ L'.sigmaNeg = L.sigmaNeg :=
    have hM : (L'.linkingMatrix : Matrix (Fin L.numComponents) (Fin L.numComponents) ℤ) =
        L.linkingMatrix := Matrix.ext hll
    ⟨congrArg (fun A => sigPos (IntegralForm.realForm A)) hM,
      congrArg (fun A => sigNeg (IntegralForm.realForm A)) hM⟩
  obtain ⟨hp, hm⟩ := IntegralForm.sigPos_fromBlocks L'.linkingMatrix
    (0 : Matrix (Fin U.numComponents) (Fin U.numComponents) ℤ)
  rw [← hsig.1, ← hsig.2, SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg,
    SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg, hJ.sigPos_eq, hJ.sigNeg_eq, hp, hm,
    ← Matrix.diagonal_zero, LinkDiagram.realForm_diagonal,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  simp

end IsDilationGluing

end Canon.CircleSurgery

end
