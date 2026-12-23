import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianLoop
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.SpinorParity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnlinkMeridian

/-!
# The parity of charges

Inside a tube the fields of a charge are the velocity round a meridian and the radial vector, so
their frame is odd on a meridian and is the frame of the framed component on a longitude. As the
parity of a frame is a combination of linking numbers, a charge at a component is congruent to
one plus its linking with the other components.

## Main results

* `Canon.SpatialFramedLink.two_dvd_of_hasCharge`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Filter

namespace Canon

open Skein.FrameParity (E3)

/-- The parity of a frame on the circle does not change under a periodic family of frames. -/
lemma frameParity_eq_of_periodic_family {a b a' b' : C(Circle, E3)}
    (h : ∀ z, LinearIndependent ℝ ![a z, b z]) (h' : ∀ z, LinearIndependent ℝ ![a' z, b' z])
    (A B : C(unitInterval × ℝ, E3)) (hAp : ∀ s t, A (s, t + 1) = A (s, t))
    (hBp : ∀ s t, B (s, t + 1) = B (s, t)) (hAB : ∀ p, LinearIndependent ℝ ![A p, B p])
    (h0 : ∀ t, A (0, t) = a (Circle.exp (2 * π * t)) ∧ B (0, t) = b (Circle.exp (2 * π * t)))
    (h1 : ∀ t, A (1, t) = a' (Circle.exp (2 * π * t)) ∧ B (1, t) = b' (Circle.exp (2 * π * t))) :
    SpinBall.parity (loopHomologyClass (spacePairMap a b h)) =
      SpinBall.parity (loopHomologyClass (spacePairMap a' b' h')) := by
  obtain ⟨A', hA'⟩ := SpinBall.exists_continuousMap_circle A hAp
  obtain ⟨B', hB'⟩ := SpinBall.exists_continuousMap_circle B hBp
  have hsurj : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = z := fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨θ / (2 * π), by field_simp⟩
  have hi : ∀ p, LinearIndependent ℝ ![A' p, B' p] := fun ⟨s, z⟩ => by
    obtain ⟨t, rfl⟩ := hsurj z
    rw [hA', hB']; exact hAB _
  have he : ∀ (s : unitInterval) (x : C(Circle, E3)) (y : C(Circle, E3))
      (hxy : ∀ z, LinearIndependent ℝ ![x z, y z]),
      (∀ t, A (s, t) = x (Circle.exp (2 * π * t)) ∧ B (s, t) = y (Circle.exp (2 * π * t))) →
        ∀ z, spacePairMap A' B' hi (s, z) = spacePairMap x y hxy z := fun s x y hxy e z => by
    obtain ⟨t, rfl⟩ := hsurj z
    refine Subtype.ext ?_
    show SpinBall.framePair 1 (spaceQuaternion (A' _)) (spaceQuaternion (B' _)) = _
    rw [hA', hB', (e t).1, (e t).2]
    rfl
  let H : ContinuousMap.Homotopy (spacePairMap a b h) (spacePairMap a' b' h') :=
    { toContinuousMap := spacePairMap A' B' hi
      map_zero_left := he 0 a b h h0
      map_one_left := he 1 a' b' h' h1 }
  rw [← ContinuousMap.comp_id (spacePairMap a b h), ← singularHomologyMap_loopHomologyClass,
    Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ⟨H⟩,
    singularHomologyMap_loopHomologyClass, ContinuousMap.comp_id]

/-- An injective linear map keeps two vectors independent. -/
lemma linearIndependent_pair_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] F) (hD : Injective D) {p q : E}
    (h : LinearIndependent ℝ ![p, q]) : LinearIndependent ℝ ![D p, D q] := by
  refine LinearIndependent.pair_iff.2 fun s t e => LinearIndependent.pair_iff.1 h s t (hD ?_)
  rw [map_add, map_smul, map_smul, e, map_zero]

namespace Link

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {L C : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {v : NonsingularVectorField 3 M}
  {w : ∀ x : M, TangentSpace (𝓡 3) x} {m : Fin L.numComponents}

/-- The derivative of a tube is periodic along the core. -/
lemma IsOpenTubeFamily.fderiv_add_one (hτ : L.IsOpenTubeFamily τ) (m : Fin L.numComponents)
    (t : ℝ) (z : ℂ) : fderiv ℝ (τ m) (t + 1, z) = fderiv ℝ (τ m) (t, z) := by
  have e : (fun p : ℝ × ℂ => τ m (p + (1, 0))) = τ m := funext fun p => by
    show τ m (p.1 + 1, p.2 + 0) = _
    rw [add_zero, hτ.periodic]
  have h := fderiv_comp_add_right (f := τ m) (x := ((t, z) : ℝ × ℂ)) (𝕜 := ℝ) ((1 : ℝ), (0 : ℂ))
  rw [e] at h
  simpa using h.symm

/-- Inside a tube the differential of the surgery map carries the velocity round the meridians to
the velocity along the new solid torus and the radial vector to the radial one. -/
lemma IsSurgeryGluing.differential_tube (hg : L.IsSurgeryGluing o τ ψ σ) (m : Fin L.numComponents)
    (u : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ∃ p : ℝ × ℂ, ‖p.2‖ = ‖z‖ ∧ ψ (toSphereThree (τ m (u, z))) = σ m p ∧
      differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (τ m (u, z))
          (fderiv ℝ (τ m) (u, z) (0, (2 * π * Complex.I) * z)) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ m) p (1, 0) ∧
      differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (τ m (u, z)) (fderiv ℝ (τ m) (u, z) (0, z)) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ m) p (0, p.2) := by
  obtain ⟨r, a, hr, hra⟩ : ∃ r a : ℝ, 0 < r ∧ z = (r : ℂ) * unitPoint a := by
    refine ⟨‖z‖, Complex.arg z / (2 * π), norm_pos_iff.2 hz, ?_⟩
    rw [unitPoint, show 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z by field_simp,
      Circle.coe_exp]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  subst hra
  set y := τ m (u, (r : ℂ) * unitPoint a)
  have hy : y ∉ L.image := hg.tubes.apply_notMem_image u hz
  have hf := hg.isLocalDiffeomorphAt_exterior hy
  set p : ℝ × ℂ := (a, (r : ℂ) * unitPoint u) with hp
  have e : ψ (toSphereThree y) = σ m p := (hg.gluing m a u r hr).symm
  have key : ∀ (g : ℝ → E3) (k : ℝ → ℝ × ℂ) (t : ℝ) (g' : E3) (k' : ℝ × ℂ), g t = y → k t = p →
      HasDerivAt g g' t → HasDerivAt k k' t →
      (∀ᶠ x in 𝓝 t, ψ (toSphereThree (g x)) = σ m (k x)) →
      differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y g' =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ m) p k' := by
    intro g k t g' k' hgt hkt hg' hk' he
    have hf' : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (g t) :=
      hgt ▸ hf.contMDiffAt.mdifferentiableAt (by simp)
    have hs' : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ m) (k t) :=
      (hg.solid_localDiffeomorph m _).contMDiffAt.mdifferentiableAt (by simp)
    have hgm := hg'.hasFDerivAt.hasMFDerivAt
    have hkm := hk'.hasFDerivAt.hasMFDerivAt
    have h1 := (hf'.hasMFDerivAt.comp t hgm).congr_of_eventuallyEq
      (f₁ := σ m ∘ k) (he.mono fun x hx => hx.symm)
    have h2 := hasMFDerivAt_unique (hs'.hasMFDerivAt.comp t hkm) h1
    have h3 := congrArg (fun D => D (1 : ℝ)) h2
    rw [hgt, hkt] at h3
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ m) p ((1 : ℝ) • k') =
        mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y ((1 : ℝ) • g') := h3
    simp only [one_smul] at h4
    exact h4.symm
  have hsmd : DifferentiableAt ℝ (τ m) (u, (r : ℂ) * unitPoint a) :=
    (hg.tubes.smooth m).differentiable (by simp) _
  have hunit : HasDerivAt (fun x : ℝ => (r : ℂ) * unitPoint x)
      ((2 * π * Complex.I) * ((r : ℂ) * unitPoint a)) a := by
    have h1 : (fun x : ℝ => (r : ℂ) * unitPoint x) =
        fun x : ℝ => (r : ℂ) * Complex.exp ((x : ℂ) * (2 * π * Complex.I)) := funext fun x => by
      rw [unitPoint, Circle.coe_exp]; push_cast; ring_nf
    rw [h1, show unitPoint a = Complex.exp ((a : ℂ) * (2 * π * Complex.I)) by
      rw [unitPoint, Circle.coe_exp]; push_cast; ring_nf]
    have h2 := (((hasDerivAt_id a).ofReal_comp.mul_const (2 * π * Complex.I)).cexp).const_mul
      (r : ℂ)
    exact h2.congr_deriv (by simp; ring)
  have hA := key (fun x => τ m (u, (r : ℂ) * unitPoint x))
    (fun x => (x, (r : ℂ) * unitPoint u)) a _ (1, 0) rfl rfl
    (hsmd.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_const a u).prodMk hunit))
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a _))
    (Eventually.of_forall fun x => (hg.gluing m x u r hr).symm)
  have hrad : ∀ b : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) * unitPoint b) (unitPoint b) r := fun b =>
    by simpa using (hasDerivAt_id r).ofReal_comp.mul_const (unitPoint b)
  have hB := key (fun x => τ m (u, (x : ℂ) * unitPoint a))
    (fun x => (a, (x : ℂ) * unitPoint u)) r _ (0, unitPoint u) rfl rfl
    (hsmd.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r u).prodMk (hrad a)))
    ((hasDerivAt_const r a).prodMk (hrad u))
    ((eventually_gt_nhds hr).mono fun x hx => (hg.gluing m a u x hx).symm)
  refine ⟨p, by simp only [hp, unitPoint, norm_mul, Circle.norm_coe], e, hA, ?_⟩
  have e0 : ((0 : ℝ), (r : ℂ) * unitPoint a) = r • ((0 : ℝ), unitPoint a) := by
    simp [Complex.real_smul]
  rw [e0, map_smul, map_smul, hB, ← map_smul]
  simp [hp, Complex.real_smul]

/-- The vectors of the fields of a charge read inside a tube. -/
lemma IsChargeField.pullVector_tube (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) (m : Fin L.numComponents) (u : ℝ) {z : ℂ} (hz : z ≠ 0)
    (hz1 : ‖z‖ < 1) :
    pullVector (ψ ∘ toSphereThree) (fun q => v q) (τ m (u, z)) =
        -tubeSign (τ m) • fderiv ℝ (τ m) (u, z) (0, (2 * π * Complex.I) * z) ∧
      pullVector (ψ ∘ toSphereThree) w (τ m (u, z)) = fderiv ℝ (τ m) (u, z) (0, z) := by
  have hf := hg.isLocalDiffeomorphAt_exterior (hg.tubes.apply_notMem_image (m := m) u hz)
  obtain ⟨p, hp, e, hA, hB⟩ := hg.differential_tube m u hz
  constructor
  · refine pullVector_eq_of_differential hf ?_
    rw [map_smul, hA]
    show _ = (v (ψ (toSphereThree (τ m (u, z)))) : E3)
    rw [e]
    exact (hc.2.1 m p (hp.trans_lt hz1)).symm
  · refine pullVector_eq_of_differential hf ?_
    rw [hB]
    show _ = (w (ψ (toSphereThree (τ m (u, z)))) : E3)
    rw [e]
    exact (hc.2.2.1 m p (hp.trans_lt hz1)).symm

/-- The circles of zeros stay out of the tubes. -/
lemma IsChargeField.apply_notMem_locus (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) (u : ℝ) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    τ m (u, z) ∉ C.image := by
  intro h
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
  have hw := (hc.pullVector_tube hg m u hz hz1).2
  rw [pullVector_eq_of_differential (v := 0)
    (hg.isLocalDiffeomorphAt_exterior (hg.tubes.apply_notMem_image u hz))
    (by rw [map_zero, ← ht]; exact (hc.2.2.2.2.1 j t).symm)] at hw
  have h0 := (hg.tubes.deriv_bijective m (u, z)).1 (hw.symm.trans (map_zero _).symm)
  exact hz (congrArg Prod.snd h0)

/-- A frame made of a tube's derivatives along a periodic family, as continuous maps. -/
lemma IsOpenTubeFamily.exists_tubeFamily (hτ : L.IsOpenTubeFamily τ) (m : Fin L.numComponents)
    (x p q : C(unitInterval × ℝ, ℝ × ℂ))
    (hx : ∀ s t, fderiv ℝ (τ m) (x (s, t + 1)) = fderiv ℝ (τ m) (x (s, t)))
    (hp : ∀ s t, p (s, t + 1) = p (s, t)) (hq : ∀ s t, q (s, t + 1) = q (s, t))
    (hpq : ∀ y, LinearIndependent ℝ ![p y, q y]) :
    ∃ A B : C(unitInterval × ℝ, E3), (∀ y, A y = fderiv ℝ (τ m) (x y) (p y)) ∧
      (∀ y, B y = fderiv ℝ (τ m) (x y) (q y)) ∧ (∀ s t, A (s, t + 1) = A (s, t)) ∧
        (∀ s t, B (s, t + 1) = B (s, t)) ∧ ∀ y, LinearIndependent ℝ ![A y, B y] :=
  have hD : Continuous fun y => fderiv ℝ (τ m) (x y) :=
    ((hτ.smooth m).continuous_fderiv (by simp)).comp x.continuous
  ⟨⟨_, hD.clm_apply p.continuous⟩, ⟨_, hD.clm_apply q.continuous⟩, fun _ => rfl, fun _ => rfl,
    fun s t => by simp [hx, hp], fun s t => by simp [hx, hq],
    fun y => linearIndependent_pair_map _ (hτ.deriv_bijective m _).1 (hpq y)⟩

/-- Independence of a pair of vectors of the coordinates of a tube. -/
lemma linearIndependent_coords {a b : ℝ} {p q : ℂ}
    (h : ∀ s t : ℝ, s * a + t * b = 0 → s * p.re + t * q.re = 0 → s * p.im + t * q.im = 0 →
      s = 0 ∧ t = 0) : LinearIndependent ℝ ![((a, p) : ℝ × ℂ), (b, q)] :=
  LinearIndependent.pair_iff.2 fun s t e => h s t (by simpa using congrArg Prod.fst e)
    (by simpa using congrArg (fun y : ℝ × ℂ => y.2.re) e)
    (by simpa using congrArg (fun y : ℝ × ℂ => y.2.im) e)

/-- The point of the unit circle at the parameter `t`, run in the sense `ε`. -/
def sensedPoint (ε t : ℝ) : ℂ := ⟨Real.cos (2 * π * t), ε * Real.sin (2 * π * t)⟩

lemma contDiff_sensedPoint (ε : ℝ) : ContDiff ℝ ∞ (sensedPoint ε) := by
  have e : sensedPoint ε = fun t => ((Real.cos (2 * π * t) : ℝ) : ℂ) +
      ((ε * Real.sin (2 * π * t) : ℝ) : ℂ) * Complex.I :=
    funext fun t => Complex.mk_eq_add_mul_I _ _
  rw [e]
  have ht : ContDiff ℝ ∞ fun t : ℝ => 2 * π * t := contDiff_const.mul contDiff_id
  exact (Complex.ofRealCLM.contDiff.comp ht.cos).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ht.sin)).mul contDiff_const)

lemma sensedPoint_periodic (ε t : ℝ) : sensedPoint ε (t + 1) = sensedPoint ε t := by
  simp [sensedPoint, mul_add]

lemma norm_sensedPoint {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (t : ℝ) : ‖sensedPoint ε t‖ = 1 := by
  rw [Complex.norm_def]
  have := Real.sin_sq_add_cos_sq (2 * π * t)
  rcases hε with rfl | rfl <;>
    simp [sensedPoint, Complex.normSq_apply] <;> nlinarith

/-- Along a loop in a tube the frame of the fields of a charge has the parity of every frame
that a family of derivatives of the tube joins to it. -/
theorem IsChargeField.frame_eq_of_family (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C)
    (c : C(Circle, ↥(L.withLocus C hc.2.2.2.1).complement))
    {u : ℝ → ℝ} {z : ℝ → ℂ} (hz : ∀ t, z t ≠ 0) (hz1 : ∀ t, ‖z t‖ < 1)
    (hct : ∀ t : ℝ, (c (Circle.exp (2 * π * t)) : E3) = τ m (u t, z t))
    (x p q : C(unitInterval × ℝ, ℝ × ℂ))
    (hx : ∀ s t, fderiv ℝ (τ m) (x (s, t + 1)) = fderiv ℝ (τ m) (x (s, t)))
    (hp : ∀ s t, p (s, t + 1) = p (s, t)) (hq : ∀ s t, q (s, t + 1) = q (s, t))
    (hpq : ∀ y, LinearIndependent ℝ ![p y, q y]) (hx0 : ∀ t, x (0, t) = (u t, z t))
    (hp0 : ∀ t, p (0, t) = (0, ((-tubeSign (τ m) : ℝ) : ℂ) * ((2 * π * Complex.I) * z t)))
    (hq0 : ∀ t, q (0, t) = (0, z t)) (a' b' : C(Circle, E3))
    (ha' : ∀ t, a' (Circle.exp (2 * π * t)) = fderiv ℝ (τ m) (x (1, t)) (p (1, t)))
    (hb' : ∀ t, b' (Circle.exp (2 * π * t)) = fderiv ℝ (τ m) (x (1, t)) (q (1, t))) :
    ∃ h' : ∀ z, LinearIndependent ℝ ![a' z, b' z], hc.frame hg (loopHomologyClass c) =
      SpinBall.parity (loopHomologyClass (spacePairMap a' b' h')) := by
  obtain ⟨A, B, hA, hB, hAp, hBp, hAB⟩ := hg.tubes.exists_tubeFamily m x p q hx hp hq hpq
  have h' : ∀ z, LinearIndependent ℝ ![a' z, b' z] := fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, ha', hb', ← hA, ← hB]
    exact hAB _
  refine ⟨h', ?_⟩
  rw [IsChargeField.frame, frameParity_loopHomologyClass]
  refine frameParity_eq_of_periodic_family _ h' A B hAp hBp hAB (fun t => ?_)
    fun t => ⟨(hA _).trans (ha' t).symm, (hB _).trans (hb' t).symm⟩
  obtain ⟨e1, e2⟩ := hc.pullVector_tube hg m (u t) (hz t) (hz1 t)
  show A (0, t) = pullVector _ _ (c _).1 ∧ B (0, t) = pullVector _ _ (c _).1
  rw [hct, e1, e2, hA, hB, hx0, hp0, hq0, ← map_smul]
  simp [Complex.real_smul]

/-- The frame of the fields of a charge is odd on the small meridians. -/
theorem IsChargeField.exists_tube_meridian (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) (hs : tubeSign (τ m) ≠ 0) :
    ∃ (c : C(Circle, ↥(L.withLocus C hc.2.2.2.1).complement)) (γ : ℝ → E3)
      (hL : ∀ k, AreDisjointLoops γ (L.curve k)) (hC : ∀ j, AreDisjointLoops γ (C.curve j)),
      (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : E3) = γ t) ∧
        hc.frame hg (loopHomologyClass c) = 1 ∧
        (∀ k, Canon.linkingNumber (hL k) = if k = m then 1 else 0) ∧
        ∀ j, Canon.linkingNumber (hC j) = 0 := by
  have hτ := hg.tubes
  obtain ⟨ε, γ₀, hε, hγ₀, hval⟩ :=
    (hτ.shrink (δ := fun _ => 1) fun _ => one_pos).exists_isMeridianLoop_tube m
  set ρ : ℝ := (√2)⁻¹ with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ (by
    rw [Real.lt_sqrt zero_le_one]; norm_num)
  set ζ := sensedPoint ε
  have hζ : ∀ t, ‖ζ t‖ = 1 := norm_sensedPoint hε
  have hζ0 : ∀ t, ζ t ≠ 0 := fun t e => by simpa [e] using hζ t
  have hρζ : ∀ (x t : ℝ), 0 < x → x < 1 → (x : ℂ) * ζ t ≠ 0 ∧ ‖(x : ℂ) * ζ t‖ < 1 :=
    fun x t hx hx1 => ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hx.ne') (hζ0 t), by
      rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hx1⟩
  let γ : ℝ → E3 := fun t => (γ₀ (Circle.exp (2 * π * t)) : E3)
  have hγ : ∀ t, γ t = τ m (0, (ρ : ℂ) * ζ t) := fun t => by
    show (γ₀ _ : E3) = _
    rw [hval]
    congr 2
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      squeeze_eq one_pos, show ‖(⟨Real.cos (2 * π * t), ε * Real.sin (2 * π * t)⟩ : ℂ)‖ = 1 from
        hζ t]
    simp [hρdef, ζ, sensedPoint, Complex.real_smul, one_add_one_eq_two]
  have hsm : ContDiff ℝ 1 γ := by
    rw [show γ = fun t => τ m (0, (ρ : ℂ) * ζ t) from funext hγ]
    exact ((hτ.smooth m).of_le (by simp)).comp (contDiff_const.prodMk
      (contDiff_const.mul ((contDiff_sensedPoint ε).of_le (by simp))))
  have hper : Periodic γ 1 := fun t => by simp [γ, mul_add]
  have hdL : ∀ k, AreDisjointLoops γ (L.curve k) := fun k =>
    ⟨hsm, (L.smooth k).of_le (by simp), hper, L.periodic k, fun s t e => by
      rw [hγ] at e
      exact hτ.apply_notMem_image 0 (hρζ ρ s hρ hρ1).1 (mem_iUnion.2 ⟨k, t, e.symm⟩)⟩
  have hdC : ∀ j, AreDisjointLoops γ (C.curve j) := fun j =>
    ⟨hsm, (C.smooth j).of_le (by simp), hper, C.periodic j, fun s t e => by
      rw [hγ] at e
      exact hc.apply_notMem_locus hg 0 (hρζ ρ s hρ hρ1).1 (hρζ ρ s hρ hρ1).2
        (mem_iUnion.2 ⟨j, t, e.symm⟩)⟩
  have hmem : ∀ z : Circle, (γ₀ z : E3) ∈ (L.withLocus C hc.2.2.2.1).complement := fun z h => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [show θ = 2 * π * (θ / (2 * π)) by field_simp] at h
    have h' : γ (θ / (2 * π)) ∈ (L.withLocus C hc.2.2.2.1).image := h
    rw [hγ] at h'
    exact ((mem_image_withLocus _).1 h').elim (hτ.apply_notMem_image 0 (hρζ ρ _ hρ hρ1).1)
      (hc.apply_notMem_locus hg 0 (hρζ ρ _ hρ hρ1).1 (hρζ ρ _ hρ hρ1).2)
  let c : C(Circle, ↥(L.withLocus C hc.2.2.2.1).complement) :=
    ⟨fun z => ⟨γ₀ z, hmem z⟩, (continuous_subtype_val.comp γ₀.continuous).subtype_mk _⟩
  refine ⟨c, γ, hdL, hdC, fun t => rfl, ?_,
    fun k => L.linkingNumber_isMeridianLoop (γ := γ₀) ?_ k (hdL k), fun j => ?_⟩
  · set c₁ : ℝ := -tubeSign (τ m) * (2 * π) * ρ with hc₁
    have hc₁0 : c₁ ≠ 0 := by
      simp [hc₁, hs, hρ.ne', Real.pi_ne_zero]
    let x : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => (0, (((1 - (y.1 : ℝ)) * ρ : ℝ) : ℂ) * ζ y.2), by
      have := (contDiff_sensedPoint ε).continuous; fun_prop⟩
    let p : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => ((y.1 : ℝ),
      (((1 - (y.1 : ℝ)) * c₁ : ℝ) : ℂ) * (Complex.I * ζ y.2)), by
      have := (contDiff_sensedPoint ε).continuous; fun_prop⟩
    let q : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => (0, (ρ : ℂ) * ζ y.2), by
      have := (contDiff_sensedPoint ε).continuous; fun_prop⟩
    have hpq : ∀ y, LinearIndependent ℝ ![p y, q y] := fun y => by
      refine linearIndependent_coords fun s t e1 e2 e3 => ?_
      have hn := norm_sensedPoint hε y.2
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at hn
      simp at e1 e2 e3
      rcases eq_or_ne y.1 0 with h0 | h0
      · simp [h0] at e2 e3
        have hs0 : s * c₁ = 0 := by
          linear_combination (ζ y.2).re * e3 - (ζ y.2).im * e2 - s * c₁ * hn
        have ht0 : t * ρ = 0 := by
          linear_combination (ζ y.2).re * e2 + (ζ y.2).im * e3 - t * ρ * hn
        exact ⟨(mul_eq_zero.1 hs0).resolve_right hc₁0, (mul_eq_zero.1 ht0).resolve_right hρ.ne'⟩
      · have hs0 : s = 0 := e1.resolve_right h0
        simp [hs0] at e2 e3
        refine ⟨hs0, ?_⟩
        by_contra ht
        simp [ht, hρ.ne'] at e2 e3
        exact hζ0 y.2 (Complex.ext e2 e3)
    set n := fderiv ℝ (τ m) (0, 0) (1, 0) with hn
    set P := fderiv ℝ (τ m) (0, 0) (0, (ρ : ℂ)) with hP
    set Q := fderiv ℝ (τ m) (0, 0) (0, ((ρ * ε : ℝ) : ℂ) * Complex.I) with hQ
    let b' : C(Circle, E3) := ⟨fun z : Circle => (z : ℂ).re • P + (z : ℂ).im • Q, by fun_prop⟩
    obtain ⟨h', e⟩ := hc.frame_eq_of_family hg c (u := fun _ => 0)
      (z := fun t => (ρ : ℂ) * ζ t) (fun t => (hρζ ρ t hρ hρ1).1) (fun t => (hρζ ρ t hρ hρ1).2)
      (fun t => hγ t) x p q
      (fun s t => by simp [x, ζ, sensedPoint_periodic]) (fun s t => by
        simp [p, ζ, sensedPoint_periodic]) (fun s t => by simp [q, ζ, sensedPoint_periodic]) hpq
      (fun t => by simp [x]) (fun t => by simp [p, hc₁]; ring) (fun t => by simp [q])
      (ContinuousMap.const _ n) b' (fun t => by simp [x, p, n]) fun t => by
        show ((Circle.exp (2 * π * t) : ℂ)).re • P + ((Circle.exp (2 * π * t) : ℂ)).im • Q = _
        rw [hP, hQ, ← map_smul, ← map_smul, ← map_add, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          show x (1, t) = (0, 0) by simp [x]]
        refine congrArg _ (Prod.ext (by simp [q]) ?_)
        show _ = (ρ : ℂ) * sensedPoint ε t
        apply Complex.ext <;>
          simp only [sensedPoint, Prod.snd_add, Prod.smul_snd, Complex.add_re, Complex.add_im,
            Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, smul_eq_mul] <;> ring
    exact e.trans ((frameParity_loopHomologyClass_id _ _ h').symm.trans
      (frameParity_eq_one_of_linear _ b' (fun _ => rfl) (fun _ => rfl) h'))
  · simpa using hγ₀
  · refine linkingNumber_eq_of_eq_intCast _ ?_
    let F : ℝ × ℝ → E3 := fun y => τ m (0, (y.1 : ℂ) * ζ y.2)
    have hF : ContDiff ℝ ∞ F := by
      exact (hτ.smooth m).comp (contDiff_const.prodMk
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
          ((contDiff_sensedPoint ε).comp contDiff_snd)))
    rw [show γ = fun t => F (ρ, t) from funext hγ,
      CircleSurgery.gaussLinkingIntegral_family_eq hF
        (fun x t => by simp [F, ζ, sensedPoint_periodic])
        ((C.smooth j).of_le (by simp)) (C.periodic j) (b := 0) fun x hx t s e => ?_]
    · simp [F, gaussLinkingIntegral, Matrix.det_fin_three]
    · rw [uIcc_of_ge hρ.le] at hx
      rcases hx.1.eq_or_lt with rfl | hx0
      · simp [F, hτ.core] at e
        exact hc.2.2.2.1 j s (mem_iUnion.2 ⟨m, 0, e⟩)
      · have hx1 : x < 1 := hx.2.trans_lt hρ1
        exact hc.apply_notMem_locus hg 0 (hρζ x t hx0 hx1).1 (hρζ x t hx0 hx1).2
          (mem_iUnion.2 ⟨j, s, e.symm⟩)

/-- The framed knot of a component with the transversal velocity of its tube. -/
def IsOpenTubeFamily.framedKnot (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    SpatialFramedLink where
  numComponents := 1
  curve _ := L.curve i
  smooth _ := L.smooth i
  periodic _ := L.periodic i
  deriv_ne_zero _ := L.deriv_ne_zero i
  eq_imp _ _ s t e := ⟨Subsingleton.elim _ _, (L.eq_imp i i s t e).2⟩
  framing _ := tubeVector τ i
  isFraming _ := hτ.isFraming_tubeVector i

/-- On a longitude inside the tube the frame of the fields is that of the framed component. -/
theorem IsChargeField.frame_longitude (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) (i : Fin L.numComponents) (hs : tubeSign (τ i) ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (c : C(Circle, ↥(L.withLocus C hc.2.2.2.1).complement))
    (hcr : ∀ t : ℝ, (c (Circle.exp (2 * π * t)) : E3) = τ i (t, (r : ℂ))) :
    hc.frame hg (loopHomologyClass c) =
      1 + ((hg.tubes.framedKnot i).framingNumber ⟨0, Nat.one_pos⟩ : ZMod 2) := by
  have hτ := hg.tubes
  set c₁ : ℝ := -tubeSign (τ i) * (2 * π) * r with hc₁
  have hc₁0 : c₁ ≠ 0 := by simp [hc₁, hs, hr.ne', Real.pi_ne_zero]
  let x : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => (y.2, (((1 - (y.1 : ℝ)) * r : ℝ) : ℂ)), by
    fun_prop⟩
  let p : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => (0, ⟨(y.1 : ℝ), (1 - (y.1 : ℝ)) * c₁⟩), by
    simp only [Complex.mk_eq_add_mul_I]; fun_prop⟩
  let q : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => ((y.1 : ℝ), (((1 - (y.1 : ℝ)) * r : ℝ) : ℂ)), by
    fun_prop⟩
  have hpq : ∀ y, LinearIndependent ℝ ![p y, q y] := fun y => by
    refine linearIndependent_coords fun s t e1 e2 e3 => ?_
    simp at e1 e2 e3
    rcases eq_or_ne y.1 0 with h0 | h0
    · simp [h0, hc₁0, hr.ne'] at e2 e3
      exact ⟨e3, e2⟩
    · have ht : t = 0 := e1.resolve_right h0
      simp [ht, h0] at e2
      exact ⟨e2, ht⟩
  have hD : Continuous fun y : ℝ => fderiv ℝ (τ i) (y, 0) :=
    ((hτ.smooth i).continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
  obtain ⟨a', ha'⟩ := SpinBall.exists_continuousMap_circle (S := Unit)
    ⟨fun y => tubeVector τ i y.2, (hD.clm_apply continuous_const).comp continuous_snd⟩
    fun _ => (hτ.isFraming_tubeVector i).periodic
  obtain ⟨b', hb'⟩ := SpinBall.exists_continuousMap_circle (S := Unit)
    ⟨fun y => fderiv ℝ (τ i) (y.2, 0) (1, 0),
      (hD.clm_apply continuous_const).comp continuous_snd⟩ fun _ t => by
        show fderiv ℝ (τ i) (t + 1, 0) (1, 0) = _
        rw [hτ.fderiv_add_one]; rfl
  have hT : ∀ t, fderiv ℝ (τ i) (t, 0) (1, 0) = deriv (L.curve i) t := fun t => by
    have h1 := ((hτ.smooth i).differentiable (by simp)
      (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    rw [show (τ i ∘ fun y => (id y, (0 : ℂ))) = L.curve i from funext (hτ.core i)] at h1
    exact h1.deriv.symm
  obtain ⟨h', e⟩ := hc.frame_eq_of_family hg c (u := fun t => t) (z := fun _ => (r : ℂ))
    (fun _ => Complex.ofReal_ne_zero.2 hr.ne')
    (fun _ => by rwa [Complex.norm_real, Real.norm_of_nonneg hr.le]) hcr x p q
    (fun s t => by simp [x, hτ.fderiv_add_one]) (fun s t => by simp [p])
    (fun s t => by simp [q]) hpq (fun t => by simp [x])
    (fun t => by simp [p, hc₁, Complex.ext_iff]; ring) (fun t => by simp [q])
    (a'.comp ⟨fun z => ((), z), by fun_prop⟩) (b'.comp ⟨fun z => ((), z), by fun_prop⟩)
    (fun t => (ha' () t).trans (congrArg₂ (fun (e : ℝ × ℂ) d => fderiv ℝ (τ i) e d)
      (by simp [x]) (by simp [p, Complex.ext_iff])))
    fun t => (hb' () t).trans (congrArg₂ (fun (e : ℝ × ℂ) d => fderiv ℝ (τ i) e d)
      (by simp [x]) (by simp [q]))
  exact e.trans ((hτ.framedKnot i).parity_frame_eq rfl ⟨0, Nat.one_pos⟩ _ _ h'
    (fun t => ha' () t) fun t => (hb' () t).trans (hT t))

/-- The fields of a charge count the linking of their zeros with a component with the parity of
one plus its linking with the other components. -/
theorem IsChargeField.intCast_locusCharge (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) (h : ∀ i j, AreDisjointLoops (C.curve j) (L.curve i))
    (i : Fin L.numComponents) :
    (locusCharge L C h i : ZMod 2) =
      1 + ∑ k, if hk : i = k then 0 else (L.linkingNumber hk : ZMod 2) := by
  classical
  have hτ := hg.tubes
  have hs : ∀ m, tubeSign (τ m) ≠ 0 := fun m hm => by
    have h0 := hc.2.1 m (0, 0) (by simp)
    rw [hm, neg_zero, zero_smul] at h0
    exact v.ne_zero _ h0
  obtain ⟨k, hk⟩ := hc.exists_frameParity_eq hg
  have hk1 : ∀ m, k m = 1 := fun m => by
    obtain ⟨c, γ, hdL, hdC, hcγ, hodd, hlkL, hlkC⟩ := hc.exists_tube_meridian hg (hs m)
    have e := (hk c γ hdL hdC hcγ).symm.trans hodd
    simpa [hlkL, hlkC] using e
  -- the longitude at radius one half
  let f : Fin L.numComponents → ℤ :=
    fun m => Canon.linkingNumber (hτ.areDisjointLoops m (c := 1) one_ne_zero)
  have hfr : L.HasTubeFramings τ f := ⟨hτ, fun m => ⟨by
    simpa using hτ.areDisjointLoops m (c := 1) one_ne_zero, by simp [f, Canon.linkingNumber]⟩⟩
  set r : ℝ := 1 / 2 with hr
  have hr0 : (r : ℂ) ≠ 0 := by simp [hr]
  have hrC : ∀ x : ℝ, 0 < x → x ≤ r → (x : ℂ) ≠ 0 ∧ ‖(x : ℂ)‖ < 1 := fun x hx hxr =>
    ⟨Complex.ofReal_ne_zero.2 hx.ne', by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
      rw [hr] at hxr
      linarith⟩
  have hrr := hrC r (by norm_num [hr]) le_rfl
  let γ : ℝ → E3 := fun t => τ i (t, (r : ℂ))
  have hsm : ContDiff ℝ 1 γ :=
    ((hτ.smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hper : Periodic γ 1 := fun t => hτ.periodic i t _
  obtain ⟨γ', hγ'⟩ := SpinBall.exists_continuousMap_circle (S := Unit)
    ⟨fun y => γ y.2, hsm.continuous.comp continuous_snd⟩ fun _ => hper
  have hmem : ∀ z : Circle, γ' ((), z) ∈ (L.withLocus C hc.2.2.2.1).complement := fun z h' => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, hγ'] at h'
    exact ((mem_image_withLocus _).1 h').elim (hτ.apply_notMem_image _ hr0)
      (hc.apply_notMem_locus hg _ hrr.1 hrr.2)
  let c : C(Circle, ↥(L.withLocus C hc.2.2.2.1).complement) :=
    ⟨fun z => ⟨γ' ((), z), hmem z⟩, (γ'.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hdL : ∀ m, AreDisjointLoops γ (L.curve m) := fun m =>
    ⟨hsm, (L.smooth m).of_le (by simp), hper, L.periodic m,
      fun s t e => hτ.apply_notMem_image s hr0 (mem_iUnion.2 ⟨m, t, e.symm⟩)⟩
  have hdC : ∀ j, AreDisjointLoops γ (C.curve j) := fun j =>
    ⟨hsm, (C.smooth j).of_le (by simp), hper, C.periodic j,
      fun s t e => hc.apply_notMem_locus hg s hrr.1 hrr.2 (mem_iUnion.2 ⟨j, t, e.symm⟩)⟩
  have hval := hk c γ hdL hdC fun t => hγ' () t
  -- the frame is that of the framed component
  have hG : (hτ.framedKnot i).framingNumber ⟨0, Nat.one_pos⟩ = f i :=
    (hτ.framedKnot i).framingNumber_eq_of_hasPushOffLinking _ (hfr.hasPushOffLinking i)
  have hframe : hc.frame hg (loopHomologyClass c) = 1 + (f i : ZMod 2) := by
    rw [hc.frame_longitude hg i (hs i) (r := r) (by norm_num [hr]) (by norm_num [hr]) c
      (fun t => hγ' () t), hG]
  -- linking numbers of the longitude
  have hlkL : ∀ m, (Canon.linkingNumber (hdL m) : ZMod 2) =
      (if hm : i = m then 0 else (L.linkingNumber hm : ZMod 2)) +
        if i = m then (f i : ZMod 2) else 0 := fun m => by
    rcases eq_or_ne i m with rfl | hm
    · rw [dif_pos rfl, if_pos rfl, zero_add]
      congr 1
      refine linkingNumber_eq_of_eq_intCast _ ?_
      rw [gaussLinkingIntegral_comm (hτ.areDisjointLoops i (c := r) (by norm_num [hr])),
        hτ.gaussLinkingIntegral_eq i (a := r) (b := 1) (by norm_num [hr]) one_pos]
      exact (linkingNumber_cast _).symm
    · rw [dif_neg hm, if_neg hm, add_zero]
      congr 1
      refine linkingNumber_eq_of_eq_intCast _ ?_
      rw [CircleSurgery.gaussLinkingIntegral_family_eq (F := fun y => τ i (y.2, (y.1 : ℂ)))
        ((hτ.smooth i).comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst)))
        (fun x t => hτ.periodic i t _) ((L.smooth m).of_le (by simp)) (L.periodic m) (b := 0)
        fun x _ t s e => hm (hτ.eq_imp i m (t, (x : ℂ)) (s, 0) (e.trans (hτ.core m s).symm)).1]
      simp only [Complex.ofReal_zero, hτ.core]
      exact (linkingNumber_cast (L.areDisjointLoops hm)).symm
  have hlkC : ∀ j, Canon.linkingNumber (hdC j) = Canon.linkingNumber (h i j) := fun j => by
    refine linkingNumber_eq_of_eq_intCast _ ?_
    rw [linkingNumber_cast,
      CircleSurgery.gaussLinkingIntegral_family_eq (F := fun y => τ i (y.2, (y.1 : ℂ)))
        ((hτ.smooth i).comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst)))
        (fun x t => hτ.periodic i t _) ((C.smooth j).of_le (by simp)) (C.periodic j) (b := 0)
        fun x hx t s e => ?_]
    · simp only [Complex.ofReal_zero, hτ.core]
      exact gaussLinkingIntegral_comm (h i j)
    · rw [uIcc_of_ge (by norm_num [hr])] at hx
      rcases hx.1.eq_or_lt with rfl | hx0
      · simp [hτ.core] at e
        exact hc.2.2.2.1 j s (mem_iUnion.2 ⟨i, t, e⟩)
      · exact hc.apply_notMem_locus hg t (hrC x hx0 hx.2).1 (hrC x hx0 hx.2).2
          (mem_iUnion.2 ⟨j, s, e.symm⟩)
  rw [hframe] at hval
  simp only [hk1, one_mul, hlkL, hlkC, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ← Int.cast_sum] at hval
  rw [show (∑ j, Canon.linkingNumber (h i j)) = locusCharge L C h i from rfl] at hval
  generalize (∑ m, if hm : i = m then (0 : ZMod 2) else (L.linkingNumber hm : ZMod 2)) = S at hval ⊢
  generalize (f i : ZMod 2) = a at hval
  generalize (locusCharge L C h i : ZMod 2) = b at hval ⊢
  revert hval
  revert a b S
  decide

end Link

/-- A charge at a component has the parity of one plus its linking with the other components. -/
theorem SpatialFramedLink.two_dvd_of_hasCharge {M : Type} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {F : SpatialFramedLink}
    {o : ManifoldOrientation (𝓡 3) M} {τ : Fin F.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → M} {σ : Fin F.numComponents → ℝ × ℂ → M} {u : NonsingularVectorField 3 M}
    {k : Fin F.numComponents → ℤ} (hk : F.toLink.HasCharge o τ ψ σ u k)
    (i : Fin F.numComponents) :
    (2 : ℤ) ∣ k i + 1 + ∑ j ∈ Finset.univ.erase i, F.linkingMatrix i j := by
  classical
  obtain ⟨hg, v, w, C, h, -, hc, hkC⟩ := hk
  have e := hc.intCast_locusCharge hg h i
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  push_cast
  rw [hkC i, e, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [dif_pos rfl, zero_add, Finset.sum_congr rfl fun j hj =>
    show (if hj' : i = j then (0 : ZMod 2) else (F.toLink.linkingNumber hj' : ZMod 2)) =
      (F.linkingMatrix i j : ZMod 2) by
      rw [dif_neg (Finset.ne_of_mem_erase hj).symm, SpatialFramedLink.linkingMatrix,
        dif_neg (Finset.ne_of_mem_erase hj).symm]]
  generalize (∑ j ∈ Finset.univ.erase i, (F.linkingMatrix i j : ZMod 2)) = S
  revert S
  decide

end Canon

end
