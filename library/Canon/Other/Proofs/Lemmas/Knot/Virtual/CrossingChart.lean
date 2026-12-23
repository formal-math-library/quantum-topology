import Canon.Other.Proofs.Lemmas.Knot.Virtual.FrameSign
import Canon.Other.Proofs.Lemmas.Knot.Virtual.RegularProjection

/-!
# Coordinates at a crossing

At a crossing of a regular projection there are coordinates whose two axes are the two strands,
each with its own parameter, and in which nothing else of the projection is seen.

## Main definitions

* `Canon.IsPositiveMapAt`: a map of the plane into an oriented surface is positive at a point.
* `Canon.SurfaceLink.IsCrossingMap`: coordinates at a crossing.

## Main result

* `Canon.SurfaceLink.IsGeneric.exists_isCrossingMap`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {S : ClosedOrientedManifold 2} {f : ℝ × ℝ → S.carrier} {z : ℝ × ℝ} {γ η : ℝ → ℝ × ℝ}
  {a b : ℝ × ℝ} {t u : ℝ}

/-- A map of the plane into an oriented surface sends the two unit vectors at a point to a positive
frame. -/
def IsPositiveMapAt (f : ℝ × ℝ → S.carrier) (z : ℝ × ℝ) : Prop :=
  IsPositiveFrame (S.orientation.orient (f z))
    (planeFrame (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z (1, 0))
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z (0, 1)))

/-- The velocity of the image of a plane curve. -/
theorem curveVelocity_comp_plane (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (γ t))
    (hγ : HasDerivAt γ a t) :
    (curveVelocity (𝓡 2) (f ∘ γ) t : EuclideanSpace ℝ (Fin 2)) =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (γ t) a := by
  rw [curveVelocity, (hf.hasMFDerivAt.comp t hγ.hasFDerivAt.hasMFDerivAt).mfderiv]
  show differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (γ t) ((1 : ℝ) • a) = _
  rw [one_smul]

/-- A bijective differential carries the unit vectors to independent ones. -/
theorem linearIndependent_differential
    (hbij : Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z)) :
    LinearIndependent ℝ ![differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z (1, 0),
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z (0, 1)] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h' : ((s, t) : ℝ × ℝ) = 0 := hbij.injective <| by
    rw [map_zero, ← h, ← map_smul, ← map_smul, ← map_add]
    simp
  simpa using h'

/-- A differential that carries the unit vectors to independent ones is bijective. -/
theorem bijective_differential_plane
    (h : LinearIndependent ℝ ![differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z (1, 0),
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z (0, 1)]) :
    Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z) := by
  set D := differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z
  have hinj : Injective D.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.1 h v.1 v.2 <| by
      rw [← map_smul, ← map_smul, ← map_add]
      simpa using hv
    exact Prod.ext h₁ h₂
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩

/-- The sign of the velocities of two image curves at a common point. -/
theorem isPositiveFrame_comp_plane (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (γ t))
    (hbij : Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (γ t))) (hγ : HasDerivAt γ a t)
    (hη : HasDerivAt η b u) (he : η u = γ t) (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    LinearIndependent ℝ ![(curveVelocity (𝓡 2) (f ∘ γ) t : EuclideanSpace ℝ (Fin 2)),
        curveVelocity (𝓡 2) (f ∘ η) u] ∧
      (IsPositiveFrame (S.orientation.orient (f (γ t)))
          (planeFrame (curveVelocity (𝓡 2) (f ∘ γ) t) (curveVelocity (𝓡 2) (f ∘ η) u)) ↔
        (IsPositiveMapAt f (γ t) ↔ 0 < a.1 * b.2 - a.2 * b.1)) := by
  have hind := linearIndependent_differential hbij
  have hexp : ∀ v : ℝ × ℝ, differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (γ t) v =
      v.1 • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (γ t) (1, 0) +
        v.2 • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (γ t) (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [curveVelocity_comp_plane hf hγ, curveVelocity_comp_plane (he.symm ▸ hf) hη, he, hexp a,
    hexp b]
  refine ⟨?_, isPositiveFrame_planeFrame_combination hind hdet⟩
  have key : ∀ v w : EuclideanSpace ℝ (Fin 2), LinearIndependent ℝ ![v, w] →
      LinearIndependent ℝ ![a.1 • v + a.2 • w, b.1 • v + b.2 • w] := fun v w hvw =>
    LinearIndependent.pair_iff.2 fun s s' h => by
      obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.1 hvw (s * a.1 + s' * b.1)
        (s * a.2 + s' * b.2) (by rw [← h]; module)
      exact ⟨(mul_eq_zero.1 (show s * (a.1 * b.2 - a.2 * b.1) = 0 by
          linear_combination b.2 * h₁ - b.1 * h₂)).resolve_right hdet,
        (mul_eq_zero.1 (show s' * (a.1 * b.2 - a.2 * b.1) = 0 by
          linear_combination a.1 * h₂ - a.2 * h₁)).resolve_right hdet⟩
  exact key _ _ hind

/-- The images of a unit vector under the differential are a continuous field. -/
theorem continuousAt_differential_apply {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f U) (hz : z ∈ U) (e : ℝ × ℝ) :
    ContinuousAt (fun y => (⟨f y, differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f y e⟩ :
      TangentBundle (𝓡 2) S.carrier)) z := by
  have h := ((hf.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).congr
    (f := tangentMapWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f U) (g := tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f)
    fun p hp => (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn p.proj hp)
      ((hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))).symm).continuousAt
    ((hU.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
      (show (⟨z, e⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).proj ∈ U from hz))
  have hsec : Continuous fun y : ℝ × ℝ => (⟨y, e⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact h.comp (f := fun y => (⟨y, e⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) hsec.continuousAt

/-- Near a point at which the differential is bijective it is bijective with the same sign. -/
theorem eventually_isPositiveMapAt_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f U) (hz : z ∈ U)
    (hbij : Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z)) :
    ∀ᶠ y in 𝓝 z, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f y) ∧
      (IsPositiveMapAt f y ↔ IsPositiveMapAt f z) :=
  (eventually_isPositiveFrame_planeFrame_iff (continuousAt_differential_apply hU hf hz (1, 0))
    (continuousAt_differential_apply hU hf hz (0, 1)) (fun _ => rfl)
    (linearIndependent_differential hbij)).mono fun _ h => ⟨bijective_differential_plane h.1, h.2⟩

/-- Over a connected set on which its differential is bijective a map has one sign. -/
theorem isPositiveMapAt_iff_of_isPreconnected {U s : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f U) (hsU : s ⊆ U) (hs : IsPreconnected s)
    (hbij : ∀ y ∈ s, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f y)) {y z : ℝ × ℝ} (hy : y ∈ s)
    (hz : z ∈ s) : IsPositiveMapAt f y ↔ IsPositiveMapAt f z :=
  isPositiveFrame_planeFrame_iff_of_isPreconnected hs
    (fun _ hx => continuousAt_differential_apply hU hf (hsU hx) (1, 0))
    (fun _ hx => continuousAt_differential_apply hU hf (hsU hx) (0, 1)) (fun _ => rfl)
    (fun x hx => linearIndependent_differential (hbij x hx)) hy hz

/-- Two transverse curves through a point are the axes of a map of the plane, with their
velocities as the images of the unit vectors. -/
theorem exists_planeChart {c d : ℝ → S.carrier} {V : Set ℝ} (hV : IsOpen V) (h0 : (0 : ℝ) ∈ V)
    (hc : ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ c V) (hd : ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ d V) (hcd : d 0 = c 0)
    (hind : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2))
      ![curveVelocity (𝓡 2) c 0, curveVelocity (𝓡 2) d 0]) :
    ∃ (U : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → S.carrier), IsOpen U ∧ (0 : ℝ × ℝ) ∈ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ U ∧ (∀ᶠ u in 𝓝 (0 : ℝ), ψ (u, 0) = c u) ∧
      (∀ᶠ v in 𝓝 (0 : ℝ), ψ (0, v) = d v) ∧
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ 0 (1, 0) = curveVelocity (𝓡 2) c 0 ∧
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ 0 (0, 1) = curveVelocity (𝓡 2) d 0 := by
  obtain ⟨φ, hφ, hφc, hφd⟩ := exists_crossChart hV h0 hc hd hcd hind
  set ψ : ℝ × ℝ → S.carrier := fun z => φ (planePoint z.1 z.2)
  have hplane : ContDiff ℝ ∞ fun z : ℝ × ℝ => planePoint z.1 z.2 :=
    contDiff_piLp' 2 fun i => by fin_cases i <;> simp [planePoint] <;> fun_prop
  obtain ⟨Φ, hΦ, hΦeq⟩ := hφ
  set U : Set (ℝ × ℝ) := (fun z => planePoint z.1 z.2) ⁻¹' Φ.source
  have hU : IsOpen U := Φ.open_source.preimage hplane.continuous
  have h0U : (0 : ℝ × ℝ) ∈ U := by
    simpa [U, discSurface.planePoint_eq_zero.2 ⟨rfl, rfl⟩] using hΦ
  have hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ U :=
    (Φ.contMDiffOn_toFun.congr hΦeq).comp hplane.contMDiff.contMDiffOn fun z hz => hz
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ (0 : ℝ × ℝ) :=
    (hψ.contMDiffAt (hU.mem_nhds h0U)).mdifferentiableAt (by simp)
  refine ⟨U, ψ, hU, h0U, hψ, hφc, hφd, ?_, ?_⟩
  · refine (curveVelocity_comp_plane (γ := fun u : ℝ => (u, (0 : ℝ))) (t := 0) hdiff
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _))).symm.trans ?_
    rw [curveVelocity, curveVelocity, EventuallyEq.mfderiv_eq
      (hφc.mono fun u hu => (show (ψ ∘ fun u : ℝ => (u, (0 : ℝ))) u = c u from hu))]
    rfl
  · refine (curveVelocity_comp_plane (γ := fun v : ℝ => ((0 : ℝ), v)) (t := 0) hdiff
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' (0 : ℝ)))).symm.trans ?_
    rw [curveVelocity, curveVelocity, EventuallyEq.mfderiv_eq
      (hφd.mono fun v hv => (show (ψ ∘ fun v : ℝ => ((0 : ℝ), v)) v = d v from hv))]
    rfl

/-- The differential after changes of the two coordinates. -/
theorem differential_comp_diag {a b c : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (a * (z.1 - c), b * z.2)) (v : ℝ × ℝ) :
    differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun y => f (a * (y.1 - c), b * y.2)) z v =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (a * (z.1 - c), b * z.2) (a * v.1, b * v.2) := by
  have hT : HasFDerivAt (fun y : ℝ × ℝ => (a * (y.1 - c), b * y.2))
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    ((hasFDerivAt_fst.sub_const c).const_mul a).prodMk (hasFDerivAt_snd.const_mul b)
  have h := (hf.hasMFDerivAt.comp (f := fun y : ℝ × ℝ => (a * (y.1 - c), b * y.2)) z
    hT.hasMFDerivAt).mfderiv
  exact DFunLike.congr_fun h v

/-- Changes of the two coordinates by factors keep the differential bijective and change the sign
by that of their product. -/
theorem isPositiveMapAt_comp_diag {a b c : ℝ} (hab : a * b ≠ 0)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (a * (z.1 - c), b * z.2))
    (hbij : Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (a * (z.1 - c), b * z.2))) :
    Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun y => f (a * (y.1 - c), b * y.2)) z) ∧
      (IsPositiveMapAt (fun y => f (a * (y.1 - c), b * y.2)) z ↔
        (IsPositiveMapAt f (a * (z.1 - c), b * z.2) ↔ 0 < a * b)) := by
  set D := differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (a * (z.1 - c), b * z.2)
  have hD := differential_comp_diag hf
  have h := isPositiveFrame_planeFrame_combination
    (o := S.orientation.orient (f (a * (z.1 - c), b * z.2)))
    (linearIndependent_differential hbij) (a := a) (b := 0) (c := 0) (d := b) (by simpa using hab)
  have h₁ : D (a, 0) = a • D (1, 0) + (0 : ℝ) • D (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]; simp
  have h₂ : D (0, b) = (0 : ℝ) • D (1, 0) + b • D (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]; simp
  rw [← h₁, ← h₂] at h
  refine ⟨⟨fun v w e => ?_, fun w => ?_⟩, ?_⟩
  · rw [hD, hD] at e
    have e' := Prod.ext_iff.1 (hbij.injective e)
    exact Prod.ext (mul_left_cancel₀ (left_ne_zero_of_mul hab) e'.1)
      (mul_left_cancel₀ (right_ne_zero_of_mul hab) e'.2)
  · obtain ⟨v, rfl⟩ := hbij.surjective w
    refine ⟨(v.1 / a, v.2 / b), ?_⟩
    rw [hD, mul_div_cancel₀ _ (left_ne_zero_of_mul hab),
      mul_div_cancel₀ _ (right_ne_zero_of_mul hab)]
  · simp only [IsPositiveMapAt, hD, mul_one, mul_zero]
    simpa [IsPositiveMapAt] using h

/-- Membership of a square about the origin. -/
theorem mem_ball_zero_prod {z : ℝ × ℝ} {r : ℝ} :
    z ∈ ball (0 : ℝ × ℝ) r ↔ |z.1| < r ∧ |z.2| < r := by
  simp [Prod.norm_def]

namespace SurfaceLink

variable {L : SurfaceLink S}

/-- A parameter over a crossing is one of its two. -/
theorem IsGeneric.sameParam_or_of_shadow_eq (hL : L.IsGeneric)
    {p q x : Fin L.numComponents × ℝ} (hpq : L.shadow p.1 p.2 = L.shadow q.1 q.2)
    (hne : ¬SameParam p q) (hx : L.shadow x.1 x.2 = L.shadow p.1 p.2) :
    SameParam x p ∨ SameParam x q := by
  have hmem : ∀ y : Fin L.numComponents × ℝ, (y.1, Int.fract y.2).2 ∈ Ico (0 : ℝ) 1 := fun y =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hsh : ∀ y : Fin L.numComponents × ℝ,
      L.shadow y.1 (Int.fract y.2) = L.shadow y.1 y.2 := fun y =>
    L.shadow_eq_of_sameParam (L.sameParam_fract y)
  have hs : ∀ y y' : Fin L.numComponents × ℝ, (y.1, Int.fract y.2) = (y'.1, Int.fract y'.2) →
      SameParam y y' := fun y y' e =>
    (L.sameParam_fract y).symm.trans (e ▸ L.sameParam_fract y')
  rcases hL.double (x.1, Int.fract x.2) (p.1, Int.fract p.2) (q.1, Int.fract q.2) (hmem x)
    (hmem p) (hmem q) (by simp only [hsh, hx]) (by simp only [hsh, hx, hpq]) with e | e | e
  exacts [.inl (hs _ _ e), .inr (hs _ _ e), absurd (hs _ _ e) hne]

/-- Near a point at which a map is injective, the projection meets its image only along the
curves in its source that lie over the parameters met at that point. -/
theorem eventually_forall_of_shadow_eq {X : Type*} [TopologicalSpace X] {g : X → S.carrier}
    {x₀ : X} (hg : ContinuousAt g x₀) {N : Set X} (hN : N ∈ 𝓝 x₀) (hinj : InjOn g N)
    (Q : X → Fin L.numComponents × ℝ → Prop)
    (hQ : ∀ x : Fin L.numComponents × ℝ, L.shadow x.1 x.2 = g x₀ → ∃ e : ℝ → X,
      Tendsto e (𝓝 x.2) (𝓝 x₀) ∧ ∀ᶠ t in 𝓝 x.2, g (e t) = L.shadow x.1 t ∧ Q (e t) (x.1, t)) :
    ∀ᶠ y in 𝓝 x₀, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, L.shadow j t = g y → Q y (j, t) := by
  refine eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually
    fun t _ => ?_
  by_cases heq : L.shadow j t = g x₀
  · obtain ⟨e, he, hev⟩ := hQ (j, t) heq
    filter_upwards [continuousAt_fst.eventually (eventually_mem_set.2 hN),
      continuousAt_snd.eventually (hev.and (he.eventually (eventually_mem_set.2 hN)))]
      with w hw ⟨⟨hew, hQw⟩, hwN⟩ h
    rwa [hinj hw hwN (h.symm.trans hew.symm)]
  · have hne : ∀ᶠ w : X × ℝ in 𝓝 (x₀, t), L.shadow j w.2 ≠ g w.1 :=
      (((L.contMDiff_shadow j).continuous.continuousAt.comp continuousAt_snd).prodMk
        (hg.comp continuousAt_fst)).eventually
          ((isClosed_diagonal.isOpen_compl.mem_nhds heq : _))
    exact hne.mono fun w hw h => absurd h hw

/-- Coordinates on a square about a crossing of two strands: its axes are the strands with their
parameters, and the projection meets the square only along them. -/
structure IsCrossingMap (L : SurfaceLink S) (p q : Fin L.numComponents × ℝ)
    (ψ : ℝ × ℝ → S.carrier) (r : ℝ) : Prop where
  pos : 0 < r
  smoothOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ (ball 0 r)
  injOn : InjOn ψ (ball 0 r)
  bijective : ∀ z ∈ ball (0 : ℝ × ℝ) r, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ z)
  left : ∀ u, |u| < r → ψ (u, 0) = L.shadow p.1 (p.2 + u)
  right : ∀ v, |v| < r → ψ (0, v) = L.shadow q.1 (q.2 + v)
  eq_shadow : ∀ z ∈ ball (0 : ℝ × ℝ) r, ∀ x, L.shadow x.1 x.2 = ψ z →
    (z.2 = 0 ∧ SameParam x (p.1, p.2 + z.1)) ∨ (z.1 = 0 ∧ SameParam x (q.1, q.2 + z.2))

/-- At a crossing there are coordinates. -/
theorem IsGeneric.exists_isCrossingMap (hL : L.IsGeneric) {p q : Fin L.numComponents × ℝ}
    (hpq : L.shadow p.1 p.2 = L.shadow q.1 q.2) (hne : ¬SameParam p q) :
    ∃ ψ r, L.IsCrossingMap p q ψ r := by
  have hshift : ∀ y : Fin L.numComponents × ℝ,
      ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun u => L.shadow y.1 (u + y.2)) := fun y =>
    (L.contMDiff_shadow y.1).comp (contDiff_id.add contDiff_const).contMDiff
  have hvel : ∀ y : Fin L.numComponents × ℝ,
      (curveVelocity (𝓡 2) (fun u => L.shadow y.1 (u + y.2)) 0 : EuclideanSpace ℝ (Fin 2)) =
        L.shadowVelocity y.1 y.2 := fun y => curveVelocity_add_const (L.contMDiff_shadow y.1)
  have hind : LinearIndependent ℝ ![L.shadowVelocity p.1 p.2, L.shadowVelocity q.1 q.2] := by
    have h := hL.transverse (p.1, Int.fract p.2) (q.1, Int.fract q.2)
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      (fun e => hne ((L.sameParam_fract p).symm.trans (e ▸ L.sameParam_fract q)))
      ((L.shadow_eq_of_sameParam (L.sameParam_fract p)).trans
        (hpq.trans (L.shadow_eq_of_sameParam (L.sameParam_fract q)).symm))
    rwa [L.shadowVelocity_eq_of_sameParam (L.sameParam_fract p),
      L.shadowVelocity_eq_of_sameParam (L.sameParam_fract q)] at h
  obtain ⟨U, ψ, hU, h0U, hψ, hpψ, hqψ, h₁, h₂⟩ := exists_planeChart isOpen_univ (mem_univ (0 : ℝ))
    (hshift p).contMDiffOn (hshift q).contMDiffOn (by simp [hpq]) (by rwa [hvel, hvel])
  have hp : ∀ᶠ u in 𝓝 (0 : ℝ), ψ (u, 0) = L.shadow p.1 (p.2 + u) :=
    hpψ.mono fun u hu => by simpa [add_comm] using hu
  have hq : ∀ᶠ v in 𝓝 (0 : ℝ), ψ (0, v) = L.shadow q.1 (q.2 + v) :=
    hqψ.mono fun v hv => by simpa [add_comm] using hv
  have hbij : Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ 0) := by
    refine bijective_differential_plane ?_
    rw [h₁, h₂, hvel, hvel]
    exact hind
  obtain ⟨N, hN, hNinj⟩ := exists_injOn_nhds_of_bijective_mfderiv
    ((hψ.contMDiffAt (hU.mem_nhds h0U)).of_le (by simp)) (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓡 2) (f := ψ) hbij
  have hψ0 : ψ 0 = L.shadow p.1 p.2 := by
    simpa [Prod.mk_zero_zero] using hp.self_of_nhds
  have hclear := eventually_forall_of_shadow_eq (L := L)
    (hψ.continuousOn.continuousAt (hU.mem_nhds h0U)) hN hNinj
    (fun z x => (z.2 = 0 ∧ SameParam x (p.1, p.2 + z.1)) ∨
      (z.1 = 0 ∧ SameParam x (q.1, q.2 + z.2))) fun x hx => by
    rcases hL.sameParam_or_of_shadow_eq hpq hne (hx.trans hψ0) with h | h
    · obtain ⟨hi, k, hk⟩ := h
      refine ⟨fun t => (t - x.2, 0),
        Continuous.tendsto' (by fun_prop) _ _ (by simp [Prod.ext_iff]), ?_⟩
      have ht : Tendsto (fun t => t - x.2) (𝓝 x.2) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (sub_self _)
      filter_upwards [ht.eventually hp] with t ht'
      refine ⟨?_, .inl ⟨rfl, hi, k, by simp [hk]; ring⟩⟩
      rw [ht', hk, hi, show x.2 + k + (t - x.2) = t + k by ring, L.shadow_add_int]
    · obtain ⟨hi, k, hk⟩ := h
      refine ⟨fun t => (0, t - x.2),
        Continuous.tendsto' (by fun_prop) _ _ (by simp [Prod.ext_iff]), ?_⟩
      have ht : Tendsto (fun t => t - x.2) (𝓝 x.2) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (sub_self _)
      filter_upwards [ht.eventually hq] with t ht'
      refine ⟨?_, .inr ⟨rfl, hi, k, by simp [hk]; ring⟩⟩
      rw [ht', hk, hi, show x.2 + k + (t - x.2) = t + k by ring, L.shadow_add_int]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_mem_set.2 (hU.mem_nhds h0U)).and ((eventually_mem_set.2 hN).and
      ((eventually_isPositiveMapAt_iff hU hψ h0U hbij).and hclear)))
  obtain ⟨r₁, hr₁, haxes⟩ := Metric.eventually_nhds_iff_ball.1 (hp.and hq)
  refine ⟨ψ, min r r₁, lt_min hr hr₁, hψ.mono fun z hz => ?_, hNinj.mono fun z hz => ?_,
    fun z hz => ?_, fun u hu => ?_, fun v hv => ?_, fun z hz x hx => ?_⟩
  · exact (hball z (ball_subset_ball (min_le_left _ _) hz)).1
  · exact (hball z (ball_subset_ball (min_le_left _ _) hz)).2.1
  · exact (hball z (ball_subset_ball (min_le_left _ _) hz)).2.2.1.1
  · exact (haxes u (by simpa using hu.trans_le (min_le_right _ _))).1
  · exact (haxes v (by simpa using hv.trans_le (min_le_right _ _))).2
  · have h := (hball z (ball_subset_ball (min_le_left _ _) hz)).2.2.2 x.1 (Int.fract x.2)
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      ((L.shadow_eq_of_sameParam (L.sameParam_fract x)).trans hx)
    exact h.imp (And.imp_right ((L.sameParam_fract x).symm.trans))
      (And.imp_right ((L.sameParam_fract x).symm.trans))

namespace IsCrossingMap

variable {p q : Fin L.numComponents × ℝ} {ψ : ℝ × ℝ → S.carrier} {r : ℝ}

/-- Coordinates with the strands interchanged. -/
theorem swap (h : L.IsCrossingMap p q ψ r) : L.IsCrossingMap q p (ψ ∘ Prod.swap) r := by
  have hmem : ∀ {z : ℝ × ℝ}, z ∈ ball (0 : ℝ × ℝ) r → z.swap ∈ ball (0 : ℝ × ℝ) r := fun hz =>
    mem_ball_zero_prod.2 (mem_ball_zero_prod.1 hz).symm
  set T : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (ψ ∘ Prod.swap) (ball 0 r) :=
    h.smoothOn.comp T.contDiff.contMDiff.contMDiffOn fun z hz => hmem hz
  refine ⟨h.pos, hs, fun a ha b hb e => Prod.swap_injective (h.injOn (hmem ha) (hmem hb) e),
    fun z hz => ?_, fun u hu => h.right u hu, fun v hv => h.left v hv, fun z hz x hx => ?_⟩
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ z.swap :=
      (h.smoothOn.contMDiffAt (isOpen_ball.mem_nhds (hmem hz))).mdifferentiableAt (by simp)
    show Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ψ ∘ Prod.swap) z)
    rw [(hd.hasMFDerivAt.comp z (T.hasFDerivAt (x := z)).hasMFDerivAt).mfderiv]
    exact (h.bijective _ (hmem hz)).comp T.bijective
  · exact (h.eq_shadow _ (hmem hz) x hx).symm

/-- Coordinates on a smaller square. -/
theorem mono (h : L.IsCrossingMap p q ψ r) {r' : ℝ} (h0 : 0 < r') (hle : r' ≤ r) :
    L.IsCrossingMap p q ψ r' :=
  ⟨h0, h.smoothOn.mono (ball_subset_ball hle), h.injOn.mono (ball_subset_ball hle),
    fun z hz => h.bijective z (ball_subset_ball hle hz), fun u hu => h.left u (hu.trans_le hle),
    fun v hv => h.right v (hv.trans_le hle), fun z hz => h.eq_shadow z (ball_subset_ball hle hz)⟩

/-- At the crossing both strands are seen. -/
theorem shadow_eq (h : L.IsCrossingMap p q ψ r) : L.shadow p.1 p.2 = L.shadow q.1 q.2 := by
  have h₁ := h.left 0 (by simpa using h.pos)
  have h₂ := h.right 0 (by simpa using h.pos)
  rw [add_zero] at h₁ h₂
  exact h₁.symm.trans h₂

/-- The value at the centre. -/
theorem apply_zero (h : L.IsCrossingMap p q ψ r) : ψ 0 = L.shadow p.1 p.2 := by
  simpa [Prod.mk_zero_zero] using h.left 0 (by simpa using h.pos)

/-- The differential at the centre carries the unit vectors to the two velocities. -/
theorem differential_zero (h : L.IsCrossingMap p q ψ r) :
    differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ 0 (1, 0) = L.shadowVelocity p.1 p.2 ∧
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ 0 (0, 1) = L.shadowVelocity q.1 q.2 := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ (0 : ℝ × ℝ) :=
    (h.smoothOn.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self h.pos))).mdifferentiableAt
      (by simp)
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < r :=
    (continuous_abs.tendsto' 0 0 abs_zero).eventually_lt_const h.pos
  have hvel : ∀ y : Fin L.numComponents × ℝ, ∀ g : ℝ → S.carrier,
      (∀ᶠ u in 𝓝 (0 : ℝ), g u = L.shadow y.1 (y.2 + u)) →
      (curveVelocity (𝓡 2) g 0 : EuclideanSpace ℝ (Fin 2)) = L.shadowVelocity y.1 y.2 := by
    intro y g hg
    rw [shadowVelocity, ← curveVelocity_add_const (s := y.2) (L.contMDiff_shadow y.1),
      curveVelocity, curveVelocity, EventuallyEq.mfderiv_eq
        (hg.mono fun u hu => (show g u = L.shadow y.1 (u + y.2) by rw [hu, add_comm]))]
    rfl
  exact ⟨(curveVelocity_comp_plane (γ := fun u : ℝ => (u, (0 : ℝ))) (t := 0) hd
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _))).symm.trans
        (hvel p _ (hev.mono fun u hu => h.left u hu)),
    (curveVelocity_comp_plane (γ := fun v : ℝ => ((0 : ℝ), v)) (t := 0) hd
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' (0 : ℝ)))).symm.trans
        (hvel q _ (hev.mono fun v hv => h.right v hv))⟩

/-- The sign of the crossing is that of the coordinates. -/
theorem isPositiveMapAt_iff (h : L.IsCrossingMap p q ψ r) :
    IsPositiveMapAt ψ 0 ↔ IsPositiveFrame (S.orientation.orient (L.shadow p.1 p.2))
      (planeFrame (L.shadowVelocity p.1 p.2) (L.shadowVelocity q.1 q.2)) := by
  rw [IsPositiveMapAt, h.differential_zero.1, h.differential_zero.2, h.apply_zero]

/-- Interchanging the strands of coordinates at a crossing reverses their sign. -/
theorem isPositiveMapAt_swap (h : L.IsCrossingMap p q ψ r) :
    ¬(IsPositiveMapAt ψ 0 ↔ IsPositiveMapAt (ψ ∘ Prod.swap) 0) := by
  have hind : LinearIndependent ℝ ![L.shadowVelocity p.1 p.2, L.shadowVelocity q.1 q.2] := by
    rw [← h.differential_zero.1, ← h.differential_zero.2]
    exact linearIndependent_differential (h.bijective 0 (mem_ball_self h.pos))
  rw [h.isPositiveMapAt_iff, h.swap.isPositiveMapAt_iff, ← h.shadow_eq]
  rcases isPositiveFrame_or_swap (S.orientation.orient (L.shadow p.1 p.2)) hind with e | e
  · exact fun hiff => not_isPositiveFrame_swap e (hiff.1 e)
  · exact fun hiff => not_isPositiveFrame_swap e (hiff.2 e)

/-- Away from its centre the axis of coordinates at a crossing has no double points. -/
theorem not_isDoublePoint_left (h : L.IsCrossingMap p q ψ r) {u : ℝ} (hu : |u| < r)
    (hu0 : u ≠ 0) : ¬L.IsDoublePoint (p.1, p.2 + u) := by
  rintro ⟨x, -, hne, hx⟩
  rcases h.eq_shadow (u, 0) (mem_ball_zero_prod.2 ⟨hu, by simpa using h.pos⟩) x
    (hx.trans (h.left u hu).symm) with ⟨-, h'⟩ | ⟨e, -⟩
  exacts [hne h', hu0 e]

end IsCrossingMap

end SurfaceLink

end Canon

end
