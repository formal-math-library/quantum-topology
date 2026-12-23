import Canon.Other.Proofs.Lemmas.Manifold.IsotopyDifferential
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Data
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant

/-!
# Flows agreeing below a level

When two gradient-like fields of a function agree up to a level, their flows are conjugate on the
parts of the manifold whose orbits reach below it, by a map fixed below the level. The conjugation
carries a dotted ball of one flow to a dotted ball of the other.

## Main definitions

* `Canon.lowTransfer`: the conjugation.

## Main results

* `Canon.IsFlowPairBelow.isLocalDiffeomorphAt_lowTransfer`, `preservesOrientationAt_lowTransfer`;
* `Canon.IsFlowPairBelow.isDottedData`, `image_surgeryOrbits`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

open FlowHandle

/-- A tube leaves the link outside its core. -/
theorem notMem_sphereImage_tube {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : L.IsOpenTubeFamily τ)
    {i : Fin L.numComponents} {u : ℝ} {z : ℂ} (hz : z ≠ 0) :
    toSphereThree (τ i (u, z)) ∉ L.sphereImage := fun ⟨x, hx, e⟩ => by
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
  exact hz (h.eq_imp i j (u, z) (t, 0)
    ((toSphereThree_injective e).symm.trans (h.core j t).symm)).2.1

/-- The time maps of a flow preserve orientations. -/
theorem IsFlowOf.preservesOrientationAt_time {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} (hφ : IsFlowOf φ X)
    (o : ManifoldOrientation (𝓡 n) M) (t : ℝ) (x : M) :
    PreservesOrientationAt o o (φ t) x :=
  Manifold.preservesOrientation_slice (I := 𝓡 n) o (G := fun q : ℝ × M => φ q.1 q.2)
    (S := univ) isOpen_univ hφ.contMDiff.contMDiffOn (fun y _ => hφ.map_zero y)
    (fun s y _ => bijective_differential (I := 𝓡 n) (J := 𝓡 n)
      (hφ.isLocalDiffeomorph_time s y) (by simp)) t (mem_univ x)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The points whose orbit goes below the level `a`. -/
def sublevelOrbits (f : M → ℝ) (φ : ℝ → M → M) (a : ℝ) : Set M := {x | ∃ t, f (φ t x) < a}

/-- A point is carried by `φ` below the level `a` and back by `φ'`. -/
def lowTransfer (f : M → ℝ) (φ φ' : ℝ → M → M) (a : ℝ) (x : M) : M :=
  φ' (-Classical.epsilon fun t => f (φ t x) ≤ a)
    (φ (Classical.epsilon fun t => f (φ t x) ≤ a) x)

/-- Two gradient-like fields of one function agreeing up to the level `a`, with their flows. -/
structure IsFlowPairBelow (f : M → ℝ) (X X' : M → EuclideanSpace ℝ (Fin 4)) (φ φ' : ℝ → M → M)
    (a : ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f
  left : IsGradientLike f X
  right : IsGradientLike f X'
  flow_left : IsFlowOf φ X
  flow_right : IsFlowOf φ' X'
  eq_of_le : ∀ x, f x ≤ a → X' x = X x

namespace IsFlowPairBelow

variable [T2Space M] {f : M → ℝ} {X X' : M → EuclideanSpace ℝ (Fin 4)} {φ φ' : ℝ → M → M} {a : ℝ}
  {x y : M} (H : IsFlowPairBelow f X X' φ φ' a)

include H

omit [T2Space M] in
/-- The two pairs are alike. -/
theorem symm : IsFlowPairBelow f X' X φ' φ a :=
  ⟨H.contMDiff, H.right, H.left, H.flow_right, H.flow_left, fun x hx => (H.eq_of_le x hx).symm⟩

/-- Backwards the orbits of a point up to the level agree. -/
theorem flow_eq (hy : f y ≤ a) {t : ℝ} (ht : t ≤ 0) : φ' t y = φ t y := by
  have hd : EqOn (fun s => φ' s (φ (-1) y)) (fun s => φ s (φ (-1) y)) (Ioo (t - 1) 1) := by
    refine H.flow_left.eqOn_of_forall_eq H.flow_right H.right.1 ⟨by linarith, one_pos⟩
      fun s hs => H.eq_of_le _ (le_trans ?_ hy)
    rw [← H.flow_left.map_add]
    simpa [H.flow_left.map_zero] using
      H.left.monotone_height H.flow_left H.contMDiff y (show s + -1 ≤ 0 by linarith [hs.2])
  have hc := hd.closure
    (H.flow_right.continuous.comp (continuous_id.prodMk continuous_const))
    (H.flow_left.continuous.comp (continuous_id.prodMk continuous_const))
  rw [closure_Ioo (by linarith)] at hc
  have h1 : φ' 1 (φ (-1) y) = y := (hc ⟨by linarith, le_rfl⟩).trans (H.flow_left.apply_neg 1 y)
  have ht' := hc (show t + 1 ∈ Icc (t - 1) 1 from ⟨by linarith, by linarith⟩)
  simp only [H.flow_right.map_add, h1, ← H.flow_left.map_add] at ht'
  simpa [← add_assoc] using ht'

/-- Any time bringing the point below the level gives the conjugation. -/
theorem lowTransfer_eq {t : ℝ} (ht : f (φ t x) ≤ a) :
    lowTransfer f φ φ' a x = φ' (-t) (φ t x) := by
  have key : ∀ {s t : ℝ}, s ≤ t → f (φ t x) ≤ a → φ' (-s) (φ s x) = φ' (-t) (φ t x) := by
    intro s t hst ht
    have e : φ s x = φ' (s - t) (φ t x) := by
      rw [H.flow_eq ht (sub_nonpos.2 hst), ← H.flow_left.map_add, sub_add_cancel]
    rw [e, ← H.flow_right.map_add]
    ring_nf
  have hs : f (φ (Classical.epsilon fun t => f (φ t x) ≤ a) x) ≤ a :=
    Classical.epsilon_spec (p := fun t => f (φ t x) ≤ a) ⟨t, ht⟩
  rcases le_total (Classical.epsilon fun t => f (φ t x) ≤ a) t with h | h
  exacts [key h ht, (key h hs).symm]

/-- Up to the level nothing moves. -/
theorem lowTransfer_of_le (hx : f x ≤ a) : lowTransfer f φ φ' a x = x := by
  rw [H.lowTransfer_eq (t := 0) (by rwa [H.flow_left.map_zero]), neg_zero, H.flow_left.map_zero,
    H.flow_right.map_zero]

/-- The conjugation carries one flow to the other. -/
theorem lowTransfer_flow (hx : x ∈ sublevelOrbits f φ a) (t : ℝ) :
    lowTransfer f φ φ' a (φ t x) = φ' t (lowTransfer f φ φ' a x) := by
  obtain ⟨s, hs⟩ := hx
  rw [H.lowTransfer_eq hs.le, H.lowTransfer_eq (t := s - t)
    (by rw [← H.flow_left.map_add, sub_add_cancel]; exact hs.le), ← H.flow_left.map_add,
    ← H.flow_right.map_add]
  ring_nf

/-- The conjugation maps the low part to the low part. -/
theorem lowTransfer_mem (hx : x ∈ sublevelOrbits f φ a) :
    lowTransfer f φ φ' a x ∈ sublevelOrbits f φ' a := by
  obtain ⟨s, hs⟩ := hx
  exact ⟨s, by rwa [H.lowTransfer_eq hs.le, H.flow_right.apply_neg]⟩

/-- The conjugation back is inverse. -/
theorem lowTransfer_lowTransfer (hx : x ∈ sublevelOrbits f φ a) :
    lowTransfer f φ' φ a (lowTransfer f φ φ' a x) = x := by
  obtain ⟨s, hs⟩ := hx
  have e : φ' s (lowTransfer f φ φ' a x) = φ s x := by
    rw [H.lowTransfer_eq hs.le, H.flow_right.apply_neg]
  rw [H.symm.lowTransfer_eq (t := s) (e.symm ▸ hs.le), e, H.flow_left.neg_apply]

/-- The conjugation is injective on the low part. -/
theorem injOn_lowTransfer : InjOn (lowTransfer f φ φ' a) (sublevelOrbits f φ a) :=
  fun x hx y hy e => by
    rw [← H.lowTransfer_lowTransfer hx, e, H.lowTransfer_lowTransfer hy]

/-- The conjugation maps the low part onto the low part. -/
theorem image_sublevelOrbits :
    lowTransfer f φ φ' a '' sublevelOrbits f φ a = sublevelOrbits f φ' a :=
  Subset.antisymm (image_subset_iff.2 fun _ hx => H.lowTransfer_mem hx) fun _ hy =>
    ⟨_, H.symm.lowTransfer_mem hy, H.symm.lowTransfer_lowTransfer hy⟩

omit [T2Space M] in
/-- The low part is invariant. -/
theorem flow_mem_sublevelOrbits (hx : x ∈ sublevelOrbits f φ a) (t : ℝ) :
    φ t x ∈ sublevelOrbits f φ a := by
  obtain ⟨s, hs⟩ := hx
  exact ⟨s - t, by rwa [← H.flow_left.map_add, sub_add_cancel]⟩

/-- Near a point of the low part the conjugation is a composite of time maps. -/
theorem eventually_lowTransfer_eq (hx : x ∈ sublevelOrbits f φ a) :
    ∃ t, lowTransfer f φ φ' a =ᶠ[𝓝 x] φ' (-t) ∘ φ t := by
  obtain ⟨t, ht⟩ := hx
  refine ⟨t, ?_⟩
  filter_upwards [(H.contMDiff.continuous.comp
    (H.flow_left.contMDiff_time t).continuous).continuousAt.eventually_lt continuousAt_const ht]
    with y hy
  exact H.lowTransfer_eq (show f (φ t y) ≤ a from hy.le)

/-- The conjugation is a local diffeomorphism on the low part. -/
theorem isLocalDiffeomorphAt_lowTransfer (hx : x ∈ sublevelOrbits f φ a) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (lowTransfer f φ φ' a) x := by
  obtain ⟨t, he⟩ := H.eventually_lowTransfer_eq hx
  exact ((H.flow_left.isLocalDiffeomorph_time t x).comp (K := 𝓡 4) (P := M) (g := φ' (-t))
    (hg := H.flow_right.isLocalDiffeomorph_time _ _)).congr_of_eventuallyEq he

/-- The conjugation preserves orientations. -/
theorem preservesOrientationAt_lowTransfer (o : ManifoldOrientation (𝓡 4) M)
    (hx : x ∈ sublevelOrbits f φ a) : PreservesOrientationAt o o (lowTransfer f φ φ' a) x := by
  obtain ⟨t, he⟩ := H.eventually_lowTransfer_eq hx
  exact ((H.flow_right.preservesOrientationAt_time o (-t) _).comp
    (H.flow_left.preservesOrientationAt_time o t x)
    ((H.flow_right.contMDiff_time _).contMDiffAt.mdifferentiableAt (by simp))
    ((H.flow_left.contMDiff_time t).contMDiffAt.mdifferentiableAt (by simp))).congr he

variable {o : ManifoldOrientation (𝓡 4) M} {U : SpatialFramedLink}
  {Δ : Fin U.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
  {τ : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Ψ : EuclideanSpace ℝ (Fin 4) → M} {κ : SphereThree → M}
  {s : Fin U.numComponents → ℝ × ℂ → M}
  (D : IsDottedData o φ (sublevelOrbits f φ a) U Δ τ Ψ κ s)

include D

omit [T2Space M] in
/-- The solid tori lie in the low part. -/
theorem solid_mem (i : Fin U.numComponents) (q : ℝ × ℂ) : s i q ∈ sublevelOrbits f φ a := by
  have hκ : ∀ p ∉ U.toLink.sphereImage, κ p ∈ sublevelOrbits f φ a := fun p hp =>
    D.image_union.subset (.inr ⟨p, hp, 0, le_rfl, H.flow_left.map_zero _⟩)
  obtain ⟨u, z⟩ := q
  by_cases hz : z = 0
  · exact hz ▸ D.core_mem i u
  obtain ⟨r, hr, v, rfl⟩ : ∃ r : ℝ, 0 < r ∧ ∃ v, (r : ℂ) * unitPoint v = z :=
    ⟨‖z‖, norm_pos_iff.2 hz, Complex.arg z / (2 * Real.pi), by
      rw [unitPoint, Circle.coe_exp, mul_div_cancel₀ _ (by positivity)]
      exact Complex.norm_mul_exp_arg_mul_I z⟩
  obtain ⟨c, hc⟩ := D.surgery.gluing i u v r hr
  rw [hc]
  exact H.flow_mem_sublevelOrbits (hκ _ (notMem_sphereImage_tube D.surgery.tubes (mul_ne_zero
    (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)))) c

/-- The conjugation carries a dotted ball to a dotted ball. -/
theorem isDottedData :
    IsDottedData o φ' (sublevelOrbits f φ' a) U Δ τ (lowTransfer f φ φ' a ∘ Ψ)
      (lowTransfer f φ φ' a ∘ κ) fun i => lowTransfer f φ φ' a ∘ s i := by
  set G := lowTransfer f φ φ' a
  have hB : ∀ x ∈ U.toLink.dottedBall Finset.univ Δ, Ψ x ∈ sublevelOrbits f φ a := fun x hx =>
    D.image_union.subset (.inl (mem_image_of_mem Ψ hx))
  have hκ : ∀ p ∉ U.toLink.sphereImage, κ p ∈ sublevelOrbits f φ a := fun p hp =>
    D.image_union.subset (.inr ⟨p, hp, 0, le_rfl, H.flow_left.map_zero _⟩)
  have horb : ∀ p ∉ U.toLink.sphereImage, ∀ t, φ' t (G (κ p)) = G (φ t (κ p)) := fun p hp t =>
    (H.lowTransfer_flow (hκ p hp) t).symm
  have hiso : ∀ p ∉ U.toLink.sphereImage, ∀ t : ℝ,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ' (G ∘ κ)) (t, p) :=
    fun p hp t => by
      refine ((D.flowBall.isLocalDiffeomorphAt_orbit p hp t).comp (K := 𝓡 4) (P := M) (g := G)
        (hg := H.isLocalDiffeomorphAt_lowTransfer
          (H.flow_mem_sublevelOrbits (hκ p hp) t))).congr_of_eventuallyEq ?_
      filter_upwards [(D.flowBall.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (t, p) ∈ Prod.snd ⁻¹' U.toLink.sphereImageᶜ from hp)] with q hq
      exact horb q.2 hq q.1
  have hinj : InjOn (orbitMap φ' (G ∘ κ)) (univ ×ˢ U.toLink.sphereImageᶜ) :=
    fun q hq q' hq' e => by
      simp only [orbitMap, comp_apply, horb _ hq.2, horb _ hq'.2] at e
      exact D.flowBall.injOn_orbit hq hq' (H.injOn_lowTransfer
        (H.flow_mem_sublevelOrbits (hκ _ hq.2) _) (H.flow_mem_sublevelOrbits (hκ _ hq'.2) _) e)
  have hflow : ∀ i q t, φ' t (G (s i q)) = G (φ t (s i q)) := fun i q t =>
    (H.lowTransfer_flow (H.solid_mem D i q) t).symm
  refine
    { link_eq := D.link_eq
      framing := D.framing
      discs := D.discs
      tubeFramings := D.tubeFramings
      flowBall :=
        { isClosed := D.flowBall.isClosed
          isOpen := D.flowBall.isOpen
          subset_ball := D.flowBall.subset_ball
          smul_mem_iff := D.flowBall.smul_mem_iff
          isLocalDiffeomorphAt := fun x hx =>
            (D.flowBall.isLocalDiffeomorphAt x hx).comp (K := 𝓡 4) (P := M) (g := G)
              (hg := H.isLocalDiffeomorphAt_lowTransfer (hB x hx))
          injOn := fun x hx y hy e =>
            D.flowBall.injOn hx hy (H.injOn_lowTransfer (hB x hx) (hB y hy) e)
          collar := fun p hp r hr => by
            simp only [comp_apply, D.flowBall.collar p hp r hr, horb p hp]
          isLocalDiffeomorphAt_orbit := hiso
          injOn_orbit := hinj
          orbit_neg := fun x hx p hp t e => by
            simp only [comp_apply, horb p hp] at e
            exact D.flowBall.orbit_neg x hx p hp t
              (H.injOn_lowTransfer (hB x hx) (H.flow_mem_sublevelOrbits (hκ p hp) t) e) }
      positive := fun x hx =>
        (H.preservesOrientationAt_lowTransfer o (hB x hx)).comp (D.positive x hx)
          ((H.isLocalDiffeomorphAt_lowTransfer (hB x hx)).mdifferentiableAt (by simp))
          ((D.flowBall.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))
      neg_mem := fun q hq t ht => by
        obtain ⟨x, hx, e⟩ := D.neg_mem q hq t ht
        exact ⟨x, hx, by simp only [comp_apply, e, horb q hq]⟩
      image_union := ?_
      surgery :=
        { tubes := D.surgery.tubes
          exterior_localDiffeomorph := hiso
          exterior_injective := hinj
          solid_localDiffeomorph := fun i q => by
            refine ((D.surgery.solid_localDiffeomorph i q).comp (K := 𝓡 4) (P := M) (g := G)
              (hg := H.isLocalDiffeomorphAt_lowTransfer
                (H.flow_mem_sublevelOrbits (H.solid_mem D i q.2) q.1))).congr_of_eventuallyEq
              (.of_forall fun w => hflow i w.2 w.1)
          solid_periodic := fun i t z => by simp only [comp_apply, D.surgery.solid_periodic]
          gluing := fun i t u r hr => by
            obtain ⟨c, hc⟩ := D.surgery.gluing i t u r hr
            refine ⟨c, ?_⟩
            simp only [comp_apply, hc]
            exact (horb _ (notMem_sphereImage_tube D.surgery.tubes (mul_ne_zero
              (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _))) c).symm
          core_eq_imp := fun i j t u c e => by
            simp only [comp_apply, hflow] at e
            exact D.surgery.core_eq_imp i j t u c (H.injOn_lowTransfer
              (H.flow_mem_sublevelOrbits (D.core_mem i t) c) (D.core_mem j u) e)
          core_notMem := fun i t c ⟨q, hq, e⟩ => by
            simp only [comp_apply, hflow] at e
            exact D.surgery.core_notMem i t c ⟨q, hq, H.injOn_lowTransfer (hκ q hq)
              (H.flow_mem_sublevelOrbits (D.core_mem i t) c) e⟩ }
      core_mem := fun i t => H.lowTransfer_mem (D.core_mem i t) }
  rw [← H.image_sublevelOrbits, ← D.image_union, image_union, image_comp]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, t, ht, rfl⟩
    exact ⟨_, ⟨q, hq, t, ht, rfl⟩, (horb q hq t).symm⟩
  · rintro _ ⟨_, ⟨q, hq, t, ht, rfl⟩, rfl⟩
    exact ⟨q, hq, t, ht, horb q hq t⟩

/-- The orbits of the surgery are carried along. -/
theorem image_surgeryOrbits :
    surgeryOrbits φ' U.toLink (lowTransfer f φ φ' a ∘ κ)
        (fun i => lowTransfer f φ φ' a ∘ s i) =
      lowTransfer f φ φ' a '' surgeryOrbits φ U.toLink κ s := by
  have hA : ∀ y ∈ κ '' U.toLink.sphereImageᶜ ∪ ⋃ i, range (fun t => s i (t, 0)),
      y ∈ sublevelOrbits f φ a := by
    rintro y (⟨p, hp, rfl⟩ | hy)
    · exact D.image_union.subset (.inr ⟨p, hp, 0, le_rfl, H.flow_left.map_zero _⟩)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact D.core_mem i t
  have hset : (lowTransfer f φ φ' a ∘ κ) '' U.toLink.sphereImageᶜ ∪
      ⋃ i, range (fun t => (lowTransfer f φ φ' a ∘ s i) (t, 0)) =
      lowTransfer f φ φ' a ''
        (κ '' U.toLink.sphereImageᶜ ∪ ⋃ i, range fun t => s i (t, 0)) := by
    simp only [image_union, image_iUnion, ← range_comp, comp_def, image_image]
  simp only [surgeryOrbits, orbitSet, hset]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, t, rfl⟩
    exact ⟨_, ⟨y, hy, t, rfl⟩, H.lowTransfer_flow (hA y hy) t⟩
  · rintro ⟨_, ⟨y, hy, t, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ hy, t, (H.lowTransfer_flow (hA y hy) t).symm⟩

end IsFlowPairBelow

end Canon
