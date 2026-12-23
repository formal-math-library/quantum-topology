/-
Triples glued along balls with straight ribbons have pictures that fit together.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Lemmas.Links5.Proofs.SphereSum.Gluing
import Canon.Lemmas.Links5.Proofs.SphereSum.Normals

/-!
# Triples glued along balls with straight ribbons

A triple is glued from one or two others along two balls. When the ribbons in the balls are straight
and framed in one plane, the graphs have pictures with normals that fit together, so that the
picture of the whole consists of the pictures of the pieces outside the balls.

## Main definitions

* `Links5.SphereSum.IsStraightGluing X Y e k ψ t p`: the triple `X` is glued from the triples `Y i`
  along two balls with straight ribbons.

## Main results

* `Links5.SphereSum.IsStraightGluing.exists_graphs`: **pictures with normals that fit together**.
-/

open FurtherTheory.Disorientation (norm_inversion)
open Set Function Metric EuclideanGeometry RibbonSkein.OtherBridge
open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame ColouredTriple
  UnrolledWeightModule)
open Canon.Skein (RibbonPoint RibbonPicture)
open RibbonGraphB (InManifold)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map that is injective on an open set and a local diffeomorphism at a point `x` of it has a
smooth inverse near `f x`. -/
private theorem contMDiffAt_invFunOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [Nonempty N] {n : WithTop ℕ∞} {f : N → X} {V : Set N}
    (hV : IsOpen V) (hinj : InjOn f V) {x : N} (hx : x ∈ V)
    (hf : IsLocalDiffeomorphAt J I n f x) : ContMDiffAt I J n (Function.invFunOn f V) (f x) := by
  have hc : ContinuousAt hf.localInverse (f x) := hf.localInverse_contMDiffAt.continuousAt
  have hx' : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.preimage_mem_nhds (by rw [hx']; exact hV.mem_nhds hx)] with y hy1 hy2
  have h2 : f (hf.localInverse y) = y := hf.localInverse_right_inv hy1
  calc Function.invFunOn f V y = Function.invFunOn f V (f (hf.localInverse y)) := by rw [h2]
    _ = hf.localInverse y := hinj.leftInvOn_invFunOn hy2

variable {r : ℕ} [r.AtLeastTwo] {ι : Type} {X : ColouredTriple r} {Y : ι → ColouredTriple r}
  {e : ∀ i, (Y i).manifold.carrier → X.manifold.carrier} {k : Bool → ι}
  {ψ : ∀ b, E3 → (Y (k b)).manifold.carrier} {n : ℕ} {t : Fin n → UnrolledWeightModule r × Bool}
  {p : Fin n ↪ sphere (0 : E3) 1}

/-- The graph of a triple. -/
abbrev graphOfTriple (X : ColouredTriple r) : ClosedEmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier :=
  ⟨X.graph, X.isClosed⟩

/-- The orientation of a triple. -/
abbrev orientationOf (X : ColouredTriple r) : Manifold.Orientation (𝓡 3) X.manifold.carrier :=
  .ofOther X.manifold.orientation

/-- The vector that points to the viewer. -/
def viewVec : E3 := EuclideanSpace.single 2 1

/-- The differential of a map of three-manifolds. -/
def dmap {M M' : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [TopologicalSpace M']
    [ChartedSpace E3 M'] (f : M → M') (x : M) : E3 →L[ℝ] E3 :=
  mfderiv (𝓡 3) (𝓡 3) f x

section dmap

variable {M M' M'' : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [TopologicalSpace M']
  [ChartedSpace E3 M'] [TopologicalSpace M''] [ChartedSpace E3 M'']

theorem dmap_comp {f : M → M'} {g : M' → M''} {x : M}
    (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g (f x)) (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x)
    (w : E3) : dmap (g ∘ f) x w = dmap g (f x) (dmap f x w) :=
  DFunLike.congr_fun (mfderiv_comp x hg hf) w

theorem dmap_congr {f g : M → M'} {x : M} (h : f =ᶠ[𝓝 x] g) : dmap f x = dmap g x :=
  h.mfderiv_eq

/-- Maps that preserve orientations carry positive frames to positive frames. -/
theorem isPositiveFrame_dmap [IsManifold (𝓡 3) 1 M] [IsManifold (𝓡 3) 1 M']
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'} {f : M → M'} {x : M}
    (hf : o.PreservesAt o' f x) {u v w : E3}
    (h : IsPositiveFrame (o.toFun x) (frame3 (x := x) u v w)) :
    IsPositiveFrame (o'.toFun (f x))
      (frame3 (x := f x) (dmap f x u) (dmap f x v) (dmap f x w)) := by
  obtain ⟨he, hiff⟩ := (Manifold.Orientation.preservesAt_iff_other o o' f x).1 hf
  have hframe : frame3 (x := f x) (dmap f x u) (dmap f x v) (dmap f x w) =
      Canon.frameMap (Canon.differential (𝓡 3) (𝓡 3) f x).toLinearMap he
        (frame3 (x := x) u v w) := by
    funext i
    simp only [frame3, Canon.frameMap]
    rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast he i) =
      Fin.cast finrank_euclideanSpace_fin i from rfl]
    generalize Fin.cast finrank_euclideanSpace_fin i = k
    fin_cases k <;> rfl
  rw [hframe]
  exact (hiff _).1 h

/-- The ribbon point moved by a map. -/
abbrev pushRibbon {V : Type*} (f : M → M') (d : RibbonPoint V (𝓡 3) M) : RibbonPoint V (𝓡 3) M' :=
  (tangentMap (𝓡 3) (𝓡 3) f d.framed, tangentMap (𝓡 3) (𝓡 3) f d.direction, d.colour)

/-- The direction of a ribbon moved by a map. -/
theorem directionVec_pushRibbon [IsManifold (𝓡 3) ∞ M] {V : Type*}
    {Coupon : List (Canon.TangleEnd V) → List (Canon.TangleEnd V) → Type*} {f : M → M'}
    {T : Canon.EmbeddedRibbonGraph V Coupon (𝓡 3) M} {d : RibbonPoint V (𝓡 3) M}
    (hd : d ∈ (RibbonPicture.ofGraph T).ribbons) :
    (pushRibbon f d).direction.2 = dmap f d.framed.proj d.direction.2 := by
  obtain ⟨a, s, hs, c, hc, rfl⟩ := hd
  rfl

end dmap

/-- The vector that points to the viewer, at a point of the plane of the diagrams, moved by the
inversion. -/
theorem dmap_inversion_viewVec {v : E3} (hv : v ≠ 0) (h : v 2 = 0) :
    dmap (inversion (0 : E3) 1) v viewVec = (‖v‖ ^ 2)⁻¹ • viewVec := by
  have h1 : dmap (inversion (0 : E3) 1) v = fderiv ℝ (inversion (0 : E3) 1) v := mfderiv_eq_fderiv
  have h2 : viewVec ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [viewVec, EuclideanSpace.inner_single_right, h]
  have h3 : (ℝ ∙ v)ᗮ.reflection viewVec = viewVec :=
    Submodule.reflection_mem_subspace_eq_self h2
  rw [h1, (hasFDerivAt_inversion hv).fderiv]
  simp [h3]

theorem inversion_smul_sphere (p : sphere (0 : E3) 1) {l : ℝ} (hl : 0 < l) :
    inversion (0 : E3) 1 (l • (p : E3)) = l⁻¹ • (p : E3) := by
  simp only [inversion, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hl,
    norm_eq_of_mem_sphere, mul_one, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul]
  congr 1
  field_simp

/-- The inversion carries the collar to itself. -/
theorem norm_inversion_mem {v : E3} (h1 : 1 / 2 < ‖v‖) (h2 : ‖v‖ < 2) :
    1 / 2 < ‖inversion (0 : E3) 1 v‖ ∧ ‖inversion (0 : E3) 1 v‖ < 2 := by
  have h0 : 0 < ‖v‖ := by linarith
  rw [norm_inversion, one_div, inv_lt_inv₀ two_pos h0, inv_lt_comm₀ h0 two_pos, ← one_div]
  exact ⟨h2, h1⟩

variable (k ψ) in
/-- The points of the piece `i` in the two balls at a distance in `S` from the centres. -/
def inBalls (S : Set ℝ) (i : ι) : Set (Y i).manifold.carrier :=
  {q | ∃ b v, ‖v‖ ∈ S ∧ (⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨k b, ψ b v⟩}

variable (X Y e k ψ t p) in
/-- The triple `X` is glued from the triples `Y i` along two balls `ψ b`, one of the piece `k false`
and one of the piece `k true`, whose collars are glued by the inversion. In the balls the ribbons
of the graphs run along the rays through the places `p j`, framed in the plane; `t j` is the colour
of the ribbon with the sign `+` if it runs outwards in the first ball. -/
structure IsStraightGluing : Prop where
  surjective : Surjective k
  isLocalDiffeomorph : ∀ b, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ψ b)
  eq_of_eq : ∀ {b b' v v'}, ‖v‖ ≤ 2 → ‖v'‖ ≤ 2 →
    (⟨k b, ψ b v⟩ : Σ i, (Y i).manifold.carrier) = ⟨k b', ψ b' v'⟩ → b = b' ∧ v = v'
  isExteriorMap : ∀ i, X.IsExteriorMap (Y i) (inBalls k ψ (Iic (1 / 2)) i) (e i)
  cover : ⋃ i, e i '' (inBalls k ψ (Iic (1 / 2)) i)ᶜ = univ
  turn : ∀ b v, 1 / 2 < ‖v‖ → ‖v‖ < 2 → e (k b) (ψ b v) = e (k !b) (ψ (!b) (inversion 0 1 v))
  eq_or : ∀ i, ∀ q ∉ inBalls k ψ (Iic (1 / 2)) i, ∀ i', ∀ q' ∉ inBalls k ψ (Iic (1 / 2)) i',
    e i q = e i' q' → (⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨i', q'⟩ ∨
      ∃ b v, 1 / 2 < ‖v‖ ∧ ‖v‖ < 2 ∧
        (⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨k b, ψ b v⟩ ∧
        (⟨i', q'⟩ : Σ i, (Y i).manifold.carrier) = ⟨k !b, ψ (!b) (inversion 0 1 v)⟩
  coupon : ∀ i c, (∀ q ∈ Icc (0 : ℝ × ℝ) 1, (Y i).graph.coupon c q ∈ inBalls k ψ (Iic (1 / 2)) i) ∨
    ∀ q ∈ Icc (0 : ℝ × ℝ) 1, (Y i).graph.coupon c q ∉ inBalls k ψ (Iio 2) i
  star : ∀ b v, ‖v‖ < 2 → ψ b v ∈ (Y (k b)).graph.image → ∀ s ∈ Icc (0 : ℝ) 1,
    ψ b (s • v) ∈ (Y (k b)).graph.image
  straight : ∀ b, ∀ d ∈ (RibbonPicture.ofGraph (Y (k b)).graph).ribbons, ∀ v, ‖v‖ < 2 →
    d.framed.proj = ψ b v →
      IsPositiveFrame ((orientationOf (Y (k b))).toFun (ψ b v))
        (frame3 (x := ψ b v) (directionVec d) (bandVec d) (dmap (ψ b) v viewVec)) ∧
      (v ≠ 0 → ∃ j, ∃ l > (0 : ℝ), v = l • (p j : E3) ∧ d.colour = (t j).1 ∧
        ∃ c > (0 : ℝ), directionVec d =
          dmap (ψ b) v ((if xor b (t j).2 then c else -c) • (p j : E3)))
  plane : ∀ j, (p j : E3) 2 = 0
  covered : ∀ b j (l : ℝ), 1 / 2 < l → l < 2 →
    ψ b (l • (p j : E3)) ∈ strandSet (graphOfTriple (Y (k b)))

/-- A positive smooth function on space which is the norm from the distance `2 / 3` on. -/
theorem exists_smoothNorm : ∃ g : E3 → ℝ, ContDiff ℝ ∞ g ∧ (∀ v, 0 < g v) ∧
    ∀ v, 2 / 3 ≤ ‖v‖ → g v = ‖v‖ := by
  let χ : ContDiffBump (0 : E3) := ⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩
  refine ⟨fun v => χ v + (1 - χ v) * ‖v‖, ?_, fun v => ?_, fun v hv => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · have h : (fun v => χ v + (1 - χ v) * ‖v‖) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
        filter_upwards [χ.eventuallyEq_one] with v hv
        simp [hv]
      exact contDiffAt_const.congr_of_eventuallyEq h
    · exact χ.contDiffAt.add ((contDiffAt_const.sub χ.contDiffAt).mul (contDiffAt_norm ℝ hv))
  · have h0 := χ.nonneg (x := v)
    have h1 := χ.le_one (x := v)
    rcases eq_or_ne v 0 with rfl | hv
    · simp [χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)]
    · have h2 := norm_pos_iff.2 hv
      rcases h0.eq_or_lt with h | h
      · simp [← h, hv]
      · nlinarith
  · simp [χ.zero_of_le_dist (x := v) (by simpa using hv)]

namespace IsStraightGluing

variable (h : IsStraightGluing X Y e k ψ t p)
include h

theorem nonempty (i : ι) : Nonempty (Y i).manifold.carrier := by
  obtain ⟨b, rfl⟩ := h.surjective i
  exact ⟨ψ b 0⟩

/-- Off the smaller balls the maps of the pieces are positive local diffeomorphisms. -/
theorem exterior {i : ι} {q : (Y i).manifold.carrier} (hq : q ∉ inBalls k ψ (Iic (1 / 2)) i) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e i) q ∧
      (orientationOf (Y i)).PreservesAt (orientationOf X) (e i) q := by
  refine ⟨(h.isExteriorMap i).isLocalDiffeomorphAt q hq, ?_⟩
  exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ((h.isExteriorMap i).positive q hq)

theorem isClosed_inBalls {c : ℝ} (i : ι) : IsClosed (inBalls k ψ (Iic c) i) := by
  have hb : ∀ b, IsClosed {q : (Y i).manifold.carrier | ∃ v, ‖v‖ ≤ c ∧
      (⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨k b, ψ b v⟩} := fun b => by
    by_cases hi : k b = i
    · subst hi
      have : {q : (Y (k b)).manifold.carrier | ∃ v, ‖v‖ ≤ c ∧
          (⟨k b, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨k b, ψ b v⟩} = ψ b '' closedBall 0 c := by
        ext q
        simp [eq_comm]
      rw [this]
      exact ((isCompact_closedBall _ _).image
        (h.isLocalDiffeomorph b).contMDiff.continuous).isClosed
    · convert isClosed_empty
      refine eq_empty_of_forall_notMem fun q ⟨v, _, hq⟩ => hi (congrArg Sigma.fst hq).symm
  have : inBalls k ψ (Iic c) i = ⋃ b, {q : (Y i).manifold.carrier | ∃ v, ‖v‖ ≤ c ∧
      (⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨k b, ψ b v⟩} := by
    ext q
    simp [inBalls]
  rw [this]
  exact isClosed_iUnion_of_finite hb

/-- The points of a ball that lie at a distance in `S` from a centre. -/
theorem apply_mem_inBalls_iff {S : Set ℝ} (hS : S ⊆ Iic 2) {b : Bool} {v : E3} (hv : ‖v‖ ≤ 2) :
    ψ b v ∈ inBalls k ψ S (k b) ↔ ‖v‖ ∈ S := by
  constructor
  · rintro ⟨b', v', hv', hq⟩
    obtain ⟨rfl, rfl⟩ := h.eq_of_eq hv (hS hv') hq
    exact hv'
  · exact fun hv => ⟨b, v, hv, rfl⟩

/-- **Normals which in the two balls point to the viewer.** -/
theorem exists_normals {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : ∀ v, 0 < g v) (i : ι) :
    ∃ N : (Y i).manifold.carrier → E3,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 3) (Y i).manifold.carrier)) ∧
      (∀ x, IsNormalAt (orientationOf (Y i)) (graphOfTriple (Y i)) x (N x)) ∧
      ∀ b v, ‖v‖ ≤ 3 / 2 → ∀ q, (⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨k b, ψ b v⟩ →
        N q = dmap (ψ b) v (g v • viewVec) := by
  have := h.nonempty i
  obtain ⟨φ, hφ⟩ := exists_isUprightIn (orientationOf (Y i)) (graphOfTriple (Y i))
  have hloc : ∀ x₀ ∈ inBalls k ψ (Iic (3 / 2)) i, ∃ W ∈ 𝓝 x₀, ∃ N : (Y i).manifold.carrier → E3,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 3) (Y i).manifold.carrier)) W ∧
      ∀ q ∈ W, IsNormalAt (orientationOf (Y i)) (graphOfTriple (Y i)) q (N q) ∧
        N q ∈ {w | ∀ b v, ‖v‖ ≤ 3 / 2 →
          (⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨k b, ψ b v⟩ →
            w = dmap (ψ b) v (g v • viewVec)} := by
    rintro x₀ ⟨b, v₀, hv₀, hx₀⟩
    cases hx₀
    have hv₀ := mem_Iic.1 hv₀
    have hinj : InjOn (ψ b) (ball 0 2) := fun v hv v' hv' hvv =>
      (h.eq_of_eq (mem_ball_zero_iff.1 hv).le (mem_ball_zero_iff.1 hv').le
        (congrArg (Sigma.mk (k b)) hvv)).2
    have hinv : ∀ v ∈ ball (0 : E3) 2, invFunOn (ψ b) (ball 0 2) (ψ b v) = v := fun v hv =>
      hinj.leftInvOn_invFunOn hv
    refine ⟨ψ b '' ball 0 2, (h.isLocalDiffeomorph b).isOpenMap _ isOpen_ball |>.mem_nhds
      ⟨v₀, mem_ball_zero_iff.2 (by linarith), rfl⟩, fun q => dmap (ψ b)
        (invFunOn (ψ b) (ball 0 2) q) (g (invFunOn (ψ b) (ball 0 2) q) • viewVec), ?_, ?_⟩
    · refine contMDiffOn_push (isOpen_ball (x := (0 : E3)) (ε := 2))
        (h.isLocalDiffeomorph b).contMDiff.contMDiffOn ?_ ?_ ?_ (N := fun v => g v • viewVec) ?_
      · rintro _ ⟨v, hv, rfl⟩
        exact (contMDiffAt_invFunOn isOpen_ball hinj hv
          (h.isLocalDiffeomorph b v)).contMDiffWithinAt
      · rintro _ ⟨v, hv, rfl⟩
        rwa [hinv v hv]
      · rintro _ ⟨v, hv, rfl⟩
        rw [hinv v hv]
      · exact (contMDiff_vectorSpace_iff_contDiff.2 (hg.smul contDiff_const)).contMDiffOn
    · rintro _ ⟨v, hv, rfl⟩
      beta_reduce
      rw [hinv v hv]
      refine ⟨?_, fun b' v' hv' hq => ?_⟩
      · have h1 : IsNormalAt (orientationOf (Y (k b))) (graphOfTriple (Y (k b))) (ψ b v)
            (dmap (ψ b) v viewVec) := fun d hd hdv =>
          (h.straight b d hd v (mem_ball_zero_iff.1 hv) hdv).1
        have h2 := h1.smul hφ (hg0 v)
        rwa [← map_smul] at h2
      · obtain ⟨rfl, rfl⟩ := h.eq_of_eq (mem_ball_zero_iff.1 hv).le (by linarith) hq
        rfl
  have hconv : ∀ q : (Y i).manifold.carrier, Convex ℝ {w : E3 | ∀ b v, ‖v‖ ≤ 3 / 2 →
      (⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨k b, ψ b v⟩ →
        w = dmap (ψ b) v (g v • viewVec)} :=
    fun q w hw w' hw' a a' _ _ ha b v hv hq => by
      rw [hw b v hv hq, hw' b v hv hq]
      exact (add_smul a a' _).symm.trans (ha ▸ one_smul ℝ _)
  obtain ⟨N, hN, hpos, hK⟩ := exists_isNormalAt hφ (h.isClosed_inBalls i) hconv hloc
  exact ⟨N, hN, hpos, fun b v hv q hq => hK q ⟨b, v, hv, hq⟩ b v hv hq⟩

/-- The strands in the collars. -/
theorem mem_strandSet_iff_of_mem {b : Bool} {v : E3} (h1 : 1 / 2 < ‖v‖) (h2 : ‖v‖ < 2) :
    ψ b v ∈ strandSet (graphOfTriple (Y (k b))) ↔ ∃ j, ∃ l > (0 : ℝ), v = l • (p j : E3) := by
  constructor
  · intro hm
    obtain ⟨d, hd, hdv⟩ := mem_strandSet_iff.1 hm
    obtain ⟨j, l, hl, hv, -⟩ := (h.straight b d hd v h2 hdv).2 (norm_pos_iff.1 (by linarith))
    exact ⟨j, l, hl, hv⟩
  · rintro ⟨j, l, hl, rfl⟩
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hl.le] at h1 h2
    exact h.covered b j l h1 h2

/-- The strands in the two collars correspond. -/
theorem mem_strandSet_twin {b : Bool} {v : E3} (h1 : 1 / 2 < ‖v‖) (h2 : ‖v‖ < 2)
    (hm : ψ b v ∈ strandSet (graphOfTriple (Y (k b)))) :
    ψ (!b) (inversion 0 1 v) ∈ strandSet (graphOfTriple (Y (k !b))) := by
  obtain ⟨j, l, hl, rfl⟩ := (h.mem_strandSet_iff_of_mem h1 h2).1 hm
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hl.le] at h1 h2
  rw [inversion_smul_sphere _ hl]
  refine h.covered _ j _ ?_ ?_
  · rw [one_div, inv_lt_inv₀ two_pos hl]
    exact h2
  · rw [inv_lt_comm₀ hl two_pos, ← one_div]
    exact h1

/-- Off the balls a ribbon of a piece goes to a ribbon of the glued triple. -/
theorem pushRibbon_mem {i : ι}
    {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) (Y i).manifold.carrier}
    (hd : d ∈ (RibbonPicture.ofGraph (Y i).graph).ribbons)
    (hq : d.framed.proj ∉ inBalls k ψ (Iic (1 / 2)) i) :
    pushRibbon (e i) d ∈ (RibbonPicture.ofGraph X.graph).ribbons :=
  ((congrArg RibbonPicture.ribbons (h.isExteriorMap i).picture).subset
    (mem_image_of_mem _ ⟨hd, hq⟩)).1

/-- The ribbons of the glued triple come from the pieces. -/
theorem exists_ribbon {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) X.manifold.carrier}
    (hd : d ∈ (RibbonPicture.ofGraph X.graph).ribbons) :
    ∃ i, ∃ d' ∈ (RibbonPicture.ofGraph (Y i).graph).ribbons,
      d'.framed.proj ∉ inBalls k ψ (Iic (1 / 2)) i ∧ pushRibbon (e i) d' = d := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h.cover.symm ▸ mem_univ d.framed.proj)
  obtain ⟨d', ⟨hd', hB⟩, rfl⟩ :=
    (congrArg RibbonPicture.ribbons (h.isExteriorMap i).picture).superset ⟨hd, hi⟩
  exact ⟨i, d', hd', hB, rfl⟩

/-- Off the balls, the strands of the glued triple are the images of the strands. -/
theorem apply_mem_strandSet_iff {i : ι} {q : (Y i).manifold.carrier}
    (hq : q ∉ inBalls k ψ (Iic (1 / 2)) i) :
    e i q ∈ strandSet (graphOfTriple X) ↔ q ∈ strandSet (graphOfTriple (Y i)) := by
  constructor
  · intro hm
    obtain ⟨d, hd, hdq⟩ := mem_strandSet_iff.1 hm
    obtain ⟨i', d', hd', hB, rfl⟩ := h.exists_ribbon hd
    have hq' : d'.framed.proj ∈ strandSet (graphOfTriple (Y i')) :=
      mem_strandSet_iff.2 ⟨d', hd', rfl⟩
    have he : e i' d'.framed.proj = e i q := hdq
    generalize d'.framed.proj = q' at hB hq' he
    rcases h.eq_or i q hq i' q' hB he.symm with hs | ⟨b, v, h1, h2, hs, hs'⟩
    · cases hs
      exact hq'
    · cases hs
      cases hs'
      obtain ⟨h1', h2'⟩ := norm_inversion_mem h1 h2
      have := h.mem_strandSet_twin h1' h2' hq'
      rw [inversion_inversion _ one_ne_zero] at this
      cases b <;> exact this
  · intro hm
    obtain ⟨d, hd, rfl⟩ := mem_strandSet_iff.1 hm
    exact mem_strandSet_iff.2 ⟨_, h.pushRibbon_mem hd hq, rfl⟩

/-- A ribbon of the glued triple over a strand off the balls is the image of a ribbon there. -/
theorem exists_pushRibbon_eq {i : ι} {q : (Y i).manifold.carrier}
    (hq : q ∈ strandSet (graphOfTriple (Y i))) (hB : q ∉ inBalls k ψ (Iic (1 / 2)) i)
    {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) X.manifold.carrier}
    (hd : d ∈ (RibbonPicture.ofGraph X.graph).ribbons) (hdq : d.framed.proj = e i q) :
    ∃ d' ∈ (RibbonPicture.ofGraph (Y i).graph).ribbons, d'.framed.proj = q ∧
      pushRibbon (e i) d' = d := by
  obtain ⟨a, s, hs, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨c, hc, rfl⟩ := Canon.Skein.RibbonPicture.exists_smul_of_proj_eq X.graph hd
    (h.pushRibbon_mem ⟨a, s, hs, 1, one_pos, rfl⟩ hB) hdq
  refine ⟨_, ⟨a, s, hs, c, hc, rfl⟩, rfl, Prod.ext rfl (Prod.ext ?_ rfl)⟩
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show dmap (e i) ((Y i).graph.curve a s) (c • (Y i).graph.velocity a s) =
    c • dmap (e i) ((Y i).graph.curve a s) ((1 : ℝ) • (Y i).graph.velocity a s)
  rw [one_smul, map_smul]

/-- The vectors that point to the viewer in the two collars correspond. -/
theorem dmap_viewVec {b : Bool} {v : E3} (h1 : 1 / 2 < ‖v‖) (h2 : ‖v‖ < 2) (h0 : v 2 = 0) :
    dmap (e (k b)) (ψ b v) (dmap (ψ b) v (‖v‖ • viewVec)) =
      dmap (e (k !b)) (ψ (!b) (inversion 0 1 v))
        (dmap (ψ (!b)) (inversion 0 1 v) (‖inversion 0 1 v‖ • viewVec)) := by
  have hv : 0 < ‖v‖ := by linarith
  obtain ⟨h1', h2'⟩ := norm_inversion_mem h1 h2
  have hd : ∀ b, MDifferentiable (𝓡 3) (𝓡 3) (ψ b) := fun b =>
    (h.isLocalDiffeomorph b).contMDiff.mdifferentiable (by simp)
  have he : ∀ b w, 1 / 2 < ‖w‖ → ‖w‖ < 2 →
      MDifferentiableAt (𝓡 3) (𝓡 3) (e (k b)) (ψ b w) := fun b w hw hw' =>
    (h.exterior fun hm => hw.not_ge ((h.apply_mem_inBalls_iff (Iic_subset_Iic.2 (by norm_num))
      hw'.le).1 hm)).1.mdifferentiableAt (by simp)
  have hev : e (k b) ∘ ψ b =ᶠ[𝓝 v] (e (k !b) ∘ ψ (!b)) ∘ inversion 0 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1,
      (isOpen_lt continuous_norm continuous_const).mem_nhds h2] with w hw hw'
    exact h.turn b w hw hw'
  rw [← dmap_comp (he b v h1 h2) (hd b v), dmap_congr hev,
    dmap_comp ((he _ _ h1' h2').comp _ (hd _ _))
      (Manifold.mdifferentiableAt_inversion (norm_pos_iff.1 hv)),
    dmap_comp (he _ _ h1' h2') (hd _ _), map_smul, dmap_inversion_viewVec (norm_pos_iff.1 hv) h0,
    smul_smul, norm_inversion]
  congr 3
  field_simp

/-- A point off the smaller balls, or the point glued to it, is off the unit balls. -/
theorem exists_notMem_inBalls {i : ι} {q : (Y i).manifold.carrier}
    (hB : q ∉ inBalls k ψ (Iic (1 / 2)) i) :
    q ∉ inBalls k ψ (Iio 1) i ∨ ∃ b v, 1 / 2 < ‖v‖ ∧ ‖v‖ < 1 ∧
      (⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨k b, ψ b v⟩ ∧
      ψ (!b) (inversion 0 1 v) ∉ inBalls k ψ (Iio 1) (k !b) := by
  refine or_iff_not_imp_left.2 fun hc => ?_
  obtain ⟨b, v, hv, hqv⟩ := not_not.1 hc
  have hv := mem_Iio.1 hv
  cases hqv
  have h1 : 1 / 2 < ‖v‖ := not_le.1 fun hle =>
    hB ((h.apply_mem_inBalls_iff (Iic_subset_Iic.2 (by norm_num)) (by linarith)).2 hle)
  refine ⟨b, v, h1, hv, rfl, fun hm => ?_⟩
  have h2 := mem_Iio.1 ((h.apply_mem_inBalls_iff (Iio_subset_Iic (by norm_num))
    (norm_inversion_mem h1 (by linarith)).2.le).1 hm)
  rw [norm_inversion] at h2
  exact absurd ((one_lt_inv₀ (by linarith)).2 hv) h2.not_gt

/-- The strands of the glued triple are covered by those outside the balls. -/
theorem exists_apply_eq {x : X.manifold.carrier} (hx : x ∈ strandSet (graphOfTriple X)) :
    ∃ i, ∃ q ∈ strandSet (graphOfTriple (Y i)), q ∉ inBalls k ψ (Iio 1) i ∧ e i q = x := by
  obtain ⟨d, hd, rfl⟩ := mem_strandSet_iff.1 hx
  obtain ⟨i, d', hd', hB, rfl⟩ := h.exists_ribbon hd
  have hq : d'.framed.proj ∈ strandSet (graphOfTriple (Y i)) := mem_strandSet_iff.2 ⟨d', hd', rfl⟩
  change ∃ i', ∃ q ∈ strandSet (graphOfTriple (Y i')), q ∉ inBalls k ψ (Iio 1) i' ∧
    e i' q = e i d'.framed.proj
  generalize d'.framed.proj = q at hB hq
  rcases h.exists_notMem_inBalls hB with hc | ⟨b, v, h1, h2, hqv, hc⟩
  · exact ⟨i, q, hq, hc, rfl⟩
  · cases hqv
    exact ⟨_, _, h.mem_strandSet_twin h1 (by linarith) hq, hc, (h.turn b v h1 (by linarith)).symm⟩

/-- **Graphs with normals that fit together.** -/
theorem exists_graphs : ∃ (N : ∀ i, (Y i).manifold.carrier → E3)
    (T : ∀ i, InManifold (UnrolledWeightModule r) (orientationOf (Y i)))
    (T' : InManifold (UnrolledWeightModule r) (orientationOf X)),
    (∀ i, IsPictureOf (graphOfTriple (Y i)) (T i) ∧
      (T i).strands = normalStrands (graphOfTriple (Y i)) (N i)) ∧
    IsPictureOf (graphOfTriple X) T' ∧
    (∀ b v, ‖v‖ ≤ 3 / 2 → ∃ c > (0 : ℝ), N (k b) (ψ b v) = dmap (ψ b) v (c • viewVec)) ∧
    T'.strands = ⋃ i, Published5.IsSphereSum.move (𝓡 3) (𝓡 3) (e i)
      {z ∈ (T i).strands | z.1 ∉ inBalls k ψ (Iio 1) i} := by
  obtain ⟨g, hg, hg0, hg1⟩ := exists_smoothNorm
  choose N hN hpos hball using h.exists_normals hg hg0
  let D : ∀ i, Set (Y i).manifold.carrier := fun i =>
    strandSet (graphOfTriple (Y i)) ∩ (inBalls k ψ (Iic (2 / 3)) i)ᶜ
  have hX : Nonempty X.manifold.carrier := ⟨e (k true) (ψ true 0)⟩
  obtain ⟨φ, hφ⟩ := exists_isUprightIn (orientationOf X) (graphOfTriple X)
  have hmono : ∀ {S S' : Set ℝ} {i}, S ⊆ S' → inBalls k ψ S i ⊆ inBalls k ψ S' i :=
    fun hS q ⟨b, v, hv, hq⟩ => ⟨b, v, hS hv, hq⟩
  have hDe : ∀ i, ∀ q ∈ D i, q ∉ inBalls k ψ (Iic (1 / 2)) i := fun i q hq hm =>
    hq.2 (hmono (Iic_subset_Iic.2 (by norm_num)) hm)
  have hDc : ∀ i, ∀ q ∈ strandSet (graphOfTriple (Y i)), q ∉ inBalls k ψ (Iio 1) i → q ∈ D i :=
    fun i q hq hc => ⟨hq, fun hm => hc (hmono (Iic_subset_Iio.2 (by norm_num)) hm)⟩
  have hDX : ⋃ i, e i '' D i = strandSet (graphOfTriple X) := by
    refine subset_antisymm (iUnion_subset fun i => ?_) fun x hx => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact (h.apply_mem_strandSet_iff (hDe i q hq)).2 hq.1
    · obtain ⟨i, q, hq, hc, rfl⟩ := h.exists_apply_eq hx
      exact mem_iUnion.2 ⟨i, mem_image_of_mem _ (hDc i q hq hc)⟩
  have hcl : IsClosed (⋃ i, e i '' D i) := by
    rw [hDX]
    exact (isCompact_strandSet hφ).isClosed
  obtain ⟨N', hN', hN'e⟩ := exists_pushed hN (fun i q hq => (h.exterior (hDe i q hq)).1) hcl
    (fun i q hq => by
      filter_upwards [(h.isClosed_inBalls (c := 2 / 3) i).isOpen_compl.mem_nhds hq.2] with q' hq' hm
      rw [hDX] at hm
      exact ⟨(h.apply_mem_strandSet_iff fun hm' =>
        hq' (hmono (Iic_subset_Iic.2 (by norm_num)) hm')).1 hm, hq'⟩)
    (fun i q hq i' q' hq' hqq => by
      rcases h.eq_or i q (hDe i q hq) i' q' (hDe i' q' hq') hqq with hs | ⟨b, v, h1, h2, hs, hs'⟩
      · cases hs
        rfl
      · cases hs
        cases hs'
        obtain ⟨h1', h2'⟩ := norm_inversion_mem h1 h2
        have h3 : 2 / 3 < ‖v‖ := not_le.1 fun hle => hq.2
          ((h.apply_mem_inBalls_iff (Iic_subset_Iic.2 (by norm_num)) h2.le).2 hle)
        have h4 : 2 / 3 < ‖inversion (0 : E3) 1 v‖ := not_le.1 fun hle => hq'.2
          ((h.apply_mem_inBalls_iff (Iic_subset_Iic.2 (by norm_num)) h2'.le).2 hle)
        have h5 : ‖v‖ < 3 / 2 := by
          rw [norm_inversion, lt_inv_comm₀ (by norm_num) (by linarith)] at h4
          linarith
        have h6 : ‖inversion (0 : E3) 1 v‖ < 3 / 2 := by
          rw [norm_inversion, inv_lt_comm₀ (by linarith) (by norm_num)]
          linarith
        have h0 : v 2 = 0 := by
          obtain ⟨j, l, -, rfl⟩ := (h.mem_strandSet_iff_of_mem h1 h2).1 hq.1
          simp [h.plane j]
        show dmap (e (k b)) (ψ b v) (N (k b) (ψ b v)) = dmap (e (k !b)) _ (N (k !b) _)
        rw [hball _ b v h5.le _ rfl, hball _ (!b) _ h6.le _ rfl, hg1 v h3.le, hg1 _ h4.le]
        exact h.dmap_viewVec h1 h2 h0)
  have hpos' : ∀ x, IsNormalAt (orientationOf X) (graphOfTriple X) x (N' x) := fun x d hd hdx => by
    have hx : x ∈ strandSet (graphOfTriple X) := mem_strandSet_iff.2 ⟨d, hd, hdx⟩
    rw [← hDX] at hx
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨d', hd', rfl, rfl⟩ := h.exists_pushRibbon_eq hq.1 (hDe i q hq) hd hdx
    rw [hN'e i _ hq]
    have h1 := isPositiveFrame_dmap (h.exterior (hDe i _ hq)).2 (hpos i _ d' hd' rfl)
    rw [← directionVec_pushRibbon (f := e i) hd'] at h1
    exact h1
  have hex : ∀ i, ∃ T : InManifold (UnrolledWeightModule r) (orientationOf (Y i)),
      IsPictureOf (graphOfTriple (Y i)) T ∧
        T.strands = normalStrands (graphOfTriple (Y i)) (N i) := fun i => by
    have := h.nonempty i
    obtain ⟨φ, hφ⟩ := exists_isUprightIn (orientationOf (Y i)) (graphOfTriple (Y i))
    exact exists_isPictureOf hφ (hN i) (hpos i)
  choose T hT hTs using hex
  obtain ⟨T', hT', hTs'⟩ := exists_isPictureOf hφ hN' hpos'
  refine ⟨N, T, T', fun i => ⟨hT i, hTs i⟩, hT',
    fun b v hv => ⟨g v, hg0 v, hball _ b v hv _ rfl⟩, ?_⟩
  have key : ∀ i, ∀ d ∈ (RibbonPicture.ofGraph (Y i).graph).ribbons, d.framed.proj ∈ D i →
      ∀ b c : ℝ, (⟨(pushRibbon (e i) d).framed.proj, directionVec (pushRibbon (e i) d),
          b • N' (pushRibbon (e i) d).framed.proj + c • directionVec (pushRibbon (e i) d),
          (pushRibbon (e i) d).colour⟩ : Σ x : X.manifold.carrier, TangentSpace (𝓡 3) x ×
            TangentSpace (𝓡 3) x × UnrolledWeightModule r) =
        ⟨e i d.framed.proj, dmap (e i) d.framed.proj (directionVec d),
          dmap (e i) d.framed.proj (b • N i d.framed.proj + c • directionVec d), d.colour⟩ :=
    fun i d hd hD b c => by
      have h1 : directionVec (pushRibbon (e i) d) = dmap (e i) d.framed.proj (directionVec d) :=
        directionVec_pushRibbon hd
      refine RibbonGraphB.sigma_tangent_ext rfl (Prod.ext h1 (Prod.ext ?_ rfl))
      show b • N' (e i d.framed.proj) + c • directionVec (pushRibbon (e i) d) =
        dmap (e i) d.framed.proj (b • N i d.framed.proj + c • directionVec d)
      rw [h1, hN'e i _ hD, map_add, map_smul, map_smul]
      rfl
  rw [hTs']
  refine subset_antisymm ?_ (iUnion_subset fun i => ?_)
  · rintro _ ⟨d, hd, b, hb, c, rfl⟩
    obtain ⟨i, q, hq, hc, hqd⟩ := h.exists_apply_eq (mem_strandSet_iff.2 ⟨d, hd, rfl⟩)
    obtain ⟨d', hd', rfl, rfl⟩ := h.exists_pushRibbon_eq hq (hDe i q (hDc i q hq hc)) hd hqd.symm
    refine mem_iUnion.2 ⟨i, ⟨d'.framed.proj, directionVec d', b • N i d'.framed.proj +
      c • directionVec d', d'.colour⟩, ⟨?_, hc⟩, (key i d' hd' (hDc i _ hq hc) b c).symm⟩
    rw [hTs i]
    exact ⟨d', hd', b, hb, c, rfl⟩
  · rintro _ ⟨z, ⟨hz, hc⟩, rfl⟩
    rw [hTs i] at hz
    obtain ⟨d, hd, b, hb, c, rfl⟩ := hz
    have hD := hDc i _ (mem_strandSet_iff.2 ⟨d, hd, rfl⟩) hc
    exact ⟨_, h.pushRibbon_mem hd (hDe i _ hD), b, hb, c, (key i d hd hD b c).symm⟩

end IsStraightGluing

end Links5.SphereSum
