/-
Tests for smooth handlebodies.
-/
import Canon.Lemmas.Manifold3.CliffordSplitting
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.Manifold3.SmoothHandlebodyOpens
import Canon.Manifold3.SmoothHandlebody
import Canon.Surface.Basic.Witnesses.Genus
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Tests for `Manifold3.smoothHandlebody` and `Manifold3.IsSmoothHandlebody`

The model: compact, connected, the closure of its interior, bounded by the standard surface of
genus `g`; the ball in genus zero, the solid of revolution over an annulus in genus one, with the
holes in the stated places, homeomorphic to the topological model `Manifold3.handlebody g`.  Embedded handlebodies: closed balls, images under diffeomorphisms;
they are homeomorphic to `Manifold3.handlebody g`, a solid torus of the three-sphere is one of
genus one, their boundary surface determines the genus; whole space, spheres, points, cubes and pairs of
disjoint balls and the `C¹` sheared ball are none; a handlebody of genus zero is contractible;
the notion does not depend on the ambient outside an open set around the handlebody.
-/

namespace Manifold3

open Set Metric Filter Topology
open scoped Manifold ContDiff

section Model

/-- The boundary of the model is the standard closed orientable surface of the same genus. -/
theorem smoothHandlebody_frontier_standard (g : ℕ) :
    frontier (smoothHandlebody g) = Surface.standard g :=
  frontier_smoothHandlebody g

/-- The model is compact, path connected and has interior points. -/
theorem smoothHandlebody_compact_connected (g : ℕ) :
    IsCompact (smoothHandlebody g) ∧ IsPathConnected (smoothHandlebody g) ∧
      (interior (smoothHandlebody g)).Nonempty :=
  ⟨isCompact_smoothHandlebody g, isPathConnected_smoothHandlebody g,
    interior_smoothHandlebody_nonempty g⟩

/-- In genus zero the model is the closed unit ball and its boundary the unit sphere. -/
theorem smoothHandlebody_genus_zero :
    smoothHandlebody 0 = closedBall 0 1 ∧ frontier (smoothHandlebody 0) = sphere 0 1 := by
  rw [smoothHandlebody_zero]
  exact ⟨rfl, frontier_closedBall' _ _⟩

/-- In genus one the model is obtained by revolving a section of the half-plane about the axis:
its shadow on the plane is the annulus `1 / 3 ≤ ρ ≤ 1`. -/
theorem smoothHandlebody_genus_one (q : EuclideanSpace ℝ (Fin 3)) :
    (q ∈ smoothHandlebody 1 → 1 / 9 ≤ q 0 ^ 2 + q 1 ^ 2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1) ∧
      (q 2 = 0 → 1 / 9 ≤ q 0 ^ 2 + q 1 ^ 2 → q 0 ^ 2 + q 1 ^ 2 ≤ 1 → q ∈ smoothHandlebody 1) := by
  have e : q ∈ smoothHandlebody 1 ↔
      q 2 ^ 2 ≤ (1 - q 0 ^ 2 - q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - 1 / 9) := by
    simp only [smoothHandlebody, mem_ofPred_eq, Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero,
      Nat.cast_one]
    norm_num
  refine ⟨fun h => ?_, fun h2 h1 h3 => e.2 ?_⟩
  · have h' := (sq_nonneg (q 2)).trans (e.1 h)
    constructor <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  · rw [h2, zero_pow two_ne_zero]
    exact mul_nonneg (by linarith) (by linarith)

/-- In genus two both holes, about `(±1/2, 0, 0)`, are open and the centre is filled. -/
theorem smoothHandlebody_genus_two :
    (!₂[1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ smoothHandlebody 2 ∧
      (!₂[-(1 / 2), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ smoothHandlebody 2 ∧
      (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothHandlebody 2 := by
  simp [smoothHandlebody, Fin.prod_univ_two]
  norm_num

/-- The model agrees with the topological model of a handlebody: a homeomorphism carries it onto
`Manifold3.handlebody g`, boundary surface onto boundary surface. -/
theorem smoothHandlebody_homeomorph_handlebody (g : ℕ) :
    ∃ e : smoothHandlebody g ≃ₜ handlebody g, ∀ x : smoothHandlebody g,
      (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (smoothHandlebody g) ↔
        (e x : ℂ × ℝ) ∈ frontier (handlebody g) :=
  exists_homeomorph_smoothHandlebody_handlebody g

/-- Models of different genera have boundary surfaces that are not homeomorphic. -/
theorem smoothHandlebody_genus_unique {g g' : ℕ}
    (e : frontier (smoothHandlebody g) ≃ₜ frontier (smoothHandlebody g')) : g = g' :=
  Surface.eq_of_homeomorph_standard
    (((Homeomorph.setCongr (smoothHandlebody_frontier_standard g).symm).trans e).trans
      (Homeomorph.setCongr (smoothHandlebody_frontier_standard g')))

end Model

section Embedded

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- The model is an embedded handlebody of its genus in three-space. -/
theorem isSmoothHandlebody_model (g : ℕ) : IsSmoothHandlebody g (smoothHandlebody g) := by
  refine ⟨id, ?_, Function.injective_id.injOn, image_id _⟩
  intro x
  exact (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph x

/-- Every closed ball of positive radius is an embedded handlebody of genus zero. -/
theorem isSmoothHandlebody_closedBall (p : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    IsSmoothHandlebody 0 (closedBall p r) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => p + r • x
      invFun := fun y => r⁻¹ • (y - p)
      left_inv := fun x => by simp [smul_smul, hr.ne']
      right_inv := fun y => by simp [smul_smul, hr.ne']
      contMDiff_toFun := (contDiff_const.add (contDiff_id.const_smul r)).contMDiff
      contMDiff_invFun := ((contDiff_id.sub contDiff_const).const_smul r⁻¹).contMDiff }
  refine ⟨e, fun x => e.isLocalDiffeomorph x, e.injective.injOn, ?_⟩
  rw [smoothHandlebody_zero]
  show (fun x => p + r • x) '' closedBall 0 1 = closedBall p r
  ext y
  refine ⟨?_, fun hy => ⟨r⁻¹ • (y - p), ?_, e.right_inv y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hx)
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      inv_mul_le_iff₀ hr, mul_one, ← dist_eq_norm]
    exact mem_closedBall.1 hy

/-- Diffeomorphisms carry embedded handlebodies to embedded handlebodies of the same genus. -/
theorem isSmoothHandlebody_image {g : ℕ} {H : Set M} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] (ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (h : IsSmoothHandlebody g H) : IsSmoothHandlebody g (ψ '' H) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  refine ⟨ψ ∘ f, fun x => ?_, ψ.injective.comp_injOn hinj, image_comp ψ f _⟩
  obtain ⟨Φ, hx, heq⟩ := hf x
  refine ⟨Φ.trans ψ.toPartialDiffeomorph, ⟨hx, mem_univ _⟩, fun y hy => ?_⟩
  exact congrArg ψ (heq hy.1)

/-- An embedded handlebody is compact and path connected, and its boundary surface is the closed
orientable surface of its genus. -/
theorem isSmoothHandlebody_properties {g : ℕ} {H : Set M}
    (h : IsSmoothHandlebody g H) :
    IsCompact H ∧ IsPathConnected H ∧ Nonempty (↥(frontier H) ≃ₜ Surface.standard g) :=
  ⟨h.isCompact, h.isPathConnected, h.nonempty_homeomorph_frontier⟩

/-- An embedded handlebody of genus zero is a closed three-ball, in particular contractible. -/
theorem isSmoothHandlebody_zero_contractible {H : Set M}
    (h : IsSmoothHandlebody 0 H) : ContractibleSpace H := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  have : CompactSpace (smoothHandlebody 0) :=
    isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody 0)
  have : ContractibleSpace (smoothHandlebody 0) := by
    rw [smoothHandlebody_zero]
    exact (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hc : Continuous fun p : smoothHandlebody 0 => f p :=
    hf.contMDiffOn.continuousOn.domRestrict
  have hi : Function.Injective fun p : smoothHandlebody 0 => f p :=
    fun p p' hpp => Subtype.ext (hinj p.2 p'.2 hpp)
  exact ((Homeomorph.setCongr (image_eq_range f _)).trans
    (hc.isClosedEmbedding hi).toIsEmbedding.toHomeomorph.symm).contractibleSpace

/-- An embedded handlebody has a well-defined genus. -/
theorem isSmoothHandlebody_genus_unique {g g' : ℕ} {H : Set M}
    (h : IsSmoothHandlebody g H) (h' : IsSmoothHandlebody g' H) : g = g' := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_frontier
  obtain ⟨e'⟩ := h'.nonempty_homeomorph_frontier
  exact Surface.eq_of_homeomorph_standard (e.symm.trans e')

/-- An embedded handlebody of genus `g` is homeomorphic to the topological handlebody of genus `g`,
the planar domain with `g` holes times an interval, boundary surface onto boundary surface. -/
theorem isSmoothHandlebody_homeomorph_handlebody {g : ℕ} {H : Set M}
    (h : IsSmoothHandlebody g H) :
    ∃ e : H ≃ₜ handlebody g, ∀ x : H,
      (x : M) ∈ frontier H ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g) :=
  h.exists_homeomorph_handlebody

/-- In the three-sphere both sides of the Clifford torus are handlebodies of genus one and not of
genus zero. -/
theorem isSmoothHandlebody_cliffordSolidTori :
    let p := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2
    let q := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2
    (IsSmoothHandlebody 1 {x | q x ≤ p x} ∧ IsSmoothHandlebody 1 {x | p x ≤ q x}) ∧
      ¬ IsSmoothHandlebody 0 {x | q x ≤ p x} ∧ ¬ IsSmoothHandlebody 0 {x | p x ≤ q x} := by
  intro p q
  have h := isSmoothHeegaardSplitting_clifford
  exact ⟨⟨h.isSmoothHandlebody_fst, h.isSmoothHandlebody_snd⟩,
    fun h0 => one_ne_zero (isSmoothHandlebody_genus_unique h.isSmoothHandlebody_fst h0),
    fun h0 => one_ne_zero (isSmoothHandlebody_genus_unique h.isSmoothHandlebody_snd h0)⟩

/-- A handlebody is one in every open submanifold containing it: only a neighbourhood of the
model matters. -/
theorem isSmoothHandlebody_preimage_opens {g : ℕ} {H : Set M}
    (h : IsSmoothHandlebody g H) (U : TopologicalSpace.Opens M) (hU : H ⊆ U) :
    IsSmoothHandlebody g ((↑) ⁻¹' H : Set U) :=
  h.preimage_opens U hU

end Embedded

section NonExamples

/-- Three-space is not a handlebody: handlebodies are compact. -/
theorem not_isSmoothHandlebody_univ (g : ℕ) :
    ¬ IsSmoothHandlebody g (univ : Set (EuclideanSpace ℝ (Fin 3))) := fun h =>
  noncompact_univ _ h.isCompact

/-- A point, or any set without interior points, is not a handlebody. -/
theorem not_isSmoothHandlebody_of_interior_eq_empty {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] (g : ℕ) {H : Set M} (hH : interior H = ∅) :
    ¬ IsSmoothHandlebody g H := by
  rintro ⟨f, hf, -, rfl⟩
  obtain ⟨q, hq⟩ := interior_smoothHandlebody_nonempty g
  exact notMem_empty _ (hH ▸ IsSmoothHandlebody.image_interior_subset hf ⟨q, hq, rfl⟩)

/-- The unit sphere of three-space is a surface and not a handlebody. -/
theorem not_isSmoothHandlebody_sphere (g : ℕ) :
    ¬ IsSmoothHandlebody g (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  not_isSmoothHandlebody_of_interior_eq_empty g (interior_sphere' _ _)

/-- Two disjoint balls do not form a handlebody: handlebodies are connected. -/
theorem not_isSmoothHandlebody_two_balls (g : ℕ) :
    ¬ IsSmoothHandlebody g
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∪ closedBall (!₂[3, 0, 0]) 1) := by
  intro h
  let a : EuclideanSpace ℝ (Fin 3) := !₂[3, 0, 0]
  have ha : ‖a‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [a]
  have hd : Disjoint (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (closedBall a 1) :=
    closedBall_disjoint_closedBall (by rw [dist_zero_left, ha]; norm_num)
  have hc := h.isPathConnected.isConnected.isPreconnected
  have h0 := isPreconnected_closed_iff.1 hc _ _ (isClosed_closedBall (ε := 1) (x := 0))
    (isClosed_closedBall (ε := 1) (x := a)) subset_rfl
    ⟨0, Or.inl (mem_closedBall_self zero_le_one), mem_closedBall_self zero_le_one⟩
    ⟨a, Or.inr (mem_closedBall_self zero_le_one), mem_closedBall_self zero_le_one⟩
  obtain ⟨x, -, hx1, hx2⟩ := h0
  exact disjoint_left.1 hd hx1 hx2

/-- The cube is a topological ball, but its corners keep it from being a smooth handlebody of genus
zero: handlebodies have smooth boundary. -/
theorem not_isSmoothHandlebody_cube :
    ¬ IsSmoothHandlebody 0 {q : EuclideanSpace ℝ (Fin 3) | ∀ i, |q i| ≤ 1} := by
  rintro ⟨f, hf, -, himg⟩
  rw [smoothHandlebody_zero] at hf himg
  have hc : (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) ∈
      {q : EuclideanSpace ℝ (Fin 3) | ∀ i, |q i| ≤ 1} := fun i => by fin_cases i <;> simp
  rw [← himg] at hc
  obtain ⟨p, hp, hfp⟩ := hc
  obtain ⟨v, hv1, hpv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ inner ℝ p v = 0 := by
    have : ∃ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 ∧ inner ℝ p w = 0 := by
      rcases eq_or_ne (p 0) 0 with h | h
      · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [EuclideanSpace.inner_single_right, h]⟩
      · refine ⟨!₂[-(p 1), p 0, 0], fun e => h ?_, ?_⟩
        · simpa using congrArg (fun x => x 1) e
        · simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
    obtain ⟨w, hw, hpw⟩ := this
    refine ⟨‖w‖⁻¹ • w, ?_, by rw [inner_smul_right, hpw, mul_zero]⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (Real.sqrt (1 + t ^ 2))⁻¹ • (p + t • v)
  have hγ0 : γ 0 = p := by simp [γ]
  have hγmem : ∀ t, γ t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun t => by
    rw [mem_closedBall_zero_iff] at hp ⊢
    have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hb : ‖p + t • v‖ ≤ Real.sqrt (1 + t ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [norm_add_sq_real, norm_smul, hv1, inner_smul_right, hpv]
      have : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
      simp only [Real.norm_eq_abs, mul_zero, mul_one, sq_abs]
      linarith
    simp only [γ, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
    rw [inv_mul_le_iff₀ hs, mul_one]
    exact hb
  have hγd : HasDerivAt γ v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2))⁻¹) 0 0 := by
      have h := (((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)).fun_inv (by simp)
      simpa using h
    have h2 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h := h1.fun_smul h2
    simpa [γ] using h
  obtain ⟨Φ, hxΦ, heq⟩ := hf ⟨p, hp⟩
  have hfd : DifferentiableAt ℝ f p :=
    ((contMDiffAt_iff_contDiffAt.1 (IsLocalDiffeomorphAt.contMDiffAt (hf ⟨p, hp⟩))).differentiableAt (by simp))
  have hzero : fderiv ℝ f p v = 0 := by
    ext i
    have hd : HasDerivAt (fun t => (f (γ t)) i) ((fderiv ℝ f p v) i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (HasFDerivAt.comp_hasDerivAt (l := f) (l' := fderiv ℝ f p) (0 : ℝ) (by rw [hγ0]; exact hfd.hasFDerivAt) hγd)
    refine (IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) hd).trans rfl
    rw [hγ0, hfp]
    have h1 : f (γ t) ∈ {q : EuclideanSpace ℝ (Fin 3) | ∀ i, |q i| ≤ 1} :=
      himg ▸ mem_image_of_mem f (hγmem t)
    refine le_trans (le_abs_self _) ((h1 i).trans_eq ?_)
    fin_cases i <;> simp
  have hinj : Function.Injective (fderiv ℝ f p) := by
    have h := IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hf ⟨p, hp⟩) (by simp)
    rw [← mfderiv_eq_fderiv]
    rw [← h]
    exact (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (hf ⟨p, hp⟩) (by simp)).injective
  have : v = 0 := hinj (by rw [hzero, map_zero])
  simp [this] at hv1

/-- The image of the unit ball under the shear `(x, y, z) ↦ (x, y, z + x |x|)`, a diffeomorphism of
class `C¹`: its boundary is not a surface of class `C²` at the pole, so it is no smooth
handlebody. -/
theorem not_isSmoothHandlebody_shearedBall :
    ¬ IsSmoothHandlebody 0
      {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 + (q 2 - q 0 * |q 0|) ^ 2 ≤ 1} := by
  set H := {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 + (q 2 - q 0 * |q 0|) ^ 2 ≤ 1}
    with hH
  rintro ⟨f, hf, hinj, himg⟩
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  let h : ℝ → ℝ := fun x => x * |x| + Real.sqrt (1 - x ^ 2)
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => x • e 0 + h x • e 2
  let d : ℝ → EuclideanSpace ℝ (Fin 3) := fun y => y • e 1 + Real.sqrt (1 - y ^ 2) • e 2
  -- both curves lie in the boundary of the sheared ball
  have hfr : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → (a = 0 ∨ b = 0) →
      a • e 0 + b • e 1 + (a * |a| + Real.sqrt (1 - a ^ 2 - b ^ 2)) • e 2 ∈ frontier H := by
    intro a b hab _
    set q := a • e 0 + b • e 1 + (a * |a| + Real.sqrt (1 - a ^ 2 - b ^ 2)) • e 2 with hq
    have hs := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 - b ^ 2 by linarith)
    have h0 : q 0 = a ∧ q 1 = b ∧ q 2 = a * |a| + Real.sqrt (1 - a ^ 2 - b ^ 2) := by
      simp [hq, e]
    refine ⟨subset_closure ?_, fun hi => ?_⟩
    · simp only [hH, mem_ofPred_eq, h0.1, h0.2.1, h0.2.2]
      nlinarith
    · have hc : ContinuousAt (fun t : ℝ => q + t • e 2) 0 := by fun_prop
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • e 2 ∈ H :=
        hc.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 hi)
      obtain ⟨t, ht, htH⟩ :=
        ((Filter.eventually_mem_set.2 (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).and
          (hev.filter_mono nhdsWithin_le_nhds)).exists
      simp only [hH, mem_ofPred_eq] at htH
      simp [e, h0] at htH
      nlinarith [Real.sqrt_nonneg (1 - a ^ 2 - b ^ 2), mem_Ioi.1 ht]
  have hpre : ∀ q ∈ frontier H, ∃ p, ‖p‖ = 1 ∧ f p = q := by
    intro q hq
    rw [← himg, IsSmoothHandlebody.frontier_eq hf hinj] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    refine ⟨p, ?_, rfl⟩
    rw [← frontier_smoothHandlebody, smoothHandlebody_zero, frontier_closedBall'] at hp
    simpa using hp
  have hball : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 → p ∈ smoothHandlebody 0 := fun p hp => by
    rw [smoothHandlebody_zero]; simp [hp]
  have hP : c 0 = e 2 := by simp [c, h]
  obtain ⟨p₀, hp₀, hfp₀⟩ := hpre (e 2) (by simpa using hfr 0 0 (by norm_num) (Or.inl rfl))
  -- the preimage on the sphere moves continuously
  obtain ⟨Φ, hΦ, heq⟩ := hf ⟨p₀, hball p₀ hp₀⟩
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => ‖Φ.symm q‖ ^ 2
  have htgt : e 2 ∈ Φ.target := hfp₀ ▸ (heq hΦ).symm ▸ Φ.map_source hΦ
  have hG : ContDiffAt ℝ ∞ G (e 2) := by
    have h1 : ContDiffAt ℝ ∞ (Φ.symm : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (e 2) :=
      contMDiffAt_iff_contDiffAt.1 (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds htgt))
    exact h1.norm_sq ℝ
  have hval : ∀ q ∈ frontier H, q ∉ f '' (smoothHandlebody 0 \ Φ.source) → G q = 1 := by
    intro q hq hnot
    obtain ⟨p, hp, rfl⟩ := hpre q hq
    have hps : p ∈ Φ.source := by
      by_contra hn
      exact hnot ⟨p, ⟨hball p hp, hn⟩, rfl⟩
    simp only [G, heq hps]
    rw [show Φ.symm (Φ p) = p from Φ.left_inv hps, hp, one_pow]
  have hK : IsClosed (f '' (smoothHandlebody 0 \ Φ.source)) :=
    (((isCompact_smoothHandlebody 0).diff Φ.open_source).image_of_continuousOn
      (hf.contMDiffOn.continuousOn.mono sdiff_subset)).isClosed
  have hout : e 2 ∉ f '' (smoothHandlebody 0 \ Φ.source) := by
    rintro ⟨r, ⟨hr, hrs⟩, hrq⟩
    exact hrs (hinj hr (hball p₀ hp₀) (hrq.trans hfp₀.symm) ▸ hΦ)
  have hnear : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)}, Continuous γ → γ 0 = e 2 →
      (∀ᶠ x in 𝓝 0, γ x ∈ frontier H) → ∀ᶠ x in 𝓝 0, G (γ x) = 1 := by
    intro γ hγ h0 hγH
    have h1 : ∀ᶠ x in 𝓝 0, γ x ∉ f '' (smoothHandlebody 0 \ Φ.source) :=
      hγ.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds (h0.symm ▸ hout))
    filter_upwards [hγH, h1] with x hx hx' using hval _ hx hx'
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℝ), x ^ 2 < 1 :=
    (continuous_pow 2).continuousAt.eventually_lt continuousAt_const (by norm_num)
  have hc : Continuous c := by fun_prop
  have hd : Continuous d := by fun_prop
  have hGc : ∀ᶠ x in 𝓝 0, G (c x) = 1 := hnear hc hP (by
    filter_upwards [hsmall] with x hx
    simpa [c, h] using hfr x 0 (by linarith) (Or.inr rfl))
  have hGd : ∀ᶠ x in 𝓝 0, G (d x) = 1 := hnear hd (by simp [d]) (by
    filter_upwards [hsmall] with x hx
    simpa [d] using hfr 0 x (by linarith) (Or.inl rfl))
  -- derivatives of the two curves
  have hsqrt : ∀ x : ℝ, x ^ 2 < 1 →
      HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    convert (((hasDerivAt_pow 2 x).const_sub 1).sqrt (by linarith)) using 1
    push_cast
    ring
  have habs : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t * |t|) (2 * |x|) x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hasDerivAt_iff_tendsto_slope]
      have h0 : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simp only [abs_zero, mul_zero]
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [slope, sub_zero, vsub_eq_sub, abs_zero, mul_zero, smul_eq_mul]
      field_simp [show t ≠ 0 from ht]
    · have := (hasDerivAt_id x).mul (hasDerivAt_abs hx)
      refine this.congr_deriv ?_
      simp only [id_eq, one_mul]
      rcases hx.lt_or_gt with h' | h'
      · simp [abs_of_neg h', h']; ring
      · simp [abs_of_pos h', h']; ring
  let h' : ℝ → ℝ := fun x => 2 * |x| + -x / Real.sqrt (1 - x ^ 2)
  have hcd : ∀ x : ℝ, x ^ 2 < 1 → HasDerivAt c (e 0 + h' x • e 2) x := fun x hx => by
    have h1 := ((hasDerivAt_id x).smul_const (e 0)).add (((habs x).add (hsqrt x hx)).smul_const (e 2))
    rw [one_smul] at h1
    exact h1
  have hdd : HasDerivAt d (e 1) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (e 1)).add
      ((hsqrt 0 (by norm_num)).smul_const (e 2))
    simp only [neg_zero, zero_div, zero_smul, one_smul, add_zero] at h1
    exact h1
  have hGd1 : fderiv ℝ G (e 2) (e 1) = 0 := by
    have h1 := (hG.differentiableAt (by simp)).hasFDerivAt
    have h2 := HasFDerivAt.comp_hasDerivAt (l := G) (0 : ℝ) (by simpa [d] using h1) hdd
    simpa using h2.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hGd)
  have hrel : ∀ᶠ x in 𝓝 0,
      fderiv ℝ G (c x) (e 0) + h' x * fderiv ℝ G (c x) (e 2) = 0 := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 G (c x) := by
      have h2 := (hG.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by exact WithTop.coe_le_coe.2 le_top)).eventually (by simp)
      rw [← hP] at h2
      exact hc.continuousAt.eventually h2
    filter_upwards [h1, hsmall, hGc.eventually_nhds] with x hx hx1 hx2
    have h3 := HasFDerivAt.comp_hasDerivAt x (hx.differentiableAt (by simp)).hasFDerivAt (hcd x hx1)
    have h4 := h3.unique ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hx2)
    simpa [map_add, map_smul, mul_comm] using h4
  have h0 : fderiv ℝ G (e 2) (e 0) = 0 := by
    simpa [hP, h'] using hrel.self_of_nhds
  -- the vertical derivative is not zero
  have h2 : fderiv ℝ G (e 2) (e 2) ≠ 0 := by
    intro h2
    have hz : fderiv ℝ G (e 2) = 0 := by
      ext v
      have hv : v = v 0 • e 0 + v 1 • e 1 + v 2 • e 2 := by
        ext i; fin_cases i <;> simp [e]
      rw [hv]
      simp [h0, hGd1, h2]
    have hff : HasFDerivAt f (fderiv ℝ f p₀) p₀ :=
      ((contMDiffAt_iff_contDiffAt.1 (IsLocalDiffeomorphAt.contMDiffAt (hf ⟨p₀, hball p₀ hp₀⟩))).differentiableAt
        (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun p => G (f p)) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p₀ := by
      have := HasFDerivAt.comp p₀ (g := G) (by rw [hfp₀]; exact (hG.differentiableAt (by simp)).hasFDerivAt) hff
      rwa [hz, ContinuousLinearMap.zero_comp] at this
    have h4 : (fun p => G (f p)) =ᶠ[𝓝 p₀] fun p => ‖p‖ ^ 2 := by
      filter_upwards [Φ.open_source.mem_nhds hΦ] with p hp
      simp only [G, heq hp]
      rw [show Φ.symm (Φ p) = p from Φ.left_inv hp]
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasStrictFDerivAt_norm_sq p₀).hasFDerivAt
    have h6 := congrArg (fun L => L p₀) h5
    simp [hp₀] at h6
  -- so the derivative of `t ↦ t |t|` would be differentiable at zero
  have hA : ∀ v, DifferentiableAt ℝ (fun x => fderiv ℝ G (c x) v) 0 := by
    intro v
    have h1 : DifferentiableAt ℝ (fderiv ℝ G) (c 0) := by
      rw [hP]
      exact (hG.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).differentiableAt).comp _
      (h1.comp _ (hcd 0 (by norm_num)).differentiableAt)
  have hB : ∀ᶠ x in 𝓝 0, fderiv ℝ G (c x) (e 2) ≠ 0 :=
    (hA (e 2)).continuousAt.eventually_ne (by rwa [hP])
  have key : DifferentiableAt ℝ h' 0 := by
    refine (((hA (e 0)).neg).mul ((hA (e 2)).inv (by rwa [hP]))).congr_of_eventuallyEq ?_
    filter_upwards [hrel, hB] with x hx hx'
    show h' x = -fderiv ℝ G (c x) (e 0) * (fderiv ℝ G (c x) (e 2))⁻¹
    field_simp
    linarith
  have hlast : DifferentiableAt ℝ (fun x : ℝ => -x / Real.sqrt (1 - x ^ 2)) 0 :=
    differentiableAt_id.neg.div (hsqrt 0 (by norm_num)).differentiableAt (by simp)
  refine not_differentiableAt_abs_zero ?_
  simpa [h'] using (key.sub hlast).const_mul (1 / 2 : ℝ)

end NonExamples

end Manifold3
