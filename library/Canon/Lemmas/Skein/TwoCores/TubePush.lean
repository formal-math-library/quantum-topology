/-
Pushing a circle to a parallel circle inside a tube.
-/
import Canon.Lemmas.Skein.CoreComplement.CoverImplant
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.Orientation.Euclidean

/-!
# Pushing across a tube

A *tube* around a circle `c` of a three-manifold `M` is a lattice cover `π : ℝ³ → M`
(`Skein.IsLatticeCover`) whose fibres are the cosets of the integer multiples of the first basis
vector and which carries the first axis onto `c`
(`Skein.CoreTube.exists_isLatticeCover_tube`).  The last two coordinates of `ℝ³` are then
coordinates normal to the circle on the range of `π`; the circles on which they are constant are
the circles parallel to `c`.

A translation of `ℝ³` in the normal directions, cut off away from the axis, commutes with the
lattice, so it can be implanted in `M` (`Skein.CoreComplement.coverImplant`).  For small normal
vectors `w` this gives a diffeotopy of `M`, supported in the tube, which ends at a diffeomorphism
carrying the parallel circle with normal coordinates `w` onto `c`.

## Main definitions and results

* `Skein.tubeNormal π`: the normal coordinates on the range of a tube;
  `Skein.IsLatticeCover.tubeNormal_apply`, `Skein.IsLatticeCover.contMDiffAt_tubeNormal`.
* `Skein.IsLatticeCover.isLocalDiffeomorphAt`: a lattice cover of a three-manifold by `ℝ³` is a
  local diffeomorphism.
* `Skein.IsLatticeCover.exists_tubePush`: the pushes.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The normal coordinates of a tube -/

/-- Adding an integer multiple of the first basis vector does not change the other
coordinates. -/
theorem apply_add_of_mem_zmultiples_single {γ : EuclideanSpace ℝ (Fin 3)}
    (hγ : γ ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (p : EuclideanSpace ℝ (Fin 3)) {j : Fin 3} (hj : j ≠ 0) : (p + γ) j = p j := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hγ
  simp [hj]

/-- The coordinates normal to the axis, read on the range of a map `π : ℝ³ → M` whose fibres are
the cosets of the integer multiples of the first basis vector: the point `π p` has the normal
coordinates `(p 1, p 2)`.  Outside the range of `π` the value is not meaningful. -/
def tubeNormal (π : EuclideanSpace ℝ (Fin 3) → M) (x : M) : ℝ × ℝ :=
  (invFun π x 1, invFun π x 2)

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The normal coordinates of the point `π p`. -/
theorem tubeNormal_apply {π : EuclideanSpace ℝ (Fin 3) → M}
    (hfib : ∀ x y, π x = π y ↔
      x - y ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (p : EuclideanSpace ℝ (Fin 3)) : tubeNormal π (π p) = (p 1, p 2) := by
  have h1 : π (invFun π (π p)) = π p := invFun_eq ⟨p, rfl⟩
  have h2 := (hfib _ _).1 h1
  have h3 : invFun π (π p) = p + (invFun π (π p) - p) := by abel
  rw [tubeNormal, h3, apply_add_of_mem_zmultiples_single h2 p (by decide),
    apply_add_of_mem_zmultiples_single h2 p (by decide)]

variable {π : EuclideanSpace ℝ (Fin 3) → M}

/-- A lattice cover of a three-manifold by `ℝ³` is a local diffeomorphism at every point. -/
theorem IsLatticeCover.isLocalDiffeomorphAt [IsManifold I ∞ M]
    {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} (hπ : IsLatticeCover I π Γ)
    (hE : Module.finrank ℝ E = 3) (z : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) I ∞ π z := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := by
    rw [hE, finrank_euclideanSpace_fin]
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hπ.1 y)
    ⟨hπ.2.1 z, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
    (V := EuclideanSpace ℝ (Fin 3)) (V₂ := E) hdim
    (f := (mfderiv (𝓡 3) I π z).toLinearMap)).1 (hπ.2.1 z)

/-- The normal coordinates of a tube are smooth at the points of its range. -/
theorem contMDiffAt_tubeNormal
    (hfib : ∀ x y, π x = π y ↔
      x - y ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z) (z : EuclideanSpace ℝ (Fin 3)) :
    ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (tubeNormal π) (π z) := by
  have h1 : ContMDiffAt I (𝓡 3) ∞ (hloc z).localInverse (π z) :=
    (hloc z).localInverse_contMDiffAt
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (p 1, p 2) := by fun_prop
  have h3 : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y => ((hloc z).localInverse y 1, (hloc z).localInverse y 2)) (π z) :=
    h2.contMDiff.contMDiffAt.comp (π z) h1
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [(hloc z).localInverse.open_source.mem_nhds (hloc z).localInverse_mem_source]
    with y hy
  have h4 : π ((hloc z).localInverse y) = y := (hloc z).localInverse_right_inv hy
  conv_lhs => rw [← h4]
  exact tubeNormal_apply hfib _

/-! ### Cut-off translations of `ℝ³` in the normal directions -/

/-- The vector of `ℝ³` with first coordinate `0` whose other two coordinates are those of `w`. -/
def normalVec (w : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  w.1 • EuclideanSpace.single 1 1 + w.2 • EuclideanSpace.single 2 1

/-- The first coordinate of the vector `normalVec w` is `0`. -/
@[simp]
theorem normalVec_apply_zero (w : ℝ × ℝ) : normalVec w 0 = 0 := by
  simp [normalVec]

/-- The second coordinate of the vector `normalVec w` is the first coordinate of `w`. -/
@[simp]
theorem normalVec_apply_one (w : ℝ × ℝ) : normalVec w 1 = w.1 := by
  simp [normalVec]

/-- The third coordinate of the vector `normalVec w` is the second coordinate of `w`. -/
@[simp]
theorem normalVec_apply_two (w : ℝ × ℝ) : normalVec w 2 = w.2 := by
  simp [normalVec]

/-- The norm of `normalVec w` is at most twice the norm of `w`. -/
theorem norm_normalVec_le (w : ℝ × ℝ) : ‖normalVec w‖ ≤ 2 * ‖w‖ := by
  have h1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have h2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  calc ‖normalVec w‖ ≤ ‖w.1 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))‖ +
        ‖w.2 • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ := norm_add_le _ _
    _ = ‖w.1‖ + ‖w.2‖ := by simp [norm_smul]
    _ ≤ 2 * ‖w‖ := by linarith

/-- The normal coordinates of two points of `ℝ³` are at most as far apart as the points. -/
theorem norm_normal_sub_le (p p' : EuclideanSpace ℝ (Fin 3)) :
    ‖((p 1, p 2) : ℝ × ℝ) - (p' 1, p' 2)‖ ≤ ‖p - p'‖ := by
  rw [Prod.mk_sub_mk, Prod.norm_mk]
  exact max_le (PiLp.norm_apply_le (p - p') 1) (PiLp.norm_apply_le (p - p') 2)

/-- The translation of `ℝ³` by `-u • normalVec w`, cut off by a function `β` of the normal
coordinates: the map `(u, p) ↦ p - (u * β (p 1, p 2)) • normalVec w`. -/
def tubeShift (β : ℝ × ℝ → ℝ) (w : ℝ × ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  q.2 - (q.1 * β (q.2 1, q.2 2)) • normalVec w

/-- The cut-off translations form a smooth family. -/
theorem contDiff_tubeShift {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (w : ℝ × ℝ) :
    ContDiff ℝ ∞ (tubeShift β w) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ((q.2 1, q.2 2) : ℝ × ℝ) := by
    fun_prop
  exact contDiff_snd.sub ((contDiff_fst.mul (hβ.comp h1)).smul contDiff_const)

/-- The cut-off translations commute with the translations along the axis. -/
theorem tubeShift_add (β : ℝ × ℝ → ℝ) (w : ℝ × ℝ) (u : ℝ) (z : EuclideanSpace ℝ (Fin 3))
    {γ : EuclideanSpace ℝ (Fin 3)}
    (hγ : γ ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) :
    tubeShift β w (u, z + γ) = tubeShift β w (u, z) + γ := by
  simp only [tubeShift, apply_add_of_mem_zmultiples_single hγ z (show (1 : Fin 3) ≠ 0 by decide),
    apply_add_of_mem_zmultiples_single hγ z (show (2 : Fin 3) ≠ 0 by decide)]
  abel

/-- The cut-off translation at the time `0` is the identity. -/
theorem tubeShift_zero (β : ℝ × ℝ → ℝ) (w : ℝ × ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    tubeShift β w (0, z) = z := by
  simp [tubeShift]

/-- The cut-off translation fixes the points at which the cut-off vanishes. -/
theorem tubeShift_of_eq_zero {β : ℝ × ℝ → ℝ} (w : ℝ × ℝ) (u : ℝ) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : β (z 1, z 2) = 0) : tubeShift β w (u, z) = z := by
  simp [tubeShift, hz]

/-- For a cut-off with Lipschitz constant `C`, a time `u ∈ [0, 1]` and a vector `w` with
`C * ‖normalVec w‖ < 1`, the cut-off translation is a diffeomorphism of `ℝ³` with positive
Jacobian determinant. -/
theorem exists_diffeomorph_tubeShift {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {C : ℝ≥0}
    (hC : LipschitzWith C β) {w : ℝ × ℝ} (hw : C * ‖normalVec w‖₊ < 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ D : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (∀ z, D z = tubeShift β w (u, z)) ∧
      ∀ z, 0 < (fderiv ℝ (fun z => tubeShift β w (u, z)) z).det := by
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => (-(u * β (p 1, p 2))) • normalVec w with hg
  have hgs : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => ((p 1, p 2) : ℝ × ℝ) := by fun_prop
    exact ((contDiff_const.mul (hβ.comp h1)).neg).smul contDiff_const
  have hgL : LipschitzWith (C * ‖normalVec w‖₊) g := by
    refine LipschitzWith.of_dist_le_mul fun p p' => ?_
    have h1 := hC.dist_le_mul ((p 1, p 2) : ℝ × ℝ) (p' 1, p' 2)
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : g p - g p' = (-(u * (β (p 1, p 2) - β (p' 1, p' 2)))) • normalVec w := by
      simp only [hg, ← sub_smul]
      congr 1
      ring
    rw [dist_eq_norm, dist_eq_norm, h2, norm_smul, norm_neg, norm_mul]
    push_cast
    have h3 : ‖u‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact hu.2
    have h4 := norm_normal_sub_le p p'
    calc ‖u‖ * ‖β (p 1, p 2) - β (p' 1, p' 2)‖ * ‖normalVec w‖
        ≤ 1 * (C * ‖p - p'‖) * ‖normalVec w‖ := by
          gcongr
          exact h1.trans (by gcongr)
      _ = C * ‖normalVec w‖ * ‖p - p'‖ := by ring
  have hfun : (fun z => tubeShift β w (u, z)) = LipschitzPerturbation.homeomorph g hgL hw := by
    funext z
    rw [LipschitzPerturbation.homeomorph_apply]
    simp only [tubeShift, hg, neg_smul, sub_eq_add_neg]
  refine ⟨SmoothPerturbation.diffeomorph g hgL hw hgs, fun z => ?_, fun z => ?_⟩
  · rw [SmoothPerturbation.diffeomorph_apply]
    simp only [tubeShift, hg, neg_smul, sub_eq_add_neg]
  · rw [hfun]
    exact LipschitzPerturbation.det_fderiv_homeomorph_pos hgL hw (hgs.differentiable (by simp)) z

/-! ### The pushes -/

/-- The implant of an equivariant local diffeomorphism of `ℝ³` with positive Jacobian determinant
preserves every orientation of `M` to which the cover carries the standard orientation. -/
theorem preserves_coverImplant_of_det_pos [T2Space M] [IsManifold I ∞ M]
    {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} (hfib : ∀ x y, π x = π y ↔ x - y ∈ Γ)
    (hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z)
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : ∀ z, ∀ γ ∈ Γ, h (z + γ) = h z + γ) (hl : ∀ z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h z)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    (hid : ∀ z, (∀ γ ∈ Γ, z + γ ∉ C) → h z = z) (hdet : ∀ z, 0 < (fderiv ℝ h z).det)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π) :
    o.Preserves o (CoreComplement.coverImplant π h) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hCc : IsClosed (π '' C) :=
    (hC.image_of_continuousOn fun z _ =>
      (hloc z).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  intro x
  by_cases hx : x ∈ range π
  · obtain ⟨z, rfl⟩ := hx
    have h0 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        h z :=
      Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl mfderiv_eq_fderiv (hdet z)
    have h1 : (Manifold.Orientation.euclidean 3).PreservesAt o (π ∘ h) z :=
      (ho (h z)).comp h0 ((hloc (h z)).contMDiffAt.mdifferentiableAt hne)
        ((hl z).contMDiffAt.mdifferentiableAt hne)
    have h2 : (Manifold.Orientation.euclidean 3).PreservesAt o
        (CoreComplement.coverImplant π h ∘ π) z :=
      h1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => (CoreComplement.coverImplant_apply hfib hh y).symm)
    exact (ho z).of_comp_right h2
      ((CoreComplement.isLocalDiffeomorphAt_coverImplant hfib hloc hh hl hC hid
        (π z)).contMDiffAt.mdifferentiableAt hne) ((hloc z).contMDiffAt.mdifferentiableAt hne)
  · have hx' : x ∉ π '' C := fun ⟨z, _, hzx⟩ => hx ⟨z, hzx⟩
    refine (o.preservesAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [hCc.isOpen_compl.mem_nhds hx'] with y hy
    exact (CoreComplement.coverImplant_of_notMem_image hfib hh hid hy).symm

/-- **Pushing across a tube.**  Let `π : ℝ³ → M` be a tube in a Hausdorff three-manifold: a
lattice cover whose fibres are the cosets of the integer multiples of the first basis vector.
For every `ρ > 0` there are `ε > 0` and, for every `w` in the plane with `‖w‖ < ε`, a diffeotopy
`Φ w` of `M` such that

* every `Φ w u` is the identity outside the image of the points with normal coordinates of
  absolute value at most `ρ`;
* `Φ w 1` sends a point `x` to the core `π '' {p | p 1 = 0 ∧ p 2 = 0}` exactly when `x` lies on
  the parallel circle with normal coordinates `w`;
* every `Φ w u`, `u ∈ [0, 1]`, preserves each orientation of `M` to which `π` carries the
  standard orientation of `ℝ³`. -/
theorem IsLatticeCover.exists_tubePush [T2Space M] [IsManifold I ∞ M]
    (hE : Module.finrank ℝ E = 3)
    (hπ : IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Φ : ℝ × ℝ → ℝ → M → M, ∀ w : ℝ × ℝ, ‖w‖ < ε →
      IsInteriorDiffeotopy I (Φ w) ∧
      (∀ u, ∀ x ∉ π '' {p : EuclideanSpace ℝ (Fin 3) | |p 1| ≤ ρ ∧ |p 2| ≤ ρ}, Φ w u x = x) ∧
      (∀ x, Φ w 1 x ∈ π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0} ↔
        x ∈ range π ∧ tubeNormal π x = w) ∧
      ∀ o : Manifold.Orientation I M, (Manifold.Orientation.euclidean 3).Preserves o π →
        ∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Φ w u) := by
  have hfib := hπ.2.2.2
  have hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z := hπ.isLocalDiffeomorphAt hE
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hβ : ContDiff ℝ ∞ (β : ℝ × ℝ → ℝ) := β.contDiff
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) β.hasCompactSupport hβ
    (by simp)
  have hCpos : (0 : ℝ) < 2 * ((C : ℝ) + 1) := by positivity
  -- the cut-off vanishes, or is one, according to the normal coordinates
  have hβ0 : ∀ z : EuclideanSpace ℝ (Fin 3), ¬(|z 1| ≤ ρ ∧ |z 2| ≤ ρ) → β (z 1, z 2) = 0 := by
    intro z hz
    apply β.zero_of_le_dist
    rw [dist_zero_right, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    by_contra hlt
    rw [not_le, max_lt_iff] at hlt
    exact hz ⟨hlt.1.le, hlt.2.le⟩
  have hβ1 : ∀ v : ℝ × ℝ, ‖v‖ ≤ ρ / 2 → β v = 1 := fun v hv =>
    β.one_of_mem_closedBall (by rwa [mem_closedBall, dist_zero_right])
  -- the compact set whose translates contain the points which are moved
  set K : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun q : ℝ × ℝ × ℝ =>
      (q.1 • EuclideanSpace.single 0 1 + normalVec q.2 : EuclideanSpace ℝ (Fin 3))) ''
        (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℝ × ℝ) ρ) with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).image ?_
    unfold normalVec
    fun_prop
  have hid : ∀ (w : ℝ × ℝ) (u : ℝ) (z : EuclideanSpace ℝ (Fin 3)),
      (∀ γ ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)),
        z + γ ∉ K) →
      tubeShift β w (u, z) = z := by
    intro w u z hz
    refine tubeShift_of_eq_zero w u (hβ0 z fun hzρ => ?_)
    refine hz ((-⌊z 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
      (AddSubgroup.zsmul_mem_zmultiples _ _) ⟨(Int.fract (z 0), (z 1, z 2)), ⟨?_, ?_⟩, ?_⟩
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · rw [mem_closedBall, dist_zero_right, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le hzρ.1 hzρ.2
    · ext j
      fin_cases j
      · simp [normalVec, ← Int.self_sub_floor, sub_eq_add_neg]
      · simp [normalVec]
      · simp [normalVec]
  refine ⟨min (ρ / 2) (1 / (2 * ((C : ℝ) + 1))), lt_min (half_pos hρ) (by positivity),
    fun w u => CoreComplement.coverImplant π fun p => tubeShift β w (u, p), fun w hw => ?_⟩
  have hw1 : ‖w‖ < ρ / 2 := lt_of_lt_of_le hw (min_le_left _ _)
  have hw2 : C * ‖normalVec w‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have h1 : ‖w‖ < 1 / (2 * ((C : ℝ) + 1)) := lt_of_lt_of_le hw (min_le_right _ _)
    have h2 : ‖normalVec w‖ ≤ 2 * ‖w‖ := norm_normalVec_le w
    have h3 : 2 * ‖w‖ < 1 / ((C : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ hCpos] at h1
      linarith
    have h4 : (C : ℝ) * (1 / ((C : ℝ) + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3.le) hC0]
  have hequiv : ∀ (u : ℝ) (z : EuclideanSpace ℝ (Fin 3)),
      ∀ γ ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)),
      tubeShift β w (u, z + γ) = tubeShift β w (u, z) + γ :=
    fun u z γ hγ => tubeShift_add β w u z hγ
  have hl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z => tubeShift β w (u, z)) z := by
    intro u hu z
    obtain ⟨D, hD, -⟩ := exists_diffeomorph_tubeShift hβ hC hw2 hu
    have e : (fun z => tubeShift β w (u, z)) = D := funext fun z => (hD z).symm
    rw [e]
    exact D.isLocalDiffeomorph z
  refine ⟨?_, fun u x hx => ?_, fun x => ?_, fun o ho u hu => ?_⟩
  · refine CoreComplement.isInteriorDiffeotopy_coverImplant hfib hloc hπ.2.2.1
      (contDiff_tubeShift hβ w) hequiv hKc (hid w) (tubeShift_zero β w) (fun u hu => ?_) hl
    obtain ⟨D, hD, -⟩ := exists_diffeomorph_tubeShift hβ hC hw2 hu
    have e : (fun z => tubeShift β w (u, z)) = D := funext fun z => (hD z).symm
    rw [e]
    exact D.injective
  · by_cases hxr : x ∈ range π
    · obtain ⟨z, rfl⟩ := hxr
      have hz : ¬(|z 1| ≤ ρ ∧ |z 2| ≤ ρ) := fun h => hx ⟨z, h, rfl⟩
      show CoreComplement.coverImplant π (fun p => tubeShift β w (u, p)) (π z) = π z
      rw [CoreComplement.coverImplant_apply hfib (hequiv u), tubeShift_of_eq_zero w u (hβ0 z hz)]
    · exact CoreComplement.coverImplant_of_notMem _ hxr
  · show CoreComplement.coverImplant π (fun p => tubeShift β w (1, p)) x ∈
      π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0} ↔ x ∈ range π ∧ tubeNormal π x = w
    constructor
    · rintro ⟨a, ⟨ha1, ha2⟩, hax⟩
      have hxr : x ∈ range π :=
        (CoreComplement.coverImplant_mem_range_iff hfib (hequiv 1)).1 ⟨a, hax⟩
      obtain ⟨z, rfl⟩ := hxr
      refine ⟨mem_range_self z, ?_⟩
      rw [CoreComplement.coverImplant_apply hfib (hequiv 1)] at hax
      have hγ := (hfib _ _).1 hax
      have e1 : tubeShift β w (1, z) 1 = 0 := by
        have h := apply_add_of_mem_zmultiples_single hγ (tubeShift β w (1, z))
          (show (1 : Fin 3) ≠ 0 by decide)
        rw [add_sub_cancel] at h
        rw [← h, ha1]
      have e2 : tubeShift β w (1, z) 2 = 0 := by
        have h := apply_add_of_mem_zmultiples_single hγ (tubeShift β w (1, z))
          (show (2 : Fin 3) ≠ 0 by decide)
        rw [add_sub_cancel] at h
        rw [← h, ha2]
      simp only [tubeShift, one_mul, PiLp.sub_apply, PiLp.smul_apply, normalVec_apply_one,
        normalVec_apply_two, smul_eq_mul, sub_eq_zero] at e1 e2
      -- the normal coordinates of `z` are a multiple of `w` by a factor in `[0, 1]`
      have hb0 : 0 ≤ β (z 1, z 2) := β.nonneg
      have hb1 : β (z 1, z 2) ≤ 1 := β.le_one
      have hnorm : ‖((z 1, z 2) : ℝ × ℝ)‖ ≤ ρ / 2 := by
        have e3 : ((z 1, z 2) : ℝ × ℝ) = β (z 1, z 2) • w := by
          ext
          · simpa using e1
          · simpa using e2
        rw [e3, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
        exact (mul_le_of_le_one_left (norm_nonneg w) hb1).trans hw1.le
      rw [hβ1 _ hnorm, one_mul] at e1 e2
      rw [tubeNormal_apply hfib]
      exact Prod.ext e1 e2
    · rintro ⟨⟨z, rfl⟩, hzw⟩
      rw [tubeNormal_apply hfib] at hzw
      rw [CoreComplement.coverImplant_apply hfib (hequiv 1)]
      have h1 : z 1 = w.1 := congrArg Prod.fst hzw
      have h2 : z 2 = w.2 := congrArg Prod.snd hzw
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · simp only [tubeShift, one_mul, PiLp.sub_apply, PiLp.smul_apply, normalVec_apply_one,
          smul_eq_mul]
        rw [hzw, hβ1 w hw1.le, one_mul, h1, sub_self]
      · simp only [tubeShift, one_mul, PiLp.sub_apply, PiLp.smul_apply, normalVec_apply_two,
          smul_eq_mul]
        rw [hzw, hβ1 w hw1.le, one_mul, h2, sub_self]
  · obtain ⟨D, hD, hdet⟩ := exists_diffeomorph_tubeShift hβ hC hw2 hu
    exact preserves_coverImplant_of_det_pos hfib hloc (hequiv u) (hl u hu) hKc (hid w u) hdet ho

end Skein
