/-
Filling one disc: the boundary circle generates the kernel on abelianised fundamental groups.
-/
import Canon.Lemmas.Surface.DiscPush
import Canon.Lemmas.Surface.StandardHandle
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.FundamentalGroup.FreeLoop

/-!
# Filling a disc: the boundary circle generates the kernel

Let `D` be an open embedding of the plane into a Hausdorff space `Y`, and let `S` be the
complement of the open unit disc of `D`, with the boundary circle `c`.

* `Surface.exists_monoidHom_comp_map_eq_of_compl_disc`: a homomorphism from the fundamental
  group of `S` to a commutative group which is trivial on a class representing `c` extends to
  the fundamental group of `Y`.
* `Surface.closure_abelianization_eq_top_of_compl_disc`: if the images of a set `T` of classes
  generate the abelianised fundamental group of `Y`, then `T` and the class of `c` generate the
  abelianised fundamental group of `S`.

The space `Y` is covered by the complement `U` of the closed disc of radius `1 / 2` and by the
open unit disc `V`.  The push along the rays of the disc (`Surface.discPush`) retracts `U` onto
`S` and carries `U ∩ V`, an open annulus, into the circle `c`.  So a homomorphism from the
fundamental group of `S` to a commutative group that is trivial on `c`, composed with the
retraction, is trivial on the loops of `U ∩ V`, and the Seifert-van Kampen theorem extends it
to the fundamental group of `Y`.  The values of a homomorphism to a commutative group on
arbitrary paths (`FundamentalGroup.pathValue`) take care of the base points.
-/

open Metric Set Topology
open scoped unitInterval

namespace FundamentalGroup

section PathValue

variable {S : Type*} [TopologicalSpace S] {A : Type*} [CommGroup A] {x₀ : S}
  (φ : FundamentalGroup S x₀ →* A) (η : ∀ y : S, Path x₀ y)

/-- The value on a loop at any point of a homomorphism to a commutative group is the value of
the homomorphism on the class of the loop, carried to the base point. -/
theorem pathValue_eq_apply_mulEquivOfPath {s : S} (q : Path s s) :
    pathValue φ η q =
      φ (fundamentalGroupMulEquivOfPath (η s).symm
        (fromPath (Path.Homotopic.Quotient.mk q))) := by
  rw [pathValue, fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
  rfl

/-- A homomorphism to a commutative group takes on the loop once around a closed curve the
value that it takes on a class representing the curve. -/
theorem pathValue_circleLoop {c : C(Circle, S)} {γ : FundamentalGroup S x₀}
    (hγ : RepresentsLoop γ c) : pathValue φ η (circleLoop c) = φ γ := by
  obtain ⟨q, hq⟩ := hγ
  rw [pathValue_eq_apply_mulEquivOfPath, ← hq, ← fundamentalGroupMulEquivOfPath_trans,
    fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul, map_inv,
    mul_right_comm, mul_inv_cancel, one_mul]

/-- The loops `t ↦ c (exp (a + 2πt))` once around a closed curve `c`, started at the various
points of the curve, have the same value under a homomorphism to a commutative group. -/
theorem pathValue_map_circle_loop (c : C(Circle, S)) (a : ℝ) :
    pathValue φ η ((Circle.loop a 1).map c.continuous) = pathValue φ η (circleLoop c) := by
  let G : C(I × I, S) :=
    ⟨fun x => c (Circle.exp (a * x.1 + 2 * Real.pi * x.2)),
      c.continuous.comp (Circle.exp.continuous.comp (by fun_prop))⟩
  let q : Path (Circle.exp 0) (Circle.exp a) :=
    { toFun := fun t => Circle.exp (a * t)
      continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  have h := pathValue_square φ η G (q.map c.continuous) ((Circle.loop a 1).map c.continuous)
    (circleLoop c) (q.map c.continuous) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_)
  · exact mul_left_cancel (h.trans (mul_comm _ _))
  · show c (Circle.exp (a * s)) = c (Circle.exp (a * s + 2 * Real.pi * ((0 : I) : ℝ)))
    simp
  · show c (Circle.exp (a + ((1 : ℤ) : ℝ) * s * (2 * Real.pi))) =
      c (Circle.exp (a * ((1 : I) : ℝ) + 2 * Real.pi * s))
    congr 2
    simp
    ring
  · show c (Circle.exp (2 * Real.pi * s)) = c (Circle.exp (a * ((0 : I) : ℝ) + 2 * Real.pi * s))
    simp
  · show c (Circle.exp (a * s)) = c (Circle.exp (a * s + 2 * Real.pi * ((1 : I) : ℝ)))
    rw [Icc.coe_one, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- If a homomorphism to a commutative group is trivial on the loop once around a closed
curve, it is trivial on every loop that runs inside the curve. -/
theorem pathValue_map_circle_eq_one {c : C(Circle, S)}
    (h1 : pathValue φ η (circleLoop c) = 1) {z : Circle} (l : Path z z) :
    pathValue φ η (l.map c.continuous) = 1 := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  have hl : fromPath (Path.Homotopic.Quotient.mk l) =
      fromPath (Path.Homotopic.Quotient.mk (Circle.loop a 1)) ^
        Multiplicative.toAdd (Circle.fundamentalGroupEquiv (Circle.exp a)
          (fromPath (Path.Homotopic.Quotient.mk l))) := by
    apply (Circle.fundamentalGroupEquiv (Circle.exp a)).injective
    rw [map_zpow, Circle.fundamentalGroupEquiv_loop, ← ofAdd_zsmul]
    simp
  let Φ : FundamentalGroup Circle (Circle.exp a) →* A :=
    (φ.comp (fundamentalGroupMulEquivOfPath (η (c (Circle.exp a))).symm).toMonoidHom).comp
      (FundamentalGroup.map c (Circle.exp a))
  have hΦ : ∀ q : Path (Circle.exp a) (Circle.exp a),
      Φ (fromPath (Path.Homotopic.Quotient.mk q)) = pathValue φ η (q.map c.continuous) := by
    intro q
    rw [pathValue_eq_apply_mulEquivOfPath]
    rfl
  rw [← hΦ, hl, map_zpow, hΦ, pathValue_map_circle_loop, h1, one_zpow]

/-- A homomorphism to a commutative group does not see the homomorphism induced by a map that
is the identity, whatever path joins the base points. -/
theorem apply_mulEquivOfPath_map_of_eq_id (k : C(S, S)) (hk : k = ContinuousMap.id S)
    (w : Path (k x₀) x₀) (g : FundamentalGroup S x₀) :
    φ (fundamentalGroupMulEquivOfPath w (map k x₀ g)) = φ g := by
  subst hk
  have key : ∀ w' : Path x₀ x₀, φ (fundamentalGroupMulEquivOfPath w' g) = φ g := by
    intro w'
    rw [fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul, map_inv,
      mul_right_comm, mul_inv_cancel, one_mul]
  rw [map_id_apply]
  exact key w

end PathValue

end FundamentalGroup

namespace Surface

section DiscPush

variable {Y : Type*} [TopologicalSpace Y] {D : EuclideanSpace ℝ (Fin 2) → Y}

/-- The complement of the open unit disc of an embedded plane is a retract of the complement
of the closed disc of radius `1 / 2`: the retraction is the push along the rays
(`Surface.discPush` for the embedding `v ↦ D (v / 2)`), which carries the image of a point `v`
of the closed unit disc other than the centre to the image of `v / ‖v‖`. -/
theorem exists_retraction_compl_disc [T2Space Y] {S : Type*} [TopologicalSpace S]
    (hD : IsOpenEmbedding D) (ι : C(S, Y)) (hι : IsEmbedding ι)
    (hrange : range ι = (D '' ball 0 1)ᶜ) :
    ∃ r : C(↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ, S),
      (∀ u : ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
        (u : Y) ∉ D '' ball 0 1 → ι (r u) = u) ∧
      ∀ (u : ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ)
        (v : EuclideanSpace ℝ (Fin 2)), v ≠ 0 → ‖v‖ ≤ 1 → (u : Y) = D v →
        ι (r u) = D (‖v‖⁻¹ • v) := by
  have hD' : IsOpenEmbedding fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v) :=
    hD.comp (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).isOpenEmbedding
  have hinj := hD'.injective
  have hhalf : ∀ v : EuclideanSpace ℝ (Fin 2), ‖(1 / 2 : ℝ) • v‖ = ‖v‖ / 2 := by
    intro v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    ring
  have htwo : ∀ v : EuclideanSpace ℝ (Fin 2), ‖(2 : ℝ) • v‖ = 2 * ‖v‖ := by
    intro v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
  have hDv : ∀ v : EuclideanSpace ℝ (Fin 2), D ((1 / 2 : ℝ) • (2 : ℝ) • v) = D v := by
    intro v
    rw [smul_smul]
    norm_num
  have h1 : (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) '' closedBall 0 1 ⊆
      D '' closedBall 0 (1 / 2) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨(1 / 2 : ℝ) • v, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [hhalf]
    linarith
  have h2 : D '' ball 0 1 ⊆
      (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) '' ball 0 2 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨(2 : ℝ) • v, ?_, hDv v⟩
    rw [mem_ball_zero_iff] at hv ⊢
    rw [htwo]
    linarith
  have h3 : (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) '' ball 0 2 ⊆
      D '' ball 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨(1 / 2 : ℝ) • v, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hv ⊢
    rw [hhalf]
    linarith
  have hU : ∀ u : ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ, (u : Y) ∉
      (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) '' closedBall 0 1 :=
    fun u h => u.2 (h1 h)
  have hmem : ∀ u : ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
      discPush (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) 1 (u : Y) ∈
        range ι := by
    intro u
    rw [hrange]
    exact fun h => discPush_one_notMem_image_ball hinj (hU u) (h2 h)
  have hcont : Continuous fun u : ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ =>
      (⟨discPush (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) 1 (u : Y), hmem u⟩ :
        range ι) :=
    Continuous.subtype_mk ((continuousOn_discPush hD').comp_continuous
      (f := fun u : ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ =>
        ((1 : ℝ), (u : Y))) (by fun_prop) fun u => hU u) hmem
  have hι' : ∀ u : ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
      ι (hι.toHomeomorph.symm ⟨_, hmem u⟩) =
        discPush (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) 1 (u : Y) :=
    fun u => congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨_, hmem u⟩)
  refine ⟨⟨fun u => hι.toHomeomorph.symm ⟨_, hmem u⟩,
    hι.toHomeomorph.symm.continuous.comp hcont⟩, fun u hu => ?_, fun u v hv0 hv1 huv => ?_⟩
  · exact (hι' u).trans (discPush_of_notMem_image_ball hinj (fun h => hu (h3 h)) 1)
  · refine (hι' u).trans ?_
    have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    rw [huv, ← hDv v, discPush_apply hinj, radialPush, htwo, max_eq_left (by linarith),
      smul_smul, smul_smul]
    congr 2
    field_simp
    ring

/-- The points of the plane whose norm lies in a path-connected set of positive numbers form a
path-connected set. -/
theorem isPathConnected_setOf_norm_mem {J : Set ℝ} (hJ : IsPathConnected J)
    (hpos : ∀ t ∈ J, 0 < t) : IsPathConnected {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ∈ J} := by
  have h := (hJ.prod (isPathConnected_univ (X := Circle))).image
    (f := fun p : ℝ × Circle => p.1 • circlePlane p.2)
    (continuous_fst.smul (continuous_circlePlane.comp continuous_snd))
  convert h using 1
  ext v
  constructor
  · intro hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      have h0 := hpos _ hv
      rw [norm_zero] at h0
      exact lt_irrefl _ h0
    refine ⟨(‖v‖, planeDir v), ⟨hv, mem_univ _⟩, ?_⟩
    show ‖v‖ • circlePlane (planeDir v) = v
    rw [circlePlane_planeDir hv0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), one_smul]
  · rintro ⟨⟨t, z⟩, ⟨ht, -⟩, rfl⟩
    show ‖t • circlePlane z‖ ∈ J
    rw [norm_smul, norm_circlePlane, mul_one, Real.norm_eq_abs, abs_of_pos (hpos t ht)]
    exact ht

/-- The complement of the closed disc of radius `1 / 2` of an embedded plane is the complement
of the open unit disc together with the image of the points of norm greater than `1 / 2`. -/
theorem compl_image_closedBall_eq (hD : IsOpenEmbedding D) :
    (D '' closedBall 0 (1 / 2))ᶜ =
      (D '' ball 0 1)ᶜ ∪ D '' {v | ‖v‖ ∈ Ioi (1 / 2 : ℝ)} := by
  ext y
  constructor
  · intro hy
    by_cases h : y ∈ D '' ball 0 1
    · obtain ⟨v, -, rfl⟩ := h
      refine Or.inr ⟨v, ?_, rfl⟩
      by_contra hv'
      exact hy ⟨v, mem_closedBall_zero_iff.2 (not_lt.1 hv'), rfl⟩
    · exact Or.inl h
  · rintro (hy | ⟨v, hv, rfl⟩)
    · exact fun h => hy (image_mono (closedBall_subset_ball (by norm_num)) h)
    · rintro ⟨w, hw, hwv⟩
      rw [hD.injective hwv] at hw
      exact absurd (mem_closedBall_zero_iff.1 hw) (not_le.2 hv)

/-- The part of the open unit disc of an embedded plane off the closed disc of radius `1 / 2`
is the image of an open annulus. -/
theorem compl_image_closedBall_inter (hD : IsOpenEmbedding D) :
    (D '' closedBall 0 (1 / 2))ᶜ ∩ D '' ball 0 1 = D '' {v | ‖v‖ ∈ Ioo (1 / 2 : ℝ) 1} := by
  ext y
  constructor
  · rintro ⟨hy, v, hv, rfl⟩
    refine ⟨v, ⟨?_, mem_ball_zero_iff.1 hv⟩, rfl⟩
    by_contra hv'
    exact hy ⟨v, mem_closedBall_zero_iff.2 (not_lt.1 hv'), rfl⟩
  · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
    refine ⟨?_, v, mem_ball_zero_iff.2 hv2, rfl⟩
    rintro ⟨w, hw, hwv⟩
    rw [hD.injective hwv] at hw
    exact absurd (mem_closedBall_zero_iff.1 hw) (not_le.2 hv1)

/-- The retraction onto the complement of the open unit disc of an embedded plane carries the
image of a point `v` of the closed unit disc other than the centre to the point of direction
`v` of the boundary circle. -/
theorem retraction_apply_eq {S : Type*} [TopologicalSpace S] (ι : C(S, Y)) (hι : IsEmbedding ι)
    (c : C(Circle, S)) (hc : ∀ z, ι (c z) = D (circlePlane z))
    (r : C(↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ, S))
    (hr : ∀ (u : ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ)
      (v : EuclideanSpace ℝ (Fin 2)), v ≠ 0 → ‖v‖ ≤ 1 → (u : Y) = D v →
      ι (r u) = D (‖v‖⁻¹ • v)) {v : EuclideanSpace ℝ (Fin 2)} (hv0 : v ≠ 0)
    (hv1 : ‖v‖ ≤ 1) (u : ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ)
    (hu : (u : Y) = D v) : r u = c (planeDir v) := by
  apply hι.injective
  rw [hr u v hv0 hv1 hu, hc, circlePlane_planeDir hv0]

end DiscPush

/-- **Filling a disc.**  Let `D` be an open embedding of the plane into a Hausdorff space `Y`
and `ι` an embedding of a path-connected space `S` onto the complement of the open unit disc of
`D`, and let `c` be the closed curve of `S` that `ι` carries to the unit circle of `D`.  A
homomorphism from the fundamental group of `S` to a commutative group that is trivial on a class
representing `c` extends to the fundamental group of `Y`. -/
theorem exists_monoidHom_comp_map_eq_of_compl_disc {Y S : Type*} [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace S] [PathConnectedSpace S]
    (D : EuclideanSpace ℝ (Fin 2) → Y) (hD : IsOpenEmbedding D)
    (ι : C(S, Y)) (hι : IsEmbedding ι) (hrange : range ι = (D '' ball 0 1)ᶜ)
    (c : C(Circle, S)) (hc : ∀ z, ι (c z) = D (circlePlane z)) (x₀ : S)
    {H : Type*} [CommGroup H] (f : FundamentalGroup S x₀ →* H)
    (γ : FundamentalGroup S x₀) (hγ : FundamentalGroup.RepresentsLoop γ c) (hf : f γ = 1) :
    ∃ Ψ : FundamentalGroup Y (ι x₀) →* H, Ψ.comp (FundamentalGroup.map ι x₀) = f := by
  obtain ⟨r, hrι', hr⟩ := exists_retraction_compl_disc hD ι hι hrange
  -- the cover
  have hUo : IsOpen (D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ :=
    ((isCompact_closedBall 0 (1 / 2)).image hD.continuous).isClosed.isOpen_compl
  have hVo : IsOpen (D '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := hD.isOpenMap _ isOpen_ball
  have hUV : (D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ ∪ D '' ball 0 1 = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ D '' closedBall 0 (1 / 2)
    · exact Or.inr (image_mono (closedBall_subset_ball (by norm_num)) hy)
    · exact Or.inl hy
  have hone : ‖circlePlane 1‖ = 1 := norm_circlePlane 1
  have hUc : IsPathConnected (D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := by
    rw [compl_image_closedBall_eq hD, ← hrange]
    refine (isPathConnected_range ι.continuous).union
      ((isPathConnected_setOf_norm_mem ((convex_Ioi (1 / 2 : ℝ)).isPathConnected nonempty_Ioi)
        fun t ht => lt_trans (by norm_num) ht).image hD.continuous) ⟨D (circlePlane 1), ?_, ?_⟩
    · rw [hrange]
      rintro ⟨w, hw, hwv⟩
      rw [hD.injective hwv, mem_ball_zero_iff, hone] at hw
      exact lt_irrefl _ hw
    · refine ⟨circlePlane 1, ?_, rfl⟩
      show ‖circlePlane 1‖ ∈ Ioi (1 / 2 : ℝ)
      rw [hone]
      exact mem_Ioi.2 (by norm_num)
  have hVc : IsPathConnected (D '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ((convex_ball 0 1).isPathConnected (nonempty_ball.2 one_pos)).image hD.continuous
  have hUVc : IsPathConnected
      ((D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ ∩ D '' ball 0 1) := by
    rw [compl_image_closedBall_inter hD]
    exact (isPathConnected_setOf_norm_mem
      ((convex_Ioo (1 / 2 : ℝ) 1).isPathConnected (nonempty_Ioo.2 (by norm_num)))
      fun t ht => lt_trans (by norm_num) ht.1).image hD.continuous
  -- the base point in the annulus
  have hv₁ : ‖(3 / 4 : ℝ) • circlePlane 1‖ = 3 / 4 := by
    rw [norm_smul, hone, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hy₁U : D ((3 / 4 : ℝ) • circlePlane 1) ∈
      (D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := by
    rintro ⟨w, hw, hwv⟩
    rw [hD.injective hwv, mem_closedBall_zero_iff, hv₁] at hw
    norm_num at hw
  have hy₁V : D ((3 / 4 : ℝ) • circlePlane 1) ∈ D '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨_, by rw [mem_ball_zero_iff, hv₁]; norm_num, rfl⟩
  -- the homomorphism on the first set of the cover
  let η : ∀ y : S, Path x₀ y := fun y => PathConnectedSpace.somePath x₀ y
  have hcirc : FundamentalGroup.pathValue f η (FundamentalGroup.circleLoop c) = 1 := by
    rw [FundamentalGroup.pathValue_circleLoop f η hγ, hf]
  let φU : FundamentalGroup ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ
      ⟨D ((3 / 4 : ℝ) • circlePlane 1), hy₁U⟩ →* H :=
    (f.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (η (r ⟨D ((3 / 4 : ℝ) • circlePlane 1), hy₁U⟩)).symm).toMonoidHom).comp
      (FundamentalGroup.map r ⟨D ((3 / 4 : ℝ) • circlePlane 1), hy₁U⟩)
  have hloops : ∀ l : Path (⟨D ((3 / 4 : ℝ) • circlePlane 1), hy₁U, hy₁V⟩ :
      ↥((D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ ∩ D '' ball 0 1))
      ⟨D ((3 / 4 : ℝ) • circlePlane 1), hy₁U, hy₁V⟩,
      φU (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (l.map (continuous_inclusion inter_subset_left)))) = 1 := by
    intro l
    have hκ : Continuous fun u : ↥((D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ ∩
        D '' ball 0 1) => planeDir ((hD.toOpenPartialHomeomorph D).symm u) := by
      refine continuousOn_planeDir.comp_continuous
        ((hD.toOpenPartialHomeomorph D).continuousOn_symm.comp_continuous
          continuous_subtype_val fun u => ?_) fun u => ?_
      · rw [hD.toOpenPartialHomeomorph_target]
        exact image_subset_range _ _ u.2.2
      · obtain ⟨v, hv, hvu⟩ := u.2.2
        rw [← hvu, hD.toOpenPartialHomeomorph_left_inv]
        rintro rfl
        exact u.2.1 ⟨0, mem_closedBall_self (by norm_num), hvu⟩
    have h1 : φU (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (l.map (continuous_inclusion inter_subset_left)))) =
        FundamentalGroup.pathValue f η
          ((l.map (continuous_inclusion inter_subset_left)).map r.continuous) := by
      rw [FundamentalGroup.pathValue_eq_apply_mulEquivOfPath]
      rfl
    rw [h1, FundamentalGroup.pathValue_congr_fun f η _ ((l.map hκ).map c.continuous) fun t => ?_]
    · exact FundamentalGroup.pathValue_map_circle_eq_one f η hcirc (l.map hκ)
    · obtain ⟨v, ⟨hv1, hv2⟩, hv⟩ : (l t : Y) ∈ D '' {v | ‖v‖ ∈ Ioo (1 / 2 : ℝ) 1} := by
        rw [← compl_image_closedBall_inter hD]
        exact (l t).2
      have hv0 : v ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hv1
        norm_num at hv1
      show r (inclusion inter_subset_left (l t)) =
        c (planeDir ((hD.toOpenPartialHomeomorph D).symm (l t : Y)))
      rw [← hv, hD.toOpenPartialHomeomorph_left_inv]
      exact retraction_apply_eq ι hι c hc r hr hv0 hv2.le _ hv.symm
  obtain ⟨Ψ, hΨ⟩ := FundamentalGroup.exists_monoidHom_comp_map_eq_of_isOpen_union hUo hVo hUV
    hUc hVc hUVc hy₁U hy₁V φU hloops
  -- back to the base point of `S`
  have hιU : ∀ s, ι s ∈ (D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := by
    intro s hs
    have h1 : ι s ∈ (D '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := hrange ▸ mem_range_self s
    exact h1 (image_mono (closedBall_subset_ball (by norm_num)) hs)
  let ιU : C(S, ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ) :=
    ⟨fun s => ⟨ι s, hιU s⟩, ι.continuous.subtype_mk _⟩
  have hrι : r.comp ιU = ContinuousMap.id S := by
    ext s
    apply hι.injective
    exact hrι' ⟨ι s, hιU s⟩ (hrange ▸ mem_range_self s :
      ι s ∈ (D '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ)
  have : PathConnectedSpace ↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hUc
  let P : Path (ιU x₀) ⟨D ((3 / 4 : ℝ) • circlePlane 1), hy₁U⟩ :=
    PathConnectedSpace.somePath _ _
  let incl : C(↥(D '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ, Y) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨Ψ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (P.map incl.continuous)).toMonoidHom, ?_⟩
  ext g
  have e1 : FundamentalGroup.map ι x₀ g =
      FundamentalGroup.map incl (ιU x₀) (FundamentalGroup.map ιU x₀ g) :=
    FundamentalGroup.map_comp_apply incl ιU x₀ g
  have e2 : ∀ x, Ψ (FundamentalGroup.map incl ⟨D ((3 / 4 : ℝ) • circlePlane 1), hy₁U⟩ x) =
      φU x := fun x => DFunLike.congr_fun hΨ x
  show Ψ (FundamentalGroup.fundamentalGroupMulEquivOfPath (P.map incl.continuous)
    (FundamentalGroup.map ι x₀ g)) = f g
  rw [e1, ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath, e2]
  show f (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (η (r ⟨D ((3 / 4 : ℝ) • circlePlane 1), hy₁U⟩)).symm
    (FundamentalGroup.map r ⟨D ((3 / 4 : ℝ) • circlePlane 1), hy₁U⟩
      (FundamentalGroup.fundamentalGroupMulEquivOfPath P (FundamentalGroup.map ιU x₀ g)))) = f g
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, ← FundamentalGroup.map_comp_apply,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
  exact FundamentalGroup.apply_mulEquivOfPath_map_of_eq_id f (r.comp ιU) hrι _ g

/-- **Filling a disc.**  Let `D` be an open embedding of the plane into a Hausdorff space `Y`
and `ι` an embedding of a path-connected space `S` onto the complement of the open unit disc of
`D`, and let `c` be the closed curve of `S` that `ι` carries to the unit circle of `D`.  If the
images under `ι` of a set `T` of classes generate the abelianised fundamental group of `Y`, then
`T` and the class of `c` generate the abelianised fundamental group of `S`. -/
theorem closure_abelianization_eq_top_of_compl_disc {Y S : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace S] [PathConnectedSpace S]
    (D : EuclideanSpace ℝ (Fin 2) → Y) (hD : Topology.IsOpenEmbedding D)
    (ι : C(S, Y)) (hι : Topology.IsEmbedding ι) (hrange : Set.range ι = (D '' ball 0 1)ᶜ)
    (c : C(Circle, S)) (hc : ∀ z, ι (c z) = D (circlePlane z))
    (x₀ : S) (T : Set (Abelianization (FundamentalGroup S x₀)))
    (hT : Subgroup.closure (Abelianization.map (FundamentalGroup.map ι x₀) '' T) = ⊤)
    (γ : FundamentalGroup S x₀) (hγ : FundamentalGroup.RepresentsLoop γ c) :
    Subgroup.closure (T ∪ {Abelianization.of γ}) = ⊤ := by
  let f : FundamentalGroup S x₀ →* Abelianization (FundamentalGroup S x₀) ⧸
      Subgroup.closure (T ∪ {Abelianization.of γ}) :=
    (QuotientGroup.mk' (Subgroup.closure (T ∪ {Abelianization.of γ}))).comp Abelianization.of
  have hfA : ∀ g, f g = 1 ↔ Abelianization.of g ∈ Subgroup.closure (T ∪ {Abelianization.of γ}) :=
    fun g => QuotientGroup.eq_one_iff _
  have hfγ : f γ = 1 := (hfA γ).2 (Subgroup.subset_closure (Or.inr rfl))
  obtain ⟨Ψ, hΨ⟩ := exists_monoidHom_comp_map_eq_of_compl_disc D hD ι hι hrange c hc x₀ f γ hγ hfγ
  have hΨ' : ∀ g, Ψ (FundamentalGroup.map ι x₀ g) = f g := fun g => DFunLike.congr_fun hΨ g
  have hlift : Abelianization.lift Ψ = 1 := by
    refine MonoidHom.eq_of_eqOn_dense hT ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
    show Abelianization.lift Ψ (Abelianization.map (FundamentalGroup.map ι x₀)
      (Abelianization.of g)) = 1
    rw [Abelianization.map_of, Abelianization.lift_apply_of, hΨ']
    exact (hfA g).2 (Subgroup.subset_closure (Or.inl ht))
  rw [eq_top_iff]
  intro a _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  show Abelianization.of g ∈ Subgroup.closure (T ∪ {Abelianization.of γ})
  rw [← hfA, ← hΨ', ← Abelianization.lift_apply_of Ψ, hlift, MonoidHom.one_apply]

end Surface
