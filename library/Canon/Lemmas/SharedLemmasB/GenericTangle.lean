/-
Generic position and tensor products of tangles, in the two descriptions of a tangle in a box.
-/
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.SkeletonLink
import Canon.Tangle.Diagram
import Canon.Tangle.Product
import Canon.Topology.Knot.Tangle.Category

/-!
# Tangles with a skeleton and parametrised tangles: generic position and tensor products

Tangles in a box are defined twice: `Tangle X` lists its end points and runs its circles by angle,
`TangleB a c` leaves the end points unlisted and runs its circles with period `1`.  So the notions
built on them come twice as well.  Here two of these agree: a tangle is in generic position in one
description exactly when it is in the other, and so is the tensor product, which puts one tangle to
the left of another.

## Main results

* `SharedLemmasB.GenericTangle.hasGenericProjection_toTangleB_iff`,
  `SharedLemmasB.GenericTangle.isGeneric_toSkeletonTangle_iff`.
* `SharedLemmasB.GenericTangle.isTensor_toTangleB_iff`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace SharedLemmasB.GenericTangle

variable {X : TangleSkeleton} (T : Tangle X)

/-- The factor between the velocities of the two parametrisations of a component. -/
def speedFactor : X.Point → ℝ := Sum.elim (fun _ => 2 * Real.pi) fun _ => 1

/-- The factor between the velocities is positive. -/
theorem speedFactor_pos (p : X.Point) : 0 < speedFactor p := by
  rcases p with p | p
  · exact Real.two_pi_pos
  · exact one_pos

/-- The velocity of a circle at a point with a given angle. -/
theorem velocity_exp (i : Fin X.circles) (t : ℝ) :
    T.velocity (.inl (i, Circle.exp t)) = deriv (fun s => T.circ i (Circle.exp s)) t := by
  have h := deriv_comp_const_add (f := fun s => T.circ i (Circle.exp s)) t 0
  rw [add_zero] at h
  rw [← h]
  simp only [Tangle.velocity, Circle.exp_add]

/-- The points of a tangle with their velocities, in the two descriptions. -/
theorem mem_jets_toTangleB {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ T.toTangleB.jets ↔ ∃ p, j = (TangleB.tripleOfEuclid (T.toFun p),
      speedFactor p • TangleB.tripleOfEuclid (T.velocity p)) := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨i, t, rfl⟩)
    · refine ⟨.inr (i, ⟨t, ht⟩), Prod.ext rfl ?_⟩
      exact (TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff i) t).trans (one_smul ℝ _).symm
    · refine ⟨.inl (i, Circle.exp (2 * Real.pi * t)), Prod.ext rfl ?_⟩
      rw [velocity_exp]
      exact T.deriv_circ_two_pi_mul i t
  · rintro ⟨⟨i, z⟩ | ⟨i, t, ht⟩, rfl⟩
    · obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z :=
        ⟨Complex.arg z / (2 * Real.pi), by
          rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
      refine .inr ⟨i, t, Prod.ext rfl ?_⟩
      rw [velocity_exp]
      exact (T.deriv_circ_two_pi_mul i t).symm
    · refine .inl ⟨i, t, ht, Prod.ext rfl ?_⟩
      exact (one_smul ℝ _).trans (TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff i) t).symm

/-- The image of a tangle, in the two descriptions. -/
theorem mem_carrier_toTangleB {q : ℝ × ℝ × ℝ} :
    q ∈ T.toTangleB.carrier ↔ ∃ p, TangleB.tripleOfEuclid (T.toFun p) = q := by
  constructor
  · rintro (h | h)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
      exact ⟨.inr (i, ⟨t, ht⟩), rfl⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      exact ⟨.inl (i, Circle.exp (2 * Real.pi * t)), rfl⟩
  · rintro ⟨p, rfl⟩
    rcases p with ⟨i, z⟩ | ⟨i, t, ht⟩
    · refine .inr (mem_iUnion.2 ⟨i, Complex.arg z / (2 * Real.pi), ?_⟩)
      show TangleB.tripleOfEuclid (T.circ i (Circle.exp (2 * Real.pi * _))) = _
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
      rfl
    · exact .inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)

/-- **Generic projections.**  A tangle with a skeleton is in generic position exactly when the
parametrised tangle in the box with the same components is. -/
theorem hasGenericProjection_toTangleB_iff : T.toTangleB.HasGenericProjection ↔ T.IsGeneric := by
  have hproj : ∀ p q, TangleB.proj (TangleB.tripleOfEuclid (T.toFun p)) =
      TangleB.proj (TangleB.tripleOfEuclid (T.toFun q)) ↔ T.projection p = T.projection q :=
    fun _ _ => Iff.rfl
  have hinj : ∀ p q, TangleB.tripleOfEuclid (T.toFun p) = TangleB.tripleOfEuclid (T.toFun q) ↔
      p = q := fun p q => TangleB.tripleOfEuclid.injective.eq_iff.trans T.injective.eq_iff
  have hdet : ∀ p q, TangleB.det2
      (TangleB.proj (speedFactor p • TangleB.tripleOfEuclid (T.velocity p)))
      (TangleB.proj (speedFactor q • TangleB.tripleOfEuclid (T.velocity q))) =
      speedFactor p * speedFactor q *
        (T.velocity p 0 * T.velocity q 2 - T.velocity p 2 * T.velocity q 0) := fun p q => by
    simp only [TangleB.det2, TangleB.proj, TangleB.tripleOfEuclid_apply, Prod.smul_mk, smul_eq_mul]
    ring
  have hne : ∀ p : X.Point, speedFactor p ≠ 0 := fun p => (speedFactor_pos p).ne'
  have hzero : ∀ p, TangleB.proj (speedFactor p • TangleB.tripleOfEuclid (T.velocity p)) ≠ 0 ↔
      (T.velocity p 0, T.velocity p 2) ≠ 0 := fun p =>
    (show TangleB.proj (speedFactor p • TangleB.tripleOfEuclid (T.velocity p)) =
      speedFactor p • (T.velocity p 0, T.velocity p 2) from rfl) ▸ smul_ne_zero_iff_right (hne p)
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hmem : ∀ p, TangleB.tripleOfEuclid (T.toFun p) ∈ T.toTangleB.carrier := fun p =>
      (mem_carrier_toTangleB T).2 ⟨p, rfl⟩
    refine ⟨fun p => (hzero p).1 (h1 _ ((mem_jets_toTangleB T).2 ⟨p, rfl⟩)),
      fun p q r hpq hpr => ?_, fun p q hpq hp => ?_⟩
    · have := h3 _ (hmem p) _ (hmem q) _ (hmem r) ((hproj p q).2 hpq)
        ((hproj q r).2 (hpq.symm.trans hpr))
      simp only [hinj] at this
      tauto
    · have := h2 _ ((mem_jets_toTangleB T).2 ⟨p, rfl⟩) _ ((mem_jets_toTangleB T).2 ⟨q, rfl⟩)
        (fun e => hpq ((hinj p q).1 e)) ((hproj p q).2 hp)
      exact fun e => this ((hdet p q).trans (by rw [e, mul_zero]))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j hj => ?_, fun j hj j' hj' hne' hp => ?_, fun p hp q hq r hr hpq hqr => ?_⟩
    · obtain ⟨p, rfl⟩ := (mem_jets_toTangleB T).1 hj
      exact (hzero p).2 (h1 p)
    · obtain ⟨p, rfl⟩ := (mem_jets_toTangleB T).1 hj
      obtain ⟨q, rfl⟩ := (mem_jets_toTangleB T).1 hj'
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero (hne p) (hne q))
        (h3 p q (fun e => hne' (e ▸ rfl)) ((hproj p q).1 hp))
    · obtain ⟨p, rfl⟩ := (mem_carrier_toTangleB T).1 hp
      obtain ⟨q, rfl⟩ := (mem_carrier_toTangleB T).1 hq
      obtain ⟨r, rfl⟩ := (mem_carrier_toTangleB T).1 hr
      have := h2 p q r ((hproj p q).1 hpq) (((hproj p q).1 hpq).trans ((hproj q r).1 hqr))
      simp only [hinj]
      tauto

/-- Listing the end points of a parametrised tangle and forgetting the list changes nothing. -/
theorem toTangleB_toSkeletonTangle {a c : ℕ} (T : TangleB a c) :
    T.toSkeletonTangle.toTangleB = T :=
  TangleB.ext_of rfl rfl T.toTangleB_toSkeletonTangle_arc T.toTangleB_toSkeletonTangle_circle

/-- **Generic projections**, from the other side: a parametrised tangle in a box is in generic
position exactly when it is with its end points listed. -/
theorem isGeneric_toSkeletonTangle_iff {a c : ℕ} (T : TangleB a c) :
    T.toSkeletonTangle.IsGeneric ↔ T.HasGenericProjection := by
  rw [← hasGenericProjection_toTangleB_iff]
  exact (congrArg TangleB.HasGenericProjection (toTangleB_toSkeletonTangle T)).to_iff

/-- The set of pairs of a point and a positive multiple of a direction, in triples. -/
def rays (A : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ a ∈ A, ∃ k : ℝ, 0 < k ∧ q = (TangleB.tripleOfEuclid a.1, k • TangleB.tripleOfEuclid a.2)}

/-- The directions of a tangle are unit vectors. -/
theorem norm_of_mem_orientedImage {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ T.orientedImage) : ‖q.2‖ = 1 := by
  rcases hq with h | h
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    exact norm_smul_inv_norm (T.circ_deriv_ne_zero i t)
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
    exact norm_smul_inv_norm (T.arc_deriv_ne_zero i t ht)

/-- The oriented image, in the two descriptions. -/
theorem orientedCarrier_toTangleB : T.toTangleB.orientedCarrier = rays T.orientedImage := by
  have hs : ∀ (d : EuclideanSpace ℝ (Fin 3)) (c : ℝ), c • TangleB.tripleOfEuclid d =
      (c * ‖d‖) • TangleB.tripleOfEuclid (‖d‖⁻¹ • d) := fun d c => by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hd), mul_one]
  ext q
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨i, t, k, hk, rfl⟩)
    · refine ⟨_, .inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩), k * ‖deriv (T.arc i) t‖,
        mul_pos hk (norm_pos_iff.2 (T.arc_deriv_ne_zero i t ht)), Prod.ext rfl ?_⟩
      exact (congrArg (k • ·) (TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff i) t)).trans
        (hs _ _)
    · refine ⟨_, .inl (mem_iUnion.2 ⟨i, 2 * Real.pi * t, rfl⟩),
        k * (2 * Real.pi) * ‖deriv (fun s => T.circ i (Circle.exp s)) (2 * Real.pi * t)‖,
        mul_pos (mul_pos hk Real.two_pi_pos) (norm_pos_iff.2 (T.circ_deriv_ne_zero i _)),
        Prod.ext rfl ?_⟩
      exact ((congrArg (k • ·) (T.deriv_circ_two_pi_mul i t)).trans (smul_smul _ _ _)).trans
        (hs _ _)
  · rintro ⟨a, ha | ha, k, hk, rfl⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 ha
      have hd := norm_pos_iff.2 (T.circ_deriv_ne_zero i t)
      have ht : 2 * Real.pi * (t / (2 * Real.pi)) = t := mul_div_cancel₀ _ Real.two_pi_pos.ne'
      refine .inr ⟨i, t / (2 * Real.pi),
        k / (2 * Real.pi * ‖deriv (fun s => T.circ i (Circle.exp s)) t‖),
        div_pos hk (mul_pos Real.two_pi_pos hd), Prod.ext ?_ ?_⟩
      · show _ = TangleB.tripleOfEuclid (T.circ i (Circle.exp (2 * Real.pi * _)))
        rw [ht]
        rfl
      · refine .trans ?_ (((congrArg _ (T.deriv_circ_two_pi_mul i _)).trans
          (smul_smul _ _ _)).trans (hs _ _)).symm
        rw [ht, mul_assoc, div_mul_cancel₀ _ (mul_pos Real.two_pi_pos hd).ne']
        rfl
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 ha
      have hd := norm_pos_iff.2 (T.arc_deriv_ne_zero i t ht)
      refine .inl ⟨i, t, ht, k / ‖deriv (T.arc i) t‖, div_pos hk hd, Prod.ext rfl ?_⟩
      refine .trans ?_ (((congrArg _ (TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff i) t)).trans
        (hs _ _)).symm)
      rw [div_mul_cancel₀ _ hd.ne']
      rfl

/-- A set of points with unit vectors is determined by its rays. -/
theorem rays_injOn {A B : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (hA : ∀ q ∈ A, ‖q.2‖ = 1) (hB : ∀ q ∈ B, ‖q.2‖ = 1) (h : rays A = rays B) : A = B := by
  have key : ∀ {A B : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))},
      (∀ q ∈ A, ‖q.2‖ = 1) → (∀ q ∈ B, ‖q.2‖ = 1) → rays A ⊆ rays B → A ⊆ B := by
    intro A B hA hB h q hq
    obtain ⟨b, hb, k, hk, e⟩ := h ⟨q, hq, 1, one_pos, rfl⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e3 : q.2 = k • b.2 := TangleB.tripleOfEuclid.injective (by
      rw [map_smul, ← e2, one_smul])
    have : k = 1 := by
      have := congrArg norm e3
      rwa [hA q hq, norm_smul, hB b hb, mul_one, Real.norm_of_nonneg hk.le, eq_comm] at this
    rw [this, one_smul] at e3
    exact Prod.ext (TangleB.tripleOfEuclid.injective e1) e3 ▸ hb
  exact (key hA hB h.le).antisymm (key hB hA h.ge)

/-- **Tensor products.**  One tangle with a skeleton stands to the left of another in a third
exactly when this is so for the parametrised tangles in boxes. -/
theorem isTensor_toTangleB_iff {X₁ X₂ : TangleSkeleton} (T₁ : Tangle X₁) (T₂ : Tangle X₂) :
    T₁.toTangleB.IsTensor T₂.toTangleB T.toTangleB ↔ T₁.IsTensor T₂ T := by
  have hu : rays (T₁.orientedImage ∪
      (fun q => (q.1 + !₂[T₁.width, 0, 0], q.2)) '' T₂.orientedImage) =
      rays T₁.orientedImage ∪
        (fun q => (q.1 + (T₁.width, 0, 0), q.2)) '' rays T₂.orientedImage := by
    ext q
    constructor
    · rintro ⟨_, ha | ⟨b, hb, rfl⟩, k, hk, rfl⟩
      · exact .inl ⟨_, ha, k, hk, rfl⟩
      · refine .inr ⟨_, ⟨b, hb, k, hk, rfl⟩, Prod.ext ?_ rfl⟩
        simp [TangleB.tripleOfEuclid_vec]
    · rintro (⟨a, ha, k, hk, rfl⟩ | ⟨_, ⟨b, hb, k, hk, rfl⟩, rfl⟩)
      · exact ⟨a, .inl ha, k, hk, rfl⟩
      · refine ⟨_, .inr ⟨b, hb, rfl⟩, k, hk, Prod.ext ?_ rfl⟩
        simp [TangleB.tripleOfEuclid_vec]
  have hw : ∀ q ∈ T₁.orientedImage ∪
      (fun q => (q.1 + !₂[T₁.width, 0, 0], q.2)) '' T₂.orientedImage, ‖q.2‖ = 1 := by
    rintro _ (h | ⟨q, h, rfl⟩)
    · exact norm_of_mem_orientedImage T₁ h
    · exact norm_of_mem_orientedImage T₂ (q := q) h
  have he : T.toTangleB.orientedCarrier = T₁.toTangleB.orientedCarrier ∪
      (fun q => (q.1 + (T₁.width, 0, 0), q.2)) '' T₂.toTangleB.orientedCarrier ↔
      T.orientedImage = T₁.orientedImage ∪
        (fun q => (q.1 + !₂[T₁.width, 0, 0], q.2)) '' T₂.orientedImage := by
    rw [orientedCarrier_toTangleB, orientedCarrier_toTangleB, orientedCarrier_toTangleB, ← hu]
    exact ⟨rays_injOn (fun q => norm_of_mem_orientedImage T) hw, fun h => h ▸ rfl⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2.symm, h1.symm.trans h2.symm, h3, he.1 h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1.trans h2.symm, h1.symm, h3, he.2 h4⟩

end SharedLemmasB.GenericTangle
