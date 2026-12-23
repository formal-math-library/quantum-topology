import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.TimeChange
import Canon.Published5.SpectrumCollapse

/-!
# Between the two collapse maps

A point of the Thom space of planes goes to an affine plane, moved by a vector that depends on the
coordinate of loops. The coordinates between the two give a homotopy of collapse maps.

## Main definitions

* `Links5.SubmanifoldSpace.mixCollapse`: the homotopy of collapse maps.
-/

open Set Filter Bundle CobordismProgram CobordismProgram.MadsenTillmann Metric Published5
open scoped Topology unitInterval

noncomputable section

namespace Links5.SubmanifoldSpace

section Vectors

variable {n : ℕ}

/-- A vector with the position in each coordinate changed. -/
def mixVector (u : I) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => mixPosition u (x i)

/-- The mixed vector depends continuously on the time and the vector. -/
theorem continuous_mixVector :
    Continuous fun p : I × EuclideanSpace ℝ (Fin n) => mixVector p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_mixPosition.comp
    (continuous_fst.prodMk ((PiLp.continuous_apply 2 _ i).comp continuous_snd)))

/-- Mixing does not shorten a vector. -/
theorem norm_le_norm_mixVector (u : I) (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ ‖mixVector u x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_mixPosition (mul_self_nonneg (x i)) u
  change x i ^ 2 ≤ mixPosition u (x i) ^ 2
  nlinarith [sq_nonneg (mixPosition u (x i) - x i)]

/-- The changes of positions, extended by infinity, are jointly continuous in the parameter and the
point. -/
theorem continuous_onePointMap_mixVector :
    Continuous fun p : I × OnePoint (EuclideanSpace ℝ (Fin n)) =>
      OnePoint.map (mixVector p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨u, a⟩ => ?_
  cases a with
  | infty =>
    rw [ContinuousAt, OnePoint.map_infty, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
    have hB := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    filter_upwards [continuous_snd.continuousAt.eventually
      ((OnePoint.isOpen_compl_image_coe.2 ⟨hB.isClosed, hB⟩).mem_nhds
        (mem_compl OnePoint.infty_notMem_image_coe))] with p hp
    obtain ⟨u, a⟩ := p
    cases a with
    | infty => exact .inr rfl
    | coe x =>
      exact .inl ⟨_, fun h => hp ⟨x, mem_closedBall_zero_iff.2
        ((norm_le_norm_mixVector u x).trans (hR _ h)), rfl⟩, rfl⟩
  | coe x =>
    refine ((Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
      (x := ((u, x) : I × EuclideanSpace ℝ (Fin n)))).1 ?_
    exact (OnePoint.continuous_coe.comp continuous_mixVector).continuousAt

end Vectors

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (n : ℕ)

/-- The affine plane of a point of the disc bundle in a coordinate between the two. -/
def mixDisc (p : I × Disc θ n) : ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d
    (EuclideanSpace ℝ (Fin n)) :=
  (planeManifold θ n ⟨p.2.1.1, p.2.2.1⟩).translate
    ((discCoordinate p.2.1.2).map (mixVector p.1))

variable {θ n}

/-- The points of the mixed collapse. -/
theorem mem_mixDisc {p : I × Disc θ n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (mixDisc θ n p).manifold.1 ↔
      ‖p.2.1.2‖ < 1 ∧ x - mixVector p.1 (ballPoint p.2.1.2) ∈ thetaPlane θ n p.2.1.1 := by
  rw [mixDisc, discCoordinate]
  split_ifs with h
  · exact (and_iff_right h).symm
  · exact ⟨fun hx => hx.elim, fun hx => (h hx.1).elim⟩

/-- The mixed collapse depends continuously on the time and the point of the disc bundle. -/
theorem continuous_mixDisc : Continuous (mixDisc θ n) := by
  have hv : Continuous fun p : I × Disc θ n => p.2.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  refine continuous_translate_planeManifold θ n continuous_snd
    (continuous_onePointMap_mixVector.comp (continuous_fst.prodMk
      (continuous_discCoordinate.comp hv))) fun p hp R => ?_
  filter_upwards [hv.continuousAt.eventually (eventually_lt_inner_discCoordinate
    (Option.map_eq_none_iff.1 hp) p.2.2.2.2 R)] with q hq u hu
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hu
  refine (hq x hx).trans_le ?_
  obtain ⟨-, hx⟩ := Option.ite_none_right_eq_some.1 hx
  obtain rfl : ballPoint q.2.1.2 = x := Option.some_injective _ hx
  have h0 (i) : 0 ≤ q.2.1.2 i * ballPoint q.2.1.2 i := by
    rw [mul_ballPoint_eq]
    positivity
  simp only [PiLp.inner_apply]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_mixPosition (h0 i) _

/-- The mixed collapse of a vector on the sphere is empty. -/
theorem mixDisc_eq_empty {p : I × Disc θ n} (hp : ‖p.2.1.2‖ = 1) : mixDisc θ n p = .empty := by
  rw [mixDisc, discCoordinate, if_neg hp.not_lt]
  rfl

variable (θ n)

/-- The collapse map of a coordinate between the two. -/
def mixCollapse : C(I × ThomSpace θ n, ManifoldSpace (EuclideanSpace ℝ (Fin d))
    (TangentialFibre θ) d (EuclideanSpace ℝ (Fin n))) where
  toFun p := Quot.lift (Sum.elim (fun z => mixDisc θ n (p.1, z)) fun _ => .empty) (by
    rintro _ _ ⟨z, rfl, rfl, hz⟩
    exact mixDisc_eq_empty (p := (p.1, z)) hz) p.2
  continuous_toFun := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    have h : Continuous (Sum.elim (mixDisc θ n) (fun _ : I × Unit => .empty) ∘
        Homeomorph.prodSumDistrib) :=
      (continuous_mixDisc.sumElim continuous_const).comp (Homeomorph.continuous _)
    refine h.congr ?_
    rintro ⟨t, p | u⟩ <;> rfl

variable {θ n}

/-- The first of the collapse maps. -/
theorem mixCollapse_zero (z : ThomSpace θ n) : mixCollapse θ n (0, z) = thomManifold θ n z := by
  have h : ∀ a : OnePoint (EuclideanSpace ℝ (Fin n)), a.map (mixVector 0) = a := fun a => by
    cases a with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (PiLp.ext fun i => mixPosition_zero (x i))
  induction z using Quot.ind with
  | mk z =>
    rcases z with p | _
    · exact congrArg (fun a => (planeManifold θ n ⟨p.1.1, p.2.1⟩).translate a) (h _)
    · rfl

/-- A raised vector of length less than one has length less than one. -/
theorem norm_raiseVector_lt_one {t : I} (ht : (t : ℝ) ∈ Ioo 0 1) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ < 1) : ‖raiseVector t v‖ < 1 := by
  refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
  have h1 : ‖v‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hv two_ne_zero
  rw [norm_raiseVector_sq]
  nlinarith [mul_pos ht.1 (sub_pos.2 ht.2)]

/-- Raising moves the affine plane along the last axis. -/
theorem mixDisc_raise (u : I) {p : Disc θ n} (hp : ‖p.1.2‖ < 1) (c : ℝ) :
    mixDisc θ (n + 1) (u, raise θ (unitInterval.sigmoid c) p) =
      (stabilise _ _ d n (mixDisc θ n (u, p))).translate (lastAxis n (mixPosition u c)) := by
  have hr : ‖(raise θ (unitInterval.sigmoid c) p).1.2‖ < 1 :=
    norm_raiseVector_lt_one (sigmoid_mem_Ioo c) hp
  have hv : mixVector u (addLast n (ballPoint p.1.2) + EuclideanSpace.single (Fin.last n) c) =
      addLast n (mixVector u (ballPoint p.1.2)) +
        EuclideanSpace.single (Fin.last n) (mixPosition u c) := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [mixVector]
  rw [mixDisc, mixDisc, discCoordinate, discCoordinate, if_pos hp, if_pos hr]
  change _ = (ManifoldSpace.push _ _ (dropLast_addLast n) ((planeManifold θ n _).translate
    (mixVector u (ballPoint p.1.2)))).translate
      (EuclideanSpace.single (Fin.last n) (mixPosition u c) : EuclideanSpace ℝ (Fin (n + 1)))
  rw [ManifoldSpace.push_translate]
  change _ = ((stabilise _ _ d n _).translate _).translate _
  rw [stabilise_planeManifold, ManifoldSpace.translate_translate, ← hv, ← ballPoint_raiseVector]
  rfl

end Links5.SubmanifoldSpace
