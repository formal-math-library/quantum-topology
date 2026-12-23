import Canon.Lemmas.Topology.TorusChain.Smooth
import Canon.Lemmas.Surface.HoledTorus
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeUnion

/-!
# The genus of a chain of tori

The chain `StandardSurface.ChainSpace (g + 1)` of `g + 1` tori is a closed surface of genus
`g + 1`.

For `g + 1` tori, cut every neck along its middle circle, of radius `1 / 2` about the centres of
the removed discs.  What is left of torus `k`, its core, is the torus without one or two open
discs, a surface of type `(1, 1, 0)` or `(1, 2, 0)`.  The cores of the tori `0, …, j` are glued
to the next one along one circle, so by `Surface.IsOfType.union_of_inter_eq_range` their union
has type `(j + 1, 1, 0)` for `j < g`, and the whole chain has type `(g + 1, 0, 0)`.

## Main results

* `StandardSurface.TorusChain.Genus.isOfType_succ`: the chain of `g + 1` tori has type
  `(g + 1, 0, 0)`.
-/

open Set Metric Topology Function Real StandardSurface

noncomputable section

namespace StandardSurface.TorusChain.Genus

/-- The plane mapped onto the open disc of radius `1`, the closed unit disc going to the closed
disc of radius `1 / 2`. -/
def shrink (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (1 + ‖v‖)⁻¹ • v

/-- The inverse of `shrink`. -/
def stretch (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (1 - ‖w‖)⁻¹ • w

/-- The norm of a shrunk vector. -/
theorem norm_shrink (v : EuclideanSpace ℝ (Fin 2)) : ‖shrink v‖ = ‖v‖ / (1 + ‖v‖) := by
  rw [shrink, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]

/-- Shrinking lands in the open unit disc. -/
theorem norm_shrink_lt_one (v : EuclideanSpace ℝ (Fin 2)) : ‖shrink v‖ < 1 := by
  rw [norm_shrink, div_lt_one (by positivity)]
  linarith

/-- `stretch` undoes `shrink`. -/
theorem stretch_shrink (v : EuclideanSpace ℝ (Fin 2)) : stretch (shrink v) = v := by
  rw [stretch, norm_shrink, shrink, smul_smul]
  have h : (1 - ‖v‖ / (1 + ‖v‖))⁻¹ * (1 + ‖v‖)⁻¹ = 1 := by field_simp; ring
  rw [h, one_smul]

/-- `shrink` undoes `stretch` on the open unit disc. -/
theorem shrink_stretch {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ < 1) :
    shrink (stretch w) = w := by
  have h1 : 0 < 1 - ‖w‖ := by linarith
  rw [shrink, stretch, smul_smul, norm_smul, norm_inv, Real.norm_of_nonneg h1.le]
  have h : (1 + (1 - ‖w‖)⁻¹ * ‖w‖)⁻¹ * (1 - ‖w‖)⁻¹ = 1 := by field_simp; ring
  rw [h, one_smul]

/-- The two angles of a point of the torus, as a vector of the plane. -/
def angles (p : Circle × Circle) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Complex.arg (p.1 : ℂ), Complex.arg (p.2 : ℂ)]

/-- The squared length of the angles is the squared distance to `(1, 1)`. -/
theorem norm_angles_sq (p : Circle × Circle) : ‖angles p‖ ^ 2 = distSqOne p := by
  simp [angles, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, distSqOne]

/-- The point with the given angles. -/
def point (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (Circle.exp (v 0), Circle.exp (v 1))

/-- In the open unit disc the angles of a point are the given ones. -/
theorem angles_point {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 1) : angles (point v) = v := by
  have h : ∀ i, |v i| < π := fun i =>
    ((PiLp.norm_apply_le v i).trans_lt hv).trans Topo.one_lt_pi'
  ext i
  fin_cases i
  · simpa [angles, point] using Topo.arg_exp_of_abs_lt (h 0)
  · simpa [angles, point] using Topo.arg_exp_of_abs_lt (h 1)

/-- The point with the angles of `p` is `p`. -/
theorem point_angles (p : Circle × Circle) : point (angles p) = p := by
  simp [angles, point]

/-- The distance to a centre `c`, squared. -/
def distSqTo (c p : Circle × Circle) : ℝ := distSqOne (c⁻¹ * p)

/-- The centre `(1, 1)` gives `distSqOne`. -/
theorem distSqTo_one (p : Circle × Circle) : distSqTo 1 p = distSqOne p := by
  rw [distSqTo, inv_one, one_mul]

/-- The centre `(-1, 1)` gives `distSqNegOne`. -/
theorem distSqTo_negOne (p : Circle × Circle) : distSqTo (-1, 1) p = distSqNegOne p := by
  simp [distSqTo, distSqOne, distSqNegOne]

/-- The disc chart about `c`: the plane onto the open disc of radius `1` about `c`. -/
def disc (c : Circle × Circle) (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  c * point (shrink v)

/-- The squared distance of a point of the disc chart from its centre. -/
theorem distSqTo_disc (c : Circle × Circle) (v : EuclideanSpace ℝ (Fin 2)) :
    distSqTo c (disc c v) = (‖v‖ / (1 + ‖v‖)) ^ 2 := by
  rw [distSqTo, disc, inv_mul_cancel_left, ← norm_angles_sq,
    angles_point (norm_shrink_lt_one v), norm_shrink]

/-- The disc chart is continuous. -/
theorem continuous_disc (c : Circle × Circle) : Continuous (disc c) := by
  have hs : Continuous shrink :=
    ((continuous_const.add continuous_norm).inv₀ fun v =>
      ne_of_gt (show 0 < 1 + ‖v‖ by positivity)).smul continuous_id
  have hi : ∀ i, Continuous fun v => Circle.exp (shrink v i) := fun i =>
    Circle.exp.continuous.comp ((PiLp.continuous_apply 2 _ i).comp hs)
  exact continuous_const.mul ((hi 0).prodMk (hi 1))

/-- The inverse of the disc chart. -/
def discInv (c p : Circle × Circle) : EuclideanSpace ℝ (Fin 2) := stretch (angles (c⁻¹ * p))

/-- `discInv` undoes the disc chart. -/
theorem discInv_disc (c : Circle × Circle) (v : EuclideanSpace ℝ (Fin 2)) :
    discInv c (disc c v) = v := by
  rw [discInv, disc, inv_mul_cancel_left, angles_point (norm_shrink_lt_one v), stretch_shrink]

/-- The disc chart undoes `discInv` within distance `1` of the centre. -/
theorem disc_discInv {c p : Circle × Circle} (hp : distSqTo c p < 1) :
    disc c (discInv c p) = p := by
  have h : ‖angles (c⁻¹ * p)‖ < 1 := by
    rw [distSqTo, ← norm_angles_sq] at hp
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 hp
  rw [disc, discInv, shrink_stretch h, point_angles, mul_inv_cancel_left]

/-- The squared distance to a centre is continuous. -/
theorem continuous_distSqTo (c : Circle × Circle) : Continuous (distSqTo c) :=
  Topo.continuous_distSqOne.comp (continuous_const_mul _)

/-- The disc chart is an open embedding. -/
theorem isOpenEmbedding_disc (c : Circle × Circle) : IsOpenEmbedding (disc c) := by
  refine Surface.isOpenEmbedding_of_continuousOn_leftInverse
    (g := discInv c) (W := {p | distSqTo c p < 1})
    (isOpen_lt (continuous_distSqTo c) continuous_const) (continuous_disc c) ?_
    (fun v => ?_) (discInv_disc c) fun p hp => disc_discInv hp
  · intro p hp
    have hp' : distSqTo c p < 1 := hp
    rw [distSqTo] at hp'
    have hn : ‖angles (c⁻¹ * p)‖ < 1 := by
      rw [← norm_angles_sq] at hp'
      exact (sq_lt_one_iff₀ (norm_nonneg _)).1 hp'
    have ha : ContinuousAt (fun q => angles (c⁻¹ * q)) p := by
      unfold angles
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
      fin_cases i
      · exact Topo.continuousAt_arg_comp (by fun_prop) (Circle.coe_ne_zero _)
          (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hp')
      · exact Topo.continuousAt_arg_comp (by fun_prop) (Circle.coe_ne_zero _)
          (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hp')
    refine ContinuousAt.continuousWithinAt ?_
    unfold discInv stretch
    exact ((continuousAt_const.sub ha.norm).inv₀
      (ne_of_gt (show 0 < 1 - ‖angles (c⁻¹ * p)‖ by linarith))).smul ha
  · show distSqTo c (disc c v) < 1
    rw [distSqTo_disc]
    have h := norm_shrink_lt_one v
    rw [norm_shrink] at h
    exact (sq_lt_one_iff₀ (by positivity)).2 h

/-- `(t / (1 + t)) ^ 2 < 1 / 4` exactly for `t < 1`, for `0 ≤ t`. -/
theorem sq_div_lt_iff {t : ℝ} (ht : 0 ≤ t) : (t / (1 + t)) ^ 2 < 1 / 4 ↔ t < 1 := by
  rw [div_pow, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- `1 / 4 < (t / (1 + t)) ^ 2` exactly for `1 < t`, for `0 ≤ t`. -/
theorem lt_sq_div_iff {t : ℝ} (ht : 0 ≤ t) : 1 / 4 < (t / (1 + t)) ^ 2 ↔ 1 < t := by
  rw [div_pow, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- The open unit disc goes onto the open disc of radius `1 / 2`. -/
theorem image_disc_ball (c : Circle × Circle) :
    disc c '' ball 0 1 = {p | distSqTo c p < 1 / 4} := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    show distSqTo c (disc c v) < 1 / 4
    rw [distSqTo_disc, sq_div_lt_iff (norm_nonneg v)]
    exact mem_ball_zero_iff.1 hv
  · intro hp
    have hp' : distSqTo c p < 1 / 4 := hp
    have h := disc_discInv (c := c) (p := p) (by linarith)
    refine ⟨_, mem_ball_zero_iff.2 ?_, h⟩
    rw [← sq_div_lt_iff (norm_nonneg _), ← distSqTo_disc c, h]
    exact hp'

/-- The torus minus open discs of radius `1 / 2` about centres that are far apart has type
`(1, m, 0)`, `m` the number of discs. -/
theorem isOfType_compl_discs {m : ℕ} (c : Fin m → Circle × Circle)
    (hc : Pairwise fun i j => ∀ p, distSqTo (c i) p < 1 → ¬distSqTo (c j) p < 1) :
    Surface.IsOfType ↥{p : Circle × Circle | ∀ j, 1 / 4 ≤ distSqTo (c j) p} 1 m 0 := by
  classical
  have hlt : ∀ (i : Fin m) (v : EuclideanSpace ℝ (Fin 2)),
      distSqTo (c i) (disc (c i) v) < 1 := fun i v => by
    have h := norm_shrink_lt_one v
    rw [norm_shrink] at h
    rw [distSqTo_disc]
    exact (sq_lt_one_iff₀ (by positivity)).2 h
  refine ⟨fun j => Surface.torusHomeomorphStandard ∘ disc (c j), ∅,
    fun j => Surface.torusHomeomorphStandard.isOpenEmbedding.comp (isOpenEmbedding_disc _),
    fun i j hij => ?_, by simp, rfl, ⟨Surface.torusHomeomorphStandard.subtype fun p => ?_⟩⟩
  · show Disjoint _ _
    rw [disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, hw⟩
    have h := Surface.torusHomeomorphStandard.injective hw
    exact hc hij _ (hlt i v) (h ▸ hlt j w)
  · simp only [Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion, image_comp,
      Surface.torusHomeomorphStandard.injective.mem_set_image, image_disc_ball, mem_ofPred_eq,
      not_exists, not_lt]

variable {g : ℕ}

/-- The core of torus `k` among `g + 1` is a torus with one hole for each neighbour. -/
theorem isOfType_coreRegion (k : Fin (g + 1)) :
    Surface.IsOfType ↥(Topo.coreRegion (g + 1) k) 1
      ((if k.val < g then 1 else 0) + (if 0 < k.val then 1 else 0)) 0 := by
  have hmem : ∀ p, p ∈ Topo.coreRegion (g + 1) k ↔
      (k.val < g → 1 / 4 ≤ distSqOne p) ∧ (0 < k.val → 1 / 4 ≤ distSqNegOne p) := fun p => by
    simp [Topo.coreRegion, chainLength]
  rcases Nat.eq_zero_or_pos k.val with h0 | h0 <;>
    rcases Nat.lt_or_ge k.val g with hg | hg
  · rw [if_pos hg, if_neg (by omega)]
    refine (isOfType_compl_discs ![1] Subsingleton.pairwise).of_homeomorph
      (Homeomorph.setCongr ?_)
    ext p
    simp [hmem, h0, show 0 < g by omega, distSqTo_one]
  · rw [if_neg (by omega), if_neg (by omega)]
    refine (isOfType_compl_discs ![] Subsingleton.pairwise).of_homeomorph
      (Homeomorph.setCongr ?_)
    ext p
    simp [hmem, h0, show ¬0 < g by omega]
  · rw [if_pos hg, if_pos h0]
    refine (isOfType_compl_discs ![1, (-1, 1)] ?_).of_homeomorph (Homeomorph.setCongr ?_)
    · intro i j hij p
      fin_cases i <;> fin_cases j <;> simp_all [distSqTo_one, distSqTo_negOne] <;>
        intro h <;> by_contra hn
      · exact Topo.not_near_both p h (by linarith)
      · exact Topo.not_near_both p (by linarith) h
    · ext p
      simp [hmem, hg, h0, distSqTo_one, distSqTo_negOne, Fin.forall_fin_two]
  · rw [if_neg (by omega), if_pos h0]
    refine (isOfType_compl_discs ![(-1, 1)] Subsingleton.pairwise).of_homeomorph
      (Homeomorph.setCongr ?_)
    ext p
    simp [hmem, show ¬k.val < g by omega, h0, distSqTo_negOne]

/-- The inclusion of the core of torus `k` in the chain. -/
def coreMap (k : Fin (g + 1)) (p : ↥(Topo.coreRegion (g + 1) k)) : ChainSpace (g + 1) :=
  Topo.pieceMap (g := g + 1) k (inclusion (Topo.coreRegion_subset (g + 1) k) p)

/-- The core of torus `k` in the chain. -/
def core (g : ℕ) (k : Fin (g + 1)) : Set (ChainSpace (g + 1)) := range (coreMap k)

/-- The inclusion of a core is an embedding. -/
theorem isEmbedding_coreMap (k : Fin (g + 1)) : IsEmbedding (coreMap k) :=
  (Topo.pieceEmb (g + 1) k).isEmbedding.comp (IsEmbedding.inclusion _)

/-- A point of the annulus of torus `k` lies in the core of that torus outside the middle circle
and in the next core inside it. -/
theorem mem_core_iff {i k : Fin (g + 1)} (hk : k.val < g) {p : Circle × Circle}
    (hp : Topo.Ann p) :
    TorusChain.mk (g := g + 1) k p ∈ core g i ↔
      (i = k ∧ 1 / 4 ≤ distSqOne p) ∨ (i.val = k.val + 1 ∧ distSqOne p ≤ 1 / 4) := by
  have hp0 : 0 < distSqOne p := by linarith [hp.1]
  have hr : p ∈ chainRegion (g + 1) k :=
    Topo.mem_region_of_ann (g := g + 1) k (by simp only [chainLength]; omega) hp
  have e : TorusChain.mk (g := g + 1) k p =
      Quot.mk _ (⟨(k, p), hr⟩ : ChainPiece (g + 1)) := dif_pos hr
  rw [e]
  constructor
  · rintro ⟨⟨q, hq⟩, h⟩
    change Quot.mk _ (⟨(i, q), _⟩ : ChainPiece (g + 1)) = _ at h
    rcases Topo.mk_eq_mk_iff.1 h with h | h | h
    · have hi : i = k := congrArg (fun a : ChainPiece (g + 1) => a.1.1) h
      have hqp : q = p := congrArg (fun a : ChainPiece (g + 1) => a.1.2) h
      subst hqp
      subst hi
      exact Or.inl ⟨rfl, (hq.1 (by simp only [chainLength]; omega)).2 (Nat.succ_ne_zero g)⟩
    · have hn := Topo.annNeg_neckMap (Topo.Neck.ann h)
      rw [← h.2.2.2] at hn
      exact (Topo.not_near_both p hp.2 hn.2).elim
    · have hi : i.val = k.val + 1 := h.1
      have hqe : q = neckMap p := h.2.2.2
      have h4 := (hq.2 (show 0 < i.val by omega)).2 (Nat.succ_ne_zero g)
      rw [hqe, Topo.distSqNegOne_neckMap hp, le_div_iff₀ (by positivity)] at h4
      exact Or.inr ⟨hi, by linarith⟩
  · rintro (⟨rfl, h⟩ | ⟨hi, h⟩)
    · refine ⟨⟨p, fun _ => ⟨fun h0 => (Nat.succ_ne_zero g h0).elim, fun _ => h⟩,
        fun _ => ⟨fun h0 => (Nat.succ_ne_zero g h0).elim, fun _ => ?_⟩⟩, rfl⟩
      by_contra hn
      exact Topo.not_near_both p hp.2 (by linarith)
    · have hn := Topo.annNeg_neckMap hp
      refine ⟨⟨neckMap p, fun _ => ⟨fun h0 => (Nat.succ_ne_zero g h0).elim, fun _ => ?_⟩,
        fun _ => ⟨fun h0 => (Nat.succ_ne_zero g h0).elim, fun _ => ?_⟩⟩,
        (Quot.sound ⟨hi, hp.1, hp.2, rfl⟩).symm⟩
      · by_contra hc
        exact Topo.not_near_both _ (by linarith) hn.2
      · rw [Topo.distSqNegOne_neckMap hp]
        exact Topo.le_inv16 hp0 h

/-- The union of the cores of the tori `0, …, j`. -/
def upTo (g j : ℕ) : Set (ChainSpace (g + 1)) := ⋃ k : {k : Fin (g + 1) // k.val ≤ j}, core g k

/-- A neck, read in the plane: the disc chart about `(1, 1)` of torus `k`. -/
def neckChart (k : Fin (g + 1)) (v : EuclideanSpace ℝ (Fin 2)) : ChainSpace (g + 1) :=
  TorusChain.mk (g := g + 1) k (disc 1 v)

/-- For `1 / 3 < ‖v‖` the chart of a neck stays in the annulus. -/
theorem ann_disc {v : EuclideanSpace ℝ (Fin 2)} (hv : 1 / 3 < ‖v‖) : Topo.Ann (disc 1 v) := by
  rw [Topo.Ann, ← distSqTo_one, distSqTo_disc, div_pow]
  have h0 : (0 : ℝ) < (1 + ‖v‖) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ h0]
    nlinarith
  · rw [div_lt_one h0]
    nlinarith [norm_nonneg v]

/-- The chart of a neck is continuous near its middle circle. -/
theorem continuousAt_neckChart {k : Fin (g + 1)} (hk : k.val < g)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : 1 / 3 < ‖v‖) : ContinuousAt (neckChart k) v := by
  have hR : IsOpen {w : EuclideanSpace ℝ (Fin 2) | 1 / 3 < ‖w‖} :=
    isOpen_lt continuous_const continuous_norm
  refine ContinuousOn.continuousAt ?_ (hR.mem_nhds hv)
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem : ∀ w : {w : EuclideanSpace ℝ (Fin 2) | 1 / 3 < ‖w‖},
      disc 1 w.1 ∈ chainRegion (g + 1) k := fun w =>
    Topo.mem_region_of_ann (g := g + 1) k (by simp only [chainLength]; omega) (ann_disc w.2)
  refine (((Topo.pieceEmb (g + 1) k).continuous).comp
    (((continuous_disc 1).comp continuous_subtype_val).subtype_mk hmem)).congr fun w => ?_
  have e : TorusChain.mk (g := g + 1) k (disc 1 w.1) =
      Quot.mk _ (⟨(k, disc 1 w.1), hmem w⟩ : ChainPiece (g + 1)) := dif_pos (hmem w)
  exact e.symm

/-- The middle circle of the neck after torus `k`. -/
def middle (k : Fin (g + 1)) (z : Circle) : ChainSpace (g + 1) :=
  neckChart k (Surface.circlePlane z)

/-- A point at radius `‖v‖` in the chart of a neck lies in the core of torus `k` for `1 ≤ ‖v‖`
and in the next one for `‖v‖ ≤ 1`. -/
theorem neckChart_mem_core_iff {i k : Fin (g + 1)} (hk : k.val < g)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : 1 / 3 < ‖v‖) :
    neckChart k v ∈ core g i ↔ (i = k ∧ 1 ≤ ‖v‖) ∨ (i.val = k.val + 1 ∧ ‖v‖ ≤ 1) := by
  rw [neckChart, mem_core_iff hk (ann_disc hv), ← distSqTo_one, distSqTo_disc, ← not_lt,
    sq_div_lt_iff (norm_nonneg v), not_lt]
  have h : (‖v‖ / (1 + ‖v‖)) ^ 2 ≤ 1 / 4 ↔ ‖v‖ ≤ 1 := by
    rw [← not_lt, lt_sq_div_iff (norm_nonneg v), not_lt]
  rw [h]

/-- Every point of the chain lies in some core. -/
theorem upTo_last : upTo g g = univ := by
  refine eq_univ_of_forall fun u => ?_
  obtain ⟨a, rfl⟩ := Quot.exists_rep u
  obtain ⟨⟨⟨k, q⟩, hq⟩, hb, he⟩ := Topo.exists_core_rep a
  exact mem_iUnion.2 ⟨⟨k, Nat.lt_succ_iff.1 k.isLt⟩, ⟨q, hb⟩, he⟩

/-- The union of one more core. -/
theorem upTo_succ {j : ℕ} (h : j + 1 < g + 1) :
    upTo g (j + 1) = upTo g j ∪ core g ⟨j + 1, h⟩ := by
  ext x
  simp only [upTo, mem_union, mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨k, hk, hx⟩
    rcases hk.lt_or_eq with hk | hk
    · exact Or.inl ⟨k, Nat.lt_succ_iff.1 hk, hx⟩
    · have hk' : k = ⟨j + 1, h⟩ := Fin.ext hk
      exact Or.inr (hk' ▸ hx)
  · rintro (⟨k, hk, hx⟩ | hx)
    · exact ⟨k, hk.trans (Nat.le_succ j), hx⟩
    · exact ⟨⟨j + 1, h⟩, le_rfl, hx⟩

/-- The first union is the first core. -/
theorem upTo_zero : upTo g 0 = core g 0 := by
  ext x
  simp only [upTo, mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨k, hk, hx⟩
    have hk' : k = 0 := Fin.ext (Nat.le_zero.1 hk)
    exact hk' ▸ hx
  · exact fun hx => ⟨0, le_rfl, hx⟩

/-- The first cores meet the next core in the middle circle of the neck. -/
theorem upTo_inter_core {j : ℕ} (h : j + 1 < g + 1) :
    upTo g j ∩ core g ⟨j + 1, h⟩ = range (middle (g := g) ⟨j, by omega⟩) := by
  have hjg : j < g + 1 := by omega
  apply Subset.antisymm
  · rintro x ⟨hx, ⟨q, hq⟩, hxq⟩
    obtain ⟨⟨i, hi⟩, ⟨p, hp⟩, hxp⟩ := mem_iUnion.1 hx
    have hij : i.val ≤ j := hi
    have he := hxp.trans hxq.symm
    change Quot.mk _ (⟨(i, p), _⟩ : ChainPiece (g + 1)) =
      Quot.mk _ (⟨(⟨j + 1, h⟩, q), _⟩ : ChainPiece (g + 1)) at he
    rcases Topo.mk_eq_mk_iff.1 he with e | e | e
    · have e' : i.val = j + 1 := congrArg (fun a : ChainPiece (g + 1) => a.1.1.val) e
      omega
    · have e' : j + 1 = i.val + 1 := e.1
      have hi' : i = ⟨j, hjg⟩ := Fin.ext (show i.val = j by omega)
      have hann : Topo.Ann p := Topo.Neck.ann e
      have hp0 : 0 < distSqOne p := by linarith [hann.1]
      have h1 : 1 / 4 ≤ distSqOne p :=
        (hp.1 (show i.val + 1 < chainLength (g + 1) by simp only [chainLength]; omega)).2
          (Nat.succ_ne_zero g)
      have h2 := (hq.2 (Nat.succ_pos j)).2 (Nat.succ_ne_zero g)
      have hqe : q = neckMap p := e.2.2.2
      rw [hqe, Topo.distSqNegOne_neckMap hann, le_div_iff₀ (by positivity)] at h2
      have hd := disc_discInv (c := 1) (p := p) (by rw [distSqTo_one]; exact hann.2)
      have hv : ‖discInv 1 p‖ = 1 := by
        have h3 : (‖discInv 1 p‖ / (1 + ‖discInv 1 p‖)) ^ 2 = 1 / 4 := by
          rw [← distSqTo_disc 1, hd, distSqTo_one]
          linarith
        have n := norm_nonneg (discInv 1 p)
        rcases lt_trichotomy ‖discInv 1 p‖ 1 with l | l | l
        · exact absurd ((sq_div_lt_iff n).2 l) (by linarith)
        · exact l
        · exact absurd ((lt_sq_div_iff n).2 l) (by linarith)
      obtain ⟨z, hz⟩ : discInv 1 p ∈ range Surface.circlePlane := by
        rw [Surface.range_circlePlane]
        exact mem_sphere_zero_iff_norm.2 hv
      subst hi'
      refine ⟨z, ?_⟩
      rw [middle, neckChart, hz, hd, ← hxp]
      exact dif_pos _
    · have e' : i.val = j + 1 + 1 := e.1
      omega
  · rintro _ ⟨z, rfl⟩
    have hv : (1 : ℝ) / 3 < ‖Surface.circlePlane z‖ := by
      rw [Surface.norm_circlePlane]
      norm_num
    refine ⟨mem_iUnion.2 ⟨⟨⟨j, by omega⟩, le_rfl⟩, ?_⟩, ?_⟩
    · exact (neckChart_mem_core_iff (show j < g by omega) hv).2
        (Or.inl ⟨rfl, (Surface.norm_circlePlane z).ge⟩)
    · exact (neckChart_mem_core_iff (show j < g by omega) hv).2
        (Or.inr ⟨rfl, (Surface.norm_circlePlane z).le⟩)

/-- The middle circle is continuous. -/
theorem continuous_middle {k : Fin (g + 1)} (hk : k.val < g) : Continuous (middle k) :=
  continuous_iff_continuousAt.2 fun z =>
    (continuousAt_neckChart hk (by rw [Surface.norm_circlePlane]; norm_num)).comp
      Surface.continuous_circlePlane.continuousAt

/-- The middle circle is embedded. -/
theorem injective_middle {k : Fin (g + 1)} (hk : k.val < g) : Injective (middle k) := by
  intro z w h
  have hm : ∀ u : Circle, disc 1 (Surface.circlePlane u) ∈ chainRegion (g + 1) k := fun u =>
    Topo.mem_region_of_ann (g := g + 1) k (by simp only [chainLength]; omega)
      (ann_disc (by rw [Surface.norm_circlePlane]; norm_num))
  have e : ∀ u, middle k u =
      Quot.mk _ (⟨(k, disc 1 (Surface.circlePlane u)), hm u⟩ : ChainPiece (g + 1)) :=
    fun u => dif_pos (hm u)
  rw [e, e] at h
  have h' := Topo.mk_injective_piece
    (a := (⟨(k, _), hm z⟩ : ChainPiece (g + 1))) (b := ⟨(k, _), hm w⟩) rfl h
  exact Surface.injective_circlePlane ((isOpenEmbedding_disc 1).injective
    (congrArg (fun a : ChainPiece (g + 1) => a.1.2) h'))

/-- If the chart of a neck takes the points of `V` outside `S`, the points of the middle circle
over the closure of `V` are limits of points outside `S`. -/
theorem middle_mem_closure {k : Fin (g + 1)} (hk : k.val < g) (z : Circle)
    {S : Set (ChainSpace (g + 1))} {V : Set (EuclideanSpace ℝ (Fin 2))}
    (hV : Surface.circlePlane z ∈ closure V)
    (hS : ∀ v ∈ V, 1 / 3 < ‖v‖ → neckChart k v ∉ S) :
    middle k z ∈ closure Sᶜ := by
  have hv : (1 : ℝ) / 3 < ‖Surface.circlePlane z‖ := by
    rw [Surface.norm_circlePlane]
    norm_num
  have hR : IsOpen {w : EuclideanSpace ℝ (Fin 2) | 1 / 3 < ‖w‖} :=
    isOpen_lt continuous_const continuous_norm
  have h1 : Surface.circlePlane z ∈ closure ({w | 1 / 3 < ‖w‖} ∩ V) :=
    hR.inter_closure ⟨hv, hV⟩
  have h2 := (continuousAt_neckChart hk hv).continuousWithinAt.mem_closure_image h1
  refine closure_mono ?_ h2
  rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
  exact hS w hw2 hw1

/-- Every point of the chain has a neighbourhood like the plane. -/
theorem isPlanarAt (x : ChainSpace (g + 1)) : Surface.IsPlanarAt x :=
  ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩

/-- The cores of the tori `0, …, j` form a surface of genus `j + 1`, with one boundary circle
unless they are all of the chain. -/
theorem isOfType_upTo :
    ∀ j, j ≤ g → Surface.IsOfType ↥(upTo g j) (j + 1) (if j < g then 1 else 0) 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    have h := (isOfType_coreRegion (g := g) 0).of_homeomorph
      (isEmbedding_coreMap (g := g) 0).toHomeomorph
    simp only [Fin.val_zero, lt_irrefl, if_false, add_zero] at h
    exact h.of_homeomorph (Homeomorph.setCongr upTo_zero.symm)
  | succ j ih =>
    intro hj
    let k : Fin (g + 1) := ⟨j, by omega⟩
    let i : Fin (g + 1) := ⟨j + 1, by omega⟩
    have hk : k.val < g := show j < g by omega
    have hA : Surface.IsOfType ↥(upTo g j) (j + 1) (0 + 1) 0 := by
      simpa [show j < g by omega] using ih (by omega)
    have hB : Surface.IsOfType ↥(core g i) 1 ((if j + 1 < g then 1 else 0) + 1) 0 := by
      have h := (isOfType_coreRegion (g := g) i).of_homeomorph
        (isEmbedding_coreMap (g := g) i).toHomeomorph
      rw [if_pos (show 0 < i.val from Nat.succ_pos j)] at h
      exact h
    have hAB : upTo g j ∩ core g i = range (middle k) := upTo_inter_core _
    have hnpA : ∀ x : ↥(upTo g j), (x : ChainSpace (g + 1)) ∈ range (middle k) →
        ¬ Surface.IsPlanarAt x := by
      rintro ⟨x, hx⟩ ⟨z, hz⟩
      refine Surface.not_isPlanarAt_of_mem_closure_compl hx (isPlanarAt x) ?_
      rw [show x = middle k z from hz.symm]
      refine middle_mem_closure hk z (V := ball 0 1) ?_ fun v hv hv' hmem => ?_
      · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, Surface.norm_circlePlane]
      · obtain ⟨⟨m, hm⟩, hmem⟩ := mem_iUnion.1 hmem
        have hm' : m.val ≤ j := hm
        have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
        rcases (neckChart_mem_core_iff hk hv').1 hmem with ⟨-, h⟩ | ⟨h, -⟩
        · linarith
        · change m.val = j + 1 at h
          omega
    have hnpB : ∀ x : ↥(core g i), (x : ChainSpace (g + 1)) ∈ range (middle k) →
        ¬ Surface.IsPlanarAt x := by
      rintro ⟨x, hx⟩ ⟨z, hz⟩
      refine Surface.not_isPlanarAt_of_mem_closure_compl hx (isPlanarAt x) ?_
      rw [show x = middle k z from hz.symm]
      refine middle_mem_closure hk z (V := (closedBall 0 1)ᶜ) ?_ fun v hv hv' hmem => ?_
      · rw [closure_compl, interior_closedBall _ one_ne_zero, mem_compl_iff, mem_ball_zero_iff,
          Surface.norm_circlePlane]
        exact lt_irrefl 1
      · have hv1 : 1 < ‖v‖ := not_le.1 fun h => hv (mem_closedBall_zero_iff.2 h)
        rcases (neckChart_mem_core_iff hk hv').1 hmem with ⟨h, -⟩ | ⟨-, h⟩
        · have := congrArg Fin.val h
          change j + 1 = j at this
          omega
        · linarith
    have hU := hA.union_of_inter_eq_range hB (continuous_middle hk) (injective_middle hk)
      hAB hnpA hnpB
    simp only [zero_add] at hU
    exact hU.of_homeomorph (Homeomorph.setCongr (upTo_succ _).symm)

/-- A chain of `g + 1` tori is a closed surface of genus `g + 1`. -/
theorem isOfType_succ (g : ℕ) : Surface.IsOfType (ChainSpace (g + 1)) (g + 1) 0 0 := by
  have h := isOfType_upTo (g := g) g le_rfl
  rw [if_neg (lt_irrefl g)] at h
  exact (h.of_homeomorph (Homeomorph.setCongr upTo_last)).of_homeomorph
    (Homeomorph.Set.univ _)

end StandardSurface.TorusChain.Genus
