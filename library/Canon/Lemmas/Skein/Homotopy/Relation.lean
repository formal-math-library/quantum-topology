/-
Skein triples of framed links with prescribed core classes.
-/
import Canon.Lemmas.Skein.Homotopy.CarriedClasses
import Canon.Lemmas.Skein.Homotopy.DenseArc
import Canon.Lemmas.Skein.Homotopy.FlatCrossing
import Canon.Lemmas.Skein.Homotopy.RelationCrossing
import Canon.Lemmas.Skein.Homotopy.RelationLoop
import Canon.Lemmas.Skein.Homotopy.RelationPush
import Canon.Lemmas.Skein.Homotopy.RelationSmoothing
import Canon.Lemmas.Skein.Homotopy.RelationTrack
import Canon.Lemmas.Skein.Homotopy.WholeChart
import Canon.Lemmas.Skein.Kauffman.Tilt

/-!
# Skein triples with prescribed core classes

Let `M` be a connected oriented three-manifold, `x` a point of `M`, `g` and `h` elements of
`π₁(M, x)` and `s` a multiset of elements of `π₁(M, x)`.  This file constructs framed links
`Lp`, `L0`, `Li` whose core curves represent `g, h, s`, then `g h, s` and `g h⁻¹, s`, and whose
classes in the skein module at `A = -1` satisfy `[Lp] = -[L0] - [Li]`
(`Skein.Homotopy.exists_hasCoreClasses_skein_triple`).  This is the topological content of the
relation `[g] [h] = [g h] + [g h⁻¹]` of the skein algebra of the fundamental group.

The link `Lp` is built around a standard crossing in a coordinate chart `Φ : ℝ³ → M`.  First
the elements of `s` are carried by knots which miss the image of a large ball of the chart.
Then a loop is drawn which runs along the upper strand of the standard crossing inside the chart
and closes up outside the ball by a path chosen so that the loop, joined to `x` through the
centre of the chart, has the class `g`; a knot near this loop which keeps the strand has the
same class (`Skein.Homotopy.exists_knot_through_arc`).  The same is done with the lower strand
and `h`.  The resulting core system is standard at a crossing, and the classes of the cores of
its two smoothings are `g h` and `g h⁻¹`
(`Skein.Homotopy.IsCrossing.exists_hasCoreClasses_smoothings_neg_one`).

## Main results

* `Skein.Homotopy.exists_knot_through_arc`: a knot through a prescribed arc of a chart, in a
  prescribed class, off a prescribed closed set away from the arc and missing given curves.
* `Skein.Homotopy.exists_hasCoreClasses_skein_triple`: the skein triple.
-/

open scoped Manifold ContDiff

open Set Function Topology

noncomputable section

namespace Path.Homotopic.Quotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]

/-- Tracks of equal maps between equal points are equal. -/
theorem track_congr {F G : C(Y, X)} (hFG : F = G) {a a' b b' : Y} (ha : a = a') (hb : b = b')
    {x y : X} (hx : F a = x) (hy : F b = y) (hx' : G a' = x) (hy' : G b' = y) :
    track F a b hx hy = track G a' b' hx' hy' := by
  subst hFG ha hb
  rfl

/-- The track of the image of a curve under a map from a simply connected space is the track of
the map between the end points of the curve. -/
theorem track_comp [SimplyConnectedSpace Y] (F : C(Y, X)) (a : C(ℝ, Y)) (u v : ℝ) {x y : X}
    (hx : F (a u) = x) (hy : F (a v) = y) :
    track (F.comp a) u v hx hy = track F (a u) (a v) hx hy :=
  track_eq_track (F.comp a) F hx hy hx hy (Path.segment u v)
    ((Path.segment u v).map a.continuous) fun _ => rfl

end Path.Homotopic.Quotient

namespace FundamentalGroup

open Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X]

/-- One turn of a closed curve, written as a curve of period one on the line, represents the
closed curve. -/
theorem representsLoop_fromPath_track {κ : C(Circle, X)} {k : C(ℝ, X)}
    (hκ : ∀ s, κ (Circle.exp (2 * Real.pi * s)) = k s) {y : X} (h0 : k 0 = y) (h1 : k 1 = y) :
    RepresentsLoop (fromPath (track k 0 1 h0 h1)) κ := by
  rw [← mk_push k h0 h1 (Path.segment 0 1)]
  refine representsLoop_fromPath _ κ fun t => ?_
  rw [hκ, Path.push_apply, Path.segment_apply, AffineMap.lineMap_apply_ring']
  congr 1
  ring

/-- If the class `K` of closed paths represents a closed curve, so does the class which runs
along a class `T` of paths, along `K`, and back along `T`. -/
theorem RepresentsLoop.fromPath_trans_trans_symm {κ : C(Circle, X)} {x y : X}
    {K : Path.Homotopic.Quotient y y} (h : RepresentsLoop (fromPath K) κ)
    (T : Path.Homotopic.Quotient x y) :
    RepresentsLoop (fromPath (T.trans (K.trans T.symm))) κ := by
  induction T using Path.Homotopic.Quotient.ind with
  | mk τ =>
    have e : fromPath ((Path.Homotopic.Quotient.mk τ).trans
        (K.trans (Path.Homotopic.Quotient.mk τ).symm)) =
        (fundamentalGroupMulEquivOfPath τ).symm (fromPath K) := rfl
    rw [e, ← representsLoop_mulEquivOfPath_iff τ, MulEquiv.apply_symm_apply]
    exact h

end FundamentalGroup

/-- The values of a family with one more member at the end are the new member and the values
of the family. -/
theorem Fin.univ_val_map_snoc {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) :
    Finset.univ.val.map (Fin.snoc f a : Fin (n + 1) → α) = a ::ₘ Finset.univ.val.map f := by
  rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, ← Multiset.coe_add,
    Multiset.coe_singleton]
  rw [add_comm, Multiset.singleton_add]

namespace Skein.Homotopy

open Skein.Fibred FundamentalGroup Path.Homotopic.Quotient

open KauffmanSphere (E3)

/-! ### The two strands of the standard crossing, as curves -/

/-- The upper strand of the standard crossing, run through with speed `80`: the curve
`s ↦ (80 s, 0, hill (80 s))`. -/
def overRun : C(ℝ, E3) :=
  ⟨fun s => overCore (80 * s), by fun_prop⟩

/-- The lower strand of the standard crossing, run through with speed `80`: the curve
`s ↦ (0, 80 s, -hill (80 s))`. -/
def underRun : C(ℝ, E3) :=
  ⟨fun s => underCore (80 * s), by fun_prop⟩

@[simp]
theorem overRun_apply (s : ℝ) : overRun s = overStrip (80 * s, 0) :=
  rfl

@[simp]
theorem underRun_apply (s : ℝ) : underRun s = underStrip (80 * s, 0) :=
  rfl

/-- The upper strand is a smooth curve. -/
theorem contDiff_overRun : ContDiff ℝ ∞ overRun := by
  show ContDiff ℝ ∞ fun s : ℝ => (!₂[80 * s, (0 : ℝ) / 4, hill (80 * s)] : E3)
  exact contDiff_vec3 (by fun_prop) (by fun_prop) (contDiff_hill.comp (by fun_prop))

/-- The lower strand is a smooth curve. -/
theorem contDiff_underRun : ContDiff ℝ ∞ underRun := by
  show ContDiff ℝ ∞ fun s : ℝ => (!₂[(0 : ℝ) / 4, 80 * s, -hill (80 * s)] : E3)
  exact contDiff_vec3 (by fun_prop) (by fun_prop) (contDiff_hill.comp (by fun_prop)).neg

/-- The velocity of the upper strand does not vanish. -/
theorem deriv_overRun_ne_zero (s : ℝ) : deriv overRun s ≠ 0 := by
  refine deriv_ne_zero_of_coord (contDiff_overRun.differentiable (by simp)).differentiableAt 0
    (d := 80) ?_ (by norm_num)
  simp only [overRun_apply, overStrip_apply_zero]
  simpa using (hasDerivAt_id s).const_mul (80 : ℝ)

/-- The velocity of the lower strand does not vanish. -/
theorem deriv_underRun_ne_zero (s : ℝ) : deriv underRun s ≠ 0 := by
  refine deriv_ne_zero_of_coord (contDiff_underRun.differentiable (by simp)).differentiableAt 1
    (d := 80) ?_ (by norm_num)
  simp only [underRun_apply, underStrip_apply_one]
  simpa using (hasDerivAt_id s).const_mul (80 : ℝ)

/-- The upper strand has no double points. -/
theorem overRun_injective : Injective overRun := fun s t h => by
  have := overCore_injective h
  linarith

/-- The lower strand has no double points. -/
theorem underRun_injective : Injective underRun := fun s t h => by
  have := underCore_injective h
  linarith

/-- The two strands do not meet. -/
theorem overRun_ne_underRun (s t : ℝ) : overRun s ≠ underRun t :=
  overCore_ne_underCore _ _

/-- The square of the distance of a point of the upper strand from the origin. -/
theorem norm_sq_overRun (s : ℝ) : ‖overRun s‖ ^ 2 = (80 * s) ^ 2 + hill (80 * s) ^ 2 :=
  KauffmanSphere.norm_sq_overStrip _

/-- The square of the distance of a point of the lower strand from the origin. -/
theorem norm_sq_underRun (s : ℝ) : ‖underRun s‖ ^ 2 = (80 * s) ^ 2 + hill (80 * s) ^ 2 :=
  KauffmanSphere.norm_sq_underStrip _

/-- For the parameters up to `3/20` the upper strand stays in the ball of radius `13`. -/
theorem norm_overRun_le {s : ℝ} (hs : |s| ≤ 3 / 20) : ‖overRun s‖ ≤ 13 := by
  have h := norm_sq_overRun s
  have h1 := hill_nonneg (80 * s)
  have h2 := hill_le_one (80 * s)
  have h3 := abs_le.1 hs
  nlinarith [norm_nonneg (overRun s)]

/-- For the parameters up to `3/20` the lower strand stays in the ball of radius `13`. -/
theorem norm_underRun_le {s : ℝ} (hs : |s| ≤ 3 / 20) : ‖underRun s‖ ≤ 13 := by
  have h := norm_sq_underRun s
  have h1 := hill_nonneg (80 * s)
  have h2 := hill_le_one (80 * s)
  have h3 := abs_le.1 hs
  nlinarith [norm_nonneg (underRun s)]

/-- The upper strand leaves the ball of radius `r` at the parameters beyond `r / 80`. -/
theorem lt_norm_overRun {s r : ℝ} (hr : 0 ≤ r) (hs : r < 80 * |s|) : r < ‖overRun s‖ := by
  have h := norm_sq_overRun s
  have e : (80 * s) ^ 2 = (80 * |s|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [norm_nonneg (overRun s), sq_nonneg (hill (80 * s))]

/-- The lower strand leaves the ball of radius `r` at the parameters beyond `r / 80`. -/
theorem lt_norm_underRun {s r : ℝ} (hr : 0 ≤ r) (hs : r < 80 * |s|) : r < ‖underRun s‖ := by
  have h := norm_sq_underRun s
  have e : (80 * s) ^ 2 = (80 * |s|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [norm_nonneg (underRun s), sq_nonneg (hill (80 * s))]

/-- A point of the cube `|x|, |y|, |z| ≤ 4` has norm at most `7`. -/
theorem norm_le_seven_of_abs_le_four {q : E3} (hq : ∀ k, |q k| ≤ 4) : ‖q‖ ≤ 7 := by
  have h : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp
  have h0 := abs_le.1 (hq 0)
  have h1 := abs_le.1 (hq 1)
  have h2 := abs_le.1 (hq 2)
  nlinarith [norm_nonneg q]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A whole-space chart is an open embedding. -/
theorem IsWholeChart.isOpenEmbedding {o : Manifold.Orientation I M} {ψ : E3 → M} {g : M → E3}
    (h : IsWholeChart o ψ g) : IsOpenEmbedding ψ := by
  refine .of_continuous_injective_isOpenMap h.contMDiff.continuous h.injective fun U hU => ?_
  have e : ψ '' U = range ψ ∩ g ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_range_self q, by rwa [mem_preimage, h.left_inv]⟩
    · rintro ⟨⟨q, rfl⟩, hq⟩
      rw [mem_preimage, h.left_inv] at hq
      exact ⟨q, hq, rfl⟩
  rw [e]
  exact h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_range hU

/-- **A knot through a prescribed arc, in a prescribed class.**  Let `Φ : ℝ³ → M` be a
whole-space chart of a connected oriented three-manifold, `a` an embedded smooth arc of `ℝ³` with
nowhere vanishing velocity which has left the ball of radius `13` at the parameters `± 7/20`,
`Q` a closed set in the image of that ball which the arc `Φ ∘ a` misses at the parameters between
`1/8` and `7/20` on both sides, and `f` finitely many smooth curves missing the arc `Φ ∘ a` at
the parameters below `3/20`.  Let `p` be a path from the centre `Φ 0` of the chart to `x` and
`γ` an element of `π₁(M, x)`.  Then there is a knot `κ`, written as a curve `k` of period one,
which runs along `Φ ∘ a` for the parameters in `[-1/8, 1/8]`, stays off `Q` for the parameters
in `[1/8, 7/8]`, misses the curves `f`, and is represented by `γ`; more precisely `γ` is the
class, carried to `x` along `p`, of the closed path which runs in the chart from its centre to
`Φ (a 0)`, once around the knot, and back in the chart. -/
theorem exists_knot_through_arc [T2Space M] [ConnectedSpace M]
    (hE : Module.finrank ℝ E = 3) {o : Manifold.Orientation I M} {Φ : C(E3, M)} {g₀ : M → E3}
    (hΦ : IsWholeChart o Φ g₀) {a : C(ℝ, E3)} (ha : ContDiff ℝ ∞ a) (had : ∀ s, deriv a s ≠ 0)
    (hai : Injective a) (har : 13 < ‖a (7 / 20)‖) (har' : 13 < ‖a (-(7 / 20))‖)
    {q₀ : E3} (hq₀ : a 0 = q₀) {Q : Set M} (hQ : IsClosed Q)
    (hQ13 : Q ⊆ Φ '' Metric.closedBall 0 13)
    (haQ : ∀ s, 1 / 8 ≤ |s| → |s| ≤ 7 / 20 → Φ (a s) ∉ Q)
    {n : ℕ} (f : Fin n → ℝ → M) (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (f j))
    (haf : ∀ j t s, |s| < 3 / 20 → Φ (a s) ≠ f j t)
    {x : M} (p : Path (Φ 0) x) (γ : FundamentalGroup M x) :
    ∃ (κ : C(Circle, M)) (k : C(ℝ, M)) (h0 : k 0 = Φ q₀) (h1 : k 1 = Φ q₀),
      (∀ s, κ (Circle.exp (2 * Real.pi * s)) = k s) ∧
      IsCoreSystem I (fun _ : Fin 1 => ⇑k) ∧
      (∀ s ∈ Icc (-(1 / 8) : ℝ) (1 / 8), k s = Φ (a s)) ∧
      (∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8), k s ∉ Q) ∧
      (∀ j s t, k t ≠ f j s) ∧
      RepresentsLoop γ κ ∧
      γ = fundamentalGroupMulEquivOfPath p (fromPath
        ((track Φ 0 q₀ rfl rfl).trans
          ((track k 0 1 h0 h1).trans (track Φ q₀ 0 rfl rfl)))) := by
  subst hq₀
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hM1 : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hφe := hΦ.isOpenEmbedding
  have hφinj := hΦ.injective
  have hend : ∀ s, 13 < ‖a s‖ → Φ (a s) ∉ Φ '' Metric.closedBall 0 13 := by
    rintro s hs ⟨q, hq, hqs⟩
    rw [hφinj hqs, mem_closedBall_zero_iff] at hq
    exact absurd hq (not_le.2 hs)
  -- the class of the closing path
  obtain ⟨γ', hγ'⟩ : ∃ γ' : FundamentalGroup M (Φ 0), γ = fundamentalGroupMulEquivOfPath p γ' :=
    ⟨(fundamentalGroupMulEquivOfPath p).symm γ, (MulEquiv.apply_symm_apply _ _).symm⟩
  obtain ⟨ζ₀, hζ₀⟩ := Path.Homotopic.Quotient.mk_surjective
    ((track Φ (a (7 / 20)) 0 rfl rfl).trans
      ((toPath γ').trans (track Φ 0 (a (-(7 / 20))) rfl rfl)))
  obtain ⟨ζ, hζζ, hζi, hζ13⟩ := exists_path_homotopic_isInteriorPoint_notMem hφe
    hΦ.isInteriorPoint (by norm_num : (0 : ℝ) ≤ 13) (hΦ.isInteriorPoint _) (hΦ.isInteriorPoint _)
    (hend _ har) (hend _ har') ζ₀
  -- the loop through the strand
  obtain ⟨d, k₀, h0, h1, hdk, hkα, hkζ, htr⟩ :=
    exists_loop_through_arc (Φ.comp a) (by norm_num : (0 : ℝ) < 7 / 20) (by norm_num) ζ
  have hper : ∀ s, k₀ (s + 1) = k₀ s := fun s => by
    rw [← hdk, ← hdk, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  -- the three pieces of the loop
  have hcase : ∀ s ∈ Icc (0 : ℝ) 1, (s ≤ 7 / 20 ∧ k₀ s = Φ (a s)) ∨
      (7 / 20 ≤ s ∧ s ≤ 13 / 20 ∧ k₀ s ∈ range ζ) ∨ (13 / 20 ≤ s ∧ k₀ s = Φ (a (s - 1))) := by
    intro s hs
    rcases le_total s (7 / 20) with h | h
    · exact Or.inl ⟨h, hkα s ⟨by linarith [hs.1], h⟩⟩
    rcases le_total s (13 / 20) with h' | h'
    · exact Or.inr (Or.inl ⟨h, h', hkζ s ⟨h, by linarith⟩⟩)
    · refine Or.inr (Or.inr ⟨h', ?_⟩)
      have e := hper (s - 1)
      rw [sub_add_cancel] at e
      rw [e]
      exact hkα (s - 1) ⟨by linarith, by linarith [hs.2]⟩
  have hdi : ∀ z, I.IsInteriorPoint (d z) := by
    intro z
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [hdk]
    rcases hcase t ⟨t.2.1, t.2.2⟩ with ⟨-, h⟩ | ⟨-, -, u, hu⟩ | ⟨-, h⟩
    · rw [h]
      exact hΦ.isInteriorPoint _
    · rw [← hu]
      exact hζi u
    · rw [h]
      exact hΦ.isInteriorPoint _
  -- the neighbourhood
  obtain ⟨N₁, hN₁, hdN₁, hN₁t⟩ := exists_isOpen_forall_track_eq I d 0
  have hK : IsCompact ((fun s : ℝ => Circle.exp (2 * Real.pi * s)) '' Icc (1 / 8) (7 / 8)) :=
    isCompact_Icc.image (by fun_prop)
  have hN₂ : IsOpen {κ : C(Circle, M) | MapsTo κ
      ((fun s : ℝ => Circle.exp (2 * Real.pi * s)) '' Icc (1 / 8) (7 / 8)) Qᶜ} :=
    ContinuousMap.isOpen_setOfPred_mapsTo hK hQ.isOpen_compl
  have hdQ : ∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8), k₀ s ∉ Q := by
    intro s hs
    rcases hcase s ⟨by linarith [hs.1], by linarith [hs.2]⟩ with ⟨h, e⟩ | ⟨-, -, u, hu⟩ | ⟨h, e⟩
    · rw [e]
      refine haQ s ?_ ?_ <;> rw [abs_of_nonneg (by linarith [hs.1])]
      · exact hs.1
      · exact h
    · rw [← hu]
      exact fun hQ' => hζ13 u (hQ13 hQ')
    · rw [e]
      refine haQ (s - 1) ?_ ?_ <;> rw [abs_of_nonpos (by linarith [hs.2])]
      · linarith [hs.2]
      · linarith
  have hdN₂ : d ∈ {κ : C(Circle, M) | MapsTo κ
      ((fun s : ℝ => Circle.exp (2 * Real.pi * s)) '' Icc (1 / 8) (7 / 8)) Qᶜ} := by
    rintro _ ⟨s, hs, rfl⟩
    show d _ ∉ Q
    rw [hdk]
    exact hdQ s hs
  -- the loop runs along the arc near the origin
  have hloc : ∀ s ∈ Ioo (-(3 / 20) : ℝ) (3 / 20), loopCurve d =ᶠ[𝓝 s] fun s => Φ (a s) := by
    intro s hs
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
    exact (hdk s').trans (hkα s' ⟨by linarith [hs'.1], by linarith [hs'.2]⟩)
  have hval : ∀ s ∈ Ioo (-(3 / 20) : ℝ) (3 / 20), loopCurve d s = Φ (a s) :=
    fun s hs => (hloc s hs).self_of_nhds
  obtain ⟨κ, hκN, hκc, hκarc, hκf⟩ := exists_knot_mem_of_isOpen_of_arc hE d hdi
    (hN₁.inter hN₂) ⟨hdN₁, hdN₂⟩ f hf (a := -(3 / 20)) (a' := -(1 / 8)) (b' := 1 / 8)
    (b := 3 / 20) (by norm_num) (by norm_num)
    (fun s hs => (hΦ.contMDiff_comp ha).contMDiffAt.congr_of_eventuallyEq (hloc s hs))
    (fun s hs => by
      rw [(hloc s hs).mfderiv_eq]
      exact hΦ.injective_mfderiv_comp (ha.differentiable (by simp)).differentiableAt (had s))
    (fun s hs s' hs' h => by
      rw [hval s hs, hval s' hs'] at h
      exact hai (hφinj h))
    (fun j s hs t => by
      rw [hval s hs]
      exact haf j t s (abs_lt.2 ⟨hs.1, hs.2⟩))
  -- the knot, as a curve on the line
  have hkarc : ∀ s ∈ Icc (-(1 / 8) : ℝ) (1 / 8), loopCurve κ s = Φ (a s) := fun s hs =>
    (hκarc s hs).trans (hval s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hk0 : loopCurve κ 0 = Φ (a 0) := hkarc 0 ⟨by norm_num, by norm_num⟩
  have hk1 : loopCurve κ 1 = Φ (a 0) := by
    have h := loopCurve_add_one κ 0
    rw [zero_add] at h
    exact h.trans hk0
  obtain ⟨k, hk⟩ : ∃ k : C(ℝ, M), ⇑k = loopCurve κ := ⟨⟨_, continuous_loopCurve κ⟩, rfl⟩
  rw [← hk] at hκc hκf hkarc hk0 hk1
  -- the class of the knot
  have hclass : γ' = fromPath ((track Φ 0 (a 0) rfl rfl).trans
      ((track k 0 1 hk0 hk1).trans (track Φ (a 0) 0 rfl rfl))) := by
    have e1 : track k 0 1 hk0 hk1 = track k₀ 0 1 h0 h1 := by
      have h := hN₁t κ hκN.1 k k₀ (fun s => congrFun hk s) (fun s => (hdk s).symm)
        (x := Φ (a 0)) hk0 (by rw [zero_add]; exact hk1) h0 (by rw [zero_add]; exact h1)
      rw [track_congr rfl rfl (zero_add (1 : ℝ)).symm hk0 hk1 hk0 (by rw [zero_add]; exact hk1),
        h]
      exact track_congr rfl rfl (zero_add 1) _ _ _ _
    have e2 : Path.Homotopic.Quotient.mk ζ = (track Φ (a (7 / 20)) 0 rfl rfl).trans
        ((toPath γ').trans (track Φ 0 (a (-(7 / 20))) rfl rfl)) := by
      rw [← hζ₀]
      exact (Path.Homotopic.Quotient.eq.2 hζζ).symm
    rw [e1, htr, e2, track_comp Φ a, track_comp Φ a]
    simp only [Path.Homotopic.Quotient.trans_assoc, track_trans_assoc, track_trans, track_self,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  refine ⟨κ, k, hk0, hk1, fun s => (congrFun hk s).symm, hκc, hkarc, fun s hs => ?_,
    hκf, ?_, ?_⟩
  · rw [hk]
    exact hκN.2 (mem_image_of_mem _ hs)
  · rw [hγ', representsLoop_mulEquivOfPath_iff, hclass,
      ← track_symm Φ (a := 0) (b := a 0) rfl rfl]
    exact (representsLoop_fromPath_track (fun s => (congrFun hk s).symm) hk0
      hk1).fromPath_trans_trans_symm _
  · rw [hγ', hclass]

/-- **The skein triple of `g`, `h` and a family of elements of the fundamental group.**  Let `M`
be a connected oriented three-manifold, `g` and `h` elements of `π₁(M, x)` and `s` a multiset of
elements of `π₁(M, x)`.  There are framed links `Lp`, `L0`, `Li` whose core curves represent
`g, h, s`, then `g h, s` and `g h⁻¹, s`, such that `[Lp] = -[L0] - [Li]` in the skein module of
`M` at `A = -1`. -/
theorem exists_hasCoreClasses_skein_triple [T2Space M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R]
    (x : M) (s : Multiset (FundamentalGroup M x)) (g h : FundamentalGroup M x) :
    ∃ Lp L0 Li : FramedLink I M, Lp.HasCoreClasses x (g ::ₘ h ::ₘ s) ∧
      L0.HasCoreClasses x ((g * h) ::ₘ s) ∧ Li.HasCoreClasses x ((g * h⁻¹) ::ₘ s) ∧
      SkeinModule.mk o R (-1) Lp =
        -SkeinModule.mk o R (-1) L0 - SkeinModule.mk o R (-1) Li := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hM1 : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hpc : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  -- a whole-space chart at an interior point
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : M, I.IsInteriorPoint x₁ := (I.dense_interior (M := M)).nonempty
  obtain ⟨φ, g₀, hφ, -, -⟩ := exists_isWholeChart o hE hx₁ Filter.univ_mem
  obtain ⟨Φ, rfl⟩ : ∃ Φ : C(E3, M), ⇑Φ = φ := ⟨⟨φ, hφ.contMDiff.continuous⟩, rfl⟩
  have hΦe := hφ.isOpenEmbedding
  have hΦi := hφ.injective
  obtain ⟨p⟩ : Nonempty (Path (Φ 0) x) := ⟨PathConnectedSpace.somePath _ _⟩
  have hQ13 : IsClosed (Φ '' Metric.closedBall 0 13) :=
    ((isCompact_closedBall 0 13).image Φ.continuous).isClosed
  have hcube : ∀ q : E3, (∀ k, |q k| ≤ 4) → q ∈ Metric.closedBall (0 : E3) 7 := fun q hq =>
    mem_closedBall_zero_iff.2 (norm_le_seven_of_abs_le_four hq)
  -- the curves of the given classes, away from the chart ball
  obtain ⟨c', hc', hc'σ, hc'Q⟩ := exists_isCoreSystem_representsLoop_notMem hE x hQ13
    (fun i : Fin s.toList.length => s.toList.get i) (fun i =>
      exists_representsLoop_isInteriorPoint_notMem hΦe hφ.isInteriorPoint (by norm_num) _)
  -- the knot through the upper strand
  have hQg : IsClosed (Φ '' (Metric.closedBall 0 7 ∪ underRun '' Icc (-(3 / 20)) (3 / 20))) :=
    (((isCompact_closedBall 0 7).union (isCompact_Icc.image underRun.continuous)).image
      Φ.continuous).isClosed
  have hQg13 : Φ '' (Metric.closedBall 0 7 ∪ underRun '' Icc (-(3 / 20)) (3 / 20)) ⊆
      Φ '' Metric.closedBall 0 13 := by
    refine image_mono (union_subset (Metric.closedBall_subset_closedBall (by norm_num)) ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact mem_closedBall_zero_iff.2 (norm_underRun_le (abs_le.2 ht))
  have hgQ : ∀ s : ℝ, 1 / 8 ≤ |s| → |s| ≤ 7 / 20 → Φ (overRun s) ∉
      Φ '' (Metric.closedBall 0 7 ∪ underRun '' Icc (-(3 / 20)) (3 / 20)) := by
    rintro s hs1 - ⟨q, hq, hqs⟩
    rw [hΦi hqs] at hq
    rcases hq with hq | ⟨t, -, ht⟩
    · exact absurd (mem_closedBall_zero_iff.1 hq)
        (not_le.2 (lt_norm_overRun (by norm_num) (by linarith)))
    · exact overRun_ne_underRun s t ht.symm
  have hgf : ∀ (j : Fin s.toList.length) (t s : ℝ), |s| < 3 / 20 →
      Φ (overRun s) ≠ loopCurve (c' j) t := fun j t s hs e =>
    hc'Q j _ (e ▸ mem_image_of_mem Φ (mem_closedBall_zero_iff.2 (norm_overRun_le hs.le)))
  obtain ⟨κg, kg, hg0, hg1, hκg, hkgc, hkgarc, hkgQ, hkgf, hgrep, hgcl⟩ :=
    exists_knot_through_arc hE hφ contDiff_overRun deriv_overRun_ne_zero overRun_injective
      (lt_norm_overRun (by norm_num) (by rw [abs_of_nonneg (by norm_num)]; norm_num))
      (lt_norm_overRun (by norm_num) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num))
      (q₀ := overCore 0) (by simp) hQg hQg13 hgQ (fun i => loopCurve (c' i)) hc'.1 hgf p g
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : Fin (s.toList.length + 1) → ℝ → M,
      C₁ = Fin.snoc (α := fun _ => ℝ → M) (fun i => loopCurve (c' i)) ⇑kg := ⟨_, rfl⟩
  have hC₁last : C₁ (Fin.last _) = kg := by rw [hC₁, Fin.snoc_last]
  have hC₁cast : ∀ i, C₁ (Fin.castSucc i) = loopCurve (c' i) := fun i => by
    rw [hC₁, Fin.snoc_castSucc]
  have hC₁core : IsCoreSystem I C₁ := hC₁ ▸ isCoreSystem_snoc hc' hkgc hkgf
  -- the knot through the lower strand
  have hQh : IsClosed (Φ '' Metric.closedBall 0 7) :=
    ((isCompact_closedBall 0 7).image Φ.continuous).isClosed
  have hhQ : ∀ s : ℝ, 1 / 8 ≤ |s| → |s| ≤ 7 / 20 → Φ (underRun s) ∉
      Φ '' Metric.closedBall 0 7 := by
    rintro s hs1 - ⟨q, hq, hqs⟩
    rw [hΦi hqs] at hq
    exact absurd (mem_closedBall_zero_iff.1 hq)
      (not_le.2 (lt_norm_underRun (by norm_num) (by linarith)))
  have hhf : ∀ (j : Fin (s.toList.length + 1)) (t s : ℝ), |s| < 3 / 20 →
      Φ (underRun s) ≠ C₁ j t := by
    intro j t s hs
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hC₁last]
      obtain ⟨m, hm, e⟩ := exists_int_sub_mem_Ico (hkgc.2.1 0) (-(1 / 8)) t
      rw [← e]
      rcases le_total (t - m) (1 / 8) with h' | h'
      · rw [hkgarc _ ⟨hm.1, h'⟩]
        exact fun h => overRun_ne_underRun _ s (hΦi h).symm
      · exact fun h => hkgQ _ ⟨h', by linarith [hm.2]⟩ (h ▸ mem_image_of_mem Φ
          (Or.inr (mem_image_of_mem _ (abs_le.1 hs.le))))
    · rw [hC₁cast]
      exact fun e => hc'Q i _
        (e ▸ mem_image_of_mem Φ (mem_closedBall_zero_iff.2 (norm_underRun_le hs.le)))
  obtain ⟨κh, kh, hh0, hh1, hκh, hkhc, hkharc, hkhQ, hkhf, hhrep, hhcl⟩ :=
    exists_knot_through_arc hE hφ contDiff_underRun deriv_underRun_ne_zero underRun_injective
      (lt_norm_underRun (by norm_num) (by rw [abs_of_nonneg (by norm_num)]; norm_num))
      (lt_norm_underRun (by norm_num) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num))
      (q₀ := underCore 0) (by simp) hQh
      (image_mono (Metric.closedBall_subset_closedBall (by norm_num))) hhQ C₁ hC₁core.1 hhf p h
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : Fin (s.toList.length + 1 + 1) → ℝ → M,
      C₂ = Fin.snoc (α := fun _ => ℝ → M) C₁ ⇑kh := ⟨_, rfl⟩
  have hC₂last : C₂ (Fin.last _) = kh := by rw [hC₂, Fin.snoc_last]
  have hC₂cast : ∀ i, C₂ (Fin.castSucc i) = C₁ i := fun i => by
    rw [hC₂, Fin.snoc_castSucc]
  have hC₂core : IsCoreSystem I C₂ := hC₂ ▸ isCoreSystem_snoc hC₁core hkhc hkhf
  -- the cores are standard at a crossing
  have hst : IsCrossing C₂ Φ (Fin.castSucc (Fin.last _)) (Fin.last _) 0 (1 / 80) 0 (1 / 80) := by
    refine isCrossing_of_strands hΦi hC₂core.2.1 (by norm_num) (by norm_num) (w₁ := 1 / 8)
      (w₂ := 1 / 8) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (by rw [abs_of_pos (by norm_num)]; norm_num) (fun t ht => ?_) (fun t ht => ?_)
      (fun t ht q hq e => ?_) (fun t ht q hq e => ?_) fun j hj₁ hj₂ t q hq e => ?_
    · rw [sub_zero] at ht ⊢
      rw [hC₂cast, hC₁last, hkgarc t (abs_le.1 ht), overRun_apply]
      have e : t / (1 / 80) = 80 * t := by ring
      rw [e]
      simp [overStrip]
    · rw [sub_zero] at ht ⊢
      rw [hC₂last, hkharc t (abs_le.1 ht), underRun_apply]
      have e : t / (1 / 80) = 80 * t := by ring
      rw [e]
      simp [underStrip]
    · rw [hC₂cast, hC₁last] at e
      exact hkgQ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (e ▸ mem_image_of_mem Φ (Or.inl (hcube q hq)))
    · rw [hC₂last] at e
      exact hkhQ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (e ▸ mem_image_of_mem Φ (hcube q hq))
    · revert hj₁ hj₂ e
      refine Fin.lastCases (fun _ hj₂ _ => absurd rfl hj₂) (fun i' => ?_) j
      refine Fin.lastCases (fun hj₁ _ _ => absurd rfl hj₁) (fun i'' _ _ e => ?_) i'
      rw [hC₂cast, hC₁cast] at e
      exact hc'Q i'' _ (e ▸ mem_image_of_mem Φ
        (Metric.closedBall_subset_closedBall (by norm_num) (hcube q hq)))
  -- the closed curves and the elements representing them
  obtain ⟨D, hD⟩ : ∃ D : Fin (s.toList.length + 1 + 1) → C(Circle, M),
      D = Fin.snoc (Fin.snoc c' κg) κh := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin (s.toList.length + 1 + 1) → FundamentalGroup M x,
      δ = Fin.snoc (Fin.snoc (fun i => s.toList.get i) g) h := ⟨_, rfl⟩
  have hDC : ∀ j t, D j (Circle.exp (2 * Real.pi * t)) = C₂ j t := by
    intro j t
    refine Fin.lastCases ?_ (fun i' => ?_) j
    · rw [hD, Fin.snoc_last, hC₂last, hκh]
    · rw [hD, Fin.snoc_castSucc, hC₂cast]
      refine Fin.lastCases ?_ (fun i'' => ?_) i'
      · rw [Fin.snoc_last, hC₁last, hκg]
      · rw [Fin.snoc_castSucc, hC₁cast]
        rfl
  have hδD : ∀ j, RepresentsLoop (δ j) (D j) := by
    intro j
    refine Fin.lastCases ?_ (fun i' => ?_) j
    · rw [hD, hδ, Fin.snoc_last, Fin.snoc_last]
      exact hhrep
    · rw [hD, hδ, Fin.snoc_castSucc, Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun i'' => ?_) i'
      · rw [Fin.snoc_last, Fin.snoc_last]
        exact hgrep
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hc'σ i''
  have hmap : Finset.univ.val.map δ = g ::ₘ h ::ₘ s := by
    rw [hδ, Fin.univ_val_map_snoc, Fin.univ_val_map_snoc, Multiset.cons_swap, Fin.univ_val_map,
      List.ofFn_get, Multiset.coe_toList]
  -- the classes of the two knots through the crossing
  have hcc : IsCrossingCores (fun j => (⟨C₂ j, (hC₂core.1 j).continuous⟩ : C(ℝ, M))) Φ
      (Fin.castSucc (Fin.last _)) (Fin.last _) 0 (1 / 80) 0 (1 / 80) :=
    hst.isCrossingCores hC₂core Φ.continuous hΦi
  have hg : g = fundamentalGroupMulEquivOfPath p (fromPath hcc.overTurn) := by
    rw [hgcl]
    congr 2
    refine congrArg₂ _ rfl (congrArg₂ _ ?_ rfl)
    refine track_congr (ContinuousMap.ext fun t => ?_) rfl (zero_add 1).symm _ _ _ _
    show kg t = C₂ _ t
    rw [hC₂cast, hC₁last]
  have hh : h = fundamentalGroupMulEquivOfPath p (fromPath hcc.underTurn) := by
    rw [hhcl]
    congr 2
    refine congrArg₂ _ rfl (congrArg₂ _ ?_ rfl)
    refine track_congr (ContinuousMap.ext fun t => ?_) rfl (zero_add 1).symm _ _ _ _
    show kh t = C₂ _ t
    rw [hC₂last]
  exact IsCrossing.exists_hasCoreClasses_smoothings_neg_one hE R
    (κ := fun j => ⟨C₂ j, (hC₂core.1 j).continuous⟩) hC₂core hφ.contMDiff hΦi hφ.preserves hst
    hcc (Fin.castSucc_lt_last _).ne (by norm_num) (by norm_num) hDC hδD p hmap hg hh

end Skein.Homotopy
