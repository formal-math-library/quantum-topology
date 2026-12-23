/-
Flat connections do not carry a marking with monodromy around a locus that a space chart caps.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Covering.LocalCocycle
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame

/-!
# Flat connections and markings

Let the charts of a bifold without singular points be injective and fill space.  Suppose that one
chart misses `w`, that the part off `w` of a second chart lies in the first, and that the two
overlap in a connected set.  A lift off `w` of a bundle with a flat connection is then trivial
over the first chart, which is simply connected, and the parallel frames carry it across `w`
within the second.  So it is no marking by `w`.

## Main results

* `FarTopology.Excision.FlatMarking.not_isMarking`: no such lift is a marking.
-/

noncomputable section

namespace FarTopology.Excision.FlatMarking

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Metric
open InstantonWeb InstantonWeb.FlatModel ParallelFrame CircleModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- The inverse of a chart. -/
def inv (A : BifoldAtlas 3 I M (∅ : Set M)) (i : A.Index) : M → Coord 3 :=
  Function.invFun (A.chart i)

/-- It gives back the coordinates. -/
theorem inv_chart (hinj : ∀ i, Function.Injective (A.chart i)) (i : A.Index) (x : Coord 3) :
    inv A i (A.chart i x) = x :=
  Function.leftInverse_invFun (hinj i) x

/-- The chart gives back the point. -/
theorem chart_inv {i : A.Index} {m : M} (h : m ∈ range (A.chart i)) :
    A.chart i (inv A i m) = m :=
  Function.invFun_eq h

/-- Every point of a chart filling space is regular. -/
theorem isRegularPoint (hdom : ∀ i, A.domain i = univ) (i : A.Index) (x : Coord 3) :
    A.IsRegularPoint i x := by
  have hx : x ∈ A.domain i := by rw [hdom i]; trivial
  exact ⟨hx, by_contra fun h => notMem_empty _ ((A.chart_mem_iff i x hx).2 h)⟩

/-- The inverse is continuous on the image of its chart, which is open. -/
theorem continuousOn_inv (hdom : ∀ i, A.domain i = univ)
    (hinj : ∀ i, Function.Injective (A.chart i)) (i : A.Index) :
    IsOpen (range (A.chart i)) ∧ ContinuousOn (inv A i) (range (A.chart i)) := by
  have ho : IsOpen (range (A.chart i)) := by
    simpa using A.isOpen_image i univ isOpen_univ (by rw [hdom i])
  refine ⟨ho, (continuousOn_open_iff ho).2 fun U hU => ?_⟩
  have e : range (A.chart i) ∩ inv A i ⁻¹' U = A.chart i '' U := by
    refine Subset.antisymm (fun m hm => ⟨inv A i m, hm.2, chart_inv hm.1⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_range_self x, by rwa [mem_preimage, inv_chart hinj]⟩
  rw [e]
  exact A.isOpen_image i U hU (by rw [hdom i]; exact subset_univ U)

/-- A chart filling space is continuous. -/
theorem continuous_chart (hdom : ∀ i, A.domain i = univ) (i : A.Index) :
    Continuous (A.chart i) :=
  continuousOn_univ.1 (hdom i ▸ A.continuousOn_chart i)

/-- One chart read in another is a change of charts on every open set of the overlap. -/
theorem isLift_inv (hdom : ∀ i, A.domain i = univ) (hinj : ∀ i, Function.Injective (A.chart i))
    (i j : A.Index) {V : Set (Coord 3)} (hVo : IsOpen V)
    (hV : V ⊆ A.chart i ⁻¹' range (A.chart j)) : A.IsLift i j V (inv A j ∘ A.chart i) := by
  refine ⟨hVo, by rw [hdom i]; exact subset_univ V, by rw [hdom j]; exact mapsTo_univ _ _,
    fun r hr => ?_, fun r hr => chart_inv (hV hr)⟩
  obtain ⟨U, ψ, hUo, hrU, hUd, -, -, hψ, hψc⟩ := A.exists_lift i j r
    (by rw [hdom i]; trivial) (inv A j (A.chart i r)) (by rw [hdom j]; trivial)
    (chart_inv (hV hr)).symm
  refine ((hψ.contDiffAt (hUo.mem_nhds hrU)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hUo.mem_nhds hrU] with q hq
  rw [Function.comp_apply, ← hψc q hq, inv_chart hinj]

/-! ### Signs -/

/-- A sign as a real number. -/
def sg (e : ℤˣ) : ℝ := ((e : ℤ) : ℝ)

/-- The sign of a product. -/
theorem sg_mul (e e' : ℤˣ) : sg (e * e') = sg e * sg e' := by simp [sg]

/-- A sign squares to one. -/
theorem sg_mul_self (e : ℤˣ) : sg e * sg e = 1 := by rw [← sg_mul, Int.units_mul_self]; simp [sg]

/-- A signed quaternion lies over the same rotation. -/
theorem lifts_sg {q : ℍ[ℝ]} {T : End3} (h : LiftsRotation q T) (e : ℤˣ) :
    LiftsRotation (sg e • q) T := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa [sg] using h
  · simpa [sg] using lifts_mul liftsRotation_neg_one h

/-- A quaternion over a rotation is not zero. -/
theorem ne_zero_of_lifts {q : ℍ[ℝ]} {T : End3} (h : LiftsRotation q T) : q ≠ 0 := fun h0 => by
  simpa [h0] using h.1

/-- A sign is read off from a quaternion that is not zero. -/
theorem sg_smul_cancel {q : ℍ[ℝ]} (hq : q ≠ 0) {e e' : ℤˣ} (h : sg e • q = sg e' • q) : e = e' := by
  have := smul_left_injective ℝ hq h
  exact Units.ext (Int.cast_injective (α := ℝ) this)

/-- A map with values in two opposite unit quaternions that is continuous at a point is constant
near it. -/
theorem eventually_eq_of_pm {X : Type*} [TopologicalSpace X] {f : X → ℍ[ℝ]} {a : X}
    (hf : ContinuousAt f a) (hn : ‖f a‖ = 1) (h : ∀ᶠ x in 𝓝 a, f x = f a ∨ f x = -f a) :
    ∀ᶠ x in 𝓝 a, f x = f a := by
  filter_upwards [h, hf.preimage_mem_nhds (ball_mem_nhds _ one_pos)] with x hx hb
  refine hx.resolve_right fun e => ?_
  rw [mem_preimage, mem_ball, dist_eq_norm, e, show -f a - f a = (-2 : ℝ) • f a by module,
    norm_smul, hn] at hb
  norm_num at hb

/-! ### The transport of the frames -/

variable {P : BifoldBundle A} (u : A.Index → Coord 3 → ℍ[ℝ]) (τ : A.Index → Coord 3 → End3)
  {R : Set M} (L : SpinLift P R)

/-- The change from the parallel frame of one chart to that of another. -/
def change (P : BifoldBundle A) (i j : A.Index) (m : M) : End3 :=
  star (τ j (inv A j m)) * P.transition i j (inv A i m) (inv A j m) * τ i (inv A i m)

/-- The part of `M` under a piece. -/
def area (p : A.Index × Set (Coord 3)) : Set M := A.chart p.1 '' p.2

/-- The quaternion over the change of parallel frames between two pieces. -/
def liftChange (p q : A.Index × Set (Coord 3)) (m : M) : ℍ[ℝ] :=
  star (u q.1 (inv A q.1 m)) * L.lift p q (inv A p.1 m) (inv A q.1 m) * u p.1 (inv A p.1 m)

/-- The part under a piece is open and its points come from the piece. -/
theorem area_spec (hdom : ∀ i, A.domain i = univ) (hinj : ∀ i, Function.Injective (A.chart i))
    {p : A.Index × Set (Coord 3)} (hp : p ∈ L.pieces) :
    IsOpen (area (A := A) p) ∧ ∀ m ∈ area (A := A) p,
      inv A p.1 m ∈ p.2 ∧ A.chart p.1 (inv A p.1 m) = m ∧ m ∈ range (A.chart p.1) := by
  refine ⟨A.isOpen_image _ _ (L.isOpen_piece p hp).1 (by rw [hdom]; exact subset_univ _), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [inv_chart hinj]
  exact ⟨hx, rfl, mem_range_self x⟩

variable {u τ}

/-- The changes of parallel frames compose. -/
theorem change_comp (hdom : ∀ i, A.domain i = univ)
    (hl : ∀ i x, LiftsRotation (u i x) (τ i x)) {i j l : A.Index} {m : M}
    (hi : m ∈ range (A.chart i)) (hj : m ∈ range (A.chart j)) (hk : m ∈ range (A.chart l)) :
    change τ P j l m * change τ P i j m = change τ P i l m := by
  rw [change, change, change, ← P.transition_comp i j l (inv A i m) (inv A j m) (inv A l m)
    (isRegularPoint hdom i _) (isRegularPoint hdom j _) (isRegularPoint hdom l _)
    (by rw [chart_inv hi, chart_inv hj]) (by rw [chart_inv hj, chart_inv hk])]
  simp only [mul_assoc]
  rw [← mul_assoc (τ j (inv A j m)) (star (τ j (inv A j m))), (lifts_star (hl j _)).2, one_mul]

/-- A change of parallel frames has a unit quaternion over it. -/
theorem exists_lifts_change (hdom : ∀ i, A.domain i = univ)
    (hl : ∀ i x, LiftsRotation (u i x) (τ i x)) {i j : A.Index} {m : M}
    (hi : m ∈ range (A.chart i)) (hj : m ∈ range (A.chart j)) :
    ∃ q, LiftsRotation q (change τ P i j m) := by
  obtain ⟨q, hq⟩ := exists_lifts (P.isRotation i j (inv A i m) (inv A j m)
    (isRegularPoint hdom i _) (isRegularPoint hdom j _) (by rw [chart_inv hi, chart_inv hj]))
  exact ⟨_, lifts_mul (lifts_mul (lifts_star (hl j _)).1 hq) (hl i _)⟩

/-- The quaternion between two pieces lies over the change. -/
theorem lifts_liftChange (hdom : ∀ i, A.domain i = univ)
    (hinj : ∀ i, Function.Injective (A.chart i)) (hl : ∀ i x, LiftsRotation (u i x) (τ i x))
    {p q : A.Index × Set (Coord 3)} (hp : p ∈ L.pieces) (hq : q ∈ L.pieces) {m : M}
    (hmp : m ∈ area (A := A) p) (hmq : m ∈ area (A := A) q) :
    LiftsRotation (liftChange u L p q m) (change τ P p.1 q.1 m) := by
  obtain ⟨h1, h2, -⟩ := (area_spec L hdom hinj hp).2 m hmp
  obtain ⟨h1', h2', -⟩ := (area_spec L hdom hinj hq).2 m hmq
  exact lifts_mul (lifts_mul (lifts_star (hl _ _)).1
    (L.liftsRotation p hp q hq _ h1 _ h1' (h2.trans h2'.symm))) (hl _ _)

/-- The quaternions between pieces compose. -/
theorem liftChange_comp (hdom : ∀ i, A.domain i = univ)
    (hinj : ∀ i, Function.Injective (A.chart i)) (hl : ∀ i x, LiftsRotation (u i x) (τ i x))
    {p q o : A.Index × Set (Coord 3)} (hp : p ∈ L.pieces) (hq : q ∈ L.pieces) (ho : o ∈ L.pieces)
    {m : M} (hmp : m ∈ area (A := A) p) (hmq : m ∈ area (A := A) q)
    (hmo : m ∈ area (A := A) o) :
    liftChange u L q o m * liftChange u L p q m = liftChange u L p o m := by
  obtain ⟨h1, h2, -⟩ := (area_spec L hdom hinj hp).2 m hmp
  obtain ⟨h1', h2', -⟩ := (area_spec L hdom hinj hq).2 m hmq
  obtain ⟨h1'', h2'', -⟩ := (area_spec L hdom hinj ho).2 m hmo
  rw [liftChange, liftChange, liftChange, ← L.lift_comp p hp q hq o ho _ h1 _ h1' _ h1''
    (h2.trans h2'.symm) (h2'.trans h2''.symm)]
  simp only [mul_assoc]
  rw [← mul_assoc (u q.1 (inv A q.1 m)) (star (u q.1 (inv A q.1 m))),
    (unit_mul_star (hl q.1 _).1).1, one_mul]

/-- From a piece to itself the quaternion is one. -/
theorem liftChange_self (hdom : ∀ i, A.domain i = univ)
    (hinj : ∀ i, Function.Injective (A.chart i)) (hl : ∀ i x, LiftsRotation (u i x) (τ i x))
    {p : A.Index × Set (Coord 3)} (hp : p ∈ L.pieces) {m : M} (hmp : m ∈ area (A := A) p) :
    liftChange u L p p m = 1 := by
  have hn := (lifts_liftChange L hdom hinj hl hp hp hmp hmp).1
  have h := liftChange_comp L hdom hinj hl hp hp hp hmp hmp hmp
  calc liftChange u L p p m
      = liftChange u L p p m * liftChange u L p p m * star (liftChange u L p p m) := by
        rw [mul_assoc, (unit_mul_star hn).1, mul_one]
    _ = 1 := by rw [h, (unit_mul_star hn).1]

section Flat

variable {B : FrameOneForm A} (hdom : ∀ i, A.domain i = univ)
  (hinj : ∀ i, Function.Injective (A.chart i)) (hB : P.IsConnection B)
  (hu : ∀ i, Continuous (u i)) (hτ : ∀ i, Differentiable ℝ (τ i))
  (hl : ∀ i x, LiftsRotation (u i x) (τ i x))
  (hd : ∀ i x μ, pderiv μ (τ i) x = -(B i x μ * τ i x))

include hdom hinj hB hτ hd in
/-- On a connected part of an overlap the change of parallel frames is constant. -/
theorem change_const {i j : A.Index} {V : Set (Coord 3)} (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hV : V ⊆ A.chart i ⁻¹' range (A.chart j)) {r s : Coord 3} (hr : r ∈ V) (hs : s ∈ V) :
    change τ P i j (A.chart i r) = change τ P i j (A.chart i s) := by
  have h := change_eq hB (fun x => (isRegularPoint hdom i x).2) (hτ i) (hτ j) (hd i) (hd j)
    (isLift_inv hdom hinj i j hVo hV) hVc hr hs
  rw [change, change, inv_chart hinj i r, inv_chart hinj i s]
  exact h

include hdom hinj hB hτ hd in
/-- The change of parallel frames is locally constant. -/
theorem change_eventuallyEq {i j : A.Index} {m : M} (hi : m ∈ range (A.chart i))
    (hj : m ∈ range (A.chart j)) : ∀ᶠ m' in 𝓝 m, change τ P i j m' = change τ P i j m := by
  obtain ⟨x, rfl⟩ := hi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (((continuousOn_inv hdom hinj j).1.preimage (continuous_chart hdom i)).mem_nhds
      (show x ∈ A.chart i ⁻¹' range (A.chart j) from hj))
  filter_upwards [(A.isOpen_image i _ isOpen_ball (by rw [hdom i]; exact subset_univ _)).mem_nhds
    ⟨x, mem_ball_self hε, rfl⟩] with m' hm'
  obtain ⟨r, hr, rfl⟩ := hm'
  exact change_const hdom hinj hB hτ hd isOpen_ball (convex_ball x ε).isPreconnected hball hr
    (mem_ball_self hε)

include hdom hinj hu in
/-- The quaternion between two pieces is continuous. -/
theorem continuousOn_liftChange {p q : A.Index × Set (Coord 3)} (hp : p ∈ L.pieces)
    (hq : q ∈ L.pieces) :
    ContinuousOn (liftChange u L p q) (area (A := A) p ∩ area (A := A) q) := by
  have hinv : ∀ o ∈ L.pieces, ContinuousOn (inv A o.1) (area (A := A) o) := fun o _ =>
    (continuousOn_inv hdom hinj o.1).2.mono (image_subset_range _ _)
  have hLc : ContinuousOn
      (fun m => L.lift p q (inv A p.1 m) (inv A q.1 (A.chart p.1 (inv A p.1 m))))
      (area (A := A) p ∩ area (A := A) q) := by
    refine (L.continuousOn_lift p hp q hq (A.chart p.1 ⁻¹' range (A.chart q.1))
      (inv A q.1 ∘ A.chart p.1) (isLift_inv hdom hinj p.1 q.1
        ((continuousOn_inv hdom hinj q.1).1.preimage (continuous_chart hdom p.1))
        Subset.rfl)).comp ((hinv p hp).mono inter_subset_left) fun m hm => ?_
    obtain ⟨h1, h2, -⟩ := (area_spec L hdom hinj hp).2 m hm.1
    obtain ⟨h1', -, h3'⟩ := (area_spec L hdom hinj hq).2 m hm.2
    refine ⟨⟨?_, h1⟩, ?_⟩
    · rw [mem_preimage, h2]; exact h3'
    · rw [Function.comp_apply, h2]; exact h1'
  have hL' : ContinuousOn (fun m => L.lift p q (inv A p.1 m) (inv A q.1 m))
      (area (A := A) p ∩ area (A := A) q) :=
    hLc.congr fun m hm => by simp only [((area_spec L hdom hinj hp).2 m hm.1).2.1]
  exact ((continuous_star.comp_continuousOn ((hu q.1).comp_continuousOn
    ((hinv q hq).mono inter_subset_right))).mul hL').mul
      ((hu p.1).comp_continuousOn ((hinv p hp).mono inter_subset_left))

include hdom hinj hB hu hτ hl hd in
/-- The quaternion between two pieces is locally constant. -/
theorem liftChange_eventuallyEq {p q : A.Index × Set (Coord 3)} (hp : p ∈ L.pieces)
    (hq : q ∈ L.pieces) {m : M} (hmp : m ∈ area (A := A) p) (hmq : m ∈ area (A := A) q) :
    ∀ᶠ m' in 𝓝 m, liftChange u L p q m' = liftChange u L p q m := by
  have ho := ((area_spec L hdom hinj hp).1.inter (area_spec L hdom hinj hq).1).mem_nhds ⟨hmp, hmq⟩
  refine eventually_eq_of_pm ((continuousOn_liftChange L hdom hinj hu hp hq).continuousAt ho)
    (lifts_liftChange L hdom hinj hl hp hq hmp hmq).1 ?_
  filter_upwards [ho, change_eventuallyEq hdom hinj hB hτ hd
    ((area_spec L hdom hinj hp).2 m hmp).2.2 ((area_spec L hdom hinj hq).2 m hmq).2.2] with m' h hc
  have h' := lifts_liftChange L hdom hinj hl hp hq h.1 h.2
  rw [hc] at h'
  exact eq_or_neg_of_lifts h' (lifts_liftChange L hdom hinj hl hp hq hmp hmq)

include hdom hinj hB hu hτ hl hd in
/-- Over a chart inside the set of the lift the lift has a parallel section: for each piece a
quaternion over the change of parallel frames to the chart, locally constant and compatible with
the quaternions between the pieces. -/
theorem exists_section (plus : A.Index) (hplus : range (A.chart plus) ⊆ R) :
    ∃ Z : A.Index × Set (Coord 3) → M → ℍ[ℝ], ∀ p ∈ L.pieces,
      ∀ m ∈ area (A := A) p ∩ range (A.chart plus),
        LiftsRotation (Z p m) (change τ P p.1 plus m) ∧ (∀ᶠ m' in 𝓝 m, Z p m' = Z p m) ∧
          ∀ q ∈ L.pieces, m ∈ area (A := A) q → Z q m * liftChange u L p q m = Z p m := by
  classical
  choose Q hQ hQ' using fun y : Coord 3 =>
    L.exists_piece (A.chart plus y) (hplus (mem_range_self y))
  have hmem : ∀ y, A.chart plus y ∈ area (A := A) (Q y) := fun y => hQ' y
  have hrange : ∀ {y : Coord 3} {p : A.Index × Set (Coord 3)},
      A.chart plus y ∈ area (A := A) p → A.chart plus y ∈ range (A.chart p.1) :=
    fun {y p} h => image_subset_range _ _ h
  choose g hg using fun y : Coord 3 => exists_lifts_change (u := u) (P := P) hdom hl
    (hrange (hmem y)) (mem_range_self (f := A.chart plus) y)
  let φ : Coord 3 → Coord 3 → ℤˣ := fun y z =>
    if g z * liftChange u L (Q y) (Q z) (A.chart plus z) = g y then 1 else -1
  let good : Coord 3 → Coord 3 → Prop := fun y z => A.chart plus z ∈ area (A := A) (Q y) ∧
    change τ P (Q y).1 plus (A.chart plus z) = change τ P (Q y).1 plus (A.chart plus y)
  have hgood : ∀ y, ∀ᶠ z in 𝓝 y, good y z := fun y =>
    ((continuous_chart hdom plus).continuousAt.eventually
      ((area_spec L hdom hinj (hQ y)).1.mem_nhds (hmem y))).and
        ((continuous_chart hdom plus).continuousAt.eventually
          (change_eventuallyEq hdom hinj hB hτ hd (hrange (hmem y)) (mem_range_self y)))
  have hspec : ∀ y z, good y z →
      g z * liftChange u L (Q y) (Q z) (A.chart plus z) = sg (φ y z) • g y := by
    intro y z h
    have h' := lifts_mul (hg z) (lifts_liftChange L hdom hinj hl (hQ y) (hQ z) h.1 (hmem z))
    rw [change_comp hdom hl (hrange h.1) (hrange (hmem z)) (mem_range_self z), h.2] at h'
    rcases eq_or_neg_of_lifts h' (hg y) with e | e
    · simp [φ, sg, e]
    · have hne : -g y ≠ g y := fun h0 => ne_zero_of_lifts (hg y) (by
        have h2 : (2 : ℝ) • g y = 0 := by rw [two_smul]; nth_rw 1 [← h0]; simp
        simpa using h2)
      simp [φ, sg, e, hne]
  have hφ : IsLocalCocycle φ := by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · simp [φ, liftChange_self L hdom hinj hl (hQ y) (hmem y)]
    · filter_upwards [(hgood y).eventually_nhds] with z hz
      have hzy := hz.self_of_nhds
      filter_upwards [hz, hgood z, (continuous_chart hdom plus).continuousAt.eventually
        (liftChange_eventuallyEq L hdom hinj hB hu hτ hl hd (hQ y) (hQ z) hzy.1 (hmem z))]
        with t hyt hzt hk
      refine sg_smul_cancel (ne_zero_of_lifts (hg y)) ?_
      rw [← hspec y t hyt, ← liftChange_comp L hdom hinj hl (hQ y) (hQ z) (hQ t) hyt.1 hzt.1
        (hmem t), ← mul_assoc, hspec z t hzt, hk, smul_mul_assoc, hspec y z hzy, smul_smul,
        sg_mul, mul_comm]
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ := hφ.isCoveringMap.existsUnique_continuousMap_lifts
    (ContinuousMap.id (Coord 3)) 0 ⟨0, 1⟩ rfl
  have hpt : ∀ y, (σ y).point = y := fun y => congrFun hσ y
  have hs : ∀ y, ∀ᶠ z in 𝓝 y, (σ z).value = (σ y).value * φ y z := by
    intro y
    obtain ⟨U, hU, hUo, hyU⟩ := _root_.eventually_nhds_iff.1 (hφ.trans y)
    have ho : IsOpen {e : IsLocalCocycle.Total φ |
        e.point ∈ U ∧ e.value = (σ y).value * φ y e.point} := fun e he => by
      filter_upwards [hUo.mem_nhds he.1, hU e.point he.1] with z hz hz'
      exact ⟨hz, by rw [he.2, hz', mul_assoc]⟩
    have hy : (σ y).point ∈ U ∧ (σ y).value = (σ y).value * φ y (σ y).point := by
      rw [hpt, hφ.self, mul_one]
      exact ⟨hyU, rfl⟩
    filter_upwards [σ.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hy)] with z hz
    simpa [hpt] using hz.2
  let Z : A.Index × Set (Coord 3) → M → ℍ[ℝ] := fun p m =>
    sg (σ (inv A plus m)).value •
      (g (inv A plus m) * liftChange u L p (Q (inv A plus m)) m)
  refine ⟨Z, fun p hp m hm => ?_⟩
  obtain ⟨hmp, y, rfl⟩ := hm
  have hy : inv A plus (A.chart plus y) = y := inv_chart hinj plus y
  refine ⟨?_, ?_, fun q hq hmq => ?_⟩
  · have h := lifts_mul (hg y) (lifts_liftChange L hdom hinj hl hp (hQ y) hmp (hmem y))
    rw [change_comp hdom hl (hrange hmp) (hrange (hmem y)) (mem_range_self y)] at h
    simp only [Z, hy]
    exact lifts_sg h _
  · have hinv : ContinuousAt (inv A plus) (A.chart plus y) :=
      (continuousOn_inv hdom hinj plus).2.continuousAt
        ((continuousOn_inv hdom hinj plus).1.mem_nhds (mem_range_self y))
    filter_upwards [(area_spec L hdom hinj hp).1.mem_nhds hmp,
      (continuousOn_inv hdom hinj plus).1.mem_nhds (mem_range_self y),
      liftChange_eventuallyEq L hdom hinj hB hu hτ hl hd hp (hQ y) hmp (hmem y),
      hinv.tendsto.eventually (hy.symm ▸ hgood y),
      hinv.tendsto.eventually (hy.symm ▸ hs y)] with m' hm'p hm' hk hgd hsv
    obtain ⟨z, rfl⟩ := hm'
    rw [inv_chart hinj plus z, hy] at hgd hsv
    simp only [Z, hy, inv_chart hinj]
    rw [← liftChange_comp L hdom hinj hl hp (hQ y) (hQ z) hm'p hgd.1 (hmem z), ← mul_assoc,
      hspec y z hgd, hk, hsv, sg_mul, smul_mul_assoc, smul_smul, mul_assoc, sg_mul_self, mul_one]
  · simp only [Z, hy]
    rw [smul_mul_assoc, mul_assoc,
      liftChange_comp L hdom hinj hl hp hq (hQ y) hmp hmq (hmem y)]

end Flat

/-- **A flat connection has no marking around a capped locus.**  If one chart lies in the set of
the lift, the part off `w` of a second chart lies in the first, and the two charts overlap in a
connected set, then no lift of a bundle with a flat connection is a marking by `w`, provided `w`
meets the second chart. -/
theorem not_isMarking (hdom : ∀ i, A.domain i = univ)
    (hinj : ∀ i, Function.Injective (A.chart i)) {B : FrameOneForm A} (hB : P.IsConnection B)
    (hflat : ∀ i x μ ν, curvature B i x μ ν = 0) {w : Set M} {plus minus : A.Index}
    (hplus : range (A.chart plus) ⊆ R)
    (hminus : range (A.chart minus) \ w ⊆ range (A.chart plus))
    (hpre : IsPreconnected (A.chart plus ⁻¹' range (A.chart minus))) {m : M} (hm : m ∈ w)
    (hm' : m ∈ range (A.chart minus)) : ¬ L.IsMarking univ w := by
  intro hmark
  choose u τ hu hτ hl hd using fun i => exists_frame hB (hdom i) (hflat i)
  obtain ⟨Z, hZ⟩ := exists_section L hdom hinj hB hu hτ hl hd plus hplus
  obtain ⟨c, hc⟩ : ∃ c, ∀ m ∈ range (A.chart plus) ∩ range (A.chart minus),
      LiftsRotation c (change τ P plus minus m) := by
    rcases (range (A.chart plus) ∩ range (A.chart minus)).eq_empty_or_nonempty with e | ⟨m₀, h₀⟩
    · exact ⟨1, by simp [e]⟩
    · obtain ⟨c, hc⟩ := exists_lifts_change (P := P) hdom hl h₀.1 h₀.2
      obtain ⟨x₀, rfl⟩ := h₀.1
      refine ⟨c, ?_⟩
      rintro _ ⟨⟨x, rfl⟩, h⟩
      rw [change_const hdom hinj hB hτ hd
        ((continuousOn_inv hdom hinj minus).1.preimage (continuous_chart hdom plus)) hpre
        Subset.rfl (show x ∈ A.chart plus ⁻¹' range (A.chart minus) from h) h₀.2]
      exact hc
  let F : A.Index × Set (Coord 3) → M → ℍ[ℝ] := fun p m =>
    u minus (inv A minus m) * c * star (u plus (inv A plus m)) *
      (u plus (inv A plus m) * Z p m * star (u p.1 (inv A p.1 m)))
  let L' : SpinLift P (range (A.chart minus)) :=
    { pieces := {(minus, univ)}
      isOpen_piece := fun p hp => by
        rw [mem_singleton_iff.1 hp]
        exact ⟨isOpen_univ, fun x _ => ⟨isRegularPoint hdom _ x, mem_range_self x⟩⟩
      exists_piece := fun m hm => by
        obtain ⟨x, rfl⟩ := hm
        exact ⟨_, rfl, x, mem_univ x, rfl⟩
      lift := fun _ _ _ _ => 1
      liftsRotation := fun p hp q hq x _ y _ e => by
        rw [mem_singleton_iff] at hp hq
        subst hp hq
        obtain rfl : x = y := hinj minus e
        rw [P.transition_self _ _ (isRegularPoint hdom _ x)]
        exact liftsRotation_one
      lift_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => one_mul 1
      continuousOn_lift := fun _ _ _ _ _ _ _ => continuousOn_const }
  refine (hmark.2 m ⟨⟨hm, mem_univ m⟩, notMem_empty m⟩).2 (range (A.chart minus))
    (continuousOn_inv hdom hinj minus).1 hm' (by simp) L'
    ⟨fun p _ x _ => F p (A.chart p.1 x), ?_, ?_, ?_⟩
  · intro p hp q hq x hx y _ e hT
    rw [mem_singleton_iff.1 hq] at e ⊢
    set m' := A.chart p.1 x
    have hpl : m' ∈ range (A.chart plus) := hminus hT
    have hx' : inv A p.1 m' = x := inv_chart hinj p.1 x
    have hy' : inv A minus m' = y := by rw [e]; exact inv_chart hinj minus y
    obtain ⟨hz, -, -⟩ := hZ p hp m' ⟨⟨x, hx, rfl⟩, hpl⟩
    have h1 := hc m' ⟨hpl, hT.1⟩
    have h := lifts_mul (lifts_mul (lifts_mul (hl minus (inv A minus m')) h1)
      (lifts_star (hl plus (inv A plus m'))).1)
      (lifts_mul (lifts_mul (hl plus (inv A plus m')) hz) (lifts_star (hl p.1 (inv A p.1 m'))).1)
    have key : ∀ i j, τ j (inv A j m') * change τ P i j m' * star (τ i (inv A i m')) =
        P.transition i j (inv A i m') (inv A j m') := fun i j => by
      rw [change, ← mul_assoc, ← mul_assoc, (lifts_star (hl j _)).2, one_mul, mul_assoc,
        (lifts_star (hl i _)).2, mul_one]
    rw [key, key, hx', hy', P.transition_comp p.1 plus minus x (inv A plus m') y
      (isRegularPoint hdom _ x) (isRegularPoint hdom _ _) (isRegularPoint hdom _ y)
      (chart_inv hpl).symm ((chart_inv hpl).trans e)] at h
    rw [mul_one]
    simp only [F, m', hx', hy'] at *
    exact h
  · intro p hp p' hp' q _ q' _ x hx x' hx' y _ y' _ e _ _ hT
    show F p' (A.chart p'.1 x') * L.lift p p' x x' = 1 * F p (A.chart p.1 x)
    rw [one_mul, ← e]
    set m' := A.chart p.1 x
    have hi : inv A p.1 m' = x := inv_chart hinj p.1 x
    have hi' : inv A p'.1 m' = x' := by rw [e]; exact inv_chart hinj p'.1 x'
    have hK := (hZ p hp m' ⟨⟨x, hx, rfl⟩, hminus hT⟩).2.2 p' hp' ⟨x', hx', e.symm⟩
    simp only [F, ← hK, liftChange, hi, hi', mul_assoc]
    rw [(unit_mul_star (hl p.1 x).1).1, mul_one]
  · intro p hp q _ U ψ _
    have hF : ContinuousOn (F p)
        (area (A := A) p ∩ range (A.chart plus) ∩ range (A.chart minus)) := by
      intro m' hm''
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm''
      have cinv : ∀ i, m' ∈ range (A.chart i) → ContinuousAt (fun m => u i (inv A i m)) m' :=
        fun i hi => (hu i).continuousAt.comp ((continuousOn_inv hdom hinj i).2.continuousAt
          ((continuousOn_inv hdom hinj i).1.mem_nhds hi))
      have hz : ContinuousAt (Z p) m' :=
        continuousAt_const.congr (EventuallyEq.symm (hZ p hp m' ⟨h1, h2⟩).2.1)
      exact ((((cinv minus h3).mul continuousAt_const).mul
        (continuous_star.continuousAt.comp (cinv plus h2))).mul
          (((cinv plus h2).mul hz).mul (continuous_star.continuousAt.comp
            (cinv p.1 ((area_spec L hdom hinj hp).2 m' h1).2.2)))).continuousWithinAt
    refine hF.comp (continuous_chart hdom p.1).continuousOn fun r hr => ?_
    exact ⟨⟨⟨r, hr.1.2, rfl⟩, hminus hr.2.2⟩, hr.2.2.1⟩

end FarTopology.Excision.FlatMarking

end
