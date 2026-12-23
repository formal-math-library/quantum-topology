/-
The universal covering of an irreducible 3-manifold, as the additivity of the simplicial volume
uses it.
-/
import Canon.Bridge.Proofs.Manifold3.PiTwo
import Canon.Lemmas.Covering.DeckLifts
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SigmaCompact
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularHomology.Bounded.Fillings
import Canon.Lemmas.SingularHomology.CoefficientChange
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.SingularHomology.RelativeChainClass
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.Topology.PathSquare
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible

/-!
# The universal covering

The universal covering `E` of a compact orientable irreducible 3-manifold has trivial fundamental
group and, by the sphere theorem, trivial second homotopy, so maps of the boundaries of simplices
of dimension at most three extend.  If the manifold contains a π₁-injective torus then `E` is not
compact, so its third homology vanishes and cocycles of degree three kill cycles.  The loops of a
torus commute, so the deck transformations that keep a lifted torus commute
(`IsCoveringMap.commute_of_image_component`).

## Main results

* `Manifold3.Additivity.exists_universalCover`: the covering.
* `Manifold3.Additivity.hasFillings`: fillings up to dimension three.
* `Manifold3.Additivity.cocyclesVanish`: cocycles vanish on 3-cycles.
* `Manifold3.Additivity.noncompactSpace_of_infinite`: the covering is not compact.
* `Manifold3.Additivity.torus_loops_commute`: the loops of a torus commute.
-/

open Set Topology Finsupp SingularSubdivision AlgebraicTopology
open scoped Manifold ContDiff Topology.Homotopy

universe u

noncomputable section

namespace Manifold3.Additivity

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

variable {E : Type u} [TopologicalSpace E] {p : E → M}

/-- A covering of a 3-manifold has charts in the half space. -/
theorem exists_chart_halfSpace (hp : IsCoveringMap p) (y : E) :
    ∃ (U : Set E) (φ : U → EuclideanHalfSpace 3), IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := by
  obtain ⟨e, hy, he⟩ := hp.isLocalHomeomorph y
  have hy' : y ∈ (e.trans (chartAt (EuclideanHalfSpace 3) (p y))).source :=
    ⟨hy, by show e y ∈ (chartAt (EuclideanHalfSpace 3) (p y)).source; rw [← congrFun he y]; exact mem_chart_source _ _⟩
  exact ⟨_, _, OpenPartialHomeomorph.open_source _, hy',
    OpenPartialHomeomorph.isOpenEmbedding_restrict _⟩

/-- **A connected 3-manifold has a universal covering.** -/
theorem exists_universalCover [T2Space M] [CompactSpace M] [ConnectedSpace M] :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → M), IsCoveringMap p ∧
      Function.Surjective p ∧ SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
        T2Space E ∧ NormalSpace E := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨E, _, p, hp, hs, hsc⟩ := (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners
    (𝓡∂ 3) M).exists_isCoveringMap_simplyConnectedSpace
  have := hp.t2Space
  have := weaklyLocallyCompactSpace_of_charts (exists_chart_halfSpace hp)
  have := hp.sigmaCompactSpace
  exact ⟨E, inferInstance, p, hp, hs, hsc, hp.isLocalHomeomorph.locallyPathConnectedSpace,
    inferInstance, NormalSpace.of_regularSpace_lindelofSpace⟩

/-- The first homotopy groups of a simply connected space vanish. -/
theorem subsingleton_piOne [SimplyConnectedSpace E] (e : E) : Subsingleton (π_ 1 E e) := by
  have : Subsingleton (FundamentalGroup E e) := ⟨fun a b => by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    exact Quotient.sound (SimplyConnectedSpace.paths_homotopic a b)⟩
  exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton

/-- The boundary of a simplex. -/
private abbrev Bdry (n : ℕ) : Set (stdSimplex ℝ (Fin (n + 1 + 1))) := {x | ∃ i, x.1 i = 0}

/-- A map of the boundary of a simplex extends if the boundary is a cube with its boundary
collapsed and the homotopy groups vanish. -/
private theorem extend_of_collapse {X : Type u} [TopologicalSpace X] {n : ℕ}
    (hπ : ∀ e : X, Subsingleton (π_ n X e)) (c : C(Fin n → unitInterval, Bdry n))
    (hs : Function.Surjective c) (b : Bdry n) (hb : ∀ y ∈ Cube.boundary (Fin n), c y = b)
    (hc : ∀ y y', c y = c y' →
      y = y' ∨ (y ∈ Cube.boundary (Fin n) ∧ y' ∈ Cube.boundary (Fin n)))
    (f : C(Bdry n, X)) :
    ∃ F : C(stdSimplex ℝ (Fin (n + 1 + 1)), X), ∀ x : Bdry n, F x.1 = f x := by
  let g : GenLoop (Fin n) X (f b) := ⟨f.comp c, fun y hy => congrArg f (hb y hy)⟩
  let k : GenLoop (Fin n) X (f b) := GenLoop.const
  have h : @Eq (π_ n X (f b)) (Quotient.mk _ g) (Quotient.mk _ k) :=
    @Subsingleton.elim _ (hπ (f b)) _ _
  have h' := Quotient.exact h
  have h'' : GenLoop.Homotopic g k := h'
  obtain ⟨H⟩ := h''
  let K : C(unitInterval × (Fin n → unitInterval), X) := H.toHomotopy.toContinuousMap
  have K0 : ∀ y, K (0, y) = f (c y) := fun y => H.toHomotopy.apply_zero y
  have K1 : ∀ y, K (1, y) = f b := fun y => H.toHomotopy.apply_one y
  have Kb : ∀ t, ∀ y ∈ Cube.boundary (Fin n), K (t, y) = f b := fun t y hy =>
    (H.eq_fst t hy).trans (congrArg f (hb y hy))
  have hu0 : ∀ (x : Bdry n) j, 0 ≤ x.1.1 j := fun x j => x.1.2.1 j
  have hu1 : ∀ x : Bdry n, ∑ j, x.1.1 j = 1 := fun x => x.1.2.2
  have hN : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℝ, 0 < r ∧ ((n : ℝ) + 1 + 1) * r = 1 :=
    ⟨((n : ℝ) + 1 + 1)⁻¹, inv_pos.2 hN, mul_inv_cancel₀ hN.ne'⟩
  let q : unitInterval × (Fin n → unitInterval) → stdSimplex ℝ (Fin (n + 1 + 1)) := fun z =>
    ⟨fun j => (1 - (z.1 : ℝ)) * (c z.2).1.1 j + (z.1 : ℝ) * r,
      fun j => add_nonneg (mul_nonneg (sub_nonneg.2 z.1.2.2) (hu0 (c z.2) j))
        (mul_nonneg z.1.2.1 hr.le), by
      show ∑ j, ((1 - (z.1 : ℝ)) * (c z.2).1.1 j + (z.1 : ℝ) * r) = 1
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hu1 (c z.2),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linear_combination (z.1 : ℝ) * hr1⟩
  have hcj : ∀ j, Continuous fun z : unitInterval × (Fin n → unitInterval) => (c z.2).1.1 j :=
    fun j => (continuous_apply j).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp (c.continuous.comp continuous_snd)))
  have htc : Continuous fun z : unitInterval × (Fin n → unitInterval) => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hqc : Continuous q := Continuous.subtype_mk (continuous_pi fun j =>
    ((continuous_const.sub htc).mul (hcj j)).add (htc.mul continuous_const)) _
  have hqs : Function.Surjective q := by
    intro x
    have hx1 : ∑ j, x.1 j = 1 := x.2.2
    obtain ⟨i, hi⟩ : ∃ i, ∀ j, x.1 i ≤ x.1 j := Finite.exists_min fun j => x.1 j
    have hi0 : 0 ≤ x.1 i := x.2.1 i
    have hsum : ∑ j, (x.1 j - x.1 i) = 1 - ((n : ℝ) + 1 + 1) * x.1 i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hx1, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    have hle : ∀ j, x.1 j - x.1 i ≤ 1 - ((n : ℝ) + 1 + 1) * x.1 i := fun j => by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun j => x.1 j - x.1 i)
        (fun k _ => sub_nonneg.2 (hi k)) (Finset.mem_univ j)
    have ht1 : ((n : ℝ) + 1 + 1) * x.1 i ≤ 1 := by linarith [hle i]
    by_cases h1 : ((n : ℝ) + 1 + 1) * x.1 i = 1
    · have hxr : x.1 i = r := mul_left_cancel₀ hN.ne' (h1.trans hr1.symm)
      refine ⟨(1, fun _ => 0), Subtype.ext (funext fun j => ?_)⟩
      have hj : x.1 j = x.1 i := le_antisymm (by linarith [hle j]) (hi j)
      show (1 - (1 : ℝ)) * (c fun _ => 0).1.1 j + (1 : ℝ) * r = x.1 j
      rw [hj, hxr]
      ring
    · have hd : 0 < 1 - ((n : ℝ) + 1 + 1) * x.1 i := sub_pos.2 (lt_of_le_of_ne ht1 h1)
      obtain ⟨s, hs0, hs1⟩ : ∃ s : ℝ, 0 ≤ s ∧ (1 - ((n : ℝ) + 1 + 1) * x.1 i) * s = 1 :=
        ⟨(1 - ((n : ℝ) + 1 + 1) * x.1 i)⁻¹, (inv_pos.2 hd).le, mul_inv_cancel₀ hd.ne'⟩
      let z : Bdry n := ⟨⟨fun j => (x.1 j - x.1 i) * s,
        fun j => mul_nonneg (sub_nonneg.2 (hi j)) hs0, by
          show ∑ j, (x.1 j - x.1 i) * s = 1
          rw [← Finset.sum_mul, hsum]
          exact hs1⟩, ⟨i, by
          show (x.1 i - x.1 i) * s = 0
          rw [sub_self, zero_mul]⟩⟩
      obtain ⟨y, hy⟩ := hs z
      refine ⟨(⟨((n : ℝ) + 1 + 1) * x.1 i, mul_nonneg hN.le hi0, ht1⟩, y),
        Subtype.ext (funext fun j => ?_)⟩
      show (1 - ((n : ℝ) + 1 + 1) * x.1 i) * (c y).1.1 j + ((n : ℝ) + 1 + 1) * x.1 i * r = x.1 j
      rw [hy]
      show (1 - ((n : ℝ) + 1 + 1) * x.1 i) * ((x.1 j - x.1 i) * s) +
        ((n : ℝ) + 1 + 1) * x.1 i * r = x.1 j
      linear_combination (x.1 j - x.1 i) * hs1 + x.1 i * hr1
  have hw : ∀ z z', q z = q z' → K z = K z' := by
    rintro ⟨t, y⟩ ⟨t', y'⟩ h
    have h1 : ∀ j, (1 - (t : ℝ)) * (c y).1.1 j + (t : ℝ) * r =
        (1 - (t' : ℝ)) * (c y').1.1 j + (t' : ℝ) * r :=
      fun j => congrFun (congrArg Subtype.val h) j
    obtain ⟨i, hi⟩ : ∃ i, (c y).1.1 i = 0 := (c y).2
    obtain ⟨i', hi'⟩ : ∃ i, (c y').1.1 i = 0 := (c y').2
    have h2 := h1 i
    have h3 := h1 i'
    rw [hi, mul_zero, zero_add] at h2
    rw [hi', mul_zero, zero_add] at h3
    have h4 : 0 ≤ (1 - (t' : ℝ)) * (c y').1.1 i :=
      mul_nonneg (sub_nonneg.2 t'.2.2) (hu0 (c y') i)
    have h5 : 0 ≤ (1 - (t : ℝ)) * (c y).1.1 i' :=
      mul_nonneg (sub_nonneg.2 t.2.2) (hu0 (c y) i')
    have htt : (t : ℝ) = t' := le_antisymm (le_of_mul_le_mul_right (by linarith) hr)
      (le_of_mul_le_mul_right (by linarith) hr)
    have htt' : t = t' := Subtype.ext htt
    by_cases ht : t' = 1
    · rw [htt', ht]
      exact (K1 y).trans (K1 y').symm
    · have hcy : c y = c y' := Subtype.ext (Subtype.ext (funext fun j => by
        have h6 := h1 j
        rw [htt] at h6
        exact mul_left_cancel₀ (sub_ne_zero.2 fun h => ht (Subtype.ext h.symm))
          (add_right_cancel h6)))
      rcases hc y y' hcy with h7 | ⟨h7, h8⟩
      · rw [htt', h7]
      · exact (Kb t y h7).trans (Kb t' y' h8).symm
  have hq : IsQuotientMap q := by
    exact hqc.isClosedMap.isQuotientMap hqc hqs
  have hF : ∀ z, K (Function.surjInv hqs (q z)) = K z := fun z =>
    hw _ _ (Function.surjInv_eq hqs (q z))
  refine ⟨⟨fun x => K (Function.surjInv hqs x), hq.continuous_iff.2 ?_⟩, fun x => ?_⟩
  · have h1 : (fun x => K (Function.surjInv hqs x)) ∘ q = K := funext hF
    rw [h1]
    exact K.continuous
  · obtain ⟨y, rfl⟩ := hs x
    have hq0 : q (0, y) = (c y).1 := Subtype.ext (funext fun j => by
      show (1 - (0 : ℝ)) * (c y).1.1 j + (0 : ℝ) * r = (c y).1.1 j
      ring)
    show K (Function.surjInv hqs (c y).1) = f (c y)
    rw [← hq0]
    exact (hF (0, y)).trans (K0 y)

/-- The least coordinate is continuous. -/
private theorem exists_least (k : ℕ) : ∃ m : (Fin (k + 1) → ℝ) → ℝ, Continuous m ∧
    (∀ w j, m w ≤ w j) ∧ ∀ w, ∃ j, w j = m w := by
  induction k with
  | zero =>
    exact ⟨fun w => w 0, continuous_apply 0,
      fun w j => (congrArg w (Subsingleton.elim (α := Fin 1) 0 j)).le, fun w => ⟨0, rfl⟩⟩
  | succ k ih =>
    obtain ⟨m, hm, h1, h2⟩ := ih
    refine ⟨fun w => min (w 0) (m fun j => w j.succ), (continuous_apply 0).min
      (hm.comp (continuous_pi fun j => continuous_apply j.succ)), fun w j => ?_, fun w => ?_⟩
    · induction j using Fin.cases with
      | zero => exact min_le_left _ _
      | succ j => exact (min_le_right _ _).trans (h1 _ j)
    · obtain ⟨j, hj⟩ := h2 fun j => w j.succ
      rcases min_choice (w 0) (m fun j => w j.succ) with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨j.succ, hj.trans h.symm⟩

/-- Nonconstant vectors are positive multiples of boundary points, up to constants. -/
private theorem exists_normalize {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (w : Y → Fin (n + 1 + 1) → ℝ) (hw : Continuous w) (hne : ∀ y, ∃ i j, w y i ≠ w y j) :
    ∃ c : C(Y, Bdry n), ∀ y, ∃ l k : ℝ, 0 < l ∧ ∀ j, w y j = l * (c y).1.1 j + k := by
  obtain ⟨m, hm, hle, hex⟩ := exists_least (n + 1)
  have hwj : ∀ j, Continuous fun y => w y j := fun j => (continuous_apply j).comp hw
  have hmw : Continuous fun y => m (w y) := hm.comp hw
  let T : Y → ℝ := fun y => ∑ j, (w y j - m (w y))
  have hT : Continuous T := by
    show Continuous fun y => ∑ j, (w y j - m (w y))
    exact continuous_finset_sum _ fun j _ => (hwj j).sub hmw
  have hT0 : ∀ y, 0 < T y := fun y => by
    by_contra h
    have h0 : T y ≤ 0 := not_lt.1 h
    have h1 : ∀ j, w y j = m (w y) := fun j => by
      have h2 : w y j - m (w y) ≤ T y :=
        Finset.single_le_sum (f := fun j => w y j - m (w y))
          (fun k _ => sub_nonneg.2 (hle _ k)) (Finset.mem_univ j)
      exact le_antisymm (by linarith) (hle _ j)
    obtain ⟨i, j, hij⟩ := hne y
    exact hij ((h1 i).trans (h1 j).symm)
  let v : Y → stdSimplex ℝ (Fin (n + 1 + 1)) := fun y => ⟨fun j => (w y j - m (w y)) * (T y)⁻¹,
    fun j => mul_nonneg (sub_nonneg.2 (hle _ j)) (inv_pos.2 (hT0 y)).le, by
      show ∑ j, (w y j - m (w y)) * (T y)⁻¹ = 1
      rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ (hT0 y).ne'⟩
  have hv : Continuous v := Continuous.subtype_mk (continuous_pi fun j =>
    ((hwj j).sub hmw).mul (hT.inv₀ fun y => (hT0 y).ne')) _
  have hb : ∀ y, v y ∈ Bdry n := fun y => by
    obtain ⟨j, hj⟩ := hex (w y)
    exact ⟨j, by
      show (w y j - m (w y)) * (T y)⁻¹ = 0
      rw [hj, sub_self, zero_mul]⟩
  refine ⟨⟨fun y => ⟨v y, hb y⟩, hv.subtype_mk hb⟩,
    fun y => ⟨T y, m (w y), hT0 y, fun j => ?_⟩⟩
  have h := mul_inv_cancel₀ (hT0 y).ne'
  show w y j = T y * ((w y j - m (w y)) * (T y)⁻¹) + m (w y)
  linear_combination -(w y j - m (w y)) * h

private theorem bdry_unique {n : ℕ} {u v : Bdry n} {l l' k k' : ℝ} (hl : 0 < l) (hl' : 0 < l')
    (h : ∀ j, l * u.1.1 j + k = l' * v.1.1 j + k') : u = v := by
  obtain ⟨i, hi⟩ : ∃ i, u.1.1 i = 0 := u.2
  obtain ⟨i', hi'⟩ : ∃ i, v.1.1 i = 0 := v.2
  have h1 := h i
  have h2 := h i'
  rw [hi] at h1
  rw [hi'] at h2
  have h3 : 0 ≤ l' * v.1.1 i := mul_nonneg hl'.le (v.1.2.1 i)
  have h4 : 0 ≤ l * u.1.1 i' := mul_nonneg hl.le (u.1.2.1 i')
  have hk : k = k' := by linarith
  have h5 : ∀ j, l * u.1.1 j = l' * v.1.1 j := fun j => by linarith [h j]
  have hu : ∑ j, u.1.1 j = 1 := u.1.2.2
  have hv : ∑ j, v.1.1 j = 1 := v.1.2.2
  have h6 : ∑ j, l * u.1.1 j = ∑ j, l' * v.1.1 j := Finset.sum_congr rfl fun j _ => h5 j
  rw [← Finset.mul_sum, ← Finset.mul_sum, hu, hv, mul_one, mul_one] at h6
  exact Subtype.ext (Subtype.ext (funext fun j =>
    mul_left_cancel₀ hl.ne' ((h5 j).trans (by rw [h6]))))

private def cubeProd {n : ℕ} (a : Fin n → ℝ) : ℝ := ∏ i, (1 / 4 - a i ^ 2)

private def cubeSq {n : ℕ} (a : Fin n → ℝ) : ℝ := ∑ i, a i ^ 2

private def cubeShift {n : ℕ} (y : Fin n → unitInterval) : Fin n → ℝ :=
  fun i => (y i : ℝ) - 1 / 2

private def cubeVec {n : ℕ} (a : Fin n → ℝ) : Fin (n + 1 + 1) → ℝ :=
  Matrix.vecCons (cubeSq a - cubeProd a) (Matrix.vecCons 0 fun i => cubeProd a * a i)

private theorem continuous_cubeProd {n : ℕ} :
    Continuous (cubeProd : (Fin n → ℝ) → ℝ) := by
  show Continuous fun a : Fin n → ℝ => ∏ i, (1 / 4 - a i ^ 2)
  exact continuous_finset_prod _ fun i _ => continuous_const.sub ((continuous_apply i).pow 2)

private theorem continuous_cubeSq {n : ℕ} : Continuous (cubeSq : (Fin n → ℝ) → ℝ) := by
  show Continuous fun a : Fin n → ℝ => ∑ i, a i ^ 2
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2

private theorem cubeSq_zero {n : ℕ} {a : Fin n → ℝ} (h : ∀ i, a i = 0) : cubeSq a = 0 := by
  show ∑ i, a i ^ 2 = 0
  exact Finset.sum_eq_zero fun i _ => by rw [h i]; norm_num

private theorem cubeProd_pos {n : ℕ} {a : Fin n → ℝ} (h : ∀ i, a i = 0) : 0 < cubeProd a := by
  show 0 < ∏ i, (1 / 4 - a i ^ 2)
  exact Finset.prod_pos fun i _ => by rw [h i]; norm_num

private theorem cubeSq_pos {n : ℕ} {a : Fin n → ℝ} (hD : cubeProd a = 0) : 0 < cubeSq a := by
  by_contra h
  have ha : ∀ i, a i = 0 := fun i => by
    have h1 : a i ^ 2 ≤ cubeSq a := Finset.single_le_sum (f := fun i => a i ^ 2)
      (fun k _ => sq_nonneg (a k)) (Finset.mem_univ i)
    exact (pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (h1.trans (not_lt.1 h)) (sq_nonneg (a i)))
  exact (cubeProd_pos ha).ne' hD

private theorem collapse_zero {n : ℕ} {a a' : Fin n → ℝ} {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l')
    (hD : cubeProd a = 0) (hD' : 0 ≤ cubeProd a')
    (h0 : l' * (cubeSq a - cubeProd a) = l * (cubeSq a' - cubeProd a'))
    (h : ∀ i, l' * (cubeProd a * a i) = l * (cubeProd a' * a' i)) : cubeProd a' = 0 := by
  by_contra hne
  have ha' : ∀ i, a' i = 0 := fun i => by
    have h1 := h i
    rw [hD, zero_mul, mul_zero] at h1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hl.ne')).resolve_left hne
  rw [hD, cubeSq_zero ha'] at h0
  have h2 := mul_pos hl' (cubeSq_pos hD)
  have h3 := mul_nonneg hl.le hD'
  linarith

private theorem collapse_le {n : ℕ} {a a' : Fin n → ℝ} {l l' : ℝ} (hl' : 0 < l')
    (ha : ∀ i, 0 ≤ 1 / 4 - a i ^ 2) (hD : 0 < cubeProd a) (hD' : 0 < cubeProd a')
    (h0 : l' * (cubeSq a - cubeProd a) = l * (cubeSq a' - cubeProd a'))
    (h : ∀ i, l' * (cubeProd a * a i) = l * (cubeProd a' * a' i)) :
    l * cubeProd a' ≤ l' * cubeProd a := by
  by_contra hlt
  have hpq : l' * cubeProd a < l * cubeProd a' := not_le.1 hlt
  have hp : 0 < l' * cubeProd a := mul_pos hl' hD
  have hq : 0 < l * cubeProd a' := hp.trans hpq
  have h' : ∀ i, (l' * cubeProd a) ^ 2 * a i ^ 2 = (l * cubeProd a') ^ 2 * a' i ^ 2 := fun i => by
    linear_combination (l' * (cubeProd a * a i) + l * (cubeProd a' * a' i)) * h i
  have hsq : ∀ i, a' i ^ 2 ≤ a i ^ 2 := fun i => by
    have h1 : (l' * cubeProd a) ^ 2 * a' i ^ 2 ≤ (l * cubeProd a') ^ 2 * a' i ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hpq.le 2) (sq_nonneg _)
    rw [← h' i] at h1
    exact le_of_mul_le_mul_left h1 (pow_pos hp 2)
  have hDD : cubeProd a ≤ cubeProd a' :=
    Finset.prod_le_prod (fun i _ => ha i) fun i _ => sub_le_sub_left (hsq i) _
  have hSS : (l' * cubeProd a) ^ 2 * cubeSq a = (l * cubeProd a') ^ 2 * cubeSq a' := by
    unfold cubeSq
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h' i
  have hS' : 0 ≤ cubeSq a' := Finset.sum_nonneg fun i _ => sq_nonneg (a' i)
  have h1 : l' * cubeSq a < l * cubeSq a' := by linarith
  have h2 := mul_lt_mul_of_pos_right h1 (mul_pos (mul_pos hD hD') hp)
  have h3 : (l' * cubeProd a) * (cubeSq a' * cubeProd a) ≤
      (l * cubeProd a') * (cubeSq a' * cubeProd a') :=
    mul_le_mul hpq.le (mul_le_mul_of_nonneg_left hDD hS') (mul_nonneg hS' hD.le) hq.le
  have h4 := mul_le_mul_of_nonneg_left h3 hq.le
  have h5 : (l' * cubeProd a) ^ 2 * cubeSq a * cubeProd a' =
      (l * cubeProd a') ^ 2 * cubeSq a' * cubeProd a' := by rw [hSS]
  linarith

/-- The boundary of a simplex is a cube with its boundary collapsed. -/
private theorem exists_collapse {n : ℕ} (hn : 0 < n) :
    ∃ c : C(Fin n → unitInterval, Bdry n), Function.Surjective c ∧
      (∀ y y', y ∈ Cube.boundary (Fin n) → y' ∈ Cube.boundary (Fin n) → c y = c y') ∧
      ∀ y y', c y = c y' →
        y = y' ∨ (y ∈ Cube.boundary (Fin n) ∧ y' ∈ Cube.boundary (Fin n)) := by
  have hA : Continuous (cubeShift : (Fin n → unitInterval) → Fin n → ℝ) :=
    continuous_pi fun i => (continuous_subtype_val.comp (continuous_apply i)).sub continuous_const
  have hW : Continuous fun y : Fin n → unitInterval => cubeVec (cubeShift y) := by
    refine continuous_pi fun j => ?_
    induction j using Fin.cases with
    | zero => exact (continuous_cubeSq.comp hA).sub (continuous_cubeProd.comp hA)
    | succ j =>
      induction j using Fin.cases with
      | zero => exact (continuous_const : Continuous fun _ : Fin n → unitInterval => (0 : ℝ))
      | succ i => exact (continuous_cubeProd.comp hA).mul ((continuous_apply i).comp hA)
  have hfac : ∀ (y : Fin n → unitInterval) i, 0 ≤ 1 / 4 - cubeShift y i ^ 2 := fun y i => by
    show (0 : ℝ) ≤ 1 / 4 - ((y i : ℝ) - 1 / 2) ^ 2
    nlinarith [mul_nonneg (y i).2.1 (sub_nonneg.2 (y i).2.2)]
  have hDn : ∀ y : Fin n → unitInterval, 0 ≤ cubeProd (cubeShift y) := fun y =>
    Finset.prod_nonneg fun i _ => hfac y i
  have hDb : ∀ y : Fin n → unitInterval, cubeProd (cubeShift y) = 0 →
      y ∈ Cube.boundary (Fin n) := fun y h => by
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.1 h
    have hi' : 1 / 4 - ((y i : ℝ) - 1 / 2) ^ 2 = 0 := hi
    have h' : (y i : ℝ) * (1 - (y i : ℝ)) = 0 := by linear_combination hi'
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact ⟨i, Or.inl (Subtype.ext h0)⟩
    · exact ⟨i, Or.inr (Subtype.ext (by show (y i : ℝ) = 1; linarith))⟩
  have hbD : ∀ y : Fin n → unitInterval, y ∈ Cube.boundary (Fin n) →
      cubeProd (cubeShift y) = 0 := by
    rintro y ⟨i, h⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    show 1 / 4 - ((y i : ℝ) - 1 / 2) ^ 2 = 0
    rcases h with h | h
    · have h0 : (y i : ℝ) = 0 := congrArg Subtype.val h
      rw [h0]
      norm_num
    · have h0 : (y i : ℝ) = 1 := congrArg Subtype.val h
      rw [h0]
      norm_num
  have hne : ∀ y : Fin n → unitInterval,
      ∃ i j, cubeVec (cubeShift y) i ≠ cubeVec (cubeShift y) j := fun y => by
    by_contra h
    have h1 : ∀ i j, cubeVec (cubeShift y) i = cubeVec (cubeShift y) j := fun i j =>
      by_contra fun hh => h ⟨i, j, hh⟩
    have h2 : cubeSq (cubeShift y) - cubeProd (cubeShift y) = 0 := h1 0 (Fin.succ 0)
    have h3 : ∀ i, cubeProd (cubeShift y) * cubeShift y i = 0 := fun i =>
      h1 i.succ.succ (Fin.succ 0)
    by_cases hD : cubeProd (cubeShift y) = 0
    · linarith [cubeSq_pos hD]
    · have ha : ∀ i, cubeShift y i = 0 := fun i => (mul_eq_zero.1 (h3 i)).resolve_left hD
      linarith [cubeSq_zero ha, cubeProd_pos ha]
  obtain ⟨c, hc⟩ := exists_normalize _ hW hne
  have hfin : ∀ (y : Fin n → unitInterval) (z : Bdry n) (t : ℝ), 0 < t →
      cubeSq (cubeShift y) - cubeProd (cubeShift y) = t * (z.1.1 0 - z.1.1 (Fin.succ 0)) →
      (∀ i : Fin n, cubeProd (cubeShift y) * cubeShift y i =
        t * (z.1.1 i.succ.succ - z.1.1 (Fin.succ 0))) → c y = z := by
    intro y z t ht h0 hi
    obtain ⟨l, k, hl, h⟩ := hc y
    refine bdry_unique (k := k) (k' := -(t * z.1.1 (Fin.succ 0))) hl ht fun j => ?_
    rw [← h j]
    induction j using Fin.cases with
    | zero =>
      show cubeSq (cubeShift y) - cubeProd (cubeShift y) =
        t * z.1.1 0 + -(t * z.1.1 (Fin.succ 0))
      linear_combination h0
    | succ j =>
      induction j using Fin.cases with
      | zero =>
        show (0 : ℝ) = t * z.1.1 (Fin.succ 0) + -(t * z.1.1 (Fin.succ 0))
        ring
      | succ i =>
        show cubeProd (cubeShift y) * cubeShift y i =
          t * z.1.1 i.succ.succ + -(t * z.1.1 (Fin.succ 0))
        linear_combination hi i
  refine ⟨c, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨i₀, hi₀⟩ : ∃ i, z.1.1 i = 0 := z.2
    by_cases hv : ∀ i : Fin n, z.1.1 i.succ.succ = z.1.1 (Fin.succ 0)
    · rcases lt_trichotomy (z.1.1 0) (z.1.1 (Fin.succ 0)) with hk | hk | hk
      · let y : Fin n → unitInterval := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
        have hy : ∀ i, cubeShift y i = 0 := fun i => by
          show (1 / 2 : ℝ) - 1 / 2 = 0
          norm_num
        have e := inv_mul_cancel₀ (sub_pos.2 hk).ne'
        refine ⟨y, hfin y z (cubeProd (cubeShift y) * (z.1.1 (Fin.succ 0) - z.1.1 0)⁻¹)
          (mul_pos (cubeProd_pos hy) (inv_pos.2 (sub_pos.2 hk))) ?_ fun i => ?_⟩
        · rw [cubeSq_zero hy]
          linear_combination cubeProd (cubeShift y) * e
        · rw [hy i, hv i]
          ring
      · exfalso
        have hall : ∀ j, z.1.1 j = z.1.1 (Fin.succ 0) := fun j => by
          induction j using Fin.cases with
          | zero => exact hk
          | succ j =>
            induction j using Fin.cases with
            | zero => rfl
            | succ i => exact hv i
        have hs : ∑ j, z.1.1 j = 1 := z.1.2.2
        have hs' : ∑ j, z.1.1 j = 0 := Finset.sum_eq_zero fun j _ =>
          (hall j).trans ((hall i₀).symm.trans hi₀)
        exact zero_ne_one (hs'.symm.trans hs)
      · let y : Fin n → unitInterval := fun _ => 0
        have hy : cubeProd (cubeShift y) = 0 := hbD y ⟨⟨0, hn⟩, Or.inl rfl⟩
        have e := inv_mul_cancel₀ (sub_pos.2 hk).ne'
        refine ⟨y, hfin y z (cubeSq (cubeShift y) * (z.1.1 0 - z.1.1 (Fin.succ 0))⁻¹)
          (mul_pos (cubeSq_pos hy) (inv_pos.2 (sub_pos.2 hk))) ?_ fun i => ?_⟩
        · rw [hy]
          linear_combination -cubeSq (cubeShift y) * e
        · rw [hy, hv i]
          ring
    · obtain ⟨i₁, hi₁⟩ := not_forall.1 hv
      let v : Fin n → ℝ := fun i => z.1.1 i.succ.succ - z.1.1 (Fin.succ 0)
      have : Nonempty (Fin n) := ⟨i₁⟩
      obtain ⟨m, hm⟩ : ∃ m, ∀ i, |v i| ≤ |v m| := Finite.exists_max fun i => |v i|
      have hv₁ : v i₁ ≠ 0 := sub_ne_zero.2 hi₁
      have hM : 0 < |v m| := (abs_pos.2 hv₁).trans_le (hm i₁)
      obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ b * |v m| = 1 / 2 :=
        ⟨1 / 2 * |v m|⁻¹, mul_pos (by norm_num) (inv_pos.2 hM), by
          rw [mul_assoc, inv_mul_cancel₀ hM.ne', mul_one]⟩
      let a : ℝ → Fin n → ℝ := fun s i => s * v i
      have ha : Continuous a := continuous_pi fun i => continuous_id.mul continuous_const
      let G : ℝ → ℝ := fun s => cubeSq (a s) - cubeProd (a s) -
        s * (z.1.1 0 - z.1.1 (Fin.succ 0)) * cubeProd (a s)
      have hG : Continuous G :=
        ((continuous_cubeSq.comp ha).sub (continuous_cubeProd.comp ha)).sub
          ((continuous_id.mul continuous_const).mul (continuous_cubeProd.comp ha))
      have ha0 : ∀ i, a 0 i = 0 := fun i => zero_mul (v i)
      have G0 : G 0 < 0 := by
        show cubeSq (a 0) - cubeProd (a 0) -
          0 * (z.1.1 0 - z.1.1 (Fin.succ 0)) * cubeProd (a 0) < 0
        rw [cubeSq_zero ha0, zero_mul, zero_mul]
        linarith [cubeProd_pos ha0]
      have hab : cubeProd (a b) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
        show 1 / 4 - (b * v m) ^ 2 = 0
        linear_combination -(b * |v m| + 1 / 2) * hb + b ^ 2 * sq_abs (v m)
      have Gb : 0 ≤ G b := by
        show 0 ≤ cubeSq (a b) - cubeProd (a b) -
          b * (z.1.1 0 - z.1.1 (Fin.succ 0)) * cubeProd (a b)
        rw [hab, mul_zero]
        linarith [cubeSq_pos hab]
      have hmem : (0 : ℝ) ∈ Set.Icc (G 0) (G b) := ⟨G0.le, Gb⟩
      obtain ⟨s, ⟨hs0, hsb⟩, hs⟩ := intermediate_value_Icc hb0.le hG.continuousOn hmem
      have h1 : cubeSq (a s) - cubeProd (a s) -
          s * (z.1.1 0 - z.1.1 (Fin.succ 0)) * cubeProd (a s) = 0 := hs
      have hsv : ∀ i, |s * v i| ≤ 1 / 2 := fun i => by
        rw [abs_mul, abs_of_nonneg hs0, ← hb]
        exact mul_le_mul hsb (hm i) (abs_nonneg _) hb0.le
      let y : Fin n → unitInterval := fun i => ⟨s * v i + 1 / 2,
        by linarith [(abs_le.1 (hsv i)).1], by linarith [(abs_le.1 (hsv i)).2]⟩
      have hy : cubeShift y = a s := funext fun i => by
        show s * v i + 1 / 2 - 1 / 2 = s * v i
        ring
      have hD0 : 0 ≤ cubeProd (a s) := by
        rw [← hy]
        exact hDn y
      have hD : 0 < cubeProd (a s) := by
        refine lt_of_le_of_ne hD0 fun h => ?_
        rw [← h, mul_zero] at h1
        linarith [cubeSq_pos h.symm]
      have hs1 : 0 < s := lt_of_le_of_ne hs0 fun h =>
        absurd ((congrArg G h).trans hs) G0.ne
      refine ⟨y, hfin y z (s * cubeProd (a s)) (mul_pos hs1 hD) ?_ fun i => ?_⟩
      · rw [hy]
        linear_combination h1
      · rw [hy]
        show cubeProd (a s) * (s * (z.1.1 i.succ.succ - z.1.1 (Fin.succ 0))) =
          s * cubeProd (a s) * (z.1.1 i.succ.succ - z.1.1 (Fin.succ 0))
        ring
  · intro y y' hy hy'
    have hD := hbD y hy
    have hD' := hbD y' hy'
    obtain ⟨l, k, hl, h⟩ := hc y
    obtain ⟨l', k', hl', h'⟩ := hc y'
    refine bdry_unique (k := cubeSq (cubeShift y') * k) (k' := cubeSq (cubeShift y) * k')
      (mul_pos (cubeSq_pos hD') hl) (mul_pos (cubeSq_pos hD) hl') fun j => ?_
    have e : cubeSq (cubeShift y') * cubeVec (cubeShift y) j =
        cubeSq (cubeShift y) * cubeVec (cubeShift y') j := by
      induction j using Fin.cases with
      | zero =>
        show cubeSq (cubeShift y') * (cubeSq (cubeShift y) - cubeProd (cubeShift y)) =
          cubeSq (cubeShift y) * (cubeSq (cubeShift y') - cubeProd (cubeShift y'))
        rw [hD, hD']
        ring
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          show cubeSq (cubeShift y') * (0 : ℝ) = cubeSq (cubeShift y) * (0 : ℝ)
          ring
        | succ i =>
          show cubeSq (cubeShift y') * (cubeProd (cubeShift y) * cubeShift y i) =
            cubeSq (cubeShift y) * (cubeProd (cubeShift y') * cubeShift y' i)
          rw [hD, hD']
          ring
    linear_combination e - cubeSq (cubeShift y') * h j + cubeSq (cubeShift y) * h' j
  · intro y y' he
    obtain ⟨l, k, hl, h⟩ := hc y
    obtain ⟨l', k', hl', h'⟩ := hc y'
    rw [← he] at h'
    have e : ∀ j, l' * (cubeVec (cubeShift y) j - cubeVec (cubeShift y) (Fin.succ 0)) =
        l * (cubeVec (cubeShift y') j - cubeVec (cubeShift y') (Fin.succ 0)) := fun j => by
      linear_combination l' * h j - l' * h (Fin.succ 0) - l * h' j + l * h' (Fin.succ 0)
    have e0 : l' * (cubeSq (cubeShift y) - cubeProd (cubeShift y)) =
        l * (cubeSq (cubeShift y') - cubeProd (cubeShift y')) := by
      have e1 : l' * ((cubeSq (cubeShift y) - cubeProd (cubeShift y)) - 0) =
        l * ((cubeSq (cubeShift y') - cubeProd (cubeShift y')) - 0) := e 0
      linear_combination e1
    have ei : ∀ i, l' * (cubeProd (cubeShift y) * cubeShift y i) =
        l * (cubeProd (cubeShift y') * cubeShift y' i) := fun i => by
      have e1 : l' * (cubeProd (cubeShift y) * cubeShift y i - 0) =
        l * (cubeProd (cubeShift y') * cubeShift y' i - 0) := e i.succ.succ
      linear_combination e1
    by_cases hD : cubeProd (cubeShift y) = 0
    · exact Or.inr ⟨hDb y hD, hDb y' (collapse_zero hl hl' hD (hDn y') e0 ei)⟩
    by_cases hD' : cubeProd (cubeShift y') = 0
    · exact Or.inr ⟨hDb y (collapse_zero hl' hl hD' (hDn y) e0.symm fun i => (ei i).symm),
        hDb y' hD'⟩
    have hp : 0 < cubeProd (cubeShift y) := lt_of_le_of_ne (hDn y) (Ne.symm hD)
    have hp' : 0 < cubeProd (cubeShift y') := lt_of_le_of_ne (hDn y') (Ne.symm hD')
    have h1 := collapse_le hl' (hfac y) hp hp' e0 ei
    have h2 := collapse_le hl (hfac y') hp' hp e0.symm fun i => (ei i).symm
    have h3 : l' * cubeProd (cubeShift y) = l * cubeProd (cubeShift y') := le_antisymm h2 h1
    refine Or.inl (funext fun i => Subtype.ext ?_)
    have h4 : l' * cubeProd (cubeShift y) * cubeShift y i =
        l' * cubeProd (cubeShift y) * cubeShift y' i := by
      linear_combination ei i - cubeShift y' i * h3
    have h5 : (y i : ℝ) - 1 / 2 = (y' i : ℝ) - 1 / 2 :=
      mul_left_cancel₀ (mul_pos hl' hp).ne' h4
    linarith

/-- A map of the boundary of a simplex extends if the homotopy groups vanish. -/
private theorem exists_extend_bdry {X : Type u} [TopologicalSpace X] {n : ℕ} (hn : 0 < n)
    (hπ : ∀ e : X, Subsingleton (π_ n X e)) (f : C(Bdry n, X)) :
    ∃ F : C(stdSimplex ℝ (Fin (n + 1 + 1)), X), ∀ x : Bdry n, F x.1 = f x := by
  obtain ⟨c, hs, hb, hc⟩ := exists_collapse hn
  exact extend_of_collapse hπ c hs (c fun _ => 0)
    (fun y hy => hb y _ hy ⟨⟨0, hn⟩, Or.inl rfl⟩) hc f

/-- **Fillings.** In a simply connected space without second homotopy a map of the boundary of a
simplex of dimension at most three extends to the simplex. -/
theorem hasFillings [SimplyConnectedSpace E]
    (hπ : ∀ e : E, Subsingleton (π_ 2 E e)) : HasFillings E := by
  intro k hk f
  match k with
  | 0 =>
    let v : Fin 2 → {x : Splx 1 | ∃ i, x.1 i = 0} := fun j =>
      ⟨stdSimplex.vertex j, 1 - j, by fin_cases j <;> simp⟩
    let γ : Path (f (v 0)) (f (v 1)) := PathConnectedSpace.somePath _ _
    refine ⟨⟨fun x => γ ⟨x 1, x.2.1 1, stdSimplex.le_one x 1⟩,
      γ.continuous.comp
        (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)⟩, fun x => ?_⟩
    obtain ⟨⟨t, ht₀, ht⟩, i, hi⟩ := x
    have h0 : t i = 0 := hi
    rw [Fin.sum_univ_two] at ht
    change γ ⟨t 1, _⟩ = _
    fin_cases i
    · have h1 : t 1 = 1 := by simp_all
      rw [show (⟨t 1, ht₀ 1, h1.le⟩ : unitInterval) = 1 from Subtype.ext h1, γ.target]
      congr 1
      refine Subtype.ext (Subtype.ext (funext fun j => ?_))
      fin_cases j <;> simp_all [v]
    · rw [show (⟨t 1, ht₀ 1, h0.le.trans zero_le_one⟩ : unitInterval) = 0 from Subtype.ext h0,
        γ.source]
      congr 1
      refine Subtype.ext (Subtype.ext (funext fun j => ?_))
      fin_cases j <;> simp_all [v]
  | 1 => exact exists_extend_bdry (n := 1) one_pos (fun e => subsingleton_piOne e) f
  | 2 => exact exists_extend_bdry (n := 2) two_pos hπ f

/-- The universal covering of an irreducible manifold has fillings. -/
theorem hasFillings_cover [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M]
    [SimplyConnectedSpace E] (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hp : IsCoveringMap p) : HasFillings E :=
  hasFillings (hirr.subsingleton_piTwo_cover hor hp)

/-- **Cocycles of degree three vanish on cycles of a non-compact covering.** -/
theorem cocyclesVanish [T2Space M] [SimplyConnectedSpace E] [NoncompactSpace E]
    (hp : IsCoveringMap p) : CocyclesVanish E := by
  intro f hf z hz
  have := hp.t2Space
  have := subsingleton_homology_univ_of_noncompactSpace ℤ (exists_chart_halfSpace hp)
  have hc : IsCycle ℤ (singularChainComplexB ℤ (univ : Set E)) 3 (univChain E 3 z) :=
    (isCycle_succ_iff ℤ 2 _).2 (by rw [d_univChain, hz, map_zero])
  obtain ⟨w, hw⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ 3 _ hc (Subsingleton.elim _ _)
  have h := congrArg (ofSubspaceChain 3) hw
  rw [ofSubspaceChain_d, ofSubspaceChain_univChain] at h
  rw [← h, ← linearCombination_cobdry, show cobdry E 3 f = 0 from funext hf]
  simp

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- **The loops of a torus commute.** -/
theorem torus_loops_commute {T : Set M} (e : T ≃ₜ Circle × Circle) (t : T) (a b : Path t t) :
    (a.trans b).Homotopic (b.trans a) := by
  have h : ((a.trans b).map e.continuous).Homotopic ((b.trans a).map e.continuous) := by
    refine Path.Homotopic.Quotient.eq.1 ((FundamentalGroup.torusEquiv _ _).injective ?_)
    rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans]
    exact (map_mul (FundamentalGroup.torusEquiv _ _) _ _).trans
      ((mul_comm _ _).trans (map_mul (FundamentalGroup.torusEquiv _ _) _ _).symm)
  have h' := h.map (e.symm : C(Circle × Circle, T))
  obtain ⟨F⟩ := h'
  exact ⟨(F.pathCast (e.symm_apply_apply t).symm (e.symm_apply_apply t).symm).cast
    (Path.ext (funext fun s => e.symm_apply_apply _))
    (Path.ext (funext fun s => e.symm_apply_apply _))⟩

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A π₁-injective torus makes the fundamental group infinite. -/
theorem infinite_fundamentalGroup_of_torus {T : Set M} (hT : IsPi1Injective T)
    (e : T ≃ₜ Circle × Circle) (t : T) : Infinite (FundamentalGroup M t) := by
  let g : C(Circle × Circle, M) := (⟨Subtype.val, continuous_subtype_val⟩ : C(T, M)).comp e.symm
  have hg : g ((e t).1, (e t).2) = t := congrArg Subtype.val (e.symm_apply_apply t)
  have : Infinite (FundamentalGroup (Circle × Circle) ((e t).1, (e t).2)) :=
    (FundamentalGroup.torusEquiv (e t).1 (e t).2).toEquiv.infinite_iff.2 inferInstance
  refine Infinite.of_injective (FundamentalGroup.mapOfEq g hg) fun a b hab => ?_
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
  let a' : Path t t := (a.map e.symm.continuous).cast (e.symm_apply_apply t).symm
    (e.symm_apply_apply t).symm
  let b' : Path t t := (b.map e.symm.continuous).cast (e.symm_apply_apply t).symm
    (e.symm_apply_apply t).symm
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply] at hab
  have h : a'.Homotopic b' := Path.Homotopic.Quotient.eq.1 (hT t (a₁ :=
    Path.Homotopic.Quotient.mk a') (a₂ := Path.Homotopic.Quotient.mk b') hab)
  obtain ⟨F⟩ := h.map (e : C(T, Circle × Circle))
  exact Path.Homotopic.Quotient.eq.2 ⟨(F.pathCast rfl rfl).cast
    (Path.ext (funext fun s => e.apply_symm_apply _))
    (Path.ext (funext fun s => e.apply_symm_apply _))⟩

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- **The universal covering is not compact** when the fundamental group is infinite. -/
theorem noncompactSpace_of_infinite [T2Space M] [SimplyConnectedSpace E] (hp : IsCoveringMap p)
    (hs : Function.Surjective p) {y : M} (hy : Infinite (FundamentalGroup M y)) :
    NoncompactSpace E := by
  obtain ⟨x, hx⟩ := hs y
  by_contra hE
  have : CompactSpace E := not_not.1 fun h => hE (not_compactSpace_iff.1 h)
  have : DiscreteTopology (p ⁻¹' {y}) := (hp y).1
  have : CompactSpace (p ⁻¹' {y}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hp.continuous).isCompact
  have : Finite (p ⁻¹' {y}) := finite_of_compact_of_discrete
  exact (Finite.of_injective _
    (hp.monodromy_bijective_of_simplyConnected ⟨x, hx⟩).injective).false

end Manifold3.Additivity
