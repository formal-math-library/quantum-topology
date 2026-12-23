/-
A bounded map to the circle without lift on a subcomplex.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.BoundedKernel
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Bounded classes of a finite complex

A map to the circle of the realisation of a finite complex is, on the vertices of a simplex, given
by real lifts, whose turns along the edges form an integral cocycle; if the map has no lift on a
subcomplex, the cocycle is no coboundary there.  The linear conditions then have a solution with
entries bounded by Cramer's rule, and the map that is affine on every simplex with these turns has
no lift on the subcomplex either: its levels meet every edge at most that often.

## Main results

* `LowDimensionalTopology.Tower.exists_cocycle_of_no_lift`
* `LowDimensionalTopology.Tower.exists_bounded_cocycle`
* `LowDimensionalTopology.Tower.exists_affine_circleMap_no_lift`

This file contains auxiliary lemmas only.
-/

open Set AbstractSimplicialComplex
open scoped unitInterval Real

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A map to the circle has a real lift on a convex set, with any value above one of its points. -/
theorem exists_circle_lift_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {g : E → Circle} (hg : ContinuousOn g s) {a : E} (ha : a ∈ s)
    {θ₀ : ℝ} (h₀ : Circle.exp θ₀ = g a) :
    ∃ θ : E → ℝ, ContinuousOn θ s ∧ θ a = θ₀ ∧ ∀ x ∈ s, Circle.exp (θ x) = g x := by
  classical
  let H : C(I × s, Circle) := ⟨fun p => g (((p.1 : ℝ)) • (p.2 : E) + (1 - (p.1 : ℝ)) • a),
    hg.comp_continuous (by fun_prop) fun p =>
      hs p.2.2 ha p.1.2.1 (sub_nonneg.2 p.1.2.2) (add_sub_cancel _ _)⟩
  have H0 : ∀ x : s, H (0, x) = Circle.exp ((ContinuousMap.const s θ₀) x) := fun x => by
    simp [H, h₀]
  let G := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const s θ₀) H0
  have hG : ∀ p, Circle.exp (G p) = H p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H (ContinuousMap.const s θ₀) H0)
  have hG0 : G (0, ⟨a, ha⟩) = θ₀ :=
    Circle.isCoveringMap_exp.liftHomotopy_zero H (ContinuousMap.const s θ₀) H0 ⟨a, ha⟩
  have hat : G (1, ⟨a, ha⟩) = θ₀ := by
    rw [Circle.isCoveringMap_exp.const_of_comp (g := fun t : I => G (t, ⟨a, ha⟩)) (by fun_prop)
      (fun t t' => by simp [hG, H, ← add_smul]) 1 0, hG0]
  refine ⟨fun x => if hx : x ∈ s then G (1, ⟨x, hx⟩) else 0, ?_, by simp [ha, hat], fun x hx => ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2
      ((G.continuous.comp (by fun_prop : Continuous fun x : s => ((1 : I), x))).congr
        fun x => by simp [Set.domRestrict, x.2])
  · simp [hx, hG, H]

/-- Two real lifts of one map to the circle on a preconnected set differ by a constant. -/
theorem sub_eq_sub_of_exp_eq {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {θ θ' : X → ℝ} (hθ : ContinuousOn θ s) (hθ' : ContinuousOn θ' s)
    (he : ∀ x ∈ s, Circle.exp (θ x) = Circle.exp (θ' x)) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    θ x - θ y = θ' x - θ' y := by
  have h := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hs hθ
    (g₂ := fun z => θ' z + (θ y - θ' y)) (hθ'.add continuousOn_const) (fun z hz => by
      have h1 : Circle.exp (θ y - θ' y) = 1 := by rw [Circle.exp_sub, he y hy, div_self']
      simp [Circle.exp_add, h1, he z hz]) hy (by ring) hx
  linarith [h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K A : Finset (Finset ι))

/-- The turns along the edges of a map to the circle without lift on a subcomplex form an integral
cocycle that is no coboundary there. -/
theorem exists_cocycle_of_no_lift (hAK : ∀ s ∈ A, ∃ t ∈ K, s ⊆ t) {g : (ι → ℝ) → Circle}
    (hg : ContinuousOn g (⋃ s ∈ K, closedFace s))
    (hno : ¬ ∃ θ : (ι → ℝ) → ℝ, ContinuousOn θ (⋃ s ∈ A, closedFace s) ∧
      ∀ x ∈ ⋃ s ∈ A, closedFace s, Circle.exp (θ x) = g x) :
    ∃ z : ι → ι → ℤ, (∀ s ∈ K, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, z u v + z v w = z u w) ∧
      ¬ ∃ c : ι → ℤ, ∀ s ∈ A, ∀ u ∈ s, ∀ v ∈ s, z u v = c v - c u := by
  classical
  set e : ι → (ι → ℝ) := fun v => Pi.single v 1
  set a : ι → ℝ := fun v => Complex.arg (g (e v))
  have ha : ∀ v, Circle.exp (a v) = g (e v) := fun v => Circle.exp_arg _
  have hmem : ∀ {s : Finset ι} {v : ι}, v ∈ s → e v ∈ closedFace s := fun hv =>
    single_mem_closedFace hv
  have hgs : ∀ s ∈ K, ContinuousOn g (closedFace s) := fun s hs =>
    hg.mono fun x hx => mem_iUnion₂.2 ⟨s, hs, hx⟩
  -- a lift on every simplex
  have hlift : ∀ s : Finset ι, ∃ θ : (ι → ℝ) → ℝ, (∃ t ∈ K, s ⊆ t) →
      ContinuousOn θ (closedFace s) ∧ ∀ x ∈ closedFace s, Circle.exp (θ x) = g x := by
    intro s
    by_cases hs : (∃ t ∈ K, s ⊆ t) ∧ (closedFace s).Nonempty
    · obtain ⟨⟨t, ht, hst⟩, x, hx⟩ := hs
      obtain ⟨θ, hθ, -, hθe⟩ := exists_circle_lift_of_convex (convex_closedFace s)
        ((hgs t ht).mono (closedFace_mono hst)) hx (Circle.exp_arg (g x))
      exact ⟨θ, fun _ => ⟨hθ, hθe⟩⟩
    · refine ⟨0, fun h => ⟨continuousOn_const, fun x hx => absurd ⟨h, x, hx⟩ hs⟩⟩
  choose θ hθ using hlift
  have hz : ∀ u v : ι, ∃ n : ℤ, (∃ t ∈ K, {u, v} ⊆ t) →
      θ {u, v} (e v) - θ {u, v} (e u) - (a v - a u) = n * (2 * π) := fun u v => by
    by_cases h : ∃ t ∈ K, {u, v} ⊆ t
    · obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hθ _ h).2 _ (hmem (s := {u, v}) (v := v) (by simp))
        |>.trans (ha v).symm)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hθ _ h).2 _ (hmem (s := {u, v}) (v := u) (by simp))
        |>.trans (ha u).symm)
      exact ⟨n - m, fun _ => by push_cast; linarith⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z hz using hz
  have hzs : ∀ s : Finset ι, (∃ t ∈ K, s ⊆ t) → ∀ u ∈ s, ∀ v ∈ s,
      θ s (e v) - θ s (e u) - (a v - a u) = z u v * (2 * π) := by
    intro s hs u hu v hv
    have hsub : {u, v} ⊆ s := Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)
    have huv : ∃ t ∈ K, {u, v} ⊆ t := hs.imp fun t ht => ⟨ht.1, hsub.trans ht.2⟩
    rw [← hz u v huv, sub_eq_sub_of_exp_eq (convex_closedFace {u, v}).isPreconnected
      ((hθ s hs).1.mono (closedFace_mono hsub)) (hθ _ huv).1
      (fun x hx => ((hθ s hs).2 x (closedFace_mono hsub hx)).trans ((hθ _ huv).2 x hx).symm)
      (hmem (by simp)) (hmem (by simp))]
  refine ⟨z, fun s hs u hu v hv w hw => ?_, fun ⟨c, hc⟩ => hno ?_⟩
  · have h : ((z u v + z v w : ℤ) : ℝ) * (2 * π) = (z u w : ℝ) * (2 * π) := by
      push_cast
      linarith [hzs s ⟨s, hs, subset_rfl⟩ u hu v hv, hzs s ⟨s, hs, subset_rfl⟩ v hv w hw,
        hzs s ⟨s, hs, subset_rfl⟩ u hu w hw]
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h
  -- the shifted lifts agree on common faces
  set Θ : Finset ι → (ι → ℝ) → ℝ := fun s x =>
    if h : s.Nonempty then θ s x - θ s (e h.choose) + a h.choose + 2 * π * c h.choose else 0
  have hΘv : ∀ s ∈ A, ∀ v ∈ s, Θ s (e v) = a v + 2 * π * c v := by
    intro s hs v hv
    have hne : s.Nonempty := ⟨v, hv⟩
    simp only [Θ, dif_pos hne]
    have h := hzs s (hAK s hs) _ hne.choose_spec v hv
    rw [hc s hs _ hne.choose_spec v hv] at h
    push_cast at h
    linarith
  have hΘc : ∀ s ∈ A, ContinuousOn (Θ s) (closedFace s) := fun s hs => by
    simp only [Θ]
    split_ifs
    · exact (((hθ s (hAK s hs)).1.sub continuousOn_const).add continuousOn_const).add
        continuousOn_const
    · exact continuousOn_const
  have hne_of_mem : ∀ {s : Finset ι} {x : ι → ℝ}, x ∈ closedFace s → s.Nonempty := fun {s x} hx =>
    Finset.nonempty_iff_ne_empty.2 fun h => by
      have hsum := hx.1.2
      simp [hx.2 _ (h ▸ Finset.notMem_empty _)] at hsum
  have hΘe : ∀ s ∈ A, ∀ x ∈ closedFace s, Circle.exp (Θ s x) = g x := by
    intro s hs x hx
    have hne := hne_of_mem hx
    simp only [Θ, dif_pos hne]
    rw [show θ s x - θ s (e hne.choose) + a hne.choose + 2 * π * c hne.choose =
        θ s x + (a hne.choose - θ s (e hne.choose) + c hne.choose * (2 * π)) by ring,
      Circle.exp_add, (hθ s (hAK s hs)).2 x hx, Circle.exp_add, Circle.exp_sub, ha,
      (hθ s (hAK s hs)).2 _ (hmem hne.choose_spec), div_self', Circle.exp_int_mul_two_pi, one_mul,
      mul_one]
  have hagree : ∀ s ∈ A, ∀ t ∈ A, EqOn (Θ s) (Θ t) (closedFace s ∩ closedFace t) := by
    intro s hs t ht x hx
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
      by_contra! h
      simpa [h] using hx.1.1.2
    have hvs : v ∈ s := by_contra fun h => hv (hx.1.2 v h)
    have hvt : v ∈ t := by_contra fun h => hv (hx.2.2 v h)
    have h := sub_eq_sub_of_exp_eq
      ((convex_closedFace s).inter (convex_closedFace t)).isPreconnected
      ((hΘc s hs).mono inter_subset_left) ((hΘc t ht).mono inter_subset_right)
      (fun y hy => (hΘe s hs y hy.1).trans (hΘe t ht y hy.2).symm) hx ⟨hmem hvs, hmem hvt⟩
    rw [hΘv s hs v hvs, hΘv t ht v hvt] at h
    linarith
  let Φ : (ι → ℝ) → ℝ := fun x =>
    if h : ∃ s ∈ A, x ∈ closedFace s then Θ h.choose x else 0
  have hΦ : ∀ s ∈ A, EqOn Φ (Θ s) (closedFace s) := fun s hs x hx => by
    have h : ∃ t ∈ A, x ∈ closedFace t := ⟨s, hs, hx⟩
    simp only [Φ, dif_pos h]
    exact hagree _ h.choose_spec.1 s hs ⟨h.choose_spec.2, hx⟩
  refine ⟨Φ, ?_, fun x hx => ?_⟩
  · rw [← iUnion_subtype (p := (· ∈ A)) (s := fun s => closedFace (s : Finset ι))]
    exact (locallyFinite_of_finite _).continuousOn_iUnion (fun s => isClosed_closedFace _)
      fun s => (hΘc s s.2).congr (hΦ s s.2)
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    rw [hΦ s hs hxs, hΘe s hs x hxs]

open Classical in
/-- A cocycle that is no coboundary on a subcomplex may be taken bounded. -/
theorem exists_bounded_cocycle
    (h : ∃ z : ι → ι → ℤ, (∀ s ∈ K, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, z u v + z v w = z u w) ∧
      ¬ ∃ c : ι → ℤ, ∀ s ∈ A, ∀ u ∈ s, ∀ v ∈ s, z u v = c v - c u) :
    ∃ z : ι → ι → ℤ, (∀ u v, |z u v| ≤ cramerBound (Fintype.card (ι × ι)) 3) ∧
      (∀ s ∈ K, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, z u v + z v w = z u w) ∧
      ¬ ∃ c : ι → ℤ, ∀ s ∈ A, ∀ u ∈ s, ∀ v ∈ s, z u v = c v - c u := by
  obtain ⟨z, hz, hzA⟩ := h
  set q := (Fintype.equivFin (ι × ι)).symm
  set M : ι × ι × ι → Fin (Fintype.card (ι × ι)) → ℤ := fun r k =>
    if ∃ s ∈ K, r.1 ∈ s ∧ r.2.1 ∈ s ∧ r.2.2 ∈ s then
      (if q k = (r.1, r.2.1) then 1 else 0) + (if q k = (r.2.1, r.2.2) then 1 else 0) -
        if q k = (r.1, r.2.2) then 1 else 0
    else 0
  have hM : ∀ (y : Fin (Fintype.card (ι × ι)) → ℚ) (r : ι × ι × ι), ∑ k, (M r k : ℚ) * y k =
      if ∃ s ∈ K, r.1 ∈ s ∧ r.2.1 ∈ s ∧ r.2.2 ∈ s then
        y (q.symm (r.1, r.2.1)) + y (q.symm (r.2.1, r.2.2)) - y (q.symm (r.1, r.2.2))
      else 0 := fun y r => by
    simp only [M]
    split_ifs
    · simp [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
        ← Equiv.eq_symm_apply, Finset.sum_ite_eq']
    · simp
  set U : Submodule ℚ (Fin (Fintype.card (ι × ι)) → ℚ) :=
    { carrier := {y | ∃ c : ι → ℚ, ∀ s ∈ A, ∀ u ∈ s, ∀ v ∈ s, y (q.symm (u, v)) = c v - c u}
      add_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, fun s hs u hu v hv => by
        simp only [Pi.add_apply, hc s hs u hu v hv, hd s hs u hu v hv]; ring⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun r _ ⟨c, hc⟩ => ⟨r • c, fun s hs u hu v hv => by
        simp only [Pi.smul_apply, smul_eq_mul, hc s hs u hu v hv]; ring⟩ }
  -- an integral cocycle that is a rational coboundary is an integral one
  have hU : ∀ y : ι → ι → ℤ,
      (fun k => (y (q k).1 (q k).2 : ℚ)) ∈ U ↔
        ∃ c : ι → ℤ, ∀ s ∈ A, ∀ u ∈ s, ∀ v ∈ s, y u v = c v - c u := fun y => by
    refine ⟨fun ⟨c, hc⟩ => ⟨fun v => ⌊c v⌋, fun s hs u hu v hv => ?_⟩,
      fun ⟨c, hc⟩ => ⟨fun v => c v, fun s hs u hu v hv => by simp [hc s hs u hu v hv]⟩⟩
    have h' : c v = c u + (y u v : ℚ) := by
      have := hc s hs u hu v hv
      simp only [Equiv.apply_symm_apply] at this
      linarith
    simp only [h', Int.floor_add_intCast]
    ring
  obtain ⟨w, hw, hwU, hwb⟩ := exists_bounded_solution (K := 3) M
    (fun r k => by simp only [M]; split_ifs <;> norm_num) U
    ⟨_, fun r => by
      rw [hM]
      split_ifs with hr
      · obtain ⟨s, hs, h₁, h₂, h₃⟩ := hr
        simp only [Equiv.apply_symm_apply, ← hz s hs _ h₁ _ h₂ _ h₃]
        push_cast
        ring
      · rfl, fun hmem => hzA ((hU z).1 hmem)⟩
  refine ⟨fun u v => w (q.symm (u, v)), fun u v => hwb _, fun s hs u hu v hv x hx => ?_, fun hc =>
    hwU ?_⟩
  · have h0 := congrArg (Int.cast : ℤ → ℚ) (hw (u, v, x))
    push_cast at h0
    rw [hM, if_pos ⟨s, hs, hu, hv, hx⟩] at h0
    have : ((w (q.symm (u, v)) + w (q.symm (v, x)) : ℤ) : ℚ) = (w (q.symm (u, x)) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  · convert (hU fun u v => w (q.symm (u, v))).2 hc using 1
    simp

/-- **A bounded affine map to the circle without lift on a subcomplex.**  On every simplex it is
the exponential of the affine function with bounded integral turns at the vertices. -/
theorem exists_affine_circleMap_no_lift (hAK : ∀ s ∈ A, ∃ t ∈ K, s ⊆ t) {g : (ι → ℝ) → Circle}
    (hg : ContinuousOn g (⋃ s ∈ K, closedFace s))
    (hno : ¬ ∃ θ : (ι → ℝ) → ℝ, ContinuousOn θ (⋃ s ∈ A, closedFace s) ∧
      ∀ x ∈ ⋃ s ∈ A, closedFace s, Circle.exp (θ x) = g x) :
    ∃ (z : ι → ι → ℤ) (G : (ι → ℝ) → Circle),
      (∀ u v, |z u v| ≤ cramerBound (Fintype.card (ι × ι)) 3) ∧
      (∀ s ∈ K, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, z u v + z v w = z u w) ∧
      (∀ s ∈ K, ∀ o ∈ s, ∀ x ∈ closedFace s,
        G x = Circle.exp (2 * π * ∑ v, x v * z o v)) ∧
      ContinuousOn G (⋃ s ∈ K, closedFace s) ∧
      ¬ ∃ θ : (ι → ℝ) → ℝ, ContinuousOn θ (⋃ s ∈ A, closedFace s) ∧
        ∀ x ∈ ⋃ s ∈ A, closedFace s, Circle.exp (θ x) = G x := by
  classical
  obtain ⟨z, hzb, hz, hzA⟩ := exists_bounded_cocycle K A (exists_cocycle_of_no_lift K A hAK hg hno)
  let G : (ι → ℝ) → Circle := fun x =>
    if h : ∃ o, x o ≠ 0 then Circle.exp (2 * π * ∑ v, x v * z h.choose v) else 1
  have hG : ∀ s ∈ K, ∀ o ∈ s, ∀ x ∈ closedFace s,
      G x = Circle.exp (2 * π * ∑ v, x v * z o v) := by
    intro s hs o ho x hx
    have h : ∃ o, x o ≠ 0 := by
      by_contra! h
      simpa [h] using hx.1.2
    have hm : h.choose ∈ s := by_contra fun hm => h.choose_spec (hx.2 _ hm)
    have hsum : ∑ v, x v * (z h.choose v : ℝ) = ∑ v, x v * (z o v : ℝ) + z h.choose o := by
      conv_rhs => rw [show (z h.choose o : ℝ) = ∑ v, x v * z h.choose o by
        rw [← Finset.sum_mul, hx.1.2, one_mul], ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ s
      · rw [← hz s hs _ hm o ho v hv]
        push_cast
        ring
      · simp [hx.2 v hv]
    simp only [G, dif_pos h, hsum, mul_add, Circle.exp_add]
    rw [mul_comm (2 * π) ((z h.choose o : ℤ) : ℝ), Circle.exp_int_mul_two_pi, mul_one]
  refine ⟨z, G, hzb, hz, hG, ?_, fun ⟨θ, hθ, hθG⟩ => hzA ?_⟩
  · rw [← iUnion_subtype (p := (· ∈ K)) (s := fun s => closedFace (s : Finset ι))]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun s => isClosed_closedFace _)
      fun s => ?_
    rcases (s : Finset ι).eq_empty_or_nonempty with he | ⟨o, ho⟩
    · refine fun x hx => absurd hx.1.2 ?_
      simp [hx.2 _ (he ▸ Finset.notMem_empty _)]
    · exact (by fun_prop : Continuous fun x : ι → ℝ =>
        Circle.exp (2 * π * ∑ v, x v * z o v)).continuousOn.congr (hG s s.2 o ho)
  -- a lift gives a potential at the vertices
  refine ⟨fun v => round (θ (Pi.single v 1) / (2 * π)), fun s hs u hu v hv => ?_⟩
  obtain ⟨t, ht, hst⟩ := hAK s hs
  have hsub : closedFace s ⊆ ⋃ s ∈ A, closedFace s := fun x hx => mem_iUnion₂.2 ⟨s, hs, hx⟩
  have hL : ∀ w ∈ t, ∑ i, (Pi.single w (1 : ℝ) : ι → ℝ) i * z u i = z u w := fun w _ => by
    simp [Pi.single_apply]
  have h := sub_eq_sub_of_exp_eq (θ' := fun x => 2 * π * ∑ i, x i * z u i)
    (convex_closedFace s).isPreconnected (hθ.mono hsub) (by fun_prop)
    (fun x hx => (hθG x (hsub hx)).trans (hG t ht u (hst hu) x (closedFace_mono hst hx)))
    (single_mem_closedFace hv) (single_mem_closedFace hu)
  have hzu : z u u = 0 := by linarith [hz t ht u (hst hu) u (hst hu) u (hst hu)]
  rw [hL v (hst hv), hL u (hst hu), hzu] at h
  obtain ⟨n, hn⟩ : ∃ n : ℤ, θ (Pi.single u 1) = n * (2 * π) := by
    have := hθG _ (hsub (single_mem_closedFace hu))
    rw [hG t ht u (hst hu) _ (single_mem_closedFace (hst hu)), hL u (hst hu), hzu] at this
    exact Circle.exp_eq_one.1 (by simpa using this)
  have hv' : θ (Pi.single v 1) / (2 * π) = ((n + z u v : ℤ) : ℝ) := by
    rw [div_eq_iff Real.two_pi_pos.ne']
    push_cast at h ⊢
    linarith
  have hu' : θ (Pi.single u 1) / (2 * π) = ((n : ℤ) : ℝ) := by
    rw [hn, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one]
  simp only [hv', hu', round_intCast]
  ring

end LowDimensionalTopology.Tower
