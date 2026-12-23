import Canon.Other.Proofs.Knot.Cobordism.Basic
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Tangent
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive frames and tangent planes of a link cobordism

Of two independent tangent vectors exactly one order is positive, and coordinates as in the
definition give curves in the surface whose velocities span the tangent plane.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (S : LinkCobordism L₀ L₁) {p u v : EuclideanSpace ℝ (Fin 3) × ℝ}

theorem mem_carrier_of_isPositiveFrame (h : S.IsPositiveFrame p u v) : p ∈ S.carrier := by
  obtain ⟨form, -, -, -, hiff⟩ := S.exists_form
  exact ((hiff p u v).1 h).1

theorem mem_tangentSpan_of_isPositiveFrame (h : S.IsPositiveFrame p u v) :
    u ∈ tangentSpan S.carrier p ∧ v ∈ tangentSpan S.carrier p := by
  obtain ⟨form, -, -, -, hiff⟩ := S.exists_form
  exact ⟨((hiff p u v).1 h).2.1, ((hiff p u v).1 h).2.2.1⟩

/-- A frame and the same frame in the other order are not both positive. -/
theorem not_isPositiveFrame_swap (h : S.IsPositiveFrame p u v) : ¬ S.IsPositiveFrame p v u := by
  obtain ⟨form, -, halt, -, hiff⟩ := S.exists_form
  intro h'
  obtain ⟨hp, -, -, h1⟩ := (hiff p u v).1 h
  have h2 := ((hiff p v u).1 h').2.2.2
  have h3 := halt p hp (u + v)
  simp [halt p hp u, halt p hp v] at h3
  linarith

/-- A positive frame consists of independent vectors. -/
theorem linearIndependent_of_isPositiveFrame (h : S.IsPositiveFrame p u v) :
    LinearIndependent ℝ ![u, v] := by
  obtain ⟨form, -, halt, -, hiff⟩ := S.exists_form
  obtain ⟨hp, -, -, h1⟩ := (hiff p u v).1 h
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have e1 := congrArg (fun x => form p u x) hab
  have e2 := congrArg (fun x => form p x v) hab
  simp [halt p hp u, halt p hp v, h1.ne'] at e1 e2
  exact ⟨e2, e1⟩

/-- Two independent tangent vectors are positive in one of the two orders. -/
theorem isPositiveFrame_or_swap (hp : p ∈ S.carrier) (hu : u ∈ tangentSpan S.carrier p)
    (hv : v ∈ tangentSpan S.carrier p) (h : LinearIndependent ℝ ![u, v]) :
    S.IsPositiveFrame p u v ∨ S.IsPositiveFrame p v u := by
  obtain ⟨form, -, halt, hnd, hiff⟩ := S.exists_form
  rcases (hnd p hp u hu v hv h).lt_or_gt with hlt | hgt
  · have h3 := halt p hp (u + v)
    simp [halt p hp u, halt p hp v] at h3
    exact Or.inr ((hiff p v u).2 ⟨hp, hv, hu, by linarith⟩)
  · exact Or.inl ((hiff p u v).2 ⟨hp, hu, hv, hgt⟩)

/-- Two independent vectors span the tangent plane. At a point off the ends they are velocities of
curves in the surface defined on both sides. -/
theorem exists_curves (hp : p ∈ S.carrier) :
    ∃ v₀ v₁ : EuclideanSpace ℝ (Fin 3) × ℝ, LinearIndependent ℝ ![v₀, v₁] ∧
      tangentSpan S.carrier p = Submodule.span ℝ {v₀, v₁} ∧
      (p.2 ∈ Ioo (0 : ℝ) 1 → ∀ v ∈ ({v₀, v₁} : Set (EuclideanSpace ℝ (Fin 3) × ℝ)),
        ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
          γ 0 = p ∧ HasDerivAt γ v 0 ∧ ∀ᶠ r in 𝓝 0, γ r ∈ S.carrier) := by
  obtain ⟨φ, hpφ, hs, hs', hslab, hmem⟩ := S.exists_chart p hp
  set q := φ p with hq
  have hqt : q ∈ φ.target := φ.map_source hpφ
  have hD : HasFDerivAt φ (fderiv ℝ φ p) p :=
    ((hs.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hpφ)).hasFDerivAt
  have hE : HasFDerivAt φ.symm (fderiv ℝ φ.symm q) q :=
    ((hs'.differentiableOn (by simp)).differentiableAt (φ.open_target.mem_nhds hqt)).hasFDerivAt
  set D := fderiv ℝ φ p
  set E' := fderiv ℝ φ.symm q
  have hED : E'.comp D = ContinuousLinearMap.id ℝ _ :=
    ((hE.comp p hD).congr_of_eventuallyEq
      (eventually_of_mem (φ.open_source.mem_nhds hpφ) fun x hx => (φ.left_inv hx).symm)).unique
      (hasFDerivAt_id p)
  have hDE : D.comp E' = ContinuousLinearMap.id ℝ _ := by
    have h := hD
    rw [← φ.left_inv hpφ] at h
    exact ((h.comp q hE).congr_of_eventuallyEq
      (eventually_of_mem (φ.open_target.mem_nhds hqt) fun x hx => (φ.right_inv hx).symm)).unique
      (hasFDerivAt_id q)
  obtain ⟨hq0, hq2, hq3⟩ := (hmem p hpφ).1 hp
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i => EuclideanSpace.single i (1 : ℝ)
  have hγ : ∀ i, HasDerivAt (fun r : ℝ => φ.symm (q + r • e i)) (E' (e i)) 0 := fun i => by
    have h1 : HasDerivAt (fun r : ℝ => q + r • e i) (e i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add q
    exact hE.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have hnhds : ∀ i, ∀ᶠ r : ℝ in 𝓝 0, q + r • e i ∈ φ.target := fun i =>
    (Continuous.tendsto' (f := fun r : ℝ => q + r • e i) (by fun_prop) 0 q (by simp)).eventually
      (φ.open_target.mem_nhds hqt)
  have hin : ∀ (r : ℝ) (i : Fin 4), (i = 0 ∧ 0 ≤ q 0 + r ∨ i = 1) → q + r • e i ∈ φ.target →
      φ.symm (q + r • e i) ∈ S.carrier := fun r i hi ht => by
    rw [hmem _ (φ.map_target ht), φ.right_inv ht]
    rcases hi with ⟨rfl, hr⟩ | rfl <;> simp_all [e, q]
  have hev1 : ∀ᶠ r : ℝ in 𝓝 0, φ.symm (q + r • e 1) ∈ S.carrier :=
    (hnhds 1).mono fun r => hin r 1 (Or.inr rfl)
  have hv1 : E' (e 1) ∈ tangentSpan S.carrier p := by
    simpa [tangentSpan, q, φ.left_inv hpφ] using mem_tangentSpan_of_eventually (hγ 1) hev1
  have hv0 : E' (e 0) ∈ tangentSpan S.carrier p := by
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 (hnhds 0)
    have h := mem_tangentSpan_of_hasDerivWithinAt (S := S.carrier) (A := Icc 0 (ε / 2))
      (hγ 0).hasDerivWithinAt ((uniqueDiffOn_Icc (half_pos hε) 0
        ⟨le_rfl, (half_pos hε).le⟩).accPt) fun r hr => hin r 0 (Or.inl ⟨rfl, by linarith [hr.1]⟩)
          (hsub (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2]))
    simpa [tangentSpan, q, φ.left_inv hpφ] using h
  refine ⟨E' (e 0), E' (e 1), ?_, le_antisymm ?_ (Submodule.span_le.2 ?_), fun hint v hv => ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    have h := congrArg D hab
    simp only [map_add, map_smul, map_zero, ← ContinuousLinearMap.comp_apply, hDE,
      ContinuousLinearMap.id_apply] at h
    exact ⟨by simpa [e] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) h,
      by simpa [e] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) h⟩
  · intro v hv
    have hker : ∀ i : Fin 4, (i = 2 ∨ i = 3) → D v i = 0 := fun i hi => by
      have hevq : ∀ᶠ x in 𝓝[S.carrier] p, φ x i = φ p i := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hpφ)] with x hx hxs
        obtain ⟨-, h2, h3⟩ := (hmem x hxs).1 hx
        rcases hi with rfl | rfl
        · rw [h2, ← hq, hq2]
        · rw [h3, ← hq, hq3]
      simpa using tangentSpan_le_ker
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hD) hevq hv
    have hsum : D v = D v 0 • e 0 + D v 1 • e 1 := by
      ext j
      fin_cases j <;> simp [e, hker 2 (Or.inl rfl), hker 3 (Or.inr rfl)]
    have hvE : v = E' (D v) := (congrArg (fun L => L v) hED).symm
    rw [hvE, hsum, map_add, map_smul, map_smul]
    exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
  · rintro x (rfl | rfl)
    exacts [hv0, hv1]
  · have h00 : 0 < q 0 := by
      refine lt_of_le_of_ne hq0 fun h0 => ?_
      have hcont : Tendsto (fun r : ℝ => (φ.symm (q + r • e 0)).2) (𝓝 0) (𝓝 p.2) := by
        have h := (hγ 0).continuousAt.snd.tendsto
        simp only [zero_smul, add_zero] at h
        rwa [show φ.symm q = p from φ.left_inv hpφ] at h
      obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1
        ((hnhds 0).and (hcont.eventually (Ioo_mem_nhds hint.1 hint.2)))
      obtain ⟨ht, hr⟩ := @hsub (-(ε / 2)) (by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith)
      have h := (hslab _ (φ.map_target ht)).1 (Ioo_subset_Icc_self hr)
      rw [φ.right_inv ht] at h
      simp [e, ← h0] at h
      linarith
    rcases hv with rfl | rfl
    · refine ⟨_, by simp [q, φ.left_inv hpφ], hγ 0, ?_⟩
      filter_upwards [hnhds 0, (Ioi_mem_nhds (neg_lt_zero.2 h00) : Ioi (-q 0) ∈ 𝓝 (0 : ℝ))]
        with r hr hr'
      exact hin r 0 (Or.inl ⟨rfl, by linarith [hr'.out]⟩) hr
    · exact ⟨_, by simp [q, φ.left_inv hpφ], hγ 1, hev1⟩

/-- Two vectors whose span contains the tangent plane span it. -/
theorem tangentSpan_eq_span_pair (hp : p ∈ S.carrier)
    (hle : tangentSpan S.carrier p ≤ Submodule.span ℝ {u, v}) :
    tangentSpan S.carrier p = Submodule.span ℝ {u, v} := by
  obtain ⟨v₀, v₁, hli, heq, -⟩ := exists_curves S hp
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v₀, v₁])) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![u, v])) ≤ 2 :=
    (finrank_range_le_card ![u, v]).trans_eq (Fintype.card_fin 2)
  have hr : ∀ x y : EuclideanSpace ℝ (Fin 3) × ℝ, Set.range ![x, y] = {x, y} := fun x y => by
    ext z
    simp [eq_comm, or_comm]
  rw [hr] at h1 h2
  rw [heq, h1]
  exact h2

/-- A positive frame `(a u + b v, c v)` with `a c` positive makes `(u, v)` positive, and with
`a c` negative makes `(v, u)` positive. -/
theorem isPositiveFrame_of_combination {a b c : ℝ} (hu : u ∈ tangentSpan S.carrier p)
    (hv : v ∈ tangentSpan S.carrier p) (h : S.IsPositiveFrame p (a • u + b • v) (c • v)) :
    (0 < a * c → S.IsPositiveFrame p u v) ∧ (a * c < 0 → S.IsPositiveFrame p v u) := by
  obtain ⟨form, -, halt, -, hiff⟩ := S.exists_form
  obtain ⟨hp, -, -, h1⟩ := (hiff _ _ _).1 h
  simp [halt p hp v] at h1
  have h3 := halt p hp (u + v)
  simp [halt p hp u, halt p hp v] at h3
  constructor <;> intro hac
  · refine (hiff p u v).2 ⟨hp, hu, hv, ?_⟩
    by_contra hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hac.le (not_lt.1 hle)]
  · refine (hiff p v u).2 ⟨hp, hv, hu, ?_⟩
    by_contra hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.2 hac.le) (not_lt.1 hle)]

/-- A positive frame spans the tangent plane. -/
theorem span_pair_eq_tangentSpan (h : S.IsPositiveFrame p u v) :
    Submodule.span ℝ {u, v} = tangentSpan S.carrier p := by
  obtain ⟨v₀, v₁, hli, heq, -⟩ := S.exists_curves (mem_carrier_of_isPositiveFrame S h)
  obtain ⟨hu, hv⟩ := mem_tangentSpan_of_isPositiveFrame S h
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (pair_subset_iff.2 ⟨hu, hv⟩)) ?_
  rw [heq, ← Matrix.range_cons_cons_empty, ← Matrix.range_cons_cons_empty,
    finrank_span_eq_card hli, finrank_span_eq_card (S.linearIndependent_of_isPositiveFrame h)]

/-- Positive frames at a point, each of an upward and a horizontal vector, have their horizontal
vectors pointing the same way. -/
theorem exists_pos_smul_of_isPositiveFrame {w w' : EuclideanSpace ℝ (Fin 3) × ℝ}
    {x x' : EuclideanSpace ℝ (Fin 3)} (h : S.IsPositiveFrame p w (x, 0))
    (h' : S.IsPositiveFrame p w' (x', 0)) (hw : 0 < w.2) (hw' : 0 < w'.2) :
    ∃ k : ℝ, 0 < k ∧ x' = k • x := by
  obtain ⟨hw'S, hx'S⟩ := mem_tangentSpan_of_isPositiveFrame S h'
  rw [← S.span_pair_eq_tangentSpan h, Submodule.mem_span_pair] at hw'S hx'S
  obtain ⟨a, b, rfl⟩ := hw'S
  obtain ⟨c, k, hk⟩ := hx'S
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hk
  obtain rfl : c = 0 := by simpa [hw.ne'] using e₂
  replace e₁ : k • x = x' := by simpa using e₁
  have ha : 0 < a := pos_of_mul_pos_left (by simpa using hw') hw.le
  obtain ⟨hwS, hxS⟩ := mem_tangentSpan_of_isPositiveFrame S h
  have hcomb := S.isPositiveFrame_of_combination hwS hxS
    (a := a) (b := b) (c := k)
    (by rwa [show k • ((x, 0) : EuclideanSpace ℝ (Fin 3) × ℝ) = (x', 0) by simp [e₁]])
  refine ⟨k, lt_of_not_ge fun hk => ?_, e₁.symm⟩
  rcases hk.lt_or_eq with hneg | rfl
  · exact S.not_isPositiveFrame_swap h (hcomb.2 (mul_neg_of_pos_of_neg ha hneg))
  · exact ((S.linearIndependent_of_isPositiveFrame h').ne_zero 1) (by simp [← e₁])

/-- Two links that cut a surface at one time pass a common point the same way. -/
theorem pos_of_isSliceAt {t c : ℝ} {L L' : Link} (h : S.IsSliceAt t L) (h' : S.IsSliceAt t L')
    {i : Fin L.numComponents} {j : Fin L'.numComponents} {r r' : ℝ}
    (hc : L'.curve j r' = L.curve i r) (hd : deriv (L'.curve j) r' = c • deriv (L.curve i) r) :
    0 < c := by
  obtain ⟨w, hw, hpos⟩ := h.2 i r
  obtain ⟨w', hw', hpos'⟩ := h'.2 j r'
  rw [hc, hd] at hpos'
  obtain ⟨k, hk, hkc⟩ := S.exists_pos_smul_of_isPositiveFrame hpos hpos' hw hw'
  have hne : deriv (L.curve i) r ≠ 0 := fun he =>
    (S.linearIndependent_of_isPositiveFrame hpos).ne_zero 1 (by simp [he])
  exact (smul_left_injective ℝ hne hkc).symm ▸ hk

/-- A surface is not cut at one time both in a link and in a link that passes one of its points
the other way. -/
theorem not_isSliceAt_reversed {t : ℝ} {L L' : Link} (h : S.IsSliceAt t L)
    {i : Fin L.numComponents} {j : Fin L'.numComponents} {r r' : ℝ}
    (hc : L'.curve j r' = L.curve i r) (hd : deriv (L'.curve j) r' = -deriv (L.curve i) r) :
    ¬ S.IsSliceAt t L' := fun h' =>
  absurd (S.pos_of_isSliceAt h h' hc (c := -1) (by rw [hd, neg_one_smul])) (by norm_num)

/-- Along a path of independent tangent frames the orientation does not change. -/
theorem isPositiveFrame_iff_of_path {γ U V : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (hV : ContinuousOn V (Icc a b))
    (hmem : ∀ r ∈ Icc a b, γ r ∈ S.carrier ∧ U r ∈ tangentSpan S.carrier (γ r) ∧
      V r ∈ tangentSpan S.carrier (γ r) ∧ LinearIndependent ℝ ![U r, V r]) :
    S.IsPositiveFrame (γ a) (U a) (V a) ↔ S.IsPositiveFrame (γ b) (U b) (V b) := by
  obtain ⟨form, hc, -, hnd, hiff⟩ := S.exists_form
  let g := fun r => form (γ r) (U r) (V r)
  have hg : ContinuousOn g (Icc a b) :=
    ((hc.comp hγ fun r hr => (hmem r hr).1).clm_apply hU).clm_apply hV
  have hne : ∀ r ∈ Icc a b, g r ≠ 0 := fun r hr => by
    obtain ⟨h1, h2, h3, h4⟩ := hmem r hr
    exact hnd _ h1 _ h2 _ h3 h4
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  have key : ∀ r ∈ Icc a b, (S.IsPositiveFrame (γ r) (U r) (V r) ↔ 0 < g r) := fun r hr =>
    ⟨fun h => ((hiff _ _ _).1 h).2.2.2,
      fun h => (hiff _ _ _).2 ⟨(hmem r hr).1, (hmem r hr).2.1, (hmem r hr).2.2.1, h⟩⟩
  rw [key a ha, key b hb]
  constructor <;> intro h <;> by_contra hneg
  · obtain ⟨r, hr, hr0⟩ := isPreconnected_Icc.intermediate_value hb ha hg
      (show (0 : ℝ) ∈ Icc (g b) (g a) from ⟨not_lt.1 hneg, h.le⟩)
    exact hne r hr hr0
  · obtain ⟨r, hr, hr0⟩ := isPreconnected_Icc.intermediate_value ha hb hg
      (show (0 : ℝ) ∈ Icc (g a) (g b) from ⟨not_lt.1 hneg, h.le⟩)
    exact hne r hr hr0

end Canon.LinkCobordism
