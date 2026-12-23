/-
Existence of the rotated index.
-/
import Canon.KnotResurgence.StateIntegrand
import Canon.KnotResurgence.TriangulationDatum
import Canon.Lemmas.KnotResurgence.SymplecticProperty
import Canon.Lemmas.KnotResurgence.TetrahedronIdentities.Summation
import Canon.Lemmas.ThreeDIndex.Summand

/-!
# The rotated index exists on triangulations with angles

The dihedral angles of a geometric ideal triangulation of a hyperbolic knot complement are positive,
and the meridian has no rotation for them.  With such angles the indices at the multiples of the
meridian have a sum, as only finitely many summands of all of them reach below any degree.

## Main results

* `TuraevViro.GluedTetrahedra.eq_zero_of_weightedRow_eq`: the rows of the edges and of a peripheral
  curve are independent modulo the rows that are constant in every tetrahedron.
* `TuraevViro.GluedTetrahedra.exists_isRotatedIndex`: **the rotated index exists.**
* `TuraevViro.GluedTetrahedra.IsNeumannZagierDatum.exists_isRotatedIndex`: it exists where there are
  angles for the contours of the state integral.
-/

noncomputable section

open Finset HahnSeries SpineCalculus SpineCalculus.NeumannZagier

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {L : T.CuspLoop}

/-- If a multiple of the row of a peripheral curve and a combination of edge rows, in which one edge
does not occur, add up to a row that is constant in every tetrahedron, then both are zero. -/
theorem eq_zero_of_weightedRow_eq (hT : T.IsOneCusped) (hL : L.IsPeripheralCurve) {n : ℤ}
    {k : T.Edge → ℤ} {e₀ : T.Edge} (hk : k e₀ = 0)
    (h : ∀ t i j, T.weightedRow k (fun t j => n * L.cornerCount t j) t i =
      T.weightedRow k (fun t j => n * L.cornerCount t j) t j) : n = 0 ∧ k = 0 := by
  obtain ⟨w, hw, hne⟩ := exists_shapePairing_cornerCount_ne_zero hT.1 L hL.loopClass_ne_zero
  let φ : (T.Tet → Fin 3 → ℤ) →+ ℤ := AddMonoidHom.mk' (fun x => shapePairing x (turningRow w))
    fun x y => by
      simp only [shapePairing, Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring
  have hrow : T.weightedRow k (fun t j => n * L.cornerCount t j) =
      n • L.cornerCount + ∑ e, k e • fun t j => (T.edgeCount e t j : ℤ) := by
    funext t j
    simp [weightedRow]
  have h0 : φ (T.weightedRow k fun t j => n * L.cornerCount t j) = 0 :=
    sum_eq_zero fun t _ => by rw [h t 0 1, h t 2 1]; ring
  have hn : n = 0 := by
    rw [hrow, map_add, map_zsmul, map_sum, sum_eq_zero fun e _ => ?_, add_zero] at h0
    · exact (mul_eq_zero.1 h0).resolve_right hne
    · rw [map_zsmul]
      exact (congrArg (k e • ·) (shapePairing_edgeCount_turningRow e hw)).trans (smul_zero _)
  subst hn
  refine ⟨rfl, funext fun e => ?_⟩
  rw [Pi.zero_apply, ← hk]
  refine redundantWeights_eq_const (subsingleton_vertexClass hT) (fun t j => ?_) e e₀
  simpa [weightedRow, GluedTetrahedra.sum_mul_edgeCount] using h t j 1

variable {α : T.Tet → Fin 3 → ℝ}

/-- For positive angles without rotation along a loop, the order of a summand bounds the excess of
each argument over the least one in its tetrahedron. -/
theorem angle_mul_excess_le (hα : ∀ t j, 0 < α t j) (h1 : ∀ t, ∑ j, α t j = 1)
    (h2 : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j = 2)
    (h0 : ∑ t, ∑ j, (L.cornerCount t j : ℝ) * α t j = 0) (n : ℤ) (k : T.Edge → ℤ) (t : T.Tet)
    (i j : Fin 3) : α t i * ((T.weightedRow k (fun t j => n * L.cornerCount t j) t i : ℝ) -
      T.weightedRow k (fun t j => n * L.cornerCount t j) t j) ≤
        ThreeDIndex.summandOrder T.incidence (fun t j => n * L.cornerCount t j) k := by
  let v (t : T.Tet) (j : Fin 3) : ℤ :=
    ThreeDIndex.edgeSum T.incidence k t j + n * L.cornerCount t j
  let m (t : T.Tet) : ℤ := min (v t 0) (min (v t 1) (v t 2))
  have hm (t : T.Tet) (j : Fin 3) : m t ≤ v t j := by fin_cases j <;> simp [m]
  have hv : T.weightedRow k (fun t j => n * L.cornerCount t j) = v :=
    funext fun t => funext fun j => add_comm _ _
  have hle (t : T.Tet) : ∑ j, α t j * ((v t j : ℝ) - m t) ≤
      ThreeDIndex.argsOrder (v t) + ∑ j, α t j * v t j := by
    have h3 : (0 : ℤ) ≤ ThreeDIndex.argsOrder (v t) + m t := by
      have := hm t 0
      have := hm t 1
      have := hm t 2
      simp only [ThreeDIndex.argsOrder, m] at *
      nlinarith [mul_nonneg (sub_nonneg.2 (hm t 0)) (sub_nonneg.2 (hm t 1))]
    have h4 : (0 : ℝ) ≤ ThreeDIndex.argsOrder (v t) + m t := by exact_mod_cast h3
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1]
    linarith
  have hsum : ∑ t, ∑ j, α t j * (v t j : ℝ) = 2 * ∑ e, (k e : ℝ) := calc
    _ = ∑ t, ∑ j, ∑ e, k e * (T.edgeCount e t j * α t j) +
        n * ∑ t, ∑ j, (L.cornerCount t j : ℝ) * α t j := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
      simp only [v, ThreeDIndex.edgeSum, incidence, Int.cast_add, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast, mul_add, mul_sum]
      congr 1
      · exact sum_congr rfl fun e _ => by ring
      · ring
    _ = ∑ e, k e * ∑ t, ∑ j, (T.edgeCount e t j * α t j) := by
      rw [h0, mul_zero, add_zero]
      simp only [mul_sum]
      rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
    _ = _ := by simp only [h2, mul_comm _ (2 : ℝ), mul_sum]
  have hnn (t : T.Tet) (j : Fin 3) : 0 ≤ α t j * ((v t j : ℝ) - m t) :=
    mul_nonneg (hα t j).le (sub_nonneg.2 (by exact_mod_cast hm t j))
  rw [hv]
  calc α t i * ((v t i : ℝ) - v t j) ≤ α t i * ((v t i : ℝ) - m t) := by
        gcongr
        · exact (hα t i).le
        · exact hm t j
    _ ≤ ∑ j, α t j * ((v t j : ℝ) - m t) :=
        single_le_sum (fun j _ => hnn t j) (mem_univ i)
    _ ≤ ∑ t, ∑ j, α t j * ((v t j : ℝ) - m t) :=
        single_le_sum (f := fun t => ∑ j, α t j * ((v t j : ℝ) - m t))
          (fun t _ => sum_nonneg fun j _ => hnn t j) (mem_univ t)
    _ ≤ _ := (sum_le_sum fun t _ => hle t).trans_eq (by
        rw [sum_add_distrib, hsum, ThreeDIndex.summandOrder]
        push_cast
        exact add_comm _ _)

/-- **The rotated index exists** on a one-cusped triangulation with positive angles, in units of
`π`, that have the sum `1` in every tetrahedron, the sum `2` around every edge and no rotation
along the meridian, as the dihedral angles of a geometric triangulation have. -/
theorem exists_isRotatedIndex (hT : T.IsOneCusped) (hL : L.IsPeripheralCurve)
    (hα : ∀ t j, 0 < α t j) (h1 : ∀ t, ∑ j, α t j = 1)
    (h2 : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j = 2)
    (h0 : ∑ t, ∑ j, (L.cornerCount t j : ℝ) * α t j = 0) : ∃ I, T.IsRotatedIndex L I := by
  obtain ⟨x, -⟩ := hT.2.1
  let e₀ : T.Edge := T.edge x.1 ⟨{0, 1}, rfl⟩
  let c (n : ℤ) (t : T.Tet) (j : Fin 3) : ℤ := n * L.cornerCount t j
  have hfin (D : ℤ) : {p : ℤ × {k : T.Edge → ℤ // k e₀ = 0} |
      ∃ d ≤ D, (T.indexSummand (c p.1) p.2.1).coeff d ≠ 0}.Finite := by
    let f (p : ℤ × {k : T.Edge → ℤ // k e₀ = 0}) (t : T.Tet) (j : Fin 3) : ℤ :=
      T.weightedRow p.2.1 (c p.1) t j - T.weightedRow p.2.1 (c p.1) t 0
    refine Set.Finite.of_finite_image (f := f) (((Set.Finite.pi fun t => Set.Finite.pi fun j =>
      Set.finite_Icc (-⌈D / α t 0⌉) ⌈D / α t j⌉)).subset ?_) ?_
    · rintro _ ⟨⟨n, k⟩, ⟨d, hd, hne⟩, rfl⟩ t - j -
      have ho : ThreeDIndex.summandOrder T.incidence (c n) k.1 ≤ D :=
        (not_lt.1 fun h => hne ((T.indexSummand_order _ _).1 d h)).trans hd
      have hb (i j : Fin 3) : T.weightedRow k.1 (c n) t i - T.weightedRow k.1 (c n) t j ≤
          ⌈D / α t i⌉ := by
        refine Int.cast_le.1 (le_trans ?_ (Int.le_ceil (D / α t i)))
        rw [le_div_iff₀' (hα t i), Int.cast_sub]
        exact (angle_mul_excess_le hα h1 h2 h0 n k.1 t i j).trans (by exact_mod_cast ho)
      exact ⟨neg_le.1 ((neg_sub _ _).trans_le (hb 0 j)), hb j 0⟩
    · rintro ⟨n, k⟩ - ⟨n', k'⟩ - h
      have hsub (t : T.Tet) (j : Fin 3) : T.weightedRow (k.1 - k'.1) (c (n - n')) t j =
          T.weightedRow k.1 (c n) t j - T.weightedRow k'.1 (c n') t j := by
        simp only [weightedRow, c, Pi.sub_apply, sub_mul, sum_sub_distrib]
        ring
      have hd (t : T.Tet) (j : Fin 3) : T.weightedRow k.1 (c n) t j - T.weightedRow k.1 (c n) t 0 =
          T.weightedRow k'.1 (c n') t j - T.weightedRow k'.1 (c n') t 0 :=
        congrFun (congrFun h t) j
      obtain ⟨hn, hk⟩ := eq_zero_of_weightedRow_eq hT hL (n := n - n') (k := k.1 - k'.1) (e₀ := e₀)
        (by rw [Pi.sub_apply, k.2, k'.2, sub_zero]) fun t i j => by
          have := hsub t i
          have := hsub t j
          have := hd t i
          have := hd t j
          simp only [c] at *
          omega
      exact Prod.ext (sub_eq_zero.1 hn) (Subtype.ext (sub_eq_zero.1 hk))
  obtain ⟨s, hs⟩ := ThreeDIndex.exists_family_of_finite _ hfin
  obtain ⟨r, hr, -⟩ := ThreeDIndex.exists_fiberwise s Prod.fst
  refine ⟨r.hsum, hL, r, fun n => (T.isThreeDIndex_iff hT e₀ _ _).2 ?_, rfl⟩
  have hinj : Function.Injective fun k : {k : T.Edge → ℤ // k e₀ = 0} => (n, k) :=
    fun _ _ h => (Prod.ext_iff.1 h).2
  obtain ⟨u, hu⟩ := ThreeDIndex.exists_family_of_finite
    (fun k : {k : T.Edge → ℤ // k e₀ = 0} => T.indexSummand (c n) k.1)
    fun D => Set.Finite.preimage (f := fun k => (n, k)) hinj.injOn (hfin D)
  refine ⟨u, hu, HahnSeries.ext (funext fun d => ?_)⟩
  have hrange : Prod.fst ⁻¹' {n} = Set.range fun k : {k : T.Edge → ℤ // k e₀ = 0} => (n, k) := by
    ext ⟨m, k⟩
    simp [eq_comm]
  rw [SummableFamily.coeff_hsum, hr, hrange, finsum_mem_range hinj]
  exact finsum_congr fun k => by rw [hu, hs]

variable [DecidableEq T.Tet] {D : NeumannZagierDatum T.Tet}

/-- **The rotated index exists where there is a strict angle structure** whose angles satisfy the
Neumann–Zagier equations of the edges and of the meridian.  Such angles give the contours of the
state integral. -/
theorem IsNeumannZagierDatum.exists_isRotatedIndex (hD : T.IsNeumannZagierDatum L D)
    (hθ : D.strictAngles.Nonempty) : ∃ I, T.IsRotatedIndex L I := by
  obtain ⟨hT, hL, ⟨e, i₀, hrow⟩, -⟩ := hD
  obtain ⟨θ, θ'', hpos, heq⟩ := hθ
  let α (t : T.Tet) : Fin 3 → ℝ :=
    ![θ t / Real.pi, 1 - θ t / Real.pi - θ'' t / Real.pi, θ'' t / Real.pi]
  have hsum (c : T.Tet → Fin 3 → ℤ) : ∑ t, ∑ j, (c t j : ℝ) * α t j =
      (∑ t, (((c t 0 - c t 1 : ℤ) : ℝ) * θ t + ((c t 2 - c t 1 : ℤ) : ℝ) * θ'' t)) / Real.pi +
        ∑ t, (c t 1 : ℝ) := by
    rw [sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [α, Fin.sum_univ_three, Matrix.cons_val]
    push_cast
    ring
  have hi (i : T.Tet) : ∑ t, ((D.A i t : ℝ) * θ t + (D.B i t : ℝ) * θ'' t) = Real.pi * D.ν i := by
    rw [sum_add_distrib]
    exact congrFun heq i
  have hloop : ∑ t, ∑ j, (L.cornerCount t j : ℝ) * α t j = 0 := by
    have h := hi i₀
    simp only [fun t => ((hrow i₀).2 rfl).1 t, ((hrow i₀).2 rfl).2, Equiv.refl_apply] at h
    rw [hsum, h, mul_div_cancel_left₀ _ Real.pi_ne_zero]
    push_cast
    ring
  have hedge (i : T.Tet) (h0 : i ≠ i₀) : ∑ t, ∑ j, (T.edgeCount (e i) t j : ℝ) * α t j = 2 := by
    have h := hi i
    have hs := hsum fun t j => T.edgeCount (e i) t j
    simp only [fun t => ((hrow i).1 h0).1 t, ((hrow i).1 h0).2, Equiv.refl_apply] at h
    rw [h, mul_div_cancel_left₀ _ Real.pi_ne_zero] at hs
    push_cast at hs
    linarith
  have h1 (t : T.Tet) : ∑ j, α t j = 1 := by
    simp only [α, Fin.sum_univ_three, Matrix.cons_val]
    ring
  refine GluedTetrahedra.exists_isRotatedIndex hT hL (α := α) (fun t j => ?_) h1 (fun x => ?_) hloop
  · obtain ⟨h2, h3, h4⟩ := hpos t
    have hπ := Real.pi_pos
    have h5 : (θ t + θ'' t) / Real.pi < 1 := (div_lt_one hπ).2 h4
    rw [add_div] at h5
    fin_cases j
    · exact div_pos h2 hπ
    · exact show 0 < 1 - θ t / Real.pi - θ'' t / Real.pi by linarith
    · exact div_pos h3 hπ
  · obtain ⟨i, rfl⟩ := e.surjective x
    obtain rfl | h0 := eq_or_ne i i₀
    · have htot : ∑ i, (∑ t, ∑ j, (T.edgeCount (e i) t j : ℝ) * α t j - 2) = 0 := by
        have h2 (t : T.Tet) (j : Fin 3) : ∑ x, (T.edgeCount x t j : ℝ) = 2 := by
          exact_mod_cast T.sum_edgeCount t j
        rw [sum_sub_distrib, e.sum_comp fun x => ∑ t, ∑ j, (T.edgeCount x t j : ℝ) * α t j,
          sum_comm, sum_congr rfl fun t _ => sum_comm]
        simp only [← sum_mul, h2, ← mul_sum, h1, mul_one, sum_const, sub_self]
      rw [Fintype.sum_eq_single i fun k hk => sub_eq_zero.2 (hedge k hk)] at htot
      exact sub_eq_zero.1 htot
    · exact hedge i h0

end TuraevViro.GluedTetrahedra

end
