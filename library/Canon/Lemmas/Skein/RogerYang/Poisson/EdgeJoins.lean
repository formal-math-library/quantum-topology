/-
The values of two edges joined at a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.ArcDeterminants
import Canon.Lemmas.Skein.RogerYang.Poisson.JoinLift
import Canon.Lemmas.Teichmuller.Penner.FanAngle

/-!
# Values of joined edges

At a puncture of an edge model two edges joined on one side have the product of their lambda
lengths times the generalized angle between them on that side as absolute value, and the two
angles make up the horocycle.

## Main statements

* `Skein.RogerYang.Poisson.IsEdgeModel.minimalPeriod_pos`: every corner comes back to itself.
* `Skein.RogerYang.Poisson.IsEdgeModel.exists_norm_joins`: horocycle and values of the joins.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FareySet FareySet.IdealTriangulation Surface Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

open Teichmuller (cornerSucc cornerLength generalizedAngle)

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {U : TopologicalSpace.Opens Sbar} {E : Type*} {n : ℕ}
  {o : Manifold.Orientation (𝓡 2) Sbar} {T : Surface.IdealTriangulation U (Fin n) E}
  {χ : Fin n × Fin 3 → OpenPartialHomeomorph Sbar ℂ}
  {ξ : Fin n × Fin 3 → ℝ × ℝ → Surface.idealTriangle}

/-- **Every corner of an edge model comes back to itself round its puncture.** -/
theorem IsEdgeModel.minimalPeriod_pos (h : IsEdgeModel o T χ ξ) (p : Fin n × Fin 3) :
    0 < Function.minimalPeriod (cornerSucc T) p := by
  have hsucc : ∀ q : Fin n × Fin 3, cornerSucc T q = otherEnd T (q.1, q.2 + 2) := fun q => by
    rw [otherEnd, show q.2 + 2 + 1 = q.2 by omega]
  have hinj : Function.Injective (cornerSucc T) := fun a b e => by
    rw [hsucc, hsucc] at e
    have e' := congrArg (otherEnd T) e
    rw [h.otherEnd_otherEnd, h.otherEnd_otherEnd] at e'
    exact Prod.ext (Prod.ext_iff.1 e').1 (add_right_cancel (Prod.ext_iff.1 e').2)
  exact Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts p)

variable [T2Space Sbar] [Finite E]

/-- **Two joined edges.**  At the puncture of the corner `q` the two generalized angles between
the ends at `q` and at the `i`-th corner after it make up the horocycle, and the arc joined from
these edges on the side `e` has the product of the two lambda lengths times the generalized
angle on that side as absolute value. -/
theorem IsEdgeModel.exists_norm_joins (h : IsEdgeModel o T χ ξ) {g k : ℕ}
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g k) {q : Fin n × Fin 3} {i : ℕ}
    (hi : 0 < i) (him : i < Function.minimalPeriod (cornerSucc T) q)
    (x : Teichmuller.DecoratedSpace (Subtype.val : U → Sbar))
    {W : Link (range (Subtype.val : U → Sbar))ᶜ → ℂ} (hW : HasArcDeterminants x W) :
    let succ := cornerSucc T
    let p := succ^[i] q
    let y := fun e => Real.exp (Teichmuller.DecoratedSpace.signedLength x (T.edgeSet e) / 2)
    let ang : ℝ := 2 * Real.pi * i / Function.minimalPeriod succ q
    (∀ hv, (x.horocycleLength ⟨(χ q).symm 0, hv⟩ : ℝ) =
        generalizedAngle T y p q + generalizedAngle T y q p) ∧
    ∀ (δ c e : ℝ), 0 < δ → δ ≤ 1 / 8 → 0 < c → 6 * c ≤ δ → (e = 1 ∨ e = -1) →
      let k : Fin 2 → ℝ → Sbar :=
        ![turnGerm (χ q) (4 * Complex.exp ((ang : ℂ) * Complex.I)) δ (Real.pi - ang)
            (edgeCurve T χ p), edgeCurve T χ q]
      ∀ (H : ℝ × ℝ → ℝ) (L : Link (range (Subtype.val : U → Sbar))ᶜ),
      IsArcSystem (range (Subtype.val : U → Sbar))ᶜ (fun _ : Fin 1 => joinCurve (χ q) 4 c e k) →
      IsHeights (fun _ : Fin 1 => joinCurve (χ q) 4 c e k) (fun _ => H) →
      L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun _ : Fin 1 => heightBand (joinCurve (χ q) 4 c e k) H) →
      ‖W L‖ = y (T.side p.1 p.2) * y (T.side q.1 q.2) *
        (if e = 1 then generalizedAngle T y q p else generalizedAngle T y p q) := by
  classical
  dsimp only
  have : ConnectedSpace U := hS.isOfType.connectedSpace
  obtain ⟨G, C, X, _, _, _, _, _, _, pr, cusp, Tf, π, hπ, hL⟩ := exists_marking_of_connected T
  obtain ⟨v, x₁, x₂, hc, rfl⟩ := hπ.surj q
  have hinn : ∀ j, Tf.IsInnerEdge j := fun j => Tf.isInnerEdge_of_isOfType hS.isOfType j
  set succ := cornerSucc T
  set q := π (v, x₁, x₂)
  set m := Function.minimalPeriod succ q with hm
  set p := succ^[i] q with hp
  set y := fun e => Real.exp (Teichmuller.DecoratedSpace.signedLength x (T.edgeSet e) / 2) with hy
  have hm0 : 0 < m := h.minimalPeriod_pos q
  -- the vectors
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := Tf)
  obtain ⟨Φ, hx⟩ := Teichmuller.exists_isVectorModel_of_lambdaLength hS Tf hπ hL B
    (lam := fun e => ⟨y e, Real.exp_pos _⟩) (x := x) fun e => rfl
  set u := Teichmuller.pennerVec Tf (fun e => y e) B
  have hlam : ∀ e, 0 < y e := fun e => Real.exp_pos _
  have hin : ∀ a b, Tf.IsEdge s(a, b) → ∃ c, sbtw a c b := fun a b he => by
    obtain ⟨j, hj⟩ := Tf.isEdge_iff_exists.1 he
    exact hinn j a b hj
  have hlen : ∀ a b j, Tf.label s(a, b) = some j → |Teichmuller.vecDet (u a) (u b)| = y j :=
    fun a b j hj => Teichmuller.abs_vecDet_pennerVec Tf hlam B hin hj
  have hpos : ∀ a b c, IsCorner Tf.label a b c → 0 < Teichmuller.vecDet3 (u a) (u b) (u c) :=
    fun a b c hc => Teichmuller.vecDet3_pennerVec_pos Tf hlam B (Tf.isEdge_comm.mp hc.2.2.2) hc.1
  -- the corners from `q` to `p` and from `p` to `q`
  have hex : ∃ j, succ^[j] q = p := ⟨i, rfl⟩
  have hfind : Nat.find hex = i := (Nat.find_eq_iff hex).2 ⟨rfl, fun j hj e => hj.ne
    (Function.iterate_injOn_Iio_minimalPeriod (show j < m by omega) him e)⟩
  have hpq : q ≠ p := fun e =>
    hi.ne (Function.iterate_injOn_Iio_minimalPeriod (mem_Iio.2 hm0) (mem_Iio.2 him) e)
  have hback : succ^[m - i] p = q := by
    rw [hp, ← Function.iterate_add_apply, Nat.sub_add_cancel him.le, hm,
      Function.iterate_minimalPeriod]
  have hex' : ∃ j, succ^[j] p = q := ⟨_, hback⟩
  have hfind' : Nat.find hex' = m - i := (Nat.find_eq_iff hex').2 ⟨hback, fun j hj e => by
    rw [hp, ← Function.iterate_add_apply] at e
    have := Function.iterate_injOn_Iio_minimalPeriod (mem_Iio.2 (show j + i < m by omega))
      (mem_Iio.2 hm0) e
    omega⟩
  have hangle : generalizedAngle T y q p = ∑ j ∈ Finset.range i, cornerLength T y (succ^[j] q) := by
    rw [generalizedAngle, dif_pos hex]
    exact Finset.sum_congr (congrArg _ (by convert hfind)) fun _ _ => rfl
  have hangle' : generalizedAngle T y p q =
      ∑ j ∈ Finset.range (m - i), cornerLength T y (succ^[j] p) := by
    rw [generalizedAngle, dif_pos hex']
    exact Finset.sum_congr (congrArg _ (by convert hfind')) fun _ _ => rfl
  refine ⟨fun hv => ?_, fun δ c e hδ hδ' hc0 hcδ he H L hAS hH hLd => ?_⟩
  · rw [add_comm, Teichmuller.generalizedAngle_add_swap y hpq hm0 hex]
    refine Teichmuller.horocycleLength_eq_sum_cornerLength hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff
      hinn hlen hpos hS hx hc ?_
    -- the cusp runs to the centre of the disc
    obtain ⟨pt, hpt, -, -⟩ := Tf.exists_punctureMap hS
    obtain ⟨_, _, ℓ, -, -, -, hℓ, -⟩ := h.discs.exists_fan_lift hL hπ hinn hc hm0
    obtain ⟨-, hℓp, hℓ0, -⟩ := hℓ 0
    have : (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)).NeBot :=
      mem_closure_iff_comap_neBot.1 (by
        rw [closure_Ioo zero_ne_one]
        exact left_mem_Icc.2 zero_le_one)
    have hc0' : ContinuousWithinAt (edgeCurve T χ q) (Icc 0 1) 0 :=
      ((h.isArcSystem_edgeCurve fun _ : Fin 1 => q).contMDiffOn 0).continuousOn 0
        (left_mem_Icc.2 zero_le_one)
    have hlim : Tendsto (fun t : Ioo (0 : ℝ) 1 => (pr (ℓ 0 t) : Sbar)) (comap Subtype.val (𝓝 0))
        (𝓝 ((χ q).symm 0)) := by
      rw [← edgeCurve_zero (T := T) (χ := χ) q]
      refine (hc0'.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨tendsto_comap, Eventually.of_forall fun t => Ioo_subset_Icc_self t.2⟩)).congr fun t => ?_
      simp only [Function.comp_apply, edgeCurve_of_mem q t.2, hℓp]
      rfl
    rw [show ((⟨(χ q).symm 0, hv⟩ : Teichmuller.Puncture (Subtype.val : U → Sbar)).1) = pt v from
      tendsto_nhds_unique hlim ((hpt v).comp hℓ0)]
    exact hpt v
  · obtain ⟨w, -, hw, hwπ, hlift⟩ := exists_lift_joinCurve h hL hπ hinn hc hm0
    obtain ⟨l, hl, hlp, h0, h1⟩ := hlift i him.le δ c e hδ hδ' hc0 hcδ he
    rw [hW.norm_eq hx (hH.isLinkParam hAS) hLd hl hlp h0 h1]
    have hside : ∀ j, |Teichmuller.vecDet (u v) (u (w j))| =
        y (T.side (succ^[j] q).1 (succ^[j] q).2) := fun j =>
      hlen _ _ _ (by rw [hπ.label_eq _ _ _ (hw j), hwπ])
    rcases he with rfl | rfl
    · rw [if_pos rfl, if_pos rfl, hangle,
        Teichmuller.sum_cornerLength_eq_abs hπ.label_eq hπ.rotate hlen hpos hw hwπ, hside 0,
        hside i, Teichmuller.vecDet_swap, abs_neg]
      simp only [Function.iterate_zero, id_eq]
      field_simp [(hlam _).ne']
      simp only [y, p, q, succ]
      ring
    · have hw' : ∀ j, IsCorner Tf.label v (w (i + j)) (w (i + (j + 1))) := fun j => hw (i + j)
      have hwπ' : ∀ j, π (v, w (i + j), w (i + (j + 1))) = succ^[j] p := fun j => by
        rw [hp, ← Function.iterate_add_apply, add_comm j i]
        exact hwπ (i + j)
      have hne : ¬ (-1 : ℝ) = 1 := by norm_num
      rw [if_neg hne, if_neg hne, hangle',
        Teichmuller.sum_cornerLength_eq_abs hπ.label_eq hπ.rotate hlen hpos
          (w := fun j => w (i + j)) hw' hwπ', Nat.add_sub_cancel' him.le, add_zero,
            hside i, hside m, hm,
        Function.iterate_minimalPeriod]
      field_simp [(hlam _).ne']
      simp only [y, p, q, succ]
      ring

end Skein.RogerYang.Poisson
