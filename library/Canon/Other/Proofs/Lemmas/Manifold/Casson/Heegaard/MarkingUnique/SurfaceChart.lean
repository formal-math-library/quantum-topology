import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.SideChart
import Canon.Other.Proofs.Lemmas.Manifold.DoubleSwap
import Canon.Other.Proofs.Lemmas.Manifold.EuclideanPlane
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation

/-!
# The splitting surface as an oriented surface

A side chart restricted to its horizontal plane is a chart of the splitting surface. The change
between two of them preserves the orientation of the plane, as the change in space preserves
orientation and both sides.

## Main definitions

* `Canon.CassonHeegaard.planePoint`, `Canon.CassonHeegaard.IsSideChart.planeChart`

## Main results

* `Canon.CassonHeegaard.IsSideChart.isOrientationPreservingAt_change`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff unitInterval

namespace Canon.CassonHeegaard

/-- The point of the horizontal plane of space over a point of the plane. -/
def planePoint (v : EuclideanPlane) : EuclideanSpace ℝ (Fin 3) := !₂[v 0, v 1, 0]

theorem planePoint_two (v : EuclideanPlane) : planePoint v 2 = 0 := rfl

theorem planePoint_zero : planePoint 0 = 0 := by
  ext i
  fin_cases i <;> simp [planePoint]

theorem planePoint_proj (w : EuclideanSpace ℝ (Fin 3)) (hw : w 2 = 0) :
    planePoint !₂[w 0, w 1] = w := by
  ext i
  fin_cases i <;> simp [planePoint, hw]

theorem planePoint_single {i : Fin 2} (s : ℝ) :
    planePoint (EuclideanSpace.single i s) = EuclideanSpace.single i.castSucc s := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [planePoint]

theorem isEmbedding_planePoint : IsEmbedding planePoint :=
  (Function.LeftInverse.isEmbedding (f := fun w : EuclideanSpace ℝ (Fin 3) =>
      (!₂[w 0, w 1] : EuclideanPlane)) (fun v => by ext i; fin_cases i <;> simp [planePoint])
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : ManifoldOrientation (𝓡 3) M} {U V : Set M}
  {φ φ' : EuclideanSpace ℝ (Fin 3) → M}

namespace IsSideChart

theorem apply_mem_iff (h : IsSideChart o U V φ) (w : EuclideanSpace ℝ (Fin 3)) :
    φ w ∈ U ∩ V ↔ w 2 = 0 := by
  show w ∈ φ ⁻¹' U ∩ φ ⁻¹' V ↔ _
  rw [h.preimage_left, h.preimage_right, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq]
  exact ⟨fun hw => le_antisymm hw.1 hw.2, fun hw => ⟨hw.le, hw.ge⟩⟩

/-- The chart of the surface cut out by a side chart. -/
def planeChart (h : IsSideChart o U V φ) (v : EuclideanPlane) : ↥(U ∩ V) :=
  ⟨φ (planePoint v), (h.apply_mem_iff _).2 (planePoint_two v)⟩

theorem coe_planeChart (h : IsSideChart o U V φ) (v : EuclideanPlane) :
    (h.planeChart v : M) = φ (planePoint v) := rfl

/-- It is an open embedding. -/
theorem isOpenEmbedding_planeChart (h : IsSideChart o U V φ) :
    IsOpenEmbedding h.planeChart := by
  refine ⟨IsEmbedding.of_comp ?_ continuous_subtype_val
    (h.isOpenEmbedding.isEmbedding.comp isEmbedding_planePoint), ?_⟩
  · exact (h.isOpenEmbedding.continuous.comp isEmbedding_planePoint.continuous).subtype_mk _
  · convert h.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val using 1
    ext ⟨m, hm⟩
    refine ⟨fun ⟨v, hv⟩ => ⟨planePoint v, congrArg Subtype.val hv⟩, fun ⟨w, hw⟩ => ?_⟩
    have hw2 : w 2 = 0 := (h.apply_mem_iff w).1 (hw ▸ hm)
    exact ⟨!₂[w 0, w 1], Subtype.ext (by rw [coe_planeChart, planePoint_proj w hw2]; exact hw)⟩

/-- The change of two side charts preserves the orientation of the plane. -/
theorem isOrientationPreservingAt_change (h : IsSideChart o U V φ) (h' : IsSideChart o U V φ')
    {v v' : EuclideanPlane} (e : h.planeChart v = h'.planeChart v') :
    IsOrientationPreservingAt
      ((h.isOpenEmbedding_planeChart.toOpenPartialHomeomorph _).trans
        (h'.isOpenEmbedding_planeChart.toOpenPartialHomeomorph _).symm) v := by
  set k := (h.isOpenEmbedding_planeChart.toOpenPartialHomeomorph _).trans
    (h'.isOpenEmbedding_planeChart.toOpenPartialHomeomorph _).symm
  set Φ := h.isOpenEmbedding.toOpenPartialHomeomorph φ
  set Φ' := h'.isOpenEmbedding.toOpenPartialHomeomorph φ'
  set ψ := Φ.trans Φ'.symm
  set x := planePoint v with hx
  have hvv : φ x = φ' (planePoint v') := congrArg Subtype.val e
  have hxs : x ∈ ψ.source := ⟨mem_univ _, by
    show φ x ∈ Φ'.target
    simp [Φ', hvv]⟩
  have hvs : v ∈ k.source := ⟨mem_univ _, by simp [e]⟩
  have hinv : ∀ w, Φ'.symm (φ' w) = w := fun w => Φ'.left_inv (mem_univ w)
  have hψ : ∀ w ∈ ψ.source, φ' (ψ w) = φ w := fun w hw => Φ'.right_inv hw.2
  -- the change in space preserves orientation
  have hid : IsTopologicallyOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    ⟨continuous_id, fun w _ => ⟨ContinuousLinearEquiv.refl ℝ _,
      (preservesOrientation_self_iff_det_pos _ _).2
        (zero_lt_one.trans_eq LinearMap.det_id.symm),
      isOrientationPreservingAt_iff.2 (HasLocalClass.congr (f := id) (hasLocalClass_id _)
        (Eventually.of_forall fun u => by simp [chartAt_self_eq]))⟩⟩
  have hΦ' : IsTopologicallyOrientationPreservingAt o (standardOrientation 3) Φ'.symm (φ x) :=
    hvv ▸ h'.orientation.at_of_comp h'.isOpenEmbedding hid Function.injective_id hinv
      BoundarylessManifold.isInteriorPoint
  have htop : IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (standardOrientation 3) ψ x := by
    refine (isTopologicallyOrientationPreservingAt_comp_iff (f := φ) (g := Φ'.symm)
      ψ.open_source hxs h.isOpenEmbedding.continuous.continuousOn h.isOpenEmbedding.injective.injOn
      Φ'.open_target ?_ Φ'.symm.continuousOn Φ'.symm.injOn (h.orientation.at x)).2 hΦ'
    exact hxs.2
  have hop : IsOrientationPreservingAt ψ x := by
    obtain ⟨L, hL, hd⟩ := htop
    have hdet := (preservesOrientation_self_iff_det_pos _ _).1 hL
    have hd' : IsOrientationPreservingAt (fun w => L.symm (ψ w)) x :=
      isOrientationPreservingAt_iff.2 (HasLocalClass.congr
        (f := fun w => L.symm (extChartAt (𝓡 3) (ψ x) (ψ ((extChartAt (𝓡 3) x).symm w))))
        (by simpa [chartAt_self_eq] using isOrientationPreservingAt_iff.1 hd)
        (Eventually.of_forall fun w => by simp [chartAt_self_eq]))
    have := IsOrientationPreservingAt.comp (g := L) (f := fun w => L.symm (ψ w))
      ((isOrientationPreservingAt_linear_iff L _).2 hdet) hd'
      (L.symm.continuous.continuousAt.comp (ψ.continuousAt hxs))
      (Eventually.of_forall fun _ => L.continuous.continuousAt)
      (eventually_mem_nhdsWithin.mono fun y hy e => hy (L.injective e))
    refine isOrientationPreservingAt_iff.2 (HasLocalClass.congr
      (isOrientationPreservingAt_iff.1 this)
      (Eventually.of_forall fun w => by simp))
  -- it keeps the sides
  have hside : ∀ w ∈ ψ.source, (ψ w 2 ≤ 0 ↔ w 2 ≤ 0) ∧ (0 ≤ ψ w 2 ↔ 0 ≤ w 2) := fun w hw => by
    have a := Set.ext_iff.1 h'.preimage_left (ψ w)
    have b := Set.ext_iff.1 h.preimage_left w
    have c := Set.ext_iff.1 h'.preimage_right (ψ w)
    have d := Set.ext_iff.1 h.preimage_right w
    simp only [mem_preimage, hψ w hw, mem_ofPred_eq] at a b c d
    exact ⟨a.symm.trans b, c.symm.trans d⟩
  have hplane : ∀ u ∈ k.source, ψ (planePoint u) = planePoint (k u) := fun u hu => by
    have e' : h'.planeChart (k u) = h.planeChart u :=
      (h'.isOpenEmbedding_planeChart.toOpenPartialHomeomorph _).right_inv hu.2
    show Φ'.symm (φ (planePoint u)) = _
    rw [show φ (planePoint u) = φ' (planePoint (k u)) from (congrArg Subtype.val e').symm, hinv]
  refine (isOrientationPreservingAt_prod_height_iff hvs).1 ?_
  rw [show (!₂[v 0, v 1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) = x from rfl]
  have hproj : Continuous fun w : EuclideanSpace ℝ (Fin 3) => (!₂[w 0, w 1] : EuclideanPlane) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have hxv : (!₂[x 0, x 1] : EuclideanPlane) = v := by
    ext i
    fin_cases i <;> simp [hx, planePoint]
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
    (ψ.open_source.mem_nhds hxs)
    (hproj.continuousAt.preimage_mem_nhds (k.open_source.mem_nhds (hxv.symm ▸ hvs))))
  filter_upwards [isOrientationPreservingAt_iff.1 hop, Ioc_mem_nhdsGT hR] with r ⟨F, hF, hFh⟩ hr
  let z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun u => r * u.1 2
  let q : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := fun t u =>
    x + r • !₂[u.1 0, u.1 1, t * u.1 2]
  have hq : ∀ (t : I) u, q t u ∈ ψ.source ∧ (!₂[q t u 0, q t u 1] : EuclideanPlane) ∈ k.source :=
    fun t u => by
      refine hsub ?_
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr.1]
      refine (mul_le_of_le_one_right hr.1.le ?_).trans hr.2
      have hu := EuclideanSpace.norm_sq_eq u.1
      rw [mem_sphere_zero_iff_norm.1 u.2, Fin.sum_univ_three] at hu
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at hu
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      simp
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) t.2.1 t.2.2)
        (sq_nonneg (u.1 2))]
  have hψx : ψ x 2 = 0 := by rw [hplane v hvs, planePoint_two]
  have hx2 : x 2 = 0 := planePoint_two v
  let H : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := fun t u =>
    !₂[ψ (q t u) 0 - ψ x 0, ψ (q t u) 1 - ψ x 1, (1 - t) * z u + t * ψ (q 1 u) 2]
  have hne : ∀ (t : I) u, H t u ≠ 0 := fun t u h0 => by
    have h' := fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) h0
    have h0' : ψ (q t u) 0 = ψ x 0 := sub_eq_zero.1 (by simpa [H] using h' 0)
    have h1' : ψ (q t u) 1 = ψ x 1 := sub_eq_zero.1 (by simpa [H] using h' 1)
    have h2' : (1 - (t : ℝ)) * z u + t * ψ (q 1 u) 2 = 0 := by simpa [H] using h' 2
    obtain ⟨s1, s2⟩ := hside _ (hq 1 u).1
    have hq1 : q ((1 : I) : ℝ) u 2 = z u := by simp [q, z, hx2]
    rw [hq1, Icc.coe_one] at s1 s2
    have hz : z u = 0 := by
      rcases lt_trichotomy (z u) 0 with hz | hz | hz
      · have : ψ (q 1 u) 2 < 0 := lt_of_not_ge fun h => hz.not_ge (s2.1 h)
        rcases t.2.2.lt_or_eq with ht | ht <;> nlinarith [t.2.1]
      · exact hz
      · have : 0 < ψ (q 1 u) 2 := lt_of_not_ge fun h => hz.not_ge (s1.1 h)
        rcases t.2.2.lt_or_eq with ht | ht <;> nlinarith [t.2.1]
    have hu2 : u.1 2 = 0 := by simpa [z, hr.1.ne'] using hz
    have hflat : q t u 2 = 0 := by simp [q, hu2, hx2]
    have ht2 : ψ (q t u) 2 = ψ x 2 := by
      obtain ⟨t1, t2⟩ := hside _ (hq t u).1
      rw [hψx]
      exact le_antisymm (t1.2 hflat.le) (t2.2 hflat.ge)
    have hqx : q t u = x := ψ.injOn (hq t u).1 hxs
      (PiLp.ext fun i => by fin_cases i <;> assumption)
    refine ne_of_mem_sphere u.2 one_ne_zero ?_
    have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w 0, w 1)) hqx
    simp only [q, Prod.mk.injEq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h3
    ext i
    fin_cases i
    · simpa [hr.1.ne'] using h3.1
    · simpa [hr.1.ne'] using h3.2
    · simpa using hu2
  have hc : Continuous fun a : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => H a.1 a.2 := by
    have hp : ∀ i, Continuous fun w : EuclideanSpace ℝ (Fin 3) => w i := fun i =>
      PiLp.continuous_apply 2 _ i
    have hqc : ∀ (T : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ), Continuous T →
        Continuous fun a => q (T a) a.2 := fun T hT => by
      refine continuous_const.add (Continuous.const_smul ?_ r)
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      have hu := fun j => (hp j).comp (continuous_subtype_val.comp (continuous_snd
        (X := I) (Y := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
      fin_cases i
      · exact hu 0
      · exact hu 1
      · exact hT.mul (hu 2)
    have ht : Continuous fun a : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (a.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hψt := ψ.continuousOn.comp_continuous (hqc _ ht) fun a => (hq a.1 a.2).1
    have hψ1 := ψ.continuousOn.comp_continuous (hqc _ continuous_const) fun a => (hq 1 a.2).1
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((hp 0).comp hψt).sub continuous_const
    · exact ((hp 1).comp hψt).sub continuous_const
    · exact ((continuous_const.sub ht).mul (continuous_const.mul ((hp 2).comp
        (continuous_subtype_val.comp continuous_snd)))).add (ht.mul ((hp 2).comp hψ1))
  let K : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, {w : EuclideanSpace ℝ (Fin 3) // w ≠ 0}) :=
    ⟨fun u => ⟨H (0 : I) u, hne 0 u⟩,
      Continuous.subtype_mk (hc.comp (Continuous.prodMk_right (0 : I))) _⟩
  have hq1' : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, q 1 u = x + r • u.1 := fun u => by
    ext i
    fin_cases i <;> simp [q]
  refine ⟨K, fun u => ?_, (homotopic_of_family H hc hne (fun u => rfl) fun u => ?_).trans hFh⟩
  · have hq0 : q 0 u = planePoint !₂[q 0 u 0, q 0 u 1] :=
      (planePoint_proj _ (by simp [q, hx2])).symm
    have hm : (!₂[q 0 u 0, q 0 u 1] : EuclideanPlane) ∈ k.source := by simpa using (hq 0 u).2
    have e0 : ψ (q 0 u) = planePoint (k !₂[q 0 u 0, q 0 u 1]) :=
      (congrArg ψ hq0).trans (hplane _ hm)
    show H (0 : I) u = _
    have ev : ψ x = planePoint (k v) := hplane v hvs
    simp only [H, Icc.coe_zero, e0, ev]
    ext i
    fin_cases i <;> simp [q, z, planePoint, hxv, hx2]
  · rw [hF u]
    ext i
    fin_cases i <;> simp [H, hq1', hψx]

end IsSideChart

end Canon.CassonHeegaard
