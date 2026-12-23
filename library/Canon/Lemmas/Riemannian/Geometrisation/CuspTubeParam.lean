/-
Parametrisations of a filled manifold by tubes that replace cusps along slopes of any length.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CuspTube

/-!
# Parametrisations of a filled manifold by tubes

For filling data `D` and a tube `T i` (`Hyperbolic.CuspTube`) in place of each cusp, the model
`D.Model` is covered by `D.paramThick`, by the tubes in polar coordinates
(`FillingData.tubeParam`) and by the neighbourhoods of the core circles in horospherical
coordinates (`FillingData.tubeCoreParam`).  This file shows that these are local homeomorphisms
that cover the model and finds their fibres.
-/

open Metric Set Topology Riemannian Hyperbolic

noncomputable section

namespace Hyperbolic.CompleteStructure.FillingData

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
variable {ι : Type} (D : S.FillingData ι) (T : ∀ i, CuspTube (D.chart i))

/-- The parametrisation of the `i`-th tube by `(r, x, y)`: the chart around the seam in the
coordinate across the seam and the angles. -/
def tubeParam (i : ι) (z : E3) : D.Model :=
  D.seamChart (PinchedFilling.seamCoord (T i).seam (z 0), (i, (T i).angles z))

/-- The domain of the parametrisation of a tube. -/
def tubeDom (i : ι) : Set E3 :=
  {z | 0 < z 0 ∧ z 0 < (T i).seam + Real.log 2}

/-- The parametrisation of a neighbourhood of the core circle of the `i`-th tube. -/
def tubeCoreParam (i : ι) (y : E3) : D.Model :=
  GluedSpace.inr D.seamCore seamTorus (i, Tube.core (T i).seam (D.chart i).scale
    (D.chart i).shear ((T i).stretch * (D.chart i).width)
    (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)))

/-- The domain of the parametrisation of a tube is open. -/
theorem isOpen_tubeDom (i : ι) : IsOpen (D.tubeDom T i) :=
  (isOpen_lt continuous_const (coord 0).continuous).inter
    (isOpen_lt (coord 0).continuous continuous_const)

/-- Inside the seam the parametrisation of a tube is the polar parametrisation of the solid
torus. -/
theorem tubeParam_of_le {i : ι} {z : E3} (h0 : 0 < z 0) (h : z 0 ≤ (T i).seam) :
    D.tubeParam T i z = GluedSpace.inr D.seamCore seamTorus (i, Tube.polar (T i).seam
      (D.chart i).scale (D.chart i).shear ((T i).stretch * (D.chart i).width) z) := by
  have hR := (T i).seam_pos
  have hs := PinchedFilling.seamCoord_nonneg h0 h
  rw [tubeParam, D.seamChart_of_nonneg hs, (T i).angles_eq]
  congr 1
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  show ((Real.exp (-((PinchedFilling.seamCoord (T i).seam (z 0)).toNNReal : ℝ)) : ℝ) : ℂ) * _ =
    ((Set.projIcc (0 : ℝ) 1 zero_le_one (z 0 / (T i).seam) : ℝ) : ℂ) * _
  rw [Real.coe_toNNReal _ hs, PinchedFilling.seamCoord_of_le h0 h, Real.exp_neg,
    Real.exp_log (div_pos hR h0), inv_div,
    Set.projIcc_of_mem zero_le_one ⟨(div_pos h0 hR).le, (div_le_one hR).2 h⟩]

/-- The projection of a point of a tube outside the seam is a point of the cusp. -/
theorem proj_tube_cuspPoint {i : ι} {z : E3} (h : z 0 ≤ (T i).seam + Real.log 2) :
    S.proj ((T i).cuspPoint z) = (D.chart i).E (((T i).angles z).1, ((T i).angles z).2,
      ⟨Real.exp ((T i).seam + Real.log 2 - z 0), mem_Ici.2 (Real.one_le_exp (sub_nonneg.2 h))⟩) :=
  (D.chart i).proj_cuspAffine_eq_apply _ (y := scaleLast (T i).stretch⁻¹ z) h

/-- The points of a tube outside the seam lie in the core at height `2`. -/
theorem proj_tube_cuspPoint_mem_core {i : ι} {z : E3} (h : (T i).seam ≤ z 0)
    (h' : z 0 ≤ (T i).seam + Real.log 2) : S.proj ((T i).cuspPoint z) ∈ D.core 2 := by
  rw [D.proj_tube_cuspPoint T h']
  refine D.apply_mem_core_iff.2 ?_
  show Real.exp _ ≤ 2
  exact (Real.exp_le_exp.2 (by linarith)).trans_eq (Real.exp_log two_pos)

/-- Outside the seam the parametrisation of a tube is that of the cusp. -/
theorem tubeParam_eq_inl {i : ι} {z : E3} (h : (T i).seam ≤ z 0)
    (h' : z 0 < (T i).seam + Real.log 2) :
    D.tubeParam T i z = GluedSpace.inl D.seamCore seamTorus
      ⟨S.proj ((T i).cuspPoint z), D.proj_tube_cuspPoint_mem_core T h h'.le⟩ := by
  have hR := (T i).seam_pos
  have hs := PinchedFilling.seamCoord_nonpos hR h h'
  rw [tubeParam, D.seamChart_of_nonpos hs]
  congr 1
  refine Subtype.ext ((?_ : (D.chart i).E (_, _, _) = (D.chart i).E (_, _, _)).trans
    (D.proj_tube_cuspPoint T h'.le).symm)
  congr 3
  refine Subtype.ext ?_
  show 1 + Real.exp (-((-PinchedFilling.seamCoord (T i).seam (z 0)).toNNReal : ℝ)) = Real.exp _
  have h2 : Real.exp (-Real.log 2) < Real.exp ((T i).seam - z 0) :=
    Real.exp_lt_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log two_pos] at h2
  rw [Real.coe_toNNReal _ (neg_nonneg.2 hs), neg_neg, PinchedFilling.seamCoord_of_ge hR h,
    Real.exp_log (by linarith), add_sub_right_comm, Real.exp_add ((T i).seam - z 0),
    Real.exp_log two_pos]
  ring

/-- Strictly inside the seam the parametrisation of a tube takes no value in the core. -/
theorem tubeParam_ne_inl {i : ι} {z : E3} (h0 : 0 < z 0) (h : z 0 < (T i).seam) (x : D.core 2) :
    D.tubeParam T i z ≠ GluedSpace.inl D.seamCore seamTorus x := by
  intro he
  rw [D.tubeParam_of_le T h0 h.le] at he
  have h1 := (D.exists_of_inl_eq_inr he.symm).2
  rw [Tube.norm_polar_fst (T i).seam_pos ⟨h0.le, h.le⟩, div_eq_one_iff_eq (T i).seam_pos.ne'] at h1
  exact h.ne h1

/-- The parametrisation near a core circle takes no value in the core. -/
theorem tubeCoreParam_ne_inl {i : ι} {y : E3} (hy : y ∈ PinchedFilling.domCore (T i).core)
    (x : D.core 2) : D.tubeCoreParam T i y ≠ GluedSpace.inl D.seamCore seamTorus x := by
  intro he
  have hy' : ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1‖ < (T i).seam :=
    lt_of_lt_of_le hy (T i).core_le_seam
  have h1 := (D.exists_of_inl_eq_inr he.symm).2
  rw [Tube.norm_core_fst (T i).seam_pos hy'.le, div_eq_one_iff_eq (T i).seam_pos.ne'] at h1
  exact hy'.ne h1

/-- A point of the thick part and a point of a tube with the same image: the second lies outside
the seam and they have the same projection. -/
theorem proj_eq_of_paramThick_eq_tubeParam {i : ι} {y z : E3} (hy : y ∈ D.domThick)
    (hz : z ∈ D.tubeDom T i) (h : D.paramThick y = D.tubeParam T i z) :
    (T i).seam < z 0 ∧
      S.proj (UpperHalfSpace.horo.symm y) = S.proj ((T i).cuspPoint z) := by
  have hmem := D.thick_subset_core hy
  have hge : (T i).seam ≤ z 0 := by
    by_contra hlt
    exact D.tubeParam_ne_inl T hz.1 (not_le.1 hlt) _ (h.symm.trans (D.paramThick_of_mem hmem))
  rw [D.paramThick_of_mem hmem, D.tubeParam_eq_inl T hge hz.2] at h
  have hproj : S.proj (UpperHalfSpace.horo.symm y) = S.proj ((T i).cuspPoint z) :=
    congrArg Subtype.val (GluedSpace.inl_injective D.seamCore_injective seamTorus_injective h)
  refine ⟨lt_of_not_ge fun hle => hy i ?_, hproj⟩
  rw [hproj, D.proj_tube_cuspPoint T hz.2.le]
  refine ⟨_, ?_, rfl⟩
  show (2 : ℝ) ≤ Real.exp _
  exact (Real.exp_log two_pos).symm.le.trans (Real.exp_le_exp.2 (by linarith))

variable [TopologicalSpace ι] [DiscreteTopology ι]

/-- Two points of tubes with the same image differ by a period of the tube. -/
theorem eq_of_tubeParam_eq {i j : ι} {z z' : E3} (hz : z ∈ D.tubeDom T i)
    (hz' : z' ∈ D.tubeDom T j) (h : D.tubeParam T i z = D.tubeParam T j z') :
    i = j ∧ z' 0 = z 0 ∧ ∃ m n : ℤ,
      z' 1 = z 1 + m * ‖(D.chart i).w‖ + n * (D.chart i).shear ∧
        z' 2 = z 2 + n * ((T i).stretch * (D.chart i).width) := by
  have h' := D.isOpenEmbedding_seamChart.injective h
  rw [Prod.mk.injEq, Prod.mk.injEq] at h'
  obtain ⟨hs, rfl, ha⟩ := h'
  have hR := (T i).seam_pos
  have h0 : z' 0 = z 0 := by
    rw [← PinchedFilling.seamRadius_seamCoord hR hz'.1 hz'.2, ← hs,
      PinchedFilling.seamRadius_seamCoord hR hz.1 hz.2]
  obtain ⟨m, n, h1, h2⟩ := (D.chart i).exists_int_of_angles_eq
    (y := scaleLast (T i).stretch⁻¹ z) (y' := scaleLast (T i).stretch⁻¹ z')
    (by simpa [scaleLast_apply] using h0) ha
  refine ⟨rfl, h0, m, n, by simpa [scaleLast_apply] using h1, ?_⟩
  have h2' : (T i).stretch⁻¹ * z' 2 = (T i).stretch⁻¹ * z 2 + n * (D.chart i).width := by
    simpa [scaleLast_apply] using h2
  have hs := (T i).stretch_pos.ne'
  field_simp at h2'
  linarith

omit [TopologicalSpace ι] [DiscreteTopology ι] in
/-- The parametrisation of a tube is invariant under its periods. -/
theorem tubeParam_add (i : ι) (m n : ℤ) (z : E3) :
    D.tubeParam T i (z + !₂[0, m * ‖(D.chart i).w‖ + n * (D.chart i).shear,
      n * ((T i).stretch * (D.chart i).width)]) = D.tubeParam T i z := by
  have hs := (T i).stretch_pos.ne'
  have e : scaleLast (T i).stretch⁻¹ !₂[0, m * ‖(D.chart i).w‖ + n * (D.chart i).shear,
      n * ((T i).stretch * (D.chart i).width)] =
      !₂[0, m * ‖(D.chart i).w‖ + n * (D.chart i).shear, n * (D.chart i).width] := by
    rw [scaleLast_apply]
    ext k
    fin_cases k <;> simp
    field_simp
  have h0 : (z + !₂[0, m * ‖(D.chart i).w‖ + n * (D.chart i).shear,
      n * ((T i).stretch * (D.chart i).width)]) 0 = z 0 := by simp
  rw [tubeParam, tubeParam, h0, CuspTube.angles, CuspTube.angles, map_add, e,
    (D.chart i).angles_add]

omit [TopologicalSpace ι] [DiscreteTopology ι] in
/-- A point of a tube and a point near a core circle with the same image: the first lies in the
hyperbolic part and they have the same image in the solid torus. -/
theorem polar_eq_core_of_tubeParam_eq {i j : ι} {z y : E3} (hz : z ∈ D.tubeDom T i)
    (hy : y ∈ PinchedFilling.domCore (T j).core) (h : D.tubeParam T i z = D.tubeCoreParam T j y) :
    i = j ∧ z 0 < (T i).core ∧
      Tube.polar (T i).seam (D.chart i).scale (D.chart i).shear
          ((T i).stretch * (D.chart i).width) z =
        Tube.core (T i).seam (D.chart i).scale (D.chart i).shear
          ((T i).stretch * (D.chart i).width)
          (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)) := by
  have h1 : z 0 < (T i).seam := by
    by_contra hge
    rw [D.tubeParam_eq_inl T (not_lt.1 hge) hz.2] at h
    exact D.tubeCoreParam_ne_inl T hy _ h.symm
  rw [D.tubeParam_of_le T hz.1 h1.le, tubeCoreParam] at h
  have h' := GluedSpace.inr_injective D.seamCore_injective seamTorus_injective h
  rw [Prod.mk.injEq] at h'
  obtain ⟨rfl, h'⟩ := h'
  refine ⟨rfl, ?_, h'⟩
  have hn := congrArg (fun q : closedBall (0 : ℂ) 1 × Circle => ‖(q.1 : ℂ)‖) h'
  rw [Tube.norm_polar_fst (T i).seam_pos ⟨hz.1.le, h1.le⟩,
    Tube.norm_core_fst (T i).seam_pos (lt_of_lt_of_le hy (T i).core_le_seam).le,
    div_left_inj' (T i).seam_pos.ne'] at hn
  rw [hn]
  exact hy

/-- The parametrisation of a tube is a local homeomorphism on its domain. -/
theorem isLocalHomeomorphOn_tubeParam (i : ι) :
    IsLocalHomeomorphOn (D.tubeParam T i) (D.tubeDom T i) := by
  have hR := (T i).seam_pos
  have h1 : IsLocalHomeomorphOn
      (fun p : ℝ × (ℝ × ℝ) => (PinchedFilling.seamCoord (T i).seam p.1, p.2))
      (Ioo 0 ((T i).seam + Real.log 2) ×ˢ univ) :=
    fun _ hp => ⟨(PinchedFilling.seamPartialHomeomorph hR).prod
      (OpenPartialHomeomorph.refl (ℝ × ℝ)), hp, rfl⟩
  have h2 : IsLocalHomeomorph fun p : ℝ × (ℝ × ℝ) =>
      (p.1, ((i, (Circle.exp p.2.1, Circle.exp p.2.2)) : ι × (Circle × Circle))) :=
    PinchedFilling.isLocalHomeomorph_prodMap (Homeomorph.refl ℝ).isLocalHomeomorph
      ((PinchedFilling.isOpenEmbedding_prodMk i).isLocalHomeomorph.comp
        (PinchedFilling.isLocalHomeomorph_prodMap isLocalHomeomorph_circleExp
          isLocalHomeomorph_circleExp))
  have h3 := (PinchedFilling.tubeCoordHomeomorph (D.chart i).shear (D.chart i).scale_pos.ne'
    (T i).stretch_mul_width_ne_zero).isLocalHomeomorph.isLocalHomeomorphOn (s := D.tubeDom T i)
  have h4 := (h2.isLocalHomeomorphOn (s := univ)).comp
    (h1.comp h3 fun y hy => ⟨hy, mem_univ _⟩) (mapsTo_univ _ _)
  refine PinchedFilling.isLocalHomeomorphOn_congr (D.isOpen_tubeDom T i)
    ((D.isOpenEmbedding_seamChart.isLocalHomeomorph.isLocalHomeomorphOn).comp h4
      (mapsTo_univ _ _)) fun z _ => ?_
  rw [tubeParam, (T i).angles_eq]
  rfl

/-- The parametrisation near a core circle is a local homeomorphism. -/
theorem isLocalHomeomorphOn_tubeCoreParam (i : ι) :
    IsLocalHomeomorphOn (D.tubeCoreParam T i) (PinchedFilling.domCore (T i).core) := by
  have hR := (T i).seam_pos
  have h1 : IsLocalHomeomorphOn
      (fun y : E3 => Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y))
      (PinchedFilling.domCore (T i).core) :=
    (UpperHalfSpace.horo.symm.trans Tube.fermiHomeomorph.symm).isLocalHomeomorph.isLocalHomeomorphOn
  have h2 := Tube.isLocalHomeomorphOn_core (τ := (D.chart i).shear) hR
    (D.chart i).scale_pos.ne' (T i).stretch_mul_width_ne_zero
  refine (D.isLocalHomeomorphOn_inr i).comp
    (h2.comp h1 fun y hy => lt_of_lt_of_le hy (T i).core_le_seam) fun y hy => ?_
  show ‖((Tube.core _ _ _ _ _).1 : ℂ)‖ < 1
  have hy' : ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1‖ < (T i).seam :=
    lt_of_lt_of_le hy (T i).core_le_seam
  rw [Tube.norm_core_fst hR hy'.le]
  exact (div_lt_one hR).2 hy'

omit [TopologicalSpace ι] [DiscreteTopology ι] in
/-- The thick part, the closed tubes and the core circles cover the model. -/
theorem exists_eq_paramThick_or_tubeParam_or_tubeCoreParam (x : D.Model) :
    (∃ y ∈ D.domThick, D.paramThick y = x) ∨
      (∃ i z, 0 < z 0 ∧ z 0 ≤ (T i).seam ∧ D.tubeParam T i z = x) ∨
      ∃ i y, (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1 = 0 ∧
        D.tubeCoreParam T i y = x := by
  have hang : ∀ i r (u : Circle × Circle), ∃ z : E3, z 0 = r ∧ (T i).angles z = u := by
    intro i r u
    obtain ⟨y, hy0, hy⟩ := D.exists_angles_eq i r u
    refine ⟨scaleLast (T i).stretch y, by simpa [scaleLast_apply] using hy0, ?_⟩
    rw [CuspTube.angles, scaleLast_inv_scaleLast (T i).stretch_pos.ne', hy]
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨⟨i, q⟩, rfl⟩
  · by_cases hp : (p : X) ∈ D.thick
    · obtain ⟨P, hP⟩ := S.proj_surj p
      have hP' : S.proj (UpperHalfSpace.horo.symm (UpperHalfSpace.horo P)) = p := by
        rw [Homeomorph.symm_apply_apply, hP]
      refine Or.inl ⟨UpperHalfSpace.horo P, ?_, ?_⟩
      · show S.proj _ ∈ D.thick
        rw [hP']
        exact hp
      · rw [D.paramThick_of_mem (hP'.symm ▸ p.2)]
        congr 1
        exact Subtype.ext hP'
    · obtain ⟨i, hi⟩ := not_forall.1 hp
      obtain ⟨q, hq, hqp⟩ := not_not.1 hi
      have hq2 : (q.2.2 : ℝ) = 2 := le_antisymm (D.apply_mem_core_iff.1 (hqp ▸ p.2)) hq
      obtain ⟨z, hz0, hz⟩ := hang i (T i).seam (q.1, q.2.1)
      refine Or.inr (Or.inl ⟨i, z, hz0 ▸ (T i).seam_pos, hz0.le, ?_⟩)
      rw [tubeParam, hz, hz0, PinchedFilling.seamCoord_of_le (T i).seam_pos le_rfl,
        div_self (T i).seam_pos.ne', Real.log_one, D.seamChart_zero]
      congr 1
      refine Subtype.ext ?_
      rw [← hqp]
      show (D.chart i).E (_, _, _) = (D.chart i).E q
      congr 1
      exact Prod.ext rfl (Prod.ext rfl (Subtype.ext hq2.symm))
  · by_cases hq : (q.1 : ℂ) = 0
    · obtain ⟨p, hp, hpq⟩ := Tube.exists_core_eq (τ := (D.chart i).shear) (T i).seam_pos
        (D.chart i).scale_pos (T i).stretch_mul_width_ne_zero q
      rw [hq, norm_zero, mul_zero, norm_eq_zero] at hp
      refine Or.inr (Or.inr ⟨i, UpperHalfSpace.horo (Tube.fermiHomeomorph p), ?_, ?_⟩)
      · rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, hp]
      · rw [tubeCoreParam, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, hpq]
    · have hmem : q.1 ∈ range PinchedFilling.discCollar := by
        rw [PinchedFilling.range_discCollar]
        exact hq
      obtain ⟨⟨s, u⟩, hsu⟩ := hmem
      have hs : (0 : ℝ) ≤ (s : ℝ) := s.2
      obtain ⟨z, hz0, hz⟩ := hang i (PinchedFilling.seamRadius (T i).seam s) (u, q.2)
      have hR := (T i).seam_pos
      refine Or.inr (Or.inl ⟨i, z, ?_, ?_, ?_⟩)
      · rw [hz0]
        exact (PinchedFilling.seamRadius_mem hR _).1
      · rw [hz0, PinchedFilling.seamRadius_of_nonneg hs]
        nlinarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hs)]
      · rw [tubeParam, hz, hz0, PinchedFilling.seamCoord_seamRadius hR,
          D.seamChart_of_nonneg hs]
        congr 1
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        show PinchedFilling.discCollar ((s : ℝ).toNNReal, u) = q.1
        rw [Real.toNNReal_coe, hsu]

end Hyperbolic.CompleteStructure.FillingData
