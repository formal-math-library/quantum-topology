/-
The plane with a point and two rays.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone
import Canon.Lemmas.OrientedStratified.FrontierFinite
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The plane with a point and two rays

* `PlanePiece.strat c a b`: the complex plane with the origin of sign `c`, the two real rays with
  the real part as coordinate of signs `a` and `b`, and the two half planes oriented by the plane.
* `PlanePiece.isOrientedIsoAt_inv`: the inversion is an isomorphism off the origin onto the plane
  whose rays have the opposite signs.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped ContDiff Manifold

noncomputable section

namespace MaximalAtlas

theorem isIsoAt_of_chart {H X Y : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace Y] {G : StructureGroupoid H} [ClosedUnderRestriction G]
    {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {e : OpenPartialHomeomorph X H}
    {e' : OpenPartialHomeomorph Y H} (he : e ∈ a.charts) (he' : e' ∈ b.charts)
    (ι : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) (hxι : x ∈ ι.source)
    (hx' : ι x ∈ e'.source) (hτ : e.symm ≫ₕ (ι ≫ₕ e') ∈ G) : IsIsoAt a b ι x := by
  refine ⟨e ≫ₕ (e.symm ≫ₕ (ι ≫ₕ e')), a.trans_mem he hτ, e', he',
    ⟨hx, e.map_source hx, ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · show e.symm (e x) ∈ (ι ≫ₕ e').source
    rw [e.left_inv hx]
    exact ⟨hxι, hx'⟩
  · obtain ⟨hy1, -, hy2⟩ := hy
    have hy2 : e.symm (e y) ∈ (ι ≫ₕ e').source := hy2
    rw [e.left_inv hy1] at hy2
    exact hy2.2
  · show e' (ι y) = e' (ι (e.symm (e y)))
    rw [e.left_inv hy.1]

end MaximalAtlas

namespace OrientedStratified

theorem mem_singleChartAtlas {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
    {G : StructureGroupoid H} [ClosedUnderRestriction G] (e : OpenPartialHomeomorph X H)
    (he : ∀ x, x ∈ e.source) : e ∈ (singleChartAtlas (G := G) e he).charts :=
  MaximalAtlas.subset_generate _ _ (show e ∈ ({e} : Set (OpenPartialHomeomorph X H)) from rfl)

namespace PlanePiece

/-- The filtration: the origin, the real line, the plane. -/
def skeleton : ℕ → Set ℂ
  | 0 => {0}
  | 1 => {z | z.im = 0}
  | _ + 2 => univ

theorem mem_zero_iff {z : ℂ} : z ∈ stratumOf skeleton 0 ↔ z = 0 :=
  ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩

theorem mem_one_iff {z : ℂ} : z ∈ stratumOf skeleton 1 ↔ z.im = 0 ∧ z.re ≠ 0 := by
  refine ⟨fun h => ⟨h.1, fun h0 => h.2 0 one_pos (Complex.ext h0 h.1)⟩, fun h => ⟨h.1, ?_⟩⟩
  intro i hi
  rw [Nat.lt_one_iff.1 hi]
  exact fun h0 => h.2 (by rw [show z = 0 from h0]; rfl)

theorem mem_two_iff {z : ℂ} : z ∈ stratumOf skeleton 2 ↔ z.im ≠ 0 := by
  refine ⟨fun h => h.2 1 one_lt_two, fun h => ⟨trivial, fun i hi => ?_⟩⟩
  rcases i with _ | _ | i
  · exact fun h0 => h (by rw [show z = 0 from h0]; rfl)
  · exact h
  · omega

theorem not_mem_three {z : ℂ} {j : ℕ} : z ∉ stratumOf skeleton (j + 3) := fun h =>
  h.2 2 (by omega) trivial

instance : Subsingleton (stratumOf skeleton 0) :=
  ⟨fun x y => Subtype.ext ((mem_zero_iff.1 x.2).trans (mem_zero_iff.1 y.2).symm)⟩

theorem zero_mem : (0 : ℂ) ∈ stratumOf skeleton 0 := mem_zero_iff.2 rfl

/-- The plane as coordinates. -/
def toFin : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
  Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

theorem toFin_apply (z : ℂ) : toFin z = ![z.re, z.im] := rfl

/-- The chart of the plane. -/
def planeChart : OpenPartialHomeomorph ℂ (SignedModel (fullSpace 2)) where
  toFun z := (1, ⟨toFin z, trivial⟩)
  invFun p := toFin.symm p.2.1
  source := univ
  target := {p | p.1 = 1}
  map_source' _ _ := rfl
  map_target' _ _ := trivial
  left_inv' z _ := toFin.symm_apply_apply z
  right_inv' p hp := Prod.ext hp.symm (Subtype.ext (toFin.apply_symm_apply p.2.1))
  open_source := isOpen_univ
  open_target := (isOpen_discrete {(1 : ℤˣ)}).preimage continuous_fst
  continuousOn_toFun := (continuous_const.prodMk
    (toFin.continuous.subtype_mk _)).continuousOn
  continuousOn_invFun := (toFin.symm.continuous.comp
    (continuous_subtype_val.comp continuous_snd)).continuousOn

/-- The chart of the two half planes. -/
def regionChart :
    OpenPartialHomeomorph (stratumOf skeleton 2) (SignedModel (fullSpace 2)) where
  toFun z := (1, ⟨toFin z, trivial⟩)
  invFun p := if h : (toFin.symm p.2.1).im ≠ 0 then ⟨toFin.symm p.2.1, mem_two_iff.2 h⟩
    else ⟨Complex.I, mem_two_iff.2 (by simp)⟩
  source := univ
  target := {p | p.1 = 1 ∧ (toFin.symm p.2.1).im ≠ 0}
  map_source' z _ := ⟨rfl, by simpa using mem_two_iff.1 z.2⟩
  map_target' _ _ := trivial
  left_inv' z _ := by simp [mem_two_iff.1 z.2]
  right_inv' p hp := Prod.ext hp.1.symm (Subtype.ext (by simp [hp.2]))
  open_source := isOpen_univ
  open_target := ((isOpen_discrete {(1 : ℤˣ)}).preimage continuous_fst).inter
    (isOpen_ne_fun (Complex.continuous_im.comp (toFin.symm.continuous.comp
      (continuous_subtype_val.comp continuous_snd))) continuous_const)
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ((toFin.symm.continuous.comp
      (continuous_subtype_val.comp continuous_snd)).continuousOn).congr fun p hp => ?_
    simp [hp.2]

theorem continuous_coord : Continuous fun p : SignedModel (fullSpace 1) => p.2.1 0 :=
  (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)

/-- The chart of the two rays by the real part, with the signs `a` and `b`. -/
def rayChart (a b : ℤˣ) :
    OpenPartialHomeomorph (stratumOf skeleton 1) (SignedModel (fullSpace 1)) where
  toFun z := (if 0 < (z : ℂ).re then a else b, ⟨fun _ => (z : ℂ).re, trivial⟩)
  invFun p := if h : p.2.1 0 ≠ 0 then ⟨(p.2.1 0 : ℂ), mem_one_iff.2 ⟨by simp, by simpa using h⟩⟩
    else ⟨1, mem_one_iff.2 ⟨by simp, by simp⟩⟩
  source := univ
  target := {p | 0 < p.2.1 0 ∧ p.1 = a ∨ p.2.1 0 < 0 ∧ p.1 = b}
  map_source' z _ := by
    rcases lt_or_gt_of_ne (mem_one_iff.1 z.2).2 with h | h
    · exact Or.inr ⟨h, if_neg (not_lt.2 h.le)⟩
    · exact Or.inl ⟨h, if_pos h⟩
  map_target' _ _ := trivial
  left_inv' z _ := by
    simp only [(mem_one_iff.1 z.2).2, ne_eq, not_false_eq_true, ↓reduceDIte]
    exact Subtype.ext (Complex.ext (by simp) (by simp [(mem_one_iff.1 z.2).1]))
  right_inv' p hp := by
    have hne : p.2.1 0 ≠ 0 := hp.elim (fun h => h.1.ne') fun h => h.1.ne
    refine Prod.ext ?_ (Subtype.ext (funext fun i => ?_))
    · rcases hp with h | h
      · simp [hne, h.1, h.2]
      · simp [hne, h.1.le.not_gt, h.2]
    · rw [Subsingleton.elim i 0]
      simp [hne]
  open_source := isOpen_univ
  open_target := ((isOpen_lt continuous_const continuous_coord).inter
      ((isOpen_discrete {a}).preimage continuous_fst)).union
      ((isOpen_lt continuous_coord continuous_const).inter
        ((isOpen_discrete {b}).preimage continuous_fst))
  continuousOn_toFun := by
    refine (Continuous.prodMk ?_ (by fun_prop)).continuousOn
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_)
    have hc : Continuous fun w : stratumOf skeleton 1 => (w : ℂ).re := by fun_prop
    rcases lt_or_gt_of_ne (mem_one_iff.1 z.2).2 with h | h
    · filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with w hw
      simp [h.le.not_gt, (show (w : ℂ).re < 0 from hw).le.not_gt]
    · filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with w hw
      simp [h, show 0 < (w : ℂ).re from hw]
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ((Complex.continuous_ofReal.comp continuous_coord).continuousOn).congr fun p hp => ?_
    have hne : p.2.1 0 ≠ 0 := hp.elim (fun h => h.1.ne') fun h => h.1.ne
    simp [hne]

/-- The plane with a point of sign `c` and two rays of signs `a` and `b`. -/
def strat (c a b : ℤˣ) : Stratification fullSpace 2 ℂ where
  skeleton := skeleton
  monotone := monotone_nat_of_le_succ fun j => by
    rcases j with _ | j
    · exact fun z hz => by rw [show z = 0 from hz]; rfl
    · exact subset_univ _
  skeleton_top := rfl
  orientation := singleChartAtlas planeChart fun _ => trivial
  strataAtlas
    | 0 => singleChartAtlas (signChart c ⟨0, zero_mem⟩) fun _ => trivial
    | 1 => singleChartAtlas (rayChart a b) fun _ => trivial
    | 2 => singleChartAtlas regionChart fun _ => trivial
    | _ + 3 => MaximalAtlas.generate ∅ (fun x => absurd x.2 not_mem_three) fun _ h => absurd h id
  isModel := Or.inl rfl

theorem planeChart_mem (c a b : ℤˣ) : planeChart ∈ (strat c a b).orientation.charts :=
  mem_singleChartAtlas planeChart fun _ => trivial

theorem signChart_mem (c a b : ℤˣ) :
    signChart c (⟨0, zero_mem⟩ : stratumOf skeleton 0) ∈ ((strat c a b).strataAtlas 0).charts :=
  mem_singleChartAtlas (signChart c (⟨0, zero_mem⟩ : stratumOf skeleton 0)) fun _ => trivial

theorem rayChart_mem (c a b : ℤˣ) : rayChart a b ∈ ((strat c a b).strataAtlas 1).charts :=
  mem_singleChartAtlas (rayChart a b) fun _ => trivial

theorem regionChart_mem (c a b : ℤˣ) : regionChart ∈ ((strat c a b).strataAtlas 2).charts :=
  mem_singleChartAtlas regionChart fun _ => trivial

section Frontier

/-- The five strata. -/
theorem isFrontierFinite (c a b : ℤˣ) : (strat c a b).IsFrontierFinite univ := by
  let Rp : Set ℂ := {z | z.im = 0 ∧ 0 < z.re}
  let Rn : Set ℂ := {z | z.im = 0 ∧ z.re < 0}
  let Up : Set ℂ := {z | 0 < z.im}
  let Dn : Set ℂ := {z | z.im < 0}
  have hUp : IsPreconnected Up := (convex_halfSpace_im_gt 0).isPreconnected
  have hDn : IsPreconnected Dn := (convex_halfSpace_im_lt 0).isPreconnected
  have him : Convex ℝ {z : ℂ | z.im = 0} := by
    intro z hz w hw s t _ _ _
    simp [show z.im = 0 from hz, show w.im = 0 from hw]
  have hRp : IsPreconnected Rp := (him.inter (convex_halfSpace_re_gt 0)).isPreconnected
  have hRn : IsPreconnected Rn := (him.inter (convex_halfSpace_re_lt 0)).isPreconnected
  have split : ∀ {K : Set ℂ} {z : ℂ} (g : ℂ → ℝ), Continuous g → IsPreconnected K →
      z ∈ K → (∀ w ∈ K, g w ≠ 0) → 0 < g z → ∀ w ∈ K, 0 < g w := by
    intro K z g hg hK hz hne hgz w hw
    by_contra hcon
    obtain ⟨v, hv, hv0⟩ := hK.intermediate_value hw hz hg.continuousOn
      (show (0 : ℝ) ∈ Icc (g w) (g z) from ⟨not_lt.1 hcon, hgz.le⟩)
    exact hne v hv hv0
  have hcases : ∀ A ∈ (strat c a b).strataIn univ,
      A = {0} ∨ A = Rp ∨ A = Rn ∨ A = Up ∨ A = Dn := by
    rintro A ⟨j, x, hx, rfl⟩
    have hxA := mem_connectedComponentIn hx
    have hpre : IsPreconnected (connectedComponentIn ((strat c a b).stratum j ∩ univ) x) :=
      isPreconnected_connectedComponentIn
    match j, hx with
    | 0, hx =>
      refine Or.inl (Subset.antisymm
        (fun y hy => mem_zero_iff.1 (connectedComponentIn_subset _ _ hy).1) ?_)
      obtain rfl := mem_zero_iff.1 hx.1
      exact singleton_subset_iff.2 hxA
    | 1, hx =>
      have hmem : ∀ w ∈ connectedComponentIn ((strat c a b).stratum 1 ∩ univ) x,
          w.im = 0 ∧ w.re ≠ 0 := fun w hw => mem_one_iff.1 (connectedComponentIn_subset _ _ hw).1
      rcases lt_or_gt_of_ne (mem_one_iff.1 hx.1).2 with h | h
      · refine Or.inr (Or.inr (Or.inl (Subset.antisymm (fun w hw => ⟨(hmem w hw).1, ?_⟩)
          (hRn.subset_connectedComponentIn ⟨(mem_one_iff.1 hx.1).1, h⟩
            fun w hw => ⟨mem_one_iff.2 ⟨hw.1, hw.2.ne⟩, trivial⟩))))
        exact neg_pos.1 (split (fun v => -v.re) Complex.continuous_re.neg hpre hxA
          (fun v hv => neg_ne_zero.2 (hmem v hv).2) (neg_pos.2 h) w hw)
      · exact Or.inr (Or.inl (Subset.antisymm (fun w hw => ⟨(hmem w hw).1,
          split _ Complex.continuous_re hpre hxA (fun v hv => (hmem v hv).2) h w hw⟩)
          (hRp.subset_connectedComponentIn ⟨(mem_one_iff.1 hx.1).1, h⟩
            fun w hw => ⟨mem_one_iff.2 ⟨hw.1, hw.2.ne'⟩, trivial⟩)))
    | 2, hx =>
      have hmem : ∀ w ∈ connectedComponentIn ((strat c a b).stratum 2 ∩ univ) x,
          w.im ≠ 0 := fun w hw => mem_two_iff.1 (connectedComponentIn_subset _ _ hw).1
      rcases lt_or_gt_of_ne (mem_two_iff.1 hx.1) with h | h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Subset.antisymm (fun w hw => ?_)
          (hDn.subset_connectedComponentIn h
            fun w hw => ⟨mem_two_iff.2 (ne_of_lt hw), trivial⟩)))))
        exact neg_pos.1 (split (fun v => -v.im) Complex.continuous_im.neg hpre hxA
          (fun v hv => neg_ne_zero.2 (hmem v hv)) (neg_pos.2 h) w hw)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Subset.antisymm (fun w hw =>
          split _ Complex.continuous_im hpre hxA hmem h w hw)
          (hUp.subset_connectedComponentIn h
            fun w hw => ⟨mem_two_iff.2 (ne_of_gt hw), trivial⟩)))))
    | j + 3, hx => exact absurd hx.1 not_mem_three
  have hray : ∀ s : ℝ, s ≠ 0 → ∀ K : Set ℂ, (∀ t : ℝ, 0 < t → ((s * t : ℝ) : ℂ) ∈ K) →
      (0 : ℂ) ∈ closure K := fun s _ K hK =>
    mem_closure_of_tendsto (f := fun t : ℝ => ((s * t : ℝ) : ℂ)) (b := 𝓝[>] (0 : ℝ))
      (((by fun_prop : Continuous fun t : ℝ => ((s * t : ℝ) : ℂ)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t ht => hK t ht)
  have hcRp : closure Rp ⊆ {z | z.im = 0 ∧ 0 ≤ z.re} :=
    closure_minimal (fun z hz => ⟨hz.1, hz.2.le⟩)
      ((isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re))
  have hcRn : closure Rn ⊆ {z | z.im = 0 ∧ z.re ≤ 0} :=
    closure_minimal (fun z hz => ⟨hz.1, hz.2.le⟩)
      ((isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le Complex.continuous_re continuous_const))
  have h0Rp : (0 : ℂ) ∈ closure Rp := hray 1 one_ne_zero _ fun t ht => ⟨by simp, by simpa using ht⟩
  have h0Rn : (0 : ℂ) ∈ closure Rn :=
    hray (-1) (by norm_num) _ fun t ht => ⟨by simp, by simpa using ht⟩
  have hcUp : closure Up = {z | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have hcDn : closure Dn = {z | z.im ≤ 0} := Complex.closure_setOfPred_im_lt 0
  refine ⟨fun A hA B hB hAB => ?_, ?_⟩
  · obtain ⟨z, hz, hz'⟩ := hAB
    rcases hcases B hB with rfl | rfl | rfl | rfl | rfl
    · rw [closure_singleton, mem_singleton_iff] at hz'
      subst hz'
      rcases hcases A hA with rfl | rfl | rfl | rfl | rfl
      · exact subset_closure
      all_goals simp [Rp, Rn, Up, Dn] at hz
    · obtain ⟨hi, hr⟩ := hcRp hz'
      rcases hcases A hA with rfl | rfl | rfl | rfl | rfl
      · exact singleton_subset_iff.2 h0Rp
      · exact subset_closure
      · exact absurd hz.2 hr.not_gt
      · exact absurd (show (0 : ℝ) < z.im from hz) (by rw [show z.im = 0 from hi]; exact lt_irrefl 0)
      · exact absurd (show z.im < 0 from hz) (by rw [show z.im = 0 from hi]; exact lt_irrefl 0)
    · obtain ⟨hi, hr⟩ := hcRn hz'
      rcases hcases A hA with rfl | rfl | rfl | rfl | rfl
      · exact singleton_subset_iff.2 h0Rn
      · exact absurd hz.2 hr.not_gt
      · exact subset_closure
      · exact absurd (show (0 : ℝ) < z.im from hz) (by rw [show z.im = 0 from hi]; exact lt_irrefl 0)
      · exact absurd (show z.im < 0 from hz) (by rw [show z.im = 0 from hi]; exact lt_irrefl 0)
    · rw [hcUp] at hz' ⊢
      rcases hcases A hA with rfl | rfl | rfl | rfl | rfl
      · simp
      · exact fun w hw => hw.1.ge
      · exact fun w hw => hw.1.ge
      · exact fun w (hw : _ < _) => le_of_lt (α := ℝ) hw
      · exact absurd (show z.im < 0 from hz) (show (0 : ℝ) ≤ z.im from hz').not_gt
    · rw [hcDn] at hz' ⊢
      rcases hcases A hA with rfl | rfl | rfl | rfl | rfl
      · simp
      · exact fun w hw => hw.1.le
      · exact fun w hw => hw.1.le
      · exact absurd (show (0 : ℝ) < z.im from hz) (show z.im ≤ 0 from hz').not_gt
      · exact fun w (hw : _ < _) => le_of_lt (α := ℝ) hw
  · exact (((((finite_singleton Dn).insert Up).insert Rn).insert Rp).insert {0}).subset
      fun A hA => hcases A hA

end Frontier

section Inversion

/-- The inversion of the plane off the origin. -/
def invPartial : OpenPartialHomeomorph ℂ ℂ where
  toFun z := z⁻¹
  invFun z := z⁻¹
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' _ hz := inv_ne_zero hz
  map_target' _ hz := inv_ne_zero hz
  left_inv' z _ := inv_inv z
  right_inv' z _ := inv_inv z
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuousOn_inv₀
  continuousOn_invFun := continuousOn_inv₀

theorem inv_im_eq_zero_iff {z : ℂ} : z⁻¹.im = 0 ↔ z.im = 0 := by
  rcases eq_or_ne z 0 with rfl | h
  · simp
  · simp [Complex.inv_im, h]

theorem inv_re_pos_iff {z : ℂ} (h : z ≠ 0) : 0 < z⁻¹.re ↔ 0 < z.re := by
  rw [Complex.inv_re, div_pos_iff_of_pos_right (Complex.normSq_pos.2 h)]

/-- The inversion of the two rays. -/
def invRay : stratumOf skeleton 1 ≃ₜ stratumOf skeleton 1 where
  toFun z := ⟨(z : ℂ)⁻¹, mem_one_iff.2 ⟨inv_im_eq_zero_iff.2 (mem_one_iff.1 z.2).1, fun h => by
    have hz := mem_one_iff.1 z.2
    rw [Complex.inv_re, div_eq_zero_iff] at h
    exact h.elim hz.2 fun h0 => hz.2 (by rw [Complex.normSq_eq_zero.1 h0]; rfl)⟩⟩
  invFun z := ⟨(z : ℂ)⁻¹, mem_one_iff.2 ⟨inv_im_eq_zero_iff.2 (mem_one_iff.1 z.2).1, fun h => by
    have hz := mem_one_iff.1 z.2
    rw [Complex.inv_re, div_eq_zero_iff] at h
    exact h.elim hz.2 fun h0 => hz.2 (by rw [Complex.normSq_eq_zero.1 h0]; rfl)⟩⟩
  left_inv z := Subtype.ext (inv_inv _)
  right_inv z := Subtype.ext (inv_inv _)
  continuous_toFun := (continuous_subtype_val.inv₀ fun z h =>
    (mem_one_iff.1 z.2).2 (by rw [h]; rfl)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.inv₀ fun z h =>
    (mem_one_iff.1 z.2).2 (by rw [h]; rfl)).subtype_mk _

/-- The inversion of the two half planes. -/
def invRegion : stratumOf skeleton 2 ≃ₜ stratumOf skeleton 2 where
  toFun z := ⟨(z : ℂ)⁻¹, mem_two_iff.2 fun h => mem_two_iff.1 z.2 (inv_im_eq_zero_iff.1 h)⟩
  invFun z := ⟨(z : ℂ)⁻¹, mem_two_iff.2 fun h => mem_two_iff.1 z.2 (inv_im_eq_zero_iff.1 h)⟩
  left_inv z := Subtype.ext (inv_inv _)
  right_inv z := Subtype.ext (inv_inv _)
  continuous_toFun := (continuous_subtype_val.inv₀ fun z h =>
    mem_two_iff.1 z.2 (by rw [h]; rfl)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.inv₀ fun z h =>
    mem_two_iff.1 z.2 (by rw [h]; rfl)).subtype_mk _

/-- The inversion in coordinates. -/
def invCoord (v : Fin 2 → ℝ) : Fin 2 → ℝ := toFin (toFin.symm v)⁻¹

theorem contDiffAt_invCoord {v : Fin 2 → ℝ} (hv : toFin.symm v ≠ 0) :
    ContDiffAt ℝ ∞ invCoord v :=
  toFin.contDiff.contDiffAt.comp v ((contDiffAt_inv ℝ hv).comp v toFin.symm.contDiff.contDiffAt)

theorem det_fderiv_invCoord {v : Fin 2 → ℝ} (hv : toFin.symm v ≠ 0) :
    0 < (fderiv ℝ invCoord v).det := by
  set z := toFin.symm v with hz
  set w : ℂ := -(z ^ 2)⁻¹ with hw
  have h1 : HasFDerivAt (fun u : ℂ => u⁻¹)
      (ContinuousLinearMap.mul ℝ ℂ w) z := by
    have := ((hasDerivAt_inv hv).hasFDerivAt).restrictScalars ℝ
    refine this.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    simp [hw, mul_comm]
  have h2 : HasFDerivAt invCoord ((toFin : ℂ →L[ℝ] Fin 2 → ℝ).comp
      ((ContinuousLinearMap.mul ℝ ℂ w).comp (toFin.symm : (Fin 2 → ℝ) →L[ℝ] ℂ))) v :=
    (toFin.hasFDerivAt).comp v (h1.comp v toFin.symm.hasFDerivAt)
  rw [h2.fderiv]
  have hw0 : w ≠ 0 := by simp [hw, hv]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply, toFin, Complex.mul_re, Complex.mul_im]
  nlinarith [Complex.normSq_pos.2 hw0, Complex.normSq_apply w]

theorem isSmoothChangeAt_plane {q : SignedModel (fullSpace 2)}
    (hq : q ∈ (planeChart.symm ≫ₕ (invPartial ≫ₕ planeChart)).source) :
    IsSmoothChangeAt 1 (planeChart.symm ≫ₕ (invPartial ≫ₕ planeChart)) q := by
  have hv : toFin.symm q.2.1 ≠ 0 := hq.2.1
  refine ⟨by simp [KeepsInterior, fullSpace], invCoord, ?_, contDiffAt_invCoord hv, ?_⟩
  · exact Eventually.of_forall fun r => ⟨rfl, rfl⟩
  · have h1 : q.1 = 1 := hq.1
    have h2 : ((planeChart.symm ≫ₕ (invPartial ≫ₕ planeChart)) q).1 = 1 := rfl
    rw [h1, h2]
    simp [sign, det_fderiv_invCoord hv]

theorem plane_mem_smoothGroupoid :
    planeChart.symm ≫ₕ (invPartial ≫ₕ planeChart) ∈ smoothGroupoid (fullSpace 2) := by
  refine ⟨fun q hq => isSmoothChangeAt_plane hq, fun q hq => ?_⟩
  refine isSmoothChangeAt_plane (q := q) ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  exact ⟨h1, h2, trivial⟩

theorem isSmoothChangeAt_region {q : SignedModel (fullSpace 2)}
    (hq : q ∈ (regionChart.symm ≫ₕ (invRegion.toOpenPartialHomeomorph ≫ₕ regionChart)).source) :
    IsSmoothChangeAt 1 (regionChart.symm ≫ₕ (invRegion.toOpenPartialHomeomorph ≫ₕ regionChart)) q := by
  obtain ⟨h1, h2⟩ : q.1 = 1 ∧ (toFin.symm q.2.1).im ≠ 0 := hq.1
  have hv : toFin.symm q.2.1 ≠ 0 := fun h => h2 (by rw [h]; rfl)
  refine ⟨by simp [KeepsInterior, fullSpace], invCoord, ?_, contDiffAt_invCoord hv, ?_⟩
  · filter_upwards [regionChart.open_target.mem_nhds hq.1] with r hr
    refine ⟨rfl, ?_⟩
    show (toFin _ : Fin 2 → ℝ) = invCoord r.2.1
    simp [regionChart, invRegion, invCoord, hr.2]
  · simp [regionChart, h1, sign, det_fderiv_invCoord hv]

theorem region_mem_smoothGroupoid :
    regionChart.symm ≫ₕ (invRegion.toOpenPartialHomeomorph ≫ₕ regionChart) ∈
      smoothGroupoid (fullSpace 2) := by
  refine ⟨fun q hq => isSmoothChangeAt_region hq, fun q hq => ?_⟩
  refine isSmoothChangeAt_region (q := q) ?_
  obtain ⟨⟨h1, -⟩, -⟩ := hq
  exact ⟨h1, trivial, trivial⟩

theorem isSmoothChangeAt_ray (a b a' b' : ℤˣ) (ha : a * a' = -1) (hb : b * b' = -1)
    {q : SignedModel (fullSpace 1)}
    (hq : q ∈ ((rayChart a b).symm ≫ₕ
      (invRay.toOpenPartialHomeomorph ≫ₕ rayChart a' b')).source) :
    IsSmoothChangeAt 1
      ((rayChart a b).symm ≫ₕ (invRay.toOpenPartialHomeomorph ≫ₕ rayChart a' b')) q := by
  have hq1 : 0 < q.2.1 0 ∧ q.1 = a ∨ q.2.1 0 < 0 ∧ q.1 = b := hq.1
  have hne : q.2.1 0 ≠ 0 := hq1.elim (fun h => h.1.ne') fun h => h.1.ne
  have hev : ∀ᶠ r in 𝓝 q, r.2.1 0 ≠ 0 ∧ (0 < r.2.1 0 ↔ 0 < q.2.1 0) := by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [(isOpen_lt continuous_coord continuous_const).mem_nhds h] with r hr
      exact ⟨ne_of_lt hr, iff_of_false (not_lt.2 hr.le) (not_lt.2 h.le)⟩
    · filter_upwards [(isOpen_lt continuous_const continuous_coord).mem_nhds h] with r hr
      exact ⟨ne_of_gt hr, iff_of_true hr h⟩
  have hval : ∀ r : SignedModel (fullSpace 1), r.2.1 0 ≠ 0 →
      ((rayChart a b).symm ≫ₕ (invRay.toOpenPartialHomeomorph ≫ₕ rayChart a' b')) r =
        (if 0 < r.2.1 0 then a' else b', ⟨fun _ => (r.2.1 0)⁻¹, trivial⟩) := fun r hr => by
    refine Prod.ext ?_ (Subtype.ext (funext fun i => ?_))
    · simp [rayChart, invRay, hr, ← Complex.ofReal_inv]
    · simp [rayChart, invRay, hr, ← Complex.ofReal_inv]
  refine ⟨by simp [KeepsInterior, fullSpace], fun v => fun _ => (v 0)⁻¹, ?_, ?_, ?_⟩
  · filter_upwards [hev] with r hr
    rw [hval r hr.1, hval q hne]
    exact ⟨by simp only [hr.2], rfl⟩
  · exact contDiffAt_pi.2 fun _ => (contDiffAt_apply ℝ ℝ (0 : Fin 1) q.2.1).inv hne
  · have hd : HasFDerivAt (fun v : Fin 1 → ℝ => fun _ : Fin 1 => (v 0)⁻¹)
        ((-((q.2.1 0) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) q.2.1 := by
      refine hasFDerivAt_pi'.2 fun i => ?_
      refine ((hasDerivAt_inv hne).comp_hasFDerivAt q.2.1
        (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) q.2.1)).congr_fderiv ?_
      ext v
      simp [Subsingleton.elim i 0]
    rw [hd.fderiv, hval q hne, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
      Matrix.det_fin_one]
    have hpos : 0 < ((q.2.1 0) ^ 2)⁻¹ := by positivity
    rcases hq1 with h | h
    · simp [LinearMap.toMatrix'_apply, h.1, h.2, ha, sign]
    · simp [LinearMap.toMatrix'_apply, h.1.le.not_gt, h.2, hb, sign]
      positivity

theorem ray_mem_smoothGroupoid (a b : ℤˣ) :
    (rayChart a b).symm ≫ₕ (invRay.toOpenPartialHomeomorph ≫ₕ rayChart (-a) (-b)) ∈
      smoothGroupoid (fullSpace 1) := by
  refine ⟨fun q hq => isSmoothChangeAt_ray a b (-a) (-b) (by simp [Int.units_mul_self])
    (by simp [Int.units_mul_self]) hq, fun q hq => ?_⟩
  refine isSmoothChangeAt_ray (-a) (-b) a b (by simp [Int.units_mul_self])
    (by simp [Int.units_mul_self]) (q := q) ?_
  obtain ⟨⟨h1, -⟩, -⟩ := hq
  exact ⟨h1, trivial, trivial⟩

/-- Off the origin the inversion is an isomorphism onto the plane with the ray signs reversed. -/
theorem isOrientedIsoAt_inv (c c' a b : ℤˣ) {z : ℂ} (hz : z ≠ 0) :
    (strat c a b).IsOrientedIsoAt (strat c' (-a) (-b)) (fun w => w⁻¹) z := by
  refine ⟨MaximalAtlas.isIsoAt_of_chart (planeChart_mem c a b) (planeChart_mem c' (-a) (-b))
    invPartial trivial hz trivial (smoothGroupoid_le_degreeGroupoid plane_mem_smoothGroupoid),
    Eventually.of_forall fun w j => ?_, fun j hj => ?_⟩
  · match j with
    | 0 => exact inv_eq_zero
    | 1 => exact inv_im_eq_zero_iff
    | _ + 2 => exact Iff.rfl
  · match j, hj with
    | 0, hj => exact absurd (mem_zero_iff.1 hj) hz
    | 1, hj => exact ⟨invRay, Eventually.of_forall fun _ => rfl,
        MaximalAtlas.isIsoAt_of_chart (rayChart_mem c a b) (rayChart_mem c' (-a) (-b))
          invRay.toOpenPartialHomeomorph trivial trivial trivial (ray_mem_smoothGroupoid a b)⟩
    | 2, hj => exact ⟨invRegion, Eventually.of_forall fun _ => rfl,
        MaximalAtlas.isIsoAt_of_chart (regionChart_mem c a b) (regionChart_mem c' (-a) (-b))
          invRegion.toOpenPartialHomeomorph trivial trivial trivial region_mem_smoothGroupoid⟩
    | j + 3, hj => exact absurd hj not_mem_three

end Inversion

end PlanePiece

end OrientedStratified
