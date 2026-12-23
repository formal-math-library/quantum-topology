import Canon.Other.Proofs.Knot.SeifertSurface
import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Charts of a Seifert surface

A chart of a Seifert surface is adapted to the surface at all nearby points: the defining function
has the normal as the direction of its gradient, and the second function vanishes exactly on the
link and cuts it out transversally.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Matrix Topology
open Set Filter

namespace Canon

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- Euclidean three-space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- A function with a local extremum on a regular level set has a derivative proportional to that
of the function cutting out the level set. -/
lemma exists_eq_mul_of_isLocalExtrOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ g : E → ℝ} {y n : E} (h : IsLocalExtrOn φ {z | g z = g y} y)
    (hg : ContDiffAt ℝ ∞ g y) (hφ : ContDiffAt ℝ ∞ φ y) (hn : fderiv ℝ g y n ≠ 0) :
    ∃ c : ℝ, ∀ v, fderiv ℝ φ y v = c * fderiv ℝ g y v := by
  obtain ⟨a, b, hab, he⟩ := h.exists_multipliers_of_hasStrictFDerivAt_1d
    (hg.hasStrictFDerivAt (by simp)) (hφ.hasStrictFDerivAt (by simp))
  have he' : ∀ v, a * fderiv ℝ g y v + b * fderiv ℝ φ y v = 0 := fun v => by
    simpa using DFunLike.congr_fun he v
  have hb : b ≠ 0 := fun hb => hab <| by
    have := he' n
    rw [hb, zero_mul, add_zero, mul_eq_zero] at this
    simp [hb, this.resolve_right hn]
  exact ⟨-a / b, fun v => by field_simp; linarith [he' v]⟩

/-- The normal at a point is orthogonal to the inward vector `normal × velocity`. -/
lemma inner_normal_cross (y v : Space) :
    ⟪F.normal y, WithLp.toLp 2 (WithLp.ofLp (F.normal y) ⨯₃ WithLp.ofLp v)⟫ = (0 : ℝ) := by
  rw [PiLp.inner_apply]
  simp [crossProduct, Fin.sum_univ_three]
  ring

/-- The inner product of the unit normal with itself. -/
lemma inner_normal_self {y : Space} (hy : y ∈ F.carrier) : ⟪F.normal y, F.normal y⟫ = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, F.norm_normal y hy, one_pow]

/-- A functional killing the tangent plane is a multiple of the product with the normal. -/
lemma apply_eq_of_perp {y : Space} (hy : y ∈ F.carrier) {φ : Space →L[ℝ] ℝ}
    (h : ∀ v, ⟪F.normal y, v⟫ = 0 → φ v = 0) (v : Space) :
    φ v = φ (F.normal y) * ⟪F.normal y, v⟫ := by
  have h0 := h (v - ⟪F.normal y, v⟫ • F.normal y) (by
    rw [inner_sub_right, real_inner_smul_right, F.inner_normal_self hy]; ring)
  rw [map_sub, map_smul, smul_eq_mul] at h0
  linarith

/-- Near a point of the surface, the derivative of a function in the direction of the normal stays
positive on the surface if it is positive at the point. -/
lemma exists_open_fderiv_normal_pos {U : Set Space} {f : Space → ℝ} {x : Space} (hU : IsOpen U)
    (hxU : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ F.carrier)
    (hd : 0 < fderiv ℝ f x (F.normal x)) :
    ∃ W : Set Space, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, y ∈ F.carrier → 0 < fderiv ℝ f y (F.normal y) := by
  have hc : ContinuousWithinAt (fun y => fderiv ℝ f y (F.normal y)) F.carrier x :=
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds hxU)).continuousWithinAt.clm_apply (F.continuousOn_normal x hx)
  obtain ⟨W, hW, hxW, hWs⟩ :=
    mem_nhdsWithin.1 (hc.eventually (eventually_gt_nhds hd))
  exact ⟨W, hW, hxW, fun y hy hyc => hWs ⟨hy, hyc⟩⟩

/-- A function vanishing on the surface near a point off the link has the normal as the direction
of its gradient there. -/
lemma fderiv_eq_of_notMem {V : Set Space} {f : Space → ℝ} {y : Space} (hV : IsOpen V) (hyV : y ∈ V)
    (hy : y ∈ F.carrier) (hyL : y ∉ L.image) (hf : ContDiffAt ℝ ∞ f y)
    (h0 : ∀ z ∈ V, z ∈ F.carrier → f z = 0) (v : Space) :
    fderiv ℝ f y v = fderiv ℝ f y (F.normal y) * ⟪F.normal y, v⟫ := by
  obtain ⟨U, hU, hyU, g, hg, he, hd, hperp⟩ := F.exists_chart y hy hyL
  have hgy : g y = 0 := ((Set.ext_iff.1 he y).1 ⟨hy, hyU⟩).2
  have hext : IsLocalExtrOn f {z | g z = g y} y :=
    Or.inl <| eventually_nhdsWithin_iff.2 <| by
      filter_upwards [(hU.inter hV).mem_nhds ⟨hyU, hyV⟩] with z hz hgz
      have hzc : z ∈ F.carrier := ((Set.ext_iff.1 he z).2 ⟨hz.1, hgz.trans hgy⟩).1
      rw [h0 z hz.2 hzc, h0 y hyV hy]
  obtain ⟨c, hc⟩ := exists_eq_mul_of_isLocalExtrOn hext
    (hg.contDiffAt (hU.mem_nhds hyU)) hf hd.ne'
  refine F.apply_eq_of_perp hy (fun v hv => ?_) v
  rw [hc, hperp v hv, mul_zero]

/-- In a boundary chart the second function is positive at the points of the surface off the
link. -/
lemma pos_of_notMem {V : Set Space} {f h : Space → ℝ} {y w : Space} (hV : IsOpen V) (hyV : y ∈ V)
    (hy : y ∈ F.carrier) (hyL : y ∉ L.image) (hf : ContDiffAt ℝ ∞ f y) (hh : ContDiffAt ℝ ∞ h y)
    (he : F.carrier ∩ V = {z ∈ V | f z = 0 ∧ 0 ≤ h z}) (hd : 0 < fderiv ℝ f y (F.normal y))
    (hw : fderiv ℝ f y w = 0) (hw' : fderiv ℝ h y w ≠ 0) : 0 < h y := by
  have h0 : ∀ z ∈ V, z ∈ F.carrier → f z = 0 ∧ 0 ≤ h z := fun z hz hzc =>
    ((Set.ext_iff.1 he z).1 ⟨hzc, hz⟩).2
  refine (h0 y hyV hy).2.lt_of_ne' fun hzero => hw' ?_
  obtain ⟨U, hU, hyU, g, hg, heg, hdg, hperp⟩ := F.exists_chart y hy hyL
  have hgy : g y = 0 := ((Set.ext_iff.1 heg y).1 ⟨hy, hyU⟩).2
  have hext : IsLocalExtrOn h {z | g z = g y} y :=
    Or.inl <| eventually_nhdsWithin_iff.2 <| by
      filter_upwards [(hU.inter hV).mem_nhds ⟨hyU, hyV⟩] with z hz hgz
      have hzc : z ∈ F.carrier := ((Set.ext_iff.1 heg z).2 ⟨hz.1, hgz.trans hgy⟩).1
      rw [hzero]
      exact (h0 z hz.2 hzc).2
  obtain ⟨c, hc⟩ := exists_eq_mul_of_isLocalExtrOn hext
    (hg.contDiffAt (hU.mem_nhds hyU)) hh hdg.ne'
  have hwn : ⟪F.normal y, w⟫ = (0 : ℝ) := by
    have := F.fderiv_eq_of_notMem hV hyV hy hyL hf (fun z hz hzc => (h0 z hz hzc).1) w
    rw [hw] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hd.ne'
  rw [hc, hperp w hwn, mul_zero]

/-- In a boundary chart the second function vanishes at the points of the link. -/
lemma eq_zero_of_mem {V : Set Space} {f h : Space → ℝ} {y : Space} (hV : IsOpen V) (hyV : y ∈ V)
    (hy : y ∈ F.carrier) (hyL : y ∈ L.image) (hf : ContDiffAt ℝ ∞ f y) (hh : ContDiffAt ℝ ∞ h y)
    (he : F.carrier ∩ V = {z ∈ V | f z = 0 ∧ 0 ≤ h z})
    (hd : 0 < fderiv ℝ f y (F.normal y)) : h y = 0 := by
  obtain ⟨hfy, hhy⟩ : f y = 0 ∧ 0 ≤ h y := ((Set.ext_iff.1 he y).1 ⟨hy, hyV⟩).2
  by_contra hne
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hyL
  obtain ⟨U, hU, hyU, g, k, hg, hk, heg, hk0, hdg, hperp, hdk⟩ := F.exists_boundary_chart j s
  set y := L.curve j s
  have hgy : g y = 0 := ((Set.ext_iff.1 heg y).1 ⟨hy, hyU⟩).2.1
  have hev : ∀ᶠ z in 𝓝[{z | f z = f y}] y, g z = 0 ∧ 0 ≤ k z := by
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [(hU.inter hV).mem_nhds ⟨hyU, hyV⟩,
      hh.continuousAt.eventually (eventually_gt_nhds (hhy.lt_of_ne' hne))] with z hz hzh hzf
    exact ((Set.ext_iff.1 heg z).1
      ⟨((Set.ext_iff.1 he z).2 ⟨hz.2, hzf.trans hfy, hzh.le⟩).1, hz.1⟩).2
  have hg' : IsLocalExtrOn g {z | f z = f y} y :=
    Or.inl (hev.mono fun z hz => by rw [hgy, hz.1])
  have hk' : IsLocalExtrOn k {z | f z = f y} y :=
    Or.inl (hev.mono fun z hz => by rw [hk0]; exact hz.2)
  obtain ⟨c, hc⟩ := exists_eq_mul_of_isLocalExtrOn hg' hf (hg.contDiffAt (hU.mem_nhds hyU)) hd.ne'
  obtain ⟨c', hc'⟩ := exists_eq_mul_of_isLocalExtrOn hk' hf (hk.contDiffAt (hU.mem_nhds hyU)) hd.ne'
  have hc0 : c ≠ 0 := fun h0 => by rw [hc, h0, zero_mul] at hdg; exact lt_irrefl _ hdg
  have hm := (hc _).symm.trans (hperp _ (F.inner_normal_cross y (deriv (L.curve j) s)))
  rw [hc', (mul_eq_zero.1 hm).resolve_left hc0, mul_zero] at hdk
  exact lt_irrefl _ hdk

/-- Where a function and a second one are independent, the points where the first vanishes and the
second is positive accumulate at each common zero. -/
lemma mem_closure_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f h : E → ℝ} {y n w : E} (hf : ContDiffAt ℝ ∞ f y) (hh : ContDiffAt ℝ ∞ h y) (hfy : f y = 0)
    (hhy : h y = 0) (hn : fderiv ℝ f y n ≠ 0) (hw : fderiv ℝ f y w = 0)
    (hw' : fderiv ℝ h y w ≠ 0) : y ∈ closure {z | f z = 0 ∧ 0 < h z} := by
  have hd := (hf.hasStrictFDerivAt (by simp)).prodMk (hh.hasStrictFDerivAt (by simp))
  have hsurj : ((fderiv ℝ f y).prod (fderiv ℝ h y)).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun q => ⟨(q.1 / fderiv ℝ f y n) • n +
      ((q.2 - q.1 / fderiv ℝ f y n * fderiv ℝ h y n) / fderiv ℝ h y w) • w, ?_⟩
    simp [hw, hn, hw']
  refine mem_closure_iff_nhds.2 fun W hW => ?_
  have himg : (fun z => (f z, h z)) '' W ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    rw [show ((0 : ℝ), (0 : ℝ)) = (f y, h y) by rw [hfy, hhy], ← hd.map_nhds_eq_of_surj hsurj]
    exact image_mem_map hW
  obtain ⟨t, ⟨z, hzW, hz⟩, ht⟩ :=
    (((Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually himg).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  rw [Prod.ext_iff] at hz
  exact ⟨z, hzW, hz.1, ht.trans_eq hz.2.symm⟩

/-- Every point of a Seifert surface has a neighbourhood in which the surface is cut out by a zero
set and an inequality, the link is the part where the inequality is an equality, the gradient of
the first function points along the normal all over the surface, and the second function has
non-zero derivative along the surface on the link. -/
theorem exists_adapted_chart {x : Space} (hx : x ∈ F.carrier) :
    ∃ V : Set Space, IsOpen V ∧ x ∈ V ∧ ∃ f h : Space → ℝ, ContDiffOn ℝ ∞ f V ∧ ContDiffOn ℝ ∞ h V ∧
      F.carrier ∩ V = {y ∈ V | f y = 0 ∧ 0 ≤ h y} ∧
      L.image ∩ V = {y ∈ V | f y = 0 ∧ h y = 0} ∧
      (∀ y ∈ F.carrier ∩ V, 0 < fderiv ℝ f y (F.normal y) ∧
        ∀ v, fderiv ℝ f y v = fderiv ℝ f y (F.normal y) * ⟪F.normal y, v⟫) ∧
      ∀ y ∈ L.image ∩ V, ∃ w, fderiv ℝ f y w = 0 ∧ 0 < fderiv ℝ h y w := by
  by_cases hxL : x ∈ L.image
  swap
  · obtain ⟨U, hU, hxU, f, hf, he, hd, -⟩ := F.exists_chart x hx hxL
    obtain ⟨W, hW, hxW, hpos⟩ := F.exists_open_fderiv_normal_pos hU hxU hf hx hd
    set V := U ∩ W ∩ L.imageᶜ with hV
    have hVo : IsOpen V := (hU.inter hW).inter L.isCompact_image.isClosed.isOpen_compl
    have hVU : V ⊆ U := fun y hy => hy.1.1
    have h0 : ∀ z ∈ V, z ∈ F.carrier → f z = 0 := fun z hz hzc =>
      ((Set.ext_iff.1 he z).1 ⟨hzc, hVU hz⟩).2
    have hLV : L.image ∩ V = ∅ := disjoint_iff_inter_eq_empty.1
      (disjoint_left.2 fun y hy hyV => hyV.2 hy)
    refine ⟨V, hVo, ⟨⟨hxU, hxW⟩, hxL⟩, f, fun _ => 1, hf.mono hVU, contDiffOn_const, ?_, ?_,
      ?_, ?_⟩
    · ext y
      exact ⟨fun ⟨hy, hyV⟩ => ⟨hyV, h0 y hyV hy, zero_le_one⟩,
        fun ⟨hyV, hfy, _⟩ => ⟨((Set.ext_iff.1 he y).2 ⟨hVU hyV, hfy⟩).1, hyV⟩⟩
    · simp [hLV]
    · intro y ⟨hy, hyV⟩
      exact ⟨hpos y hyV.1.2 hy, F.fderiv_eq_of_notMem hVo hyV hy hyV.2
        (hf.contDiffAt (hU.mem_nhds (hVU hyV))) h0⟩
    · simp [hLV]
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxL
  obtain ⟨U, hU, hxU, f, h, hf, hh, he, -, hd, hperp, hdh⟩ := F.exists_boundary_chart i t
  set x := L.curve i t
  set m : Space := WithLp.toLp 2 (WithLp.ofLp (F.normal x) ⨯₃ WithLp.ofLp (deriv (L.curve i) t))
  set n := F.normal x with hn
  have hm : fderiv ℝ f x m = 0 := hperp m (F.inner_normal_cross x _)
  obtain ⟨W, hW, hxW, hpos⟩ := F.exists_open_fderiv_normal_pos hU hxU hf hx hd
  have hcf : ∀ v : Space, ContinuousAt (fun y => fderiv ℝ f y v) x := fun v =>
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds hxU)).clm_apply continuousAt_const
  have hch : ∀ v : Space, ContinuousAt (fun y => fderiv ℝ h y v) x := fun v =>
    ((hh.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds hxU)).clm_apply continuousAt_const
  have hev : ∀ᶠ y in 𝓝 x, fderiv ℝ f y n ≠ 0 ∧
      0 < fderiv ℝ h y m - fderiv ℝ f y m / fderiv ℝ f y n * fderiv ℝ h y n := by
    refine ((hcf n).eventually_ne hd.ne').and ?_
    refine ((hch m).sub (((hcf m).div (hcf n) hd.ne').mul (hch n))).eventually
      (eventually_gt_nhds ?_)
    simpa [hm] using hdh
  obtain ⟨W', hW's, hW', hxW'⟩ := mem_nhds_iff.1 hev
  set V := U ∩ W ∩ W' with hV
  have hVo : IsOpen V := (hU.inter hW).inter hW'
  have hVU : V ⊆ U := fun y hy => hy.1.1
  have hw : ∀ y ∈ V, ∃ w, fderiv ℝ f y w = 0 ∧ 0 < fderiv ℝ h y w := fun y hy => by
    obtain ⟨h1, h2⟩ := hW's hy.2
    refine ⟨m - (fderiv ℝ f y m / fderiv ℝ f y n) • n, ?_, ?_⟩
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1, sub_self]
    · rwa [map_sub, map_smul, smul_eq_mul]
  have hcar : F.carrier ∩ V = {y ∈ V | f y = 0 ∧ 0 ≤ h y} := by
    ext y
    exact ⟨fun ⟨hy, hyV⟩ => ⟨hyV, ((Set.ext_iff.1 he y).1 ⟨hy, hVU hyV⟩).2⟩,
      fun ⟨hyV, hy⟩ => ⟨((Set.ext_iff.1 he y).2 ⟨hVU hyV, hy⟩).1, hyV⟩⟩
  have hfc : ∀ y ∈ V, ContDiffAt ℝ ∞ f y := fun y hy => hf.contDiffAt (hU.mem_nhds (hVU hy))
  have hhc : ∀ y ∈ V, ContDiffAt ℝ ∞ h y := fun y hy => hh.contDiffAt (hU.mem_nhds (hVU hy))
  have h0 : ∀ z ∈ V, z ∈ F.carrier → f z = 0 ∧ 0 ≤ h z := fun z hz hzc =>
    ((Set.ext_iff.1 hcar z).1 ⟨hzc, hz⟩).2
  have hposV : ∀ y ∈ V, y ∈ F.carrier → 0 < fderiv ℝ f y (F.normal y) := fun y hy hyc =>
    hpos y hy.1.2 hyc
  have hsign : ∀ y ∈ V, y ∈ F.carrier → (y ∈ L.image ↔ h y = 0) := by
    intro y hyV hy
    refine ⟨fun hyL => F.eq_zero_of_mem hVo hyV hy hyL (hfc y hyV) (hhc y hyV) hcar
      (hposV y hyV hy), fun hzero => by_contra fun hyL => ?_⟩
    obtain ⟨w, hw1, hw2⟩ := hw y hyV
    exact (F.pos_of_notMem hVo hyV hy hyL (hfc y hyV) (hhc y hyV) hcar (hposV y hyV hy) hw1
      hw2.ne').ne' hzero
  refine ⟨V, hVo, ⟨⟨hxU, hxW⟩, hxW'⟩, f, h, hf.mono hVU, hh.mono hVU, hcar, ?_, ?_,
    fun y hy => hw y hy.2⟩
  · ext y
    constructor
    · rintro ⟨hyL, hyV⟩
      have hy := F.image_subset hyL
      exact ⟨hyV, (h0 y hyV hy).1, (hsign y hyV hy).1 hyL⟩
    · rintro ⟨hyV, hfy, hhy⟩
      exact ⟨(hsign y hyV ((Set.ext_iff.1 hcar y).2 ⟨hyV, hfy, hhy.ge⟩).1).2 hhy, hyV⟩
  intro y ⟨hy, hyV⟩
  refine ⟨hposV y hyV hy, fun v => ?_⟩
  by_cases hyL : y ∈ L.image
  swap
  · exact F.fderiv_eq_of_notMem hVo hyV hy hyL (hfc y hyV) (fun z hz hzc => (h0 z hz hzc).1) v
  have hdense : F.carrier ∩ V ⊆ closure ((F.carrier ∩ V) \ L.image) := by
    intro z ⟨hz, hzV⟩
    by_cases hzL : z ∈ L.image
    swap
    · exact subset_closure ⟨⟨hz, hzV⟩, hzL⟩
    obtain ⟨w, hw1, hw2⟩ := hw z hzV
    have := mem_closure_pos (hfc z hzV) (hhc z hzV) (h0 z hzV hz).1
      ((hsign z hzV hz).1 hzL) (hposV z hzV hz).ne' hw1 hw2.ne'
    refine closure_mono ?_ (hVo.inter_closure ⟨hzV, this⟩)
    rintro u ⟨huV, hu1, hu2⟩
    have huc : u ∈ F.carrier := ((Set.ext_iff.1 hcar u).2 ⟨huV, hu1, hu2.le⟩).1
    exact ⟨⟨huc, huV⟩, fun huL => hu2.ne' ((hsign u huV huc).1 huL)⟩
  have hfd := ((hf.mono hVU).continuousOn_fderiv_of_isOpen hVo (by simp)).mono
    (inter_subset_right : F.carrier ∩ V ⊆ V)
  have hn' := F.continuousOn_normal.mono (inter_subset_left : F.carrier ∩ V ⊆ F.carrier)
  have heq : EqOn (fun z => fderiv ℝ f z v)
      (fun z => fderiv ℝ f z (F.normal z) * ⟪F.normal z, v⟫) ((F.carrier ∩ V) \ L.image) :=
    fun z hz => F.fderiv_eq_of_notMem hVo hz.1.2 hz.1.1 hz.2 (hfc z hz.1.2)
      (fun u hu huc => (h0 u hu huc).1) v
  exact (heq.of_subset_closure (hfd.clm_apply continuousOn_const)
    ((hfd.clm_apply hn').mul (hn'.inner continuousOn_const)) sdiff_subset hdense) ⟨hy, hyV⟩

/-- The points of a Seifert surface off the link are dense in it. -/
theorem carrier_subset_closure_diff : F.carrier ⊆ closure (F.carrier \ L.image) := by
  intro x hx
  by_cases hxL : x ∈ L.image
  swap
  · exact subset_closure ⟨hx, hxL⟩
  obtain ⟨V, hV, hxV, f, h, hf, hh, hcar, himg, hn, hw⟩ := F.exists_adapted_chart hx
  obtain ⟨hfx, hhx⟩ := ((Set.ext_iff.1 himg x).1 ⟨hxL, hxV⟩).2
  obtain ⟨w, hw1, hw2⟩ := hw x ⟨hxL, hxV⟩
  have := mem_closure_pos (hf.contDiffAt (hV.mem_nhds hxV)) (hh.contDiffAt (hV.mem_nhds hxV)) hfx
    hhx (hn x ⟨hx, hxV⟩).1.ne' hw1 hw2.ne'
  refine closure_mono ?_ (hV.inter_closure ⟨hxV, this⟩)
  rintro z ⟨hzV, hz1, hz2⟩
  exact ⟨((Set.ext_iff.1 hcar z).2 ⟨hzV, hz1, hz2.le⟩).1,
    fun hzL => hz2.ne' ((Set.ext_iff.1 himg z).1 ⟨hzL, hzV⟩).2.2⟩

end SeifertSurface

end Canon
