/-
The band left by a collar of a regular fibre of a map to the circle.
-/
import Canon.Lemmas.CircleFibration.RegularFibre
import Canon.Manifold3.ThurstonNorm.Proofs.BoundaryBand.Surface
import Canon.Manifold3.ThurstonNorm.Proofs.Finiteness
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.OfBand

/-!
# The band left by a collar of a regular fibre

A regular fibre over `1` of a smooth map to the circle has a collar along which the map turns
monotonically and which follows the boundary; what is left off its unit part is the band over an
arc `[a, 1 - a]` between regular values.  The part of that band in a clopen part of the boundary
is a smooth surface.

## Main results

* `Circle.mem_arc_iff_re_le`
* `Circle.exists_regularBand`
* `Circle.exists_smoothModel_boundaryBand`
-/

noncomputable section

open Set Function Topology Real
open scoped unitInterval Manifold ContDiff

namespace Circle

/-- A point of the circle is on the arc from `a` to `1 - a` exactly when its real part is at most
the cosine of `2 π a`. -/
theorem mem_arc_iff_re_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (z : Circle) :
    z ∈ (fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a (1 - a) ↔
      (z : ℂ).re ≤ Real.cos (2 * π * a) := by
  have hre : ∀ s : ℝ, (Circle.exp s : ℂ).re = Real.cos s := fun s => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hπ := Real.pi_pos
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    show (Circle.exp (2 * π * t) : ℂ).re ≤ _
    rw [hre]
    rcases le_total t (1 / 2) with ht | ht
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    · rw [← Real.cos_two_pi_sub (2 * π * t)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  · intro h
    -- an argument between `0` and `2 π`
    set θ := Complex.arg (z : ℂ) with hθ
    have hz : Circle.exp θ = z := Circle.exp_arg z
    have hlo := Complex.neg_pi_lt_arg (z : ℂ)
    have hhi := Complex.arg_le_pi (z : ℂ)
    rw [← hz, hre] at h
    have hkey : 2 * π * a ≤ |θ| := by
      by_contra! hlt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by nlinarith) hlt
      rw [Real.cos_abs] at this
      linarith
    have habs : |θ| ≤ π := abs_le.2 ⟨hlo.le, hhi⟩
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0] at hkey
      refine ⟨θ / (2 * π), ⟨by rw [le_div_iff₀ (by positivity)]; linarith,
        by rw [div_le_iff₀ (by positivity)]; nlinarith⟩, ?_⟩
      simp only [mul_div_cancel₀ θ Real.two_pi_pos.ne', hz]
    · rw [abs_of_nonpos h0] at hkey
      refine ⟨θ / (2 * π) + 1, ⟨?_, ?_⟩, ?_⟩
      · have : -π / (2 * π) ≤ θ / (2 * π) := div_le_div_of_nonneg_right hlo.le (by positivity)
        rw [neg_div, show π / (2 * π) = 1 / 2 by field_simp] at this
        linarith
      · have : θ / (2 * π) ≤ -(2 * π * a) / (2 * π) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        rw [neg_div, mul_div_cancel_left₀ a Real.two_pi_pos.ne'] at this
        linarith
      · show Circle.exp (2 * π * (θ / (2 * π) + 1)) = z
        rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one,
          mul_div_cancel₀ θ Real.two_pi_pos.ne', hz]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {F : C(M, Circle)}
  (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ))

include hF in
/-- **The band left by a collar of a regular fibre.**  A regular fibre over `1` has a collar,
following the boundary, whose unit part leaves the band over an arc `[a, 1 - a]` between regular
values, with the two unit levels over the ends. -/
theorem exists_regularBand {S : Set M} (hS : F ⁻¹' {1} = S)
    (hreg : ∀ x, F x = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0) :
    ∃ (a : ℝ) (e : S × ℝ → M), 0 < a ∧ a < 1 / 4 ∧
      (∀ c, c = a ∨ c = 1 - a → ∀ x, F x = Circle.exp (2 * π * c) →
        ∃ X : EuclideanSpace ℝ (Fin 3),
          ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0) ∧
      IsOpenEmbedding e ∧ (∀ s, e (s, 0) = s) ∧
      (∀ s t, e (s, t) ∈ (𝓡∂ 3).boundary M ↔ (s : M) ∈ (𝓡∂ 3).boundary M) ∧
      (e '' {q | |q.2| < 1})ᶜ = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a (1 - a)) ∧
      (∀ x, F x = Circle.exp (2 * π * a) ↔ ∃ s, e (s, 1) = x) ∧
      ∀ x, F x = Circle.exp (2 * π * (1 - a)) ↔ ∃ s, e (s, -1) = x := by
  have hS2 : Canon.IsSmoothTwoSidedSurface S := hS ▸ isSmoothTwoSidedSurface_fibre hF 1 hreg
  subst hS
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨U, h, hU, h1U, hh⟩ := exists_homeomorph_prod_of_regular hF 1 hreg
  obtain ⟨w, O, -, htan, hO, hSO, hw1⟩ := exists_field_angularSpeed_eq_one_near hF 1 hreg
  have hsym : ∀ z, F (h.symm z) = z.1 := fun z => by
    rw [← hh (h.symm z), h.apply_symm_apply]
  have hSU : ∀ x : ↥(F ⁻¹' {1}), (x : M) ∈ F ⁻¹' U := fun x => by
    rw [mem_preimage, show F x = 1 from x.2]
    exact h1U
  have : CompactSpace ↥(F ⁻¹' {1}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage F.continuous).isCompact
  -- the fibre parametrises the fibres of the product
  let ρ : C(↥(F ⁻¹' {1}), ↥(F ⁻¹' {1})) := ⟨fun x => (h ⟨x, hSU x⟩).2,
    continuous_snd.comp (h.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  have hρ1 : ∀ x : ↥(F ⁻¹' {1}), h ⟨x, hSU x⟩ = (⟨1, h1U⟩, ρ x) := fun x =>
    Prod.ext (Subtype.ext ((hh _).trans x.2)) rfl
  have hρb : Bijective ρ := by
    refine ⟨fun x y hxy => Subtype.ext (congrArg (fun z : ↥(F ⁻¹' U) => (z : M))
      (h.injective ((hρ1 x).trans (by rw [hxy, hρ1 y])))), fun z => ?_⟩
    refine ⟨⟨(h.symm (⟨1, h1U⟩, z) : M), hsym _⟩, ?_⟩
    show (h (h.symm _)).2 = z
    rw [h.apply_symm_apply]
  let ρH : ↥(F ⁻¹' {1}) ≃ₜ ↥(F ⁻¹' {1}) :=
    ρ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρ hρb)
  -- a symmetric arc about `1` over which the map is regular and a product
  have hN : (fun t : ℝ => Circle.exp (2 * π * t)) ⁻¹' (U ∩ (F '' Oᶜ)ᶜ) ∈ 𝓝 0 := by
    refine (IsOpen.preimage (by fun_prop) (hU.inter (hO.isClosed_compl.isCompact.image
      F.continuous).isClosed.isOpen_compl)).mem_nhds ?_
    rw [mem_preimage, mul_zero, Circle.exp_zero]
    exact ⟨h1U, fun ⟨x, hx, hx1⟩ => hx (hSO hx1)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  set θ := min (δ / 2) (1 / 8)
  have hθ0 : 0 < θ := lt_min (by linarith) (by norm_num)
  have hθ8 : θ ≤ 1 / 8 := min_le_right _ _
  let v : ℝ → ℝ := fun t => θ * (Canon.openLevel t : ℝ)
  have hvabs : ∀ t, |v t| < θ := fun t => by
    rw [abs_mul, abs_of_pos hθ0]
    exact mul_lt_of_lt_one_right hθ0 (Canon.abs_openLevel_lt t)
  have hvU : ∀ t, Circle.exp (2 * π * v t) ∈ U ∩ (F '' Oᶜ)ᶜ := fun t => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith [hvabs t, min_le_left (δ / 2) (1 / 8 : ℝ)])
  have hvm : StrictMono v := fun _ _ hlt =>
    mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono hlt) hθ0
  have hv0 : v 0 = 0 := by simp [v, Canon.openLevel_zero]
  have hvneg : v (-1) = -v 1 := by
    simp [v, Canon.openLevel, orderIsoIooNegOneOne, Set.codRestrict, neg_div]
  have hvsurj : ∀ r, |r| < θ → ∃ t, v t = r := fun r hr => by
    obtain ⟨t, ht⟩ := Canon.exists_openLevel_eq (s := ⟨r / θ, by
      obtain ⟨h1, h2⟩ := abs_lt.1 hr
      constructor
      · rw [le_div_iff₀ hθ0]; linarith
      · rw [div_le_iff₀ hθ0]; linarith⟩) (by
      show |r / θ| < 1
      rwa [abs_div, abs_of_pos hθ0, div_lt_one hθ0])
    exact ⟨t, by simp only [v, ht]; field_simp⟩
  have hexp : ∀ u u' : ℝ, |u - u'| < 1 → Circle.exp (2 * π * u) = Circle.exp (2 * π * u') →
      u = u' := fun u u' hlt e => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
    have hk' : u = u' + k := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)
    rw [hk', add_sub_cancel_left, ← Int.cast_abs] at hlt
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [hk', hk0, Int.cast_zero, add_zero]
  set a := v 1
  have ha0 : 0 < a := hv0 ▸ hvm (zero_lt_one (α := ℝ))
  have ha : a < θ := (abs_lt.1 (hvabs 1)).2
  -- the collar
  let e : ↥(F ⁻¹' {1}) × ℝ → M := fun q =>
    (h.symm (⟨Circle.exp (2 * π * v q.2), (hvU q.2).1⟩, ρH q.1) : M)
  have heF : ∀ q, F (e q) = Circle.exp (2 * π * v q.2) := fun q => hsym _
  have hec : Continuous e := continuous_subtype_val.comp (h.symm.continuous.comp
    ((Continuous.subtype_mk (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.mul
      (continuous_subtype_val.comp (Canon.isEmbedding_openLevel.continuous.comp continuous_snd)))))
      _).prodMk (ρH.continuous.comp continuous_fst)))
  have hei : Injective e := fun q q' he => by
    have e' := h.symm.injective (Subtype.ext he)
    refine Prod.ext (ρH.injective (Prod.ext_iff.1 e').2) (hvm.injective (hexp _ _ ?_
      (congrArg (fun z : ↥U × _ => (z.1 : Circle)) e')))
    linarith [abs_sub (v q.2) (v q'.2), hvabs q.2, hvabs q'.2]
  have himage : ∀ J : Set ℝ, e '' {q | q.2 ∈ J} =
      F ⁻¹' ((fun t => Circle.exp (2 * π * v t)) '' J) := by
    intro J
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, hq, (heF q).symm⟩
    · rintro ⟨t, ht, htx⟩
      have hxU : x ∈ F ⁻¹' U := mem_preimage.2 (htx ▸ (hvU t).1)
      refine ⟨(ρH.symm (h ⟨x, hxU⟩).2, t), ht, ?_⟩
      show (h.symm (_, ρH (ρH.symm _)) : M) = x
      rw [ρH.apply_symm_apply]
      refine (congrArg Subtype.val (h.symm_apply_eq.2 (?_ : _ = h ⟨x, hxU⟩)) :)
      exact Prod.ext (Subtype.ext (htx.trans (hh ⟨x, hxU⟩).symm)) rfl
  have hopen : IsOpenMap e := by
    intro W hW
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨s, t⟩, hst, rfl⟩
    obtain ⟨A, B, hA, hB, hsA, htB, hAB⟩ := isOpen_prod_iff.1 hW s t hst
    have hB' : IsOpen ((fun t => Circle.exp (2 * π * v t)) '' B) := by
      have h1 : IsOpen (v '' B) := by
        have : v '' B = (fun r : ℝ => r / θ) ⁻¹'
            (Subtype.val '' ((orderIsoIooNegOneOne ℝ).toHomeomorph '' B)) := by
          ext r
          constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨_, ⟨u, hu, rfl⟩, by simp only [v]; field_simp; rfl⟩
          · rintro ⟨_, ⟨u, hu, rfl⟩, hr⟩
            refine ⟨u, hu, ?_⟩
            show θ * (orderIsoIooNegOneOne ℝ u : ℝ) = r
            rw [show (orderIsoIooNegOneOne ℝ u : ℝ) = r / θ from hr]
            field_simp
        rw [this]
        exact (isOpen_Ioo.isOpenMap_subtype_val _
          ((orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenMap _ hB)).preimage (by fun_prop)
      have := isLocalHomeomorph_circleExp.isOpenMap _ ((Homeomorph.mulLeft₀ (2 * π)
        (by positivity)).isOpenMap _ h1)
      rw [image_image, image_image] at this
      exact this
    have hin : e '' (A ×ˢ B) = Subtype.val '' (h.symm '' ((Subtype.val ⁻¹'
        ((fun t => Circle.exp (2 * π * v t)) '' B) : Set ↥U) ×ˢ (ρH '' A))) := by
      ext x
      constructor
      · rintro ⟨⟨a', b'⟩, ⟨ha', hb'⟩, rfl⟩
        exact ⟨_, ⟨(⟨Circle.exp (2 * π * v b'), (hvU b').1⟩, ρH a'), ⟨⟨b', hb', rfl⟩, a', ha', rfl⟩,
          rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨z, _⟩, ⟨⟨b', hb', hz⟩, a', ha', rfl⟩, rfl⟩, rfl⟩
        refine ⟨(a', b'), ⟨ha', hb'⟩, ?_⟩
        show (h.symm (_, _) : M) = (h.symm (z, _) : M)
        rw [show z = ⟨Circle.exp (2 * π * v b'), (hvU b').1⟩ from Subtype.ext hz.symm]
    refine Filter.mem_of_superset (((hU.preimage F.continuous).isOpenMap_subtype_val _
      (h.symm.isOpenMap _ ((hB'.preimage continuous_subtype_val).prod (ρH.isOpenMap _ hA))))
        |>.mem_nhds (hin.le ⟨(s, t), ⟨hsA, htB⟩, rfl⟩)) ?_
    rw [← hin]
    exact image_mono hAB
  have he := IsOpenEmbedding.of_continuous_injective_isOpenMap hec hei hopen
  have he0 : ∀ s, e (s, 0) = s := fun s => by
    refine (congrArg Subtype.val (h.symm_apply_eq.2 (?_ : _ = h ⟨s, hSU s⟩)) :)
    refine Eq.trans ?_ (hρ1 s).symm
    exact Prod.ext (Subtype.ext (by simp [hv0])) rfl
  have hbd : ∀ s t, e (s, t) ∈ (𝓡∂ 3).boundary M ↔ (s : M) ∈ (𝓡∂ 3).boundary M := fun s t => by
    have key : ∀ r, e (s, r) ∈ (𝓡∂ 3).boundary M ↔
        s ∈ Canon.manifoldBoundary 2 ↥(F ⁻¹' {1}) := fun r => by
      rw [← Canon.manifoldBoundary_eq_boundary,
        Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding he]
      exact hS2.isTopologicalManifoldWithBoundary.mem_manifoldBoundary_prod_real_iff
    rw [key t, ← key 0, he0]
  refine ⟨a, e, ha0, by linarith, fun c hc x hx => ?_, he, he0, hbd, ?_, fun x => ?_, fun x => ?_⟩
  · have hxO : x ∈ O := by
      by_contra hxO
      obtain ⟨t, hct⟩ : ∃ t, Circle.exp (2 * π * c) = Circle.exp (2 * π * v t) := by
        rcases hc with rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨-1, Circle.exp_eq_exp.2 ⟨1, by rw [hvneg]; push_cast; ring⟩⟩
      exact (hvU t).2 ⟨x, hxO, hx.trans hct⟩
    exact ⟨w x, htan x, by rw [hw1 x hxO]; exact one_ne_zero⟩
  · rw [show {q : ↥(F ⁻¹' {1}) × ℝ | |q.2| < 1} = {q | q.2 ∈ {t : ℝ | |t| < 1}} from rfl, himage,
      ← preimage_compl]
    congr 1
    ext z
    constructor
    · intro hz
      have hmem : toIcoMod one_pos a (Complex.arg (z : ℂ) / (2 * π)) ∈ Ico a (a + 1) :=
        toIcoMod_mem_Ico _ _ _
      set t := toIcoMod one_pos a (Complex.arg (z : ℂ) / (2 * π)) with htdef
      have htz : Circle.exp (2 * π * t) = z := by
        conv_rhs => rw [← Circle.exp_arg z]
        refine Circle.exp_eq_exp.2 ⟨-toIcoDiv one_pos a (Complex.arg (z : ℂ) / (2 * π)), ?_⟩
        simp only [htdef, toIcoMod, zsmul_eq_mul, mul_one, Int.cast_neg]
        field_simp
        ring
      refine ⟨t, ⟨hmem.1, le_of_not_gt fun hgt => hz ?_⟩, htz⟩
      obtain ⟨u, hu⟩ := hvsurj (t - 1) (by rw [abs_lt]; constructor <;> linarith [hmem.2])
      refine ⟨u, show |u| < 1 from abs_lt.2 ⟨?_, ?_⟩, ?_⟩
      · refine hvm.lt_iff_lt.1 ?_
        rw [hvneg, hu]
        linarith
      · refine hvm.lt_iff_lt.1 ?_
        rw [hu]
        linarith [hmem.2]
      · show Circle.exp (2 * π * v u) = z
        rw [← htz, hu]
        exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩ ⟨u, hu, hut⟩
      obtain ⟨hu1, hu2⟩ := abs_lt.1 (mem_ofPred.1 hu)
      have h1 := hvm hu1
      have h2 := hvm hu2
      rw [hvneg] at h1
      rcases lt_or_ge (v u) 0 with hneg | hpos
      · have := hexp (v u + 1) t (by rw [abs_lt]; constructor <;> linarith)
          (Eq.trans (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) hut)
        linarith
      · have := hexp (v u) t (by rw [abs_lt]; constructor <;> linarith) hut
        linarith
  all_goals
    constructor
  · intro hx
    obtain ⟨q, hq, rfl⟩ := (himage {1}).ge (show x ∈ F ⁻¹' _ from ⟨1, rfl, hx.symm⟩)
    exact ⟨q.1, congrArg e (Prod.ext rfl (Eq.symm hq))⟩
  · rintro ⟨s, rfl⟩
    exact heF _
  · intro hx
    obtain ⟨q, hq, rfl⟩ := (himage {-1}).ge (show x ∈ F ⁻¹' _ from
      ⟨-1, rfl, (Circle.exp_eq_exp.2 ⟨-1, by rw [hvneg]; push_cast; ring⟩).trans hx.symm⟩)
    exact ⟨q.1, congrArg e (Prod.ext rfl (Eq.symm hq))⟩
  · rintro ⟨s, rfl⟩
    rw [heF]
    exact Circle.exp_eq_exp.2 ⟨-1, by rw [hvneg]; push_cast; ring⟩

include hF in
/-- **The band in a clopen part of the boundary is a smooth surface**, bounded by its points over
the ends of the arc. -/
theorem exists_smoothModel_boundaryBand {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 4)
    (hreg : ∀ c, c = a ∨ c = 1 - a → ∀ x, F x = Circle.exp (2 * π * c) →
      ∃ X : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0)
    {C : Set M} (hC : C ⊆ (𝓡∂ 3).boundary M) (hcl : IsClosed C)
    (hrest : IsClosed ((𝓡∂ 3).boundary M \ C)) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
      (θ : S ≃ₜ ↥(C ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a (1 - a)))),
      ∀ s, s ∈ (𝓡∂ 2).boundary S ↔
        F (θ s) = Circle.exp (2 * π * a) ∨ F (θ s) = Circle.exp (2 * π * (1 - a)) := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := Manifold.BoundaryChart.isManifold_boundary 3 M
  have hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : (𝓡∂ 3).boundary M → M) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 3) cs hcs
  -- the rotated map, whose imaginary part is the cosine
  set G : M → Circle := fun y => F y * Circle.exp (π / 2) with hGdef
  have hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G y : ℂ) := contMDiff_mul hF contMDiff_const
  have hGre : ∀ y, (G y : ℂ).re = -(F y : ℂ).im ∧ (G y : ℂ).im = (F y : ℂ).re := fun y => by
    constructor
    · simp [hGdef, Circle.coe_exp]
    · simp [hGdef, Circle.coe_exp]
  let f : (𝓡∂ 3).boundary M → ℝ := fun y => -(G y : ℂ).im
  have him : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun y => (G y : ℂ).im := contMDiff_im hG
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := (him.comp hj).neg
  set t₀ := -Real.cos (2 * π * a)
  have hmem : ∀ y : (𝓡∂ 3).boundary M, t₀ ≤ f y ↔
      (y : M) ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a (1 - a)) := fun y => by
    rw [mem_preimage, mem_arc_iff_re_le ha.le (by linarith), ← (hGre y).2]
    exact neg_le_neg_iff
  have hfreg : ∀ y, f y = t₀ → fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) y).symm)
      (chartAt (EuclideanSpace ℝ (Fin 2)) y y) ≠ 0 := by
    intro y hy h0
    have hre : (F y : ℂ).re = Real.cos (2 * π * a) := by
      rw [← (hGre y).2]
      exact neg_inj.1 hy
    obtain ⟨t, ht, htF⟩ := (hmem y).1 hy.ge
    have hcc : Real.cos (2 * π * t) = Real.cos (2 * π * a) := by
      rw [← hre, ← htF, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have hend : t = a ∨ t = 1 - a := by
      rcases le_total t (1 / 2) with h2 | h2
      · left
        have := Real.injOn_cos ⟨by nlinarith [pi_pos, ht.1], by nlinarith [pi_pos]⟩
          ⟨by positivity, by nlinarith [pi_pos]⟩ hcc
        exact mul_left_cancel₀ (by positivity) this
      · right
        rw [← Real.cos_two_pi_sub (2 * π * t)] at hcc
        have := Real.injOn_cos ⟨by nlinarith [pi_pos, ht.2], by nlinarith [pi_pos]⟩
          ⟨by positivity, by nlinarith [pi_pos]⟩ hcc
        nlinarith [pi_pos]
    obtain ⟨X, hX0, hX⟩ := hreg t hend y htF.symm
    have hsp : angularSpeed (𝓡∂ 3) G y X = angularSpeed (𝓡∂ 3) F y X := by
      rw [hGdef, angularSpeed_mul (hF.of_le (by simp)) contMDiff_const, angularSpeed_const,
        add_zero]
    have himne : (G y : ℂ).re ≠ 0 := by
      rw [(hGre y).1, ← htF, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, neg_ne_zero]
      rcases hend with rfl | rfl
      · exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
      · rw [mul_sub, mul_one, Real.sin_two_pi_sub, neg_ne_zero]
        exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
    have hd : realDifferential (𝓡∂ 3) (fun z => (G z : ℂ).im) (y : M) X ≠ 0 := by
      rw [← re_mul_angularSpeed hG, hsp]
      exact mul_ne_zero himne hX
    apply hd
    have hfd : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f y = 0 := by
      rw [((hf y).mdifferentiableAt (by simp)).mfderiv]
      simp [writtenInExtChartAt, extChartAt, fderivWithin_univ, chartAt_self_eq]
      exact h0
    have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f y = -((mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
        (fun z => (G z : ℂ).im) (y : M)).comp (mfderiv (𝓡 2) (𝓡∂ 3) Subtype.val y)) :=
      (((him (y : M)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        ((hj y).mdifferentiableAt (by simp)).hasMFDerivAt).neg.mfderiv
    have h1 := DFunLike.congr_fun (hfd.symm.trans hcomp) (Manifold.BoundaryStatement.dropZero 3 X)
    have h2 : (0 : ℝ) = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun z => (G z : ℂ).im) (y : M)
        (mfderiv (𝓡 2) (𝓡∂ 3) Subtype.val y (Manifold.BoundaryStatement.dropZero 3 X)) :=
      neg_eq_zero.1 h1.symm |>.symm
    rw [Manifold.BoundaryChart.mfderiv_subtypeVal cs hcs y,
      Manifold.BoundaryChartChange.insertZero_dropZero_of_apply_zero (hX0 y.2)] at h2
    exact h2.symm
  -- half charts in the clopen part
  let O : Set ((𝓡∂ 3).boundary M) := Subtype.val ⁻¹' C
  have hO : IsOpen O := by
    rw [show O = (Subtype.val ⁻¹' ((𝓡∂ 3).boundary M \ C))ᶜ by
      ext y
      simp [O]]
    exact (hrest.preimage continuous_subtype_val).isOpen_compl
  set L : Set ((𝓡∂ 3).boundary M) := {y | t₀ ≤ f y} ∩ O
  obtain ⟨csL, hL, -⟩ := Canon.exists_isManifold_of_halfCharts (n := 2) (L := L)
    fun y hy => by
      obtain ⟨c, hyc, hcO, hc, hc', hiff⟩ := Canon.exists_halfChart_superlevel hf
        (t := t₀) (fun z hz => ⟨z, mem_chart_source _ z, hfreg z hz⟩) hy.1 hO hy.2
      exact ⟨c, hyc, hc, hc', fun z hz => ⟨fun h => (hiff z hz).1 h.1,
        fun h => ⟨(hiff z hz).2 h, hcO hz⟩⟩⟩
  set W := F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a (1 - a))
  let θ : ↥L ≃ₜ ↥(C ∩ W) :=
    { toFun := fun y => ⟨y.1, y.2.2, (hmem y.1).1 y.2.1⟩
      invFun := fun x => ⟨⟨x, hC x.2.1⟩, (hmem _).2 x.2.2, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hWc : IsClosed W :=
    ((isCompact_Icc.image (by fun_prop)).isClosed).preimage F.continuous
  have : CompactSpace ↥(C ∩ W) := isCompact_iff_compactSpace.1 (hcl.inter hWc).isCompact
  refine ⟨↥L, inferInstance, inferInstance, θ.symm.compactSpace, csL, hL, θ, fun y => ?_⟩
  -- the part is open in the side of the band
  have hinc : IsOpenEmbedding fun z : ↥(C ∩ W) =>
      (⟨z, hC z.2.1, z.2.2⟩ : ↥((𝓡∂ 3).boundary M ∩ W)) := by
    refine ⟨IsEmbedding.inclusion (show C ∩ W ⊆ (𝓡∂ 3).boundary M ∩ W from
      fun z hz => ⟨hC hz.1, hz.2⟩), ?_⟩
    rw [show range (fun z : ↥(C ∩ W) => (⟨z, hC z.2.1, z.2.2⟩ : ↥((𝓡∂ 3).boundary M ∩ W))) =
      (Subtype.val ⁻¹' ((𝓡∂ 3).boundary M \ C))ᶜ by
        ext z
        constructor
        · rintro ⟨u, rfl⟩ hz
          exact (mem_preimage.1 hz).2 u.2.1
        · intro hz
          have hzC : (z : M) ∈ C := not_not.1 fun h => hz (mem_preimage.2 ⟨z.2.1, h⟩)
          exact ⟨⟨z, hzC, z.2.2⟩, rfl⟩]
    exact (hrest.preimage continuous_subtype_val).isOpen_compl
  rw [← Canon.manifoldBoundary_eq_boundary (M := ↥L),
    ← θ.injective.mem_set_image (s := Canon.manifoldBoundary 2 ↥L),
    Canon.image_manifoldBoundary, ← Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hinc]
  exact mem_manifoldBoundary_side_iff hF (by linarith) (by linarith) hreg _

end Circle
