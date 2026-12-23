/-
The two solid tori along which the zero surgeries are spliced by an infection.
-/
import Canon.Lemmas.Knot.Solvable.MeridianClass
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.TopologicalFour.InfiniteRank.Infection.Knot

/-!
# The solid tori of an infection

In the zero surgery on `R` the solid torus about the axis, `|w| > r |z|` on its open unit discs,
and in the zero surgery on `J` the new solid torus, each with a collar, so that both are openly
embedded copies of `Circle × ℂ`.

## Main results

* `TopologicalFour.InfiniteRank.Infection.exists_axisTorus`: the solid torus about the axis.
* `TopologicalFour.InfiniteRank.Infection.exists_newTorus`: the collared new solid torus and the
  meridian that gives the first homology of its complement.
* `TopologicalFour.InfiniteRank.Infection.exists_isNarrow`: narrow zero-framed tubes exist.
-/

open Set Metric Function Filter Topology Knot Knot.SphereTube
open CategoryTheory AlgebraicTopology SingularHomology
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.InfiniteRank.Infection

open CappedTube (Sphere₃ linkPoint)

variable {r : ℝ} {R J : Link (𝓡 3) Sphere₃ 1}

/-- A continuous injection of `Circle × ℂ` that carries the open balls to open sets is an open
embedding. -/
theorem isOpenEmbedding_of_isOpen_image_ball {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : Circle × ℂ → X} (hc : Continuous f) (hi : Injective f)
    (h : ∀ K : ℝ, 0 < K → IsOpen (f '' {u | ‖u.2‖ < K})) : IsOpenEmbedding f := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi fun U hU => ?_
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  set K := ‖u.2‖ + 1
  set C := ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) K) \ U with hC
  have hCc : IsCompact C := (isCompact_univ.prod (isCompact_closedBall _ _)).diff hU
  have e : f '' (U ∩ {v | ‖v.2‖ < K}) = f '' {v | ‖v.2‖ < K} \ f '' C := by
    ext x
    constructor
    · rintro ⟨v, ⟨hvU, hvK⟩, rfl⟩
      exact ⟨mem_image_of_mem f hvK, fun ⟨w, hw, e⟩ => hw.2 (hi e ▸ hvU)⟩
    · rintro ⟨⟨v, hv, rfl⟩, hn⟩
      exact ⟨v, ⟨by_contra fun hvU => hn (mem_image_of_mem f ⟨⟨mem_univ _,
        mem_closedBall_zero_iff.2 (le_of_lt hv)⟩, hvU⟩), hv⟩, rfl⟩
  have ho : IsOpen (f '' (U ∩ {v | ‖v.2‖ < K})) :=
    e ▸ (h K (by positivity)).sdiff (hCc.image hc).isClosed
  exact mem_of_superset (ho.mem_nhds ⟨u, ⟨hu, lt_add_one ‖u.2‖⟩, rfl⟩)
    (image_mono inter_subset_left)

/-- The radial profile of the solid torus about the axis, `y ↦ √2 y / (r √(1 + |y|²))`. -/
def axisProfile (r : ℝ) (y : ℂ) : ℂ := (√2 / r / √(1 + ‖y‖ ^ 2)) • y

/-- The modulus of the profile. -/
theorem norm_axisProfile (hr : 0 < r) (y : ℂ) :
    ‖axisProfile r y‖ = √2 / r * (‖y‖ / √(1 + ‖y‖ ^ 2)) := by
  rw [axisProfile, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  ring

/-- The profile has values in the open disc of radius `√2 / r`. -/
theorem norm_axisProfile_lt (hr : 0 < r) (y : ℂ) : ‖axisProfile r y‖ < √2 / r := by
  rw [norm_axisProfile hr]
  refine mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 ?_)
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- On the unit circle the profile is multiplication by `1 / r`. -/
theorem axisProfile_of_norm_eq_one (r : ℝ) {y : ℂ} (hy : ‖y‖ = 1) :
    axisProfile r y = r⁻¹ • y := by
  rw [axisProfile, hy, one_pow, show (1 : ℝ) + 1 = 2 by norm_num]
  congr 1
  field_simp

/-- The profile carries discs about the origin onto discs about the origin. -/
theorem norm_axisProfile_lt_iff (hr : 0 < r) {y : ℂ} {K : ℝ} (hK : 0 ≤ K) :
    ‖axisProfile r y‖ < √2 / r * (K / √(1 + K ^ 2)) ↔ ‖y‖ < K := by
  rw [norm_axisProfile hr, mul_lt_mul_iff_of_pos_left (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity),
    ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← pow_lt_pow_iff_left₀ (norm_nonneg y) hK two_ne_zero]
  constructor <;> intro h <;> nlinarith

/-- The profile is injective. -/
theorem injective_axisProfile (hr : 0 < r) : Injective (axisProfile r) := by
  intro a b h
  have hn : ‖a‖ = ‖b‖ := by
    rcases lt_trichotomy ‖a‖ ‖b‖ with h' | h' | h'
    · exact absurd (congrArg (‖·‖) h) (((norm_axisProfile_lt_iff hr (norm_nonneg b)).2 h').trans_eq
        (norm_axisProfile hr b).symm).ne
    · exact h'
    · exact absurd (congrArg (‖·‖) h.symm)
        (((norm_axisProfile_lt_iff hr (norm_nonneg a)).2 h').trans_eq
          (norm_axisProfile hr a).symm).ne
  rw [axisProfile, axisProfile, hn] at h
  exact smul_right_injective ℂ (by positivity) h

/-- The profile is onto the open disc of radius `√2 / r`. -/
theorem exists_axisProfile_eq (hr : 0 < r) {ζ : ℂ} (h : ‖ζ‖ < √2 / r) :
    ∃ y, axisProfile r y = ζ := by
  set c := r / √2
  have hc : 0 < c := by positivity
  have h1 : c * ‖ζ‖ < 1 := by
    calc c * ‖ζ‖ < c * (√2 / r) := mul_lt_mul_of_pos_left h hc
      _ = 1 := by simp only [c]; field_simp
  have h2 : 0 < 1 - (c * ‖ζ‖) ^ 2 := by nlinarith [mul_nonneg hc.le (norm_nonneg ζ)]
  refine ⟨(c / √(1 - (c * ‖ζ‖) ^ 2)) • ζ, ?_⟩
  have hs : √(1 + ‖(c / √(1 - (c * ‖ζ‖) ^ 2)) • ζ‖ ^ 2) = (√(1 - (c * ‖ζ‖) ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), ← sq, inv_pow, Real.sq_sqrt h2.le, mul_pow, div_pow,
      Real.sq_sqrt h2.le]
    generalize hq : (c * ‖ζ‖) ^ 2 = q at h2
    rw [mul_pow] at hq
    rw [← hq] at h2 ⊢
    field_simp
    ring
  rw [axisProfile, hs, smul_smul]
  refine (congrArg (· • ζ) ?_).trans (one_smul ℝ ζ)
  have hD : 0 < √(1 - (c * ‖ζ‖) ^ 2) := Real.sqrt_pos.2 h2
  generalize √(1 - (c * ‖ζ‖) ^ 2) = D at hD ⊢
  simp only [c]
  field_simp

/-- The profile is continuous. -/
theorem continuous_axisProfile (r : ℝ) : Continuous (axisProfile r) := by
  have : Continuous fun y : ℂ => √(1 + ‖y‖ ^ 2) := by fun_prop
  exact (continuous_const.div this fun y => by positivity).smul continuous_id

/-- The points of the solid torus about the axis are outside a narrow tube. -/
theorem linkPoint_axisProfile_notMem_range {T₁ : Tube R} (h : IsNarrow T₁ r) (hr : 0 < r)
    (φ : Circle) (y : ℂ) (p : ℝ × ℂ) : T₁ 0 p ≠ linkPoint φ (axisProfile r y) := fun e => by
  have h1 := h p
  rw [e, CappedTube.zCoord_linkPoint, CappedTube.wCoord_linkPoint, norm_smul, norm_smul,
    Circle.norm_coe, mul_one] at h1
  have h2 : r * ‖axisProfile r y‖ < √2 := by
    have := mul_lt_mul_of_pos_left (norm_axisProfile_lt hr y) hr
    rwa [mul_div_cancel₀ _ hr.ne'] at this
  have hs : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < ‖(√(1 + ‖axisProfile r y‖ ^ 2))⁻¹‖ := by
    rw [Real.norm_eq_abs]; positivity
  nlinarith [norm_nonneg (axisProfile r y)]

/-- **The solid torus about the axis** in the zero surgery on `R`. -/
theorem exists_axisTorus {T₁ : Tube R} (h : IsNarrow T₁ r) (hr : 0 < r) :
    ∃ z : C(Circle × ℂ, T₁.ZeroSurgerySpace), IsOpenEmbedding z ∧
      (∀ φ y, ∃ x : T₁.exterior, (x : Sphere₃) = linkPoint φ (axisProfile r y) ∧
        z (φ, y) = T₁.toSurgery x) ∧
      (∀ x : T₁.exterior, T₁.toSurgery x ∈ z '' {u | ‖u.2‖ < 1} ↔
        r * ‖zCoord x.1.1‖ < ‖wCoord x.1.1‖) ∧
      ∀ p, T₁.newTorus p ∉ range z := by
  have hmem : ∀ u : Circle × ℂ, linkPoint u.1 (axisProfile r u.2) ∈ T₁.exterior := by
    rintro ⟨φ, y⟩ hx
    obtain ⟨i, p, -, e⟩ := mem_iUnion.1 hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact linkPoint_axisProfile_notMem_range h hr φ y p e
  let z : C(Circle × ℂ, T₁.ZeroSurgerySpace) := ⟨fun u => T₁.toSurgery ⟨_, hmem u⟩,
    T₁.toSurgery.continuous.comp (Continuous.subtype_mk (CappedTube.continuous_linkPoint'
      continuous_fst ((continuous_axisProfile r).comp continuous_snd)) _)⟩
  have hnew : ∀ p, T₁.newTorus p ∉ range z := by
    rintro p ⟨⟨φ, y⟩, e⟩
    obtain ⟨t, ht, -⟩ := T₁.toSurgery_eq_newTorus_iff.1 e
    exact linkPoint_axisProfile_notMem_range h hr φ y _ ht.symm
  have hball : ∀ K : ℝ, 0 < K → ∀ x : T₁.exterior, T₁.toSurgery x ∈ z '' {u | ‖u.2‖ < K} ↔
      ‖zCoord x.1.1‖ < √2 / r * (K / √(1 + K ^ 2)) * ‖wCoord x.1.1‖ := by
    intro K hK x
    constructor
    · rintro ⟨⟨φ, y⟩, hy, e⟩
      obtain rfl := T₁.isClosedEmbedding_toSurgery.injective e
      show ‖zCoord (linkPoint φ (axisProfile r y)).1‖ < _
      rw [CappedTube.zCoord_linkPoint, CappedTube.wCoord_linkPoint, norm_smul, norm_smul,
        Circle.norm_coe, mul_one, mul_comm]
      exact mul_lt_mul_of_pos_right ((norm_axisProfile_lt_iff hr hK.le).2 hy)
        (by rw [Real.norm_eq_abs]; positivity)
    · intro hx
      have hw : wCoord x.1.1 ≠ 0 := fun e => by
        rw [e, norm_zero, mul_zero] at hx
        exact hx.not_ge (norm_nonneg _)
      obtain ⟨φ, hφ⟩ := CappedTube.exists_eq_linkPoint hw
      have hn : ‖‖wCoord x.1.1‖⁻¹ • zCoord x.1.1‖ < √2 / r * (K / √(1 + K ^ 2)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hw)),
          inv_mul_lt_iff₀ (norm_pos_iff.2 hw)]
        linarith
      have hlt : √2 / r * (K / √(1 + K ^ 2)) < √2 / r := by
        refine mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 ?_)
        exact Real.lt_sqrt_of_sq_lt (by linarith)
      obtain ⟨y, hy⟩ := exists_axisProfile_eq hr (hn.trans hlt)
      refine ⟨(φ, y), ?_, congrArg T₁.toSurgery (Subtype.ext ?_)⟩
      · rw [← hy] at hn
        exact (norm_axisProfile_lt_iff hr hK.le).1 hn
      · show linkPoint φ (axisProfile r y) = x.1
        rw [hy, ← hφ]
  refine ⟨z, isOpenEmbedding_of_isOpen_image_ball z.continuous ?_ ?_,
    fun φ y => ⟨⟨_, hmem (φ, y)⟩, rfl, rfl⟩, fun x => ?_, hnew⟩
  · rintro ⟨φ, y⟩ ⟨φ', y'⟩ e
    have e' : linkPoint φ (axisProfile r y) = linkPoint φ' (axisProfile r y') :=
      congrArg Subtype.val (T₁.isClosedEmbedding_toSurgery.injective e)
    have ez := congrArg (fun x : Sphere₃ => zCoord x.1) e'
    have ew := congrArg (fun x : Sphere₃ => wCoord x.1) e'
    simp only [CappedTube.zCoord_linkPoint, CappedTube.wCoord_linkPoint] at ez ew
    have hn := congrArg (‖·‖) ew
    simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs] at hn
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at hn
    rw [hn] at ez ew
    have hne : (√(1 + ‖axisProfile r y'‖ ^ 2))⁻¹ ≠ 0 := by positivity
    exact Prod.ext (Circle.ext (smul_right_injective ℂ hne ew))
      (injective_axisProfile hr (smul_right_injective ℂ hne ez))
  · intro K hK
    let A : Set T₁.exterior :=
      {x | √2 / r * (K / √(1 + K ^ 2)) * ‖wCoord x.1.1‖ ≤ ‖zCoord x.1.1‖}
    have hA : IsClosed A := isClosed_le
      (continuous_const.mul ((CappedTube.wCoord_continuous.comp continuous_subtype_val).norm))
      ((CappedTube.zCoord_continuous.comp continuous_subtype_val).norm)
    have e : z '' {u | ‖u.2‖ < K} = (T₁.toSurgery '' A ∪ range T₁.newTorus)ᶜ := by
      ext m
      constructor
      · intro hm
        rintro (⟨x, hx, rfl⟩ | ⟨p, rfl⟩)
        · exact not_lt.2 hx ((hball K hK x).1 hm)
        · exact hnew p (image_subset_range _ _ hm)
      · intro hm
        rcases T₁.surgery_cases m with ⟨x, rfl⟩ | ⟨p, rfl⟩
        · exact (hball K hK x).2 (not_le.1 fun hx => hm (Or.inl ⟨x, hx, rfl⟩))
        · exact absurd (Or.inr (mem_range_self p)) hm
    rw [e]
    exact ((T₁.isClosedEmbedding_toSurgery.isClosedMap A hA).union
      T₁.isClosedEmbedding_newTorus.isClosed_range).isOpen_compl
  · rw [hball 1 one_pos x, show √2 / r * (1 / √(1 + 1 ^ 2)) = r⁻¹ by norm_num; field_simp,
      lt_inv_mul_iff₀ hr]

/-- **The collared new solid torus** in the zero surgery on `J`, with the meridian of `J` as the
curve that gives the first homology of its complement. -/
theorem exists_newTorus (T₂ : Tube J) (hz : T₂.IsZeroFramed) :
    ∃ (z : C(Circle × ℂ, T₂.ZeroSurgerySpace)) (c : C(Circle, ↥(z '' {u | ‖u.2‖ < 1})ᶜ)),
      IsOpenEmbedding z ∧
      (∀ φ y, ∀ h : ‖y‖ ≤ 1, z (φ, y) = T₂.newTorus (⟨y, mem_closedBall_zero_iff.2 h⟩, φ)) ∧
      (∀ m, m ∈ (z '' {u | ‖u.2‖ < 1})ᶜ ↔ m ∈ range T₂.toSurgery) ∧
      (∀ u, (c u : T₂.ZeroSurgerySpace) = z (u, 1)) ∧
      Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z)) ∧
      Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c)) := by
  classical
  let D : Set (Circle × ℂ) := {u | 1 ≤ ‖u.2‖}
  have hne : ∀ u : D, u.1.2 ≠ 0 := fun u e => by
    have := u.2
    simp only [D, mem_ofPred_eq, e, norm_zero] at this
    linarith
  let dir : D → Circle := fun u => ⟨‖u.1.2‖⁻¹ • u.1.2, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne u))])⟩
  have hdir : Continuous dir := ((Continuous.inv₀ (by fun_prop : Continuous fun u : D => ‖u.1.2‖)
    fun u => norm_ne_zero_iff.2 (hne u)).smul (by fun_prop)).subtype_mk _
  have harg : ∀ u : D, Complex.arg (dir u : ℂ) = Complex.arg u.1.2 := fun u => by
    show Complex.arg (‖u.1.2‖⁻¹ • u.1.2) = _
    rw [Complex.real_smul, Complex.arg_real_mul _ (inv_pos.2 (norm_pos_iff.2 (hne u)))]
  have hext : ∀ (t : ℝ) (φ : Circle) {K : ℝ}, 1 ≤ K → T₂ 0 (t, K • (φ : ℂ)) ∈ T₂.exterior :=
    fun t φ K hK => T₂.apply_mem_exterior_iff.2 (by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hK)
  let f : Circle × ℂ → T₂.ZeroSurgerySpace := fun u =>
    if h : ‖u.2‖ ≤ 1 then T₂.newTorus (⟨u.2, mem_closedBall_zero_iff.2 h⟩, u.1)
    else T₂.toSurgery ⟨_, hext (Complex.arg u.2) u.1 (le_of_lt (not_le.1 h))⟩
  have hfin : ∀ (u : Circle × ℂ) (h : ‖u.2‖ ≤ 1),
      f u = T₂.newTorus (⟨u.2, mem_closedBall_zero_iff.2 h⟩, u.1) := fun u h => dif_pos h
  have hfout : ∀ (u : Circle × ℂ) (h : 1 ≤ ‖u.2‖),
      f u = T₂.toSurgery ⟨_, hext (Complex.arg u.2) u.1 h⟩ := by
    intro u h
    rcases h.eq_or_lt with h1 | h1
    · rw [hfin u h1.ge]
      refine (T₂.toSurgery_eq_newTorus_iff.2 ⟨Complex.arg u.2, ?_, ?_⟩).symm
      · exact congrArg (fun z => T₂ 0 (Complex.arg u.2, z))
          (show ‖u.2‖ • (u.1 : ℂ) = (u.1 : ℂ) by rw [← h1, one_smul])
      · show u.2 = _
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u.2, ← h1, Complex.ofReal_one, one_mul]
    · exact dif_neg (not_le.2 h1)
  have hfc : Continuous f := by
    have h₁ : ContinuousOn f {u | ‖u.2‖ ≤ 1} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((T₂.newTorus.continuous.comp (((continuous_snd.comp continuous_subtype_val).subtype_mk
        _).prodMk (continuous_fst.comp continuous_subtype_val)))).congr fun u => (hfin u u.2).symm
    have h₂ : ContinuousOn f D := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun u : D => T₂ 0 (Complex.arg u.1.2, ‖u.1.2‖ • (u.1.1 : ℂ)) := by
        have := (T₂.continuous_apply_int_mul_arg 0 1).comp
          (hdir.prodMk (by fun_prop : Continuous fun u : D => ‖u.1.2‖ • (u.1.1 : ℂ)))
        refine this.congr fun u => ?_
        show T₂ 0 ((1 : ℤ) * Complex.arg (dir u : ℂ), _) = _
        rw [harg, Int.cast_one, one_mul]
      exact (T₂.toSurgery.continuous.comp (hc.subtype_mk fun u =>
        hext (Complex.arg u.1.2) u.1.1 u.2)).congr fun u => (hfout u u.2).symm
    rw [continuousOn_univ.symm]
    exact (h₁.union_of_isClosed h₂ (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le continuous_const (by fun_prop))).mono fun u _ => le_total ‖u.2‖ 1
  have hball : ∀ K : ℝ, 1 ≤ K → ∀ x : T₂.exterior, T₂.toSurgery x ∈ f '' {u | ‖u.2‖ < K} ↔
      ∃ p : ℝ × ℂ, ‖p.2‖ < K ∧ T₂ 0 p = x.1 := by
    intro K hK x
    constructor
    · rintro ⟨⟨φ, y⟩, hy, e⟩
      by_cases h : ‖y‖ ≤ 1
      · rw [hfin (φ, y) h] at e
        obtain ⟨t, ht, hp⟩ := T₂.toSurgery_eq_newTorus_iff.1 e.symm
        refine ⟨(t, φ), ?_, ht.symm⟩
        have hy1 : ‖y‖ = 1 := by
          rw [show y = Complex.exp (t * Complex.I) from hp, Complex.norm_exp_ofReal_mul_I]
        show ‖(φ : ℂ)‖ < K
        rw [Circle.norm_coe, ← hy1]
        exact hy
      · rw [hfout (φ, y) (le_of_lt (not_le.1 h))] at e
        refine ⟨(Complex.arg y, ‖y‖ • (φ : ℂ)), ?_,
          congrArg Subtype.val (T₂.isClosedEmbedding_toSurgery.injective e)⟩
        show ‖‖y‖ • (φ : ℂ)‖ < K
        rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
        exact hy
    · rintro ⟨⟨t, v⟩, hv, hx⟩
      have h1 : 1 ≤ ‖v‖ := T₂.apply_mem_exterior_iff.1 (hx ▸ x.2)
      have hv0 : 0 < ‖v‖ := lt_of_lt_of_le one_pos h1
      let φ : Circle := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne'])⟩
      let y : ℂ := ‖v‖ • Complex.exp (t * Complex.I)
      have hy : ‖y‖ = ‖v‖ := by
        rw [norm_smul, norm_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨(φ, y), show ‖y‖ < K from hy ▸ hv, ?_⟩
      rw [hfout (φ, y) (hy ▸ h1 : 1 ≤ ‖y‖)]
      refine congrArg T₂.toSurgery (Subtype.ext (Eq.trans ?_ hx))
      show T₂ 0 (Complex.arg y, ‖y‖ • (φ : ℂ)) = _
      have hva : ‖y‖ • (φ : ℂ) = v := by rw [hy]; exact smul_inv_smul₀ hv0.ne' v
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (Complex.arg y) = Circle.exp t from
        Circle.ext (by
          have e := Complex.norm_mul_exp_arg_mul_I y
          rw [hy] at e
          rw [Circle.coe_exp, Circle.coe_exp]
          refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hv0.ne') (e.trans ?_)
          exact Complex.real_smul))
      rw [hva, hm, T₂.apply_add_int_mul]
  have hinner : ∀ p : closedBall (0 : ℂ) 1 × Circle, ∀ K : ℝ, 1 < K →
      T₂.newTorus p ∈ f '' {u | ‖u.2‖ < K} := fun p K hK =>
    ⟨(p.2, p.1), lt_of_le_of_lt (mem_closedBall_zero_iff.1 p.1.2) hK,
      hfin (p.2, (p.1 : ℂ)) (mem_closedBall_zero_iff.1 p.1.2)⟩
  have hinj : Injective f := by
    have case : ∀ u v : Circle × ℂ, ‖u.2‖ ≤ 1 → 1 < ‖v.2‖ → f u ≠ f v := by
      intro u v hu hv e
      rw [hfin u hu, hfout v hv.le] at e
      obtain ⟨t, ht, -⟩ := T₂.toSurgery_eq_newTorus_iff.1 e.symm
      have hd := congrArg (‖·‖) (T₂.disc_eq_of_apply_eq
        (show T₂ 0 (Complex.arg v.2, ‖v.2‖ • (v.1 : ℂ)) = T₂ 0 (Complex.arg v.2, (u.1 : ℂ)) from
          ht.trans (T₂.apply_eq_iff.2 ⟨rfl, rfl, (T₂.injective ht).2.2.choose * -1, by
            have := (T₂.injective ht).2.2.choose_spec
            push_cast
            linarith⟩)))
      simp only [norm_smul, norm_norm, Circle.norm_coe, mul_one] at hd
      linarith
    intro u v e
    rcases le_or_gt ‖u.2‖ 1 with hu | hu <;> rcases le_or_gt ‖v.2‖ 1 with hv | hv
    · rw [hfin u hu, hfin v hv] at e
      have e' := T₂.isClosedEmbedding_newTorus.injective e
      exact Prod.ext (congrArg Prod.snd e') (congrArg (fun p => (p.1 : ℂ)) e')
    · exact absurd e (case u v hu hv)
    · exact absurd e.symm (case v u hv hu)
    · rw [hfout u hu.le, hfout v hv.le] at e
      obtain ⟨-, hd, m, hm⟩ :=
        T₂.injective (congrArg Subtype.val (T₂.isClosedEmbedding_toSurgery.injective e))
      have hn : ‖u.2‖ = ‖v.2‖ := by
        have := congrArg (‖·‖) hd
        simpa [norm_smul, Circle.norm_coe] using this
      rw [hn] at hd
      refine Prod.ext (Circle.ext (smul_right_injective ℂ (by linarith) hd)) ?_
      rw [← Complex.norm_mul_exp_arg_mul_I u.2, ← Complex.norm_mul_exp_arg_mul_I v.2, hn,
        show Complex.arg u.2 = Complex.arg v.2 + m * (2 * Real.pi) by linarith]
      push_cast
      rw [add_mul, Complex.exp_add, show (m : ℂ) * (2 * Real.pi) * Complex.I =
        m * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hone : f '' {u | ‖u.2‖ < 1} = (range T₂.toSurgery)ᶜ := by
    ext m
    constructor
    · rintro ⟨⟨φ, y⟩, hy, rfl⟩ ⟨x, hx⟩
      rw [hfin (φ, y) (le_of_lt hy)] at hx
      obtain ⟨t, -, hp⟩ := T₂.toSurgery_eq_newTorus_iff.1 hx
      rw [show y = Complex.exp (t * Complex.I) from hp] at hy
      exact (lt_irrefl (1 : ℝ)) (by
        simpa [Complex.norm_exp_ofReal_mul_I] using (show ‖Complex.exp (t * Complex.I)‖ < 1 from hy))
    · intro hm
      rcases T₂.surgery_cases m with ⟨x, rfl⟩ | ⟨p, rfl⟩
      · exact absurd (mem_range_self x) hm
      · refine ⟨(p.2, p.1), lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.1.2) fun h1 => hm ?_,
          hfin (p.2, (p.1 : ℂ)) (mem_closedBall_zero_iff.1 p.1.2)⟩
        obtain ⟨t, ht⟩ := CappedTube.exists_eq_exp_of_norm_eq_one h1
        exact ⟨⟨T₂ 0 (t, (p.2 : ℂ)), T₂.apply_mem_exterior_iff.2 (Circle.norm_coe p.2).ge⟩,
          T₂.toSurgery_eq_newTorus_iff.2 ⟨t, rfl, ht⟩⟩
  have hopen : ∀ K : ℝ, 0 < K → IsOpen (f '' {u | ‖u.2‖ < K}) := by
    intro K hK
    rcases lt_or_ge 1 K with hK1 | hK1
    · let A : Set T₂.exterior := {x | x.1 ∉ T₂ 0 '' (univ ×ˢ ball (0 : ℂ) K)}
      have hA : IsClosed A :=
        (T₂.isOpenMap 0 _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.preimage
          continuous_subtype_val
      have e : f '' {u | ‖u.2‖ < K} = (T₂.toSurgery '' A)ᶜ := by
        ext m
        constructor
        · rintro hm ⟨x, hx, rfl⟩
          obtain ⟨p, hp, e⟩ := (hball K hK1.le x).1 hm
          exact hx ⟨p, ⟨mem_univ _, mem_ball_zero_iff.2 hp⟩, e⟩
        · intro hm
          rcases T₂.surgery_cases m with ⟨x, rfl⟩ | ⟨p, rfl⟩
          · obtain ⟨p, ⟨-, hp⟩, e⟩ := not_not.1 fun hx => hm ⟨x, hx, rfl⟩
            exact (hball K hK1.le x).2 ⟨p, mem_ball_zero_iff.1 hp, e⟩
          · exact hinner p K hK1
      rw [e]
      exact (T₂.isClosedEmbedding_toSurgery.isClosedMap A hA).isOpen_compl
    · let C : Set (closedBall (0 : ℂ) 1 × Circle) := {p | K ≤ ‖(p.1 : ℂ)‖}
      have hC : IsClosed C := isClosed_le continuous_const (by fun_prop)
      have e : f '' {u | ‖u.2‖ < K} = (range T₂.toSurgery ∪ T₂.newTorus '' C)ᶜ := by
        rw [compl_union, ← hone]
        ext m
        constructor
        · rintro ⟨u, hu, rfl⟩
          refine ⟨⟨u, lt_of_lt_of_le hu hK1, rfl⟩, fun ⟨p, hp, e⟩ => ?_⟩
          rw [hfin u (le_of_lt (lt_of_lt_of_le hu hK1))] at e
          obtain rfl := T₂.isClosedEmbedding_newTorus.injective e
          exact not_lt.2 hp (show ‖u.2‖ < K from hu)
        · rintro ⟨⟨u, hu, rfl⟩, hn⟩
          exact ⟨u, show ‖u.2‖ < K from not_le.1 fun h => hn ⟨(⟨u.2, _⟩, u.1), h,
            (hfin u (le_of_lt hu)).symm⟩, rfl⟩
      rw [e]
      exact (T₂.isClosedEmbedding_toSurgery.isClosed_range.union
        (T₂.isClosedEmbedding_newTorus.isClosedMap C hC)).isOpen_compl
  let μ : C(Circle, T₂.exterior) := ⟨fun u => ⟨T₂ 0 (0, (u : ℂ)),
    T₂.apply_mem_exterior_iff.2 (Circle.norm_coe u).ge⟩,
    ((T₂.continuous 0).comp (by fun_prop)).subtype_mk _⟩
  have hzμ : ∀ u : Circle, f (u, 1) = T₂.toSurgery (μ u) := fun u => by
    rw [hfout (u, 1) (le_of_eq norm_one.symm)]
    refine congrArg T₂.toSurgery (Subtype.ext ?_)
    show T₂ 0 (Complex.arg (1 : ℂ), ‖(1 : ℂ)‖ • (u : ℂ)) = T₂ 0 (0, (u : ℂ))
    rw [Complex.arg_one, norm_one, one_smul]
  let z : C(Circle × ℂ, T₂.ZeroSurgerySpace) := ⟨f, hfc⟩
  have hcompl : (z '' {u | ‖u.2‖ < 1})ᶜ = range T₂.toSurgery := by
    show (f '' _)ᶜ = _
    rw [hone, compl_compl]
  let k : C(T₂.exterior, ↥(z '' {u | ‖u.2‖ < 1})ᶜ) :=
    ⟨fun x => ⟨T₂.toSurgery x, hcompl ▸ mem_range_self x⟩, T₂.toSurgery.continuous.subtype_mk _⟩
  have hμbij : Bijective (integralH1.map (T₂.toSurgery.comp μ)) := by
    have hvia : Manifold3.IsDehnSurgeryVia T₂ (fun _ => 0) (fun _ => 1) T₂.toSurgery
        (fun _ => T₂.newTorus) := by
      refine ⟨fun _ u => T₂.framingTorus (u, 1), fun i u => ?_, ?_⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
        rw [T₂.framingTorus_exp, Manifold3.tubeCurve_exp]
        simp
      · have h := Manifold3.isDehnFillingGluing_gluedSpace_of_unique (ι := Fin 1)
          T₂.isClosedEmbedding_framingTorus
        rwa [show (fun _ : Fin 1 => range T₂.framingTorus) =
          fun i => Subtype.val ⁻¹' T₂.boundaryTorus i from funext fun i => by
            rw [Subsingleton.elim i 0, T₂.range_framingTorus]] at h
    exact hvia.bijective_map_meridian T₂.isDehnSurgery_zeroSurgerySpace hz μ (fun u => rfl)
      (T₂.toSurgery.comp μ) fun _ => rfl
  refine ⟨z, k.comp μ, isOpenEmbedding_of_isOpen_image_ball hfc hinj hopen,
    fun φ y h => hfin (φ, y) h, fun m => by rw [hcompl], fun u => (hzμ u).symm,
    integralH1.bijective_map_of_circle_prod z ?_, ?_⟩
  · rwa [show z.comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const _ 1)) =
      T₂.toSurgery.comp μ from ContinuousMap.ext hzμ]
  · refine integralH1.bijective_map_of_surjective_of_comp (c := k.comp μ)
      ⟨Subtype.val, continuous_subtype_val⟩ ?_ hμbij
    rw [integralH1.map_comp, LinearMap.coe_comp]
    refine Surjective.comp ?_ (T₂.surjective_map_meridian_exterior μ fun u => rfl)
    let ψ := T₂.isClosedEmbedding_toSurgery.isEmbedding.toHomeomorph
    let k' : C(↥(z '' {u | ‖u.2‖ < 1})ᶜ, T₂.exterior) :=
      ⟨fun m => ψ.symm ⟨m.1, hcompl ▸ m.2⟩, ψ.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)⟩
    refine integralH1.surjective_map_of_comp_homotopic_id (g := k') ?_
    rw [show k.comp k' = ContinuousMap.id _ from ContinuousMap.ext fun m => by
      apply Subtype.ext
      have h := congrArg Subtype.val (ψ.apply_symm_apply ⟨m.1, hcompl ▸ m.2⟩)
      exact h]

/-- **Narrow zero-framed tubes exist** for every knot off the axis. -/
theorem exists_isNarrow (T : Tube R) (hz : T.IsZeroFramed) (hR : ∀ t, zCoord (R 0 t).1 ≠ 0) :
    ∃ (r : ℝ) (T₁ : Tube R), 0 < r ∧ T₁.IsZeroFramed ∧ IsNarrow T₁ r := by
  have hcz : Continuous fun p : ℝ × ℂ => zCoord (T 0 p).1 :=
    CappedTube.zCoord_continuous.comp (T.continuous 0)
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_singleton (x := (0 : ℂ))) (isOpen_ne_fun hcz continuous_const)
    (fun p (hp : p ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({(0 : ℂ)} : Set ℂ)) => by
      obtain ⟨t, w⟩ := p
      obtain rfl : w = 0 := hp.2
      show zCoord (T 0 (t, 0)).1 ≠ 0
      rw [T.core]
      exact hR t)
  obtain ⟨ε, hε, hεv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (hv0 rfl))
  let s : ℝ := (ε ^ 2)⁻¹
  have hs : 0 < s := by positivity
  set T₁ := T.squeeze (fun _ => s) (fun _ => hs.le)
  have hball : ∀ w : ℂ, ‖Knot.radialShrink s w‖ ≤ ε := fun w => by
    have h := Knot.mul_normSq_radialShrink_lt hs.le w
    rw [← Complex.sq_norm] at h
    simp only [s] at h
    rw [inv_mul_lt_iff₀ (by positivity), mul_one] at h
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 hε.le h)
  have hC : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) ε) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hne : ∀ p ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) ε,
      zCoord (T 0 p).1 ≠ 0 := fun p hp => huv ⟨hu hp.1, hεv hp.2⟩
  obtain ⟨B, hB⟩ := hC.bddAbove_image (f := fun p => ‖wCoord (T 0 p).1‖ / ‖zCoord (T 0 p).1‖)
    (((CappedTube.wCoord_continuous.comp (T.continuous 0)).norm.continuousOn).div
      hcz.norm.continuousOn fun p hp => norm_ne_zero_iff.2 (hne p hp))
  refine ⟨2 * max B 0 + 2, T₁, by positivity,
    (T.isZeroFramed_squeeze_iff _ _).2 hz, fun p => ?_⟩
  obtain ⟨t, w⟩ := p
  have hper : Periodic (fun x => T 0 (x, Knot.radialShrink s w)) (2 * Real.pi) := fun x =>
    T.periodic 0 x _
  obtain ⟨t', ht', e⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
  have hp : (t', Knot.radialShrink s w) ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) ε :=
    ⟨Ico_subset_Icc_self ht', mem_closedBall_zero_iff.2 (hball w)⟩
  rw [show T₁ 0 (t, w) = T 0 (t', Knot.radialShrink s w) from e]
  have hz0 := norm_pos_iff.2 (hne _ hp)
  have h := hB (mem_image_of_mem _ hp)
  rw [div_le_iff₀ hz0] at h
  nlinarith [le_max_left B 0]

end TopologicalFour.InfiniteRank.Infection
