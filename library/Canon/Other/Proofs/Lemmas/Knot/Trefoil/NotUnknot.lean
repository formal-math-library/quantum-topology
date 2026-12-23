import Canon.Other.Proofs.Lemmas.Knot.Trefoil.Curve
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Group
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Topology.CubicCovering
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The trefoil is not an unknot

On the complement of the trefoil the cubic `X³ - 3zX + 2w`, in rescaled coordinates `(z, w)` of
`ℂ²`, has three simple roots. A loop with `w = 0` fixes one root and exchanges two, and a
conjugate of a loop with `z = 0` moves them all cyclically, so these loops do not commute, whereas
all loops in the complement of a great circle do.
-/

noncomputable section

open scoped unitInterval Real
open Topology
open Complex (exp)

namespace Canon.KnotExample

open SphereThree

/-- The rescaled coordinates `(5/4 z, 5/3 w)` on the sphere in `ℂ²`. -/
def trefoilCoord (q : SphereThree) : ℂ × ℂ :=
  (5 / 4 * ((q.1 0 : ℂ) + (q.1 1 : ℂ) * Complex.I), 5 / 3 * ((q.1 2 : ℂ) + (q.1 3 : ℂ) * Complex.I))

lemma continuous_trefoilCoord : Continuous trefoilCoord := by
  unfold trefoilCoord; fun_prop

lemma trefoilCoord_trefoilPoint (t : ℝ) :
    trefoilCoord (trefoilPoint t) =
      (exp ((2 * π * t : ℝ) * Complex.I) ^ 2, exp ((2 * π * t : ℝ) * Complex.I) ^ 3) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  refine Prod.ext ?_ ?_
  · simp only [trefoilCoord]
    rw [show ((2 : ℕ) : ℂ) * ((2 * π * t : ℝ) * Complex.I) = ((2 * π * (2 * t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [trefoilPoint, mk']
    ring
  · simp only [trefoilCoord]
    rw [show ((3 : ℕ) : ℂ) * ((2 * π * t : ℝ) * Complex.I) = ((2 * π * (3 * t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [trefoilPoint, mk']
    ring

lemma mem_sphereImage_iff (q : SphereThree) :
    q ∈ trefoilKnot.sphereImage ↔ trefoilCoord q ∈ cuspCurve := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hp
    exact ⟨_, ((congrArg trefoilCoord (toSphereThree_trefoilCurve t)).trans
      (trefoilCoord_trefoilPoint t)).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    simp only [trefoilCoord] at h1 h2
    have n1 : Complex.normSq x ^ 2 = 25 / 16 * (q.1 0 ^ 2 + q.1 1 ^ 2) := by
      rw [← map_pow, h1, map_mul, Complex.normSq_add_mul_I]
      norm_num [Complex.normSq_apply]
    have n2 : Complex.normSq x ^ 3 = 25 / 9 * (q.1 2 ^ 2 + q.1 3 ^ 2) := by
      rw [← map_pow, h2, map_mul, Complex.normSq_add_mul_I]
      norm_num [Complex.normSq_apply]
    have hu : Complex.normSq x = 1 := by
      have hs := sq_sum_eq_one q
      have h0 := Complex.normSq_nonneg x
      have hf : (Complex.normSq x - 1) *
          (9 * Complex.normSq x ^ 2 + 25 * Complex.normSq x + 25) = 0 := by
        linear_combination 16 * n1 + 9 * n2 + 25 * hs
      rcases mul_eq_zero.1 hf with h | h
      · linarith
      · nlinarith [sq_nonneg (Complex.normSq x)]
    have hn : ‖x‖ = 1 := by rw [Complex.norm_def, hu, Real.sqrt_one]
    have hx' : exp ((x.arg : ℂ) * Complex.I) = x := by
      have := Complex.norm_mul_exp_arg_mul_I x
      rwa [hn, Complex.ofReal_one, one_mul] at this
    have hp : trefoilCoord q = trefoilCoord (trefoilPoint (x.arg / (2 * π))) := by
      rw [trefoilCoord_trefoilPoint,
        show (2 * π * (x.arg / (2 * π)) : ℝ) = x.arg by field_simp, hx']
      exact hx.symm
    rw [show q = trefoilPoint (x.arg / (2 * π)) from ?_]
    · exact mem_sphereImage_trefoilKnot _
    · simp [trefoilCoord, Complex.ext_iff] at hp
      ext j
      fin_cases j <;> simp [hp]

/-- The complement of the trefoil in the sphere. -/
abbrev TrefoilComplement : Type := ↥(trefoilKnot.sphereImage)ᶜ

/-- The rescaled coordinates, as a map to the complement of the cuspidal curve. -/
def trefoilComplementMap : C(TrefoilComplement, ↥cuspCurveᶜ) :=
  ⟨fun q => ⟨trefoilCoord q.1, fun h => q.2 ((mem_sphereImage_iff _).2 h)⟩,
    (continuous_trefoilCoord.comp continuous_subtype_val).subtype_mk _⟩

/-- The point of the sphere with given complex coordinates. -/
def complexPoint (z w : ℂ) (h : Complex.normSq z + Complex.normSq w = 1) : SphereThree :=
  mk' !₂[z.re, z.im, w.re, w.im] (by
    simp only [Complex.normSq_apply] at h
    simp only [Matrix.cons_val]
    linear_combination h)

lemma trefoilCoord_complexPoint (z w : ℂ) (h : Complex.normSq z + Complex.normSq w = 1) :
    trefoilCoord (complexPoint z w h) = (5 / 4 * z, 5 / 3 * w) := by
  simp [trefoilCoord, complexPoint, mk', Complex.re_add_im]

/-- The point of the complement with given complex coordinates. -/
def complementPoint (z w : ℂ) (h : Complex.normSq z + Complex.normSq w = 1)
    (h' : ((5 / 4 * z, 5 / 3 * w) : ℂ × ℂ) ∉ cuspCurve) : TrefoilComplement :=
  ⟨complexPoint z w h, fun hm => h' (trefoilCoord_complexPoint z w h ▸
    (mem_sphereImage_iff _).1 hm)⟩

/-- A path in the complement given by its complex coordinates. -/
def complementPath {a b : TrefoilComplement} (z w : I → ℂ) (hz : Continuous z) (hw : Continuous w)
    (h : ∀ s, Complex.normSq (z s) + Complex.normSq (w s) = 1)
    (h' : ∀ s, ((5 / 4 * z s, 5 / 3 * w s) : ℂ × ℂ) ∉ cuspCurve)
    (h0 : complementPoint (z 0) (w 0) (h 0) (h' 0) = a)
    (h1 : complementPoint (z 1) (w 1) (h 1) (h' 1) = b) : Path a b where
  toFun s := complementPoint (z s) (w s) (h s) (h' s)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _) _
    fin_cases i <;> simp <;> fun_prop
  source' := h0
  target' := h1

lemma notMem_cusp_horizontal {z : ℂ} (hz : z ≠ 0) :
    ((5 / 4 * z, 5 / 3 * 0) : ℂ × ℂ) ∉ cuspCurve := by
  rintro ⟨x, hx⟩
  simp at hx
  obtain ⟨h1, h2⟩ := hx
  simp [h2, hz] at h1

lemma notMem_cusp_vertical {w : ℂ} (hw : w ≠ 0) :
    ((5 / 4 * 0, 5 / 3 * w) : ℂ × ℂ) ∉ cuspCurve := by
  rintro ⟨x, hx⟩
  simp at hx
  obtain ⟨h1, h2⟩ := hx
  simp [h1, hw] at h2

/-- The point `(1, 0)`. -/
def horizontalBase : TrefoilComplement :=
  complementPoint 1 0 (by simp) (notMem_cusp_horizontal one_ne_zero)

/-- The point `(0, i)`. -/
def verticalBase : TrefoilComplement :=
  complementPoint 0 Complex.I (by simp) (notMem_cusp_vertical Complex.I_ne_zero)

lemma normSq_exp_I (θ : ℝ) : Complex.normSq (exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- The loop in which `z` turns once and `w` vanishes. -/
def horizontalLoop : Path horizontalBase horizontalBase :=
  complementPath (fun s => exp (((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I)) (fun _ => 0) (by fun_prop)
    continuous_const (fun s => by rw [normSq_exp_I, map_zero, add_zero])
    (fun _ => notMem_cusp_horizontal (Complex.exp_ne_zero _))
    (by simp [horizontalBase]) (by simp [horizontalBase])

/-- The loop in which `z` vanishes and `w` turns once. -/
def verticalLoop : Path verticalBase verticalBase :=
  complementPath (fun _ => 0) (fun s => Complex.I * exp (((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I))
    continuous_const (by fun_prop)
    (fun s => by rw [map_mul, Complex.normSq_I, one_mul, normSq_exp_I, map_zero, zero_add])
    (fun _ => notMem_cusp_vertical (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)))
    (by simp [verticalBase]) (by simp [verticalBase])

/-- The path `(cos u, i sin u)` from one base point to the other. -/
def baseArc : Path horizontalBase verticalBase :=
  complementPath (fun s => (Real.cos (π / 2 * s) : ℂ)) (fun s => Complex.I * (Real.sin (π / 2 * s) : ℂ))
    (by fun_prop) (by fun_prop)
    (fun s => by
      rw [map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
      linear_combination Real.sin_sq_add_cos_sq (π / 2 * s))
    (fun s => by
      rintro ⟨x, hx⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
      simp only at h1 h2
      have h : ((5 / 4 * Real.cos (π / 2 * s)) ^ 3 + (5 / 3 * Real.sin (π / 2 * s)) ^ 2 : ℝ) =
          (0 : ℂ) := by
        push_cast at h1 h2 ⊢
        have h6 : (x ^ 2) ^ 3 = (x ^ 3) ^ 2 := by ring
        rw [h1, h2] at h6
        linear_combination h6 + (25 / 9 * Complex.sin (π / 2 * s) ^ 2) * Complex.I_sq
      have h' : (5 / 4 * Real.cos (π / 2 * s)) ^ 3 + (5 / 3 * Real.sin (π / 2 * s)) ^ 2 = 0 := by
        exact_mod_cast h
      have hc : 0 ≤ Real.cos (π / 2 * s) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [s.2.1, Real.pi_pos],
          by nlinarith [s.2.2, Real.pi_pos]⟩
      have hs := Real.sin_sq_add_cos_sq (π / 2 * s)
      have hc3 : 0 ≤ Real.cos (π / 2 * s) ^ 3 := pow_nonneg hc 3
      have hs0 : Real.sin (π / 2 * s) ^ 2 = 0 := by
        nlinarith [sq_nonneg (Real.sin (π / 2 * s))]
      have hc0 : Real.cos (π / 2 * s) ^ 3 = 0 := by nlinarith
      rw [pow_eq_zero_iff three_ne_zero] at hc0
      rw [hs0, hc0] at hs
      norm_num at hs)
    (by simp [horizontalBase]) (by simp [verticalBase])

/-- The covering of the complement of the cuspidal curve by the roots of the cubic. -/
abbrev cubicCover : ↥(cubicMap ⁻¹' cuspCurveᶜ) → ↥cuspCurveᶜ :=
  cuspCurveᶜ.restrictPreimage cubicMap

lemma isCoveringMap_cubicCover : IsCoveringMap cubicCover :=
  isCoveringMapOn_cubicMap.isCoveringMap_restrictPreimage

/-- The permutation of the roots along a path in the complement of the trefoil. -/
def transport {a b : TrefoilComplement} (p : Path a b)
    (e : cubicCover ⁻¹' {trefoilComplementMap a}) : cubicCover ⁻¹' {trefoilComplementMap b} :=
  isCoveringMap_cubicCover.monodromy
    (.mk (p.map trefoilComplementMap.continuous)) e

lemma transport_trans {a b c : TrefoilComplement} (p : Path a b) (q : Path b c)
    (e : cubicCover ⁻¹' {trefoilComplementMap a}) :
    transport (p.trans q) e = transport q (transport p e) := by
  unfold transport
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
  exact isCoveringMap_cubicCover.monodromy_trans_apply _ _ e

lemma transport_congr {a b : TrefoilComplement} {p q : Path a b} (h : p.Homotopic q)
    (e : cubicCover ⁻¹' {trefoilComplementMap a}) : transport p e = transport q e := by
  unfold transport
  rw [Path.Homotopic.Quotient.eq.2 (h.map trefoilComplementMap)]

lemma transport_refl (a : TrefoilComplement) (e : cubicCover ⁻¹' {trefoilComplementMap a}) :
    transport (Path.refl a) e = e :=
  congrFun isCoveringMap_cubicCover.monodromy_refl e

/-- The transport of a root is read off from a lift. -/
lemma coe_transport {a b : TrefoilComplement} (p : Path a b)
    (e : cubicCover ⁻¹' {trefoilComplementMap a}) (L : I → ℂ × ℂ) (hL : Continuous L)
    (h : ∀ s, cubicMap (L s) = trefoilCoord (p s).1) (h0 : L 0 = e.1.1) :
    (transport p e).1.1 = L 1 := by
  have hm : ∀ s, L s ∈ cubicMap ⁻¹' cuspCurveᶜ := fun s => by
    rw [Set.mem_preimage, h]
    exact fun hc => (p s).2 ((mem_sphereImage_iff _).2 hc)
  let Γ : C(I, ↥(cubicMap ⁻¹' cuspCurveᶜ)) :=
    ⟨fun s => ⟨L s, hm s⟩, hL.subtype_mk _⟩
  have hΓ := (isCoveringMap_cubicCover.eq_liftPath_iff'
    (γ := ((p.map trefoilComplementMap.continuous : Path _ _) : C(I, ↥cuspCurveᶜ))) (e := e.1)
    ((p.map trefoilComplementMap.continuous).source.trans e.2.symm) (Γ := Γ)).2
      ⟨funext fun s => Subtype.ext (h s), Subtype.ext h0⟩
  show (isCoveringMap_cubicCover.liftPath _ _ _ 1).1 = L 1
  rw [← hΓ]
  rfl

lemma cubicMap_coe {a : TrefoilComplement} (e : cubicCover ⁻¹' {trefoilComplementMap a}) :
    cubicMap e.1.1 = trefoilCoord a.1 :=
  congrArg Subtype.val e.2

lemma trefoilCoord_horizontalBase : trefoilCoord horizontalBase.1 = (5 / 4, 0) := by
  refine (trefoilCoord_complexPoint 1 0 (by simp)).trans ?_
  simp

lemma trefoilCoord_verticalBase : trefoilCoord verticalBase.1 = (0, 5 / 3 * Complex.I) := by
  refine (trefoilCoord_complexPoint 0 Complex.I (by simp)).trans ?_
  simp

lemma trefoilCoord_horizontalLoop (s : I) :
    trefoilCoord (horizontalLoop s).1 =
      (5 / 4 * exp (((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I), 5 / 3 * 0) :=
  trefoilCoord_complexPoint _ _ (by rw [normSq_exp_I, map_zero, add_zero])

lemma trefoilCoord_verticalLoop (s : I) :
    trefoilCoord (verticalLoop s).1 =
      (5 / 4 * 0, 5 / 3 * (Complex.I * exp (((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I))) :=
  trefoilCoord_complexPoint _ _
    (by rw [map_mul, Complex.normSq_I, one_mul, normSq_exp_I, map_zero, zero_add])

lemma transport_horizontalLoop (e : cubicCover ⁻¹' {trefoilComplementMap horizontalBase}) :
    (transport horizontalLoop e).1.1.1 = -e.1.1.1 := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1
    ((cubicMap_coe e).trans trefoilCoord_horizontalBase)
  simp only [cubicMap] at h1 h2
  have key := coe_transport horizontalLoop e
    (fun s => (e.1.1.1 * exp (((π * (s : ℝ) : ℝ) : ℂ) * Complex.I),
      5 / 4 * exp (((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I))) (by fun_prop) (fun s => ?_) ?_
  · rw [key]
    simp [Complex.exp_pi_mul_I]
  · rw [trefoilCoord_horizontalLoop]
    have hd : exp (((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I) = exp (((π * (s : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2 := by
      rw [← Complex.exp_nat_mul]
      push_cast
      ring_nf
    simp only [cubicMap, hd, mul_zero]
    refine Prod.ext rfl ?_
    simp only
    rw [h1] at h2
    linear_combination exp (((π * (s : ℝ) : ℝ) : ℂ) * Complex.I) ^ 3 * h2
  · refine Prod.ext ?_ ?_ <;> simp [h1]

lemma transport_verticalLoop (e : cubicCover ⁻¹' {trefoilComplementMap verticalBase}) :
    transport verticalLoop e ≠ e := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1
    ((cubicMap_coe e).trans trefoilCoord_verticalBase)
  simp only [cubicMap] at h1 h2
  rw [h1] at h2
  have hx : e.1.1.1 ≠ 0 := fun h0 => by simp [h0] at h2
  have key := coe_transport verticalLoop e
    (fun s => (e.1.1.1 * exp (((2 * π / 3 * (s : ℝ) : ℝ) : ℂ) * Complex.I), 0)) (by fun_prop)
    (fun s => ?_) ?_
  · intro h
    rw [h] at key
    have h' := (Prod.ext_iff.1 key).1
    simp only at h'
    have h3 : exp (((2 * π / 3 : ℝ) : ℂ) * Complex.I) = 1 := by
      have := mul_left_cancel₀ hx (h'.symm.trans (mul_one _).symm)
      simpa using this
    have h4 := congrArg Complex.re h3
    rw [Complex.exp_ofReal_mul_I_re] at h4
    have hlt : Real.cos (2 * π / 3) < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    simp only [Real.cos_zero] at hlt
    simp at h4
    linarith
  · rw [trefoilCoord_verticalLoop]
    have hd : exp (((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I) =
        exp (((2 * π / 3 * (s : ℝ) : ℝ) : ℂ) * Complex.I) ^ 3 := by
      rw [← Complex.exp_nat_mul]
      push_cast
      ring_nf
    simp only [cubicMap, hd, mul_zero, zero_mul, zero_sub]
    refine Prod.ext rfl ?_
    simp only
    linear_combination exp (((2 * π / 3 * (s : ℝ) : ℝ) : ℂ) * Complex.I) ^ 3 * h2
  · refine Prod.ext ?_ ?_ <;> simp [h1]

/-- Two loops in the complement of the trefoil do not commute. -/
theorem trefoil_loops_not_commute :
    ¬ (horizontalLoop.trans ((baseArc.trans verticalLoop).trans baseArc.symm)).Homotopic
      (((baseArc.trans verticalLoop).trans baseArc.symm).trans horizontalLoop) := by
  intro h
  set δ := (baseArc.trans verticalLoop).trans baseArc.symm with hδ
  have hm : ((0 : ℂ), (5 / 4 : ℂ)) ∈ cubicMap ⁻¹' cuspCurveᶜ := by
    have := notMem_cusp_horizontal (one_ne_zero (α := ℂ))
    simpa [cubicMap] using this
  let e₀ : cubicCover ⁻¹' {trefoilComplementMap horizontalBase} :=
    ⟨⟨(0, 5 / 4), hm⟩, Subtype.ext <| Eq.trans (by simp [cubicMap])
      trefoilCoord_horizontalBase.symm⟩
  have hcoord : ∀ e : cubicCover ⁻¹' {trefoilComplementMap horizontalBase},
      e.1.1.1 = 0 → e = e₀ := fun e he => by
    obtain ⟨h1, -⟩ := Prod.ext_iff.1
      ((cubicMap_coe e).trans trefoilCoord_horizontalBase)
    refine Subtype.ext (Subtype.ext (Prod.ext he ?_))
    simpa [cubicMap] using h1
  have hfix : transport horizontalLoop e₀ = e₀ := hcoord _ (by
    rw [transport_horizontalLoop]; simp [e₀])
  have hc := transport_congr h e₀
  rw [transport_trans horizontalLoop δ, transport_trans δ horizontalLoop, hfix] at hc
  have hzero : (transport δ e₀).1.1.1 = 0 := by
    have h' := (transport_horizontalLoop (transport δ e₀)).symm.trans
      (congrArg (fun e => e.1.1.1) hc.symm)
    exact CharZero.neg_eq_self_iff.1 h'
  have he := hcoord _ hzero
  rw [hδ, transport_trans, transport_trans] at he
  refine transport_verticalLoop (transport baseArc e₀) ?_
  have h2 := congrArg (transport baseArc) he
  rw [← transport_trans] at h2
  have hsymm : (baseArc.symm.trans baseArc).Homotopic (Path.refl verticalBase) :=
    Path.Homotopic.symm ⟨Path.Homotopy.reflSymmTrans baseArc⟩
  rwa [transport_congr hsymm, transport_refl] at h2

/-- Any two loops at a point of the complement of an unknot commute up to homotopy. -/
theorem loops_commute_of_isUnknot {L : Link} (h : L.IsUnknot) {x : ↥(L.sphereImage)ᶜ}
    (a b : Path x x) : (a.trans b).Homotopic (b.trans a) := by
  obtain ⟨φ, -, hφ⟩ := Link.IsIsotopicUnoriented.areAmbientIsotopic_sphereImage h
  let e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(Knot.unknot.1.sphereImage)ᶜ :=
    φ.subtype fun q => by
      rw [show Knot.unknot.1.sphereImage = φ '' L.sphereImage from hφ.symm]
      simp
  obtain ⟨t, ht⟩ := Knot.exists_generator_unknot (e x)
  let A : FundamentalGroup _ (e x) := FundamentalGroup.fromPath (.mk (a.map e.continuous))
  let B : FundamentalGroup _ (e x) := FundamentalGroup.fromPath (.mk (b.map e.continuous))
  have hAB : A * B = B * A := by
    obtain ⟨j, hj⟩ := ht A
    obtain ⟨k, hk⟩ := ht B
    rw [← hj, ← hk, ← zpow_add, ← zpow_add, add_comm]
  have hE : ((a.trans b).map e.continuous).Homotopic ((b.trans a).map e.continuous) := by
    rw [Path.map_trans, Path.map_trans]
    exact Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath hAB.symm)
  have key := (hE.map ⟨e.symm, e.symm.continuous⟩)
  obtain ⟨F⟩ := key
  refine ⟨⟨⟨F.toHomotopy.toContinuousMap, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · exact (F.toHomotopy.map_zero_left t).trans (e.symm_apply_apply _)
  · exact (F.toHomotopy.map_one_left t).trans (e.symm_apply_apply _)
  · exact (F.prop' s t ht).trans (e.symm_apply_apply _)

/-- The trefoil is not an unknot. -/
theorem trefoilKnot_not_isUnknot : ¬ trefoilKnot.IsUnknot := fun h =>
  trefoil_loops_not_commute (loops_commute_of_isUnknot h _ _)

end Canon.KnotExample

end
