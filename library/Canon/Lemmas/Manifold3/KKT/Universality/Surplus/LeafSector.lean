/-
Leaf forms supported in sectors which point away from the node.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Node.NodePeriods

/-!
# Leaf forms supported in sectors

In the star chart of a leaf the band leaves in the direction of the positive real axis.  A
function of modulus one winds once around the hole inside a narrow cone in the opposite
direction and is `1` elsewhere.  Carried to the manifold, its angular form is a closed one-form
on the neighbourhood of the clasper, supported where no other chart of the atlas and no node
form lives, with period one around the hole of its leaf.

## Main results

* `Manifold3.KKT.Node.contMDiffAt_leafWinding`: smooth on the images of the charts.
* `Manifold3.KKT.Node.angularForm_leafWinding_eq_zero`: zero outside the sector.
* `Manifold3.KKT.Node.loopIntegral_leafWinding`: the period around the hole.
* `Manifold3.KKT.Node.loopIntegral_leafWinding_tube`: the periods on the solid tori.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT.Node

/-! ### The cone in the plane -/

/-- The narrow closed cone about the negative real axis. -/
def sectorCone : Set ℂ := {ζ | 8 * |ζ.im| ≤ -ζ.re}

theorem isClosed_sectorCone : IsClosed sectorCone :=
  isClosed_le (by fun_prop) (by fun_prop)

theorem re_neg_of_mem_sectorCone {ζ : ℂ} (h : ζ ∈ sectorCone) (hne : ζ ≠ 0) : ζ.re < 0 := by
  have h1 : 8 * |ζ.im| ≤ -ζ.re := h
  rcases lt_or_eq_of_le (show ζ.re ≤ 0 by linarith [abs_nonneg ζ.im]) with h2 | h2
  · exact h2
  · have h3 : ζ.im = 0 := abs_nonpos_iff.1 (by rw [h2] at h1; linarith)
    exact absurd (Complex.ext h2 h3) hne

/-- A function of modulus one which winds once around the origin inside the cone. -/
def sectorTurn (ζ : ℂ) : ℂ :=
  if ζ.re < 0 then Complex.exp (((2 * Real.pi * meridianStep ζ : ℝ) : ℂ) * Complex.I) else 1

theorem norm_sectorTurn (ζ : ℂ) : ‖sectorTurn ζ‖ = 1 := by
  unfold sectorTurn
  split_ifs
  exacts [Complex.norm_exp_ofReal_mul_I _, norm_one]

/-- Outside the cone the function is `1`. -/
theorem sectorTurn_eq_one {ζ : ℂ} (h : ζ ∉ sectorCone) : sectorTurn ζ = 1 := by
  have h1 : -ζ.re < 8 * |ζ.im| := not_le.1 h
  unfold sectorTurn
  split_ifs with hre
  · rcases le_total 0 ζ.im with him | him
    · rw [abs_of_nonneg him] at h1
      have h2 : ζ.im / ζ.re ≤ -(1 / 8) := by
        rw [div_le_iff_of_neg hre]; linarith
      rw [meridianStep, Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp
    · rw [abs_of_nonpos him] at h1
      have h2 : 1 / 8 ≤ ζ.im / ζ.re := by
        rw [le_div_iff_of_neg hre]; linarith
      rw [meridianStep, Real.smoothTransition.one_of_one_le (by linarith)]
      simp
  · rfl

theorem sectorTurn_eventually_eq_one {ζ : ℂ} (h : ζ ∉ sectorCone) :
    sectorTurn =ᶠ[𝓝 ζ] fun _ => 1 := by
  filter_upwards [isClosed_sectorCone.isOpen_compl.mem_nhds h] with z hz
  exact sectorTurn_eq_one hz

/-- The function is smooth away from the origin. -/
theorem contDiffAt_sectorTurn {ζ : ℂ} (hne : ζ ≠ 0) : ContDiffAt ℝ ∞ sectorTurn ζ := by
  by_cases hmem : ζ ∈ sectorCone
  · have hre := re_neg_of_mem_sectorCone hmem hne
    have hst : ContDiffAt ℝ ∞ meridianStep ζ := by
      unfold meridianStep
      refine Real.smoothTransition.contDiff.contDiffAt.comp ζ ?_
      refine ((contDiffAt_const.mul ?_).add contDiffAt_const).div_const _
      exact Complex.imCLM.contDiff.contDiffAt.div Complex.reCLM.contDiff.contDiffAt hre.ne
    have hexp : ContDiffAt ℝ ∞
        (fun z => Complex.exp (((2 * Real.pi * meridianStep z : ℝ) : ℂ) * Complex.I)) ζ :=
      Complex.contDiff_exp.contDiffAt.comp ζ
        (((Complex.ofRealCLM.contDiff.contDiffAt.comp ζ
          (contDiffAt_const.mul hst))).mul contDiffAt_const)
    refine hexp.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre] with z hz
    exact if_pos hz
  · exact contDiffAt_const.congr_of_eventuallyEq (sectorTurn_eventually_eq_one hmem)

/-- On a circle around the origin the function has degree one. -/
theorem degree_sectorTurn {c : ℂ} {r : ℝ} (hc : ‖c‖ < r) (f : C(Circle, Circle))
    (hf : ∀ z, (f z : ℂ) = sectorTurn (c + r * z)) : Circle.degree f = 1 := by
  have hr : 0 < r := (norm_nonneg c).trans_lt hc
  have hne : ∀ (l : unitInterval) (z : Circle), ((l : ℝ) : ℂ) * c + r * (z : ℂ) ≠ 0 := by
    intro l z he
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left he)
    rw [norm_neg, norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr,
      abs_of_nonneg l.2.1] at h1
    nlinarith [norm_nonneg c, l.2.1, l.2.2]
  let H : unitInterval × Circle → Circle := fun p =>
    ⟨sectorTurn (((p.1 : ℝ) : ℂ) * c + r * (p.2 : ℂ)),
      mem_sphere_zero_iff_norm.2 (norm_sectorTurn _)⟩
  have hH : Continuous H := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
    exact ContinuousAt.comp (f := fun q : unitInterval × Circle =>
      ((q.1 : ℝ) : ℂ) * c + r * (q.2 : ℂ))
      (contDiffAt_sectorTurn (hne p.1 p.2)).continuousAt (Continuous.continuousAt (by fun_prop))
  let g : C(Circle, Circle) :=
    ⟨fun z => H (0, z), hH.comp (continuous_const.prodMk continuous_id)⟩
  have hhom : g.Homotopic f := ⟨{
    toFun := H
    continuous_toFun := hH
    map_zero_left := fun z => rfl
    map_one_left := fun z => Circle.ext (by simp [H, hf]) }⟩
  rw [← Circle.degree_eq_of_homotopic hhom]
  obtain ⟨F, hF⟩ := Circle.exists_lift g
  have hg : ∀ s : ℝ, (g (Circle.exp s) : ℂ) =
      sectorTurn ((r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) := fun s => by
    show sectorTurn ((((0 : unitInterval) : ℝ) : ℂ) * c + r * (Circle.exp s : ℂ)) = _
    rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul, zero_add, Circle.coe_exp]
  have hcoord : ∀ s : ℝ, ((r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)).re = r * Real.cos s ∧
      ((r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)).im = r * Real.sin s := fun s => by
    constructor <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hpi := Real.pi_pos
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  set A := Icc (3 * Real.pi / 4) (5 * Real.pi / 4) with hA
  set B := Icc (5 * Real.pi / 4) (11 * Real.pi / 4) with hB
  have : PreconnectedSpace A := Subtype.preconnectedSpace isPreconnected_Icc
  have : PreconnectedSpace B := Subtype.preconnectedSpace isPreconnected_Icc
  have : Nonempty A := ⟨⟨Real.pi, by constructor <;> linarith⟩⟩
  have : Nonempty B := ⟨⟨2 * Real.pi, by constructor <;> linarith⟩⟩
  have hneg : ∀ s ∈ A, Real.cos s < 0 := fun s hs =>
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hs.1]) (by linarith [hs.2])
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := A) (F := fun s => F s)
    (G := fun s => 2 * Real.pi * Real.smoothTransition
      ((8 * (Real.sin s / Real.cos s) + 1) / 2)) (F.continuous.comp continuous_subtype_val) (by
        refine (continuous_const.mul (Real.smoothTransition.continuous.comp ?_))
        refine ((continuous_const.mul ((Real.continuous_sin.comp continuous_subtype_val).div
          (Real.continuous_cos.comp continuous_subtype_val) fun (s : A) => (show Real.cos (s : ℝ) ≠ 0 from (hneg (s : ℝ) s.2).ne))).add
            continuous_const).div_const 2) fun s => Circle.ext (by
      rw [hF, hg, Circle.coe_exp, sectorTurn, if_pos (by
        rw [(hcoord s).1]; exact mul_neg_of_pos_of_neg hr (hneg s s.2)), meridianStep,
        (hcoord s).1, (hcoord s).2, mul_div_mul_left _ _ hr.ne'])
  obtain ⟨m', hm'⟩ := Circle.exists_int_of_exp_eq (A := B) (F := fun s => F s)
    (G := fun _ => 0) (F.continuous.comp continuous_subtype_val) continuous_const fun s =>
      Circle.ext (by
        rw [hF, hg, Circle.exp_zero]
        refine (sectorTurn_eq_one fun hc => ?_).trans Circle.coe_one.symm
        have h8 : 8 * |r * Real.sin s| ≤ -(r * Real.cos s) := by
          rw [← (hcoord s).1, ← (hcoord s).2]; exact hc
        rw [abs_mul, abs_of_pos hr] at h8
        have h8' : 8 * |Real.sin s| ≤ -Real.cos s := by nlinarith
        have hlow : -(Real.sqrt 2 / 2) ≤ Real.cos s := by
          rw [← hcos, ← Real.cos_sub_two_pi s, ← Real.cos_abs (s.1 - 2 * Real.pi)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
            (abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
        nlinarith [Real.sin_sq_add_cos_sq (s : ℝ), sq_abs (Real.sin s), abs_nonneg (Real.sin s)])
  have a0 := hm ⟨3 * Real.pi / 4, by constructor <;> linarith⟩
  have a1 := hm ⟨5 * Real.pi / 4, by constructor <;> linarith⟩
  have b0 := hm' ⟨5 * Real.pi / 4, by constructor <;> linarith⟩
  have b1 := hm' ⟨11 * Real.pi / 4, by constructor <;> linarith⟩
  have hs0 : Real.sin (3 * Real.pi / 4) / Real.cos (3 * Real.pi / 4) = -1 := by
    rw [hcos, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
    field_simp
  have hs1 : Real.sin (5 * Real.pi / 4) / Real.cos (5 * Real.pi / 4) = 1 := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi, Real.cos_add_pi,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    field_simp
  simp only at a0 a1 b0 b1
  rw [hs0, Real.smoothTransition.zero_of_nonpos (by norm_num)] at a0
  rw [hs1, Real.smoothTransition.one_of_one_le (by norm_num)] at a1
  refine Circle.degree_eq_of_lift F.continuous hF (t := 3 * Real.pi / 4) ?_
  rw [show 3 * Real.pi / 4 + 2 * Real.pi = 11 * Real.pi / 4 by ring]
  push_cast
  linarith

/-! ### In the manifold -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {γ : Set M}

open Classical in
/-- The winding function of a leaf: that of the cone, carried by the chart and extended by `1`. -/
def leafWinding (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (l : Fin nl) (x : M) : ℂ :=
  if h : ∃ p ∈ leafDomain, χ (Sum.inl l) p = x then sectorTurn h.choose.2 else 1

/-- The sector of a leaf, which carries its form. -/
def leafSector (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (l : Fin nl) : Set M :=
  χ (Sum.inl l) '' {p | p ∈ leafDomain ∧ p.2 ∈ sectorCone}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem norm_leafWinding (l : Fin nl) (x : M) : ‖leafWinding χ l x‖ = 1 := by
  unfold leafWinding
  split_ifs
  exacts [norm_sectorTurn _, norm_one]

/-- The hole is missing from the domain of the chart of a leaf. -/
theorem ne_zero_of_mem_leafDomain {p : ℝ × ℂ} (hp : p ∈ leafDomain) : p.2 ≠ 0 := fun e => by
  have h := hp.2
  rw [e, norm_zero] at h
  linarith

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
include h

/-- The chart of a leaf is injective. -/
theorem injOn_leafDomain (l : Fin nl) : InjOn (χ (Sum.inl l)) leafDomain := by
  intro p hp p' hp' heq
  rcases (h.2.2.2.2.2.2.1 (Sum.inl l) (Sum.inl l) p p' hp hp').1 heq with
    ⟨-, e⟩ | ⟨x, y, hxy, -, hx, hy, -⟩
  · exact e
  · refine absurd (eq_of_endConstituent_eq_of_endSlot_eq (hx.trans hy.symm) ?_) hxy
    rcases x with a | a | a <;> rcases y with b | b | b <;>
      simp_all [endConstituent]

theorem leafWinding_apply (l : Fin nl) {p : ℝ × ℂ} (hp : p ∈ leafDomain) :
    leafWinding χ l (χ (Sum.inl l) p) = sectorTurn p.2 := by
  have hex : ∃ q ∈ leafDomain, χ (Sum.inl l) q = χ (Sum.inl l) p := ⟨p, hp, rfl⟩
  rw [leafWinding, dif_pos hex]
  exact congrArg (fun q : ℝ × ℂ => sectorTurn q.2)
    (injOn_leafDomain h l hex.choose_spec.1 hp hex.choose_spec.2)

theorem leafWinding_eq_one (l : Fin nl) {x : M} (hx : x ∉ leafSector χ l) :
    leafWinding χ l x = 1 := by
  by_cases hex : ∃ p ∈ leafDomain, χ (Sum.inl l) p = x
  · obtain ⟨p, hp, rfl⟩ := hex
    rw [leafWinding_apply h l hp]
    exact sectorTurn_eq_one fun hc => hx ⟨p, ⟨hp, hc⟩, rfl⟩
  · rw [leafWinding, dif_neg hex]

/-- A sector meets the chart of no other constituent. -/
theorem chart_notMem_leafSector (l : Fin nl) {c : Fin nl ⊕ Fin nd ⊕ Fin nn} (hc : c ≠ Sum.inl l)
    {p : ℝ × ℂ} (hp : p ∈ chartDomain c) : χ c p ∉ leafSector χ l := by
  rintro ⟨q, ⟨hq, hcone⟩, he⟩
  rcases (h.2.2.2.2.2.2.1 (Sum.inl l) c q p hq hp).1 he with
    ⟨e, -⟩ | ⟨x, y, -, -, hx, -, a, ha, e, -⟩
  · exact hc e.symm
  · have hs : endSlot x = 0 := by rcases x with a | a | a <;> simp_all [endConstituent, endSlot]
    rw [hs, slotRot_zero_apply] at e
    have := re_neg_of_mem_sectorCone hcone (ne_zero_of_mem_leafDomain hq)
    rw [e] at this
    linarith [ha.2.1]

/-- On the images of the charts the winding function of a leaf is `1` near points outside its
sector. -/
theorem leafWinding_eventually_eq_one (l : Fin nl) {x : M}
    (hN : x ∈ ⋃ c, χ c '' chartDomain c) (hx : x ∉ leafSector χ l) :
    leafWinding χ l =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hN
  obtain ⟨Φ, hq, hΦ⟩ := h.isLocalDiffeomorphAt hp
  have hxt : χ c p ∈ Φ.target := hΦ hq ▸ Φ.map_source hq
  have hsymm : Φ.symm (χ c p) = p := by rw [hΦ hq]; exact Φ.left_inv hq
  have hc : ContinuousAt Φ.symm (χ c p) :=
    Φ.symm.contMDiffOn.continuousOn.continuousAt (Φ.open_target.mem_nhds hxt)
  have hev : ∀ᶠ q in 𝓝 p, q ∈ chartDomain c ∧ χ c q ∉ leafSector χ l := by
    by_cases hcl : c = Sum.inl l
    · subst hcl
      have hcone : p.2 ∉ sectorCone := fun e => hx ⟨p, ⟨hp, e⟩, rfl⟩
      filter_upwards [(isOpen_chartDomain (Sum.inl l)).mem_nhds hp,
        (isClosed_sectorCone.isOpen_compl.preimage continuous_snd).mem_nhds hcone] with q hq hq'
      refine ⟨hq, ?_⟩
      rintro ⟨q', ⟨hq'd, hq'c⟩, he⟩
      rw [injOn_leafDomain h l hq'd hq he] at hq'c
      exact hq' hq'c
    · filter_upwards [(isOpen_chartDomain c).mem_nhds hp] with q hq
      exact ⟨hq, chart_notMem_leafSector h l hcl hq⟩
  have hev' : ∀ᶠ y in 𝓝 (χ c p), Φ.symm y ∈ chartDomain c ∧ χ c (Φ.symm y) ∉ leafSector χ l :=
    hc.tendsto.eventually (hsymm.symm ▸ hev : ∀ᶠ q in 𝓝 (Φ.symm (χ c p)),
      q ∈ chartDomain c ∧ χ c q ∉ leafSector χ l)
  filter_upwards [hev', Φ.open_target.mem_nhds hxt] with y hy hyt
  have e : χ c (Φ.symm y) = y := by
    rw [hΦ (Φ.symm.map_source hyt)]; exact Φ.right_inv hyt
  exact leafWinding_eq_one h l (e ▸ hy.2)

/-- The leaf form vanishes on the images of the charts outside its sector. -/
theorem angularForm_leafWinding_eq_zero (l : Fin nl) {x : M}
    (hN : x ∈ ⋃ c, χ c '' chartDomain c) (hx : x ∉ leafSector χ l) :
    Manifold.angularForm (𝓡 3) (leafWinding χ l) x = 0 := by
  refine ContinuousAlternatingMap.ext fun u => ?_
  unfold Manifold.angularForm
  rw [(leafWinding_eventually_eq_one h l hN hx).mfderiv_eq, mfderiv_const]
  show (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (leafWinding χ l x) *
    (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (u 0)).im = 0
  rw [show (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (u 0) = 0 from rfl, mul_zero, Complex.zero_im,
    mul_zero]

/-- **The winding function of a leaf is smooth on the images of the charts.** -/
theorem contMDiffAt_leafWinding (l : Fin nl) {x : M} (hN : x ∈ ⋃ c, χ c '' chartDomain c) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (leafWinding χ l) x := by
  by_cases hs : x ∈ leafSector χ l
  · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hs
    obtain ⟨Φ, hq, hΦ⟩ := h.isLocalDiffeomorphAt (c := Sum.inl l) hp
    have hxt : χ (Sum.inl l) p ∈ Φ.target := hΦ hq ▸ Φ.map_source hq
    have hsymm : Φ.symm (χ (Sum.inl l) p) = p := by rw [hΦ hq]; exact Φ.left_inv hq
    have hψ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ.symm (χ (Sum.inl l) p) :=
      Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hxt)
    have hsec : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => sectorTurn q.2) (Φ.symm (χ (Sum.inl l) p)) := by
      rw [hsymm]
      exact (contDiffAt_sectorTurn (ne_zero_of_mem_leafDomain hp)).comp p contDiffAt_snd
    refine (hsec.comp_contMDiffAt hψ).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds hxt, hψ.continuousAt.preimage_mem_nhds
      ((isOpen_chartDomain (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn)).mem_nhds
        (hsymm.symm ▸ hp : Φ.symm (χ (Sum.inl l) p) ∈ leafDomain))] with y hyt hyd
    have e : χ (Sum.inl l) (Φ.symm y) = y := by
      rw [hΦ (Φ.symm.map_source hyt)]; exact Φ.right_inv hyt
    show leafWinding χ l y = sectorTurn (Φ.symm y).2
    rw [← leafWinding_apply h l hyd, e]
  · exact contMDiffAt_const.congr_of_eventuallyEq (leafWinding_eventually_eq_one h l hN hs)

/-- **The period of a leaf form around its hole is one.** -/
theorem loopIntegral_leafWinding (l : Fin nl) {a : ℝ → ℝ × ℂ} (ha : ContDiff ℝ ∞ a) {c : ℂ}
    {r : ℝ} (hc : ‖c‖ < r) (hac : ∀ s, (a s).2 = c + r * Complex.exp ((s : ℂ) * Complex.I))
    (had : ∀ s, a s ∈ leafDomain) :
    Manifold.loopIntegral (fun s => χ (Sum.inl l) (a s))
      (Manifold.angularForm (𝓡 3) (leafWinding χ l)) = 1 := by
  have hne : ∀ z : Circle, c + r * (z : ℂ) ≠ 0 := by
    intro z he
    have hr : 0 < r := (norm_nonneg c).trans_lt hc
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left he)
    rw [norm_neg, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr] at h1
    linarith
  let g : C(Circle, Circle) :=
    ⟨fun z => ⟨sectorTurn (c + r * (z : ℂ)), mem_sphere_zero_iff_norm.2 (norm_sectorTurn _)⟩,
      Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z =>
        ContinuousAt.comp (f := fun y : Circle => c + r * (y : ℂ))
          (contDiffAt_sectorTurn (hne z)).continuousAt (Continuous.continuousAt (by fun_prop))) _⟩
  rw [loopIntegral_angularForm (norm_leafWinding l) (fun s => ?_) (fun s => ?_) g fun s => ?_,
    degree_sectorTurn hc g fun z => rfl, Int.cast_one]
  · exact ((h.1 (Sum.inl l)).contMDiffAt ((isOpen_chartDomain (Sum.inl l)).mem_nhds (had s))).comp s
      ha.contMDiff.contMDiffAt
  · exact contMDiffAt_leafWinding h l (mem_iUnion.2 ⟨Sum.inl l, a s, had s, rfl⟩)
  · show sectorTurn _ = _
    rw [leafWinding_apply h l (had s), hac, Circle.coe_exp]

/-- A point of a solid torus of another constituent is outside the sector, and so is a point of
the own one over the positive half plane. -/
theorem tube_notMem_leafSector (l : Fin nl) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1)
    (hx : x ≠ Sum.inl l ∨ 0 < (stdTube (t, w)).2.re) :
    χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) ∉ leafSector χ l := by
  have hd := slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans one_le_two)
  by_cases hxl : x = Sum.inl l
  · subst hxl
    rintro ⟨q, ⟨hq, hcone⟩, he⟩
    have e := injOn_leafDomain h l hq hd he
    have := re_neg_of_mem_sectorCone hcone (ne_zero_of_mem_leafDomain hq)
    rw [e] at this
    rcases hx with hx | hx
    · exact hx rfl
    · change (slotRot 0 (stdTube (t, w))).2.re < 0 at this
      rw [slotRot_zero_apply] at this
      linarith
  · refine chart_notMem_leafSector h l (fun e => hxl ?_) hd
    rcases x with a | a | a <;> simp_all [endConstituent]

/-- **The periods on the solid tori**: one on the parallel of the own torus, and zero on every
meridian and on the parallels of the others. -/
theorem loopIntegral_leafWinding_tube (l : Fin nl) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    (Manifold.loopIntegral
        (fun s : ℝ => χ (endConstituent x) (slotRot (endSlot x) (stdTube (s, 1))))
        (Manifold.angularForm (𝓡 3) (leafWinding χ l)) = if x = Sum.inl l then 1 else 0) ∧
      Manifold.loopIntegral
        (fun s : ℝ => χ (endConstituent x)
          (slotRot (endSlot x) (stdTube (0, Complex.exp ((s : ℂ) * Complex.I)))))
        (Manifold.angularForm (𝓡 3) (leafWinding χ l)) = 0 := by
  have hzero : ∀ (γ : ℝ → M), (∀ s, γ s ∈ ⋃ c, χ c '' chartDomain c) →
      (∀ s, γ s ∉ leafSector χ l) →
      Manifold.loopIntegral γ (Manifold.angularForm (𝓡 3) (leafWinding χ l)) = 0 := by
    intro γ hN hs
    refine intervalIntegral.integral_zero_ae (MeasureTheory.ae_of_all _ fun s _ => ?_)
    rw [angularForm_leafWinding_eq_zero h l (hN s) (hs s)]
    rfl
  have hN : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) ∈ ⋃ c, χ c '' chartDomain c :=
    fun t w hw => mem_iUnion.2 ⟨_, _,
      slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans one_le_two), rfl⟩
  refine ⟨?_, hzero _ (fun s => hN 0 _ (Complex.norm_exp_ofReal_mul_I s).le) fun s =>
    tube_notMem_leafSector h l x 0 (Complex.norm_exp_ofReal_mul_I s).le (Or.inr ?_)⟩
  · split_ifs with hx
    · subst hx
      refine loopIntegral_leafWinding h l
        (a := fun s => slotRot 0 (stdTube (s, 1))) ?_ (c := 1) (r := 2 + 1 / 20) (by norm_num)
        (fun s => ?_) fun s =>
          slotRot_stdTube_mem_chartDomain_of_norm_le_two
            (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) s (by simp)
      · exact (contDiff_slotRot 0).comp
          (contDiff_stdTube.comp (contDiff_id.prodMk contDiff_const))
      · rw [slotRot_zero_apply]
        show 1 + ((2 + (1 : ℂ).re / 20 : ℝ) : ℂ) * _ = _
        norm_num
    · exact hzero _ (fun s => hN s 1 (by simp)) fun s =>
        tube_notMem_leafSector h l x s (by simp) (Or.inl hx)
  · rw [(stdTube_coords 0 _).2.1, Real.cos_zero, mul_one, Complex.exp_ofReal_mul_I_re]
    linarith [Real.neg_one_le_cos s]

end Manifold3.KKT.Node
