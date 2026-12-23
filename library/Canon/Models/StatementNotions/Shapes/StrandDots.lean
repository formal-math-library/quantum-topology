/-
Dots on constant strands.
-/
import Canon.Models.StatementNotions.DotSlide.Pairs
import Canon.Models.StatementNotions.Shapes.Sandwich

/-!
# Dots on strands

The identity layer of a cable, over the radii from `1/2`, has one open annulus for each strand.
The map of a dot depends on the annulus of its centre only.  The composite of two dotted layers is
the layer from `1/4` dotted twice, so the maps of two dots on one annulus compose to zero in
`gl₂` homology, and those of dots on any two annuli commute.

## Main results

* `Lasagna.Theory.dotMap_eq_of_strandSheet`: dots slide along their strand.
* `Lasagna.Theory.dotMap_comp_comm`: their maps commute.
* `Lasagna.Theory.dotMap_comp_eq_zero`: two dots on one strand give zero.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

namespace Shape

/-- The open annulus of a strand over the radii from `r`. -/
def strandSheet (T : Knot.Tube L) (r : ℝ) (a : Strand k) : Set E4 :=
  {x | ∃ ρ ∈ Ioo r 1, ∃ t, x = shellMap T a.1 (ρ, t, a.point)}

/-- The shell coordinate `ρ` is the norm. -/
theorem norm_shellMap (i : Fin m) (q : ℝ × ℝ × ℂ) : ‖shellMap T i q‖ = |q.1| := by
  rw [shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_eq_abs]

/-- The points swept by constant strands. -/
theorem mem_carrier_strands {J : Set ℝ} {x : E4} :
    x ∈ carrier T (strands k (constPath k) J) ↔
      ∃ a : Strand k, ∃ ρ ∈ J, ∃ t, x = shellMap T a.1 (ρ, t, a.point) := by
  constructor
  · rintro ⟨i, p, v, ⟨a, ρ, hρ, c, -, e⟩, t, rfl⟩
    cases e
    exact ⟨a, ρ, hρ, t, rfl⟩
  · rintro ⟨a, ρ, hρ, t, rfl⟩
    exact ⟨a.1, (ρ, a.point), _, ⟨a, ρ, hρ, 1, one_pos, rfl⟩, t, rfl⟩

/-- The closed annulus of a strand is closed. -/
theorem isClosed_strandAnnulus (r : ℝ) (a : Strand k) :
    IsClosed {x : E4 | ∃ ρ ∈ Icc r 1, ∃ t, x = shellMap T a.1 (ρ, t, a.point)} := by
  have hc : Continuous fun u : ℝ × ℝ => shellMap T a.1 (u.1, u.2, a.point) :=
    (contDiff_shellMap T a.1).continuous.comp (by fun_prop)
  convert ((isCompact_Icc.prod isCompact_Icc).image hc).isClosed
    (s := (fun u : ℝ × ℝ => shellMap T a.1 (u.1, u.2, a.point)) '' Icc r 1 ×ˢ Icc 0 (2 * Real.pi))
  ext x
  constructor
  · rintro ⟨ρ, hρ, t, rfl⟩
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    refine ⟨(ρ, toIcoMod h2π 0 t), ⟨hρ, ?_⟩, ?_⟩
    · have h := toIcoMod_mem_Ico h2π 0 t
      rw [zero_add] at h
      exact Ico_subset_Icc_self h
    · dsimp only
      rw [← shellMap_periodic T a.1 ρ (toIcoMod h2π 0 t) a.point (toIcoDiv h2π 0 t),
        ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  · rintro ⟨u, ⟨hu, -⟩, rfl⟩
    exact ⟨u.1, hu, u.2, rfl⟩

/-- A point lies on one strand only. -/
theorem eq_of_shellMap_eq_point {a b : Strand k} {ρ ρ' t t' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : shellMap T a.1 (ρ, t, a.point) = shellMap T b.1 (ρ', t', b.point)) : a = b := by
  obtain ⟨hi, -, hz, -⟩ := eq_of_shellMap_eq T hρ hρ' h
  exact Strand.point_injective hi hz

/-- The sheets of different strands are apart. -/
theorem disjoint_closure_strandSheet {r : ℝ} (hr : 0 < r) {a b : Strand k} (hab : a ≠ b) :
    Disjoint (closure (strandSheet T r a)) (strandSheet T r b) := by
  refine disjoint_left.2 fun x hx hxb => ?_
  have hsub : strandSheet T r a ⊆
      {x : E4 | ∃ ρ ∈ Icc r 1, ∃ t, x = shellMap T a.1 (ρ, t, a.point)} :=
    fun _ ⟨ρ, hρ, h⟩ => ⟨ρ, Ioo_subset_Icc_self hρ, h⟩
  obtain ⟨ρ, hρ, t, e⟩ := closure_minimal hsub (isClosed_strandAnnulus r a) hx
  obtain ⟨ρ', hρ', t', rfl⟩ := hxb
  exact hab (eq_of_shellMap_eq_point (hr.trans_le hρ.1) (hr.trans hρ'.1) e.symm)

/-- A sheet is the image of the plane, with countable fibres. -/
theorem exists_strandParam {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (a : Strand k) :
    ∃ g : ℝ × ℝ → E4, Continuous g ∧ range g = strandSheet T r a ∧
      ∀ z, (g ⁻¹' {z}).Countable := by
  let ρ : ℝ → ℝ := fun u => (r + 1) / 2 + (1 - r) / Real.pi * Real.arctan u
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have hρ : ∀ u, ρ u ∈ Ioo r 1 := fun u => by
    have h := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two u) (div_pos h1r Real.pi_pos)
    have h' := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan u) (div_pos h1r Real.pi_pos)
    have e : (1 - r) / Real.pi * (Real.pi / 2) = (1 - r) / 2 := by
      field_simp
    constructor <;> simp only [ρ] <;> linarith
  have hinj : Injective ρ := fun u v h => by
    refine Real.arctan_injective (mul_left_cancel₀ (div_pos h1r Real.pi_pos).ne' ?_)
    exact add_left_cancel h
  refine ⟨fun u => shellMap T a.1 (ρ u.1, u.2, a.point),
    (contDiff_shellMap T a.1).continuous.comp (by fun_prop), ?_, fun z => ?_⟩
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨ρ u.1, hρ _, u.2, rfl⟩
    · rintro ⟨s, hs, t, rfl⟩
      refine ⟨(Real.tan (Real.pi / (1 - r) * (s - (r + 1) / 2)), t), ?_⟩
      have hb : Real.pi / (1 - r) * (s - (r + 1) / 2) ∈
          Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor
        · rw [div_mul_eq_mul_div, lt_div_iff₀ h1r]
          nlinarith [Real.pi_pos, hs.1]
        · rw [div_mul_eq_mul_div, div_lt_iff₀ h1r]
          nlinarith [Real.pi_pos, hs.2]
      simp only [ρ, Real.arctan_tan hb.1 hb.2]
      congr 2
      field_simp
      ring
  · rcases (((fun u : ℝ × ℝ => shellMap T a.1 (ρ u.1, u.2, a.point)) ⁻¹' {z})).eq_empty_or_nonempty
      with h | ⟨u₀, hu₀⟩
    · rw [h]
      exact countable_empty
    refine (countable_range fun n : ℤ => (u₀.1, u₀.2 + n * (2 * Real.pi))).mono fun u hu => ?_
    obtain ⟨-, h1, -, n, hn⟩ :=
      eq_of_shellMap_eq T (hr.1.trans (hρ u.1).1) (hr.1.trans (hρ u₀.1).1) (hu.trans hu₀.symm)
    exact ⟨n, Prod.ext (hinj h1).symm hn.symm⟩

/-- Sheets are preconnected. -/
theorem isPreconnected_strandSheet {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (a : Strand k) :
    IsPreconnected (strandSheet T r a) := by
  obtain ⟨g, hg, hrange, -⟩ := exists_strandParam (T := T) hr a
  exact hrange ▸ isPreconnected_range hg

/-- A sheet stays path connected when a point is taken out. -/
theorem isPathConnected_strandSheet_sdiff {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (a : Strand k)
    (z : E4) : IsPathConnected (strandSheet T r a \ {z}) := by
  obtain ⟨g, hg, hrange, hfib⟩ := exists_strandParam (T := T) hr a
  have hrank : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [rank_prod', Module.rank_self, one_add_one_eq_two]
    exact Cardinal.one_lt_two
  have h := ((hfib z).isPathConnected_compl_of_one_lt_rank hrank).image hg
  rwa [← preimage_compl, image_preimage_eq_inter_range, hrange, inter_comm, ← sdiff_eq] at h

variable {D : Diagram (fun _ : Unit => cable T k) (cable T k)} {r : ℝ}

/-- Sheets are interior parts of the layer. -/
theorem strandSheet_subset (hr : r ∈ Ioo (0 : ℝ) 1) (hb : ∀ x, (D.ball ()).toFun x = r • x)
    (hS : D.surface.HasShape T (strands k (constPath k) (Icc r 1))) (a : Strand k) :
    strandSheet T r a ⊆ D.surface.carrier \ D.surface.boundary := by
  rintro _ ⟨ρ, hρ, t, rfl⟩
  exact (exists_sheet (P := {(ρ, a.point)}) hr.1 hb hS (i := a.1) isPreconnected_singleton
    fun p hp => by
      obtain rfl : p = (ρ, a.point) := hp
      exact ⟨⟨_, a, ρ, Ioo_subset_Icc_self hρ, 1, one_pos, rfl⟩, hρ⟩).2
    ⟨((ρ, a.point), t), ⟨rfl, mem_univ _⟩, rfl⟩

/-- Sheets are open in the layer. -/
theorem exists_isOpen_strandSheet (hr : 0 < r)
    (hS : D.surface.HasShape T (strands k (constPath k) (Icc r 1))) (a : Strand k) :
    ∃ O : Set E4, IsOpen O ∧ strandSheet T r a = O ∩ D.surface.carrier := by
  have h₁ : IsOpen ({x : E4 | r < ‖x‖} ∩ {x : E4 | ‖x‖ < 1}) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have h₂ : IsClosed (⋃ b : {b : Strand k // b ≠ a},
      {x : E4 | ∃ ρ ∈ Icc r 1, ∃ t, x = shellMap T b.1.1 (ρ, t, b.1.point)}) :=
    isClosed_iUnion_of_finite fun b => isClosed_strandAnnulus r b.1
  refine ⟨_, h₁.inter h₂.isOpen_compl, ?_⟩
  ext x
  constructor
  · rintro ⟨ρ, hρ, t, rfl⟩
    refine ⟨⟨?_, fun h => ?_⟩,
      hS.carrier_eq.superset (mem_carrier_strands.2 ⟨a, ρ, Ioo_subset_Icc_self hρ, t, rfl⟩)⟩
    · simpa [norm_shellMap, abs_of_pos (hr.trans hρ.1)] using hρ
    · obtain ⟨⟨b, hb⟩, ρ', hρ', t', e⟩ := mem_iUnion.1 h
      exact hb (eq_of_shellMap_eq_point (hr.trans hρ.1) (hr.trans_le hρ'.1) e).symm
  · rintro ⟨⟨hn, hb⟩, hx⟩
    obtain ⟨b, ρ, hρ, t, rfl⟩ := mem_carrier_strands.1 (hS.carrier_eq.subset hx)
    obtain rfl : b = a := by
      by_contra h
      exact hb (mem_iUnion.2 ⟨⟨b, h⟩, ρ, hρ, t, rfl⟩)
    refine ⟨ρ, ?_, t, rfl⟩
    rw [show ρ = |ρ| from (abs_of_pos (hr.trans_le hρ.1)).symm]
    simpa [norm_shellMap] using hn

end Shape

namespace Theory

open Shape

variable {R : Type} [CommRing R] {N : ℕ} {D : Diagram (fun _ : Unit => cable T k) (cable T k)}
  {F F' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k) (cable T k)}

/-- **Dots slide along their strand.** -/
theorem dotMap_eq_of_strandSheet (A : Theory.{0} R N)
    (hb : ∀ x, (D.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : D.surface.HasShape T (strands k (constPath k) (Icc (1 / 2) 1)))
    (h : D.IsDottedOn F) (h' : D.IsDottedOn F') {a : Strand k}
    (ha : (F.ball none).toFun 0 ∈ strandSheet T (1 / 2) a)
    (ha' : (F'.ball none).toFun 0 ∈ strandSheet T (1 / 2) a)
    {p : ℤ × ℤ} (x : A.space roundUnknot p) : A.dotMap F x = A.dotMap F' x := by
  exact (A.dotMap_eq_of_slide h h' (isPreconnected_strandSheet ⟨by norm_num, by norm_num⟩ a)
    (strandSheet_subset ⟨by norm_num, by norm_num⟩ hb hS a) ha ha' x).symm

/-- Two dotted layers compose to the layer from `1/4` dotted twice. -/
theorem exists_pair_of_dotMap (A : Theory.{0} R N)
    (hb : ∀ x, (D.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : D.surface.HasShape T (strands k (constPath k) (Icc (1 / 2) 1)))
    {D₄ : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hb₄ : ∀ x, (D₄.ball ()).toFun x = (1 / 4 : ℝ) • x)
    (hS₄ : D₄.surface.HasShape T (strands k (constPath k) (Icc (1 / 4) 1)))
    (h : D.IsDottedOn F) (h' : D.IsDottedOn F') {a b : Strand k}
    (ha : (F.ball none).toFun 0 ∈ strandSheet T (1 / 2) a)
    (hb' : (F'.ball none).toFun 0 ∈ strandSheet T (1 / 2) b) :
    ∃ (M : Diagram (fun c : Option Unit => c.elim roundUnknot fun _ => cable T k) (cable T k))
      (Q : Diagram (fun c : Option (Option Unit) =>
        c.elim roundUnknot fun c : Option Unit => c.elim roundUnknot fun _ => cable T k)
          (cable T k)),
      D₄.IsDottedOn M ∧ M.IsDottedOn Q ∧
      (M.ball none).toFun 0 ∈ strandSheet T (1 / 4) b ∧
      (Q.ball none).toFun 0 ∈ strandSheet T (1 / 4) a ∧
      ∀ {p q : ℤ × ℤ}, Even p.1 → ∀ (x : A.space roundUnknot p) (y : A.space roundUnknot q)
        (d : ℤ × ℤ) (v : A.space (cable T k) d),
        A.dotMap F x (A.dotMap F' y (DirectSum.of (fun c => A.space (cable T k) c) d v)) =
          DotSlide.pairValue A (fun _ : Unit => v) Q x y := by
  have hins := Shape.isInsertion (D := D₄) hb hb hb₄ (by norm_num) hS hS hS₄ (by
    rw [scale_strands_const k (by norm_num), union_comm,
      show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num, mul_one,
      strands_Icc_union k (by norm_num) (by norm_num)])
  obtain ⟨M, hM, hMb, -⟩ := A.exists_dotMap_inner hins h'
  obtain ⟨Q, hQ, hQb, hmap⟩ := A.exists_twoDotMap hins h' h hM hMb
  refine ⟨M, Q, hM, hQ, ?_, ?_, fun {p q} hp x y d v => ?_⟩
  · obtain ⟨ρ, hρ, t, e⟩ := hb'
    refine ⟨1 / 2 * ρ, ⟨by linarith [hρ.1], by linarith [hρ.1, hρ.2]⟩, t, ?_⟩
    rw [hMb (mem_closedBall_self zero_le_one), comp_apply, hb, e]
    exact smul_smul (1 / 2 : ℝ) ρ _
  · obtain ⟨ρ, hρ, t, e⟩ := ha
    exact ⟨ρ, ⟨by linarith [hρ.1], hρ.2⟩, t, by rw [hQb, e]⟩
  rw [← LinearMap.comp_apply, hmap hp x y, twoDotMap_of]
  refine congrArg (fun w => DirectSum.of (fun c => A.space (cable T k) c) _
    (A.evaluate Q (fun c : Option (Option Unit) => c.elim p fun c => c.elim q fun _ => d) w))
    (funext fun c => ?_)
  rcases c with _ | _ | ⟨⟩ <;> rfl

/-- **Dots commute**: the maps of one label of even homological degree at dots on strands. -/
theorem dotMap_comp_comm (A : Theory.{0} R N)
    (hb : ∀ x, (D.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : D.surface.HasShape T (strands k (constPath k) (Icc (1 / 2) 1)))
    (h : D.IsDottedOn F) (h' : D.IsDottedOn F') {a b : Strand k}
    (ha : (F.ball none).toFun 0 ∈ strandSheet T (1 / 2) a)
    (hb' : (F'.ball none).toFun 0 ∈ strandSheet T (1 / 2) b)
    {p : ℤ × ℤ} (hp : Even p.1) (x : A.space roundUnknot p) :
    A.dotMap F x ∘ₗ A.dotMap F' x = A.dotMap F' x ∘ₗ A.dotMap F x := by
  by_cases hab : a = b
  · subst hab
    rw [A.dotMap_eq_of_strandSheet hb hS h h' ha hb' x]
  obtain ⟨D₄, hb₄, -, hS₄⟩ := exists_radial_hasShape T k (r := 1 / 4) ⟨by norm_num, by norm_num⟩
  obtain ⟨M, Q, hM, hQ, hMc, hQc, hval⟩ := A.exists_pair_of_dotMap hb hS hb₄ hS₄ h h' ha hb'
  obtain ⟨M', Q', hM', hQ', hMc', hQc', hval'⟩ := A.exists_pair_of_dotMap hb hS hb₄ hS₄ h' h hb' ha
  have hr : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
  rw [hval hp x x d v, hval' hp x x d v]
  exact (A.of_evaluate_eq_of_exchange hM hQ hM' hQ' (isPreconnected_strandSheet hr a)
    (isPreconnected_strandSheet hr b) (strandSheet_subset hr hb₄ hS₄ a)
    (strandSheet_subset hr hb₄ hS₄ b) (disjoint_closure_strandSheet hr.1 hab)
    (disjoint_closure_strandSheet hr.1 (Ne.symm hab)).symm hQc hMc' hMc hQc' hp hp x x
    fun _ => v).symm

/-- **Two dots on one strand give zero** in `gl₂` homology. -/
theorem dotMap_comp_eq_zero {K : Type} [Field K] (A : Theory.{0} K 2)
    (hA : A.HasUnlinkValues) (hb : ∀ x, (D.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : D.surface.HasShape T (strands k (constPath k) (Icc (1 / 2) 1)))
    (h : D.IsDottedOn F) (h' : D.IsDottedOn F') {a : Strand k}
    (ha : (F.ball none).toFun 0 ∈ strandSheet T (1 / 2) a)
    (ha' : (F'.ball none).toFun 0 ∈ strandSheet T (1 / 2) a)
    (x y : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) :
    A.dotMap F x ∘ₗ A.dotMap F' y = 0 := by
  obtain ⟨D₄, hb₄, -, hS₄⟩ := exists_radial_hasShape T k (r := 1 / 4) ⟨by norm_num, by norm_num⟩
  obtain ⟨M, Q, hM, hQ, hMc, hQc, hval⟩ := A.exists_pair_of_dotMap hb hS hb₄ hS₄ h h' ha ha'
  have hr : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨O, hO, hZ⟩ := exists_isOpen_strandSheet hr.1 hS₄ a
  refine DirectSum.linearMap_ext K fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.zero_apply]
  rw [hval Even.zero x y d v]
  exact A.of_evaluate_eq_zero_of_dots hA hM hQ hO hZ (strandSheet_subset hr hb₄ hS₄ a)
    (fun z _ => isPathConnected_strandSheet_sdiff hr a z) hMc hQc x y fun _ => v

end Theory

end Lasagna

end
