/-
The fibrations of the half-turn and of the Hantzsche–Wendt manifold by coordinate lines.
-/
import Canon.Lemmas.Manifold.HalfTurn
import Canon.Lemmas.Manifold.HantzscheWendt
import Canon.Lemmas.Manifold3.SeifertIsotopy.AxisFibration
import Canon.Lemmas.Surface.CrosscapKlein

/-!
# Seifert fibrations of flat manifolds

On the half-turn manifold the lines along the axis of the screw have as base the torus modulo
inversion, with four fibres of multiplicity two, and the lines along another axis have as base a
Klein bottle over which the zero height is a section.  On the Hantzsche–Wendt manifold the lines
along one axis have as base the torus modulo inversion and a glide, with two fibres of
multiplicity two.  The reflection of the base gives both fibrations with exceptional fibres the
same invariants for both orientations.

## Main results

* `Manifold3.exists_halfTurn_sphereFibration`
* `Manifold3.exists_halfTurn_kleinFibration`
* `Manifold3.exists_hantzscheWendt_fibration`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Metric Real
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Manifold3

/-- The origin is a grid point. -/
theorem isGrid_zero : IsGrid 0 := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- The point of the torus under a point of the plane. -/
def planeToTorus (a : ℂ) : Circle × Circle :=
  (Circle.exp (2 * π * a.re), Circle.exp (2 * π * a.im))

theorem exp_two_pi_mul_eq_iff {x y : ℝ} :
    Circle.exp (2 * π * x) = Circle.exp (2 * π * y) ↔ ∃ m : ℤ, x = y + m := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  exact mul_left_cancel₀ two_pi_pos.ne' (by linarith)

theorem planeToTorus_eq_iff {a a' : ℂ} :
    planeToTorus a' = planeToTorus a ↔ IsGrid (a' - a) := by
  simp only [planeToTorus, Prod.ext_iff, exp_two_pi_mul_eq_iff, IsGrid, Complex.sub_re,
    Complex.sub_im, sub_eq_iff_eq_add']

theorem planeToTorus_surjective : Function.Surjective planeToTorus := fun u => by
  obtain ⟨x, hx⟩ := Circle.exp_surjective u.1
  obtain ⟨y, hy⟩ := Circle.exp_surjective u.2
  exact ⟨⟨x / (2 * π), y / (2 * π)⟩, Prod.ext
    (by rw [← hx]; show Circle.exp (2 * π * (x / (2 * π))) = _; congr 1; field_simp)
    (by rw [← hy]; show Circle.exp (2 * π * (y / (2 * π))) = _; congr 1; field_simp)⟩

theorem planeToTorus_neg (a : ℂ) : planeToTorus (-a) = (planeToTorus a)⁻¹ := by
  simp [planeToTorus, ← Circle.exp_neg]

theorem exp_two_pi_mul_add_half (x : ℝ) :
    Circle.exp (2 * π * (x + 1 / 2)) = -Circle.exp (2 * π * x) := by
  refine Subtype.ext ?_
  show (Circle.exp _ : ℂ) = -(Circle.exp _ : ℂ)
  rw [show 2 * π * (x + 1 / 2) = 2 * π * x + π by ring, Circle.exp_add, Circle.coe_mul]
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The self-inverse points of the circle. -/
theorem circle_inv_eq_self_iff {u : Circle} : u⁻¹ = u ↔ u ∈ ({1, -1} : Set Circle) := by
  rw [inv_eq_iff_mul_eq_one, mem_insert_iff, mem_singleton_iff, Circle.ext_iff, Circle.ext_iff,
    Circle.ext_iff, Circle.coe_mul, Circle.coe_one, ← sq, sq_eq_one_iff]
  exact Iff.rfl

theorem one_ne_neg_one_circle : (1 : Circle) ≠ -1 := fun h => by
  have h' : (1 : ℂ) = -1 := congrArg Subtype.val h
  norm_num at h'

section General

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P : ℂ × ℝ → M} {σ : ι → ℂ ≃ₗᵢ[ℝ] ℂ}
  {c : ι → ℂ} {ε d : ι → ℝ}

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The base of a fibration by axis lines is a quotient of the torus. -/
theorem IsAxisCovering.exists_torusQuotient (h : IsAxisCovering P σ c ε d)
    {S : SeifertFibration M}
    (hS : ∀ a t a' t', S.fibres (P (a, t)) (P (a', t')) ↔ ∃ i, IsGrid (a' - σ i a - c i)) :
    ∃ q : Circle × Circle → Quotient S.fibres, IsQuotientMap q ∧
      (∀ a t, q (planeToTorus a) = S.fibreMk (P (a, t))) ∧
      ∀ u v, q u = q v ↔
        ∃ i a, planeToTorus a = u ∧ planeToTorus (σ i a + c i) = v := by
  have := S.t2Space_fibreSpace
  choose g hg using planeToTorus_surjective
  let q : Circle × Circle → Quotient S.fibres := fun u => S.fibreMk (P (g u, 0))
  have hq : ∀ a t, q (planeToTorus a) = S.fibreMk (P (a, t)) := fun a t => by
    have hm := planeToTorus_eq_iff.1 (hg (planeToTorus a))
    obtain ⟨i, hi⟩ := (hS a t a t).1 (S.fibres.refl _)
    refine (S.fibreMk_eq_iff.2 ((hS a t _ 0).2 ⟨i, ?_⟩)).symm
    rw [show g (planeToTorus a) - σ i a - c i =
      g (planeToTorus a) - a + (a - σ i a - c i) by ring]
    exact hm.add hi
  have hp : IsQuotientMap planeToTorus := by
    have hexp : IsOpenMap fun x : ℝ => Circle.exp (2 * π * x) :=
      isLocalHomeomorph_circleExp.isOpenMap.comp
        (Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne').isOpenMap
    have hopen : IsOpenMap planeToTorus :=
      (hexp.prodMap hexp).comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap
    exact hopen.isQuotientMap (by unfold planeToTorus; fun_prop) planeToTorus_surjective
  have hc : Continuous q := hp.continuous_iff.2 <| by
    refine Continuous.congr ?_ fun a => (hq a 0).symm
    exact S.continuous_fibreMk.comp
      (h.isLocalHomeomorph.continuous.comp (continuous_id.prodMk continuous_const))
  have hs : Function.Surjective q := fun b => by
    obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    obtain ⟨⟨a, t⟩, rfl⟩ := h.surjective x
    exact ⟨planeToTorus a, hq a t⟩
  refine ⟨q, hc.isClosedMap.isQuotientMap hc hs, hq, fun u v => ⟨fun huv => ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := (hS _ _ _ _).1 (S.fibreMk_eq_iff.1 huv)
    refine ⟨i, g u, hg u, ?_⟩
    rw [← hg v]
    refine (planeToTorus_eq_iff.2 ?_).symm
    rwa [sub_add_eq_sub_sub]
  · rintro ⟨i, a, rfl, rfl⟩
    rw [hq a 0, hq (σ i a + c i) 0]
    refine S.fibreMk_eq_iff.2 ((hS _ _ _ _).2 ⟨i, ?_⟩)
    rw [show σ i a + c i - σ i a - c i = 0 by ring]
    exact isGrid_zero

end General

/-- The coordinates of `ℝ³` read as a point of the base and a height. -/
def axisCoord (π₃ : Equiv.Perm (Fin 3)) (x : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ![x.2, x.1.re, x.1.im] (π₃ i)

/-- The reordered coordinates are a homeomorphism. -/
def axisCoordHomeomorph (π₃ : Equiv.Perm (Fin 3)) : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := axisCoord π₃
  invFun y := (⟨y (π₃.symm 1), y (π₃.symm 2)⟩, y (π₃.symm 0))
  left_inv x := by simp [axisCoord]
  right_inv y := by
    ext i
    obtain ⟨j, rfl⟩ := π₃.symm.surjective i
    fin_cases j <;> simp [axisCoord]
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    obtain ⟨j, rfl⟩ := π₃.symm.surjective i
    fin_cases j <;> simp <;> fun_prop
  continuous_invFun := by
    have h : ∀ i : Fin 3, Continuous fun y : EuclideanSpace ℝ (Fin 3) => y i := fun i =>
      PiLp.continuous_apply 2 _ i
    exact (Complex.equivRealProdCLM.symm.continuous.comp ((h _).prodMk (h _))).prodMk (h _)

/-- The reordered coordinates of a point. -/
theorem axisCoordHomeomorph_apply (π₃ : Equiv.Perm (Fin 3)) (x : ℂ × ℝ) (i : Fin 3) :
    axisCoordHomeomorph π₃ x i = ![x.2, x.1.re, x.1.im] (π₃ i) := rfl

open Manifold in
/-- The lines along the axis of the screw of the half-turn manifold. -/
theorem isAxisCovering_halfTurn_axis :
    IsAxisCovering (fun x => HalfTurn.proj (axisCoordHomeomorph 1 x))
      ![LinearIsometryEquiv.refl ℝ ℂ, LinearIsometryEquiv.neg ℝ] (fun _ => 0) (fun _ => 1)
      ![0, 1 / 2] := by
  refine ⟨HalfTurn.isLocalHomeomorph_proj.comp (axisCoordHomeomorph 1).isLocalHomeomorph,
    HalfTurn.proj_surjective.comp (axisCoordHomeomorph 1).surjective, fun a t a' t' => ?_,
    fun i a hi => ?_⟩
  · rw [HalfTurn.proj_eq_proj_iff_exists]
    simp only [Fin.exists_fin_two, Fin.forall_fin_succ, IsGrid, axisCoordHomeomorph_apply]
    simp
    constructor
    · rintro (⟨⟨l, hl⟩, ⟨m, hm⟩, ⟨n, hn⟩⟩ | ⟨⟨l, hl⟩, ⟨m, hm⟩, ⟨n, hn⟩⟩)
      · exact Or.inl ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, ⟨l, by linarith⟩⟩
      · exact Or.inr ⟨⟨⟨m, by linarith⟩, ⟨n, by linarith⟩⟩, ⟨l, by linarith⟩⟩
    · rintro (⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, ⟨l, hl⟩⟩ | ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, ⟨l, hl⟩⟩)
      · exact Or.inl ⟨⟨l, by linarith⟩, ⟨m, hm⟩, ⟨n, hn⟩⟩
      · exact Or.inr ⟨⟨l, by linarith⟩, ⟨m, by linarith⟩, ⟨n, by linarith⟩⟩
  · fin_cases i
    · exact Or.inl ⟨fun z => rfl, rfl, 0, by simp⟩
    · exact Or.inr ⟨fun z => by simp, rfl, 0, by simp⟩

open Manifold in
/-- The lines of the half-turn manifold along an axis across that of the screw. -/
theorem isAxisCovering_halfTurn_cross :
    IsAxisCovering (fun x => HalfTurn.proj (axisCoordHomeomorph ⟨![2, 0, 1], ![1, 2, 0],
        by decide, by decide⟩ x))
      ![LinearIsometryEquiv.refl ℝ ℂ, Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)]
      ![0, Complex.I / 2] ![1, -1] (fun _ => 0) := by
  refine ⟨HalfTurn.isLocalHomeomorph_proj.comp (axisCoordHomeomorph _).isLocalHomeomorph,
    HalfTurn.proj_surjective.comp (axisCoordHomeomorph _).surjective, fun a t a' t' => ?_,
    fun i a hi => ?_⟩
  · rw [HalfTurn.proj_eq_proj_iff_exists]
    simp only [Fin.exists_fin_two, Fin.forall_fin_succ, IsGrid, axisCoordHomeomorph_apply]
    simp
    constructor
    · rintro (⟨⟨l, hl⟩, ⟨m, hm⟩, ⟨n, hn⟩⟩ | ⟨⟨l, hl⟩, ⟨m, hm⟩, ⟨n, hn⟩⟩)
      · exact Or.inl ⟨⟨⟨n, hn⟩, ⟨l, hl⟩⟩, ⟨m, by linarith⟩⟩
      · exact Or.inr ⟨⟨⟨n, by linarith⟩, ⟨l, by linarith⟩⟩, ⟨m, by linarith⟩⟩
    · rintro (⟨⟨⟨n, hn⟩, ⟨l, hl⟩⟩, ⟨m, hm⟩⟩ | ⟨⟨⟨n, hn⟩, ⟨l, hl⟩⟩, ⟨m, hm⟩⟩)
      · exact Or.inl ⟨⟨l, hl⟩, ⟨m, by linarith⟩, ⟨n, hn⟩⟩
      · exact Or.inr ⟨⟨l, by linarith⟩, ⟨m, by linarith⟩, ⟨n, by linarith⟩⟩
  · fin_cases i
    · exact Or.inl ⟨fun z => rfl, rfl, 0, by simp⟩
    · obtain ⟨m, hm⟩ := hi.2
      simp at hm
      have h : (2 * m + 1 : ℤ) = 0 := by
        exact_mod_cast (show (2 * (m : ℝ) + 1 : ℝ) = 0 by linarith)
      omega

/-- The coordinate of the base of the lines of the Hantzsche–Wendt manifold along the first axis,
moved so that a screw fixes the origin. -/
def hantzscheWendtCoord : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  ((Homeomorph.addRight ((1 / 4 : ℝ) : ℂ)).prodCongr (Homeomorph.refl ℝ)).trans
    (axisCoordHomeomorph 1)

/-- The moved coordinates of a point. -/
theorem hantzscheWendtCoord_apply (x : ℂ × ℝ) (i : Fin 3) :
    hantzscheWendtCoord x i = ![x.2, x.1.re + 1 / 4, x.1.im] i := by
  fin_cases i <;> simp [hantzscheWendtCoord, axisCoordHomeomorph_apply]

open Manifold in
/-- The lines of the Hantzsche–Wendt manifold along the first axis. -/
theorem isAxisCovering_hantzscheWendt :
    IsAxisCovering (fun x => HantzscheWendt.proj (hantzscheWendtCoord x))
      ![LinearIsometryEquiv.refl ℝ ℂ, LinearIsometryEquiv.neg ℝ, Complex.conjLIE,
        Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)]
      ![0, 0, ⟨1 / 2, 1 / 2⟩, ⟨-(1 / 2), 1 / 2⟩] ![1, 1, -1, -1] ![0, 1 / 2, 0, 1 / 2] := by
  refine ⟨HantzscheWendt.isLocalHomeomorph_proj.comp hantzscheWendtCoord.isLocalHomeomorph,
    HantzscheWendt.proj_surjective.comp hantzscheWendtCoord.surjective, fun a t a' t' => ?_,
    fun i a hi => ?_⟩
  · rw [HantzscheWendt.proj_eq_proj_iff_exists]
    simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Fin.forall_fin_succ, IsGrid,
      hantzscheWendtCoord_apply]
    simp
    constructor
    · rintro (⟨⟨l, hl⟩, ⟨m, hm⟩, ⟨n, hn⟩⟩ | ⟨⟨l, hl⟩, ⟨m, hm⟩, ⟨n, hn⟩⟩ |
        ⟨⟨l, hl⟩, ⟨m, hm⟩, ⟨n, hn⟩⟩ | ⟨⟨l, hl⟩, ⟨m, hm⟩, ⟨n, hn⟩⟩)
      · exact Or.inl ⟨⟨⟨m, by linarith⟩, ⟨n, hn⟩⟩, ⟨l, by linarith⟩⟩
      · exact Or.inr (Or.inl ⟨⟨⟨m, by linarith⟩, ⟨n, by linarith⟩⟩, ⟨l, by linarith⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨⟨m, by linarith⟩, ⟨n, by linarith⟩⟩, ⟨l, by linarith⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨⟨m, by linarith⟩, ⟨n, by linarith⟩⟩, ⟨l, by linarith⟩⟩))
    · rintro (⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, ⟨l, hl⟩⟩ | ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, ⟨l, hl⟩⟩ |
        ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, ⟨l, hl⟩⟩ | ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, ⟨l, hl⟩⟩)
      · exact Or.inl ⟨⟨l, by linarith⟩, ⟨m, by linarith⟩, ⟨n, hn⟩⟩
      · exact Or.inr (Or.inl ⟨⟨l, by linarith⟩, ⟨m, by linarith⟩, ⟨n, by linarith⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨l, by linarith⟩, ⟨m, by linarith⟩, ⟨n, by linarith⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨l, by linarith⟩, ⟨m, by linarith⟩, ⟨n, by linarith⟩⟩))
  · have hodd : ∀ {m : ℤ}, (m : ℝ) = -(1 / 2) → False := fun {m} h => by
      have : (2 * m + 1 : ℤ) = 0 := by
        exact_mod_cast (show (2 * (m : ℝ) + 1 : ℝ) = 0 by linarith)
      omega
    fin_cases i
    · exact Or.inl ⟨fun z => rfl, rfl, 0, by simp⟩
    · exact Or.inr ⟨fun z => by simp, rfl, 0, by simp⟩
    · obtain ⟨m, hm⟩ := hi.1
      simp at hm
      exact (hodd (m := m) (by linarith)).elim
    · obtain ⟨m, hm⟩ := hi.2
      simp at hm
      exact (hodd (m := m) (by linarith)).elim

open Manifold in
/-- **The half-turn manifold over the sphere.** -/
theorem exists_halfTurn_sphereFibration :
    ∃ S : SeifertFibration HalfTurn,
      (∃ q : Circle × Circle → Quotient S.fibres, IsQuotientMap q ∧
        ∀ u v, q u = q v ↔ v = u ∨ v = u⁻¹) ∧
      S.regularPartᶜ.ncard = 4 ∧
      (∀ b ∉ S.regularPart, ∃ (p : ℤ) (φ : ℂ × Circle → HalfTurn) (j : ℂ → Quotient S.fibres),
        S.IsTubeChart p 2 φ j ∧ j 0 = b) ∧
      ∀ (o : Manifold.Orientation (𝓡 3) HalfTurn) (I : SeifertSymbol),
        S.HasInvariants o I → S.HasInvariants (-o) I := by
  have h := isAxisCovering_halfTurn_axis
  obtain ⟨S, hS, hreg, hexc⟩ := h.exists_seifertFibration HalfTurn.orientation
  obtain ⟨q, hq, hqP, hker⟩ := h.exists_torusQuotient hS
  have hker' : ∀ u v, q u = q v ↔ v = u ∨ v = u⁻¹ := fun u v => by
    rw [hker]
    constructor
    · rintro ⟨i, a, rfl, rfl⟩
      fin_cases i
      · exact Or.inl (by simp)
      · exact Or.inr (by simp [← planeToTorus_neg])
    · obtain ⟨a, rfl⟩ := planeToTorus_surjective u
      rintro (rfl | rfl)
      · exact ⟨0, a, rfl, by simp⟩
      · exact ⟨1, a, rfl, by simp [← planeToTorus_neg]⟩
  have hcompl : S.regularPartᶜ = q '' (({1, -1} : Set Circle) ×ˢ ({1, -1} : Set Circle)) := by
    ext b
    obtain ⟨u, rfl⟩ := hq.surjective b
    obtain ⟨a, rfl⟩ := planeToTorus_surjective u
    have hfix : (planeToTorus a)⁻¹ = planeToTorus a ↔
        q (planeToTorus a) ∈ S.regularPartᶜ := by
      rw [← planeToTorus_neg, eq_comm, planeToTorus_eq_iff, mem_compl_iff, hqP a 0, hreg a 0,
        Fin.exists_fin_two]
      refine ⟨fun hg => Or.inr ⟨by simpa using hg, fun z => by simp⟩, ?_⟩
      rintro (⟨-, h0⟩ | ⟨hg, -⟩)
      · exact absurd (h0 1) (by norm_num)
      · simpa using hg
    constructor
    · intro hb
      have h2 := Prod.ext_iff.1 (hfix.2 hb)
      exact mem_image_of_mem q ⟨circle_inv_eq_self_iff.1 h2.1, circle_inv_eq_self_iff.1 h2.2⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, hu⟩
      have hu' : u⁻¹ = u :=
        Prod.ext (circle_inv_eq_self_iff.2 hu1) (circle_inv_eq_self_iff.2 hu2)
      refine hfix.1 ?_
      rcases (hker' _ _).1 hu with he | he <;> rw [he]
      · exact hu'
      · rw [inv_inv, hu']
  refine ⟨S, ⟨q, hq, hker'⟩, ?_, hexc, fun o I hI =>
    h.hasInvariants_neg hS (fun i z => ?_) (fun i => ?_) hI⟩
  · rw [hcompl, Set.InjOn.ncard_image, ncard_prod, ncard_pair one_ne_neg_one_circle]
    rintro u hu v hv huv
    rcases (hker' u v).1 huv with he | he
    · exact he.symm
    · rw [he]
      exact (Prod.ext (circle_inv_eq_self_iff.2 hu.1) (circle_inv_eq_self_iff.2 hu.2) :
        u⁻¹ = u).symm
  · fin_cases i <;> simp
  · simpa using isGrid_zero

open Manifold in
/-- **The half-turn manifold over the Klein bottle.** -/
theorem exists_halfTurn_kleinFibration :
    ∃ S : SeifertFibration HalfTurn, Surface.IsNonorientableOfGenus (Quotient S.fibres) 2 ∧
      ∃ s, S.IsSectionOn univ ∅ s := by
  have h := isAxisCovering_halfTurn_cross
  obtain ⟨S, hS, -, -⟩ := h.exists_seifertFibration HalfTurn.orientation
  obtain ⟨q, hq, hqP, hker⟩ := h.exists_torusQuotient hS
  have := S.t2Space_fibreSpace
  refine ⟨S, Surface.isNonorientableOfGenus_two_of_glide hq fun u v => ?_, ?_⟩
  · rw [hker]
    have hglide : ∀ a : ℂ, planeToTorus (-conj a + Complex.I / 2) =
        ((planeToTorus a).1⁻¹, -(planeToTorus a).2) := fun a => by
      simp only [planeToTorus, ← Circle.exp_neg]
      refine Prod.ext (by simp) ?_
      simpa using exp_two_pi_mul_add_half a.im
    constructor
    · rintro ⟨i, a, rfl, rfl⟩
      fin_cases i
      · exact Or.inl (by simp)
      · exact Or.inr (by simpa using hglide a)
    · obtain ⟨a, rfl⟩ := planeToTorus_surjective u
      rintro (rfl | rfl)
      · exact ⟨0, a, rfl, by simp⟩
      · exact ⟨1, a, rfl, by simpa using hglide a⟩
  · let P : ℂ × ℝ → HalfTurn := fun x => HalfTurn.proj (axisCoordHomeomorph
      ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩ x)
    choose g hg using h.surjective
    let z : HalfTurn → HalfTurn := fun x => P ((g x).1, 0)
    have hz : ∀ a t, z (P (a, t)) = P (a, 0) := fun a t => by
      obtain ⟨i, hi, -⟩ := (h.eq_iff a t _ _).1 (hg (P (a, t))).symm
      exact ((h.eq_iff _ _ _ _).2 ⟨i, hi, 0, by simp⟩).symm
    have hrel : ∀ x y, S.fibres x y → z x = z y := fun x y hxy => by
      obtain ⟨⟨a, t⟩, rfl⟩ := h.surjective x
      obtain ⟨⟨a', t'⟩, rfl⟩ := h.surjective y
      obtain ⟨i, hi⟩ := (hS a t a' t').1 hxy
      exact (hz a t).trans (((h.eq_iff _ _ _ _).2 ⟨i, hi, 0, by simp⟩).trans (hz a' t').symm)
    have hPq : IsQuotientMap P := h.isLocalHomeomorph.isOpenMap.isQuotientMap
      h.isLocalHomeomorph.continuous h.surjective
    have hzc : Continuous z := hPq.continuous_iff.2
      ((h.isLocalHomeomorph.continuous.comp (continuous_fst.prodMk continuous_const)).congr
        fun x => (hz x.1 x.2).symm)
    refine ⟨Quotient.lift z hrel, finite_empty, (hzc.quotient_lift _).continuousOn,
      fun b _ => ?_⟩
    obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    obtain ⟨⟨a, t⟩, rfl⟩ := h.surjective x
    show S.fibreMk (z (P (a, t))) = _
    rw [hz]
    obtain ⟨i, hi⟩ := (hS a t a t).1 (S.fibres.refl _)
    exact S.fibreMk_eq_iff.2 ((hS a 0 a t).2 ⟨i, hi⟩)

open Manifold in
/-- **The Hantzsche–Wendt manifold over the projective plane.** -/
theorem exists_hantzscheWendt_fibration :
    ∃ S : SeifertFibration HantzscheWendt,
      (∃ q : Circle × Circle → Quotient S.fibres, IsQuotientMap q ∧
        ∀ u v, q u = q v ↔
          v = u ∨ v = u⁻¹ ∨ v = (-u.1, -u.2⁻¹) ∨ v = (-u.1⁻¹, -u.2)) ∧
      S.regularPartᶜ.ncard = 2 ∧
      (∀ b ∉ S.regularPart,
        ∃ (p : ℤ) (φ : ℂ × Circle → HantzscheWendt) (j : ℂ → Quotient S.fibres),
          S.IsTubeChart p 2 φ j ∧ j 0 = b) ∧
      ∀ (o : Manifold.Orientation (𝓡 3) HantzscheWendt) (I : SeifertSymbol),
        S.HasInvariants o I → S.HasInvariants (-o) I := by
  have h := isAxisCovering_hantzscheWendt
  obtain ⟨S, hS, hreg, hexc⟩ := h.exists_seifertFibration HantzscheWendt.orientation
  obtain ⟨q, hq, hqP, hker⟩ := h.exists_torusQuotient hS
  have hg2 : ∀ a : ℂ, planeToTorus (conj a + (⟨1 / 2, 1 / 2⟩ : ℂ)) =
      (-(planeToTorus a).1, -(planeToTorus a).2⁻¹) := fun a => by
    simp only [planeToTorus, ← Circle.exp_neg, ← exp_two_pi_mul_add_half]
    refine Prod.ext (by simp) ?_
    simp only [Complex.add_im, Complex.conj_im]
    rw [← mul_neg, exp_two_pi_mul_add_half]
  have hg3 : ∀ a : ℂ, planeToTorus (-conj a + (⟨-(1 / 2), 1 / 2⟩ : ℂ)) =
      (-(planeToTorus a).1⁻¹, -(planeToTorus a).2) := fun a => by
    simp only [planeToTorus, ← Circle.exp_neg, ← exp_two_pi_mul_add_half]
    refine Prod.ext ?_ (by simp)
    simp only [Complex.add_re, Complex.neg_re, Complex.conj_re]
    rw [← mul_neg, ← exp_two_pi_mul_add_half, exp_two_pi_mul_eq_iff]
    exact ⟨-1, by push_cast; ring⟩
  have hker' : ∀ u v, q u = q v ↔
      v = u ∨ v = u⁻¹ ∨ v = (-u.1, -u.2⁻¹) ∨ v = (-u.1⁻¹, -u.2) := fun u v => by
    rw [hker]
    constructor
    · rintro ⟨i, a, rfl, rfl⟩
      fin_cases i
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp [← planeToTorus_neg]))
      · exact Or.inr (Or.inr (Or.inl (by simpa using hg2 a)))
      · exact Or.inr (Or.inr (Or.inr (by simpa using hg3 a)))
    · obtain ⟨a, rfl⟩ := planeToTorus_surjective u
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, a, rfl, by simp⟩
      · exact ⟨1, a, rfl, by simp [← planeToTorus_neg]⟩
      · exact ⟨2, a, rfl, by simpa using hg2 a⟩
      · exact ⟨3, a, rfl, by simpa using hg3 a⟩
  have hneg : ∀ u : Circle, -(-u) = u := fun u => Subtype.ext (neg_neg (u : ℂ))
  have hinv : ∀ u : Circle, (-u)⁻¹ = -u⁻¹ := fun u => Subtype.ext (by
    show ((-u : Circle)⁻¹ : ℂ) = -((u⁻¹ : Circle) : ℂ)
    rw [Circle.coe_inv]
    exact inv_neg)
  have hfix : ∀ u, q u ∈ S.regularPartᶜ ↔ u⁻¹ = u := fun u => by
    obtain ⟨a, rfl⟩ := planeToTorus_surjective u
    rw [← planeToTorus_neg, eq_comm (a := planeToTorus (-a)), planeToTorus_eq_iff, mem_compl_iff,
      hqP a 0, hreg a 0]
    constructor
    · rintro ⟨i, hg, hσ⟩
      fin_cases i
      · exact absurd (hσ 1) (by norm_num)
      · simpa using hg
      · exact absurd (hσ 1) (by norm_num)
      · exact absurd (hσ Complex.I) (by norm_num [Complex.ext_iff])
    · exact fun hg => ⟨1, by simpa using hg, fun z => by simp⟩
  have hcompl : S.regularPartᶜ = q '' {(1, 1), (1, -1)} := by
    ext b
    constructor
    · intro hb
      obtain ⟨u, rfl⟩ := hq.surjective b
      have hu := Prod.ext_iff.1 ((hfix u).1 hb)
      obtain ⟨u1, u2⟩ := u
      have h1 := circle_inv_eq_self_iff.1 hu.1
      have h2 := circle_inv_eq_self_iff.1 hu.2
      simp only [mem_insert_iff, mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact mem_image_of_mem q (Or.inl rfl)
      · exact mem_image_of_mem q (Or.inr rfl)
      · exact ⟨(1, -1), Or.inr rfl, (hker' _ _).2 (Or.inr (Or.inr (Or.inl
          (by simp [hinv, hneg]))))⟩
      · exact ⟨(1, 1), Or.inl rfl, (hker' _ _).2 (Or.inr (Or.inr (Or.inl (by simp))))⟩
    · rintro ⟨u, rfl | rfl, rfl⟩
      · exact (hfix _).2 (by simp)
      · exact (hfix _).2 (Prod.ext (by simp) (circle_inv_eq_self_iff.2 (Or.inr rfl)))
  refine ⟨S, ⟨q, hq, hker'⟩, ?_, hexc, fun o I hI =>
    h.hasInvariants_neg hS (fun i z => ?_) (fun i => ?_) hI⟩
  · rw [hcompl, Set.InjOn.ncard_image, ncard_pair (by simp [one_ne_neg_one_circle])]
    have hne : q (1, 1) ≠ q (1, -1) := fun he => by
      have h1 := one_ne_neg_one_circle
      rcases (hker' _ _).1 he with e | e | e | e <;> simp [h1, h1.symm] at e
    rintro u hu v hv huv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [rfl, absurd huv hne, absurd huv.symm hne, rfl]
  · fin_cases i <;> simp
  · fin_cases i
    · simpa using isGrid_zero
    · simpa using isGrid_zero
    · exact ⟨⟨0, by simp⟩, ⟨-1, by simp; ring⟩⟩
    · exact ⟨⟨0, by simp⟩, ⟨-1, by simp; ring⟩⟩

end Manifold3
