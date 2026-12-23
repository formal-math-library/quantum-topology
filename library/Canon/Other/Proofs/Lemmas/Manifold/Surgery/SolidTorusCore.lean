import Canon.Other.Proofs.Lemmas.Topology.CutCover
import Canon.Other.Proofs.Lemmas.Topology.ExtendHom
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Loops off the core of a solid torus in a space

Let a space contain a solid torus with open interior and let `U` be the complement of its core.
The loops in `U` give all of the fundamental group of the space, and a homomorphism of the group
of `U` that kills small loops and every loop that runs in the meridian circle extends to it.

## Main results

* `Canon.SolidTorusCore.surjective_map_coreCompl`
* `Canon.SolidTorusCore.exists_perm_extending_coreCompl`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

/-- A homomorphism kills the loops that run through a map: every based conjugate of the image of
a loop of the source goes to one. -/
def KillsLoopsThrough {x₀ : X} (ψ : FundamentalGroup X x₀ →* G) (F : C(Y, X)) : Prop :=
  ∀ (y : Y) (c : Path x₀ (F y)) (l : Path y y),
    ψ (FundamentalGroup.fromPath (mk ((c.trans (l.map F.continuous)).trans c.symm))) = 1

/-- Killing the loops through a map depends on its homotopy class only. -/
theorem KillsLoopsThrough.of_homotopic {x₀ : X} {ψ : FundamentalGroup X x₀ →* G} {F F' : C(Y, X)}
    (h : KillsLoopsThrough ψ F') (hom : F.Homotopic F') : KillsLoopsThrough ψ F := by
  intro y c l
  obtain ⟨H⟩ := hom
  convert h y (c.trans (H.evalAt y)) l using 3
  have e := Path.Homotopic.map_trans_evalAt H l
  rw [← Path.Homotopic.Quotient.eq] at e
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e ⊢
  have hsymm : ((mk c).trans (mk (H.evalAt y))).symm =
      (mk (H.evalAt y)).symm.trans (mk c).symm := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
    simp
  rw [hsymm]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (mk (H.evalAt y)), ← e]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (mk (H.evalAt y)) (mk (H.evalAt y)).symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- The loops through a composite run through the outer map. -/
theorem KillsLoopsThrough.comp {Z : Type*} [TopologicalSpace Z] {x₀ : X}
    {ψ : FundamentalGroup X x₀ →* G} {F : C(Y, X)} (h : KillsLoopsThrough ψ F) (g : C(Z, Y)) :
    KillsLoopsThrough ψ (F.comp g) := fun z c l => h (g z) c (l.map g.continuous)

namespace SolidTorusCore

open SolidTorus

variable {h : SolidTorus → X}

/-- The complement of the core. -/
def coreCompl (h : SolidTorus → X) : Set X := (range (h ∘ core))ᶜ

theorem isOpen_coreCompl [T2Space X] (hh : IsClosedEmbedding h) : IsOpen (coreCompl h) :=
  (isCompact_range (hh.continuous.comp (by unfold core; fun_prop))).isClosed.isOpen_compl

theorem mem_coreCompl_iff (hh : IsClosedEmbedding h) (p : SolidTorus) :
    h p ∈ coreCompl h ↔ (p.2 : ℂ) ≠ 0 := by
  constructor
  · exact fun hp h0 => hp ⟨p.1, congrArg h (Prod.ext rfl (Subtype.ext h0.symm))⟩
  · rintro hp ⟨z, hz⟩
    exact hp (congrArg (fun q : SolidTorus => (q.2 : ℂ)) (hh.injective hz)).symm

/-- The meridian circle in the complement of the core. -/
def meridianCircle (hh : IsClosedEmbedding h) : C(Circle, coreCompl h) :=
  ⟨fun w => ⟨h (boundaryMap (1, w)), (mem_coreCompl_iff hh _).2 (Circle.coe_ne_zero w)⟩,
    (hh.continuous.comp (continuous_boundaryMap.comp (by fun_prop))).subtype_mk _⟩

/-- A piece of the solid torus about a point of the core. -/
def piece (a : ℝ) (δ : ℝ) : Set SolidTorus :=
  {p | 0 < ((p.1 * (Circle.exp a)⁻¹ : Circle) : ℂ).re ∧
    |Complex.arg ((p.1 * (Circle.exp a)⁻¹ : Circle) : ℂ)| < δ ∧ ‖(p.2 : ℂ)‖ < δ}

theorem isOpen_piece (a δ : ℝ) : IsOpen (piece a δ) := by
  have hc : Continuous fun p : SolidTorus => ((p.1 * (Circle.exp a)⁻¹ : Circle) : ℂ) := by fun_prop
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  have harg : ContinuousAt (fun q : SolidTorus =>
      |Complex.arg ((q.1 * (Circle.exp a)⁻¹ : Circle) : ℂ)|) p :=
    (ContinuousAt.comp (g := Complex.arg)
      (f := fun q : SolidTorus => ((q.1 * (Circle.exp a)⁻¹ : Circle) : ℂ))
      (Complex.continuousAt_arg (Or.inl hp.1)) hc.continuousAt).abs
  filter_upwards [hc.continuousAt.eventually (isOpen_lt continuous_const Complex.continuous_re
      |>.mem_nhds hp.1), harg.eventually (Iio_mem_nhds hp.2.1),
    (isOpen_lt (f := fun q : SolidTorus => ‖(q.2 : ℂ)‖) (by fun_prop) continuous_const).mem_nhds
      hp.2.2] with q h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem piece_subset_openPart {a δ : ℝ} (hδ : δ ≤ 1) : piece a δ ⊆ openPart :=
  fun _ hp => hp.2.2.trans_le hδ

theorem core_mem_piece (a : ℝ) {δ : ℝ} (hδ : 0 < δ) : core (Circle.exp a) ∈ piece a δ := by
  show 0 < ((Circle.exp a * (Circle.exp a)⁻¹ : Circle) : ℂ).re ∧
    |Complex.arg ((Circle.exp a * (Circle.exp a)⁻¹ : Circle) : ℂ)| < δ ∧ ‖(0 : ℂ)‖ < δ
  rw [mul_inv_cancel]
  simp [hδ]

/-- The coordinates of a piece, a convex set. -/
def box (δ : ℝ) : Set (ℝ × ℂ) := Ioo (-δ) δ ×ˢ Metric.ball 0 δ

/-- A piece is a box. -/
def pieceHomeomorph (a : ℝ) {δ : ℝ} (hδ : δ ≤ 1) : piece a δ ≃ₜ box δ where
  toFun p := ⟨(Complex.arg ((p.1.1 * (Circle.exp a)⁻¹ : Circle) : ℂ), (p.1.2 : ℂ)),
    abs_lt.1 p.2.2.1, mem_ball_zero_iff.2 p.2.2.2⟩
  invFun q := ⟨(Circle.exp (a + q.1.1), ⟨q.1.2, mem_closedBall_zero_iff.2
      ((mem_ball_zero_iff.1 q.2.2).le.trans hδ)⟩), by
    have h1 : |q.1.1| < Real.pi / 2 := (abs_lt.2 q.2.1).trans_le <| hδ.trans <| by
      linarith [Real.two_le_pi]
    have he : Circle.exp (a + q.1.1) * (Circle.exp a)⁻¹ = Circle.exp q.1.1 := by
      rw [Circle.exp_add, mul_comm (Circle.exp a), mul_inv_cancel_right]
    refine ⟨?_, ?_, mem_ball_zero_iff.1 q.2.2⟩
    · show 0 < ((Circle.exp (a + q.1.1) * (Circle.exp a)⁻¹ : Circle) : ℂ).re
      rw [he, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_pos_of_mem_Ioo (abs_lt.1 h1)
    · show |Complex.arg ((Circle.exp (a + q.1.1) * (Circle.exp a)⁻¹ : Circle) : ℂ)| < δ
      rw [he, Circle.arg_exp]
      · exact abs_lt.2 q.2.1
      · linarith [(abs_lt.1 h1).1, Real.pi_pos]
      · linarith [(abs_lt.1 h1).2, Real.pi_pos]⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    show Circle.exp (a + Complex.arg ((p.1.1 * (Circle.exp a)⁻¹ : Circle) : ℂ)) = p.1.1
    rw [Circle.exp_add, Circle.exp_arg, mul_comm, inv_mul_cancel_right]
  right_inv q := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    show Complex.arg ((Circle.exp (a + q.1.1) * (Circle.exp a)⁻¹ : Circle) : ℂ) = q.1.1
    have h1 : |q.1.1| < Real.pi := (abs_lt.2 q.2.1).trans_le <| hδ.trans <| by
      linarith [Real.two_le_pi]
    rw [Circle.exp_add, mul_comm (Circle.exp a), mul_inv_cancel_right,
      Circle.arg_exp (abs_lt.1 h1).1 (abs_lt.1 h1).2.le]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    refine continuous_iff_continuousAt.2 fun p => ?_
    exact (Complex.continuousAt_arg (Or.inl p.2.1)).comp
      (f := fun p : piece a δ => ((p.1.1 * (Circle.exp a)⁻¹ : Circle) : ℂ)) (by fun_prop)
  continuous_invFun := by fun_prop

variable (hh : IsClosedEmbedding h) (hopen : IsOpen (h '' openPart))

include hh hopen in
theorem isOpen_image_piece (a : ℝ) {δ : ℝ} (hδ : δ ≤ 1) : IsOpen (h '' piece a δ) := by
  obtain ⟨V, hV, e⟩ := hh.isInducing.isOpen_iff.1 (isOpen_piece a δ)
  have : h '' piece a δ = V ∩ h '' openPart := by
    rw [← e]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, p, piece_subset_openPart hδ (e ▸ hp), rfl⟩
    · rintro ⟨hx, p, -, rfl⟩
      exact ⟨p, hx, rfl⟩
  exact this ▸ hV.inter hopen

include hh in
/-- Pieces are simply connected. -/
theorem isSimplyConnected_image_piece (a : ℝ) {δ : ℝ} (h0 : 0 < δ) (hδ : δ ≤ 1) :
    SimplyConnectedSpace (h '' piece a δ) := by
  have : ContractibleSpace (box δ) :=
    ((convex_Ioo (-δ) δ).prod (convex_ball 0 δ)).contractibleSpace
      ⟨(0, 0), by simp [h0], by simp [h0]⟩
  let e : (h '' piece a δ : Set X) ≃ₜ box δ :=
    ((hh.isEmbedding.homeomorphImage (piece a δ)).symm).trans (pieceHomeomorph a hδ)
  have : ContractibleSpace (h '' piece a δ : Set X) := e.toHomotopyEquiv.contractibleSpace
  infer_instance

/-- A piece without the core. -/
def puncturedBox (δ : ℝ) : Set (ℝ × ℂ) := {q | q ∈ box δ ∧ q.2 ≠ 0}

include hh in
theorem isPathConnected_piece_coreCompl (a : ℝ) {δ : ℝ} (h0 : 0 < δ) (hδ : δ ≤ 1) :
    IsPathConnected ((↑) ⁻¹' (h '' piece a δ) : Set (coreCompl h)) := by
  have hpunct : IsPathConnected (puncturedBox δ) := by
    let T : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo 0 δ
    have hT : IsPathConnected (T ×ˢ (univ : Set Circle)) :=
      (((convex_Ioo (-δ) δ).prod (convex_Ioo 0 δ)).isPathConnected
        ⟨(0, δ / 2), by simp [h0], by simp [h0]⟩).prod isPathConnected_univ
    have e : puncturedBox δ =
        (fun x : (ℝ × ℝ) × Circle => ((x.1.1, (x.1.2 : ℂ) * x.2) : ℝ × ℂ)) '' T ×ˢ univ := by
      ext q
      constructor
      · rintro ⟨⟨hq1, hq2⟩, hne⟩
        refine ⟨((q.1, ‖q.2‖), Circle.exp q.2.arg),
          ⟨⟨hq1, norm_pos_iff.2 hne, mem_ball_zero_iff.1 hq2⟩, mem_univ _⟩, ?_⟩
        refine Prod.ext rfl ?_
        show (‖q.2‖ : ℂ) * (Circle.exp q.2.arg : ℂ) = q.2
        rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      · rintro ⟨⟨⟨u, r⟩, z⟩, ⟨⟨hu, hr⟩, -⟩, rfl⟩
        refine ⟨⟨hu, mem_ball_zero_iff.2 ?_⟩, mul_ne_zero
          (Complex.ofReal_ne_zero.2 hr.1.ne') (Circle.coe_ne_zero z)⟩
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.1.le]
        exact hr.2
    exact e ▸ hT.image (by fun_prop)
  let f : puncturedBox δ → coreCompl h := fun q =>
    ⟨h ((pieceHomeomorph a hδ).symm ⟨q.1, q.2.1⟩).1, (mem_coreCompl_iff hh _).2 q.2.2⟩
  have hf : Continuous f := by
    refine (hh.continuous.comp (continuous_subtype_val.comp ?_)).subtype_mk _
    exact (pieceHomeomorph a hδ).symm.continuous.comp (by fun_prop)
  have : ((↑) ⁻¹' (h '' piece a δ) : Set (coreCompl h)) = range f := by
    ext x
    constructor
    · rintro ⟨p, hp, hpx⟩
      have hne : (p.2 : ℂ) ≠ 0 := (mem_coreCompl_iff hh _).1 (hpx ▸ x.2)
      refine ⟨⟨(pieceHomeomorph a hδ ⟨p, hp⟩).1, (pieceHomeomorph a hδ ⟨p, hp⟩).2, hne⟩, ?_⟩
      refine Subtype.ext ?_
      show h ((pieceHomeomorph a hδ).symm (pieceHomeomorph a hδ ⟨p, hp⟩)).1 = x
      rw [Homeomorph.symm_apply_apply]
      exact hpx
    · rintro ⟨q, rfl⟩
      exact ⟨_, Subtype.prop _, rfl⟩
  rw [this]
  have : PathConnectedSpace (puncturedBox δ) := isPathConnected_iff_pathConnectedSpace.1 hpunct
  exact isPathConnected_range hf

include hh in
theorem exists_piece_subset {p : X} (hp : p ∉ coreCompl h) {V : Set X} (hV : V ∈ 𝓝 p) :
    ∃ a δ, 0 < δ ∧ δ ≤ 1 ∧ p ∈ h '' piece a δ ∧ h '' piece a δ ⊆ V := by
  obtain ⟨z, rfl⟩ : p ∈ range (h ∘ core) := not_notMem.1 hp
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
  have hc : Continuous fun q : ℝ × ℂ =>
      ((Circle.exp (a + q.1), q.2) : Circle × ℂ) := by fun_prop
  have hV' : h ⁻¹' V ∈ 𝓝 (core (Circle.exp a)) := hh.continuous.continuousAt hV
  rw [nhds_prod_eq, mem_prod_iff] at hV'
  obtain ⟨S, hS, T, hT, hST⟩ := hV'
  rw [nhds_subtype, mem_comap] at hT
  obtain ⟨T', hT', hTT'⟩ := hT
  have hexp : Continuous fun u : ℝ => Circle.exp (a + u) := by fun_prop
  obtain ⟨d₁, hd₁, hS'⟩ := Metric.mem_nhds_iff.1 (hexp.continuousAt (x := (0 : ℝ))
    (show S ∈ 𝓝 (Circle.exp (a + 0)) by simpa [core] using hS))
  obtain ⟨d₂, hd₂, hT''⟩ := Metric.mem_nhds_iff.1 hT'
  refine ⟨a, min 1 (min d₁ d₂), lt_min one_pos (lt_min hd₁ hd₂), min_le_left _ _,
    ⟨_, core_mem_piece a (lt_min one_pos (lt_min hd₁ hd₂)), rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  refine hST ⟨?_, hTT' (hT'' ?_)⟩
  · have h1 := hS' (mem_ball_zero_iff.2 ((Real.norm_eq_abs _).trans_lt
      (hq.2.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))
    have h2 : Circle.exp (a + Complex.arg ((q.1 * (Circle.exp a)⁻¹ : Circle) : ℂ)) = q.1 := by
      rw [Circle.exp_add, Circle.exp_arg, mul_comm, inv_mul_cancel_right]
    exact h2 ▸ h1
  · rw [mem_ball_iff_norm]
    simpa [core] using hq.2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))

include hh in
/-- A homomorphism that kills the loops through the meridian circle kills the loops in a piece
without the core. -/
theorem kills_of_meridianCircle {K : Type*} [TopologicalSpace K] {k₀ : K}
    (ψ : FundamentalGroup K k₀ →* G) (E : C(coreCompl h, K))
    (hm : KillsLoopsThrough ψ (E.comp (meridianCircle hh))) {a δ : ℝ} (hδ : δ ≤ 1)
    {b : coreCompl h} (c : Path k₀ (E b)) (l : Path b b)
    (hl : ∀ t, (l t : X) ∈ h '' piece a δ) :
    ψ (FundamentalGroup.fromPath (mk ((c.trans (l.map E.continuous)).trans c.symm))) = 1 := by
  let S := {q : piece a δ | (q.1.2 : ℂ) ≠ 0}
  let F : C(S, coreCompl h) := ⟨fun q => ⟨h q.1.1, (mem_coreCompl_iff hh _).2 q.2⟩,
    (hh.continuous.comp (by fun_prop)).subtype_mk _⟩
  let χ : C(S, Circle) := ⟨fun q => ⟨(q.1.1.2 : ℂ) / (‖(q.1.1.2 : ℂ)‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 q.2)])⟩, by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_) _
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.2)⟩
  -- push the piece to the meridian circle
  let sc : I × S → ℝ := fun x => 1 - (x.1 : ℝ) + (x.1 : ℝ) / ‖(x.2.1.1.2 : ℂ)‖
  have hsc : ∀ x, 0 < sc x ∧ ‖(sc x : ℂ) * (x.2.1.1.2 : ℂ)‖ ≤ 1 := fun x => by
    have hn : 0 < ‖(x.2.1.1.2 : ℂ)‖ := norm_pos_iff.2 x.2.2
    have h1 := mem_closedBall_zero_iff.1 x.2.1.1.2.2
    have hpos : 0 < sc x := by
      rcases x.1.2.2.lt_or_eq with ht | ht
      · have : 0 ≤ (x.1 : ℝ) / ‖(x.2.1.1.2 : ℂ)‖ := div_nonneg x.1.2.1 hn.le
        simp only [sc]; linarith
      · simp only [sc, ht]; simpa using hn
    refine ⟨hpos, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    simp only [sc]
    rw [add_mul, div_mul_cancel₀ _ hn.ne']
    nlinarith [x.1.2.2, x.1.2.1]
  have hscc : Continuous sc := by
    refine (continuous_const.sub (by fun_prop)).add (Continuous.div (by fun_prop) (by fun_prop) ?_)
    exact fun x => norm_ne_zero_iff.2 x.2.2
  let P : C(I × S, SolidTorus) := ⟨fun x => (Circle.exp ((1 - (x.1 : ℝ)) *
      (a + Complex.arg ((x.2.1.1.1 * (Circle.exp a)⁻¹ : Circle) : ℂ))),
      ⟨(sc x : ℂ) * (x.2.1.1.2 : ℂ), mem_closedBall_zero_iff.2 (hsc x).2⟩), by
    refine Continuous.prodMk (Circle.exp.continuous.comp ?_) (Continuous.subtype_mk ?_ _)
    · refine (continuous_const.sub (by fun_prop)).mul (continuous_const.add ?_)
      have := continuous_subtype_val.comp ((pieceHomeomorph a hδ).continuous.comp
        (show Continuous fun x : I × S => x.2.1 by fun_prop))
      exact continuous_fst.comp this
    · exact (Complex.continuous_ofReal.comp hscc).mul (by fun_prop)⟩
  have hom : F.Homotopic ((meridianCircle hh).comp χ) := by
    refine ⟨⟨⟨fun x => ⟨h (P x), (mem_coreCompl_iff hh _).2 (mul_ne_zero
      (Complex.ofReal_ne_zero.2 (hsc x).1.ne') x.2.2)⟩,
      (hh.continuous.comp P.continuous).subtype_mk _⟩, fun q => ?_, fun q => ?_⟩⟩
    · refine Subtype.ext (congrArg h (Prod.ext ?_ (Subtype.ext ?_)))
      · show Circle.exp ((1 - ((0 : I) : ℝ)) *
          (a + Complex.arg ((q.1.1.1 * (Circle.exp a)⁻¹ : Circle) : ℂ))) = q.1.1.1
        rw [Set.Icc.coe_zero, sub_zero, one_mul, Circle.exp_add, Circle.exp_arg, mul_comm,
          inv_mul_cancel_right]
      · simp [P, sc]
    · refine Subtype.ext (congrArg h (Prod.ext ?_ (Subtype.ext ?_)))
      · simp [P, boundaryMap]
      · simp [P, sc, χ, boundaryMap, div_eq_inv_mul]
        rfl
  -- lift the loop to the piece
  have hmem : ∀ t, ∃ q : SolidTorus, q ∈ piece a δ ∧ h q = l t := fun t => hl t
  choose q hq hqt using hmem
  have hqc : Continuous q := hh.isInducing.continuous_iff.2 <| by
    rw [show h ∘ q = fun t => (l t : X) from funext hqt]
    fun_prop
  have hq01 : q 1 = q 0 := hh.injective (by rw [hqt, hqt, l.source, l.target])
  let y : S := ⟨⟨q 0, hq 0⟩, (mem_coreCompl_iff hh _).1 (by rw [hqt]; exact (l 0).2)⟩
  let L : Path y y :=
    { toFun := fun t => ⟨⟨q t, hq t⟩, (mem_coreCompl_iff hh _).1 (by rw [hqt]; exact (l t).2)⟩
      continuous_toFun := (hqc.subtype_mk _).subtype_mk _
      source' := rfl
      target' := Subtype.ext (Subtype.ext hq01) }
  have hy : (E.comp F) y = E b :=
    congrArg E (Subtype.ext ((hqt 0).trans (congrArg Subtype.val l.source)))
  have hmχ : KillsLoopsThrough ψ (E.comp ((meridianCircle hh).comp χ)) := hm.comp χ
  have key := (hmχ.of_homotopic ((ContinuousMap.Homotopic.refl E).comp hom)) y (c.cast rfl hy) L
  convert key using 3
  refine congrArg mk (Path.ext (funext fun t => ?_))
  simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
  split_ifs <;> first | rfl | exact congrArg E (Subtype.ext (hqt _).symm)

include hh hopen in
/-- A homomorphism that kills small loops and the loops in the meridian circle extends. -/
theorem exists_perm_extending_coreCompl [T2Space X] [LocallyPathConnectedSpace X]
    [PathConnectedSpace (coreCompl h)] {x₀ : coreCompl h}
    (ψ : FundamentalGroup (coreCompl h) x₀ →* G)
    (hsmall : ∀ p ∈ coreCompl h, ∃ V ∈ 𝓝 p, ∀ (a : coreCompl h) (c : Path x₀ a) (l : Path a a),
      (∀ t, (l t : X) ∈ V) → ψ (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) = 1)
    (hm : KillsLoopsThrough ψ (meridianCircle hh)) :
    ∃ Ψ : FundamentalGroup X x₀ →* Equiv.Perm G, ∀ γ,
      Ψ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀ γ) =
        Equiv.mulRight (ψ γ)⁻¹ := by
  refine exists_perm_extending ψ (isOpen_coreCompl hh) (fun p hp V hV => ?_) fun p => ?_
  · obtain ⟨a, δ, h0, hδ, hpW, hWV⟩ := exists_piece_subset hh hp hV
    exact ⟨_, isOpen_image_piece hh hopen a hδ, hpW, hWV,
      isPathConnected_piece_coreCompl hh a h0 hδ⟩
  by_cases hp : p ∈ coreCompl h
  · exact hsmall p hp
  obtain ⟨a, δ, h0, hδ, hpW, -⟩ := exists_piece_subset hh hp univ_mem
  exact ⟨_, (isOpen_image_piece hh hopen a hδ).mem_nhds hpW, fun b c l hl =>
    kills_of_meridianCircle hh ψ (ContinuousMap.id _) hm hδ c l hl⟩

include hh hopen in
/-- The loops off the core give all of the fundamental group. -/
theorem surjective_map_coreCompl [T2Space X] [LocallyPathConnectedSpace X]
    [PathConnectedSpace (coreCompl h)] (x₀ : coreCompl h) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(coreCompl h, X)) x₀) := by
  let ι := Option {w : ℝ × ℝ // 0 < w.2 ∧ w.2 ≤ 1}
  let N : ι → Set X := fun i => i.elim (coreCompl h) fun w => h '' piece w.1.1 w.1.2
  have hN : ∀ i, IsOpen (N i) := by
    rintro (_ | w)
    exacts [isOpen_coreCompl hh, isOpen_image_piece hh hopen _ w.2.2]
  have hcov : ∀ x, ∃ i, x ∈ N i := fun x => by
    by_cases hx : x ∈ coreCompl h
    · exact ⟨none, hx⟩
    · obtain ⟨a, δ, h0, hδ, hpW, -⟩ := exists_piece_subset hh hx univ_mem
      exact ⟨some ⟨(a, δ), h0, hδ⟩, hpW⟩
  have hR : IsPathConnected (coreCompl h) := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hdense : Dense (coreCompl h) := fun x => by
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    by_cases hx : x ∈ coreCompl h
    · exact ⟨x, mem_of_mem_nhds hV, hx⟩
    · obtain ⟨a, δ, h0, hδ, -, hWV⟩ := exists_piece_subset hh hx hV
      obtain ⟨r, hr⟩ := (isPathConnected_piece_coreCompl hh a h0 hδ).nonempty
      exact ⟨r, hWV hr, r.2⟩
  intro g
  have hg : g ∈ Subgroup.closure {γ : FundamentalGroup X (x₀ : X) |
      ∃ i a b, IsEdgeLoop (coreCompl h) (N i) a b γ} := by
    rw [closure_edgeLoop_eq_top hN hcov hR hdense x₀.2]; trivial
  refine (Subgroup.closure_le (FundamentalGroup.map _ x₀).range).2 ?_ hg
  rintro γ ⟨i, a, b, hγ⟩
  have ha := hγ.left_mem
  have hb := hγ.right_mem
  obtain ⟨pa, p, pb, hpa, hp, hpb, rfl⟩ := hγ
  obtain ⟨q, hqU, hpq⟩ : ∃ q : Path a b, range q ⊆ coreCompl h ∧ mk p = mk q := by
    rcases i with _ | w
    · exact ⟨p, hp, rfl⟩
    · have hpc := isPathConnected_piece_coreCompl hh w.1.1 w.2.1 w.2.2
      have hJ := hpc.joinedIn ⟨a, ha.2⟩ ha.1 ⟨b, hb.2⟩ hb.1
      refine ⟨hJ.somePath.map continuous_subtype_val,
        range_subset_iff.2 fun t => (hJ.somePath t).2, ?_⟩
      have : SimplyConnectedSpace (h '' piece w.1.1 w.1.2) :=
        isSimplyConnected_image_piece hh _ w.2.1 w.2.2
      let W := h '' piece w.1.1 w.1.2
      let p' : Path (⟨a, ha.1⟩ : W) ⟨b, hb.1⟩ :=
        { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
          continuous_toFun := p.continuous.subtype_mk _
          source' := Subtype.ext p.source
          target' := Subtype.ext p.target }
      let q' : Path (⟨a, ha.1⟩ : W) ⟨b, hb.1⟩ :=
        { toFun := fun t => ⟨(hJ.somePath t : X), hJ.somePath_mem t⟩
          continuous_toFun := (continuous_subtype_val.comp hJ.somePath.continuous).subtype_mk _
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by simp) }
      exact Path.Homotopic.Quotient.eq.2
        (((SimplyConnectedSpace.paths_homotopic p' q').map ⟨Subtype.val, continuous_subtype_val⟩ :))
  let liftU : ∀ {u v : X} (r : Path u v) (hu : u ∈ coreCompl h) (hv : v ∈ coreCompl h),
      range r ⊆ coreCompl h → Path (⟨u, hu⟩ : coreCompl h) ⟨v, hv⟩ := fun r _ _ hr =>
    { toFun := fun t => ⟨r t, hr ⟨t, rfl⟩⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  refine ⟨FundamentalGroup.fromPath (mk (((liftU pa x₀.2 ha.2 hpa).trans
    (liftU q ha.2 hb.2 hqU)).trans (liftU pb hb.2 x₀.2 hpb))), ?_⟩
  simp only [Path.Homotopic.Quotient.mk_trans, hpq]
  simp only [← Path.Homotopic.Quotient.mk_trans]
  exact congrArg mk (Path.ext (funext fun t => by
    simp only [Path.map_coe, Function.comp_apply, ContinuousMap.coe_mk, Path.trans_apply]
    split_ifs <;> rfl))

end SolidTorusCore

end Canon

end
