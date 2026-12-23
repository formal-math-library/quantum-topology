/-
Columns over points of four-space, and the verticals that miss a surface.
-/
import Canon.Lemmas.SurfaceKnot.StemColour
import Canon.Lemmas.SurfaceKnot.SheetsAbove
import Canon.Lemmas.SurfaceKnot.BelowBranch
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Columns over points

At a regular time a column stands over every point from which all the sheets higher up are
transverse.  So every point of the surface has a colour in a colouring, and off the surface the
points whose vertical misses it are dense.

## Main definitions

* `SurfaceKnot.Family.IsUncovered`: the vertical from a point misses the surface.

## Main results

* `SurfaceKnot.Family.IsRegularAt.exists_column_over`: the column.
* `SurfaceKnot.Family.IsRegularAt.exists_hasColour`: colours exist.
* `SurfaceKnot.Family.IsRegularAt.exists_isUncovered`: uncovered points are dense.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology unitInterval Quandles

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} (e : Family A)

/-- The vertical from a point up to the height `R + 1` misses the surface. -/
def IsUncovered (t R : ℝ) (y : E4) : Prop := ∀ s, upPath R y s ∉ e.surface t

variable {e} {t R : ℝ}

omit [TopologicalSpace M] in
/-- A finite set of heights leaves gaps next to a height. -/
theorem _root_.SurfaceKnot.eventually_gap {S : Set M} (hS : S.Finite) (f : M → ℝ) (h₀ : ℝ) :
    (∀ᶠ b in 𝓝[>] h₀, ∀ d ∈ S, h₀ < f d → b < f d) ∧
      ∀ᶠ b in 𝓝[<] h₀, ∀ d ∈ S, f d < h₀ → f d < b := by
  refine ⟨hS.eventually_all.2 fun d _ => ?_, hS.eventually_all.2 fun d _ => ?_⟩
  · rcases lt_or_ge h₀ (f d) with hlt | hge
    · exact ((eventually_lt_nhds hlt).filter_mono nhdsWithin_le_nhds).mono fun b hb _ => hb
    · exact Eventually.of_forall fun b hb => absurd hb hge.not_gt
  · rcases lt_or_ge (f d) h₀ with hlt | hge
    · exact ((eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds).mono fun b hb _ => hb
    · exact Eventually.of_forall fun b hb => absurd hb hge.not_gt

variable [CompactSpace M] [T2Space M]

/-- **A column over a point**: over `x` it starts at `b`, no point of the surface lies over `x`
from there to `h₀`, and its points, listed from the bottom, are all those higher up. -/
theorem IsRegularAt.exists_column_over (h : e.IsRegularAt t) (hR : ∀ d, e.level t d ≤ R) {x : E3}
    {b h₀ : ℝ} (hbh : b ≤ h₀)
    (hfree : ∀ d, e.shadow t d = x → e.level t d ∉ Icc b h₀)
    (himm : ∀ d, e.shadow t d = x → h₀ < e.level t d → e.IsImmersedAt t d) :
    ∃ (S : Set M) (_ : Fintype S) (C : e.Column t S) (δ ρ β : ℝ), C.IsSmall δ ρ ∧
      C.top = R + 1 ∧ 0 < β ∧ (∀ i, β * ‖C.dir i‖ < ρ) ∧ C.base = x ∧ C.bottom = b ∧
      (∀ i, h₀ + δ < C.height₀ i) ∧
      ∃ l : List S, (l.Pairwise fun i k => C.height₀ i < C.height₀ k) ∧ ∀ i, i ∈ l := by
  classical
  set S := {d | e.shadow t d = x ∧ b < e.level t d}
  have hfin : S.Finite := (h.fibre_finite x).subset fun d hd => hd.1
  let _ : Fintype S := hfin.fintype
  have hhigh : ∀ d : S, h₀ < e.level t d.1 := fun d => by
    by_contra hle
    exact hfree d.1 d.2.1 ⟨d.2.2.le, le_of_not_gt hle⟩
  let C : e.Column t S :=
    { base := x
      bottom := b
      top := R + 1
      point := Subtype.val
      point_injective := Subtype.val_injective
      shadow_point := fun d => d.2.1
      bottom_lt := fun d => d.2.2
      lt_top := fun d => by linarith [hR d.1]
      complete := fun a h1 h2 => ⟨⟨a, h1, h2.1.lt_of_ne fun heq =>
        hfree a h1 ⟨heq.le, heq ▸ hbh⟩⟩, rfl⟩
      immersed := fun d => himm d d.2.1 (hhigh d)
      sheet := fun d => (e.exists_sheetData (himm d d.2.1 (hhigh d))).some }
  have hgap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, h₀ + δ < C.height₀ i := eventually_all.2 fun i =>
    nhdsWithin_le_nhds ((continuous_const.add continuous_id).continuousAt.eventually_lt
      continuousAt_const (by show h₀ + 0 < _; rw [add_zero]; exact hhigh i))
  obtain ⟨δ, hδ, hgapδ⟩ := (C.eventually_isSeparated.and hgap).exists
  obtain ⟨ρ, hS⟩ := C.exists_isSmall hδ
  have hsmall : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ i, β * ‖C.dir i‖ < ρ := eventually_all.2 fun i =>
    nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simpa using hS.pos))
  obtain ⟨β, hβρ, hβ⟩ := (hsmall.and eventually_mem_nhdsWithin).exists
  have hmem : ∀ d, d ∈ e.sheetsAbove t (lift x b) ↔ d ∈ S := fun d => by
    rw [h.mem_sheetsAbove, proj_lift, lastCoord_lift]; rfl
  refine ⟨S, inferInstance, C, δ, ρ, β, hS, rfl, hβ, hβρ, rfl, rfl, hgapδ,
    (e.sheetsAbove t (lift x b)).pmap Subtype.mk fun d hd => (hmem d).1 hd, ?_,
    fun i => List.mem_pmap.2 ⟨i.1, (hmem i.1).2 i.2, rfl⟩⟩
  exact (h.pairwise_sheetsAbove _).pmap _ fun _ _ _ _ hlt => hlt

/-- **Every point has a colour.** -/
theorem IsRegularAt.exists_hasColour (h : e.IsRegularAt t) (hR : ∀ d, e.level t d ≤ R) (a : M)
    {X : Type*} [Quandle X] (K : e.Colouring t R X) : ∃ x, K.HasColour a x := by
  obtain ⟨b, hb, hbR, hab⟩ := ((eventually_gap (h.fibre_finite (e.shadow t a)) (e.level t)
    (e.level t a)).1.and (((eventually_lt_nhds (show e.level t a < R + 1 by linarith [hR a])
      ).filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
  have hab' : e.level t a < b := hab
  have hfree : ∀ d, e.shadow t d = e.shadow t a → e.level t d ∉ Ioc (e.level t a) b :=
    fun d hd hI => (hb d hd hI.1).not_ge hI.2
  obtain ⟨S, _, C, δ, ρ, β, hS, htop, hβ, hβρ, hbase, hbot, -, -⟩ := h.exists_column_over hR
    le_rfl (fun d hd hI => hfree d hd ⟨hab'.trans_le hI.1, hI.2⟩)
    (fun d hd hlt => by
      by_contra hn
      obtain rfl : a = d := h.branch_alone d a hn hd.symm
      exact hab'.not_gt hlt)
  refine ⟨_, hS.hasColour_foot htop hR hβ hβρ K ⟨hbase.symm, Or.inl ⟨by rw [hbot]; exact hab',
    fun h' hh' => ?_⟩⟩⟩
  rintro ⟨d, hd⟩
  rw [hbot] at hh'
  exact hfree d (by rw [Family.shadow, hd, proj_lift])
    (by rw [show e.level t d = h' by rw [Family.level, hd, lastCoord_lift]]; exact hh')

omit [CompactSpace M] [T2Space M] in
/-- High points are uncovered. -/
theorem isUncovered_of_high (hR : ∀ d, e.level t d ≤ R) {y : E4} (hy : R < lastCoord y) :
    e.IsUncovered t R y := fun s ⟨d, hd⟩ => by
  have h1 := hR d
  rw [Family.level, hd, upPath_apply, lastCoord_lift] at h1
  have : R < (1 - (s : ℝ)) * lastCoord y + (s : ℝ) * (R + 1) :=
    (convex_Ioi R) (mem_Ioi.2 hy) (mem_Ioi.2 (lt_add_one R)) (by linarith [s.2.2]) s.2.1 (by ring)
  linarith

omit [CompactSpace M] [T2Space M] in
/-- An uncovered point does not lie below a branch point. -/
theorem IsUncovered.notMem_belowBranch (hR : ∀ d, e.level t d ≤ R) {y : ↥(e.surface t)ᶜ}
    (hy : e.IsUncovered t R y.1) : y ∉ e.belowBranch t := by
  rintro ⟨b, -, hp, hlt⟩
  have hpos : 0 < R + 1 - lastCoord y.1 := by linarith [hR b]
  refine hy ⟨(e.level t b - lastCoord y.1) / (R + 1 - lastCoord y.1),
    div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith [hR b])⟩ ⟨b, ?_⟩
  rw [upPath_apply, hp]
  refine (lift_proj_lastCoord _).symm.trans (congrArg (lift (e.shadow t b)) ?_)
  show e.level t b = _
  field_simp
  ring

/-- **Uncovered points are dense** off the surface. -/
theorem IsRegularAt.exists_isUncovered (h : e.IsRegularAt t) (hR : ∀ d, e.level t d ≤ R)
    (hfin : {b | ¬ e.IsImmersedAt t b}.Finite) {y : E4} (hy : y ∉ e.surface t) {N : Set E4}
    (hN : N ∈ 𝓝 y) : ∃ z ∈ N, z ∉ e.surface t ∧ e.IsUncovered t R z := by
  classical
  obtain ⟨N', hN'N, hN'o, hyN'⟩ := mem_nhds_iff.1 hN
  obtain ⟨w, hwN', hw⟩ : ∃ w : ↥(e.surface t)ᶜ, w.1 ∈ N' ∧ w ∉ e.belowBranch t := by
    by_cases hyb : (⟨y, hy⟩ : ↥(e.surface t)ᶜ) ∈ e.belowBranch t
    · obtain ⟨W, hWN, -, -, hsc, -⟩ := exists_nhds_belowBranch hfin hyb
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (hN'o.mem_nhds hyN'))
      obtain ⟨⟨z, hz⟩⟩ : Nonempty ↥(W \ e.belowBranch t) := PathConnectedSpace.nonempty
      exact ⟨z, hWN hz.1, hz.2⟩
    · exact ⟨⟨y, hy⟩, hyN', hyb⟩
  rcases lt_or_ge R (lastCoord w.1) with hhigh | hlow
  · exact ⟨w.1, hN'N hwN', w.2, isUncovered_of_high hR hhigh⟩
  set x := proj w.1
  set h₀ := lastCoord w.1
  have hne : ∀ d, e.shadow t d = x → e.level t d ≠ h₀ := fun d hd hl =>
    w.2 ⟨d, (eq_of_proj_lastCoord hd hl)⟩
  obtain ⟨b, hb, hbh⟩ := ((eventually_gap (h.fibre_finite x) (e.level t) h₀).2.and
    eventually_mem_nhdsWithin).exists
  have hbh' : b < h₀ := hbh
  obtain ⟨S, _, C, δ, ρ, β, hS, htop, -, -, hbase, hbot, hgap, -⟩ := h.exists_column_over hR
    hbh'.le
    (fun d hd hI => by
      rcases hI.2.eq_or_lt with heq | hlt
      exacts [hne d hd heq, (hb d hd hlt).not_ge hI.1])
    fun d hd hlt => by
      by_contra hn
      exact hw ⟨d, hn, hd.symm, hlt⟩
  -- a direction that leaves all the sheets
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun j : S => ((innerSL ℝ (C.dir j)) : E3 →ₗ[ℝ] ℝ)) fun j => ⟨C.dir j, by
      simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, ne_eq, inner_self_eq_zero]
      exact (e.isImmersedAt_iff t _).1 (C.immersed j)⟩
  have hside : ∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (C.sheet j).side (t, C.base + ε • v) ≠ 0 := fun j => by
    obtain ⟨hc, hD, hDη⟩ := (C.sheet j).side_deriv.choose_spec.choose_spec
    set D := (C.sheet j).side_deriv.choose
    rw [C.shadow_point] at hD
    have hg : HasDerivAt (fun ε : ℝ => ((t, C.base + ε • v) : ℝ × E3)) ((0 : ℝ), v) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add C.base)
    have hder := hD.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hg (by simp)
    refine nhdsWithin_mono _ (fun ε (hε : 0 < ε) => hε.ne') (hder.eventually_ne ?_)
    rw [hDη]
    exact mul_ne_zero hc.ne' (by simpa [Column.dir] using hv j)
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), lift (C.base + ε • v) h₀ ∈ N' \ e.surface t ∧
      ‖ε • v‖ < ρ := by
    have hc : Continuous fun ε : ℝ => lift (C.base + ε • v) h₀ := by fun_prop
    have h0 : lift (C.base + (0 : ℝ) • v) h₀ = w.1 := by
      rw [zero_smul, add_zero, hbase]; exact lift_proj_lastCoord _
    refine nhdsWithin_le_nhds ((hc.continuousAt.eventually
      ((hN'o.sdiff isClosed_surface).mem_nhds (by beta_reduce; rw [h0]; exact ⟨hwN', w.2⟩))).and ?_)
    exact (continuous_id.smul continuous_const).norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using hS.pos)
  obtain ⟨ε, ⟨⟨hεN, hεS⟩, hερ⟩, hεne⟩ := (hnear.and (eventually_all.2 hside)).exists
  refine ⟨_, hN'N hεN, hεS, fun s => ?_⟩
  rw [upPath_apply, proj_lift, lastCoord_lift]
  set ς := C.sideOf t (C.base + ε • v) with hςdef
  have hadm : C.Admissible ς t (C.base + ε • v) 0 := C.admissible_zero fun j => by
    rcases lt_or_gt_of_ne (hεne j) with hneg | hpos
    · simp [hςdef, Column.sideOf, sideSign, hneg.not_gt, hneg]
    · simp [hςdef, Column.sideOf, sideSign, hpos]
  have hmiss := hS.notMem t (C.base + ε • v) 0 C.height₀ ς δ hS.separated.1 le_rfl
    (by simpa using hS.pos) (by simpa using hερ) (fun j => by simpa using hS.pos)
    (fun j => by simpa using hS.pos) (fun j hj => absurd rfl hj) hadm
    ((1 - (s : ℝ)) * h₀ + (s : ℝ) * (R + 1)) (convex_Icc C.bottom C.top
      ⟨by linarith, by linarith⟩ ⟨by linarith, htop.ge⟩ (by linarith [s.2.2]) s.2.1 (by ring))
  simpa [bumpShift] using hmiss

end Family

end SurfaceKnot
