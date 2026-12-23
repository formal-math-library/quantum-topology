/-
The discs of a branched cover, slightly enlarged.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Function
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Enlarging the discs of a cover

The coordinates at branches and marks are a coordinate system at the special points, and the
normal forms of a cover in all the discs hold on discs of some radius greater than `2`, still
disjoint and free of poles.

## Main definitions

* `StableMappingClass.Moduli.CoverDiscs.siteCoord`,
  `StableMappingClass.Moduli.CoverDiscs.siteCentre`: the coordinates at branches and marks.
* `StableMappingClass.Moduli.CoverDiscs.normalForm`: the models of the cover in the discs.
* `StableMappingClass.Moduli.CoverDiscs.disc`, `StableMappingClass.Moduli.CoverDiscs.openDisc`:
  the discs.
* `StableMappingClass.Moduli.CoverDiscs.HasNormalForms`: the normal forms on discs of a radius.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.Normalises.exists_radius`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The coordinates at branches and marks. -/
def siteCoord : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ :=
  fun s => F.coord (Sum.map Sum.inr id s)

/-- The branches and marks. -/
def siteCentre (s : (Fin C.nodes × Bool) ⊕ Fin n) : C.carrier :=
  F.center (Sum.map Sum.inr id s)

/-- The index of a branch or mark among all discs is injective. -/
theorem siteIndex_injective :
    Injective (Sum.map Sum.inr id : (Fin C.nodes × Bool) ⊕ Fin n → Cut F.crit C.nodes ⊕ Fin n) :=
  Sum.map_injective.2 ⟨Sum.inr_injective, injective_id⟩

/-- The coordinates at branches and marks are a coordinate system there. -/
theorem isCoordinateSystem_siteCoord : IsCoordinateSystem F.siteCentre F.siteCoord := by
  refine ⟨fun s => ⟨F.coord_mem _, ?_, ?_, (closedBall_subset_closedBall one_le_two).trans
    (F.closedBall_subset _)⟩, fun s s' hne => (F.pairwise_disjoint
      ((F.siteIndex_injective).ne hne)).mono
        (image_mono (closedBall_subset_closedBall one_le_two))
        (image_mono (closedBall_subset_closedBall one_le_two))⟩
  · exact (F.coord_symm (z := 0) (by simp)).1
  · exact (F.coord_symm (z := 0) (by simp)).2

/-- The cover in the coordinate of a disc, less its value at the centre: `r² z²` at a critical
point, `r z` at a branch or mark. -/
def normalForm (r : ℂ) : Cut F.crit C.nodes ⊕ Fin n → ℂ → ℂ
  | .inl (.inl _), z => r ^ 2 * z ^ 2
  | .inl (.inr _), z => r * z
  | .inr _, z => r * z

/-- The closed disc of radius `t` of a coordinate. -/
def disc (s : Cut F.crit C.nodes ⊕ Fin n) (t : ℝ) : Set C.carrier :=
  (F.coord s).symm '' closedBall 0 t

/-- The open disc of radius `t` of a coordinate. -/
def openDisc (s : Cut F.crit C.nodes ⊕ Fin n) (t : ℝ) : Set C.carrier :=
  (F.coord s).symm '' ball 0 t

/-- The cover has its normal forms on the discs of radius `R > 2`, which are disjoint and free of
poles. -/
structure HasNormalForms (f : C.carrier → ℂ) (P : Finset C.carrier) (r : ℂ) (R : ℝ) : Prop where
  two_lt : 2 < R
  subset_target : ∀ s, closedBall 0 R ⊆ (F.coord s).target
  pairwise_disjoint : Pairwise fun s s' => Disjoint (F.disc s R) (F.disc s' R)
  pole_notMem : ∀ p ∈ P, ∀ s, p ∉ F.disc s R
  apply_symm : ∀ s, ∀ z ∈ closedBall (0 : ℂ) R,
    f ((F.coord s).symm z) = f (F.center s) + F.normalForm r s z

/-- The models in the discs are entire. -/
theorem differentiable_normalForm (r : ℂ) (s : Cut F.crit C.nodes ⊕ Fin n) :
    Differentiable ℂ (F.normalForm r s) := by
  rcases s with (j | p) | i
  exacts [(differentiable_id.pow 2).const_mul (r ^ 2), differentiable_id.const_mul r,
    differentiable_id.const_mul r]

variable {F}

/-- A compact disc stays in an open set when slightly enlarged. -/
theorem eventually_disc_subset (s : Cut F.crit C.nodes ⊕ Fin n) {V : Set C.carrier}
    (hV : IsOpen V) (h : (F.coord s).symm '' closedBall 0 2 ⊆ V) :
    ∀ᶠ R in 𝓝 (2 : ℝ), closedBall 0 R ⊆ (F.coord s).target ∩ (F.coord s).symm ⁻¹' V := by
  obtain ⟨δ, hδ, hδS⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_cthickening_subset_open
    ((F.coord s).isOpen_inter_preimage_symm hV)
    fun z hz => ⟨F.closedBall_subset s hz, h ⟨z, hz, rfl⟩⟩
  rw [cthickening_closedBall hδ.le zero_le_two] at hδS
  filter_upwards [ge_mem_nhds (show (2 : ℝ) < δ + 2 by linarith)] with R hR
  exact (closedBall_subset_closedBall hR).trans hδS

variable {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}

/-- **The normal forms on larger discs.**  For some `R > 2` the closed discs of radius `R` are in
the targets, disjoint and free of poles, and the cover has its normal form on them. -/
theorem Normalises.exists_radius (hN : F.Normalises f P r) :
    ∃ R, F.HasNormalForms f P r R := by
  have hPc : IsOpen (P : Set C.carrier)ᶜ := P.finite_toSet.isClosed.isOpen_compl
  have hpole : ∀ s, (F.coord s).symm '' closedBall 0 2 ⊆ (P : Set C.carrier)ᶜ :=
    fun s x hx hP => hN.pole_notMem x hP s hx
  have hpair : ∀ s s', s ≠ s' → ∀ᶠ R in 𝓝 (2 : ℝ), Disjoint ((F.coord s).symm '' closedBall 0 R)
      ((F.coord s').symm '' closedBall 0 R) := fun s s' hne => by
    obtain ⟨U, U', hU, hU', hsU, hsU', hd⟩ := SeparatedNhds.of_isCompact_isCompact
      (F.isCompact_closedDisc s le_rfl) (F.isCompact_closedDisc s' le_rfl)
      (F.pairwise_disjoint hne)
    filter_upwards [eventually_disc_subset s hU hsU, eventually_disc_subset s' hU' hsU']
      with R h h'
    exact hd.mono (image_subset_iff.2 fun z hz => (h hz).2)
      (image_subset_iff.2 fun z hz => (h' hz).2)
  obtain ⟨R', ⟨hsub, hdisj⟩, hR'⟩ : ∃ R', ((∀ s, closedBall 0 R' ⊆
      (F.coord s).target ∩ (F.coord s).symm ⁻¹' (P : Set C.carrier)ᶜ) ∧
      ∀ s s', s ≠ s' → Disjoint ((F.coord s).symm '' closedBall 0 R')
        ((F.coord s').symm '' closedBall 0 R')) ∧ (2 : ℝ) < R' :=
    ((((eventually_all.2 fun s => eventually_disc_subset s hPc (hpole s)).and
      (eventually_all.2 fun s => eventually_all.2 fun s' => by
        by_cases h : s = s'
        · exact Eventually.of_forall fun _ hne => absurd h hne
        · exact (hpair s s' h).mono fun _ hd _ => hd)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (2 : ℝ)))).exists
  refine ⟨(2 + R') / 2, by linarith, fun s => ?_, fun s s' hne => ?_, fun p hp s hps => ?_,
    fun s z hz => ?_⟩
  · exact (closedBall_subset_closedBall (by linarith)).trans fun z hz => (hsub s hz).1
  · exact (hdisj s s' hne).mono (image_mono (closedBall_subset_closedBall (by linarith)))
      (image_mono (closedBall_subset_closedBall (by linarith)))
  · obtain ⟨z, hz, rfl⟩ := hps
    exact (hsub s (closedBall_subset_closedBall (by linarith) hz)).2 hp
  · have hd : DifferentiableOn ℂ (f ∘ (F.coord s).symm) (ball 0 R') := fun v hv =>
      (mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) v
        (hN.mdifferentiableAt _ (hsub s (ball_subset_closedBall hv)).2)
        (((F.contMDiffOn_coord_symm s).mdifferentiableOn (by simp) v
          (hsub s (ball_subset_closedBall hv)).1).mdifferentiableAt
            ((F.coord s).open_target.mem_nhds (hsub s (ball_subset_closedBall hv)).1))
        )).differentiableWithinAt
    refine (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (g := fun v => f (F.center s) + F.normalForm r s v)
      (((differentiable_const _).add
        (F.differentiable_normalForm r s)).differentiableOn.analyticOnNhd isOpen_ball)
      (convex_ball _ _).isPreconnected (mem_ball_self (by linarith)) ?_
      (closedBall_subset_ball (by linarith) hz)
    filter_upwards [ball_mem_nhds (0 : ℂ) two_pos] with v hv
    have hv' := (mem_ball_zero_iff.1 hv).le
    rcases s with (j | p) | i
    exacts [hN.crit_eq j v hv', hN.branch_eq p v hv', hN.mark_eq i v hv']

namespace HasNormalForms

variable {R : ℝ} (hR : F.HasNormalForms f P r R)
include hR

/-- A point of a disc has its coordinate. -/
theorem coord_symm {s : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} (hz : ‖z‖ ≤ R) :
    (F.coord s).symm z ∈ (F.coord s).source ∧ F.coord s ((F.coord s).symm z) = z :=
  have h := hR.subset_target s (mem_closedBall_zero_iff.2 hz)
  ⟨(F.coord s).map_target h, (F.coord s).right_inv h⟩

/-- Discs of different sites share no point. -/
theorem eq_of_symm_eq {s s' : Cut F.crit C.nodes ⊕ Fin n} {z z' : ℂ} (hz : ‖z‖ ≤ R)
    (hz' : ‖z'‖ ≤ R) (h : (F.coord s).symm z = (F.coord s').symm z') : s = s' ∧ z = z' := by
  obtain rfl : s = s' := by
    by_contra hne
    exact Set.disjoint_left.1 (hR.pairwise_disjoint hne)
      ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩ ⟨z', mem_closedBall_zero_iff.2 hz', h.symm⟩
  exact ⟨rfl, by rw [← (hR.coord_symm hz).2, h, (hR.coord_symm hz').2]⟩

/-- A point of the disc is outside the smaller open disc of a site exactly when it is of another
site or of no smaller coordinate. -/
theorem symm_notMem_openDisc_iff {s s' : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} {t : ℝ}
    (hz : ‖z‖ ≤ R) (ht : t ≤ R) :
    (F.coord s).symm z ∉ F.openDisc s' t ↔ (s = s' → t ≤ ‖z‖) := by
  constructor
  · rintro h rfl
    exact not_lt.1 fun hlt => h ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩
  · rintro h ⟨z', hz', he⟩
    rw [mem_ball_zero_iff] at hz'
    obtain ⟨rfl, rfl⟩ := hR.eq_of_symm_eq (hz'.le.trans ht) hz he
    exact (h rfl).not_gt hz'

/-- The open discs are open. -/
theorem isOpen_openDisc (s : Cut F.crit C.nodes ⊕ Fin n) {t : ℝ} (ht : t ≤ R) :
    IsOpen (F.openDisc s t) :=
  (F.coord s).isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans ((closedBall_subset_closedBall ht).trans (hR.subset_target s)))

/-- The closed discs are compact. -/
theorem isCompact_disc (s : Cut F.crit C.nodes ⊕ Fin n) {t : ℝ} (ht : t ≤ R) :
    IsCompact (F.disc s t) :=
  (isCompact_closedBall _ _).image_of_continuousOn ((F.coord s).continuousOn_symm.mono
    ((closedBall_subset_closedBall ht).trans (hR.subset_target s)))

end HasNormalForms

end StableMappingClass.Moduli.CoverDiscs
