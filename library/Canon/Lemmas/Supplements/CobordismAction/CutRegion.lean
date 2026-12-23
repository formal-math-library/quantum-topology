import Canon.Lemmas.Supplements.CobordismAction.CutModel
import Canon.Lemmas.Supplements.CobordismAction.CutMotion

/-!
# The regular part of the cut region

The positions of the points of the strand region, together with their images under the collapse,
form a three-dimensional submanifold.  It is symmetric near the walls of the orthant of the radial
coordinates, so its part in the orthant has a double, the regular part of the cut region.

## Main results

* `Supplements.isPictureRelation_cutRegion`: the double is a relation that has products with
  pictures.
* `Supplements.mem_verticalSpace_cutRegion_iff`: its vertical vectors in the orthant.
-/

open scoped ContDiff Topology
open CobordismSingularities HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ}

/-! ### The region before the doubling -/

/-- Near the beads the radial coordinate of the bead is free. -/
theorem update_zero_mem_positionRelation {p : (Fin 7 → ℝ) × (Fin 3 → ℝ)}
    (hp : p ∈ positionRelation) (h : |p.1 0| < 1) {s : ℝ} (hs : |s| < 1) :
    (Function.update p.1 0 s, p.2) ∈ positionRelation := by
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨h₃, h₄⟩ := abs_lt.1 h
  obtain ⟨h₅, h₆⟩ := abs_lt.1 hs
  obtain ⟨hv, hv', -, hF⟩ := cutPosition_of_lt_bead h₄
  set v := positionChart (cutPosition q) with hvdef
  have hw : Function.update v 0 s ∈ beadSpace := by
    obtain ⟨e₁, e₂⟩ := hv
    refine ⟨by simpa using e₁, ?_⟩
    rw [lowerRise_eq_zero (show -1 ≤ v 0 from h₃.le)] at e₂
    simpa [lowerRise_eq_zero h₅.le] using e₂
  have hc : gapVector (gapCentreAt q) = 0 := funext fun i => gapOffset_sub_self (q i)
  obtain ⟨h₇, h₈⟩ := cutPosition_add_beadMap hc hw (by simpa using h₆)
  refine ⟨_, Prod.ext ?_ (h₈.trans hF.symm)⟩
  refine h₇.trans ?_
  show _ = Function.update (cutPosition q) 0 s
  rw [← hv']
  ext i
  fin_cases i <;> simp [chartPosition, Function.update]

/-- Near the strands the radial coordinate of the strand is free. -/
theorem update_one_mem_positionRelation {p : (Fin 7 → ℝ) × (Fin 3 → ℝ)}
    (hp : p ∈ positionRelation) (h : |p.1 1| < 1) {s : ℝ} (hs : |s| < 1) :
    (Function.update p.1 1 s, p.2) ∈ positionRelation := by
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨h₃, h₄⟩ := abs_lt.1 h
  obtain ⟨h₅, h₆⟩ := abs_lt.1 hs
  obtain ⟨e, e₀, e₂, e₅, e₆, hF⟩ := cutPosition_of_lt_strand h₄
  rw [lowerRise_eq_zero (show -1 ≤ cutPosition q 1 from h₃.le), zero_pow two_ne_zero,
    zero_add] at e
  obtain ⟨h₇, h₈⟩ := cutPosition_add_across (c := coreLine q) (gapOffset_sub_self (q 0))
    (gapOffset_sub_self (q 1)) h₆ (p := ![cutPosition q 3, cutPosition q 4])
      (by rw [lowerRise_eq_zero h₅.le, zero_pow two_ne_zero, zero_add]; exact e)
  refine ⟨_, Prod.ext (h₇.trans ?_) (h₈.trans hF.symm)⟩
  rw [← e₀, ← e₆]
  ext i
  fin_cases i <;> simp [Function.update, e₂, e₅]

/-- The third radial coordinate is constant. -/
theorem cutPosition_apply_two (q : Fin 3 → ℝ) : cutPosition q 2 = 1 := by
  simp [cutPosition, offsetPosition]

/-- Near the walls of the orthant the region is symmetric. -/
theorem isSymmetricNear_positionRelation {i : Fin 7} (hi : (i : ℕ) < 3) :
    IsSymmetricNear i positionRelation := by
  have key : ∀ p ∈ positionRelation, |p.1 i| < 1 → reflectPosition i p ∈ positionRelation :=
    fun p hp hpi => by
      rw [reflectPosition_apply]
      obtain hi' | hi' | hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
        rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 by omega) with h | h | h
        exacts [Or.inl (Fin.ext h), Or.inr (Or.inl (Fin.ext h)), Or.inr (Or.inr (Fin.ext h))]
      · subst hi'
        exact update_zero_mem_positionRelation hp hpi (by rwa [abs_neg])
      · subst hi'
        exact update_one_mem_positionRelation hp hpi (by rwa [abs_neg])
      · subst hi'
        obtain ⟨q, rfl⟩ := hp
        exact absurd hpi (by simp [cutPosition_apply_two])
  refine ⟨1, one_pos, fun p hp => ⟨fun h => ?_, fun h => key p h hp⟩⟩
  have := key _ h (by simpa [reflectPosition_apply] using hp)
  rwa [reflectPosition_reflectPosition] at this

/-- The parametrization of the region is smooth. -/
theorem contDiff_position : ContDiff ℝ ∞ fun q => (cutPosition q, regionCollapse 1 q) :=
  contDiff_cutPosition.prodMk (contDiff_regionCollapse.comp (contDiff_const.prodMk contDiff_id))

/-- The derivative of the parametrization of the region. -/
theorem fderiv_position (q u : Fin 3 → ℝ) :
    fderiv ℝ (fun q => (cutPosition q, regionCollapse 1 q)) q u =
      (fderiv ℝ cutPosition q u, fderiv ℝ (regionCollapse 1) q u) := by
  have h : HasFDerivAt (fun q => (cutPosition q, regionCollapse 1 q)) _ q :=
    (contDiff_cutPosition.differentiable (by simp) q).hasFDerivAt.prodMk
      ((contDiff_regionCollapse.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) q).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- Near each of its points the region is given by seven equations; away from the beads they do not
see the height to first order. -/
theorem exists_isLocalEquation_positionRelation {p : (Fin 7 → ℝ) × (Fin 3 → ℝ)}
    (hp : p ∈ positionRelation) : ∃ F : (Fin 7 → ℝ) × (Fin 3 → ℝ) → Fin 7 → ℝ,
      IsLocalEquation positionRelation p F ∧
        ∀ v, v = Pi.single 2 1 ∧ 9 / 16 < gapOffset (p.2 2) ^ 2 → fderiv ℝ F p (0, v) = 0 := by
  obtain ⟨q, rfl⟩ := hp
  have hg : ∀ q, cutReturn (cutPosition q, regionCollapse 1 q) = q :=
    cutReturn_cutPosition zero_le_one le_rfl
  obtain ⟨c, F, hc, hF, hker⟩ := exists_isLocalEquation_of_leftInverse (E := positionRelation)
    (t := q) contDiff_position contDiff_cutReturn
    (Filter.Eventually.of_forall hg) (Filter.Eventually.of_forall fun v => by
      constructor
      · rintro ⟨q', rfl⟩
        rw [hg]
      · exact fun h => ⟨_, h⟩)
  obtain rfl : c = 7 := by simpa using hc
  refine ⟨F, hF, ?_⟩
  rintro _ ⟨rfl, h⟩
  have h' := h.trans_le (gapOffset_regionCollapse_le zero_le_one le_rfl q)
  exact (hker _).2 ⟨_, (fderiv_position q _).trans (Prod.ext (fderiv_cutPosition_height h')
    (fderiv_regionCollapse_height h' 1))⟩

/-! ### The double -/

/-- Membership in the double. -/
theorem mem_cutRegion_iff {p : (Fin 7 → ℝ) × (Fin 3 → ℝ)} : p ∈ cutRegion ↔
    ∃ q, cutPosition q = ![|p.1 0|, |p.1 1|, |p.1 2|, p.1 3, p.1 4, p.1 5, p.1 6] ∧
      regionCollapse 1 q = p.2 := by
  have e : ∀ q : (Fin 7 → ℝ) × (Fin 3 → ℝ), q ∈ cutRegion ↔
      (![|q.1 0|, |q.1 1|, |q.1 2|, q.1 3, q.1 4, q.1 5, q.1 6], q.2) ∈ positionRelation := by
    intro q
    rw [cutRegion, doubleAlong, doubleAlong, doubleAlong, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq]
    refine iff_of_eq (congrArg (· ∈ positionRelation) (Prod.ext (funext fun i => ?_) rfl))
    fin_cases i <;> simp [Function.update]
  rw [e]
  exact exists_congr fun q => Prod.ext_iff

/-- The walls of the double. -/
theorem isSymmetricNear_doubleAlong :
    IsSymmetricNear 0 (doubleAlong 1 (doubleAlong 2 positionRelation)) ∧
      IsSymmetricNear 1 (doubleAlong 2 positionRelation) ∧ IsSymmetricNear 2 positionRelation :=
  ⟨((isSymmetricNear_positionRelation (by decide)).doubleAlong (by decide)).doubleAlong
    (by decide), (isSymmetricNear_positionRelation (by decide)).doubleAlong (by decide),
    isSymmetricNear_positionRelation (by decide)⟩

/-- Near the points of the orthant the double is the region itself. -/
theorem eventually_mem_cutRegion_iff {p : (Fin 7 → ℝ) × (Fin 3 → ℝ)}
    (hp : ∀ i : Fin 7, (i : ℕ) < 3 → 0 ≤ p.1 i) :
    ∀ᶠ q in 𝓝 p, q ∈ cutRegion ↔ q ∈ positionRelation := by
  obtain ⟨h₀, h₁, h₂⟩ := isSymmetricNear_doubleAlong
  filter_upwards [h₀.eventually_mem_iff (hp 0 (by decide)),
    h₁.eventually_mem_iff (hp 1 (by decide)), h₂.eventually_mem_iff (hp 2 (by decide))]
    with q e₀ e₁ e₂
  exact e₀.trans (e₁.trans e₂)

/-- The double is closed. -/
theorem isClosed_cutRegion : IsClosed cutRegion := by
  have hM : IsClosed positionRelation := by
    have hg : ∀ q, cutReturn (cutPosition q, regionCollapse 1 q) = q :=
      cutReturn_cutPosition zero_le_one le_rfl
    have h : positionRelation =
        {p | (cutPosition (cutReturn p), regionCollapse 1 (cutReturn p)) = p} := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        show (cutPosition (cutReturn _), regionCollapse 1 (cutReturn _)) = _
        rw [hg]
      · exact fun h => ⟨_, h⟩
    rw [h]
    exact isClosed_eq (contDiff_position.continuous.comp contDiff_cutReturn.continuous)
      continuous_id
  have key : ∀ (i : Fin 7) {M : Set ((Fin 7 → ℝ) × (Fin 3 → ℝ))}, IsClosed M →
      IsClosed (doubleAlong i M) := fun i M h => h.preimage
    ((continuous_fst.update i ((continuous_apply i).comp continuous_fst).abs).prodMk continuous_snd)
  exact key 0 (key 1 (key 2 hM))

/-- The double is given by seven equations; away from the beads they do not see the height to first
order. -/
theorem exists_isLocalEquation_cutRegion {p : (Fin 7 → ℝ) × (Fin 3 → ℝ)} (hp : p ∈ cutRegion) :
    ∃ F : (Fin 7 → ℝ) × (Fin 3 → ℝ) → Fin 7 → ℝ, IsLocalEquation cutRegion p F ∧
      (9 / 16 < gapOffset (p.2 2) ^ 2 → fderiv ℝ F p (0, Pi.single 2 1) = 0) := by
  obtain ⟨h₀, h₁, h₂⟩ := isSymmetricNear_doubleAlong
  let Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop := fun q v =>
    v = Pi.single 2 1 ∧ 9 / 16 < gapOffset (q 2) ^ 2
  obtain ⟨F, hF, hv⟩ := h₀.exists_isLocalEquation (Q := Q) (fun _ hp =>
    h₁.exists_isLocalEquation (Q := Q) (fun _ hp => h₂.exists_isLocalEquation (Q := Q)
      (fun _ hp => exists_isLocalEquation_positionRelation hp) hp) hp) hp
  exact ⟨F, hF, fun h => hv _ ⟨rfl, h⟩⟩

/-- **The double of the regular part of the cut region has products with pictures.** -/
theorem isPictureRelation_cutRegion (θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1)) :
    IsPictureRelation (Cell.standard len) θ cutCore (constantRelation l cutRegion) 7 := by
  refine isPictureRelation_constantRelation (fun p hp => ?_) ?_ isClosed_cutRegion isClosed_cutCore
    (fun y _ h => notMem_cutCore_of_inSlab h) fun p hp hpC q hq => ?_
  · obtain ⟨F, hF, hv⟩ := exists_isLocalEquation_cutRegion hp
    exact ⟨F, hF, fun s hs => hv (by linarith [one_le_gapOffset_sq hs])⟩
  · obtain ⟨R, hR⟩ := exists_abs_cutPosition_le
    refine (Metric.isBounded_closedBall (x := (0 : Fin 7 → ℝ)) (r := R)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, -⟩ := mem_cutRegion_iff.1 hp
    have hi := hR q
    rw [hq] at hi
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hi 0))]
    intro i
    have := hi i
    fin_cases i <;> simpa using this
  · obtain ⟨q', h₁, h₂⟩ := mem_cutRegion_iff.1 hp
    have hq' : q' ∉ cutCore := fun h =>
      hpC (h₂ ▸ (regionCollapse_mem_cutCore_iff zero_le_one le_rfl).2 h)
    refine mem_cutRegion_iff.2 ⟨q, ?_, ?_⟩
    · rw [← h₁, cutPosition_of_notMem hq, cutPosition_of_notMem hq']
    · exact regionCollapse_of_le (by
        have : 3 / 4 < gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 := not_le.1 hq
        linarith) 1

/-- Away from the beads the vector of the height is vertical. -/
theorem height_mem_verticalSpace_cutRegion {p : (Fin 7 → ℝ) × (Fin 3 → ℝ)} (hp : p ∈ cutRegion)
    (h : 9 / 16 < gapOffset (p.2 2) ^ 2) (s : ExtSimplex l) :
    (0, Pi.single 2 1) ∈ verticalSpace (constantRelation l cutRegion) (p.1, p.2, s) := by
  obtain ⟨F, hF, hv⟩ := exists_isLocalEquation_cutRegion hp
  exact (mem_verticalSpace_constantRelation_iff hF hp (fun _ => hv h) s _).2 (hv h)

/-- The double is symmetric. -/
theorem isWallSymmetric_cutRegion : IsWallSymmetric (constantRelation l cutRegion) 3 := by
  intro p hp i hi
  obtain ⟨q, h₁, h₂⟩ := mem_cutRegion_iff.1 hp
  refine mem_cutRegion_iff.2 ⟨q, h₁.trans ?_, h₂⟩
  fin_cases i
  · simp [Function.update]
  · simp [Function.update]
  · simp [Function.update]
  all_goals exact absurd hi (by decide)

/-- In the orthant the vertical vectors of the double are those of the parametrization. -/
theorem mem_verticalSpace_cutRegion_iff {q : Fin 3 → ℝ} {s : ExtSimplex l}
    (hq : ∀ i : Fin 7, (i : ℕ) < 3 → 0 ≤ cutPosition q i) (v : (Fin 7 → ℝ) × (Fin 3 → ℝ)) :
    v ∈ verticalSpace (constantRelation l cutRegion) (cutPosition q, regionCollapse 1 q, s) ↔
      ∃ u, (fderiv ℝ cutPosition q u, fderiv ℝ (regionCollapse 1) q u) = v := by
  let D := collapseMotion 0
  obtain ⟨H, hH, hker⟩ := D.exists_isRelationAt (τ := fun _ => 1)
    (p := (cutPosition q, regionCollapse 1 q, s)) contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩)
    (OrderHom.const _ 0) (q := q) rfl rfl
  have hc : Continuous fun p : Total 7 3 l => (p.1, p.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hH' : IsRelationAt (Cell.standard 0) (OrderHom.const _ 0) (constantRelation l cutRegion) H
      (cutPosition q, regionCollapse 1 q, s) := by
    refine ⟨hH.smooth, ?_, hH.surjective, hH.slab⟩
    filter_upwards [hH.mem_iff, hc.continuousAt.eventually (eventually_mem_cutRegion_iff
      (p := (cutPosition q, regionCollapse 1 q)) hq)] with p h₁ h₂
    refine Iff.trans (h₂.trans ?_) h₁
    exact exists_congr fun _ => Prod.ext_iff
  refine (hH'.mem_verticalSpace_iff ?_ v).trans (hker v)
  exact (eventually_mem_cutRegion_iff (p := (cutPosition q, regionCollapse 1 q)) hq).self_of_nhds.2
    ⟨q, rfl⟩

end Supplements
