/-
The two groups of a curve on a closed surface of genus two.
-/
import Canon.Lemmas.DefectTQFT.AGS.NonseparatingBand
import Canon.Lemmas.FundamentalGroup.FramedCover
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.Surface.OneBoundaryType

/-!
# The two groups of a curve on a surface of genus two

Let a band on a closed oriented surface of genus two have a core that is not null homotopic. The
loops in each side of the core, or outside the band and once across it, give two subgroups of the
fundamental group that generate it and are commutative modulo the core. A curve off the band is
in one of them up to conjugation.

## Main results

* `Manifold3.SeifertIsotopy.eq_top_of_outside_band`
* `Manifold3.SeifertIsotopy.exists_curve_subgroups`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Topology Surface FundamentalGroup
open DefectTQFT.AGS (bandPush bandPush_apply bandPush_of_notMem bandPush_zero continuous_bandPush
  outsideBand annulusMap_mem_outsideBand)
open Surface.FiniteOrderSimple (annulusMap core)
open scoped Manifold ContDiff unitInterval commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- The classes of the loops within a set. -/
def loopsIn (A : Set X) {x : X} (hx : x ∈ A) : Subgroup (FundamentalGroup X x) :=
  (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) ⟨x, hx⟩).range

/-- The class of a loop within a set is one of them. -/
theorem mk_mem_loopsIn {A : Set X} {x : X} (hx : x ∈ A) (q : Path x x) (hq : ∀ t, q t ∈ A) :
    fromPath (Path.Homotopic.Quotient.mk q) ∈ loopsIn A hx :=
  ⟨fromPath (Path.Homotopic.Quotient.mk
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }), rfl⟩

/-- A deformation fixing the base point that ends in a set moves loops into it. -/
theorem mk_mem_loopsIn_of_deform {A : Set X} {x : X} (hx : x ∈ A) {P : ℝ → X → X}
    (hP : Continuous fun p : ℝ × X => P p.1 p.2) (h0 : ∀ y, P 0 y = y) (hfix : ∀ s, P s x = x)
    (q : Path x x) (hq : ∀ t, P 1 (q t) ∈ A) :
    fromPath (Path.Homotopic.Quotient.mk q) ∈ loopsIn A hx := by
  let q' : Path x x :=
    { toFun := fun t => P 1 (q t)
      continuous_toFun := hP.comp (continuous_const.prodMk q.continuous)
      source' := by rw [q.source, hfix]
      target' := by rw [q.target, hfix] }
  have e : q.Homotopic q' := ⟨
    { toFun := fun st => P (st.1 : ℝ) (q st.2)
      continuous_toFun := hP.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (q.continuous.comp continuous_snd))
      map_zero_left := fun t => by simp [h0]
      map_one_left := fun t => rfl
      prop' := by
        rintro s t (rfl | rfl) <;> simp [hfix] }⟩
  rw [Path.Homotopic.Quotient.eq.2 e]
  exact mk_mem_loopsIn hx q' hq

/-- A curve in a path connected set is represented by a loop within it. -/
theorem exists_representsLoop_mem_loopsIn {A : Set X} (hA : IsPathConnected A) {x : X}
    (hx : x ∈ A) (c : C(Circle, X)) (hc : ∀ z, c z ∈ A) :
    ∃ g ∈ loopsIn A hx, RepresentsLoop g c := by
  let c' : C(Circle, A) := ⟨fun z => ⟨c z, hc z⟩, by fun_prop⟩
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.1 hA
  obtain ⟨q⟩ := PathConnectedSpace.joined (⟨x, hx⟩ : A) (c' 1)
  have h : RepresentsLoop ((fundamentalGroupMulEquivOfPath q).symm (circleClass c')) c' :=
    ⟨q, (fundamentalGroupMulEquivOfPath q).apply_symm_apply _⟩
  exact ⟨_, ⟨_, rfl⟩, h.map ⟨Subtype.val, continuous_subtype_val⟩⟩

/-- If the generators of a free group commute modulo a normal subgroup, so does the image. -/
theorem commutator_range_le {ι G : Type*} [Group G] (f : FreeGroup ι →* G) {N : Subgroup G}
    [N.Normal] (h : ∀ i j, ⁅f (.of i), f (.of j)⁆ ∈ N) : ⁅f.range, f.range⁆ ≤ N := by
  let π := (QuotientGroup.mk' N).comp f
  have key : ∀ v w, Commute (π v) (π w) := by
    have h1 : ∀ i w, Commute (π (.of i)) (π w) := by
      intro i w
      induction w using FreeGroup.induction_on with
      | C1 => rw [map_one]; exact Commute.one_right _
      | of j =>
        refine commutatorElement_eq_one_iff_commute.1 ?_
        rw [← map_commutatorElement]
        show QuotientGroup.mk' N (f ⁅FreeGroup.of i, FreeGroup.of j⁆) = 1
        rw [map_commutatorElement]
        exact (QuotientGroup.eq_one_iff _).2 (h i j)
      | inv_of j hj => rw [map_inv]; exact hj.inv_right
      | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    intro v w
    induction v using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact Commute.one_left _
    | of i => exact h1 i w
    | inv_of i hi => rw [map_inv]; exact hi.inv_left
    | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  refine Subgroup.commutator_le.2 ?_
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  refine (QuotientGroup.eq_one_iff _).1 ?_
  show QuotientGroup.mk' N ⁅f v, f w⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.2 (key v w)

/-- The relator of genus one is the commutator of the generators. -/
theorem surfaceRelator_one : surfaceRelator 1 =
    ⁅FreeGroup.of (Sum.inl 0 : Fin 1 ⊕ Fin 1), FreeGroup.of (Sum.inr 0)⁆ := by
  simp [surfaceRelator, commutatorElement_def, mul_assoc]

/-- A group of genus one is commutative modulo its relator. -/
theorem commutator_range_le_of_genus_one {G : Type*} [Group G]
    (f : FreeGroup (Fin 1 ⊕ Fin 1) →* G) {N : Subgroup G} [N.Normal]
    (h : f (surfaceRelator 1) ∈ N) : ⁅f.range, f.range⁆ ≤ N := by
  rw [surfaceRelator_one, map_commutatorElement] at h
  refine commutator_range_le f ?_
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j
  · simp
  · exact h
  · rw [← commutatorElement_inv]
    exact inv_mem h
  · simp

/-! ### Bands -/

variable {M : Type*} [TopologicalSpace M] [T2Space M] {Φ : Circle × ℝ → M}

/-- A function of the height that contracts `[0, 1 / 2]` to `0` and `[3 / 2, 2]` to `2`. -/
def outPush (t : ℝ) : ℝ :=
  min t 0 + max 0 (min 2 (2 * t - 1)) + max (t - 2) 0 - t

/-- The values of `outPush`. -/
theorem outPush_spec (t : ℝ) :
    ((t ≤ 0 ∨ 2 ≤ t) → outPush t = 0) ∧ (0 ≤ t → t ≤ 1 / 2 → t + outPush t = 0) ∧
      (3 / 2 ≤ t → t ≤ 2 → t + outPush t = 2) := by
  refine ⟨?_, fun h h' => ?_, fun h h' => ?_⟩
  · rintro (h | h) <;> simp only [outPush]
    · rw [min_eq_left h, max_eq_left, max_eq_right] <;> [ring; linarith; skip]
      exact min_le_of_right_le (by linarith)
    · rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith)]
      ring
  all_goals simp only [outPush]
  · rw [min_eq_right h, min_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

/-- A function of the height that contracts the interval between `-1` and `3` to `0`. -/
theorem exists_levelPush : ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ t, t ∉ Icc (-2 : ℝ) 4 → φ t = 0) ∧
    φ 0 = 0 ∧ ∀ t ∈ Ioo (-1 : ℝ) 3, t + φ t = 0 := by
  refine ⟨fun t => -(max (-1) (min t 3)) * max 0 (min 1 (min (t + 2) (4 - t))), by fun_prop,
    fun t ht => ?_, by simp, fun t ht => ?_⟩
  · have : max 0 (min 1 (min (t + 2) (4 - t))) = 0 := max_eq_left <| by
      rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
      · exact min_le_of_right_le (min_le_of_left_le (by linarith))
      · exact min_le_of_right_le (min_le_of_right_le (by linarith))
    show _ * _ = (0 : ℝ)
    rw [this, mul_zero]
  · show t + _ * _ = (0 : ℝ)
    rw [min_eq_left ht.2.le, max_eq_right ht.1.le, min_eq_left (le_min (by linarith [ht.1])
      (by linarith [ht.2])), max_eq_right zero_le_one]
    ring

open FramedCover in
/-- A loop that crosses a band once and the loops outside the band generate. -/
theorem eq_top_of_band_crossing (hΦ : IsOpenEmbedding Φ)
    (hA : IsPathConnected (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ)
    (hx : Φ (1, 0) ∈ (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ) :
    ∀ β κ : Path (Φ (1, 0)) (Φ (1, 2)), (∀ t, β t ∈ Φ '' (univ ×ˢ Ioo (-1 : ℝ) 3)) →
      (∀ t, κ t ∈ (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ) →
    loopsIn (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ hx ⊔ Subgroup.zpowers
      (between (Path.Homotopic.Quotient.mk β) (Path.Homotopic.Quotient.mk κ)) = ⊤ := by
  set A := (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ
  have hmem : ∀ p, Φ p ∈ A ↔ p.2 ∉ Ioo (0 : ℝ) 2 := fun p => by
    simp [A, hΦ.injective.eq_iff]
  set x₀ := Φ (1, 0)
  set V := Φ '' (univ ×ˢ Ioo (-1 : ℝ) 3)
  set O := (Φ '' (univ ×ˢ Icc (1 / 2 : ℝ) (3 / 2)))ᶜ
  have hAO : A ⊆ O := compl_subset_compl.2
    (image_mono (prod_mono subset_rfl (Icc_subset_Ioo (by norm_num) (by norm_num))))
  -- pushes into the core and off the strip
  obtain ⟨φV, hφV, hV0, hφ00, hV1⟩ := exists_levelPush
  have hO0 : ∀ t, t ∉ Icc (0 : ℝ) 2 → outPush t = 0 := fun t ht => by
    refine (outPush_spec t).1 ?_
    rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
    exacts [Or.inl h.le, Or.inr h.le]
  have hO : Continuous outPush := by unfold outPush; fun_prop
  have hfix : ∀ φ : ℝ → ℝ, φ 0 = 0 → ∀ s, bandPush Φ φ s x₀ = x₀ := fun φ h s => by
    simp [x₀, bandPush_apply hΦ.injective, h]
  have loopV : ∀ q : Path x₀ x₀, (∀ t, q t ∈ V) →
      fromPath (Path.Homotopic.Quotient.mk q) ∈ loopsIn A hx := fun q hq => by
    refine mk_mem_loopsIn_of_deform hx (continuous_bandPush hΦ hφV hV0)
      (fun y => bandPush_zero hΦ.injective _ y) (hfix φV hφ00) q fun t => ?_
    obtain ⟨⟨z, r⟩, ⟨-, hr⟩, e⟩ := hq t
    rw [← e, bandPush_apply hΦ.injective, hmem, one_mul]
    show r + φV r ∉ Ioo (0 : ℝ) 2
    rw [hV1 r hr]
    simp
  have pushO : ∀ y ∈ O, (∀ s : I, bandPush Φ outPush s y ∈ O) ∧ bandPush Φ outPush 1 y ∈ A := by
    intro y hy
    by_cases hyr : y ∈ range Φ
    · obtain ⟨⟨z, r⟩, rfl⟩ := hyr
      have hr : r < 1 / 2 ∨ 3 / 2 < r := by
        by_contra! h
        exact hy ⟨(z, r), ⟨trivial, h.1, h.2⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := outPush_spec r
      constructor
      · intro s
        rw [bandPush_apply hΦ.injective]
        rintro ⟨⟨z', r'⟩, ⟨-, hr'⟩, e⟩
        obtain ⟨-, rfl⟩ := Prod.mk.inj (hΦ.injective e)
        rcases le_or_gt r 0 with h | h
        · rw [h1 (Or.inl h)] at hr'
          linarith [hr'.1]
        rcases le_or_gt 2 r with h' | h'
        · rw [h1 (Or.inr h')] at hr'
          linarith [hr'.2]
        rcases hr with hr | hr
        · have := h2 h.le hr.le
          have hs : (s : ℝ) * outPush r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos s.2.1 (by linarith)
          linarith [hr'.1]
        · have := h3 hr.le h'.le
          have hs : 0 ≤ (s : ℝ) * outPush r := mul_nonneg s.2.1 (by linarith)
          linarith [hr'.2]
      · rw [bandPush_apply hΦ.injective, hmem, one_mul]
        show r + outPush r ∉ Ioo (0 : ℝ) 2
        rcases le_or_gt r 0 with h | h
        · rw [h1 (Or.inl h)]
          exact fun h' => by linarith [h'.1]
        rcases le_or_gt 2 r with h' | h'
        · rw [h1 (Or.inr h')]
          exact fun h'' => by linarith [h''.2]
        rcases hr with hr | hr
        · rw [h2 h.le hr.le]
          simp
        · rw [h3 hr.le h'.le]
          simp
    · simp only [bandPush_of_notMem _ _ hyr, implies_true, hy, true_and]
      exact fun h => hyr (image_subset_range _ _ h)
  have hcP := continuous_bandPush hΦ hO hO0
  have loopO : ∀ q : Path x₀ x₀, (∀ t, q t ∈ O) →
      fromPath (Path.Homotopic.Quotient.mk q) ∈ loopsIn A hx := fun q hq =>
    mk_mem_loopsIn_of_deform hx hcP (fun y => bandPush_zero hΦ.injective _ y)
      (hfix outPush ((outPush_spec 0).1 (Or.inl le_rfl))) q fun t => (pushO _ (hq t)).2
  have hVc : IsPathConnected V :=
    (((isPathConnected_univ (X := Circle)).prod
      ((convex_Ioo _ _).isPathConnected ⟨0, by norm_num, by norm_num⟩))).image hΦ.continuous
  have hVx : x₀ ∈ V := ⟨(1, 0), ⟨trivial, by norm_num, by norm_num⟩, rfl⟩
  have hOx : x₀ ∈ O := hAO hx
  have hOc : IsPathConnected O := by
    refine ⟨x₀, hOx, fun {y} hy => ?_⟩
    refine ((hA.joinedIn _ hx _ (pushO y hy).2).mono hAO).trans ⟨⟨⟨fun s =>
      bandPush Φ outPush ((σ s : I) : ℝ) y, hcP.comp
      (((continuous_subtype_val.comp unitInterval.continuous_symm)).prodMk continuous_const)⟩, ?_, ?_⟩, ?_⟩
    · simp
    · simp [bandPush_zero hΦ.injective]
    · exact fun s => (pushO y hy).1 _
  intro β κ hβ hκ
  set H := loopsIn A hx ⊔ Subgroup.zpowers
    (between (Path.Homotopic.Quotient.mk β) (Path.Homotopic.Quotient.mk κ))
  let W : Bool → Set M := fun b => bif b then V else O
  have hW : ∀ i, IsPathConnected (W i) ∧ x₀ ∈ W i := by
    rintro (_ | _)
    exacts [⟨hOc, hOx⟩, ⟨hVc, hVx⟩]
  let L : ∀ i x, x ∈ W i → Path.Homotopic.Quotient x₀ x := fun i x h =>
    Path.Homotopic.Quotient.mk ((hW i).1.joinedIn _ (hW i).2 _ h).somePath
  have inW : ∀ (i : Bool) (y : M) (p q : Path x₀ y), (∀ t, p t ∈ W i) → (∀ t, q t ∈ W i) →
      between (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk q) ∈ H := by
    intro i y p q hp hq
    have hpq : ∀ t, (p.trans q.symm) t ∈ W i := range_subset_iff.1 (by
      rw [Path.trans_range, Path.symm_range]
      exact union_subset (range_subset_iff.2 hp) (range_subset_iff.2 hq))
    refine Subgroup.mem_sup_left ?_
    rw [between, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    cases i
    exacts [loopO _ hpq, loopV _ hpq]
  refine eq_top_of_pieces (W := W) (L := L) ?_ ?_ H ?_ ?_
  · rintro (_ | _)
    exacts [((isCompact_univ.prod isCompact_Icc).image hΦ.continuous).isClosed.isOpen_compl,
      hΦ.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)]
  · intro x
    by_cases h : x ∈ O
    · exact ⟨false, h⟩
    · obtain ⟨p, hp, rfl⟩ := not_not.1 h
      exact ⟨true, p, ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩, rfl⟩
  · intro i a b ha hb p hp
    simp only [L, ← Path.Homotopic.Quotient.mk_trans]
    exact inW i b _ _ (range_subset_iff.1 (by
      rw [Path.trans_range]
      exact union_subset (range_subset_iff.2 ((hW i).1.joinedIn _ (hW i).2 _ ha).somePath_mem) hp))
      ((hW i).1.joinedIn _ (hW i).2 _ hb).somePath_mem
  · have key : ∀ x (hv : x ∈ W true) (ho : x ∈ W false), between (L true x hv) (L false x ho) ∈ H := by
      intro x hv ho
      obtain ⟨⟨z, r⟩, ⟨-, hr⟩, rfl⟩ := id hv
      have hr' : r < 1 / 2 ∨ 3 / 2 < r := by
        by_contra! h
        exact ho ⟨(z, r), ⟨trivial, h.1, h.2⟩, rfl⟩
      rcases hr' with hr' | hr'
      · have hj : JoinedIn (Φ '' (univ ×ˢ Ioo (-1 : ℝ) (1 / 2))) x₀ (Φ (z, r)) :=
          ((((isPathConnected_univ (X := Circle)).prod
            ((convex_Ioo _ _).isPathConnected ⟨0, by norm_num, by norm_num⟩))).image
              hΦ.continuous).joinedIn _ ⟨(1, 0), ⟨trivial, by norm_num, by norm_num⟩, rfl⟩ _
              ⟨(z, r), ⟨trivial, hr.1, hr'⟩, rfl⟩
        rw [← between_mul _ (Path.Homotopic.Quotient.mk hj.somePath) _]
        refine mul_mem (inW false _ _ _ (fun t => ?_) (JoinedIn.somePath_mem _))
          (inW true _ _ _ (JoinedIn.somePath_mem _) fun t => ?_) <;>
          obtain ⟨p, hp, e⟩ := hj.somePath_mem t <;> rw [← e]
        · rintro ⟨p', hp', e'⟩
          rw [hΦ.injective e'] at hp'
          linarith [hp'.2.1, hp.2.2]
        · exact ⟨p, ⟨trivial, hp.2.1, by linarith [hp.2.2]⟩, rfl⟩
      · have hj : JoinedIn (Φ '' (univ ×ˢ Ioo (3 / 2 : ℝ) 3)) (Φ (1, 2)) (Φ (z, r)) :=
          ((((isPathConnected_univ (X := Circle)).prod
            ((convex_Ioo _ _).isPathConnected ⟨2, by norm_num, by norm_num⟩))).image
              hΦ.continuous).joinedIn _ ⟨(1, 2), ⟨trivial, by norm_num, by norm_num⟩, rfl⟩ _
              ⟨(z, r), ⟨trivial, hr', hr.2⟩, rfl⟩
        rw [← between_mul _ (Path.Homotopic.Quotient.mk (κ.trans hj.somePath)) _,
          ← between_mul (L true _ hv) (Path.Homotopic.Quotient.mk (β.trans hj.somePath))
            (Path.Homotopic.Quotient.mk (κ.trans hj.somePath))]
        refine mul_mem (inW false _ _ _ (range_subset_iff.1 ?_) (JoinedIn.somePath_mem _))
          (mul_mem ?_ (inW true _ _ _ (JoinedIn.somePath_mem _) (range_subset_iff.1 ?_)))
        · rw [Path.trans_range]
          refine union_subset (range_subset_iff.2 fun t => hAO (hκ t))
            (range_subset_iff.2 fun t => ?_)
          obtain ⟨p, hp, e⟩ := hj.somePath_mem t
          rw [← e]
          rintro ⟨p', hp', e'⟩
          rw [hΦ.injective e'] at hp'
          linarith [hp'.2.2, hp.2.1]
        · rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, between_trans]
          exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
        · rw [Path.trans_range]
          refine union_subset (range_subset_iff.2 hβ)
            (range_subset_iff.2 fun t => ?_)
          obtain ⟨p, hp, e⟩ := hj.somePath_mem t
          exact e ▸ ⟨p, ⟨trivial, by linarith [hp.2.1], hp.2.2⟩, rfl⟩
    rintro (_ | _) (_ | _) x hi hj
    · rw [between_self]; exact one_mem H
    · rw [← inv_between]; exact inv_mem (key x hj hi)
    · exact key x hi hj
    · rw [between_self]; exact one_mem H

/-- **Generators along a band.** A subgroup with the loops off the strip between the heights zero
and two and the core, and with one loop across the strip, is everything, if off the strip the
space is path connected. -/
theorem eq_top_of_outside_band (hΦ : IsOpenEmbedding Φ)
    (hA : IsPathConnected (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ)
    (hx : Φ (1, 0) ∈ (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ) :
    ∃ g : FundamentalGroup M (Φ (1, 0)),
      loopsIn (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ hx ⊔ Subgroup.zpowers g = ⊤ := by
  obtain ⟨β⟩ : Nonempty {β : Path (Φ (1, 0)) (Φ (1, 2)) // ∀ t, β t ∈ Φ '' (univ ×ˢ Ioo (-1 : ℝ) 3)} := by
    have h := ((((isPathConnected_univ (X := Circle)).prod
      ((convex_Ioo (-1 : ℝ) 3).isPathConnected ⟨0, by norm_num, by norm_num⟩))).image
        hΦ.continuous).joinedIn _ ⟨(1, 0), ⟨trivial, by norm_num, by norm_num⟩, rfl⟩ _
        ⟨(1, 2), ⟨trivial, by norm_num, by norm_num⟩, rfl⟩
    exact ⟨⟨h.somePath, h.somePath_mem⟩⟩
  have h2 : Φ (1, 2) ∈ (Φ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ := by simp [hΦ.injective.eq_iff]
  exact ⟨_, eq_top_of_band_crossing hΦ hA hx β.1 (hA.joinedIn _ hx _ h2).somePath β.2
    (JoinedIn.somePath_mem _)⟩

/-- A deformation into one side of a two-sided set. -/
theorem mk_mem_loopsIn_side (hΦ : IsOpenEmbedding Φ) {A B : Set M} (hcov : A ∪ B = univ)
    (hAU : ∀ p, Φ p ∈ A ↔ p.2 ≤ 0) (hx : Φ (1, 0) ∈ A) (q : Path (Φ (1, 0)) (Φ (1, 0)))
    (hq : ∀ t, q t ∈ Bᶜ ∪ Φ '' (univ ×ˢ Iio 1)) :
    fromPath (Path.Homotopic.Quotient.mk q) ∈ loopsIn A hx := by
  let φ : ℝ → ℝ := fun t => -max 0 (min t (4 - t))
  have hφ0 : ∀ t, t ∉ Icc (0 : ℝ) 4 → φ t = 0 := fun t ht => by
    rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
    · simp [φ, max_eq_left (min_le_of_left_le h.le : min t (4 - t) ≤ 0)]
    · simp [φ, max_eq_left (min_le_of_right_le (by linarith) : min t (4 - t) ≤ 0)]
  refine mk_mem_loopsIn_of_deform hx (continuous_bandPush hΦ (by fun_prop : Continuous φ) hφ0)
    (fun y => bandPush_zero hΦ.injective _ y)
    (fun s => by simp [bandPush_apply hΦ.injective, φ]) q fun t => ?_
  by_cases hr : q t ∈ range Φ
  · obtain ⟨⟨z, r⟩, e⟩ := hr
    rw [← e, bandPush_apply hΦ.injective, hAU, one_mul]
    have hr1 : r < 1 := by
      rcases hq t with h | ⟨p, ⟨-, hp⟩, h⟩
      · have hA : q t ∈ A := ((hcov ▸ mem_univ (q t)) : q t ∈ A ∪ B).resolve_right h
        rw [← e, hAU] at hA
        exact lt_of_le_of_lt hA one_pos
      · rw [hΦ.injective (h.trans e.symm)] at hp
        exact hp
    show r + -max 0 (min r (4 - r)) ≤ 0
    rw [min_eq_left (by linarith)]
    linarith [le_max_right 0 r]
  · rw [bandPush_of_notMem _ _ hr]
    exact ((hcov ▸ mem_univ (q t)) : q t ∈ A ∪ B).resolve_right
      ((hq t).resolve_right fun h => hr (image_subset_range _ _ h))

omit [T2Space M] in
/-- The side with a collar is path connected. -/
theorem isPathConnected_side_thickened (hΦ : IsOpenEmbedding Φ) {A B : Set M}
    (hcov : A ∪ B = univ) (hA : IsPathConnected A) (hAU : ∀ p, Φ p ∈ A ↔ p.2 ≤ 0)
    (hAB : A ∩ B ⊆ range Φ) :
    IsPathConnected (Bᶜ ∪ Φ '' (univ ×ˢ Iio 1)) := by
  have hsplit : Bᶜ ∪ Φ '' (univ ×ˢ Iio 1) = A ∪ Φ '' (univ ×ˢ Iio 1) := by
    ext y
    refine ⟨fun h => h.imp_left ((hcov ▸ mem_univ y : y ∈ A ∪ B).resolve_right ·), ?_⟩
    rintro (h | h)
    · by_cases hy : y ∈ B
      · obtain ⟨p, rfl⟩ := hAB ⟨h, hy⟩
        exact Or.inr ⟨p, ⟨trivial, lt_of_le_of_lt ((hAU p).1 h) one_pos⟩, rfl⟩
      · exact Or.inl hy
    · exact Or.inr h
  rw [hsplit]
  exact hA.union ((((isPathConnected_univ (X := Circle)).prod
      ((convex_Iio (1 : ℝ)).isPathConnected ⟨0, mem_Iio.2 one_pos⟩))).image hΦ.continuous)
    ⟨Φ (1, 0), (hAU _).2 le_rfl, (1, 0), ⟨trivial, show (0 : ℝ) < 1 from one_pos⟩, rfl⟩

/-! ### The groups of a curve -/

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] {U : TopologicalSpace.Opens M}
  (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U)

/-- The core as a free loop. -/
def coreMap : C(Circle, M) :=
  ⟨fun z => annulusMap Ψ (z, 0),
    (FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ).continuous.comp (by fun_prop)⟩

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A point of a rim is not an interior point of the outside of the band. -/
theorem not_isPlanarAt_rim {h : ℝ} (hh : h = 0 ∨ h = 2) (z : Circle)
    (ha : annulusMap Ψ (z, h) ∈ outsideBand Ψ) :
    ¬ IsPlanarAt (⟨_, ha⟩ : ↥(outsideBand Ψ)) := by
  refine not_isPlanarAt_of_mem_closure_compl ha
    (FiniteOrderSimple.isPlanarAt_of_boundaryless _) ?_
  rw [outsideBand, compl_compl]
  refine image_closure_subset_closure_image
    (FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ).continuous ⟨(z, h), ?_, rfl⟩
  rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
  rcases hh with rfl | rfl <;> simp

omit [ConnectedSpace M] in
/-- **The outside of a non-separating curve commutes modulo the curve.** -/
theorem commutator_loopsIn_outsideBand_le (o : Manifold.Orientation (𝓡∂ 2) M)
    (hM : IsOfType M 2 0 0) (hcon : IsPreconnected (core Ψ)ᶜ)
    (hx : coreMap Ψ 1 ∈ outsideBand Ψ) :
    ⁅loopsIn (outsideBand Ψ) hx, loopsIn (outsideBand Ψ) hx⁆ ≤
      Subgroup.normalClosure {circleClass (coreMap Ψ)} := by
  have hΦ := FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  obtain ⟨k, hk, hO⟩ := DefectTQFT.AGS.exists_isOfType_outside Ψ o hM hcon
  obtain rfl : k = 1 := by omega
  have : ConnectedSpace ↥(outsideBand Ψ) := hO.connectedSpace
  have : LocallyPathConnectedSpace ↥(outsideBand Ψ) := hO.locallyPathConnectedSpace
  have hin : ∀ h : ℝ, (h = 0 ∨ h = 2) → ∀ z, annulusMap Ψ (z, h) ∈ outsideBand Ψ :=
    fun h hh z => (annulusMap_mem_outsideBand Ψ _).2 (by rcases hh with rfl | rfl <;> simp)
  set N := Subgroup.normalClosure {circleClass (coreMap Ψ)}
  have hcN : circleClass (coreMap Ψ) ∈ N := Subgroup.subset_normalClosure rfl
  have hc' := hΦ.continuous
  let γ₀ : C(Circle, ↥(outsideBand Ψ)) :=
    ⟨fun z => ⟨annulusMap Ψ (z, 0), hin 0 (Or.inl rfl) z⟩, by fun_prop⟩
  let γ₁ : C(Circle, ↥(outsideBand Ψ)) :=
    ⟨fun z => ⟨annulusMap Ψ (z, 2), hin 2 (Or.inr rfl) z⟩, by fun_prop⟩
  obtain ⟨e, δ₀, δ₁, p, he₀, he₁⟩ := DefectTQFT.AGS.exists_basis_of_two_circles hO γ₀ γ₁
    (fun z z' h => (Prod.mk.inj (hΦ.injective
      (show annulusMap Ψ (z, 0) = annulusMap Ψ (z', 0) from
        congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) h))).1)
    (fun z z' h => (Prod.mk.inj (hΦ.injective
      (show annulusMap Ψ (z, 2) = annulusMap Ψ (z', 2) from
        congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) h))).1)
    (fun z => not_isPlanarAt_rim Ψ (Or.inl rfl) z _)
    (fun z => not_isPlanarAt_rim Ψ (Or.inr rfl) z _)
    (disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => by
      have h := (Prod.mk.inj (hΦ.injective (show annulusMap Ψ (z, 0) = annulusMap Ψ (z', 2) from
        congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) (hz.trans hz'.symm)))).2
      norm_num at h)
  let i : C(↥(outsideBand Ψ), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) →* FundamentalGroup M (coreMap Ψ 1) :=
    (FundamentalGroup.map i (γ₀ 1)).comp e.toMonoidHom
  have hq : f (FreeGroup.of (Sum.inr 0)) ∈ N := by
    have h : f (FreeGroup.of (Sum.inr 0)) ^ (δ₀ : ℤ) = circleClass (coreMap Ψ) := by
      rw [← map_zpow]
      exact congrArg (FundamentalGroup.map i (γ₀ 1)) he₀
    rw [show f (FreeGroup.of (Sum.inr 0)) = circleClass (coreMap Ψ) ^ (δ₀ : ℤ) by
      rw [← h, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]]
    exact zpow_mem hcN _
  have hrel : f (FreeGroup.map Sum.inl (surfaceRelator 1)) ∈ N := by
    set v := e ((FreeGroup.map Sum.inl (surfaceRelator 1) *
      FreeGroup.of (Sum.inr 0)) ^ (δ₁ : ℤ))
    have hv : RepresentsLoop v γ₁ := ⟨p, he₁⟩
    have hH : (i.comp γ₁).Homotopic (coreMap Ψ) :=
      ⟨{ toFun := fun q => annulusMap Ψ (q.2, 2 * (1 - (q.1 : ℝ)))
         continuous_toFun := hΦ.continuous.comp (by fun_prop)
         map_zero_left := fun z => by simp [i, γ₁]
         map_one_left := fun z => by simp [coreMap] }⟩
    obtain ⟨w, hw⟩ := isConj_iff.1
      ((representsLoop_circleClass (coreMap Ψ)).isConj ((hv.map i).of_homotopic hH))
    have h1 : f ((FreeGroup.map Sum.inl (surfaceRelator 1) *
        FreeGroup.of (Sum.inr 0)) ^ (δ₁ : ℤ)) ∈ N := by
      show FundamentalGroup.map i (γ₀ 1) v ∈ N
      rw [← hw]
      exact Subgroup.normalClosure_normal.conj_mem _ hcN w
    rcases Int.units_eq_one_or δ₁ with h | h <;>
      simp only [h, Units.val_one, Units.val_neg, zpow_one, zpow_neg, map_inv,
        Subgroup.inv_mem_iff] at h1 <;> rw [map_mul] at h1
    · exact (Subgroup.mul_mem_cancel_right N hq).1 h1
    · exact (Subgroup.mul_mem_cancel_right N hq).1 h1
  have hle : loopsIn (outsideBand Ψ) (hin 0 (Or.inl rfl) 1) ≤ f.range := by
    rintro _ ⟨g, rfl⟩
    exact ⟨e.symm g, congrArg (FundamentalGroup.map i (γ₀ 1)) (e.apply_symm_apply g)⟩
  have hN : N.Normal := Subgroup.normalClosure_normal
  refine (Subgroup.commutator_mono hle hle).trans (commutator_range_le f ?_)
  have hgen : ∀ j : Fin 1 ⊕ Fin 1, ∀ j',
      ⁅f (.of (Sum.inl j)), f (.of (Sum.inl j'))⁆ ∈ N := fun j j' => by
    have h := commutator_range_le_of_genus_one (f.comp (FreeGroup.map Sum.inl)) (N := N) hrel
    refine h (Subgroup.commutator_mem_commutator ⟨.of j, ?_⟩ ⟨.of j', ?_⟩) <;>
      simp [FreeGroup.map.of]
  have hr : ∀ g, ⁅f (.of (Sum.inr 0)), g⁆ ∈ N := fun g => by
    rw [commutatorElement_def, mul_assoc, mul_assoc]
    exact mul_mem hq (by simpa [mul_assoc] using hN.conj_mem _ (inv_mem hq) g)
  rintro (j | j) (j' | j')
  · exact hgen j j'
  · rw [Subsingleton.elim j' 0, ← commutatorElement_inv]
    exact inv_mem (hr _)
  · rw [Subsingleton.elim j 0]
    exact hr _
  · rw [Subsingleton.elim j 0]
    exact hr _

/-- **The groups of an essential curve of a surface of genus two.** -/
theorem exists_curve_subgroups (o : Manifold.Orientation (𝓡∂ 2) M) (hM : IsOfType M 2 0 0)
    (hess : circleClass (coreMap Ψ) ≠ 1) :
    ∃ A B : Subgroup (FundamentalGroup M (coreMap Ψ 1)), A ⊔ B = ⊤ ∧
      ⁅A, A⁆ ≤ Subgroup.normalClosure {circleClass (coreMap Ψ)} ∧
      ⁅B, B⁆ ≤ Subgroup.normalClosure {circleClass (coreMap Ψ)} ∧
      ∀ c : C(Circle, M), (∀ z p, p.2 ∈ Icc (0 : ℝ) 2 → c z ≠ annulusMap Ψ p) →
        ∃ g, RepresentsLoop g c ∧ (g ∈ A ∨ g ∈ B) := by
  have hΦ := FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  set N := Subgroup.normalClosure {circleClass (coreMap Ψ)}
  have hcN : circleClass (coreMap Ψ) ∈ N := Subgroup.subset_normalClosure rfl
  by_cases hcon : IsPreconnected (core Ψ)ᶜ
  · obtain ⟨k, hk, hO⟩ := DefectTQFT.AGS.exists_isOfType_outside Ψ o hM hcon
    obtain rfl : k = 1 := by omega
    have : ConnectedSpace ↥(outsideBand Ψ) := hO.connectedSpace
    have : LocallyPathConnectedSpace ↥(outsideBand Ψ) := hO.locallyPathConnectedSpace
    have hOc : IsPathConnected (outsideBand Ψ) := isPathConnected_iff_pathConnectedSpace.2
      (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
    have hin : ∀ h : ℝ, (h = 0 ∨ h = 2) → ∀ z, annulusMap Ψ (z, h) ∈ outsideBand Ψ :=
      fun h hh z => (annulusMap_mem_outsideBand Ψ _).2 (by rcases hh with rfl | rfl <;> simp)
    obtain ⟨t, ht⟩ := eq_top_of_outside_band hΦ hOc (hin 0 (Or.inl rfl) 1)
    refine ⟨loopsIn (outsideBand Ψ) (hin 0 (Or.inl rfl) 1), Subgroup.zpowers t, ht, ?_,
      Subgroup.commutator_le.2 ?_, fun c hc => ?_⟩
    · exact commutator_loopsIn_outsideBand_le Ψ o hM hcon _
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      have h := commutatorElement_eq_one_iff_commute.2 (Commute.zpow_zpow_self t m n)
      exact h.symm ▸ one_mem N
    · obtain ⟨g, hg, hgc⟩ := exists_representsLoop_mem_loopsIn hOc (hin 0 (Or.inl rfl) 1) c
        fun z ⟨p, hp, e⟩ => hc z p (Ioo_subset_Icc_self hp.2) e.symm
      exact ⟨g, hgc, Or.inl hg⟩
  · obtain ⟨h, k, A, B, hA, hB, hcov, hAB, hAU, hBU, htA, htB, hpA, hpB, htM⟩ :=
      FiniteOrderSimple.exists_sides Ψ o hcon
    have hgenus : h + k = 2 := htM.genus_eq_of_punctured hM rfl
    have hpc : ∀ {S : Set M} {m : ℕ}, IsOfType ↥S m 1 0 → IsPathConnected S := fun {S _} hS => by
      have : ConnectedSpace ↥S := hS.connectedSpace
      have : LocallyPathConnectedSpace ↥S := hS.locallyPathConnectedSpace
      exact isPathConnected_iff_pathConnectedSpace.2
        (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
    have hcore : ∀ z, annulusMap Ψ (z, 0) ∈ core Ψ := fun z => ⟨(z, 0), rfl, rfl⟩
    have hside : ∀ {S : Set M} {m : ℕ} (hS : IsOfType ↥S m 1 0)
        (hSU : ∀ z, annulusMap Ψ (z, 0) ∈ S)
        (hpS : ∀ x : ↥S, (x : M) ∈ core Ψ → ¬ IsPlanarAt x),
        ∃ f : FreeGroup (Fin m ⊕ Fin m) →* FundamentalGroup M (coreMap Ψ 1),
          loopsIn S (hSU 1) ≤ f.range ∧ f (surfaceRelator m) = circleClass (coreMap Ψ) := by
      intro S m hS hSU hpS
      let γ : C(Circle, ↥S) := ⟨fun z => ⟨annulusMap Ψ (z, 0), hSU z⟩,
        (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩
      obtain ⟨e, he⟩ := hS.exists_mulEquiv_circleClass γ
        (fun z z' h => (Prod.mk.inj (hΦ.injective (show annulusMap Ψ (z, 0) = annulusMap Ψ (z', 0) from
          congrArg (fun a : ↥S => (a : M)) h))).1) fun z => hpS _ (hcore z)
      let i : C(↥S, M) := ⟨Subtype.val, continuous_subtype_val⟩
      refine ⟨(FundamentalGroup.map i (γ 1)).comp e.symm.toMonoidHom, ?_, ?_⟩
      · rintro _ ⟨g, rfl⟩
        exact ⟨e g, congrArg (FundamentalGroup.map i (γ 1)) (e.symm_apply_apply g)⟩
      · show FundamentalGroup.map i (γ 1) (e.symm (surfaceRelator m)) = _
        rw [← he, MulEquiv.symm_apply_apply]
        rfl
    obtain ⟨fA, hfA, hfAc⟩ := hside htA (fun z => (hAU _).2 le_rfl) hpA
    obtain ⟨fB, hfB, hfBc⟩ := hside htB (fun z => (hBU _).2 le_rfl) hpB
    have hh : h ≠ 0 := fun e => hess (by
      subst e
      exact hfAc.symm.trans ((congrArg fA surfaceRelator_zero).trans (map_one fA)))
    have hk : k ≠ 0 := fun e => hess (by
      subst e
      exact hfBc.symm.trans ((congrArg fB surfaceRelator_zero).trans (map_one fB)))
    obtain rfl : h = 1 := by omega
    obtain rfl : k = 1 := by omega
    refine ⟨loopsIn A ((hAU _).2 le_rfl), loopsIn B ((hBU _).2 le_rfl), ?_,
      (Subgroup.commutator_mono hfA hfA).trans
        (commutator_range_le_of_genus_one fA (hfAc ▸ hcN)),
      (Subgroup.commutator_mono hfB hfB).trans
        (commutator_range_le_of_genus_one fB (hfBc ▸ hcN)), fun c hc => ?_⟩
    · -- the negated band
      let Φ' : Circle × ℝ → M := fun p => annulusMap Ψ (p.1, -p.2)
      have hΦ' : IsOpenEmbedding Φ' :=
        hΦ.comp ((Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
      have h0 : Φ' (1, 0) = annulusMap Ψ (1, 0) := by simp [Φ']
      have hOA : IsOpen (Bᶜ ∪ annulusMap Ψ '' (univ ×ˢ Iio 1)) :=
        hB.isOpen_compl.union (hΦ.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
      have hOB : IsOpen (Aᶜ ∪ Φ' '' (univ ×ˢ Iio 1)) :=
        hA.isOpen_compl.union (hΦ'.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
      have hcov' : B ∪ A = univ := by rw [union_comm, hcov]
      have hBU' : ∀ p, Φ' p ∈ B ↔ p.2 ≤ 0 := fun p => by simp [Φ', hBU]
      have hsub : A ∩ B ⊆ range (annulusMap Ψ) := hAB.subset.trans (image_subset_range _ _)
      have hsub' : B ∩ A ⊆ range Φ' := by
        rintro y ⟨hy, hy'⟩
        obtain ⟨p, rfl⟩ := hsub ⟨hy', hy⟩
        exact ⟨(p.1, -p.2), by simp [Φ']⟩
      refine eq_top_of_isOpen_union hOA hOB ?_
        (isPathConnected_side_thickened hΦ hcov (hpc htA) hAU hsub)
        (isPathConnected_side_thickened hΦ' hcov' (hpc htB) hBU' hsub') ?_
        (w := coreMap Ψ 1) ⟨Or.inr ⟨(1, 0), ⟨trivial, mem_Iio.2 one_pos⟩, rfl⟩,
          Or.inr ⟨(1, 0), ⟨trivial, mem_Iio.2 one_pos⟩, h0⟩⟩ _
        (fun q hq => Subgroup.mem_sup_left (mk_mem_loopsIn_side hΦ hcov hAU _ q hq))
        (fun q hq => Subgroup.mem_sup_right ?_)
      · refine eq_univ_of_forall fun y => ?_
        by_cases hy : y ∈ B
        · by_cases hy' : y ∈ A
          · obtain ⟨p, rfl⟩ := hsub ⟨hy', hy⟩
            exact Or.inl (Or.inr ⟨p, ⟨trivial, lt_of_le_of_lt ((hAU p).1 hy') one_pos⟩, rfl⟩)
          · exact Or.inr (Or.inl hy')
        · exact Or.inl (Or.inl hy)
      · have e : (Bᶜ ∪ annulusMap Ψ '' (univ ×ˢ Iio 1)) ∩ (Aᶜ ∪ Φ' '' (univ ×ˢ Iio 1)) =
            annulusMap Ψ '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
          ext y
          constructor
          · rintro ⟨hy | ⟨p, ⟨-, hp⟩, rfl⟩, hy' | ⟨p', ⟨-, hp'⟩, e⟩⟩
            · exact absurd ((hcov ▸ mem_univ y : y ∈ A ∪ B).resolve_right hy) hy'
            · refine ⟨(p'.1, -p'.2), ⟨trivial, by simpa using hp', ?_⟩, e⟩
              by_contra h
              rw [not_lt] at h
              exact hy (e ▸ (hBU _).2 (le_trans zero_le_one h))
            · refine ⟨p, ⟨trivial, ?_, hp⟩, rfl⟩
              by_contra h
              rw [not_lt] at h
              exact hy' ((hAU _).2 (h.trans (by norm_num)))
            · have : -p'.2 = p.2 := congrArg Prod.snd (hΦ.injective e)
              exact ⟨p, ⟨trivial, by linarith [mem_Iio.1 hp'], hp⟩, rfl⟩
          · rintro ⟨p, ⟨-, hp⟩, rfl⟩
            exact ⟨Or.inr ⟨p, ⟨trivial, hp.2⟩, rfl⟩,
              Or.inr ⟨(p.1, -p.2), ⟨trivial, neg_lt.1 hp.1⟩, by simp [Φ']⟩⟩
        rw [e]
        exact (((isPathConnected_univ (X := Circle)).prod
          ((convex_Ioo _ _).isPathConnected ⟨0, by norm_num, by norm_num⟩))).image hΦ.continuous
      · have h := mk_mem_loopsIn_side hΦ' hcov' hBU' (h0.symm ▸ (hBU _).2 le_rfl)
          (q.cast h0 h0) hq
        have key : ∀ (y : M) (hy : y = coreMap Ψ 1) (q : Path (coreMap Ψ 1) (coreMap Ψ 1))
            (hB' : y ∈ B), fromPath (Path.Homotopic.Quotient.mk (q.cast hy hy)) ∈ loopsIn B hB' →
            fromPath (Path.Homotopic.Quotient.mk q) ∈ loopsIn B ((hBU _).2 le_rfl) := by
          rintro _ rfl q hB' h
          exact h
        exact key _ h0 q _ h
    · obtain ⟨S, hS, hsub⟩ : ∃ S, (S = A ∨ S = B) ∧ ∀ z, c z ∈ S := by
        have hnot : ∀ z, c z ∉ A ∩ B := fun z hz => by
          rw [hAB] at hz
          obtain ⟨p, hp, e⟩ := hz
          exact hc z p (by rw [show p.2 = 0 from hp]; norm_num) e.symm
        have := (isPreconnected_range c.continuous).subset_or_subset
          hB.isOpen_compl hA.isOpen_compl
        rcases this (disjoint_left.2 fun y h h' => h'
            ((hcov ▸ mem_univ y : y ∈ A ∪ B).resolve_right h)) (by
          rintro _ ⟨z, rfl⟩
          by_cases hz : c z ∈ B
          · exact Or.inr fun h => hnot z ⟨h, hz⟩
          · exact Or.inl hz) with h | h
        · exact ⟨A, Or.inl rfl, fun z =>
            (hcov ▸ mem_univ (c z) : c z ∈ A ∪ B).resolve_right (h (mem_range_self z))⟩
        · exact ⟨B, Or.inr rfl, fun z =>
            (hcov ▸ mem_univ (c z) : c z ∈ A ∪ B).resolve_left (h (mem_range_self z))⟩
      rcases hS with rfl | rfl
      · obtain ⟨g, hg, hgc⟩ := exists_representsLoop_mem_loopsIn (hpc htA) ((hAU (1, 0)).2 le_rfl) c hsub
        exact ⟨g, hgc, Or.inl hg⟩
      · obtain ⟨g, hg, hgc⟩ := exists_representsLoop_mem_loopsIn (hpc htB) ((hBU (1, 0)).2 le_rfl) c hsub
        exact ⟨g, hgc, Or.inr hg⟩

end Manifold3.SeifertIsotopy
