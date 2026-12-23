/-
The separating disc round two adjacent holes of a grid.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.RowLoop
import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.BandPlane
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.LevelDisc

/-!
# The band of two adjacent squares

On a level unrolled so that the circles of two discs are the grid, an ellipse about two holes in
squares that are side by side misses the level lines and crosses one upright line twice.  Its
circle cuts the level into the part round the curve and the part along the level lines, both
connected without the upright lines; it is null in the side of the second disc, as the row of the
two squares is capped on both edges by that disc.  So it bounds a disc of that side that forms a
vertical pair with the first one.

## Main results

* `Manifold3.SeifertIsotopy.nullhomotopic_bandCircle`: the circle is null in the side.
* `Manifold3.SeifertIsotopy.exists_band_disc`: the disc.
* `Manifold3.SeifertIsotopy.exists_band_disc_level`: the disc below a regular level.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A curve that cuts a surface into two connected parts, each carrying a loop that is not null, is
not contractible. -/
theorem not_isContractibleCurve_of_cut {M : Type*} [TopologicalSpace M] [T2Space M]
    {L D T T' : Set M} (hcharts : Port.HasPlaneCharts ↥L)
    (hbound : ∀ C : Set ↥L, Surface.IsContractibleCurve C → Surface.BoundsDisk C)
    (hLD : L \ D = T ∪ T') (hT : IsPreconnected T) (hT' : IsPreconnected T') (c e : C(Circle, ↥L))
    (hc : ∀ u, (c u : M) ∈ T) (hcn : ¬c.Nullhomotopic) (he : ∀ u, (e u : M) ∈ T')
    (hen : ¬e.Nullhomotopic) : ¬Surface.IsContractibleCurve ((↑) ⁻¹' D : Set ↥L) := by
  intro hC
  obtain ⟨f, hf, hfC⟩ := hbound _ hC
  set U := f '' {z | ‖(z : ℂ)‖ < 1}
  have hout : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → (f z : M) ∈ T ∪ T' := fun z hz => by
    refine hLD.le ⟨(f z).2, fun hzD => ?_⟩
    obtain ⟨w, hw, e1⟩ := hfC.ge (show f z ∈ ((↑) ⁻¹' D : Set ↥L) from hzD)
    rw [hf.injective e1] at hw
    exact (ne_of_lt hz) hw
  have hUo : IsOpen U := by
    let j : ℂ → ↥L := extend Subtype.val f fun _ => f ⟨0, by simp⟩
    have hj : ∀ z : closedBall (0 : ℂ) 1, j z = f z := fun z =>
      Subtype.val_injective.extend_apply f _ z
    have : U = j '' ball 0 1 := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, mem_ball_zero_iff.2 hz, hj z⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, (hj ⟨z, _⟩).symm⟩
    rw [this]
    refine Port.isOpen_image_of_planeCharts Port.hasPlaneCharts_plane hcharts isOpen_ball
      ((continuousOn_iff_continuous_domRestrict.2 ?_).mono ball_subset_closedBall)
      fun z hz w hw h => ?_
    · exact hf.continuous.congr fun z => (hj z).symm
    rw [show j z = f ⟨z, ball_subset_closedBall hz⟩ from hj ⟨z, _⟩,
      show j w = f ⟨w, ball_subset_closedBall hw⟩ from hj ⟨w, _⟩] at h
    exact congrArg Subtype.val (hf.injective h)
  have hall : ∀ {s : Set M}, IsPreconnected s → s ⊆ T ∪ T' →
      (∃ y ∈ U, (y : M) ∈ s) → ∀ y : ↥L, (y : M) ∈ s → y ∈ range f := by
    intro s hs hst ⟨y₀, hy₀, hy₀s⟩ y hy
    refine image_subset_range f {z | ‖(z : ℂ)‖ < 1} ?_
    have hsL : s ⊆ L := fun z hz => (hLD.ge (hst hz)).1
    have hs' : IsPreconnected (((↑) : ↥L → M) ⁻¹' s) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hsL]
      exact hs
    refine hs'.subset_of_closure_inter_subset hUo ⟨y₀, hy₀s, hy₀⟩ (fun w ⟨hw, hws⟩ => ?_) hy
    obtain ⟨z, rfl⟩ := closure_minimal (image_subset_range f _)
      (isCompact_range hf.continuous).isClosed hw
    refine ⟨z, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h1 => ?_, rfl⟩
    exact (hLD.ge (hst hws)).2 (hfC.le ⟨z, h1, rfl⟩)
  have hball : ∀ g₀ : C(Circle, ↥L), range g₀ ⊆ range f → g₀.Nullhomotopic := by
    intro g₀ hg₀
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    let h₀ : C(Circle, closedBall (0 : ℂ) 1) := ⟨fun u => hf.toHomeomorph.symm ⟨g₀ u,
      hg₀ (mem_range_self u)⟩, hf.toHomeomorph.symm.continuous.comp
        (g₀.continuous.subtype_mk _)⟩
    have e1 : g₀ = (⟨f, hf.continuous⟩ : C(closedBall (0 : ℂ) 1, ↥L)).comp h₀ :=
      ContinuousMap.ext fun u =>
        (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨g₀ u, _⟩)).symm
    rw [e1]
    simpa using ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_left h₀).comp_right
      (⟨f, hf.continuous⟩ : C(closedBall (0 : ℂ) 1, ↥L))
  have hy0 : f ⟨0, by simp⟩ ∈ U := ⟨_, show ‖(0 : ℂ)‖ < 1 by simp, rfl⟩
  rcases hout ⟨0, by simp⟩ (by simp) with h0 | h0
  · refine hcn (hball c ?_)
    rintro _ ⟨u, rfl⟩
    exact hall hT subset_union_left ⟨_, hy0, h0⟩ _ (hc u)
  · refine hen (hball e ?_)
    rintro _ ⟨u, rfl⟩
    exact hall hT' subset_union_right ⟨_, hy0, h0⟩ _ (he u)

variable {M : Type*} [TopologicalSpace M] {L γ A' n n' : Set M} {Λ : AddSubgroup (ℤ × ℤ)}
  {Φ : ℝ × ℝ → M}

section

variable (hΦ : GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) (bandData Λ) Φ)
include hΦ

theorem notMem_lattice_band : ((1, 0) : ℤ × ℤ) ∉ Λ := by
  simpa using hΦ.snd_sub_fst

theorem apply_mem_band {z : ℝ × ℝ} (hz : z ∉ (bandData Λ).holes) : Φ z ∈ L \ γ :=
  hΦ.image_eq ▸ mem_image_of_mem _ hz

theorem apply_add_intShift {z : ℝ × ℝ} {v : ℤ × ℤ} (hv : v ∈ Λ)
    (hz : z ∉ (bandData Λ).holes) : Φ (z + intShift v) = Φ z :=
  ((hΦ.apply_eq_iff _ _ hz (add_intShift_notMem_holes hv hz)).2 ⟨v, hv, rfl⟩).symm

/-- One upright circle, so some period shifts the squares by one. -/
theorem exists_mem_lattice_fst_eq_one (hc : IsPreconnected (n ∩ L)) (hnγ : Disjoint n γ) :
    ∃ w ∈ Λ, w.1 = 1 := by
  by_contra! hno
  set P₁ : Set ℤ := {k | ∃ v ∈ Λ, v.1 = k}
  let U : Prop → Set (ℝ × ℝ) := fun s =>
    {z | ∃ k : ℤ, (k ∈ P₁ ↔ s) ∧ |z.1 - k| < 1 / 2} \ (bandData Λ).holes
  have hUo : ∀ s, IsOpen (U s) := fun s => by
    have : U s = (⋃ k ∈ {k : ℤ | k ∈ P₁ ↔ s}, {z : ℝ × ℝ | |z.1 - (k : ℝ)| < 1 / 2}) ∩
        (bandData Λ).holesᶜ := by
      ext z; simp [U]
    rw [this]
    exact (isOpen_biUnion fun k _ => isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_compl_holes _)
  obtain ⟨O₀, hO₀, hO₀e⟩ := hΦ.isOpen_image _ (fun z hz => hz.2) (hUo True)
  obtain ⟨O₁, hO₁, hO₁e⟩ := hΦ.isOpen_image _ (fun z hz => hz.2) (hUo False)
  have hline : ∀ k : ℤ, ((k : ℝ), (0 : ℝ)) ∉ (bandData Λ).holes := fun k =>
    notMem_holes_of_line k (Or.inl rfl)
  have hmem : ∀ (s : Prop) (k : ℤ), (k ∈ P₁ ↔ s) → Φ ((k : ℝ), 0) ∈ n ∩ L ∧
      Φ ((k : ℝ), 0) ∈ Φ '' U s := fun s k hk =>
    ⟨(hΦ.preimage_upright _ (hline k)).2 ⟨k, rfl⟩, ⟨_, ⟨⟨k, hk, by simp⟩, hline k⟩, rfl⟩⟩
  have h0 := hmem True 0 (iff_true_intro ⟨0, Λ.zero_mem, rfl⟩)
  have h1 := hmem False 1 (iff_false_intro fun ⟨v, hv, hv1⟩ => hno v hv hv1)
  obtain ⟨x, hx, hx0, hx1⟩ := hc O₀ O₁ hO₀ hO₁ (fun x hx => by
    have hxγ : x ∉ γ := hnγ.notMem_of_mem_left hx.1
    obtain ⟨z, hz, rfl⟩ := hΦ.image_eq.ge ⟨hx.2, hxγ⟩
    obtain ⟨k, hk⟩ := (hΦ.preimage_upright z hz).1 hx
    by_cases hkP : k ∈ P₁
    · exact Or.inl (hO₀e.le ⟨z, ⟨⟨k, iff_true_intro hkP, by simp [hk]⟩, hz⟩, rfl⟩).1
    · exact Or.inr (hO₁e.le ⟨z, ⟨⟨k, iff_false_intro hkP, by simp [hk]⟩, hz⟩, rfl⟩).1)
    ⟨_, h0.1, (hO₀e.le h0.2).1⟩ ⟨_, h1.1, (hO₁e.le h1.2).1⟩
  obtain ⟨z, ⟨⟨k, hk, hzk⟩, hzH⟩, e1⟩ := hO₀e.ge ⟨hx0, hx.2⟩
  obtain ⟨w, ⟨⟨k', hk', hwk⟩, hwH⟩, e2⟩ := hO₁e.ge ⟨hx1, hx.2⟩
  obtain ⟨v, hv, rfl⟩ := (hΦ.apply_eq_iff _ _ hzH hwH).1 (e1.trans e2.symm)
  have h' : |(((k' - (k + v.1)) : ℤ) : ℝ)| < 1 := by
    simp only [Prod.fst_add] at hwk
    push_cast
    rw [abs_lt] at hzk hwk ⊢
    constructor <;> linarith
  have hkk : k' - (k + v.1) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h')
  obtain ⟨u, hu, huk⟩ := hk.2 trivial
  exact hk'.1 ⟨u + v, Λ.add_mem hu hv, by simp [huk]; omega⟩

/-- The level lines close up: a least horizontal period. -/
theorem exists_band_period (hn : IsCompact (n ∩ L)) (hn' : IsCompact (n' ∩ L))
    (hnγ : Disjoint n γ) [T2Space M] :
    ∃ P : ℕ, 0 < P ∧ ((P : ℤ), 0) ∈ Λ ∧ ∀ m : ℤ, (m, 0) ∈ Λ → |m| < P → m = 0 := by
  have hline : ∀ k : ℤ, ((k : ℝ), (0 : ℝ)) ∉ (bandData Λ).holes := fun k =>
    notMem_holes_of_line k (Or.inl rfl)
  have hex : ∃ P : ℕ, 0 < P ∧ ((P : ℤ), 0) ∈ Λ := by
    let p : ℕ → M := fun k => Φ (((k : ℤ) : ℝ), 0)
    have hp : ∀ k, p k ∈ (n ∩ L) ∩ (n' ∩ L) := fun k =>
      ⟨(hΦ.preimage_upright _ (hline k)).2 ⟨k, rfl⟩,
        (hΦ.preimage_level _ (hline k)).2 ⟨0, by simp⟩⟩
    have hfin : ((n ∩ L) ∩ (n' ∩ L)).Finite := by
      refine (hn.inter_right hn'.isClosed).finite (isDiscrete_iff_forall_mem_exists_isOpen.2
        fun x hx => ?_)
      have hxγ : x ∉ γ := hnγ.notMem_of_mem_left hx.1.1
      obtain ⟨z, hz, rfl⟩ := hΦ.image_eq.ge ⟨hx.1.2, hxγ⟩
      obtain ⟨k, hk⟩ := (hΦ.preimage_upright z hz).1 hx.1
      obtain ⟨l, hl⟩ := (hΦ.preimage_level z hz).1 hx.2
      obtain ⟨V, hV, hVe⟩ := hΦ.isOpen_image (ball z (1 / 2) ∩ (bandData Λ).holesᶜ)
        inter_subset_right (isOpen_ball.inter (isOpen_compl_holes _))
      refine ⟨V, hV, subset_antisymm (fun y hy => ?_) (singleton_subset_iff.2
        ⟨(hVe.le ⟨z, ⟨mem_ball_self (by norm_num), hz⟩, rfl⟩).1, hx⟩)⟩
      obtain ⟨w, ⟨hwb, hwH⟩, rfl⟩ := hVe.ge ⟨hy.1, hy.2.1.2⟩
      obtain ⟨k', hk'⟩ := (hΦ.preimage_upright w hwH).1 hy.2.1
      obtain ⟨l', hl'⟩ := (hΦ.preimage_level w hwH).1 hy.2.2
      simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, hk, hk', hl, hl'] at hwb
      have a : k' = k := by
        have : |(((k' - k : ℤ)) : ℝ)| < 1 := by push_cast; linarith
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
      have b : l' = l := by
        have : |(((l' - l : ℤ)) : ℝ)| < 1 := by push_cast; linarith
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
      rw [mem_singleton_iff, show w = z from Prod.ext (by rw [hk', hk, a]) (by rw [hl', hl, b])]
    obtain ⟨i, j, hij, hpij⟩ : ∃ i j, i < j ∧ p i = p j := by
      obtain ⟨i, -, j, -, hne, he'⟩ := (infinite_univ (α := ℕ)).exists_ne_map_eq_of_mapsTo
        (fun k _ => hp k) hfin
      rcases lt_or_gt_of_ne hne with h | h
      exacts [⟨i, j, h, he'⟩, ⟨j, i, h, he'.symm⟩]
    obtain ⟨v, hv, e1⟩ := (hΦ.apply_eq_iff _ _ (hline i) (hline j)).1 hpij
    simp only [Prod.mk_add_mk, Prod.ext_iff] at e1
    refine ⟨j - i, by omega, ?_⟩
    have a : v.1 = (j : ℤ) - i := by
      rw [← Int.cast_inj (α := ℝ)]; push_cast at e1 ⊢; linarith [e1.1]
    have b : v.2 = 0 := by
      rw [← Int.cast_inj (α := ℝ)]; push_cast at e1 ⊢; linarith [e1.2]
    convert hv using 1
    ext <;> simp [a, b]
    omega
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun m hm hlt => ?_⟩
  by_contra h0
  have hmem : ((m.natAbs : ℤ), 0) ∈ Λ := by
    rcases Int.natAbs_eq m with h | h
    · rwa [← h]
    · have := Λ.neg_mem hm
      rw [h] at this
      simpa using this
  have := Nat.find_min' hex ⟨Int.natAbs_pos.2 h0, hmem⟩
  rw [Int.abs_eq_natAbs] at hlt
  omega

/-- Near the centre of either half one comes arbitrarily close to the curve. -/
theorem closure_image_bandHalf_inter_nonempty [T2Space M] (hL : IsCompact L) {c : ℝ}
    (hc : c = 1 / 2 ∨ c = 3 / 2) : (closure (Φ '' bandHalf c) ∩ γ).Nonempty := by
  have h10 := notMem_lattice_band hΦ
  have hSH : bandHalf c ⊆ (bandData Λ).holesᶜ :=
    (bandHalf_subset h10 hc).trans bandInner_subset_compl_holes
  by_contra hne
  have hsub : closure (Φ '' bandHalf c) ⊆ L \ γ := fun x hx =>
    ⟨closure_minimal (by rintro _ ⟨z, hz, rfl⟩; exact (apply_mem_band hΦ (hSH hz)).1)
      hL.isClosed hx, fun hxγ => hne ⟨x, hx, hxγ⟩⟩
  have hK : IsCompact (closure (Φ '' bandHalf c)) :=
    hL.of_isClosed_subset isClosed_closure fun x hx => (hsub hx).1
  choose w hw hwx using fun x : closure (Φ '' bandHalf c) => hΦ.image_eq.ge (hsub x.2)
  choose r hr hr8 hrw using fun x => exists_two_mul_le_dist_holes (bandData Λ) (hw x)
  choose V hV hVeq using fun x => hΦ.isOpen_image (ball (w x) (r x))
    (fun z hz hzH => by linarith [hrw x z hzH, mem_ball'.1 hz, hr x]) isOpen_ball
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩,
    ((hVeq ⟨x, hx⟩).le ⟨w ⟨x, hx⟩, mem_ball_self (hr _), hwx _⟩).1⟩
  obtain ⟨δ, hδ, hδr, hδ8⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ t, δ ≤ r x) ∧ δ ≤ 1 / 8 := by
    rcases t.eq_empty_or_nonempty with rfl | hne'
    · exact ⟨1 / 8, by norm_num, by simp, le_rfl⟩
    · exact ⟨min (1 / 8) (t.inf' hne' r), lt_min (by norm_num)
        ((Finset.lt_inf'_iff hne').2 fun x _ => hr x),
        fun x hx => (min_le_right _ _).trans (Finset.inf'_le _ hx), min_le_left _ _⟩
  set z : ℝ × ℝ := (c + δ / 2, 1 / 2)
  have hzS : z ∈ bandHalf c := by
    refine ⟨⟨?_, ?_⟩, fun e2 => ?_⟩
    · simp only [bandGauge, z]
      rcases hc with rfl | rfl <;> nlinarith
    · show |c + δ / 2 - c| < 1 / 2
      rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith
    · have : c + δ / 2 = c := congrArg Prod.fst (mem_singleton_iff.1 e2)
      linarith
  obtain ⟨x, hxt, hxV⟩ := mem_iUnion₂.1 (ht (subset_closure (mem_image_of_mem _ hzS)))
  obtain ⟨w', hw', e2⟩ := (hVeq x).ge ⟨hxV, (apply_mem_band hΦ (hSH hzS)).1⟩
  have hw'H : w' ∉ (bandData Λ).holes := fun hh => by
    linarith [hrw x w' hh, mem_ball'.1 hw', hr x]
  obtain ⟨v, hv, hzv⟩ := (hΦ.apply_eq_iff _ _ hw'H (hSH hzS)).1 e2
  have hh : (c, (1 / 2 : ℝ)) - intShift v ∈ (bandData Λ).holes := by
    refine mem_holes_bandData.2 ⟨-v, Λ.neg_mem hv, ?_⟩
    rcases hc with rfl | rfl
    · exact Or.inl (by ext <;> simp <;> ring)
    · exact Or.inr (by ext <;> simp <;> ring)
  have h3 : dist w' ((c, (1 / 2 : ℝ)) - intShift v) = δ / 2 := by
    rw [show w' = z - intShift v by rw [hzv, add_sub_cancel_right], dist_sub_right]
    simp [z, Prod.dist_eq, abs_of_pos hδ]
    linarith
  have := hrw x _ hh
  have := dist_triangle (w x) w' ((c, (1 / 2 : ℝ)) - intShift v)
  have := mem_ball'.1 hw'
  linarith [hδr x hxt, hr x]

/-- Without the upright lines the part round the curve is connected. -/
theorem isPreconnected_band_inner_diff [T2Space M] (hL : IsCompact L) (hγ : IsPreconnected γ)
    (hne : γ.Nonempty) (hnγ : Disjoint n γ) :
    IsPreconnected ((γ ∪ Φ '' bandInner Λ) \ n) := by
  have h10 := notMem_lattice_band hΦ
  have hγn : ∀ x ∈ γ, x ∉ n := fun x hx => hnγ.notMem_of_mem_right hx
  have hhalf : ∀ c : ℝ, (c = 1 / 2 ∨ c = 3 / 2) → IsPreconnected (γ ∪ Φ '' bandHalf c) := by
    intro c hc
    have hconn : IsPreconnected (Φ '' bandHalf c) := (isPreconnected_bandHalf hc).image _
      (hΦ.continuousOn.mono ((bandHalf_subset h10 hc).trans bandInner_subset_compl_holes))
    obtain ⟨p, hp, hpγ⟩ := closure_image_bandHalf_inter_nonempty hΦ hL hc
    have hmid : IsPreconnected (insert p (Φ '' bandHalf c)) :=
      hconn.subset_closure (subset_insert _ _) (insert_subset_iff.2 ⟨hp, subset_closure⟩)
    have := hγ.union p hpγ (mem_insert _ _) hmid
    rwa [union_insert, insert_eq_of_mem (mem_union_left _ hpγ)] at this
  have hsplit : (γ ∪ Φ '' bandInner Λ) \ n =
      (γ ∪ Φ '' bandHalf (1 / 2)) ∪ (γ ∪ Φ '' bandHalf (3 / 2)) := by
    ext x
    constructor
    · rintro ⟨hx | ⟨z, ⟨⟨v, hv, hlt⟩, hzH⟩, rfl⟩, hxn⟩
      · exact Or.inl (Or.inl hx)
      · have hwH := add_intShift_notMem_holes (Λ.neg_mem hv) hzH
        have hwz := apply_add_intShift hΦ (Λ.neg_mem hv) hzH
        set w := z + intShift (-v)
        have hw : bandGauge w < 1 := by
          convert hlt using 2; ext <;> simp [w] <;> ring
        have hne : w.1 ≠ 1 := fun h => hxn <| by
          rw [← hwz]
          exact ((hΦ.preimage_upright w hwH).2 ⟨1, by simpa using h⟩).1
        have hb := abs_le.1 (abs_le_of_bandGauge_le hw.le).1
        rcases lt_or_gt_of_ne hne with h | h
        · refine Or.inl (Or.inr ⟨w, ⟨⟨hw, abs_lt.2 ⟨by linarith, by linarith⟩⟩,
            fun e1 => hwH (mem_holes_bandData.2 ⟨0, Λ.zero_mem, Or.inl ?_⟩)⟩, hwz⟩)
          rw [mem_singleton_iff.1 e1]; ext <;> simp
        · refine Or.inr (Or.inr ⟨w, ⟨⟨hw, abs_lt.2 ⟨by linarith, by linarith⟩⟩,
            fun e1 => hwH (mem_holes_bandData.2 ⟨0, Λ.zero_mem, Or.inr ?_⟩)⟩, hwz⟩)
          rw [mem_singleton_iff.1 e1]; ext <;> simp
    · have key : ∀ c : ℝ, (c = 1 / 2 ∨ c = 3 / 2) →
          Φ '' bandHalf c ⊆ (γ ∪ Φ '' bandInner Λ) \ n := by
        rintro c hc _ ⟨z, hz, rfl⟩
        have hzI := bandHalf_subset h10 hc hz
        refine ⟨Or.inr ⟨z, hzI, rfl⟩, fun hzn => ?_⟩
        obtain ⟨k, hk⟩ := (hΦ.preimage_upright z hzI.2).1 ⟨hzn, (apply_mem_band hΦ hzI.2).1⟩
        obtain ⟨⟨-, h2⟩, -⟩ := hz
        rw [abs_lt, hk] at h2
        rcases hc with rfl | rfl <;>
        · have a : ((2 * k : ℤ) : ℝ) < ((4 : ℤ) : ℝ) := by push_cast; linarith
          have b : ((0 : ℤ) : ℝ) < ((2 * k : ℤ) : ℝ) := by push_cast; linarith
          rw [Int.cast_lt] at a b
          obtain rfl : k = 1 := by omega
          push_cast at h2
          linarith
      rintro ((hx | hx) | (hx | hx))
      exacts [⟨Or.inl hx, hγn x hx⟩, key _ (Or.inl rfl) hx, ⟨Or.inl hx, hγn x hx⟩,
        key _ (Or.inr rfl) hx]
  rw [hsplit]
  obtain ⟨x, hx⟩ := hne
  exact (hhalf _ (Or.inl rfl)).union x (Or.inl hx) (Or.inl hx) (hhalf _ (Or.inr rfl))

/-- Without the upright lines the part along the level lines is connected. -/
theorem isPreconnected_band_outer_diff {w₁ : ℤ × ℤ} (hw₁ : w₁ ∈ Λ) (hw₁1 : w₁.1 = 1) :
    IsPreconnected (Φ '' bandOuter Λ \ n) := by
  have hTS : Φ '' bandOuter Λ \ n = Φ '' (bandOuter Λ ∩ {z | z.1 ∈ Ioo (0 : ℝ) 1}) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzn⟩
      set k := ⌊z.1⌋
      have hv : (-k) • w₁ ∈ Λ := Λ.zsmul_mem hw₁ _
      refine ⟨z + intShift ((-k) • w₁), ⟨fun u hu => ?_, ?_⟩,
        apply_add_intShift hΦ hv (bandOuter_subset_compl_holes hz)⟩
      · convert hz (u - (-k) • w₁) (Λ.sub_mem hu hv) using 2
        ext <;> simp <;> ring
      · have hne : z.1 ≠ k := fun h =>
          hzn ((hΦ.preimage_upright z (bandOuter_subset_compl_holes hz)).2 ⟨k, h⟩).1
        have := lt_of_le_of_ne (Int.floor_le z.1) (Ne.symm hne)
        have := Int.lt_floor_add_one z.1
        simp [hw₁1]
        constructor <;> simp only [k] at * <;> linarith
    · rintro ⟨z, ⟨hz, hz0, hz1⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, fun hzn => ?_⟩
      have hzH := bandOuter_subset_compl_holes hz
      obtain ⟨k, hk⟩ := (hΦ.preimage_upright z hzH).1 ⟨hzn, (apply_mem_band hΦ hzH).1⟩
      rw [hk] at hz0 hz1
      have a : (0 : ℤ) < k := by exact_mod_cast hz0
      have b : k < 1 := by exact_mod_cast hz1
      omega
  rw [hTS]
  exact (isPreconnected_bandStrip (notMem_lattice_band hΦ)).image _
    (hΦ.continuousOn.mono fun z hz => bandOuter_subset_compl_holes hz.1)

/-- The upright lines have no inner points. -/
theorem image_subset_closure_diff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUH : U ⊆ (bandData Λ).holesᶜ) : Φ '' U ⊆ closure (Φ '' U \ n) := by
  rintro _ ⟨z, hz, rfl⟩
  refine closure_mono (s := Φ '' (U ∩ {w | ∀ k : ℤ, w.1 ≠ k})) ?_ ?_
  · rintro _ ⟨w, ⟨hwU, hw⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hwU, fun hwn => ?_⟩
    obtain ⟨k, hk⟩ := (hΦ.preimage_upright w (hUH hwU)).1
      ⟨hwn, (apply_mem_band hΦ (hUH hwU)).1⟩
    exact hw k hk
  · refine ((hΦ.continuousOn z (hUH hz)).mono fun w hw => hUH hw.1).mem_closure_image ?_
    have hd : Dense {w : ℝ × ℝ | ∀ k : ℤ, w.1 ≠ k} := by
      have : {w : ℝ × ℝ | ∀ k : ℤ, w.1 ≠ k} = (range ((↑) : ℤ → ℝ))ᶜ ×ˢ univ := by
        ext w; simp [eq_comm]
      rw [this]
      exact ((countable_range _).dense_compl ℝ).prod dense_univ
    exact hd.open_subset_closure_inter hU hz

/-- The part round the curve is open in the level. -/
theorem exists_isOpen_band_inner [T2Space M] (hγL : γ ⊆ L) :
    ∃ O, IsOpen O ∧ γ ∪ Φ '' bandInner Λ = O ∩ L := by
  obtain ⟨O₁, hO₁, hO₁E⟩ := hΦ.isOpen_image _ bandInner_subset_compl_holes isOpen_bandInner
  set K := Φ '' {z | ∀ h ∈ (bandData Λ).holes, (1 / 8 : ℝ) ≤ dist z h}
  have hKc : IsClosed K := (hΦ.isCompact_image _ (by norm_num)).isClosed
  refine ⟨O₁ ∪ Kᶜ, hO₁.union hKc.isOpen_compl, subset_antisymm ?_ ?_⟩
  · rintro x (hx | hx)
    · refine ⟨Or.inr ?_, hγL hx⟩
      rintro ⟨z, hz, rfl⟩
      have hzH : z ∉ (bandData Λ).holes := fun hzH => by
        have := hz z hzH; norm_num at this
      exact (apply_mem_band hΦ hzH).2 hx
    · exact ⟨Or.inl (hO₁E.le hx).1, (hO₁E.le hx).2⟩
  · rintro x ⟨hx | hx, hxL⟩
    · exact Or.inr (hO₁E.ge ⟨hx, hxL⟩)
    · by_cases hxγ : x ∈ γ
      · exact Or.inl hxγ
      · obtain ⟨z, hz, rfl⟩ := hΦ.image_eq.ge ⟨hxL, hxγ⟩
        obtain ⟨h, hh, hlt⟩ : ∃ h ∈ (bandData Λ).holes, dist z h < 1 / 8 := by
          by_contra! hall
          exact hx ⟨z, hall, rfl⟩
        obtain ⟨v, hv, e1 | e1⟩ := mem_holes_bandData.1 hh <;>
          refine Or.inr ⟨z, ⟨⟨v, hv, ?_⟩, hz⟩, rfl⟩ <;>
          simp only [e1, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hlt <;>
          simp only [bandGauge, Prod.fst_sub, Prod.snd_sub] <;>
          nlinarith

/-- The circle cuts the level into two parts, open in it. -/
theorem band_cut [T2Space M] (hγL : γ ⊆ L) :
    L \ Φ '' {z | bandGauge z = 1} = Φ '' bandOuter Λ ∪ (γ ∪ Φ '' bandInner Λ) ∧
      Disjoint (Φ '' bandOuter Λ) (γ ∪ Φ '' bandInner Λ) ∧
      ∀ s ⊆ Φ '' bandOuter Λ ∪ (γ ∪ Φ '' bandInner Λ), IsPreconnected s →
        s ⊆ Φ '' bandOuter Λ ∨ s ⊆ γ ∪ Φ '' bandInner Λ := by
  have h10 := notMem_lattice_band hΦ
  have hsame : ∀ {z w}, z ∉ (bandData Λ).holes → w ∉ (bandData Λ).holes → Φ z = Φ w →
      ∃ v ∈ Λ, w = z + intShift v := fun hz hw h => (hΦ.apply_eq_iff _ _ hz hw).1 h
  have hsub : ∀ {z : ℝ × ℝ} {u v : ℤ × ℤ},
      z + intShift v - intShift (v + u) = z - intShift u := fun {z u v} => by
    ext <;> simp <;> ring
  have hcF : ∀ {z}, z ∉ (bandData Λ).holes → Φ z ∈ L \ γ := fun hz => apply_mem_band hΦ hz
  have hdisj : Disjoint (Φ '' bandOuter Λ) (γ ∪ Φ '' bandInner Λ) := disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩ (hx | ⟨w, ⟨⟨u, hu, hlt⟩, hwH⟩, h⟩)
    · exact (hcF (bandOuter_subset_compl_holes hz)).2 hx
    · obtain ⟨v, hv, rfl⟩ := hsame hwH (bandOuter_subset_compl_holes hz) h
      have := hz (v + u) (Λ.add_mem hv hu)
      rw [hsub] at this
      linarith
  have hcover : L \ Φ '' {z | bandGauge z = 1} =
      Φ '' bandOuter Λ ∪ (γ ∪ Φ '' bandInner Λ) := by
    ext x
    constructor
    · rintro ⟨hxL, hxd⟩
      by_cases hxγ : x ∈ γ
      · exact Or.inr (Or.inl hxγ)
      · obtain ⟨z, hz, rfl⟩ := hΦ.image_eq.ge ⟨hxL, hxγ⟩
        by_cases hlt : ∃ v ∈ Λ, bandGauge (z - intShift v) < 1
        · exact Or.inr (Or.inr ⟨z, ⟨hlt, hz⟩, rfl⟩)
        · push Not at hlt
          refine Or.inl ⟨z, fun v hv => lt_of_le_of_ne (hlt v hv) fun e1 => hxd ?_, rfl⟩
          refine ⟨z + intShift (-v), show bandGauge _ = 1 by
            rw [e1]; congr 1; ext <;> simp <;> ring, apply_add_intShift hΦ (Λ.neg_mem hv) hz⟩
    · rintro (⟨z, hz, rfl⟩ | hx | ⟨z, ⟨⟨u, hu, hlt⟩, hzH⟩, rfl⟩)
      · refine ⟨(hcF (bandOuter_subset_compl_holes hz)).1, fun ⟨w, hw, h⟩ => ?_⟩
        obtain ⟨v, hv, rfl⟩ :=
          hsame (notMem_holes_of_bandGauge_eq h10 hw) (bandOuter_subset_compl_holes hz) h
        have := hz v hv
        rw [add_sub_cancel_right] at this
        linarith [show bandGauge w = 1 from hw]
      · exact ⟨hγL hx, fun ⟨w, hw, h⟩ =>
          (hcF (notMem_holes_of_bandGauge_eq h10 hw)).2 (h ▸ hx)⟩
      · refine ⟨(hcF hzH).1, fun ⟨w, hw, h⟩ => ?_⟩
        obtain ⟨v, hv, rfl⟩ := hsame (notMem_holes_of_bandGauge_eq h10 hw) hzH h
        have hw1 : bandGauge w = 1 := hw
        have := eq_of_bandGauge_le h10 hu hv hlt.le (by rw [add_sub_cancel_right, hw1])
        rw [this, add_sub_cancel_right] at hlt
        linarith
  refine ⟨hcover, hdisj, fun s hst hs => ?_⟩
  obtain ⟨O, hO, hOT⟩ := hΦ.isOpen_image _ bandOuter_subset_compl_holes isOpen_bandOuter
  obtain ⟨O', hO', hOT'⟩ := exists_isOpen_band_inner hΦ hγL
  by_contra! hc
  obtain ⟨x, hx, hxT⟩ := not_subset.1 hc.1
  obtain ⟨y, hy, hyT⟩ := not_subset.1 hc.2
  have hsL : s ⊆ L := fun z hz => (hcover.ge (hst hz)).1
  obtain ⟨z, hz, hzO, hzO'⟩ := hs O O' hO hO'
    (fun z hz => (hst hz).imp (fun h => (hOT.le h).1) fun h => (hOT'.le h).1)
    ⟨y, hy, (hOT.le ((hst hy).resolve_right hyT)).1⟩
    ⟨x, hx, (hOT'.le ((hst hx).resolve_left hxT)).1⟩
  exact hdisj.notMem_of_mem_left (hOT.ge ⟨hzO, hsL hz⟩) (hOT'.ge ⟨hzO', hsL hz⟩)

/-- The circle of the band is null in the side of the disc of the level lines. -/
theorem nullhomotopic_bandCircle {P : ℕ} (hP : 0 < P) (hPΛ : ((P : ℤ), 0) ∈ Λ)
    (hPmin : ∀ m : ℤ, (m, 0) ∈ Λ → |m| < P → m = 0) (hLA : L ⊆ A') (hn'A : n' ⊆ A')
    {fd : closedBall (0 : ℂ) 1 → M} (hfd : IsEmbedding fd) (hfdn : range fd = n')
    (ψ : C(Circle, ↥A')) (hψ : ∀ u, (ψ u : M) = Φ (bandPoint u)) : ψ.Nullhomotopic := by
  classical
  have h10 := notMem_lattice_band hΦ
  have hP2 : (2 : ℝ) ≤ P := by
    have : P ≠ 1 := fun h => h10 (by simpa [h] using hPΛ)
    exact_mod_cast (show 2 ≤ P by omega)
  have hcH : ∀ u, bandPoint u ∉ (bandData Λ).holes := fun u =>
    notMem_holes_of_bandGauge_eq h10 (range_bandPoint.le (mem_range_self u))
  let Δ : C(closedBall (0 : ℂ) 1, ↥A') := ⟨fun z => ⟨fd z, hn'A (hfdn ▸ mem_range_self z)⟩,
    hfd.continuous.subtype_mk _⟩
  let back : ↥(range fd) → closedBall (0 : ℂ) 1 := hfd.toHomeomorph.symm
  have hlineY : ∀ (k : ℤ) (x : ℝ), (x, (k : ℝ)) ∉ (bandData Λ).holes := fun k x =>
    notMem_holes_of_line k (Or.inr rfl)
  have hlineX : ∀ (k : ℤ) (y : ℝ), ((k : ℝ), y) ∉ (bandData Λ).holes := fun k y =>
    notMem_holes_of_line k (Or.inl rfl)
  have hedge : ∀ (k : ℤ) (x : ℝ), Φ (x, (k : ℝ)) ∈ range fd := fun k x =>
    hfdn ▸ ((hΦ.preimage_level _ (hlineY k x)).2 ⟨k, rfl⟩).1
  let β : ℤ → C(ℝ, closedBall (0 : ℂ) 1) := fun k =>
    ⟨fun x => back ⟨Φ (x, (k : ℝ)), hedge k x⟩, hfd.toHomeomorph.symm.continuous.comp
      ((hΦ.continuousOn.comp_continuous (by fun_prop) (hlineY k)).subtype_mk _)⟩
  have hper : ∀ z : ℝ × ℝ, z ∉ (bandData Λ).holes → Φ (z + ((P : ℝ), 0)) = Φ z :=
    fun z hz => by simpa [intShift] using apply_add_intShift hΦ hPΛ hz
  have hΔβ : ∀ k x, (Δ (β k x) : M) = Φ (x, (k : ℝ)) := fun k x =>
    congrArg Subtype.val (hfd.toHomeomorph.apply_symm_apply _)
  let f : ℝ × ℝ → ↥A' := fun z => if hz : z ∈ (bandData Λ).holes then Δ ⟨0, by simp⟩ else
    ⟨Φ z, hLA (apply_mem_band hΦ hz).1⟩
  have hfval : ∀ z, z ∉ (bandData Λ).holes → (f z : M) = Φ z := fun z hz => by simp [f, hz]
  have hKH : ∀ z ∈ (Icc (0 : ℝ) P ×ˢ Icc (0 : ℝ) 1) ∩ {z | 1 ≤ bandGauge z},
      z ∉ (bandData Λ).holes := by
    rintro z ⟨⟨⟨a1, a2⟩, b1, b2⟩, hz1 : 1 ≤ bandGauge z⟩ hzH
    obtain ⟨v, hv, e1⟩ := mem_holes_bandData.1 hzH
    have hv2 : v.2 = 0 := by
      have : |((v.2 : ℤ) : ℝ)| < 1 := by
        rcases e1 with rfl | rfl <;> simp at b1 b2 ⊢ <;> rw [abs_lt] <;> constructor <;> linarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    have hv1 : v.1 = 0 := by
      rcases e1 with rfl | rfl <;> simp at a1 a2
      · refine hPmin v.1 (by rw [← hv2]; exact hv) ?_
        have l1 : ((-1 : ℤ) : ℝ) < ((v.1 : ℤ) : ℝ) := by push_cast; linarith
        have l2 : ((v.1 : ℤ) : ℝ) < (((P : ℤ)) : ℝ) := by push_cast; linarith
        rw [Int.cast_lt] at l1 l2
        rw [abs_lt]; omega
      · have l1 : ((-2 : ℤ) : ℝ) < ((v.1 : ℤ) : ℝ) := by push_cast; linarith
        have l2 : ((v.1 : ℤ) : ℝ) < (((P : ℤ) - 1 : ℤ) : ℝ) := by push_cast; linarith
        rw [Int.cast_lt] at l1 l2
        by_cases hneg : v.1 = -1
        · exact absurd (by simpa [show v = (-1, 0) from Prod.ext hneg hv2] using Λ.neg_mem hv) h10
        · exact hPmin v.1 (by rw [← hv2]; exact hv) (by rw [abs_lt]; omega)
    rcases e1 with rfl | rfl <;> simp [bandGauge, hv1, hv2] at hz1 <;> norm_num at hz1
  have hfc : ContinuousOn f ((Icc (0 : ℝ) P ×ˢ Icc (0 : ℝ) 1) ∩ {z | 1 ≤ bandGauge z}) :=
    IsInducing.subtypeVal.continuousOn_iff.2
      ((hΦ.continuousOn.mono hKH).congr fun z hz => hfval z (hKH z hz))
  refine nullhomotopic_rowLoop hP2 hfc (fun y _ => Subtype.ext ?_) Δ (β 0) (β 1)
    (fun x _ => Subtype.ext ?_) (fun x _ => Subtype.ext ?_) ?_ ?_ ψ fun u => Subtype.ext ?_
  · have h0 : ((0 : ℝ), y) ∉ (bandData Λ).holes := by simpa using hlineX 0 y
    rw [hfval _ (by simpa using hlineX P y), hfval _ h0]
    simpa using hper (0, y) h0
  · rw [hΔβ, hfval _ (by simpa using hlineY 0 x)]; simp
  · rw [hΔβ, hfval _ (by simpa using hlineY 1 x)]; simp
  · refine congrArg back (Subtype.ext ?_)
    simpa using hper (0, ((0 : ℤ) : ℝ)) (hlineY 0 0)
  · refine congrArg back (Subtype.ext ?_)
    simpa using hper (0, ((1 : ℤ) : ℝ)) (hlineY 1 0)
  · rw [hfval _ (hcH u)]; exact hψ u

end

/-- **The disc round two adjacent holes.** -/
theorem exists_band_disc [T2Space M] {g : GridData} {Ψ : ℝ × ℝ → M} (hL : IsCompact L)
    (hcharts : Port.HasPlaneCharts ↥L)
    (hbound : ∀ C : Set ↥L, Surface.IsContractibleCurve C → Surface.BoundsDisk C) (hLA : L ⊆ A')
    (hdisc : ∀ f : C(Circle, ↥A'), Injective f → (∀ u, (f u : M) ∈ L) → f.Nullhomotopic →
      ∃ D ⊆ A', IsProperDiscRel L D ∧ D ∩ L = range (Subtype.val ∘ f))
    (hγL : γ ⊆ L) (e : C(Circle, ↥L)) (he : range (Subtype.val ∘ e) = γ)
    (hess : ¬e.Nullhomotopic) (hn : IsProperDiscRel L n) (hnpre : IsPreconnected (L \ n))
    (hn' : IsSideDisc L A' n') (hnγ : Disjoint n γ) (hn'γ : Disjoint n' γ)
    (hΨ : GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) g Ψ) (hs : g.IsSideBySide) :
    ∃ D, IsSideDisc L A' D ∧ Disjoint D γ ∧ IsVerticalPair L n D ∧ (n ∩ D ∩ L).ncard = 2 ∧
      ∃ Λ Φ, GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) (bandData Λ) Φ ∧
        ∀ x ∈ γ, connectedComponentIn (L \ D) x ⊆ γ ∪ Φ '' bandInner Λ := by
  obtain ⟨Λ, Φ, hΦ⟩ := exists_band_normal_position hΨ hs
  have h10 := notMem_lattice_band hΦ
  obtain ⟨fn, hfn, hfnr⟩ := hn.isSimpleClosedCurve_inter
  obtain ⟨w₁, hw₁, hw₁1⟩ := exists_mem_lattice_fst_eq_one hΦ
    (hfnr ▸ isPreconnected_range hfn.continuous) hnγ
  obtain ⟨P, hP, hPΛ, hPmin⟩ := exists_band_period hΦ (hn.isCompact.inter_right hL.isClosed)
    (hn'.1.1.isCompact.inter_right hL.isClosed) hnγ
  set T : Set M := Φ '' bandOuter Λ
  set T' : Set M := γ ∪ Φ '' bandInner Λ
  set d : Set M := Φ '' {z | bandGauge z = 1}
  obtain ⟨hcover, hdisj, hsub⟩ := band_cut hΦ hγL
  have hγc : IsPreconnected γ :=
    he ▸ isPreconnected_range (continuous_subtype_val.comp e.continuous)
  have hγne : γ.Nonempty := he ▸ range_nonempty _
  have hTm : IsPreconnected (T \ n) := isPreconnected_band_outer_diff hΦ hw₁ hw₁1
  have hTp : IsPreconnected (T' \ n) := isPreconnected_band_inner_diff hΦ hL hγc hγne hnγ
  have hTc : IsPreconnected T := hTm.subset_closure sdiff_subset
    (image_subset_closure_diff hΦ isOpen_bandOuter bandOuter_subset_compl_holes)
  have hT'c : IsPreconnected T' := hTp.subset_closure sdiff_subset <| by
    rintro x (hx | hx)
    · exact subset_closure ⟨Or.inl hx, hnγ.notMem_of_mem_right hx⟩
    · exact closure_mono (sdiff_subset_sdiff_left subset_union_right)
        (image_subset_closure_diff hΦ isOpen_bandInner bandInner_subset_compl_holes hx)
  have hcH : ∀ u, bandPoint u ∉ (bandData Λ).holes := fun u =>
    notMem_holes_of_bandGauge_eq h10 (range_bandPoint.le (mem_range_self u))
  have hcF : ∀ {z}, z ∉ (bandData Λ).holes → Φ z ∈ L \ γ := fun hz => apply_mem_band hΦ hz
  let ψ : C(Circle, ↥A') := ⟨fun u => ⟨Φ (bandPoint u), hLA (hcF (hcH u)).1⟩,
    (hΦ.continuousOn.comp_continuous continuous_bandPoint hcH).subtype_mk _⟩
  have hψi : Injective ψ := fun u u' h => by
    obtain ⟨v, hv, e1⟩ := (hΦ.apply_eq_iff _ _ (hcH u) (hcH u')).1 (congrArg Subtype.val h)
    have r1 : bandGauge (bandPoint u) = 1 := range_bandPoint.le (mem_range_self u)
    have r2 : bandGauge (bandPoint u') = 1 := range_bandPoint.le (mem_range_self u')
    have := eq_of_bandGauge_le h10 (z := bandPoint u') Λ.zero_mem hv
      (by rw [sub_intShift_zero, r2]) (by rw [e1, add_sub_cancel_right, r1])
    rw [← this] at e1
    exact injective_bandPoint (by simpa [intShift, Prod.mk_zero_zero] using e1.symm)
  obtain ⟨fd, hfd, hfdn, -⟩ := hn'.1.1
  have hnull : ψ.Nullhomotopic := nullhomotopic_bandCircle hΦ hP hPΛ hPmin hLA hn'.2 hfd hfdn ψ
    fun _ => rfl
  obtain ⟨D, hDA, hDp, hDd⟩ := hdisc ψ hψi (fun u => (hcF (hcH u)).1) hnull
  have hDd' : D ∩ L = d := by
    rw [hDd, show (Subtype.val ∘ ψ : Circle → M) = Φ ∘ bandPoint from rfl, range_comp,
      range_bandPoint]
  have hLD : L \ D = T ∪ T' := by
    rw [← hcover, ← sdiff_inter_self_eq_sdiff, hDd']
  have hDγ : Disjoint D γ := disjoint_left.2 fun x hx hxγ => by
    obtain ⟨z, hz, rfl⟩ := hDd'.le ⟨hx, hγL hxγ⟩
    exact (hcF (notMem_holes_of_bandGauge_eq h10 hz)).2 hxγ
  have hlineX : ∀ y : ℝ, ((1 : ℝ), y) ∉ (bandData Λ).holes := fun y =>
    notMem_holes_of_line 1 (Or.inl (by simp))
  have hTne : Φ (1, 1) ∈ T :=
    mem_image_of_mem Φ (mem_bandOuter_of_level 1 (by simp))
  have hT'ne : Φ (1, 1 / 2) ∈ T' :=
    Or.inr (mem_image_of_mem Φ ⟨⟨0, Λ.zero_mem, by simp [bandGauge]⟩, hlineX _⟩)
  have hmemn : ∀ y : ℝ, Φ (1, y) ∈ n := fun y =>
    ((hΦ.preimage_upright _ (hlineX y)).2 ⟨1, by simp⟩).1
  refine ⟨D, ⟨⟨hDp, ?_⟩, hDA⟩, hDγ, ⟨hnpre, fun hpre => ?_, fun x hx => ?_⟩, ?_,
    Λ, Φ, hΦ, fun x hx => ?_⟩
  · obtain ⟨c, hc1, hc2⟩ := hn'.1.1.isSimpleClosedCurve_preimage
    refine not_isContractibleCurve_of_cut hcharts hbound hLD hTc hT'c ⟨c, hc1.continuous⟩ e
      (fun u => ?_) (fun h => hn'.1.2 ⟨⟨c, hc1.continuous⟩, hc1, hc2, h⟩)
      (fun u => Or.inl (he ▸ ⟨u, rfl⟩)) hess
    have hcu : (c u : M) ∈ n' := hc2.le (mem_range_self u)
    obtain ⟨z, hz, e1⟩ := hΦ.image_eq.ge ⟨(c u).2, hn'γ.notMem_of_mem_left hcu⟩
    obtain ⟨k, hk⟩ := (hΦ.preimage_level z hz).1 (e1.symm ▸ ⟨hcu, (c u).2⟩)
    exact ⟨z, mem_bandOuter_of_level k hk, e1⟩
  · rw [hLD] at hpre
    rcases hsub _ le_rfl hpre with h | h
    · exact hdisj.notMem_of_mem_left (h (Or.inr hT'ne)) hT'ne
    · exact hdisj.notMem_of_mem_left hTne (h (Or.inl hTne))
  · rw [hLD] at hx ⊢
    have hin := mem_connectedComponentIn hx
    rcases hx with hx' | hx'
    · have : connectedComponentIn (T ∪ T') x = T := subset_antisymm
        ((hsub _ (connectedComponentIn_subset _ _)
          isPreconnected_connectedComponentIn).resolve_right
          fun h => hdisj.notMem_of_mem_left hx' (h hin))
        (hTc.subset_connectedComponentIn hx' subset_union_left)
      rw [this]
      exact ⟨⟨_, hTne, hmemn 1⟩, hTm⟩
    · have : connectedComponentIn (T ∪ T') x = T' := subset_antisymm
        ((hsub _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn).resolve_left
          fun h => hdisj.notMem_of_mem_left (h hin) hx')
        (hT'c.subset_connectedComponentIn hx' subset_union_right)
      rw [this]
      exact ⟨⟨_, hT'ne, hmemn _⟩, hTp⟩
  · have key : n ∩ D ∩ L = {Φ (1, 1 / 4), Φ (1, 3 / 4)} := by
      ext x
      constructor
      · rintro ⟨⟨hxn, hxD⟩, hxL⟩
        obtain ⟨z, hz, rfl⟩ := hDd'.le ⟨hxD, hxL⟩
        have hz' : bandGauge z = 1 := hz
        obtain ⟨k, hk⟩ :=
          (hΦ.preimage_upright z (notMem_holes_of_bandGauge_eq h10 hz')).1 ⟨hxn, hxL⟩
        have hb := abs_le.1 (abs_le_of_bandGauge_le hz'.le).1
        have l1 : ((0 : ℤ) : ℝ) < ((k : ℤ) : ℝ) := by push_cast; linarith [hb.1]
        have l2 : ((k : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith [hb.2]
        rw [Int.cast_lt] at l1 l2
        obtain rfl : k = 1 := by omega
        simp [bandGauge, hk] at hz'
        rcases hz' with h | h
        · exact Or.inr (congrArg Φ (Prod.ext (by simpa using hk) (by simp; linarith)))
        · exact Or.inl (congrArg Φ (Prod.ext (by simpa using hk) (by simp; linarith)))
      · have hp : ∀ y : ℝ, (y = 1 / 4 ∨ y = 3 / 4) → Φ (1, y) ∈ n ∩ D ∩ L := fun y hy => by
          have hr : bandGauge ((1 : ℝ), y) = 1 := by
            rcases hy with rfl | rfl <;> simp [bandGauge] <;> norm_num
          exact ⟨⟨hmemn y, (hDd'.ge (mem_image_of_mem _ hr)).1⟩, (hcF (hlineX y)).1⟩
        rintro (rfl | rfl)
        exacts [hp _ (Or.inl rfl), hp _ (Or.inr rfl)]
    rw [key]
    refine ncard_pair fun h => ?_
    obtain ⟨v, -, e1⟩ := (hΦ.apply_eq_iff _ _ (hlineX _) (hlineX _)).1 h
    have e2 := congrArg Prod.snd e1
    simp at e2
    have l2 : ((2 * v.2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := (Int.cast_inj (α := ℝ)).1 l2
    omega
  · rw [hLD]
    have hxT' : x ∈ T' := Or.inl hx
    exact (hsub _ (connectedComponentIn_subset _ _)
      isPreconnected_connectedComponentIn).resolve_left fun h =>
        hdisj.notMem_of_mem_left (h (mem_connectedComponentIn (Or.inr hxT'))) hxT'

/-- **The disc round two adjacent holes, below a regular level.** For the side above apply it to
the negated function. -/
theorem exists_band_disc_level [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {h : M → ℝ} {t : ℝ}
    {g : GridData} {Ψ : ℝ × ℝ → M} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hLt : L = h ⁻¹' {t})
    (hcharts : Port.HasPlaneCharts ↥L)
    (hbound : ∀ C : Set ↥L, Surface.IsContractibleCurve C → Surface.BoundsDisk C)
    (hγL : γ ⊆ L) (e : C(Circle, ↥L)) (he : range (Subtype.val ∘ e) = γ)
    (hess : ¬e.Nullhomotopic) (hn : IsProperDiscRel L n) (hnpre : IsPreconnected (L \ n))
    (hn' : IsSideDisc L (h ⁻¹' Iic t) n') (hnγ : Disjoint n γ) (hn'γ : Disjoint n' γ)
    (hΨ : GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) g Ψ) (hs : g.IsSideBySide) :
    ∃ D, IsSideDisc L (h ⁻¹' Iic t) D ∧ Disjoint D γ ∧ IsVerticalPair L n D ∧
      (n ∩ D ∩ L).ncard = 2 ∧ ∃ Λ Φ, GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) (bandData Λ) Φ ∧
        ∀ x ∈ γ, connectedComponentIn (L \ D) x ⊆ γ ∪ Φ '' bandInner Λ := by
  subst hLt
  refine exists_band_disc (isClosed_singleton.preimage hh.continuous).isCompact hcharts hbound
    (preimage_mono fun x hx => le_of_eq hx) (fun f hf hfL hnull => ?_) hγL e he hess hn hnpre hn'
    hnγ hn'γ hΨ hs
  exact exists_isProperDiscRel_of_nullhomotopic hh hreg f hf hfL hnull

end Manifold3.SeifertIsotopy

end
