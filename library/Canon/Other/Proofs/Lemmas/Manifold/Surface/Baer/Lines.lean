import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Walls
import Mathlib.Topology.Covering.AddCircle

/-!
# The lines over the circles of a necklace

A lift of a circle of a necklace to a simply connected covering is a line. It meets the walls of
the two neighbours alternately, half turn by half turn, each wall once and changing its side, so
it is embedded and fills its wall. With five circles or more a lift of the circle which is
moved by the same deck transformation is the same line.

## Main results

* `Canon.Necklace.eq_of_line_mem`: a line meets a wall of a neighbour once.
* `Canon.Necklace.range_line`: a line fills its wall.
* `Canon.Necklace.range_eq_of_mem_core`: lifts with the same deck transformation are one line.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n} [T2Space F] {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → F} {hp : IsCoveringMap p}
  {L : ℝ → E} {j : ZMod n} (hLp : ∀ s, p (L s) = N.band j (s, 0))

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [T2Space F] [TopologicalSpace E] in
include hLp in
/-- At the turns `0` and `1/2`, up to whole turns, a line is over the neighbours. -/
theorem line_proj_mem_nbr (c : Bool) (k : ℤ) :
    p (L ((bif c then 1 / 2 else 0) + k)) ∈ N.core (bif c then j + 1 else j - 1) := by
  rw [hLp, (N.isAnnularBand j).apply_add_int]
  cases c
  · exact ⟨1 / 2, (N.band_zero j).symm⟩
  · exact ⟨0, (N.band_half j).symm⟩

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [T2Space F] [TopologicalSpace E] in
include hLp in
/-- A line is over its circle. -/
theorem line_mem_core (s : ℝ) : L s ∈ p ⁻¹' N.core j := ⟨s, (hLp s).symm⟩

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
include hLp in
/-- A line meets walls of other circles at half turns only, those of the neighbours. -/
theorem index_of_line_mem {D : (N.family hp).Wall} (hD : D.1.1 ≠ j) {u : ℝ} (h : L u ∈ D.1.2) :
    ∃ c, D.1.1 = (bif c then j + 1 else j - 1) ∧
      ∃ k : ℤ, u = (bif c then 1 / 2 else 0) + k := by
  have h' : N.band j (u, 0) ∈ N.core D.1.1 := hLp u ▸ D.proj_mem h
  rcases N.mem_band_iff.1 h' with ⟨-, e⟩ | ⟨⟨k, hk⟩, e⟩ | ⟨⟨k, hk⟩, e⟩
  · exact absurd e hD
  · exact ⟨false, e, k, by simp [hk]⟩
  · exact ⟨true, e, k, hk⟩

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
include hLp in
/-- A line lies in one wall of its circle. -/
theorem line_mem_of_mem (hL : Continuous L) {D : (N.family hp).Wall} (hD : D.1.1 = j) {u : ℝ}
    (h : L u ∈ D.1.2) (s : ℝ) : L s ∈ D.1.2 := by
  rw [D.eq_connectedComponentIn h]
  refine (isPreconnected_range hL).subset_connectedComponentIn ⟨u, rfl⟩ ?_ ⟨s, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact ⟨v, (congrArg (fun i => N.band i (v, 0)) hD).trans (hLp v).symm⟩

variable (hL : Continuous L)
include hLp hL

/-- A line changes the side of each wall it meets of another circle. -/
theorem exists_flip_line {D : (N.family hp).Wall} (hD : D.1.1 ≠ j) {u : ℝ} (h : L u ∈ D.1.2) :
    ∃ c, (∀ᶠ s in 𝓝[<] u, (N.family hp).configuration.side D (L s) = c) ∧
      ∀ᶠ s in 𝓝[>] u, (N.family hp).configuration.side D (L s) = !c := by
  obtain ⟨c, hc, k, rfl⟩ := index_of_line_mem hLp hD h
  have hpl : N.plane D.1.1 = !N.plane j := by
    cases c <;> simp [hc, N.plane_add_one, N.plane_sub_one]
  have hs : ∀ᶠ s in 𝓝 ((bif c then 1 / 2 else 0) + (k : ℝ)),
      (N.family hp).configuration.side D (L s) = decide (0 < Real.sin (2 * π * (s - k))) := by
    filter_upwards [hL.continuousAt.eventually (eventually_side_wall h)] with s hs
    rw [hs, hLp, hpl]
    refine decide_eq_decide.2 ?_
    rw [← sign_eq_one_iff, N.sign_height_not, sign_eq_one_iff,
      show 2 * π * (s - (k : ℝ)) = 2 * π * s - k * (2 * π) by ring, Real.sin_sub_int_mul_two_pi]
  refine ⟨c, ?_, ?_⟩
  · filter_upwards [hs.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsLT (sub_lt_self _ one_half_pos)] with s hs ⟨h1, h2⟩
    rw [hs]
    cases c
    · simp only [cond_false] at h1 h2
      exact decide_eq_false (not_lt.2 (Real.sin_neg_of_neg_of_neg_pi_lt
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).le)
    · simp only [cond_true] at h1 h2
      exact decide_eq_true (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]))
  · filter_upwards [hs.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT (lt_add_of_pos_right _ one_half_pos)] with s hs ⟨h1, h2⟩
    rw [hs]
    cases c
    · simp only [cond_false] at h1 h2
      exact decide_eq_true (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]))
    · simp only [cond_true] at h1 h2
      refine decide_eq_false (not_lt.2 ?_)
      rw [← Real.sin_sub_two_pi]
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])).le

/-- A line meets a wall of another circle once. -/
theorem eq_of_line_mem {D : (N.family hp).Wall} (hD : D.1.1 ≠ j) {u u' : ℝ} (h : L u ∈ D.1.2)
    (h' : L u' ∈ D.1.2) : u = u' := by
  suffices key : ∀ m : ℕ, 0 < m → ∀ D : (N.family hp).Wall, D.1.1 ≠ j → ∀ u, L u ∈ D.1.2 →
      L (u + m) ∉ D.1.2 by
    obtain ⟨c, hc, k, hk⟩ := index_of_line_mem hLp hD h
    obtain ⟨c', hc', k', hk'⟩ := index_of_line_mem hLp hD h'
    have hcc : c = c' := by
      have := N.sub_one_ne_add_one j
      cases c <;> cases c' <;> simp_all
    subst hcc
    rcases lt_trichotomy k k' with hlt | rfl | hlt
    · obtain ⟨m, rfl⟩ := Int.le.dest hlt.le
      exact absurd (by rwa [hk, add_assoc, show (k : ℝ) + m = ((k + m : ℤ) : ℝ) by push_cast; rfl,
        ← hk']) (key m (by omega) D hD u h)
    · exact hk.trans hk'.symm
    · obtain ⟨m, rfl⟩ := Int.le.dest hlt.le
      exact absurd (by rwa [hk', add_assoc,
        show (k' : ℝ) + m = ((k' + m : ℤ) : ℝ) by push_cast; rfl,
        ← hk]) (key m (by omega) D hD u' h')
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm D hD u h h'
    obtain ⟨c, hc, k, hk⟩ := index_of_line_mem hLp hD h
    obtain ⟨k', hk''⟩ : ∃ k' : ℤ, u + 1 / 2 = (bif !c then 1 / 2 else 0) + (k' : ℝ) := by
      cases c
      · exact ⟨k, by simp [hk]; ring⟩
      · exact ⟨k + 1, by simp [hk]; ring⟩
    obtain ⟨V, hVi, hV⟩ := TwoSidedFamily.exists_wall (F := N.family hp)
      (y := L (u + 1 / 2)) (i := bif !c then j + 1 else j - 1)
      (by rw [hk'']; exact line_proj_mem_nbr hLp (!c) k')
    have hVj : V.1.1 ≠ j := hVi ▸ N.nbr_ne j (!c)
    have hdis : ¬(D.1.2 ∩ V.1.2).Nonempty := fun ⟨x, hxD, hxV⟩ => by
      have h1 : p x ∈ N.core D.1.1 := D.proj_mem hxD
      have h2 : p x ∈ N.core V.1.1 := V.proj_mem hxV
      rw [hc] at h1
      rw [hVi] at h2
      cases c
      · exact disjoint_left.1 (N.disjoint_nbr j) h1 h2
      · exact disjoint_left.1 (N.disjoint_nbr j) h2 h1
    have hVD : V ≠ D := fun e => hdis ⟨L u, h, e ▸ h⟩
    have honly : ∀ s ∈ Icc u (u + m), L s ∈ V.1.2 → s = u + 1 / 2 := by
      intro s hs hsV
      obtain ⟨c', hc', l, rfl⟩ := index_of_line_mem hLp hVj hsV
      have hcc : c' = !c := by
        have := N.sub_one_ne_add_one j
        rw [hVi] at hc'
        cases c <;> cases c' <;> simp_all
      subst hcc
      rw [hk''] at hV ⊢
      have hk1 : u = (bif !c then 1 / 2 else 0) + (k' : ℝ) - 1 / 2 := by linarith
      have e1 : k' - 1 < l := by
        have : (k' : ℝ) - 1 < l := by linarith [hs.1]
        exact_mod_cast this
      have e2 : l < k' + m := by
        have : (l : ℝ) < k' + m := by linarith [hs.2]
        exact_mod_cast this
      obtain ⟨d, rfl⟩ := Int.le.dest (show k' ≤ l by omega)
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exfalso
        refine ih d (by omega) hd V hVj _ hV ?_
        rwa [add_assoc, show (k' : ℝ) + (d : ℝ) = ((k' + d : ℤ) : ℝ) by push_cast; rfl]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    obtain ⟨b, hl, hr⟩ := exists_flip_line hLp hL hVj hV
    exact TwoSidedFamily.side_ne_of_flip hL (by linarith) (by linarith) honly hl hr
      ((N.family hp).configuration.side_eq (fun hM => hdis (inter_comm _ _ ▸ hM.2)) hVD h h')

/-- A line which meets a wall of another circle has its sides differ before and after. -/
theorem side_line_ne {D : (N.family hp).Wall} (hD : D.1.1 ≠ j) {a t c : ℝ} (h : L t ∈ D.1.2)
    (hat : a < t) (htc : t < c) :
    (N.family hp).configuration.side D (L a) ≠ (N.family hp).configuration.side D (L c) :=
  let ⟨_, hl, hr⟩ := exists_flip_line hLp hL hD h
  TwoSidedFamily.side_ne_of_flip hL hat htc (fun _ _ hs => eq_of_line_mem hLp hL hD hs h) hl hr

variable (hp) in
include hp in
/-- A line is injective. -/
theorem injective_line : Injective L := by
  intro u u' e
  have h := congrArg p e
  rw [hLp, hLp] at h
  obtain ⟨-, k, hk⟩ := (N.isAnnularBand j).injective_mod _ _ h
  simp only at hk
  have hper : L = fun s => L (s + k) :=
    hp.eq_of_comp_eq hL (hL.comp (continuous_id.add continuous_const))
      (funext fun s => by simp [hLp, (N.isAnnularBand j).apply_add_int]) u
      (by simp [← hk, e])
  obtain ⟨D, hD, h0⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := L 0) (i := j - 1)
    (show p (L 0) ∈ N.core (j - 1) by simpa using line_proj_mem_nbr hLp false 0)
  have := eq_of_line_mem hLp hL (hD ▸ N.nbr_ne j false) h0 (u' := k) (by
    rw [show L (k : ℝ) = L 0 by simpa using (congrFun hper 0).symm]
    exact h0)
  rw [hk, ← this, add_zero]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
variable (hp) in
include hp in
/-- Read over its circle a line is a local homeomorphism. -/
theorem isLocalHomeomorph_line :
    IsLocalHomeomorph (codRestrict L (p ⁻¹' N.core j) (line_mem_core hLp)) := by
  obtain ⟨e, he⟩ := N.exists_homeomorph_core j
  have hq : IsCoveringMap ((N.core j).restrictPreimage p) :=
    ((isCoveringMap_iff_isCoveringMapOn_univ.1 hp).mono (subset_univ _)
      ).isCoveringMap_restrictPreimage
  refine IsLocalHomeomorph.of_comp (g := (N.core j).restrictPreimage p) ?_ hq.isLocalHomeomorph
    (hL.codRestrict _)
  rw [show (N.core j).restrictPreimage p ∘ codRestrict L (p ⁻¹' N.core j) (line_mem_core hLp) =
    e ∘ fun s : ℝ => (s : AddCircle (1 : ℝ)) from
      funext fun s => Subtype.ext ((hLp s).trans (he s).symm)]
  exact e.isLocalHomeomorph.comp (AddCircle.isCoveringMap_coe 1).isLocalHomeomorph

/-- A line is embedded and fills its wall. -/
theorem range_line {D : (N.family hp).Wall} (hD : D.1.1 = j) {u : ℝ} (h : L u ∈ D.1.2) :
    IsEmbedding L ∧ range L = D.1.2 := by
  set ℓ := codRestrict L (p ⁻¹' N.core j) (line_mem_core hLp) with hℓ
  have hℓo := (isLocalHomeomorph_line hp hLp hL).isOpenEmbedding_of_injective
    ((injective_line hp hLp hL).codRestrict (line_mem_core hLp))
  refine ⟨IsEmbedding.subtypeVal.comp hℓo.isEmbedding, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact line_mem_of_mem hLp hL hD h s
  have hclosed : IsClosed (range ℓ) := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    obtain ⟨s₀, hs₀⟩ := y.2
    obtain ⟨M, ⟨hM0, hM⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      ⟨fun s : ℝ => N.band j (s, 0), (N.isAnnularBand j).contMDiff.continuous.comp (by fun_prop)⟩
      s₀ y.1 hs₀.symm
    refine mem_of_superset ((isLocalHomeomorph_line hp (congrFun hM)
      M.continuous).isOpenMap.isOpen_range.mem_nhds ⟨s₀, Subtype.ext hM0⟩) ?_
    rintro _ ⟨v, rfl⟩ ⟨v', hv'⟩
    have hv : L v' = M v := congrArg Subtype.val hv'
    obtain ⟨-, k, hk⟩ := (N.isAnnularBand j).injective_mod _ _
      ((hLp v').symm.trans ((congrArg p hv).trans (congrFun hM v)))
    simp only at hk
    have := hp.eq_of_comp_eq (g₁ := L) (g₂ := fun s => M (s + k))
      hL (M.continuous.comp (continuous_id.add continuous_const))
      (funext fun s => (hLp _).trans
        (((N.isAnnularBand j).apply_add_int _ _ _).symm.trans (congrFun hM _).symm))
      v' (by simp [← hk, hv])
    exact hy ⟨s₀ - k, Subtype.ext ((congrFun this _).trans (by simp [hM0]))⟩
  have hu : L u ∈ p ⁻¹' N.core j := ⟨u, (hLp u).symm⟩
  rw [D.eq_connectedComponentIn h, hD, show (N.family hp).proj ⁻¹' (N.family hp).set j =
    p ⁻¹' N.core j from rfl, connectedComponentIn_eq_image hu]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨s, hs⟩ := IsClopen.connectedComponent_subset ⟨hclosed, hℓo.isOpen_range⟩ ⟨u, rfl⟩ hz
  exact ⟨s, congrArg Subtype.val hs⟩

/-- A path which a deck transformation moves by one period as it moves a line meets every wall of
another circle which the line meets. -/
theorem exists_mem_of_line_mem [NeZero n] (g : deckTransformations p)
    (hLg : ∀ s, L (s + 1) = g • L s) {γ : ℝ → E} (hγ : Continuous γ)
    (hγg : ∀ s, γ (s + 1) = g • γ s) {V : (N.family hp).Wall} (hV : V.1.1 ≠ j) {u : ℝ}
    (hu : L u ∈ V.1.2) : ∃ s, γ s ∈ V.1.2 := by
  obtain ⟨M, hM⟩ := TwoSidedFamily.exists_bound_side_eq (F := N.family hp) g V hu
    (fun m hm hmem => hm <| by
      erw [← deckTransformations_apply_add_int g hLg] at hmem
      simpa using eq_of_line_mem hLp hL hV hmem hu) hLg hγg
  obtain ⟨K, hK, hKu⟩ : ∃ K : ℕ, M ≤ K ∧ |u| < K :=
    ⟨max M (⌊|u|⌋₊ + 1), le_max_left _ _, lt_of_lt_of_le
      (by exact_mod_cast Nat.lt_floor_add_one |u|) (Nat.cast_le.2 (le_max_right _ _))⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hKu
  have hne := side_line_ne hLp hL hV hu (a := (((-(K : ℤ)) : ℤ) : ℝ)) (c := ((K : ℤ) : ℝ))
    (by push_cast; linarith) (by push_cast; linarith)
  rw [hM _ (by omega), hM _ (by omega)] at hne
  obtain ⟨s, -, hs⟩ := TwoSidedFamily.exists_mem_of_side_ne hγ (by push_cast; linarith) hne
  exact ⟨s, hs⟩

omit hL hLp

/-- With five circles or more the lifts of a circle which one deck transformation moves alike are
one line. -/
theorem range_eq_of_mem_core (hn : 5 ≤ n) (hp : IsCoveringMap p) {i : ZMod n} {C a : ℝ → E}
    {d : E → E} (hC : Continuous C) (hCp : ∀ s, p (C s) = N.band i (s, 0)) (hd : Continuous d)
    (hpd : ∀ e, p (d e) = p e) (hCd : ∀ s, C (s + 1) = d (C s)) (ha : Continuous a)
    (hap : ∀ s, p (a s) ∈ N.core i) (had : ∀ s, a (s + 1) = d (a s)) : range a = range C := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨g, hg⟩ := exists_smul_eq_deck hp (C 0) hd hpd
  simp only [← hg] at hCd had
  let K := (N.family hp).configuration
  obtain ⟨V₁, hV₁, hC₁⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := C (1 / 2))
    (i := i + 1)
    (show p (C (1 / 2)) ∈ N.core (i + 1) by simpa using line_proj_mem_nbr hCp true 0)
  obtain ⟨V₀, hV₀, hC₀⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := C 0)
    (i := i - 1) (show p (C 0) ∈ N.core (i - 1) by simpa using line_proj_mem_nbr hCp false 0)
  obtain ⟨u₁, hu₁⟩ := exists_mem_of_line_mem hCp hC g hCd ha had (hV₁ ▸ N.nbr_ne i true) hC₁
  obtain ⟨u₀, hu₀⟩ := exists_mem_of_line_mem hCp hC g hCd ha had (hV₀ ▸ N.nbr_ne i false) hC₀
  have hmid : a u₁ ∈ range C := by
    obtain ⟨L, ⟨hL0, hLp⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      ⟨fun s : ℝ => N.band (i + 1) (s, 0),
        (N.isAnnularBand _).contMDiff.continuous.comp (by fun_prop)⟩ 0 (C (1 / 2))
      (by rw [hCp, N.band_half]; rfl)
    have hLp' : ∀ s, p (L s) = N.band (i + 1) (s, 0) := congrFun hLp
    have hr := (range_line hLp' L.continuous hV₁ (hL0.symm ▸ hC₁)).2
    obtain ⟨w, hw⟩ := hr.symm ▸ hu₁
    obtain ⟨D, hD, hwD⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := L w) (i := i)
      (show p (L w) ∈ N.core i from hw ▸ hap u₁)
    obtain ⟨c, hc, k, rfl⟩ := index_of_line_mem hLp'
      (by rw [hD]; simpa using (add_natCast_ne (k := 1) one_pos (by omega) i).symm) hwD
    cases c with
    | true =>
      have h2 : i + 1 + 1 = i := hc.symm.trans hD
      exact absurd (by push_cast; linear_combination h2)
        (add_natCast_ne (k := 2) two_pos (by omega) i)
    | false =>
      simp only [cond_false, zero_add] at hw hwD
      rcases eq_or_ne k 0 with rfl | hk
      · exact ⟨1 / 2, by rw [← hw, Int.cast_zero, hL0]⟩
      exfalso
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (0 < k ∧ m = 0) ∨ (k < 0 ∧ m = -1) := by
        rcases lt_or_gt_of_ne hk with h | h
        · exact ⟨-1, .inr ⟨h, rfl⟩⟩
        · exact ⟨0, .inl ⟨h, rfl⟩⟩
      obtain ⟨W, hW, hLW⟩ := TwoSidedFamily.exists_wall (F := N.family hp)
        (y := L (1 / 2 + m)) (i := i + 1 + 1) (line_proj_mem_nbr hLp' true m)
      have hWj : W.1.1 ≠ i + 1 := hW ▸ N.nbr_ne (i + 1) true
      have hne : K.side W (L 0) ≠ K.side W (L k) := by
        rcases hm with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · have : (1 : ℝ) ≤ k := by exact_mod_cast h
          exact side_line_ne hLp' L.continuous hWj hLW (by norm_num) (by push_cast; linarith)
        · have : (k : ℝ) ≤ -1 := by
            have : k ≤ -1 := by omega
            exact_mod_cast this
          exact (side_line_ne hLp' L.continuous hWj hLW (by push_cast; linarith)
            (by norm_num)).symm
      have hd₀ : Disjoint (N.core W.1.1) (N.core i) := by
        rw [hW]
        exact N.disjoint_of_plane_eq _ _
          (by simpa [add_assoc, one_add_one_eq_two] using
            add_natCast_ne (k := 2) two_pos (by omega) i)
          (by rw [N.plane_add_one, N.plane_add_one, Bool.not_not])
      have hd₁ : Disjoint (N.core W.1.1) (N.core V₀.1.1) := by
        rw [hW, hV₀]
        refine N.disjoint_of_ne _ _
          (fun e => add_natCast_ne (k := 3) (by omega) (by omega) (i - 1)
            (by push_cast; linear_combination e))
          (fun e => add_natCast_ne (k := 4) (by omega) (by omega) (i - 1)
            (by push_cast; linear_combination -e))
          fun e => add_natCast_ne (k := 2) two_pos (by omega) i
            (by push_cast; linear_combination e)
      have hav : ∀ {γ : ℝ → E}, Continuous γ → (∀ s, p (γ s) ∈ N.core i) → ∀ s s',
          K.side W (γ s) = K.side W (γ s') := fun hγ hγp s s' =>
        TwoSidedFamily.side_eq_of_isPreconnected hγ isPreconnected_univ
          (fun v _ hv => disjoint_left.1 hd₀ (W.proj_mem hv) (hγp v)) trivial trivial
      have hV : K.side W (C 0) = K.side W (a u₀) :=
        K.side_eq (fun ⟨_, x, hx, hx'⟩ => disjoint_left.1 hd₁ (W.proj_mem hx) (V₀.proj_mem hx'))
          (fun e => disjoint_left.1 hd₁ (W.proj_mem hLW) (e ▸ W.proj_mem hLW)) hC₀ hu₀
      refine hne ?_
      rw [hL0, hw, hav ha hap u₁ u₀, ← hV, hav hC (fun s => ⟨s, (hCp s).symm⟩) 0 (1 / 2)]
  obtain ⟨v₁, hv₁⟩ := hmid
  obtain ⟨D, hD, hCD⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := C v₁) (i := i)
    ⟨v₁, (hCp v₁).symm⟩
  obtain ⟨hemb, hr⟩ := range_line hCp hC hD hCD
  have hsub : range a ⊆ range C := by
    rw [hr, D.eq_connectedComponentIn hCD, hD, hv₁]
    exact (isPreconnected_range ha).subset_connectedComponentIn ⟨u₁, rfl⟩
      (by rintro _ ⟨s, rfl⟩; exact hap s)
  refine subset_antisymm hsub ?_
  let f : ℝ → ℝ := fun s => hemb.toHomeomorph.symm ⟨a s, hsub ⟨s, rfl⟩⟩
  have hf : Continuous f := hemb.toHomeomorph.symm.continuous.comp (ha.subtype_mk _)
  have hCf : ∀ s, C (f s) = a s := fun s =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨a s, hsub ⟨s, rfl⟩⟩)
  have hfj : ∀ m : ℤ, f m = f 0 + m := fun m => hemb.injective <| by
    rw [hCf, deckTransformations_apply_add_int g hCd, hCf,
      ← deckTransformations_apply_add_int g had, zero_add]
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hs⟩ := intermediate_value_univ ((⌊t - f 0⌋ : ℤ) : ℝ) ((⌈t - f 0⌉ : ℤ) : ℝ) hf
    (show t ∈ Icc _ _ from ⟨by rw [hfj]; linarith [Int.floor_le (t - f 0)],
      by rw [hfj]; linarith [Int.le_ceil (t - f 0)]⟩)
  exact ⟨s, by rw [← hCf, hs]⟩

end Canon.Necklace

end
