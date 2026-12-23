import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.ArcHeights
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.FreeSlide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.ChartExists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.FingerBox
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.FingerChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.FingerNoReturn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Good
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.RayEdge
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# Slides at all crossed cores

At a least frame no arc of the sheet on the discs joins two heights of a core, so at each crossed
core some square has at the top level an arc that reaches the edge, and gives a slide chart; a
square with a witness below the top arc is taken if there is one. The squares of different cores
are different discs, and meet only their own finger boxes, so the slide charts can be chosen in
disjoint open sets.

## Main results

* `Canon.Sutured.Frame.IsLeast.exists_slides`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

namespace Frame.IsFingerChart

variable {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- If no arc of the sheet joins two heights of the core, none joins two levels. -/
theorem level_eq_of_mem_arc (he : F.IsFingerChart φ i M Lv e)
    (hret : ∀ {x y : N}, x ∈ discSet P F.core F.disc → φ x = 1 → F.core i x = 0 →
      y ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x →
      F.core i y = 0 → P.height y = P.height x) :
    ∀ v ∈ M, ∀ u ∈ M, ∀ x ∈ Lv, ∀ T ∈ Lv,
      e (u, x) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)) → x = T := by
  intro v hv u hu x hx T hT hy
  have hbox : ∀ {w : ℂ} {l : ℝ}, w ∈ M → l ∈ Lv →
      (w, l) ∈ fingerBox ∧ 0 ≤ l ∧ F.core i (e (w, l)) = 0 := fun {w l} hw hl => by
    obtain ⟨h0, h2⟩ := he.levels hl
    have h4 : (w, l) ∈ fingerBox :=
      ⟨by simp [he.norm_ray w hw], abs_le.2 ⟨by linarith, by linarith⟩⟩
    exact ⟨h4, h0.le, (he.core_iff _ h4 h0.le).2.2 (he.norm_ray w hw)⟩
  obtain ⟨hbu, -, hku⟩ := hbox hu hx
  obtain ⟨hbv, hv0, hkv⟩ := hbox hv hT
  refine he.height_inj _ hbu _ hbv (he.norm_ray u hu).le (he.norm_ray v hv).le hx hT
    (hret ?_ ((he.sheet_iff _ hbv hv0).2 hT) hkv hy hku)
  refine (he.disc_iff _ hbv hv0).2 ⟨(he.norm_ray v hv).ge, ?_⟩
  simpa [he.norm_ray v hv] using hv

/-- The top level of a crossed finger, and a ray on which the top arc reaches the edge, with a
given property if such a ray has it. -/
private theorem exists_base [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
    [SimplyConnectedSpace N] (he : F.IsFingerChart φ i M Lv e) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (hlev : ∀ v ∈ M, ∀ u ∈ M, ∀ x ∈ Lv, ∀ T ∈ Lv,
      e (u, x) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)) → x = T)
    (hsec : ∃ y, 0 ≤ P.height y ∧ 0 ≤ F.core i y ∧ φ y = 1) (W : ℂ → ℝ → Prop) :
    ∃ (T : ℝ) (v : ℂ), T ∈ Lv ∧ (∀ x ∈ Lv, x ≤ T) ∧ v ∈ M ∧
      (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T)) ∩
        P.edge).Nonempty ∧
      ∀ u ∈ M, (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
        (e ((2 : ℂ) * u, T)) ∩ P.edge).Nonempty → W u T → W v T := by
  classical
  obtain ⟨y, h0, hj, h1⟩ := hsec
  obtain ⟨p, hp, rfl⟩ := he.sections_subset y h0 hj h1
  have hp0 : 0 ≤ p.2 := h0.lt_or_eq.elim
    (fun h => ((he.isLevelChart.pos_iff p (he.box_subset hp)).1 h).le)
    fun h => ((he.isLevelChart.eq_zero_iff p (he.box_subset hp)).1 h.symm).ge
  have hne : Lv.Nonempty := ⟨p.2, (he.sheet_iff p hp hp0).1 h1⟩
  have hT := Lv.max'_mem hne
  obtain ⟨v, hv, hedge⟩ := Frame.exists_ray_reaching_edge hφ hm hinc htr he hT
    fun v hv u hu x hx => hlev v hv u hu x hx _ hT
  by_cases hw : ∃ w ∈ M, (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (e ((2 : ℂ) * w, Lv.max' hne)) ∩ P.edge).Nonempty ∧ W w (Lv.max' hne)
  · obtain ⟨w, hw, hwe, hwW⟩ := hw
    exact ⟨_, w, hT, fun x hx => Lv.le_max' x hx, hw, hwe, fun _ _ _ _ => hwW⟩
  · exact ⟨_, v, hT, fun x hx => Lv.le_max' x hx, hv, hedge,
      fun u hu hue huW => (hw ⟨u, hu, hue, huW⟩).elim⟩

end Frame.IsFingerChart

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] {F : Frame O P} {φ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The discs on chosen rays and the finger boxes of different cores lie at disjoint places. -/
private theorem Frame.exists_apart {ι : Type} [Finite ι] {j : ι → Fin F.card} (hj : Injective j)
    {M : Fin F.card → Finset ℂ} {Lv : Fin F.card → Finset ℝ}
    {e : Fin F.card → OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : ∀ i, F.IsFingerChart φ i (M i) (Lv i) (e i))
    (hd : Pairwise fun i k => Disjoint (e i '' fingerBox) (e k '' fingerBox))
    {v : ι → ℂ} (hv : ∀ b, v b ∈ M (j b)) {T : ι → ℝ} (hT : ∀ b, T b ∈ Lv (j b)) :
    ∃ U : ι → Set N, (∀ b, IsOpen (U b) ∧ e (j b) '' fingerBox ∪ connectedComponentIn
      (discSet P F.core F.disc) (e (j b) ((2 : ℂ) * v b, T b)) ⊆ U b) ∧
      Pairwise fun b c => Disjoint (U b) (U c) := by
  set z := fun b => e (j b) ((2 : ℂ) * v b, T b)
  set D := fun b => connectedComponentIn (discSet P F.core F.disc) (z b)
  have hbox : ∀ b : ι, ((2 : ℂ) * v b, T b) ∈ fingerBox := fun b => by
    obtain ⟨h1, h2⟩ := (he (j b)).levels (hT b)
    exact ⟨by simp [(he (j b)).norm_ray _ (hv b)]; norm_num, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hz : ∀ b : ι, z b ∈ discSet P F.core F.disc := fun b => by
    refine ((he (j b)).disc_iff _ (hbox b) ((he (j b)).levels (hT b)).1.le).2 ⟨?_, ?_⟩
    · simp [(he (j b)).norm_ray _ (hv b)]
    · simp [(he (j b)).norm_ray _ (hv b), hv b]
  have hD : ∀ b, D b ∈ F.discs := fun b => ⟨_, hz b, rfl⟩
  have hcore : ∀ b : ι, ∃ x ∈ D b, F.core (j b) x = 0 := fun b =>
    (he (j b)).exists_core_eq_zero (hbox b) (hz b)
  -- the squares and the finger boxes of different cores are apart
  have hone : ∀ (b : ι) {k}, (∃ x ∈ D b, F.core k x = 0) → j b = k :=
    fun b k ⟨x, hx, hj⟩ =>
    let ⟨y, hy, hb⟩ := hcore b
    F.eq_of_core_eq_zero_of_mem_disc (hD b) hx hj hy hb
  have hbd : ∀ b c : ι, Disjoint (D b) (e (j c) '' fingerBox) ∨ j b = j c := fun b c => by
    refine or_iff_not_imp_right.2 fun hne => disjoint_left.2 ?_
    rintro _ hx ⟨p, hp, rfl⟩
    refine hne (hone b ?_)
    rw [← F.eq_of_mem_discs (hD b) hx]
    exact (he (j c)).exists_core_eq_zero hp (F.subset_discSet (hD b) hx)
  exact exists_pairwise_disjoint_open (K := fun b : ι => e (j b) '' fingerBox ∪ D b)
    (fun b => (isCompact_fingerBox.image_of_continuousOn
      ((e (j b)).continuousOn.mono (he (j b)).box_subset)).union (F.isCompact_of_mem_discs (hD b)))
    fun b c hbc => by
      have hne : j b ≠ j c := fun h => hbc (hj h)
      refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hd hne, ?_⟩,
        disjoint_union_right.2 ⟨(hbd b c).resolve_right hne, disjoint_left.2 fun x hx hx' => ?_⟩⟩
      · exact ((hbd c b).resolve_right hne.symm).symm
      · obtain ⟨y, hy, hc⟩ := hcore c
        refine hne (hone b ⟨y, ?_, hc⟩)
        rw [← F.eq_of_mem_discs (hD b) hx, F.eq_of_mem_discs (hD c) hx']
        exact hy

/-- **Slides at all crossed cores** of a least frame, at disjoint places, none with a
return to its core, with sutures below the arcs at the levels that reach the edge. On the base
square of each the top arc reaches the edge, beyond it lie at least the sutures to be crossed, its
end favours the body only if the new end does, and under it the arcs reach the edge. The base has a
witness if some ray has one, and then its copy has a planar one. A collar leads from the copy back
to its disc. -/
theorem Frame.IsLeast.exists_slides [SimplyConnectedSpace N] (h : F.IsLeast φ)
    (hφ : P.IsSheet φ) (hmE : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) :
    ∃ (S : F.Slides φ) (m₀ : S.Index → ℝ), S.NoReturn ∧ S.HasSuturesBelowLevels ∧
      ∀ b, m₀ b ∈ S.slopes b ∧
      let A₀ := S.topArc b (m₀ b)
      let above := connectedComponentIn (connectedComponentIn (discSet P F.core F.disc)
          (S.chart b ((-2 * m₀ b : ℝ) + 2 * Complex.I, S.top b)) \ A₀)
        (S.chart b ((-2 * m₀ b : ℝ) + 2 * Complex.I, 3 / 4))
      (A₀ ∩ P.edge).Nonempty ∧
      (S.cuts b).card ≤ (S.belowTop b (m₀ b) ∩ P.sutures).ncard ∧
      (∀ r₀ ∈ A₀ ∩ P.edge, (∃ᶠ w in 𝓝 r₀, w ∈ above ∧ 0 < P.sign r₀ * (φ w).im) →
        S.FacesBody b) ∧
      ((∃ m ∈ S.slopes b, (S.topArc b m ∩ P.edge).Nonempty ∧
        S.HasWitness φ (S.belowTop b m ∪ S.topArc b m) (S.topArc b m) b m) →
        S.HasPlanarWitness b) ∧
      (∀ z ∈ S.baseSquare b, φ z = 1 →
        (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty) ∧
      ∃ H, F.IsSquareCollar φ (S.baseSquare b) (S.chart b '' {p | p.1.im = 0 ∧
          p.1.re ∈ Icc 1 (S.reach b) ∧ p.2 = S.arc b p.1.re})
        (S.belowTop b (m₀ b) ∪ A₀) A₀ H := by
  classical
  obtain ⟨M, Lv, e, he, hd⟩ := h.toIsCrossed.exists_fingerCharts hφ
  have htr := h.transverse
  have hlev := fun j => (he j).level_eq_of_mem_arc fun hx hx1 hxi hy hyi =>
    h.height_eq_of_arc hφ hmE hx hx1 hxi hy hyi
  let z (j : Fin F.card) (v : ℂ) (T : ℝ) : N := e j ((2 : ℂ) * v, T)
  let A (j : Fin F.card) (v : ℂ) (T : ℝ) : Set N :=
    connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (z j v T)
  -- a two sided set that starts on the ray just below the top
  let W (j : Fin F.card) (v : ℂ) (T : ℝ) : Prop :=
    ∃ V ⊆ connectedComponentIn (discSet P F.core F.disc) (z j v T), P.IsTwoSided φ (A j v T) V ∧
      ∃ ρ ∈ Icc (1 : ℝ) 4, ∃ y ∈ Ico 0 T,
        (∀ l ∈ Lv j, l < T → l < y) ∧ e j ((ρ : ℂ) * v, y) ∈ V
  -- the top level and the chosen ray of each crossed core
  let ι := {j : Fin F.card // ∃ y, 0 ≤ P.height y ∧ 0 ≤ F.core j y ∧ φ y = 1}
  choose T v hT htop hv hedge hwit using fun b : ι =>
    (he b).exists_base hφ hmE hinc htr (hlev b) b.2 (W b)
  obtain ⟨U, hU, hUd⟩ := Frame.exists_apart Subtype.val_injective he hd hv hT
  choose Λ sh M' Lv' top r C g a L f m₀ hf hfU hm₀ _ hfin hC using fun b : ι =>
    Frame.IsFingerChart.exists_slideChart hφ htr h.transverse_edge h.off_sutures (he b) (hT b)
      (htop b) (hv b) (hedge b) (hU b).1 (subset_union_left.trans (hU b).2)
      (subset_union_right.trans (hU b).2)
  let S : F.Slides φ := ⟨ι, Subtype.val, Λ, sh, M', Lv', C, top, r, g, a, L, f,
    Subtype.val_injective, fun j hj => ⟨⟨j, hj⟩, rfl⟩, hf,
    fun b c hbc => (hUd hbc).mono (hfU b) (hfU c)⟩
  refine ⟨S, m₀, fun b m hm m' hm' x hx x' hx' hmem =>
      (he b).eq_of_slide_rays (hf b) (hlev b) (hfin b) hm hm' hx hx' hmem, ?_,
    fun b => ⟨hm₀ b, (hC b).1, (hC b).2.1, (hC b).2.2.1, ?_⟩⟩
  · -- below the arcs at the levels
    intro b m hm l hl
    obtain ⟨c, m', hc, htop', hLv', hM', -, hray⟩ := hfin b
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (show m ∈ (M b).image m' from hM' ▸ hm)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (show l ∈ (Lv b).image (· / c) from hLv' ▸ hl)
    obtain ⟨hl0, hltop, htop1⟩ := (hf b).top_mem.2 _ hl
    obtain ⟨ρ, hρ, hy⟩ := hray w hw 2 ⟨le_rfl, by norm_num⟩
    obtain ⟨y, hp, hy', -⟩ := hy (k / c) ⟨hl0.le, by linarith⟩
    rw [hy' hltop, mul_div_cancel₀ _ hc.ne'] at hp
    obtain ⟨y₀, hp₀, hy₀, -⟩ := hy 0 ⟨le_rfl, zero_le_one⟩
    rw [hy₀ (hl0.le.trans hltop), mul_zero] at hp₀
    intro A hedge'
    have hA : A = connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (z b w k) := by
      refine (congrArg (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})) ?_).trans
        (connectedComponentIn_fingerRay (he b) hw hk hρ Subset.rfl).symm
      simpa [S] using hp
    obtain ⟨u, hu, hus⟩ := h.rayFoot_sutures_nonempty hφ hmE (he b) hk hw (hA ▸ hedge') hρ
    refine ⟨u, ?_, hus⟩
    rw [show S.chart b ((-2 * m' w : ℝ) + 2 * Complex.I, 0) = e b ((ρ : ℂ) * w, 0) by
      simpa [S] using hp₀, hA]
    exact connectedComponentIn_mono _
      (sdiff_subset_sdiff_left (connectedComponentIn_subset _ _)) hu
  obtain ⟨c, m', hc, htop', hLv', hM', hm₀', hray⟩ := hfin b
  have htopI : top b ∈ Icc (0 : ℝ) 1 :=
    ⟨((hf b).top_mem.2 _ (hf b).top_mem.1).1.le,
      ((hf b).top_mem.2 _ (hf b).top_mem.1).2.2.le.trans (by norm_num)⟩
  -- the top of a ray of the chart is that of the finger
  have hpt : ∀ w ∈ M b, ∀ Z, discSet P F.core F.disc ∩ φ ⁻¹' {1} ⊆ Z →
      connectedComponentIn Z (f b ((-2 * m' w : ℝ) + 2 * Complex.I, top b)) =
        connectedComponentIn Z (z b w (T b)) := by
    intro w hw Z hZ
    obtain ⟨ρ, hρ, hy⟩ := hray w hw 2 ⟨le_rfl, by norm_num⟩
    obtain ⟨y, hp, hy', -⟩ := hy (top b) htopI
    rw [hy' le_rfl, htop', mul_div_cancel₀ _ hc.ne', ← htop'] at hp
    refine (congrArg _ ?_).trans (connectedComponentIn_fingerRay (he b) hw (hT b) hρ hZ).symm
    simpa using hp
  have hD₀ : connectedComponentIn (discSet P F.core F.disc)
      (f b ((-2 * m₀ b : ℝ) + 2 * Complex.I, top b)) =
      connectedComponentIn (discSet P F.core F.disc) (z b (v b) (T b)) :=
    hm₀' ▸ hpt _ (hv b) _ inter_subset_left
  have hD₁ : connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (f b ((-2 * m₀ b : ℝ) + 2 * Complex.I, top b)) = A b (v b) (T b) :=
    hm₀' ▸ hpt _ (hv b) _ Subset.rfl
  obtain ⟨hplane, hplanar⟩ := (hC b).2.2.2.2 (fun x hx hx1 => by
    have hd := connectedComponentIn_subset _ _ hx
    obtain ⟨u, hu, hu'⟩ := h.arcs x hd hx1
    refine ⟨u, isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show x ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} from ⟨hd, hx1⟩))
      (subset_inter ?_ ((connectedComponentIn_subset _ _).trans inter_subset_right)) hu, hu'⟩
    rw [connectedComponentIn_eq hx]
    exact connectedComponentIn_mono _ inter_subset_left)
    fun x hx y hy h => hlev b _ (hv b) _ (hv b) x hx y hy h
  refine ⟨?_, hplane, (hC b).2.2.2.1⟩
  rintro ⟨m, hm, hedge', V, hV, hVs, x, hx, hlevels, hxV⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ M b, m' w = m :=
    Finset.mem_image.1 (show m ∈ (M b).image m' from hM' ▸ hm)
  have hA : S.topArc b (m' w) = A b w (T b) := hpt w hw _ Subset.rfl
  have hsub : S.belowTop b (m' w) ∪ S.topArc b (m' w) ⊆
      connectedComponentIn (discSet P F.core F.disc) (z b w (T b)) :=
    union_subset (sdiff_subset.trans (hpt w hw _ inter_subset_left).subset)
      (hA ▸ connectedComponentIn_mono _ inter_subset_left)
  obtain ⟨ρ, hρ, hy⟩ := hray w hw (5 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨y, hpy, hy', -⟩ := hy x ⟨hx.1, hx.2.le.trans htopI.2⟩
  rw [hy' hx.2.le] at hpy
  have hxp : S.point b (m' w) (5 / 2, x) = e b ((ρ : ℂ) * w, c * x) := by
    rw [← hpy]
    refine congrArg (f b) (Prod.ext (Complex.ext ?_ ?_) rfl)
    · simp [slidRay, Real.smoothTransition.zero_of_nonpos (show (2 : ℝ) - 5 / 2 ≤ 0 by norm_num)]
      ring
    · simp [slidRay]
  have hlt : ∀ {l : ℝ}, l / c < top b ↔ l < T b := fun {l} => by
    rw [htop', div_lt_div_iff_of_pos_right hc]
  obtain ⟨V', hV', hV's, ρ', hρ', y', hy'', hlev', hyV⟩ := hwit b w hw
    (show (A b w (T b) ∩ P.edge).Nonempty from hA ▸ hedge')
    ⟨V, hV.trans hsub, hA ▸ hVs, ρ, hρ, c * x, ⟨by nlinarith [hx.1], by
      rw [← hlt, mul_div_cancel_left₀ _ hc.ne']; exact hx.2⟩, fun l hl hlT => by
        rw [mul_comm, ← div_lt_iff₀ hc]
        exact hlevels _ (show l / c ∈ Lv' b from hLv'.symm ▸ Finset.mem_image_of_mem _ hl)
          (hlt.2 hlT),
      hxp ▸ hxV⟩
  exact hplanar V' (hV'.trans hD₀.ge) (hD₁.symm ▸ hV's) ρ' hρ' y' hy'' hlev' hyV

end Canon.Sutured

end
