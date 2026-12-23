/-
Segments of trajectories carried across a stretched surface.
-/
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.SurfaceSide

/-!
# Stretched segments

A map `G` of the complement of an adapted surface that tends to one map on the positive side and
to another on the negative side extends continuously along segments of trajectories that meet the
surface at ends only: the value at such an end is that of the side of the segment, which is
negative at an upper end and positive at a lower one.

## Main definitions and results

* `Sutured.DecomposingSurface.extendAcross`: the value on the surface of a given side.
* `Manifold.eventually_forall_mem_of_tendsto`: limits of short curves.
* `Sutured.BalancedDiagram.IsAdaptedTo.continuousOn_extendAcross`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {u : ∀ x : M, TangentSpace I x}

/-- Curves whose starting points and times tend to those of a curve in an open set lie in it
eventually. -/
theorem eventually_forall_mem_of_tendsto
    (hu : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M)) {ι : Type*}
    {l : Filter ι} {qs : ι → M} {ts : ι → ℝ} {q : M} {t : ℝ} {c : ℝ → M} {W : Set M}
    (hc : IsMIntegralCurveOn c u (uIcc 0 t)) (hc0 : c 0 = q) (hW : IsOpen W)
    (hcW : ∀ r ∈ uIcc 0 t, c r ∈ W) (hq : Tendsto qs l (𝓝 q)) (ht : Tendsto ts l (𝓝 t)) :
    ∀ᶠ i in l, ∀ d : ℝ → M, IsMIntegralCurveOn d u (uIcc 0 (ts i)) → d 0 = qs i →
      ∀ r ∈ uIcc 0 (ts i), d r ∈ W := by
  classical
  have : Nonempty M := ⟨q⟩
  by_contra hcon
  have hne := frequently_iff_neBot.1 (not_eventually.1 hcon)
  set g := Ultrafilter.of (l ⊓ 𝓟 {i | ¬ ∀ d : ℝ → M, IsMIntegralCurveOn d u (uIcc 0 (ts i)) →
    d 0 = qs i → ∀ r ∈ uIcc 0 (ts i), d r ∈ W})
  have hg : (g : Filter ι) ≤ l := (Ultrafilter.of_le _).trans inf_le_left
  have hgbad : ∀ᶠ i in (g : Filter ι), ¬ ∀ d : ℝ → M, IsMIntegralCurveOn d u (uIcc 0 (ts i)) →
      d 0 = qs i → ∀ r ∈ uIcc 0 (ts i), d r ∈ W :=
    le_principal_iff.1 ((Ultrafilter.of_le _).trans inf_le_right)
  simp only [not_forall, exists_prop] at hgbad
  choose! ds hds h0 rs hrs hout using fun i (hi : ∃ d : ℝ → M,
    IsMIntegralCurveOn d u (uIcc 0 (ts i)) ∧ d 0 = qs i ∧
      ∃ r ∈ uIcc 0 (ts i), d r ∉ W) => hi
  have hev := hgbad
  obtain ⟨r₀, -, hr₀⟩ := (isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1)).ultrafilter_le_nhds
    (g.map rs) (le_principal_iff.2 (show ∀ᶠ i in (g : Filter ι), rs i ∈ Icc _ _ by
      filter_upwards [hev, (ht.mono_left hg).eventually
        (Metric.ball_mem_nhds t one_pos)] with i hi hti
      have hti' : |ts i| ≤ |t| + 1 := by
        rw [Real.dist_eq] at hti
        linarith [abs_sub_abs_le_abs_sub (ts i) t]
      obtain ⟨h1, h2⟩ := abs_le.1 hti'
      rcases mem_uIcc.1 (hrs i hi) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> constructor <;> linarith))
  obtain ⟨c', hc', hc'0, hlim⟩ := exists_tendsto_isMIntegralCurveOn hu
    (hev.mono fun i hi => hds i hi) ((hq.mono_left hg).congr' (hev.mono fun i hi => (h0 i hi).symm))
    (ht.mono_left hg)
  have hr₀t : r₀ ∈ uIcc 0 t := by
    have h := tendsto_const_nhds (x := (0 : ℝ)) (f := (g : Filter ι))
    refine mem_uIcc.2 ?_
    rcases g.em (fun i => 0 ≤ ts i) with hp | hn
    · refine Or.inl ⟨ge_of_tendsto hr₀ ?_, le_of_tendsto_of_tendsto hr₀ (ht.mono_left hg) ?_⟩
      all_goals filter_upwards [hp, hev] with i hi hi'
      all_goals have := hrs i hi'
      all_goals rw [uIcc_of_le hi] at this
      exacts [this.1, this.2]
    · refine Or.inr ⟨le_of_tendsto_of_tendsto (ht.mono_left hg) hr₀ ?_, le_of_tendsto hr₀ ?_⟩
      all_goals filter_upwards [hn, hev] with i hi hi'
      all_goals have := hrs i hi'
      all_goals rw [uIcc_of_ge (not_le.1 hi).le] at this
      exacts [this.1, this.2]
  have heq : c' r₀ = c r₀ :=
    eqOn_uIcc_of_isMIntegralCurveOn hu hc' hc (hc'0.trans hc0.symm) hr₀t
  obtain ⟨i, hi, hi'⟩ := (((hlim rs r₀ (hev.mono fun i hi => hrs i hi) hr₀).eventually
    (hW.mem_nhds (heq ▸ hcW r₀ hr₀t))).and hev).exists
  exact hout i hi' hi

end Manifold

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

open Classical in
/-- The map `G`, with the value on the surface that of the side `σ`. -/
def DecomposingSurface.extendAcross (S : DecomposingSurface γ) (G : M → M) (σ : ℝ) (y : M) : M :=
  if h : y ∈ S.carrier then S.tube (h.choose.1, σ) else G y

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

theorem extendAcross_of_notMem {G : M → M} {σ : ℝ} {y : M} (hy : y ∉ S.carrier) :
    S.extendAcross G σ y = G y := dif_neg hy

theorem extendAcross_tube {G : M → M} {σ : ℝ} (x : S.Surface) :
    S.extendAcross G σ (S.tube (x, 0)) = S.tube (x, σ) := by
  have h : S.tube (x, 0) ∈ S.carrier := ⟨(x, 0), rfl, rfl⟩
  rw [extendAcross, dif_pos h, S.isDecomposingTube.2.1.injective h.choose_spec.2]

end DecomposingSurface

namespace BalancedDiagram.IsAdaptedTo

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}
  (ha : D.IsAdaptedTo C S)

include ha

/-- **Segments carried across the surface.**  Segments between two times of trajectories, with
sides, meet the surface at the end of their side only; where a segment is a point, the side does
not change nearby. -/
theorem continuousOn_extendAcross {X : Type*} [TopologicalSpace X] {q y₀ y₁ : X → M}
    {σ τ sd : X → ℝ} {s : X × ℝ → ℝ} {P : X × ℝ → M} {G : M → M}
    (hσ : Continuous σ) (hτ : Continuous τ)
    (h₀ : ∀ a, CurveReaches D.field (q a) (σ a) (y₀ a))
    (h₁ : ∀ a, CurveReaches D.field (q a) (τ a) (y₁ a))
    (hs : ContinuousOn s (univ ×ˢ Icc 0 1)) (hP : ContinuousOn P (univ ×ˢ Icc 0 1))
    (hsP : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, s (a, u) ∈ Icc (σ a) (τ a) ∧
      CurveReaches D.field (q a) (s (a, u)) (P (a, u)))
    (hoff : ∀ a, ∀ r ∈ Ioo (σ a) (τ a), ∀ p, CurveReaches D.field (q a) r p → p ∉ S.carrier)
    (hupper : ∀ a, σ a < τ a → y₁ a ∈ S.carrier → sd a = -1)
    (hlower : ∀ a, σ a < τ a → y₀ a ∈ S.carrier → sd a = 1)
    (hsd₁ : ∀ a, sd a = -1 → y₁ a ∈ S.carrier) (hsd₀ : ∀ a, sd a = 1 → y₀ a ∈ S.carrier)
    (hdeg : ∀ a, σ a = τ a → y₀ a ∈ S.carrier →
      (sd a = 1 ∨ sd a = -1) ∧ ∀ᶠ b in 𝓝 a, sd b = sd a)
    (hG : ContinuousOn G S.carrierᶜ)
    (hGpos : ∀ x, Tendsto G (𝓝[S.tube '' {p | 0 < p.2}] S.tube (x, 0)) (𝓝 (S.tube (x, 1))))
    (hGneg : ∀ x, Tendsto G (𝓝[S.tube '' {p | p.2 < 0}] S.tube (x, 0)) (𝓝 (S.tube (x, -1)))) :
    ContinuousOn (fun b => S.extendAcross G (sd b.1) (P b)) (univ ×ˢ Icc 0 1) := by
  have hw := D.isGradientLike.1
  rintro ⟨a, u⟩ ⟨-, hu⟩
  set l := 𝓝[(univ : Set X) ×ˢ Icc (0 : ℝ) 1] (a, u)
  have hPl : Tendsto P l (𝓝 (P (a, u))) := hP (a, u) ⟨mem_univ _, hu⟩
  have hsl : Tendsto s l (𝓝 (s (a, u))) := hs (a, u) ⟨mem_univ _, hu⟩
  have hmem : ∀ᶠ b in l, b.2 ∈ Icc (0 : ℝ) 1 := eventually_nhdsWithin_of_forall fun b hb => hb.2
  show Tendsto (fun b => S.extendAcross G (sd b.1) (P b)) l
    (𝓝 (S.extendAcross G (sd a) (P (a, u))))
  by_cases hy : P (a, u) ∈ S.carrier
  swap
  · rw [S.extendAcross_of_notMem hy]
    refine ((hG.continuousAt (S.isClosed_carrier.isOpen_compl.mem_nhds hy)).tendsto.comp
      hPl).congr' ?_
    filter_upwards [hPl.eventually (S.isClosed_carrier.isOpen_compl.mem_nhds hy)] with b hb
    exact (S.extendAcross_of_notMem hb).symm
  obtain ⟨⟨x, t⟩, (ht : t = 0), hx⟩ := id hy
  subst ht
  have hne' : Nonempty (S.Surface × ℝ) := ⟨(x, 0)⟩
  set ρ : M → S.Surface × ℝ := invFun S.tube
  have hρ : ∀ p, ρ (S.tube p) = p := leftInverse_invFun S.isDecomposingTube.2.1.injective
  have hrange := S.isDecomposingTube.2.1.isOpen_range
  have hρc : ContinuousAt ρ (P (a, u)) := by
    rw [← hx, ← S.isDecomposingTube.2.1.continuousAt_iff, show ρ ∘ S.tube = id from funext hρ]
    exact continuousAt_id
  have hσl : Tendsto (fun b : X × ℝ => σ b.1) l (𝓝 (σ a)) :=
    ((hσ.comp continuous_fst).tendsto (a, u)).mono_left nhdsWithin_le_nhds
  have hτl : Tendsto (fun b : X × ℝ => τ b.1) l (𝓝 (τ a)) :=
    ((hτ.comp continuous_fst).tendsto (a, u)).mono_left nhdsWithin_le_nhds
  obtain ⟨hsI, hsr⟩ := hsP a u hu
  -- the side, and the end of the segment on the surface
  obtain ⟨hsd, hside⟩ : (sd a = 1 ∨ sd a = -1) ∧ ∀ᶠ b in l,
      (P b ∈ S.carrier → sd b.1 = sd a) ∧
        (P b ∉ S.carrier → 0 < sd a * (ρ (P b)).2) := by
    rcases (hsI.1.trans hsI.2).eq_or_lt with hdg | hlt
    · have hy0 : y₀ a ∈ S.carrier := by
        rwa [(h₀ a).eq hw (by rwa [show σ a = s (a, u) by linarith [hsI.1, hsI.2]])]
      obtain ⟨hsd, hev⟩ := hdeg a hdg hy0
      have hev' : ∀ᶠ b in l, sd b.1 = sd a :=
        ((continuous_fst.tendsto (a, u)).mono_left nhdsWithin_le_nhds).eventually hev
      refine ⟨hsd, ?_⟩
      set e : X × ℝ → ℝ := fun b => if sd a = -1 then τ b.1 else σ b.1 with he
      have hel : Tendsto (fun b => e b - s b) l (𝓝 0) := by
        have h0 : e (a, u) - s (a, u) = 0 := by
          simp only [he]
          split <;> linarith [hsI.1, hsI.2]
        rw [← h0]
        refine Tendsto.sub ?_ hsl
        simp only [he]
        split
        exacts [hτl, hσl]
      obtain ⟨d₀, hd₀, hd₀0, -⟩ := hsr.symm
      have hseg := Manifold.eventually_forall_mem_of_tendsto hw (c := d₀) (t := 0)
        (hd₀.mono (by rw [uIcc_self]; exact singleton_subset_iff.2 left_mem_uIcc)) hd₀0 hrange
        (fun r hr => ⟨(x, 0), by rw [hx, show r = 0 by simpa using hr, hd₀0]⟩) hPl hel
      filter_upwards [hev', hmem, hseg] with b hb hbu hbW
      refine ⟨fun _ => hb, fun hoffb => ?_⟩
      obtain ⟨hsb, hrb⟩ := hsP b.1 b.2 hbu
      obtain ⟨z, hzS, hz⟩ : ∃ z ∈ S.carrier, CurveReaches D.field (q b.1) (e b) z := by
        rcases hsd with h | h
        · exact ⟨_, hsd₀ _ (hb.trans h), by simp only [he, h]; norm_num; exact h₀ _⟩
        · exact ⟨_, hsd₁ _ (hb.trans h), by simp only [he, h, if_true]; exact h₁ _⟩
      obtain ⟨d, hd, hd0, hd1⟩ := hrb.symm.trans hw hz
      rw [neg_add_eq_sub] at hd hd1
      have hne0 : e b - s b ≠ 0 := fun h0 => hoffb <| by
        rw [(hsP b.1 b.2 hbu).2.eq hw (show CurveReaches D.field (q b.1) (s b) z by
          rwa [show e b = s b by linarith] at hz)]
        exact hzS
      have h := ha.mul_side_neg hρ hne0 hd (hd1 ▸ hzS) (hbW d hd hd0)
      rw [hd0] at h
      rcases hsd with hs1 | hs1
      · have : e b - s b < 0 := lt_of_le_of_ne
          (by simp only [he, hs1]; norm_num; linarith [hsb.1]) hne0
        rw [hs1, one_mul]
        by_contra hu
        nlinarith [mul_nonneg_of_nonpos_of_nonpos this.le (not_lt.1 hu)]
      · have : 0 < e b - s b := lt_of_le_of_ne
          (by simp only [he, hs1, if_true]; linarith [hsb.2]) hne0.symm
        rw [hs1, neg_one_mul, neg_pos]
        by_contra hu
        nlinarith [mul_nonneg this.le (not_lt.1 hu)]
    · have hend : s (a, u) = σ a ∨ s (a, u) = τ a := by
        by_contra hcon
        push Not at hcon
        exact hoff a _ ⟨lt_of_le_of_ne hsI.1 (Ne.symm hcon.1), lt_of_le_of_ne hsI.2 hcon.2⟩ _ hsr hy
      -- a time inside the segment near its end on the surface
      obtain ⟨c₀, hc₀, hc₀0, hc₀1⟩ : ∃ c : ℝ → M, IsMIntegralCurveOn c D.field
          (uIcc 0 (σ a + τ a - 2 * s (a, u))) ∧ c 0 = P (a, u) ∧
          (s (a, u) = σ a ∨ s (a, u) = τ a) := by
        rcases hend with h | h
        · obtain ⟨c, hc, h0, -⟩ := hsr.symm.trans hw (h₁ a)
          refine ⟨c, ?_, h0, Or.inl h⟩
          rwa [show σ a + τ a - 2 * s (a, u) = -s (a, u) + τ a by linarith]
        · obtain ⟨c, hc, h0, -⟩ := hsr.symm.trans hw (h₀ a)
          refine ⟨c, ?_, h0, Or.inr h⟩
          rwa [show σ a + τ a - 2 * s (a, u) = -s (a, u) + σ a by linarith]
      set w := σ a + τ a - 2 * s (a, u) with hwdef
      have hsd : sd a = 1 ∧ w = τ a - σ a ∨ sd a = -1 ∧ w = -(τ a - σ a) := by
        rcases hc₀1 with h | h
        · refine Or.inl ⟨hlower a hlt ?_, by rw [hwdef, h]; ring⟩
          rwa [(h₀ a).eq hw (h ▸ hsr)]
        · refine Or.inr ⟨hupper a hlt ?_, by rw [hwdef, h]; ring⟩
          rwa [(h₁ a).eq hw (h ▸ hsr)]
      refine ⟨hsd.imp And.left And.left, ?_⟩
      have hw0 : w ≠ 0 := by rcases hsd with h | h <;> rw [h.2] <;> linarith
      obtain ⟨δ, hδ, hδW⟩ : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ uIcc 0 (δ * w),
          c₀ r ∈ range S.tube ∧ r ∈ uIcc 0 w := by
        have hev : ∀ᶠ r in 𝓝[uIcc 0 w] 0, c₀ r ∈ range S.tube :=
          (hc₀.continuousOn 0 left_mem_uIcc).preimage_mem_nhdsWithin
            (hrange.mem_nhds (hc₀0 ▸ ⟨_, hx⟩))
        obtain ⟨η, hη, hηW⟩ := Metric.mem_nhdsWithin_iff.1 hev
        refine ⟨min (1 / 2) (η / (2 * |w|)), ⟨lt_min (by norm_num) (by positivity),
          (min_le_left _ _).trans_lt (by norm_num)⟩, fun r hr => ?_⟩
        have hrw : r ∈ uIcc 0 w := by
          refine uIcc_subset_uIcc_left ?_ hr
          have h1 := min_le_left (1 / 2 : ℝ) (η / (2 * |w|))
          have h2 : 0 ≤ min (1 / 2 : ℝ) (η / (2 * |w|)) := le_min (by norm_num) (by positivity)
          rcases le_total 0 w with h | h
          · exact mem_uIcc.2 (Or.inl ⟨mul_nonneg h2 h, by nlinarith⟩)
          · exact mem_uIcc.2 (Or.inr ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos h2 h⟩)
        refine ⟨hηW ⟨?_, hrw⟩, hrw⟩
        rw [Metric.mem_ball, Real.dist_eq]
        refine (abs_sub_left_of_mem_uIcc hr).trans_lt ?_
        rw [sub_zero, abs_mul, abs_of_nonneg (le_min (by norm_num) (by positivity))]
        calc min (1 / 2) (η / (2 * |w|)) * |w| ≤ η / (2 * |w|) * |w| :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
          _ = η / 2 := by field_simp
          _ < η := half_lt_self hη
      set m := s (a, u) + δ * w with hmdef
      -- that point is on the side of the segment
      have hmside : 0 < sd a * (ρ (c₀ (δ * w))).2 := by
        have hr : CurveReaches D.field (c₀ (δ * w)) (-(δ * w)) (P (a, u)) := by
          have := CurveReaches.of_curve hc₀ ordConnected_uIcc (hδW _ right_mem_uIcc).2 left_mem_uIcc
          rwa [zero_sub, hc₀0] at this
        obtain ⟨d, hd, hd0, hd1⟩ := hr
        have hdin : MapsTo d (uIcc 0 (-(δ * w))) (range S.tube) := fun r hr' => by
          have hmem : r + δ * w ∈ uIcc 0 (δ * w) := by
            rcases mem_uIcc.1 hr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
            · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
          have hE : d r = c₀ (r + δ * w) := by
            refine Manifold.eqOn_uIcc_of_isMIntegralCurveOn hw hd
              ((hc₀.comp_add (δ * w)).mono fun v hv => ?_) (by simp [hd0]) hr'
            show v + δ * w ∈ uIcc 0 w
            refine (hδW _ ?_).2
            rcases mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
            · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
          exact hE ▸ (hδW _ hmem).1
        have h := ha.mul_side_neg hρ (neg_ne_zero.2 (mul_ne_zero hδ.1.ne' hw0)) hd (hd1 ▸ hy) hdin
        rw [hd0] at h
        have hp := mul_pos hδ.1 (sub_pos.2 hlt)
        rcases hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, one_mul]
          by_contra hu
          nlinarith [mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hp.le) (not_lt.1 hu)]
        · rw [h1, neg_one_mul, neg_pos]
          by_contra hu
          nlinarith [mul_nonneg hp.le (not_lt.1 hu)]
      have hm : m ∈ Ioo (σ a) (τ a) := by
        rcases hsd with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rcases hc₀1 with h3 | h3 <;>
          constructor <;> nlinarith [hδ.1, hδ.2, mul_pos hδ.1 (sub_pos.2 hlt),
            mul_pos (sub_pos.2 hδ.2) (sub_pos.2 hlt)]
      -- nearby segments reach that time off the surface, in the product neighbourhood
      obtain ⟨d₀, hd₀, hd₀0, hd₀1⟩ : ∃ d : ℝ → M, IsMIntegralCurveOn d D.field
          (uIcc 0 (m - s (a, u))) ∧ d 0 = P (a, u) ∧ d (m - s (a, u)) = c₀ (δ * w) := by
        have hm' : m - s (a, u) = δ * w := by rw [hmdef]; ring
        rw [hm']
        exact ⟨c₀, hc₀.mono fun r hr => (hδW r hr).2, hc₀0, rfl⟩
      have hml : Tendsto (fun b => m - s b) l (𝓝 (m - s (a, u))) := tendsto_const_nhds.sub hsl
      have hseg := Manifold.eventually_forall_mem_of_tendsto hw hd₀ hd₀0 hrange (fun r hr => by
        refine (congrArg (· ∈ range S.tube) (Manifold.eqOn_uIcc_of_isMIntegralCurveOn hw hd₀
          (hc₀.mono fun v hv => (hδW v (by rwa [hmdef, add_sub_cancel_left] at hv)).2)
          (hd₀0.trans hc₀0.symm) hr)).mpr
          (hδW r (by rwa [hmdef, add_sub_cancel_left] at hr)).1) hPl hml
      classical
      let zs : X × ℝ → M := fun b =>
        if h : ∃ z, CurveReaches D.field (P b) (m - s b) z then h.choose else P b
      have hzs : ∀ᶠ b in l, CurveReaches D.field (P b) (m - s b) (zs b) ∧
          σ b.1 < m ∧ m < τ b.1 := by
        filter_upwards [hmem, hσl.eventually (eventually_lt_nhds hm.1),
          hτl.eventually (eventually_gt_nhds hm.2)] with b hbu h1 h2
        obtain ⟨z, hz⟩ := exists_reaches_of_mem_Icc (h₀ b.1) (h₁ b.1) ⟨h1.le, h2.le⟩
        have hex : ∃ z, CurveReaches D.field (P b) (m - s b) z :=
          ⟨z, by simpa [neg_add_eq_sub] using (hsP b.1 b.2 hbu).2.symm.trans hw hz⟩
        exact ⟨by simp only [zs, dif_pos hex]; exact hex.choose_spec, h1, h2⟩
      have hlb : l.NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.1 (subset_closure ⟨mem_univ _, hu⟩)
      obtain ⟨z, hz, hzl⟩ := exists_curveReaches_of_tendsto hw (hzs.mono fun b hb => hb.1) hPl hml
      obtain rfl : z = c₀ (δ * w) := hz.eq hw ⟨d₀, hd₀, hd₀0, hd₀1⟩
      have hzside : ∀ᶠ b in l, 0 < sd a * (ρ (zs b)).2 := by
        obtain ⟨p, hp⟩ := (hδW _ right_mem_uIcc).1
        have hc : ContinuousAt ρ (c₀ (δ * w)) := by
          rw [← hp, ← S.isDecomposingTube.2.1.continuousAt_iff,
            show ρ ∘ S.tube = id from funext hρ]
          exact continuousAt_id
        exact (((continuous_const.mul continuous_snd).tendsto _).comp
          (hc.tendsto.comp hzl)).eventually (eventually_gt_nhds hmside)
      filter_upwards [hmem, hseg, hzs, hzside, hσl.eventually (eventually_lt_nhds hm.1),
        hτl.eventually (eventually_gt_nhds hm.2),
        hsl.eventually (Metric.ball_mem_nhds _ (lt_min (sub_pos.2 hm.1) (sub_pos.2 hm.2)))]
        with b hbu hbW hbz hbside hσb hτb hsb
      obtain ⟨hsbI, hrb⟩ := hsP b.1 b.2 hbu
      obtain ⟨d, hd, hd0, hd1⟩ := hbz.1
      refine ⟨fun hPS => ?_, fun hPn => ?_⟩
      · -- on the surface it is the end of that side
        have hends : s b = σ b.1 ∨ s b = τ b.1 := by
          by_contra hcon
          push Not at hcon
          exact hoff b.1 _ ⟨lt_of_le_of_ne hsbI.1 (Ne.symm hcon.1),
            lt_of_le_of_ne hsbI.2 hcon.2⟩ _ hrb hPS
        rcases hends with h | h
        · have hlow := hlower b.1 (hσb.trans hτb) (by rwa [(h₀ b.1).eq hw (h ▸ hrb)])
          rcases hsd with ⟨h1, -⟩ | ⟨-, h2⟩
          · rw [hlow, h1]
          · exfalso
            rcases hc₀1 with h3 | h3
            · linarith
            · rw [Real.dist_eq, lt_min_iff, abs_lt] at hsb
              linarith [hσb, (abs_lt.1 hsb.2).1]
        · have hup := hupper b.1 (hσb.trans hτb) (by rwa [(h₁ b.1).eq hw (h ▸ hrb)])
          rcases hsd with ⟨-, h2⟩ | ⟨h1, -⟩
          · exfalso
            rcases hc₀1 with h3 | h3
            · rw [Real.dist_eq, lt_min_iff, abs_lt] at hsb
              linarith [hm.1, hsb.1.2, hsb.2]
            · linarith
          · rw [hup, h1]
      · -- off it the segment to that time stays off it
        by_contra hcon
        have hin := hbW d hd hd0
        obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc
          (continuousOn_const.mul (continuousOn_level_comp hρ hd.continuousOn hin) :
            ContinuousOn (fun r => sd a * (ρ (d r)).2) (uIcc 0 (m - s b)))
          (show (0 : ℝ) ∈ uIcc (sd a * (ρ (d 0)).2) (sd a * (ρ (d (m - s b))).2) from
            mem_uIcc.2 (Or.inl ⟨hd0 ▸ not_lt.1 hcon, hd1 ▸ hbside.le⟩))
        obtain ⟨p, hp⟩ := hin r hr
        have hdS : d r ∈ S.carrier := by
          refine ⟨p, ?_, hp⟩
          have : sd a ≠ 0 := by rcases hsd with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> norm_num
          have h0 : (ρ (d r)).2 = 0 := (mul_eq_zero.1 hr0).resolve_left this
          rwa [← hp, hρ] at h0
        rcases eq_or_ne r 0 with rfl | hr0'
        · exact hPn (hd0 ▸ hdS)
        refine hoff b.1 (s b + r) ?_ (d r) (hrb.trans hw ⟨d, hd.mono (uIcc_subset_uIcc_left hr),
          hd0, rfl⟩) hdS
        rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith [hsbI.1, lt_of_le_of_ne h1 (Ne.symm hr0')], by linarith⟩
        · exact ⟨by linarith, by linarith [hsbI.2, lt_of_le_of_ne h2 hr0']⟩
  have hval : S.extendAcross G (sd a) (P (a, u)) = S.tube (x, sd a) := by
    rw [← hx, S.extendAcross_tube]
  rw [hval]
  have hρl : Tendsto (fun b => ρ (P b)) l (𝓝 (x, 0)) := by
    have := hρc.tendsto.comp hPl
    rwa [show ρ (P (a, u)) = (x, 0) by rw [← hx, hρ]] at this
  intro V hV
  have hon : ∀ᶠ b in l, S.tube ((ρ (P b)).1, sd a) ∈ V :=
    (((S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const)).tendsto'
      x (S.tube (x, sd a)) rfl).comp ((continuous_fst.tendsto _).comp hρl)).eventually hV
  obtain ⟨W, hW, hWV⟩ : ∃ W ∈ 𝓝 (S.tube (x, 0)),
      W ∩ S.tube '' {p | 0 < sd a * p.2} ⊆ G ⁻¹' V := by
    rcases hsd with h | h
    · obtain ⟨W, hW, hWV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hGpos x (h ▸ hV))
      exact ⟨W, hW, by simpa only [h, one_mul] using hWV⟩
    · obtain ⟨W, hW, hWV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hGneg x (h ▸ hV))
      exact ⟨W, hW, by simpa only [h, neg_one_mul, neg_pos] using hWV⟩
  rw [mem_map]
  filter_upwards [hside, hon, hPl.eventually (hrange.mem_nhds ⟨_, hx⟩),
    hPl.eventually (hx ▸ hW)] with b ⟨h1, h2⟩ h3 hr hbW
  obtain ⟨⟨x', t'⟩, hp⟩ := hr
  show S.extendAcross G (sd b.1) (P b) ∈ V
  by_cases hbS : P b ∈ S.carrier
  · obtain ⟨⟨x'', t''⟩, (ht'' : t'' = 0), hp''⟩ := id hbS
    subst ht''
    rw [h1 hbS, ← hp'', S.extendAcross_tube]
    rwa [← hp'', hρ] at h3
  · rw [S.extendAcross_of_notMem hbS]
    refine hWV ⟨hbW, ⟨(x', t'), ?_, hp⟩⟩
    have h4 := h2 hbS
    rwa [← hp, hρ] at h4

end BalancedDiagram.IsAdaptedTo

end Sutured
