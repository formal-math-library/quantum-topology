/-
Every line field of the half-turn triangle has gleam one half.
-/
import Canon.Lemmas.Topology.PlanePunctures
import Canon.Lemmas.Topology.PiecewiseLinear.GleamIntegral
import Canon.Lemmas.Topology.PiecewiseLinear.HalfTurnSides

/-!
# The gleam of the half-turn triangle

For any line field on the region, the product of the coordinates across of the short pushes turns,
round the boundary of the triangle, as often as it does round the singular points together.  Along
the boundary the two points stay on the two wings of the band, which makes half a turn.

* `Geometry.SimplicialComplex.HalfTurnTriangle.gleam_eq_half`: the gleam is `1 / 2`, whatever the
  line field.
-/

noncomputable section

/-- An unordered pair that is locally two continuous points is so along a whole segment. -/
theorem Sym2.exists_continuousOn_labels {E : Type*} [TopologicalSpace E] {P : unitInterval → Sym2 E}
    (h : ∀ t, ∃ N ∈ nhds t, ∃ α β : unitInterval → E, ContinuousOn α N ∧ ContinuousOn β N ∧
      ∀ u ∈ N, P u = s(α u, β u)) :
    ∃ a b : unitInterval → E, Continuous a ∧ Continuous b ∧ ∀ t, P t = s(a t, b t) := by
  choose N hN α β hα hβ hP using h
  obtain ⟨p, hp0, hpm, ⟨M, hpM⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun t => isOpen_interior (s := N t))
    (fun u _ => Set.mem_iUnion.2 ⟨u, mem_interior_iff_mem_nhds.2 (hN u)⟩)
  suffices H : ∀ n, ∃ a b : unitInterval → E, ContinuousOn a (Set.Iic (p n)) ∧
      ContinuousOn b (Set.Iic (p n)) ∧ ∀ t ≤ p n, P t = s(a t, b t) by
    obtain ⟨a, b, ha, hb, hab⟩ := H M
    rw [hpM M le_rfl] at ha hb hab
    have e : Set.Iic (1 : unitInterval) = Set.univ := Set.eq_univ_of_forall fun t => t.2.2
    exact ⟨a, b, continuousOn_univ.1 (e ▸ ha), continuousOn_univ.1 (e ▸ hb), fun t => hab t t.2.2⟩
  intro n
  induction n with
  | zero =>
    have e : Set.Iic (p 0) = {p 0} := by
      ext t; simp only [hp0, Set.mem_Iic, Set.mem_singleton_iff]
      exact ⟨fun h => le_antisymm h t.2.1, fun h => h.le⟩
    refine ⟨fun _ => α (p 0) (p 0), fun _ => β (p 0) (p 0), continuousOn_const,
      continuousOn_const, fun t ht => ?_⟩
    rw [Set.mem_singleton_iff.1 (e ▸ ht : t ∈ ({p 0} : Set unitInterval))]
    exact hP _ _ (mem_of_mem_nhds (hN _))
  | succ n ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := ih
    obtain ⟨i, hi⟩ := hsub n
    have hle : p n ≤ p (n + 1) := hpm (Nat.le_succ n)
    have hi' : Set.Icc (p n) (p (n + 1)) ⊆ N i := hi.trans interior_subset
    have hpn := (hab _ le_rfl).symm.trans (hP i _ (hi' ⟨le_rfl, hle⟩))
    obtain ⟨α', β', hα', hβ', h', e1, e2⟩ : ∃ α' β' : unitInterval → E,
        ContinuousOn α' (N i) ∧ ContinuousOn β' (N i) ∧ (∀ u ∈ N i, P u = s(α' u, β' u)) ∧
          a (p n) = α' (p n) ∧ b (p n) = β' (p n) := by
      rcases Sym2.eq_iff.1 hpn with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨α i, β i, hα i, hβ i, hP i, e1, e2⟩
      · exact ⟨β i, α i, hβ i, hα i, fun u hu => (hP i u hu).trans Sym2.eq_swap, e1, e2⟩
    have hun : Set.Iic (p (n + 1)) = Set.Iic (p n) ∪ Set.Icc (p n) (p (n + 1)) :=
      (Set.Iic_union_Icc_eq_Iic hle).symm
    refine ⟨fun t => if t ≤ p n then a t else α' t, fun t => if t ≤ p n then b t else β' t,
      ?_, ?_, fun t ht => ?_⟩
    · rw [hun]
      refine (ha.congr fun t ht => if_pos (show t ≤ p n from ht)).union_of_isClosed
        ((hα'.mono hi').congr fun t ht => ?_)
        isClosed_Iic isClosed_Icc
      by_cases h : t ≤ p n
      · rw [if_pos h, le_antisymm h ht.1, e1]
      · rw [if_neg h]
    · rw [hun]
      refine (hb.congr fun t ht => if_pos (show t ≤ p n from ht)).union_of_isClosed
        ((hβ'.mono hi').congr fun t ht => ?_)
        isClosed_Iic isClosed_Icc
      by_cases h : t ≤ p n
      · rw [if_pos h, le_antisymm h ht.1, e2]
      · rw [if_neg h]
    · by_cases h : t ≤ p n
      · simpa [h] using hab t h
      · simpa [h] using h' t (hi' ⟨(not_le.1 h).le, ht⟩)

namespace Geometry.SimplicialComplex.HalfTurnTriangle

open Set Topology Filter Metric
open scoped Real

/-- The product of one function at the two points of a pair. -/
def prodOp (φ : (Fin 4 → ℝ) → ℂ) :
    {f : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ // ∀ a b, f a b = f b a} :=
  ⟨fun a b => φ a * φ b, fun _ _ => mul_comm _ _⟩

/-- The sum of one function at the two points of a pair. -/
def sumOp (φ : (Fin 4 → ℝ) → ℂ) :
    {f : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ // ∀ a b, f a b = f b a} :=
  ⟨fun a b => φ a + φ b, fun _ _ => add_comm _ _⟩

theorem isCompact_triGauge_le (a : ℝ) : IsCompact {w : ℂ | triGauge w ≤ a} := by
  refine (isCompact_closedBall (0 : ℂ) (4 / 3 * |a|)).of_isClosed_subset
    (isClosed_le continuous_triGauge continuous_const) fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  obtain ⟨h1, h2⟩ := triGauge_bounds w
  linarith [Complex.norm_le_abs_re_add_abs_im w, le_abs_self a, show triGauge w ≤ a from hw]

variable {W : SimplicialComplex ℝ (Fin 4 → ℝ)}
  (L : RegionLineField (euclideanOrientation W) polyhedron inner)

/-- The product of the coordinates across of the two points pushed off at a position. -/
def turning (back : ℂ → Fin L.ambientDim → ℝ) (z : ℂ × ℝ) : ℂ :=
  Sym2.lift (prodOp across) (L.pair (back z.1) z.2)

/-- What holds of an inverse of the map on the closed triangle. -/
structure IsBack (back : ℂ → Fin L.ambientDim → ℝ) : Prop where
  continuousOn : ContinuousOn back {w | triGauge w ≤ 1}
  mapsBack : ∀ w, triGauge w ≤ 1 → back w ∈ L.surface.space ∧ L.map (back w) = planePt w ∧
    (back w ∈ (L.surface.boundary 2).space ↔ triGauge w = 1)
  back_map : ∀ y ∈ L.surface.space, y ∉ (L.surface.boundary 2).space → back (base (L.map y)) = y

/-- The positions of the singular points. -/
def spots : Finset ℂ :=
  L.singular.image fun y => base (L.map y)

variable {L} {back : ℂ → Fin L.ambientDim → ℝ}

theorem IsBack.not_singular (hb : IsBack L back) {w : ℂ} (hw : triGauge w ≤ 1) (h : w ∉ spots L) :
    back w ∉ L.singular := fun hS =>
  h (Finset.mem_image.2 ⟨_, hS, by rw [(hb.mapsBack w hw).2.1, base_planePt]⟩)

theorem triGauge_lt_of_mem_spots {q : ℂ} (hq : q ∈ spots L) : triGauge q < 1 := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
  exact (mem_inner_iff.1 (L.map_interior.mapsTo (L.singular_interior hy))).2

/-- Short pushes over a compact set of regular positions inside turn continuously. -/
theorem IsBack.exists_turning (hb : IsBack L back) {A : Set ℂ} (hA : IsCompact A)
    (hin : ∀ w ∈ A, triGauge w < 1 ∧ w ∉ spots L) {O : Set (Fin 4 → ℝ)} (hO : IsOpen O)
    (hAO : ∀ w ∈ A, planePt w ∈ O) :
    ∃ ε > (0 : ℝ), ContinuousOn (turning L back) (A ×ˢ Ioc 0 ε) ∧
      (∀ z ∈ A ×ˢ Ioc (0 : ℝ) ε, turning L back z ≠ 0) ∧
      (∀ w ∈ A, ∀ s ∈ Ioc (0 : ℝ) ε, ∀ e ∈ L.pair (back w) s,
        e ∈ O ∧ triGauge (base e) < 1 ∧ across e ≠ 0) ∧
      ∀ w ∈ A, ∃ N ∈ 𝓝[A] w, ∃ α β : ℂ × ℝ → Fin 4 → ℝ, ContinuousOn α (N ×ˢ Ioc 0 ε) ∧
        ContinuousOn β (N ×ˢ Ioc 0 ε) ∧
          ∀ z ∈ N, ∀ s ∈ Ioc (0 : ℝ) ε, L.pair (back z) s = s(α (z, s), β (z, s)) := by
  have hbA : ContinuousOn back A := hb.continuousOn.mono fun w hw => (hin w hw).1.le
  obtain ⟨ε, hε, hmem, hloc⟩ := GleamIndex.exists_joint_pushes (P := L.pair)
    (hA.image_of_continuousOn hbA) (f := L.map) (C := L.surface.space)
    (B := (L.surface.boundary 2).space) (W := W.space) (X := polyhedron)
    (by rintro _ ⟨w, hw, rfl⟩; exact (hb.mapsBack w (hin w hw).1.le).1)
    (by rintro _ ⟨w, hw, rfl⟩ hB
        exact (hin w hw).1.ne ((hb.mapsBack w (hin w hw).1.le).2.2.1 hB))
    (by rintro _ ⟨w, hw, rfl⟩
        exact L.isPushOffAt _ (hb.mapsBack w (hin w hw).1.le).1
          (hb.not_singular (hin w hw).1.le (hin w hw).2))
    (hO.inter (isOpen_lt (continuous_triGauge.comp continuous_base) continuous_const :
      IsOpen {e : Fin 4 → ℝ | triGauge (base e) < 1}))
    (by rintro _ ⟨w, hw, rfl⟩
        rw [(hb.mapsBack w (hin w hw).1.le).2.1]
        exact ⟨hAO w hw, by simpa [base_planePt] using (hin w hw).1⟩)
  have hgood : ∀ w ∈ A, ∀ s ∈ Ioc (0 : ℝ) ε, ∀ e ∈ L.pair (back w) s,
      e ∈ O ∧ triGauge (base e) < 1 ∧ across e ≠ 0 := fun w hw s hs e he => by
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hmem _ (mem_image_of_mem back hw) s hs e he
    exact ⟨h1, h2, fun h0 => h3 (Or.inl (mem_facet_iff.2 ⟨h0, le_of_lt h2⟩))⟩
  have hlift : ContinuousOn (fun z : (Fin L.ambientDim → ℝ) × ℝ =>
      Sym2.lift (prodOp across) (L.pair z.1 z.2)) ((back '' A) ×ˢ Ioc 0 ε) :=
    GleamIndex.continuousOn_lift_pushes hloc (U := univ) (fun _ _ _ _ _ _ => trivial)
      ((continuous_across.comp continuous_fst).mul
        (continuous_across.comp continuous_snd)).continuousOn
  have hmaps : MapsTo (fun z : ℂ × ℝ => (back z.1, z.2)) (A ×ˢ Ioc 0 ε)
      ((back '' A) ×ˢ Ioc 0 ε) := fun z hz => ⟨mem_image_of_mem back hz.1, hz.2⟩
  refine ⟨ε, hε, hlift.comp ((hbA.comp continuousOn_fst fun z hz => hz.1).prodMk continuousOn_snd)
    hmaps, fun z hz => ?_, hgood, fun w hw => ?_⟩
  · have := hgood z.1 hz.1 z.2 hz.2
    unfold turning
    revert this
    refine (L.pair (back z.1) z.2).ind fun a b h => ?_
    simpa [prodOp] using
      And.intro (h a (Sym2.mem_mk_left _ _)).2.2 (h b (Sym2.mem_mk_right _ _)).2.2
  · obtain ⟨N, hN, α, β, hα, hβ, hP⟩ := hloc _ (mem_image_of_mem back hw)
    have hc : ContinuousOn (fun z : ℂ × ℝ => (back z.1, z.2)) ((A ∩ back ⁻¹' N) ×ˢ Ioc 0 ε) :=
      ((hbA.mono inter_subset_left).comp continuousOn_fst fun z hz => hz.1).prodMk continuousOn_snd
    refine ⟨A ∩ back ⁻¹' N, inter_mem self_mem_nhdsWithin
      (((hbA w hw).tendsto_nhdsWithin (mapsTo_image back A)) hN),
      fun z => α (back z.1, z.2), fun z => β (back z.1, z.2),
      hα.comp hc fun z hz => ⟨hz.1.2, hz.2⟩, hβ.comp hc fun z hz => ⟨hz.1.2, hz.2⟩,
      fun z hz s hs => hP _ hz.2 s hs⟩

/-! ### The collar -/

omit L in
/-- Near the vertical axis the two sides read the same coordinate at the bottom, opposite ones at
the top. -/
theorem sideCoord_other {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = -σ) {e : Fin 4 → ℝ}
    (hsmall : ‖across e‖ ≤ 1 / 200) :
    ((base e).im ≤ -(1 / 6) → sideCoord τ e = sideCoord σ e) ∧
      (1 / 6 ≤ (base e).im → sideCoord τ e = -sideCoord σ e) := by
  subst hτ
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  refine ⟨fun h => by rw [sideCoord_bottom hσ h, sideCoord_bottom hσ' h], fun h => ?_⟩
  rw [sideCoord_top hσ h ((sideCoord_small hσ hsmall).1.trans (by norm_num)),
    sideCoord_top hσ' h ((sideCoord_small hσ' hsmall).1.trans (by norm_num))]
  push_cast
  ring

omit L in
/-- Above or below a boundary point near the vertical axis. -/
theorem high_or_low {p : ℂ} (hp : triGauge p = 1) (h : |p.re| ≤ 1 / 8) :
    (∀ e : Fin 4 → ℝ, dist (base e) p ≤ 1 / 24 → (base e).im ≤ -(1 / 6)) ∨
      ∀ e : Fin 4 → ℝ, dist (base e) p ≤ 1 / 24 → 1 / 6 ≤ (base e).im := by
  have hfar := rim_far hp h
  have key : ∀ e : Fin 4 → ℝ, dist (base e) p ≤ 1 / 24 → |(base e).im - p.im| ≤ 1 / 24 :=
    fun e he => by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans ((dist_eq_norm (base e) p).symm ▸ he)
  rcases le_or_gt p.im 0 with hp0 | hp0
  · rw [abs_of_nonpos hp0] at hfar
    exact Or.inl fun e he => by linarith [(abs_le.1 (key e he)).2]
  · rw [abs_of_pos hp0] at hfar
    exact Or.inr fun e he => by linarith [(abs_le.1 (key e he)).1]

/-- The positions near the boundary. -/
def collar (η : ℝ) : Set ℂ :=
  {w | triGauge w ≤ 1 ∧ 1 - η ≤ triGauge w}

/-- The product of the functions of the two wings at a pair labelled by the wings. -/
def twin (σ : ℝ) (a b : Fin 4 → ℝ) : ℂ :=
  wingBelow σ a * wingAbove σ b

omit L in
/-- Two labellings by wings of one pair give one product. -/
theorem twin_congr {σ τ : ℝ} {a b a' b' : Fin 4 → ℝ}
    (h : τ = σ ∧ a = a' ∧ b = b' ∨
      (∀ e ∈ s(a', b'), sideCoord τ e = sideCoord σ e) ∧ a = a' ∧ b = b' ∨
      (∀ e ∈ s(a', b'), sideCoord τ e = -sideCoord σ e) ∧ τ = -σ ∧ a = b' ∧ b = a') :
    twin σ a b = twin τ a' b' := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl, rfl⟩
  · rfl
  · rw [twin, twin, (wings_congr (h a (Sym2.mem_mk_left _ _))).2,
      (wings_congr (h b (Sym2.mem_mk_right _ _))).1]
  · rw [twin, twin, (wings_neg (h b (Sym2.mem_mk_left _ _))).2,
      (wings_neg (h a (Sym2.mem_mk_right _ _))).1, neg_mul_neg, mul_comm]

/-- **The collar.**  Near the boundary the product of the wing functions is one function without
zeros, negative on the boundary, and where the pushes are narrow the product of the coordinates
of a side. -/
theorem IsBack.exists_collar (hb : IsBack L back) :
    ∃ η > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) ε, ∃ G : ℂ → ℂ,
      ContinuousOn G (collar η) ∧ (∀ w ∈ collar η, G w ≠ 0) ∧
      (∀ w ∈ collar η, triGauge w = 1 → -G w ∈ Complex.slitPlane) ∧
      (∀ w ∈ collar η, ∀ e ∈ L.pair (back w) s,
        dist (base e) w ≤ 1 / 12 ∧ ‖across e‖ ≤ 1 / 200) ∧
      ∀ w ∈ collar η, triGauge w < 1 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 → -(1 / 24) ≤ σ * w.re →
        (∀ e ∈ L.pair (back w) s, |(sideCoord σ e).re| ≤ 1 - triGauge (base e)) →
        G w = Sym2.lift (prodOp (sideCoord σ)) (L.pair (back w) s) := by
  classical
  let side : ℂ → ℝ := fun p => if 0 ≤ p.re then 1 else -1
  have hside : ∀ p, (side p = 1 ∨ side p = -1) ∧ 0 ≤ side p * p.re := fun p => by
    by_cases h : 0 ≤ p.re <;> simp [side, h]
    linarith
  let T : Set ℂ := {w | triGauge w ≤ 1}
  have hpatch := fun p : {p : ℂ // triGauge p = 1} =>
    exists_patch L hb.continuousOn hb.mapsBack p.2 (hside p).1 (hside p).2
  choose R hR ε' hε' α β hα hβ hP using hpatch
  have hrim : IsCompact {w : ℂ | triGauge w = 1} := (isCompact_triGauge_le 1).of_isClosed_subset
    (isClosed_eq continuous_triGauge continuous_const) fun w hw => (show triGauge w = 1 from hw).le
  obtain ⟨t, ht⟩ := hrim.elim_finite_subcover
    (fun p : {p : ℂ // triGauge p = 1} => ball (p : ℂ) (R p / 4)) (fun _ => isOpen_ball)
    fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self (by linarith [(hR ⟨w, hw⟩).1])⟩
  obtain ⟨η, ⟨hη, hη2⟩, hηR⟩ : ∃ η : ℝ, (0 < η ∧ η ≤ 1 / 2) ∧ ∀ p ∈ t, η ≤ R p / 8 :=
    (Filter.Eventually.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num) :
      ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ 1 / 2) ((eventually_all_finset t).2 fun p _ =>
        Filter.Eventually.mono (Ioc_mem_nhdsGT (by linarith [(hR p).1]) :
          ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (R p / 8)) fun η h => h.2)).exists
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ t, ε ≤ ε' p :=
    (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε)
      ((eventually_all_finset t).2 fun p _ =>
      Filter.Eventually.mono (Ioc_mem_nhdsGT (hε' p) :
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 (ε' p)) fun ε h => h.2)).exists
  have hcover : ∀ w ∈ collar η, ∃ p ∈ t, dist w p < R p / 2 := fun w ⟨hw1, hwη⟩ => by
    have hg : 0 < triGauge w := by linarith
    set p' : ℂ := (triGauge w)⁻¹ • w with hp'
    have hp1 : triGauge p' = 1 := by
      rw [hp', triGauge_smul (inv_nonneg.2 hg.le), inv_mul_cancel₀ hg.ne']
    obtain ⟨p, hp, hpp⟩ := mem_iUnion₂.1 (ht hp1)
    refine ⟨p, hp, (dist_triangle w p' p).trans_lt ?_⟩
    have hw' : w = triGauge w • p' := by rw [hp', smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
    have hn : ‖p'‖ ≤ 4 / 3 := by
      obtain ⟨h1, h2⟩ := triGauge_bounds p'
      linarith [Complex.norm_le_abs_re_add_abs_im p']
    have : dist w p' ≤ R p / 6 := by
      rw [dist_eq_norm, hw',
        show triGauge w • p' - p' = (triGauge w - 1) • p' by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      nlinarith [hηR p hp,
        mul_le_mul (show -(triGauge w - 1) ≤ η by linarith) hn (norm_nonneg p') hη.le]
    linarith [mem_ball.1 hpp, (hR p).1]
  refine ⟨η, hη, ε, hε, fun s hs => ?_⟩
  have hsp : ∀ p ∈ t, s ∈ Ioc (0 : ℝ) (ε' p) := fun p hp => ⟨hs.1, hs.2.trans (hεle p hp)⟩
  -- two labellings give one product
  have hagree : ∀ i ∈ t, ∀ j ∈ t, R j ≤ R i → ∀ w, triGauge w ≤ 1 → dist w i ≤ R i / 2 →
      dist w j ≤ R j / 2 →
      twin (side i) (α i (w, s)) (β i (w, s)) = twin (side j) (α j (w, s)) (β j (w, s)) := by
    intro i hi j hj hle w hw hwi hwj
    let D : Set ℂ := T ∩ closedBall (i : ℂ) (R i) ∩ closedBall (j : ℂ) (R j)
    have hD : IsPreconnected D := (((convex_triGauge_le 1).inter (convex_closedBall _ _)).inter
      (convex_closedBall _ _)).isPreconnected
    have hjD : (j : ℂ) ∈ D := ⟨⟨(le_of_eq j.2 : triGauge (j : ℂ) ≤ 1), mem_closedBall.2 (by
      linarith [dist_triangle_left (j : ℂ) i w, dist_comm w (j : ℂ)])⟩,
      mem_closedBall_self (hR j).1.le⟩
    have hwD : w ∈ D := ⟨⟨hw, mem_closedBall.2 (by linarith [(hR i).1])⟩,
      mem_closedBall.2 (by linarith [(hR j).1])⟩
    have hPi : ∀ z ∈ D, _ := fun z hz => hP i z hz.1.1 hz.1.2 s (hsp i hi)
    have hPj : ∀ z ∈ D, _ := fun z hz => hP j z hz.1.1 hz.2 s (hsp j hj)
    have hcase : ∀ z ∈ D, α i (z, s) = α j (z, s) ∧ β i (z, s) = β j (z, s) ∨
        α i (z, s) = β j (z, s) ∧ β i (z, s) = α j (z, s) := fun z hz =>
      Sym2.eq_iff.1 ((hPi z hz).1.symm.trans (hPj z hz).1)
    have hcont : ∀ (p : {p : ℂ // triGauge p = 1}) (F : ℂ × ℝ → Fin 4 → ℝ), p ∈ t →
        ContinuousOn F (({w | triGauge w ≤ 1} ∩ closedBall (p : ℂ) (R p)) ×ˢ Ioc 0 (ε' p)) →
        D ⊆ T ∩ closedBall (p : ℂ) (R p) → ContinuousOn (fun z => F (z, s)) D :=
      fun p F hp hF hDp => hF.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz => ⟨hDp hz, hsp p hp⟩
    have hci := hcont i (α i) hi (hα i) fun z hz => hz.1
    have hca := hcont j (α j) hj (hα j) fun z hz => ⟨hz.1.1, hz.2⟩
    have hcb := hcont j (β j) hj (hβ j) fun z hz => ⟨hz.1.1, hz.2⟩
    let d : ℂ → ℝ := fun z => dist (α i (z, s)) (β j (z, s)) - dist (α i (z, s)) (α j (z, s))
    have hdc : ContinuousOn d D :=
      (continuous_dist.comp_continuousOn (hci.prodMk hcb)).sub
        (continuous_dist.comp_continuousOn (hci.prodMk hca))
    have hd : ∀ z ∈ D, (α i (z, s) = α j (z, s) → 0 < d z) ∧
        (α i (z, s) = β j (z, s) → d z < 0) := fun z hz => by
      have hne : 0 < dist (α j (z, s)) (β j (z, s)) := dist_pos.2 (hPj z hz).2.1
      exact ⟨fun h => by simp only [d, h, dist_self, sub_zero]; exact hne,
        fun h => by simp only [d, h, dist_self]; rw [dist_comm]; linarith⟩
    have hd0 : ∀ z ∈ D, d z ≠ 0 := fun z hz => (hcase z hz).elim
      (fun h => ((hd z hz).1 h.1).ne') fun h => ((hd z hz).2 h.1).ne
    obtain ⟨hσi, hui⟩ := hside i
    obtain ⟨hσj, huj⟩ := hside j
    obtain ⟨-, -, hnj, -, hrimj⟩ := hPj j hjD
    obtain ⟨-, hrja, hrjb⟩ := hrimj j.2
    obtain ⟨-, hria, -⟩ := (hPi j hjD).2.2.2.2 j.2
    have hboth : ∀ z ∈ D, ∀ e ∈ s(α j (z, s), β j (z, s)),
        dist (base e) j ≤ 1 / 24 ∧ ‖across e‖ ≤ 1 / 200 := fun z hz e he =>
      ⟨((hPj z hz).2.2.1 e he).1.trans (by norm_num), ((hPj z hz).2.2.1 e he).2⟩
    by_cases hστ : side j = side i
    · -- one side: the labels agree
      have hsame : α i (j, s) = α j (j, s) := (hcase j hjD).elim (fun h => h.1) fun h => by
        exfalso; rw [h.1, ← hστ] at hria; linarith
      have hdw : 0 < d w := pos_of_isPreconnected hD hdc hd0 hjD hwD ((hd j hjD).1 hsame)
      obtain ⟨h1, h2⟩ := (hcase w hwD).resolve_right fun h => absurd ((hd w hwD).2 h.1) hdw.not_gt
      exact twin_congr (Or.inl ⟨hστ, h1, h2⟩)
    have hτ : side j = -side i := by
      rcases hσi with h | h <;> rcases hσj with h' | h' <;> simp [h, h'] at hστ ⊢
    have hjre : |(j : ℂ).re| ≤ 1 / 8 := by
      have hd' : |(j : ℂ).re - (i : ℂ).re| ≤ 1 / 24 := by
        rw [← Complex.sub_re]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [← dist_eq_norm]
        exact hjD.1.2.trans (hR i).2
      rw [hτ] at huj
      obtain ⟨h1, h2⟩ := abs_le.1 hd'
      rw [abs_le]
      rcases hσi with h | h <;> rw [h] at hui huj <;> constructor <;> linarith
    rcases high_or_low j.2 hjre with hlow | hhigh
    · have hco : ∀ z ∈ D, ∀ e ∈ s(α j (z, s), β j (z, s)),
          sideCoord (side j) e = sideCoord (side i) e := fun z hz e he =>
        (sideCoord_other hσi hτ (hboth z hz e he).2).1 (hlow e (hboth z hz e he).1)
      have hsame : α i (j, s) = α j (j, s) := (hcase j hjD).elim (fun h => h.1) fun h => by
        exfalso
        rw [h.1, ← hco j hjD _ (Sym2.mem_mk_right _ _)] at hria
        linarith
      have hdw : 0 < d w := pos_of_isPreconnected hD hdc hd0 hjD hwD ((hd j hjD).1 hsame)
      obtain ⟨h1, h2⟩ := (hcase w hwD).resolve_right fun h => absurd ((hd w hwD).2 h.1) hdw.not_gt
      exact twin_congr (Or.inr (Or.inl ⟨hco w hwD, h1, h2⟩))
    · have hco : ∀ z ∈ D, ∀ e ∈ s(α j (z, s), β j (z, s)),
          sideCoord (side j) e = -sideCoord (side i) e := fun z hz e he =>
        (sideCoord_other hσi hτ (hboth z hz e he).2).2 (hhigh e (hboth z hz e he).1)
      have hswap : α i (j, s) = β j (j, s) := (hcase j hjD).elim (fun h => by
        exfalso
        rw [h.1] at hria
        rw [hco j hjD _ (Sym2.mem_mk_left _ _), Complex.neg_re] at hrja
        linarith) fun h => h.1
      have hdw : 0 < -d w := pos_of_isPreconnected hD hdc.neg (fun z hz => neg_ne_zero.2 (hd0 z hz))
        hjD hwD (neg_pos.2 ((hd j hjD).2 hswap))
      obtain ⟨h1, h2⟩ := (hcase w hwD).resolve_left fun h => by linarith [(hd w hwD).1 h.1]
      exact twin_congr (Or.inr (Or.inr ⟨hco w hwD, hτ, h1, h2⟩))
  have hagree' : ∀ i ∈ t, ∀ j ∈ t, ∀ w, triGauge w ≤ 1 → dist w i ≤ R i / 2 → dist w j ≤ R j / 2 →
      twin (side i) (α i (w, s)) (β i (w, s)) = twin (side j) (α j (w, s)) (β j (w, s)) :=
    fun i hi j hj w hw hwi hwj => (le_total (R j) (R i)).elim
      (fun h => hagree i hi j hj h w hw hwi hwj) fun h => (hagree j hj i hi h w hw hwj hwi).symm
  choose idx hidx hidist using hcover
  let G : ℂ → ℂ := fun w => if h : w ∈ collar η then
    twin (side (idx w h)) (α (idx w h) (w, s)) (β (idx w h) (w, s)) else 1
  have hGeq : ∀ w (h : w ∈ collar η) i, i ∈ t → dist w i ≤ R i / 2 →
      G w = twin (side i) (α i (w, s)) (β i (w, s)) := fun w h i hi hd => by
    simp only [G, dif_pos h]
    exact hagree' _ (hidx w h) i hi w h.1 (hidist w h).le hd
  refine ⟨G, fun w hw => ?_, fun w hw => ?_, fun w hw hrim' => ?_, fun w hw e he => ?_,
    fun w hw hlt σ hσ hσu htube => ?_⟩
  · set i := idx w hw with hi
    have hball : collar η ∩ ball (i : ℂ) (R i / 2) ∈ 𝓝[collar η] w :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (isOpen_ball.mem_nhds (hidist w hw)))
    have hsub : ∀ z ∈ collar η ∩ ball (i : ℂ) (R i / 2),
        ((z, s) : ℂ × ℝ) ∈ (T ∩ closedBall (i : ℂ) (R i)) ×ˢ Ioc 0 (ε' i) := fun z hz =>
      ⟨⟨hz.1.1, mem_closedBall.2 (by linarith [mem_ball.1 hz.2, (hR i).1])⟩, hsp i (hidx w hw)⟩
    have hc : ContinuousOn (fun z => twin (side i) (α i (z, s)) (β i (z, s)))
        (collar η ∩ ball (i : ℂ) (R i / 2)) :=
      ((continuous_wings _).2.comp_continuousOn ((hα i).comp
        (continuous_id.prodMk continuous_const).continuousOn hsub)).mul
        ((continuous_wings _).1.comp_continuousOn ((hβ i).comp
          (continuous_id.prodMk continuous_const).continuousOn hsub))
    exact ((hc.congr fun z hz => hGeq z hz.1 i (hidx w hw) hz.2.le) w
      ⟨hw, hidist w hw⟩).mono_of_mem_nhdsWithin hball
  all_goals
    set i := idx w hw with hi
    obtain ⟨hPeq, -, hnear, hoff, hrimi⟩ :=
      hP i w hw.1 (by linarith [(hidist w hw), (hR i).1]) s (hsp i (hidx w hw))
  · rw [hGeq w hw i (hidx w hw) (hidist w hw).le]
    rcases hw.1.lt_or_eq with h | h
    · have hu : ∀ e ∈ s(α i (w, s), β i (w, s)),
          -(1 / 8) ≤ side i * (base e).re ∧ |(sideCoord (side i) e).re| ≤ 1 / 16 := fun e he => by
        refine ⟨?_, (sideCoord_small (hside i).1 (hnear e he).2).2⟩
        have h' := (Complex.abs_re_le_norm (base e - i)).trans
          (dist_eq_norm (base e) (i : ℂ) ▸ (hnear e he).1)
        rw [Complex.sub_re, abs_le] at h'
        have := (hside i).2
        rcases (hside i).1 with h'' | h'' <;> rw [h''] at this ⊢ <;> linarith
      have ha := hu _ (Sym2.mem_mk_left _ _)
      have hb' := hu _ (Sym2.mem_mk_right _ _)
      exact mul_ne_zero (wings_ne_zero (hside i).1 ha.1 ha.2 (hoff h).1).2
        (wings_ne_zero (hside i).1 hb'.1 hb'.2 (hoff h).2).1
    · obtain ⟨hon, hpos, hneg⟩ := hrimi h
      rw [twin, (wings_rim (hon _ (Sym2.mem_mk_left _ _)).1 (hon _ (Sym2.mem_mk_left _ _)).2).2,
        (wings_rim (hon _ (Sym2.mem_mk_right _ _)).1 (hon _ (Sym2.mem_mk_right _ _)).2).1,
        max_eq_right hpos.le, min_eq_right hneg.le]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Complex.ofReal_ne_zero.2 hneg.ne)
  · obtain ⟨hon, hpos, hneg⟩ := hrimi hrim'
    rw [hGeq w hw i (hidx w hw) (hidist w hw).le, twin,
      (wings_rim (hon _ (Sym2.mem_mk_left _ _)).1 (hon _ (Sym2.mem_mk_left _ _)).2).2,
      (wings_rim (hon _ (Sym2.mem_mk_right _ _)).1 (hon _ (Sym2.mem_mk_right _ _)).2).1,
      max_eq_right hpos.le, min_eq_right hneg.le]
    exact Or.inl (by simp; nlinarith)
  · rw [hPeq] at he
    exact ⟨(dist_triangle_right (base e) w (i : ℂ)).trans (by
      linarith [(hnear e he).1, hidist w hw, (hR i).2]), (hnear e he).2⟩
  · rw [hGeq w hw i (hidx w hw) (hidist w hw).le, hPeq]
    rw [hPeq] at htube
    have hcmp : ∀ e ∈ s(α i (w, s), β i (w, s)), sideCoord (side i) e = sideCoord σ e ∨
        (sideCoord (side i) e = -sideCoord σ e ∧
          ∀ e' ∈ s(α i (w, s), β i (w, s)), sideCoord (side i) e' = -sideCoord σ e') := by
      intro e he
      by_cases hσi : side i = σ
      · exact Or.inl (by rw [hσi])
      have hτ : side i = -σ := by
        rcases hσ with h | h <;> rcases (hside i).1 with h' | h' <;> simp [h, h'] at hσi ⊢
      have hre : |(i : ℂ).re| ≤ 1 / 8 := by
        have h' := (Complex.abs_re_le_norm (w - i)).trans
          (dist_eq_norm w (i : ℂ) ▸ (hidist w hw).le)
        rw [Complex.sub_re, abs_le] at h'
        have h2 := (hside i).2
        have := (hR (idx w hw)).2
        rw [hτ] at h2
        rw [abs_le]
        rcases hσ with h | h <;> rw [h] at h2 hσu <;> constructor <;> linarith
      rcases high_or_low i.2 hre with hlow | hhigh
      · exact Or.inl ((sideCoord_other hσ hτ (hnear e he).2).1
          (hlow e ((hnear e he).1.trans (by norm_num))))
      · have hall : ∀ e' ∈ s(α i (w, s), β i (w, s)),
            sideCoord (side i) e' = -sideCoord σ e' := fun e' he' =>
          (sideCoord_other hσ hτ (hnear e' he').2).2
            (hhigh e' ((hnear e' he').1.trans (by norm_num)))
        exact Or.inr ⟨hall e he, hall⟩
    have hnarrow : ∀ e ∈ s(α i (w, s), β i (w, s)),
        |(sideCoord (side i) e).re| ≤ 1 - triGauge (base e) := fun e he => by
      rcases hcmp e he with h | ⟨h, -⟩ <;> simpa [h] using htube e he
    rw [twin, (wings_eq (hnarrow _ (Sym2.mem_mk_left _ _))).2,
      (wings_eq (hnarrow _ (Sym2.mem_mk_right _ _))).1, Sym2.lift_mk]
    simp only [prodOp]
    rcases hcmp _ (Sym2.mem_mk_left _ _) with h | ⟨h, hall⟩
    · rcases hcmp _ (Sym2.mem_mk_right _ _) with h' | ⟨-, hall⟩
      · rw [h, h']
      · rw [hall _ (Sym2.mem_mk_left _ _), hall _ (Sym2.mem_mk_right _ _), neg_mul_neg]
    · rw [h, hall _ (Sym2.mem_mk_right _ _), neg_mul_neg]

/-! ### The index at a singular point -/

omit L in
/-- Scaled translates of the coordinates of the half-turn triangle keep orientation. -/
theorem rowsDet_straight (c u v : ℝ) (p : Fin 5 → Fin 4 → ℝ) :
    rowsDet (fun i => lift ![u + c * p i 0, v + c * p i 1, c * p i 2, c * p i 3]) =
      3 * c ^ 4 * rowsDet p := by
  have hT : (!![1, 1 / 3 + u, 1 / 3 + v, 1 / 3 - u - v, 0; 0, c, 0, -c, 0; 0, 0, c, -c, 0;
      0, c, c, c, 0; 0, 0, 0, 0, c] : Matrix (Fin 5) (Fin 5) ℝ).det = 3 * c ^ 4 := by
    simp [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [rowsDet, rowsDet, ← hT, mul_comm, ← Matrix.det_mul]
  congr 1
  ext i j
  have key : ∀ x : Fin 4 → ℝ, (Fin.cons 1 x : Fin 5 → ℝ) = ![1, x 0, x 1, x 2, x 3] := fun x => by
    ext l; fin_cases l <;> rfl
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five, lift_apply, key] <;> ring

omit L in
theorem continuous_smallCircle_time (q : ℂ) (δ : ℝ) : Continuous (Complex.smallCircle q δ) := by
  unfold Complex.smallCircle; fun_prop

/-- **The index** is half the turning of the pushes on small circles. -/
theorem IsBack.exists_index_turning (hb : IsBack L back) (hWf : W.faces.Finite)
    (hW : W.space = bigBox) {y : Fin L.ambientDim → ℝ} (hy : y ∈ L.singular) :
    ∃ c > (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) c, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (Complex.logChange fun t => turning L back (Complex.smallCircle (base (L.map y)) δ t, s)).im =
        4 * π * L.index y := by
  classical
  set q := base (L.map y) with hqdef
  obtain ⟨hyC, hyB⟩ := L.singular_interior hy
  have hmq : L.map y = planePt q :=
    eq_planePt (mem_inner_iff.1 (L.map_interior.mapsTo ⟨hyC, hyB⟩)).1
  have hq : triGauge q < 1 := triGauge_lt_of_mem_spots (Finset.mem_image_of_mem _ hy)
  have hev : ∀ᶠ w in 𝓝 q, triGauge w < 1 ∧ (w ∈ spots L → w = q) := by
    refine (continuous_triGauge.continuousAt.eventually (Iio_mem_nhds hq)).and ?_
    filter_upwards [((spots L).erase q).finite_toSet.isClosed.isOpen_compl.mem_nhds (x := q)
      (by simp)] with w hw hwS
    exact by_contra fun h => hw (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hwS⟩))
  obtain ⟨c₀, hc₀, hc₀sub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set c := min (c₀ / 3) (1 / 8) with hc
  have hcpos : 0 < c := lt_min (by linarith) (by norm_num)
  have hsq : ∀ w : ℂ, |w.re - q.re| ≤ c → |w.im - q.im| ≤ c →
      triGauge w < 1 ∧ (w ∈ spots L → w = q) := fun w h1 h2 => by
    refine hc₀sub w (mem_ball.2 ?_)
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im]
    linarith [min_le_left (c₀ / 3) (1 / 8)]
  have hball : ∀ w : ℂ, dist w q ≤ c → triGauge w < 1 ∧ (w ∈ spots L → w = q) := fun w hw => by
    rw [dist_eq_norm] at hw
    exact hsq w (by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hw)
      (by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hw)
  let O : Set (Fin 4 → ℝ) := {e | |(base e).re - q.re| < c ∧ |(base e).im - q.im| < c ∧
    |(across e).re| < c ∧ |(across e).im| < c}
  have hO : IsOpen O := by
    show IsOpen ({e : Fin 4 → ℝ | |(base e).re - q.re| < c} ∩ ({e | |(base e).im - q.im| < c} ∩
      ({e | |(across e).re| < c} ∩ {e | |(across e).im| < c})))
    refine ((isOpen_lt ?_ continuous_const).inter ((isOpen_lt ?_ continuous_const).inter
      ((isOpen_lt ?_ continuous_const).inter (isOpen_lt ?_ continuous_const))))
    exacts [((Complex.continuous_re.comp continuous_base).sub continuous_const).abs,
      ((Complex.continuous_im.comp continuous_base).sub continuous_const).abs,
      (Complex.continuous_re.comp continuous_across).abs,
      (Complex.continuous_im.comp continuous_across).abs]
  have hring : ∀ (δ : ℝ), 0 < δ → δ ≤ c → ∀ w : ℂ, δ ≤ ‖w - q‖ → ‖w - q‖ ≤ c →
      triGauge w < 1 ∧ w ∉ spots L := fun δ hδ _ w h1 h2 =>
    have h := hball w (by rwa [dist_eq_norm])
    ⟨h.1, fun hS => by rw [h.2 hS, sub_self, norm_zero] at h1; linarith⟩
  -- the turning is the same on every small circle
  have hannulus : ∀ δ ∈ Ioc (0 : ℝ) c, ∃ ε > (0 : ℝ),
      ContinuousOn (turning L back) ({w | δ ≤ ‖w - q‖ ∧ ‖w - q‖ ≤ c} ×ˢ Ioc 0 ε) ∧
        ∀ z ∈ {w | δ ≤ ‖w - q‖ ∧ ‖w - q‖ ≤ c} ×ˢ Ioc (0 : ℝ) ε, turning L back z ≠ 0 := by
    intro δ hδ
    have hA : IsCompact {w : ℂ | δ ≤ ‖w - q‖ ∧ ‖w - q‖ ≤ c} :=
      (isCompact_closedBall q c).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
        fun w hw => mem_closedBall.2 ((dist_eq_norm w q).trans_le hw.2)
    obtain ⟨ε, hε, h1, h2, -⟩ := hb.exists_turning hA (fun w hw => hring δ hδ.1 hδ.2 w hw.1 hw.2)
      isOpen_univ fun _ _ => trivial
    exact ⟨ε, hε, h1, h2⟩
  have hsame : ∀ (δ : ℝ) (ε : ℝ), 0 < δ → δ ≤ c →
      ContinuousOn (turning L back) ({w | δ ≤ ‖w - q‖ ∧ ‖w - q‖ ≤ c} ×ˢ Ioc 0 ε) →
      (∀ z ∈ {w | δ ≤ ‖w - q‖ ∧ ‖w - q‖ ≤ c} ×ˢ Ioc (0 : ℝ) ε, turning L back z ≠ 0) →
      ∀ r ∈ Icc δ c, ∀ r' ∈ Icc δ c, ∀ s ∈ Ioc (0 : ℝ) ε, ∀ s' ∈ Ioc (0 : ℝ) ε,
        Complex.logChange (fun t => turning L back (Complex.smallCircle q r t, s)) =
          Complex.logChange (fun t => turning L back (Complex.smallCircle q r' t, s')) := by
    intro δ ε hδ _ hF h0 r hr r' hr' s hs s' hs'
    let R : unitInterval → ℝ := fun u => (1 - (u : ℝ)) * r + u * r'
    let S : unitInterval → ℝ := fun u => (1 - (u : ℝ)) * s + u * s'
    have hmem : ∀ p : unitInterval × unitInterval,
        ((Complex.smallCircle q (R p.1) p.2, S p.1) : ℂ × ℝ) ∈
        {w | δ ≤ ‖w - q‖ ∧ ‖w - q‖ ≤ c} ×ˢ Ioc (0 : ℝ) ε := fun p => by
      have hR : R p.1 ∈ Icc δ c := convex_Icc δ c hr hr' (by linarith [p.1.2.2]) p.1.2.1 (by ring)
      have hS : S p.1 ∈ Ioc (0 : ℝ) ε :=
        convex_Ioc 0 ε hs hs' (by linarith [p.1.2.2]) p.1.2.1 (by ring)
      refine ⟨?_, hS⟩
      rw [mem_ofPred_eq, Complex.norm_smallCircle_sub q (hδ.le.trans hR.1)]
      exact hR
    have hcircle : Continuous fun p : unitInterval × unitInterval =>
        Complex.smallCircle q (R p.1) p.2 :=
      Complex.continuous_smallCircle.comp (continuous_const.prodMk
        ((show Continuous fun p : unitInterval × unitInterval => R p.1 by fun_prop).prodMk
          continuous_snd))
    have := Complex.logChange_eq_of_loops
      (G := fun p : unitInterval × unitInterval =>
        turning L back (Complex.smallCircle q (R p.1) p.2, S p.1))
      (hF.comp_continuous (hcircle.prodMk (by fun_prop)) hmem) (fun p => h0 _ (hmem p))
      fun u => by rw [Complex.smallCircle_zero_eq_one]
    simpa [R, S] using this
  obtain ⟨ε₁, hε₁, hF₁, h₁⟩ := hannulus c ⟨hcpos, le_rfl⟩
  set n := (Complex.logChange fun t => turning L back (Complex.smallCircle q c t, ε₁)).im
  have hconst : ∀ δ ∈ Ioc (0 : ℝ) c, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (Complex.logChange fun t => turning L back (Complex.smallCircle q δ t, s)).im = n := by
    intro δ hδ
    obtain ⟨ε, hε, hF, h0⟩ := hannulus δ hδ
    filter_upwards [Ioc_mem_nhdsGT (lt_min hε hε₁)] with s hs
    rw [hsame δ ε hδ.1 hδ.2 hF h0 δ ⟨le_rfl, hδ.2⟩ c ⟨hδ.2, le_rfl⟩ s
      ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩,
      hsame c ε₁ hcpos le_rfl hF₁ h₁ c ⟨le_rfl, le_rfl⟩ c ⟨le_rfl, le_rfl⟩ s
      ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ ε₁ ⟨hε₁, le_rfl⟩]
  -- in a straight chart the pairs have that index
  suffices hidx : HasIndexAt (euclideanOrientation W) polyhedron L.surface.space
      (L.surface.boundary 2).space L.map L.pair L.singular y (n / (4 * π)) by
    have honly : ∀ z ∈ L.surface.space, L.map z = L.map y → z = y := fun z hz e => by
      refine L.map_interior.injOn ⟨hz, fun hB => ?_⟩ ⟨hyC, hyB⟩ e
      exact (L.map_boundary hB).2 (inner_subset_discPoints
        (e.symm ▸ L.map_interior.mapsTo ⟨hyC, hyB⟩))
    have hX : MapsTo L.map L.surface.space polyhedron := fun z hz => by
      by_cases hB : z ∈ (L.surface.boundary 2).space
      · exact (L.map_boundary hB).1
      · exact Or.inl (L.map_interior.mapsTo ⟨hz, hB⟩).1
    have := GleamIndex.index_eq (isCompact_space_of_finite_faces L.map_isPL.1) (continuousOn_map L)
      honly hX L.isPushOffAt hidx (L.hasIndexAt y hy)
    refine ⟨c, hcpos, fun δ hδ => (hconst δ hδ).mono fun s hs => hs.trans ?_⟩
    rw [← this]
    field_simp
  let straight : Across := ⟨![1, 0], ![0, 1], 0, by simp, fun l => by fin_cases l <;> simp,
    fun l => by fin_cases l <;> simp, Or.inl rfl⟩
  set g := straight.chart c q.re q.im with hgdef
  have hgeq : ∀ p, g p = lift ![q.re + c * p 0, q.im + c * p 1, c * p 2, c * p 3] := fun p => by
    simp [hgdef, Across.chart, Across.coord, straight]
  have hPL := straight.isPLEmbeddingOn_chart hcpos.ne' q.re q.im
  obtain ⟨hb1, hb2⟩ := triGauge_bounds q
  have hbox : g '' Icc (-1) 1 ⊆ W.space := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hW]
    exact straight.chart_mem_bigBox hcpos (min_le_right _ _) (by linarith) (by linarith) hp
  have hcb : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, ∀ l, |c * p l| ≤ c := fun p hp l => by
    rw [abs_mul, abs_of_pos hcpos]
    exact mul_le_of_le_one_right hcpos.le (abs_le.2 ⟨hp.1 l, hp.2 l⟩)
  let inv : (Fin 4 → ℝ) → Fin 4 → ℝ := fun e =>
    ![((base e).re - q.re) / c, ((base e).im - q.im) / c, (across e).re / c, (across e).im / c]
  have hginv : ∀ e, g (inv e) = e := fun e => by
    rw [hgeq]
    simp [inv, mul_div_cancel₀ _ hcpos.ne', lift_base_across]
  have hinvc : ∀ e ∈ O, inv e ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
    rintro e ⟨a0, a1, a2, a3⟩
    have key : ∀ l, |inv e l| ≤ 1 := fun l => by
      fin_cases l <;> simp [inv, abs_div, abs_of_pos hcpos, div_le_one hcpos] <;> linarith
    exact ⟨fun l => (abs_le.1 (key l)).1, fun l => (abs_le.1 (key l)).2⟩
  let N : Set (Fin L.ambientDim → ℝ) := {z | z ∈ L.surface.space ∧
    |(base (L.map z)).re - q.re| ≤ c ∧ |(base (L.map z)).im - q.im| ≤ c}
  have hNB : ∀ z ∈ N, z ∉ (L.surface.boundary 2).space := fun z ⟨_, h1, h2⟩ hB => by
    have hlt := (hsq _ h1 h2).1
    rcases base_of_mem_polyhedron (L.map_boundary hB).1 with h | ⟨h, -⟩
    · exact hlt.ne h
    · exact (L.map_boundary hB).2 (inner_subset_discPoints (mem_inner_iff.2 ⟨h, hlt⟩))
  have hNin : ∀ z ∈ N, L.map z = planePt (base (L.map z)) ∧ back (base (L.map z)) = z :=
    fun z hz => ⟨eq_planePt (mem_inner_iff.1 (L.map_interior.mapsTo ⟨hz.1, hNB z hz⟩)).1,
      hb.back_map z hz.1 (hNB z hz)⟩
  have hg0 : g 0 = L.map y := by rw [hgeq, hmq]; simp [planePt]
  refine ⟨g, N, 1 / 2, ⟨hPL, hbox, ?_, hg0, fun z hz => hz.1, ?_, ?_, fun z hz => ?_, ?_⟩,
    isPositiveCube_of_rowsDet hWf hPL hbox (r := 3 * c ^ 4) (by positivity) fun p => ?_,
    ⟨by norm_num, by norm_num⟩, fun z hz => ⟨hNB z hz, fun hzS => ?_⟩, fun u hu => ?_,
    fun r hr => ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1
      (hg0 ▸ mem_interior_image_cube (Module.finrank_fin_fun ℝ) hPL))
  · have hcont : ContinuousWithinAt (fun z => base (L.map z)) L.surface.space y :=
      (continuous_base.comp_continuousOn (continuousOn_map L)) y hyC
    filter_upwards [self_mem_nhdsWithin, hcont.eventually (Metric.closedBall_mem_nhds q hcpos)]
      with z hz hd
    rw [dist_eq_norm] at hd
    exact ⟨hz, by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hd,
      by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hd⟩
  · exact fun z hz z' hz' e => L.map_interior.injOn ⟨hz.1, hNB z hz⟩ ⟨hz'.1, hNB z' hz'⟩ e
  · refine ⟨![((base (L.map z)).re - q.re) / c, ((base (L.map z)).im - q.im) / c, 0, 0], ?_,
      by simp [normalCoord, Complex.ext_iff], ?_⟩
    · have key : ∀ l, |(![((base (L.map z)).re - q.re) / c, ((base (L.map z)).im - q.im) / c,
          0, 0] : Fin 4 → ℝ) l| ≤ 1 := fun l => by
        fin_cases l <;> simp [abs_div, abs_of_pos hcpos, div_le_one hcpos, hz.2.1, hz.2.2]
      exact ⟨fun l => (abs_le.1 (key l)).1, fun l => (abs_le.1 (key l)).2⟩
    · rw [hgeq]
      conv_rhs => rw [(hNin z hz).1]
      simp [planePt, mul_div_cancel₀ _ hcpos.ne']
  · intro p hp hX
    rw [hgeq] at hX
    have hlt := (hsq ⟨q.re + c * p 0, q.im + c * p 1⟩ (by simpa using hcb p hp 0)
      (by simpa using hcb p hp 1)).1
    rcases base_of_mem_polyhedron hX with h | ⟨h, -⟩
    · rw [base_lift] at h
      exact absurd h (by simpa using hlt.ne)
    · rw [across_lift] at h
      simpa [hcpos.ne'] using congrArg Complex.im h
  · rw [← rowsDet_straight c q.re q.im p]
    simp only [hgeq]
  · have hw := (hsq _ hz.2.1 hz.2.2).2 (Finset.mem_image_of_mem _ hzS)
    rw [← (hNin z hz).2, ← hb.back_map y hyC hyB, hw]
  · rw [mem_closedBall, dist_zero_right] at hu
    set w : ℂ := ⟨q.re + c * u.re, q.im + c * u.im⟩ with hw
    have h1 : |w.re - q.re| ≤ c ∧ |w.im - q.im| ≤ c := by
      simp only [w, add_sub_cancel_left, abs_mul, abs_of_pos hcpos]
      exact ⟨mul_le_of_le_one_right hcpos.le
          ((Complex.abs_re_le_norm _).trans (hu.trans (by norm_num))),
        mul_le_of_le_one_right hcpos.le
          ((Complex.abs_im_le_norm _).trans (hu.trans (by norm_num)))⟩
    obtain ⟨hC', hf', -⟩ := hb.mapsBack w (hsq w h1.1 h1.2).1.le
    refine ⟨back w, ⟨hC', by rw [hf', base_planePt]; exact h1.1,
      by rw [hf', base_planePt]; exact h1.2⟩, ?_⟩
    rw [hf', hgeq]
    simp [planePt, w]
  -- the circle of radius `r`
  have hδ : c * r ∈ Ioc (0 : ℝ) c :=
    ⟨mul_pos hcpos hr.1, mul_le_of_le_one_right hcpos.le (hr.2.trans (by norm_num))⟩
  have hcircq : ∀ t : unitInterval, ‖Complex.smallCircle q (c * r) t - q‖ = c * r := fun t =>
    Complex.norm_smallCircle_sub q hδ.1.le t
  have hA : IsCompact (range (Complex.smallCircle q (c * r))) :=
    isCompact_range (continuous_smallCircle_time q _)
  obtain ⟨ε, hε, hFc, hF0, hmem, hloc⟩ := hb.exists_turning
    (O := O ∩ {e | ‖across e‖ < c}) hA
    (by rintro _ ⟨t, rfl⟩; exact hring _ hδ.1 hδ.2 _ (hcircq t).ge ((hcircq t).trans_le hδ.2))
    (hO.inter (isOpen_lt continuous_across.norm continuous_const)) (by
      rintro _ ⟨t, rfl⟩
      have hn := (hcircq t).trans_le (mul_le_mul_of_nonneg_left hr.2 hcpos.le)
      refine ⟨⟨?_, ?_, by simp [across_planePt, hcpos], by simp [across_planePt, hcpos]⟩,
        by simp [across_planePt, hcpos]⟩ <;> rw [base_planePt]
      · rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans_lt (hn.trans_lt (by linarith))
      · rw [← Complex.sub_im]
        exact (Complex.abs_im_le_norm _).trans_lt (hn.trans_lt (by linarith)))
  filter_upwards [hconst _ hδ, Ioc_mem_nhdsGT hε] with s hs hsε
  set γ := Complex.smallCircle q (c * r) with hγdef
  obtain ⟨a', b', ha', hb'', hab'⟩ := Sym2.exists_continuousOn_labels
    (P := fun t : unitInterval => L.pair (back (γ t)) s) fun t => by
      obtain ⟨M, hM, α, β, hα, hβ, hP⟩ := hloc (γ t) (mem_range_self t)
      have hmaps : MapsTo (fun u : unitInterval => ((γ u, s) : ℂ × ℝ)) (γ ⁻¹' M) (M ×ˢ Ioc 0 ε) :=
        fun u hu => ⟨hu, hsε⟩
      refine ⟨γ ⁻¹' M, ?_, fun u => α (γ u, s), fun u => β (γ u, s), ?_, ?_,
        fun u hu => hP (γ u) hu s hsε⟩
      · exact (tendsto_nhdsWithin_iff.2 ⟨(continuous_smallCircle_time q (c * r)).tendsto t,
          Eventually.of_forall fun u => mem_range_self u⟩) hM
      · exact hα.comp
          (((continuous_smallCircle_time q (c * r)).prodMk continuous_const)).continuousOn hmaps
      · exact hβ.comp
          (((continuous_smallCircle_time q (c * r)).prodMk continuous_const)).continuousOn hmaps
  have hin : ∀ (t : unitInterval), ∀ e ∈ s(a' t, b' t),
      inv e ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g (inv e) = e ∧
      across e ≠ 0 := fun t e he => by
    obtain ⟨⟨h1, -⟩, -, h3⟩ := hmem _ (mem_range_self t) s hsε e
      (show e ∈ L.pair (back (γ t)) s from (hab' t).symm ▸ he)
    exact ⟨hinvc e h1, hginv e, h3⟩
  have hprod : ∀ t, turning L back (γ t, s) = across (a' t) * across (b' t) := fun t => by
    simp only [turning]
    rw [show L.pair (back (γ t)) s = s(a' t, b' t) from hab' t]
    rfl
  have hFt : Continuous fun t : unitInterval => turning L back (γ t, s) := by
    simp only [hprod]
    exact (continuous_across.comp ha').mul (continuous_across.comp hb'')
  have hF0t : ∀ t : unitInterval, turning L back (γ t, s) ≠ 0 := fun t =>
    hF0 _ ⟨mem_range_self t, hsε⟩
  obtain ⟨ℓ, hℓ, hexp⟩ := Complex.exists_continuous_log_of_ne_zero hFt hF0t
  rw [Complex.logChange_eq hℓ hexp, Complex.sub_im] at hs
  let P : ℝ → unitInterval := fun t => Set.projIcc 0 1 zero_le_one t
  have hPc : Continuous P := continuous_projIcc
  have hPt : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), P t = ⟨t, ht⟩ := fun t ht => projIcc_of_mem _ ht
  have hinvcont : Continuous inv := by
    refine continuous_pi fun l => ?_
    fin_cases l <;> simp [inv]
    · exact ((Complex.continuous_re.comp continuous_base).sub continuous_const).div_const _
    · exact ((Complex.continuous_im.comp continuous_base).sub continuous_const).div_const _
    · exact (Complex.continuous_re.comp continuous_across).div_const _
    · exact (Complex.continuous_im.comp continuous_across).div_const _
  refine ⟨fun t => back (γ (P t)), fun t => inv (a' (P t)), fun t => inv (b' (P t)),
    fun t => (ℓ (P t)).im, ((hinvcont.comp ha').comp hPc).continuousOn,
    ((hinvcont.comp hb'').comp hPc).continuousOn,
    ((Complex.continuous_im.comp hℓ).comp hPc).continuousOn, ?_, fun t ht => ?_⟩
  · simp only [hPt 1 ⟨zero_le_one, le_rfl⟩, hPt 0 ⟨le_rfl, zero_le_one⟩]
    rw [show (⟨1, _⟩ : unitInterval) = 1 from rfl, show (⟨0, _⟩ : unitInterval) = 0 from rfl, hs]
    field_simp
  simp only [hPt t ht]
  set u : unitInterval := ⟨t, ht⟩
  have hlt := (hcircq u).trans_le hδ.2
  have hgw := (hring _ hδ.1 hδ.2 _ (hcircq u).ge hlt).1
  obtain ⟨hCu, hfu, -⟩ := hb.mapsBack _ hgw.le
  obtain ⟨hia, hga, haa⟩ := hin u _ (Sym2.mem_mk_left _ _)
  obtain ⟨hib, hgb, hbb⟩ := hin u _ (Sym2.mem_mk_right _ _)
  have hN' : ∀ e, normalCoord (inv e) = (c⁻¹ : ℝ) * across e := fun e => by
    apply Complex.ext <;> simp [normalCoord, inv] <;> field_simp
  refine ⟨⟨hCu, ?_, ?_⟩, ?_, hia, hib, ?_, ?_, ?_⟩
  · rw [hfu, base_planePt, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hlt
  · rw [hfu, base_planePt, ← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hlt
  · rw [hfu, hgeq]
    have e : γ u = (⟨q.re + c * (r * Real.cos (2 * π * t)),
        q.im + c * (r * Real.sin (2 * π * t))⟩ : ℂ) := by
      apply Complex.ext <;>
        simp [γ, u, Complex.smallCircle, Complex.exp_re, Complex.exp_im] <;> ring
    simp [e, planePt]
  · rw [hga, hgb]; exact hab' u
  · rw [hN', hN']
    exact mul_ne_zero (mul_ne_zero (by simp [hcpos.ne']) haa)
      (mul_ne_zero (by simp [hcpos.ne']) hbb)
  · have e : normalCoord (inv (a' u)) * normalCoord (inv (b' u)) =
        ((c⁻¹ * c⁻¹ : ℝ) : ℂ) * turning L back (γ u, s) := by
      rw [hN', hN', hprod]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hexp u,
      Complex.norm_exp]
    conv_lhs => rw [← Complex.re_add_im (ℓ u), Complex.exp_add]
    push_cast
    ring

/-! ### The gleam -/

omit L in
/-- The direction of the half `i` of the loops at a time: the right half runs from bottom to top,
the left one back. -/
def dir (i : Fin 2) (t : unitInterval) : ℂ :=
  Complex.exp ((π * ((t : ℝ) - 1 / 2 + (i : ℕ)) : ℝ) * Complex.I)

omit L in
/-- The half `i` of the loop of triGauge `ρ`. -/
def loop (ρ : ℝ) (i : Fin 2) (t : unitInterval) : ℂ :=
  (ρ / triGauge (dir i t)) • dir i t

omit L in
theorem dir_ne_zero (i : Fin 2) (t : unitInterval) : dir i t ≠ 0 :=
  Complex.exp_ne_zero _

omit L in
theorem triGauge_loop {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin 2) (t : unitInterval) :
    triGauge (loop ρ i t) = ρ := by
  rw [loop, triGauge_smul (div_nonneg hρ (triGauge_nonneg _)),
    div_mul_cancel₀ _ (triGauge_pos (dir_ne_zero i t)).ne']

omit L in
theorem continuous_loop (i : Fin 2) : Continuous fun p : ℝ × unitInterval => loop p.1 i p.2 := by
  have hd : Continuous fun p : ℝ × unitInterval => dir i p.2 := by unfold dir; fun_prop
  unfold loop
  exact (continuous_fst.div (continuous_triGauge.comp hd)
    fun p => (triGauge_pos (dir_ne_zero i p.2)).ne').smul hd

omit L in
/-- The two halves run from the bottom to the top and back. -/
theorem loop_ends (ρ : ℝ) :
    loop ρ 0 0 = (⟨0, -(ρ / 3)⟩ : ℂ) ∧ loop ρ 0 1 = (⟨0, ρ / 3⟩ : ℂ) ∧
      loop ρ 1 0 = loop ρ 0 1 ∧ loop ρ 1 1 = loop ρ 0 0 := by
  have hb : dir 0 0 = -Complex.I := by
    simp only [dir]
    norm_num
    rw [show -((π : ℂ) * (1 / 2) * Complex.I) = (-π / 2 : ℂ) * Complex.I by ring,
      Complex.exp_neg_pi_div_two_mul_I]
  have ht : dir 0 1 = Complex.I := by
    simp only [dir]
    norm_num
    rw [show (π : ℂ) * (1 / 2) * Complex.I = (π / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have h10 : dir 1 0 = dir 0 1 := by simp [dir]; ring_nf
  have h11 : dir 1 1 = dir 0 0 := by
    have : ((π * ((1 : ℝ) - 1 / 2 + 1) : ℝ) : ℂ) * Complex.I =
        ((π * ((0 : ℝ) - 1 / 2 + 0) : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by
      push_cast; ring
    simp only [dir, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, Set.Icc.coe_one,
      Set.Icc.coe_zero, this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hgb : triGauge (-Complex.I) = 3 := by simp [triGauge]
  have hgt : triGauge Complex.I = 3 := by simp [triGauge]
  refine ⟨?_, ?_, by rw [loop, loop, h10], by rw [loop, loop, h11]⟩
  · rw [loop, hb, hgb]; apply Complex.ext <;> simp
  · rw [loop, ht, hgt]; apply Complex.ext <;> simp

omit L in
/-- On its half a loop stays on one side of the vertical axis. -/
theorem loop_side {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin 2) (t : unitInterval) :
    0 ≤ (if i = 0 then (1 : ℝ) else -1) * (loop ρ i t).re := by
  have h0 : 0 ≤ ρ / triGauge (dir i t) := div_nonneg hρ (triGauge_nonneg _)
  have hre : (dir i t).re = Real.cos (π * ((t : ℝ) - 1 / 2 + (i : ℕ))) :=
    Complex.exp_ofReal_mul_I_re _
  simp only [loop, Complex.smul_re, smul_eq_mul, hre]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · simp only [Fin.val_zero, Nat.cast_zero, add_zero, ↓reduceIte, one_mul]
    exact mul_nonneg h0 (Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, t.2.1], by nlinarith [Real.pi_pos, t.2.2]⟩)
  · simp only [Fin.val_one, Nat.cast_one]
    rw [if_neg (by decide), neg_one_mul, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.cos_nonpos_of_pi_div_two_le_of_le
      (by nlinarith [Real.pi_pos, t.2.1]) (by nlinarith [Real.pi_pos, t.2.2]))

omit L in
/-- The loop winds once about every point it goes round. -/
theorem sum_logChange_loop_sub {ρ : ℝ} (hρ : 0 < ρ) {q : ℂ} (hq : triGauge q < ρ) :
    ∑ i, Complex.logChange (fun t => loop ρ i t - q) = 2 * π * Complex.I := by
  have hne : ∀ (i : Fin 2) (u t : unitInterval), loop ρ i t - (u : ℝ) • q ≠ 0 := fun i u t h => by
    have h1 := congrArg triGauge (sub_eq_zero.1 h)
    rw [triGauge_loop hρ.le, triGauge_smul u.2.1] at h1
    nlinarith [u.2.1, u.2.2, triGauge_nonneg q]
  have hc : ∀ i : Fin 2, Continuous fun p : unitInterval × unitInterval =>
      loop ρ i p.2 - (p.1 : ℝ) • q := fun i =>
    ((continuous_loop i).comp (continuous_const.prodMk continuous_snd)).sub (by fun_prop)
  have hb := fun i => Complex.logChange_boundary (hc i) fun p => hne i p.1 p.2
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_smul, sub_zero, one_smul] at hb
  obtain ⟨-, -, e1, e2⟩ := loop_ends ρ
  have h0 := hb 0
  have h1 := hb 1
  rw [e1, e2] at h1
  have hone : ∀ i : Fin 2, Complex.logChange (fun t => loop ρ i t) = π * Complex.I +
      ((Real.log (ρ / triGauge (dir i 1)) : ℂ) -
        (Real.log (ρ / triGauge (dir i 0)) : ℂ)) := fun i => by
    have hpos : ∀ t : unitInterval, 0 < ρ / triGauge (dir i t) := fun t =>
      div_pos hρ (triGauge_pos (dir_ne_zero i t))
    rw [Complex.logChange_eq (ℓ := fun t : unitInterval => (Real.log (ρ / triGauge (dir i t)) : ℂ) +
      ((π * ((t : ℝ) - 1 / 2 + (i : ℕ)) : ℝ) : ℂ) * Complex.I) ?_ fun t => ?_]
    · simp; ring
    · have hd : Continuous fun t : unitInterval => dir i t := by unfold dir; fun_prop
      refine (Complex.continuous_ofReal.comp ((continuous_const.div (continuous_triGauge.comp hd)
        fun t => (triGauge_pos (dir_ne_zero i t)).ne').log fun t => (hpos t).ne')).add (by fun_prop)
    · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hpos t), loop, Complex.real_smul]
      rfl
  have hd10 : triGauge (dir 1 0) = triGauge (dir 0 1) ∧
      triGauge (dir 1 1) = triGauge (dir 0 0) := by
    constructor
    all_goals
      congr 1
      simp only [dir, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, Set.Icc.coe_one,
        Set.Icc.coe_zero]
    · congr 1; push_cast; ring
    · rw [show ((π * ((1 : ℝ) - 1 / 2 + 1) : ℝ) : ℂ) * Complex.I =
        ((π * ((0 : ℝ) - 1 / 2 + 0) : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [Fin.sum_univ_two]
  have s0 := hone 0
  have s1 := hone 1
  rw [hd10.1, hd10.2] at s1
  linear_combination h0 + h1 + s0 + s1

/-- Along a half of the boundary loop the turning differs from that of a side by its ratio. -/
theorem logChange_half {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s ε : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) ε) {A : Set ℂ}
    (hgood : ∀ w ∈ A, ∀ e ∈ L.pair (back w) s, across e ≠ 0)
    (hloc : ∀ w ∈ A, ∃ N ∈ 𝓝[A] w, ∃ α β : ℂ × ℝ → Fin 4 → ℝ,
      ContinuousOn α (N ×ˢ Ioc 0 ε) ∧ ContinuousOn β (N ×ˢ Ioc 0 ε) ∧
        ∀ z ∈ N, ∀ s ∈ Ioc (0 : ℝ) ε, L.pair (back z) s = s(α (z, s), β (z, s)))
    {γ : unitInterval → ℂ} (hγ : Continuous γ) (hγA : ∀ t, γ t ∈ A) {G : ℂ → ℂ}
    (hG : ∀ t, G (γ t) = Sym2.lift (prodOp (sideCoord σ)) (L.pair (back (γ t)) s)) :
    Complex.logChange (fun t => G (γ t)) =
      Complex.logChange (fun t => turning L back (γ t, s)) +
        (Sym2.lift (sumOp (sideRatio σ)) (L.pair (back (γ 1)) s) -
          Sym2.lift (sumOp (sideRatio σ)) (L.pair (back (γ 0)) s)) := by
  obtain ⟨a, b, ha, hb', hab⟩ := Sym2.exists_continuousOn_labels
    (P := fun t : unitInterval => L.pair (back (γ t)) s) fun t => by
      obtain ⟨M, hM, α, β, hα, hβ, hP⟩ := hloc (γ t) (hγA t)
      have hm : MapsTo (fun u : unitInterval => ((γ u, s) : ℂ × ℝ)) (γ ⁻¹' M) (M ×ˢ Ioc 0 ε) :=
        fun u hu => ⟨hu, hs⟩
      refine ⟨γ ⁻¹' M, ?_, fun u => α (γ u, s), fun u => β (γ u, s),
        hα.comp (hγ.prodMk continuous_const).continuousOn hm,
        hβ.comp (hγ.prodMk continuous_const).continuousOn hm, fun u hu => hP (γ u) hu s hs⟩
      exact (tendsto_nhdsWithin_iff.2 ⟨hγ.tendsto t, Eventually.of_forall hγA⟩) hM
  have hne : ∀ t, across (a t) ≠ 0 ∧ across (b t) ≠ 0 := fun t =>
    ⟨hgood _ (hγA t) _ (show a t ∈ L.pair (back (γ t)) s from (hab t).symm ▸ Sym2.mem_mk_left _ _),
      hgood _ (hγA t) _
        (show b t ∈ L.pair (back (γ t)) s from (hab t).symm ▸ Sym2.mem_mk_right _ _)⟩
  have hpair : ∀ t, L.pair (back (γ t)) s = s(a t, b t) := hab
  have hac : Continuous fun t => sideRatio σ (a t) + sideRatio σ (b t) :=
    ((continuousOn_sideRatio hσ).comp_continuous ha fun t => (hne t).1).add
      ((continuousOn_sideRatio hσ).comp_continuous hb' fun t => (hne t).2)
  have hF : (fun t => turning L back (γ t, s)) = fun t => across (a t) * across (b t) :=
    funext fun t => by simp only [turning, hpair t, Sym2.lift_mk, prodOp]
  have hG' : (fun t => G (γ t)) = fun t => across (a t) * across (b t) *
      Complex.exp (sideRatio σ (a t) + sideRatio σ (b t)) := funext fun t => by
    rw [hG t, hpair t, Sym2.lift_mk]
    simp only [prodOp]
    rw [sideCoord_eq_mul_exp hσ (hne t).1, sideCoord_eq_mul_exp hσ (hne t).2, Complex.exp_add]
    ring
  rw [hG', hF, Complex.logChange_mul (γ := fun t => across (a t) * across (b t))
    ((continuous_across.comp ha).mul (continuous_across.comp hb'))
    (fun t => mul_ne_zero (hne t).1 (hne t).2) hac.cexp fun t => Complex.exp_ne_zero _,
    Complex.logChange_exp hac, hpair 1, hpair 0]
  rfl

omit L in
/-- The projection of the plane less the spots away from the discs of radius `δ` about them. -/
def awayFromSpots (S : Finset ℂ) (δ : ℝ) (z : ℂ) : ℂ :=
  z + ∑ q ∈ S, (max (δ / ‖z - q‖) 1 - 1) • (z - q)

omit L in
theorem continuousOn_awayFromSpots (S : Finset ℂ) (δ : ℝ) :
    ContinuousOn (awayFromSpots S δ) ((S : Set ℂ)ᶜ) := by
  refine continuousOn_id.add (continuousOn_finsetSum _ fun q hq => ?_)
  refine ContinuousOn.smul (ContinuousOn.sub (ContinuousOn.sup (continuousOn_const.div
    (continuousOn_id.sub continuousOn_const).norm fun z hz => ?_) continuousOn_const)
    continuousOn_const) (continuousOn_id.sub continuousOn_const)
  simp only [Pi.sub_apply, id, norm_ne_zero_iff, sub_ne_zero]
  exact fun h => hz (h ▸ Finset.mem_coe.2 hq)

omit L in
/-- A point near a spot is projected to the circle, other points stay. -/
theorem awayFromSpots_spec {S : Finset ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → 2 * δ ≤ ‖q - q'‖) {z : ℂ} (hz : z ∉ (S : Set ℂ)) :
    (∀ q ∈ S, ‖z - q‖ < δ → awayFromSpots S δ z = q + (δ / ‖z - q‖ : ℝ) • (z - q)) ∧
      ((∀ q ∈ S, δ ≤ ‖z - q‖) → awayFromSpots S δ z = z) := by
  have hfar : ∀ q ∈ S, δ ≤ ‖z - q‖ → (max (δ / ‖z - q‖) 1 - 1) • (z - q) = 0 := fun q hq h => by
    rw [max_eq_right ((div_le_one (hδ.trans_le h)).2 h), sub_self, zero_smul]
  refine ⟨fun q hq h => ?_, fun h => ?_⟩
  · have hpos : 0 < ‖z - q‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hz (e ▸ Finset.mem_coe.2 hq))
    rw [awayFromSpots, Finset.sum_eq_single_of_mem q hq fun q' hq' hne => hfar q' hq' ?_,
      max_eq_left ((one_le_div hpos).2 h.le), sub_smul, one_smul]
    · abel
    · linarith [hsep q hq q' hq' hne.symm, norm_sub_le_norm_sub_add_norm_sub q z q',
        norm_sub_rev q z]
  · rw [awayFromSpots, Finset.sum_eq_zero fun q hq => hfar q hq (h q hq), add_zero]

/-- **Every line field on the region of the half-turn triangle has gleam one half.** -/
theorem gleam_eq_half (hWf : W.faces.Finite) (hW : W.space = bigBox)
    (L : RegionLineField (euclideanOrientation W) polyhedron inner) : L.gleam = 1 / 2 := by
  classical
  obtain ⟨back, hbc, hbm, hbl⟩ := exists_back L
  have hb : IsBack L back := ⟨hbc, hbm, hbl⟩
  obtain ⟨η, hη, ε₁, hε₁, hcollar⟩ := hb.exists_collar
  set S := spots L
  choose c hc hcirc using fun (y : Fin L.ambientDim → ℝ) (hy : y ∈ L.singular) =>
    hb.exists_index_turning hWf hW hy
  -- a loop round all the spots, near the boundary
  obtain ⟨η', ⟨hη'0, hη'⟩, hη'S⟩ : ∃ η' : ℝ, η' ∈ Ioc 0 (min η (1 / 4)) ∧
      ∀ q ∈ S, triGauge q < 1 - η' :=
    (Filter.Eventually.and (Ioc_mem_nhdsGT (lt_min hη (by norm_num)) :
      ∀ᶠ η' in 𝓝[>] (0 : ℝ), η' ∈ Ioc 0 (min η (1 / 4))) ((eventually_all_finset S).2 fun q hq =>
        Filter.Eventually.mono (Ioo_mem_nhdsGT (sub_pos.2 (triGauge_lt_of_mem_spots hq)) :
          ∀ᶠ η' in 𝓝[>] (0 : ℝ), η' ∈ Ioo 0 (1 - triGauge q)) fun η' h => by linarith [h.2])).exists
  set ρ := 1 - η' with hρdef
  have hρ : 3 / 4 ≤ ρ ∧ ρ < 1 := by
    constructor <;> linarith [hη'.trans (min_le_right _ _)]
  have hρ0 : 0 < ρ := by linarith
  -- discs about the spots
  obtain ⟨δ, hδ0, hδsep, hδin, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧
      (∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → 2 * δ ≤ ‖q - q'‖) ∧
      (∀ q ∈ S, ∀ z, ‖z - q‖ ≤ 2 * δ → triGauge z < ρ) ∧
      ∀ y (hy : y ∈ L.singular), δ ≤ c y hy := by
    have hsmall : ∀ {a : ℝ}, 0 < a → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ ≤ a := fun {a} ha =>
      Filter.Eventually.mono (Ioc_mem_nhdsGT (half_pos ha) :
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 (a / 2)) fun δ h => by linarith [h.2]
    refine (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ)
      (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ ?_))).exists
    · refine (eventually_all_finset S).2 fun q hq => (eventually_all_finset S).2 fun q' hq' => ?_
      rcases eq_or_ne q q' with h | h
      · exact Eventually.of_forall fun δ h' => absurd h h'
      · exact (hsmall (norm_pos_iff.2 (sub_ne_zero.2 h))).mono fun δ hδ _ => hδ
    · refine (eventually_all_finset S).2 fun q hq => ?_
      obtain ⟨a, ha, hasub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        ((isOpen_lt continuous_triGauge continuous_const).mem_nhds (hη'S q hq))
      exact (hsmall ha).mono fun δ hδ z hz => hasub (mem_closedBall_iff_norm.2 (hz.trans hδ))
    · exact Filter.Eventually.mono ((eventually_all_finset L.singular).2 fun y hy =>
        show ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ h : y ∈ L.singular, δ ≤ c y h from
          Filter.Eventually.mono (Ioc_mem_nhdsGT (hc y hy) :
            ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 (c y hy)) fun δ h _ => h.2)
        fun δ h y hy => h y hy hy
  -- where the pushes are controlled
  set U := {w : ℂ | triGauge w ≤ 1 - η' / 2}
  let A : Set ℂ := U ∩ {w | ∀ q ∈ S, δ ≤ ‖w - q‖}
  have hA : IsCompact A := (isCompact_triGauge_le _).inter_right (by
    rw [show {w : ℂ | ∀ q ∈ S, δ ≤ ‖w - q‖} = ⋂ q ∈ S, {w | δ ≤ ‖w - q‖} by ext; simp]
    exact isClosed_biInter fun q _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAin : ∀ w ∈ A, triGauge w < 1 ∧ w ∉ spots L := fun w hw => by
    refine ⟨lt_of_le_of_lt hw.1 (by linarith), fun hS => ?_⟩
    have := hw.2 w hS
    rw [sub_self, norm_zero] at this
    linarith
  obtain ⟨ε₂, hε₂, hFc, hF0, -, -⟩ := hb.exists_turning hA hAin isOpen_univ fun _ _ => trivial
  let B : Set ℂ := {w | triGauge w = ρ}
  have hB : IsCompact B := (isCompact_triGauge_le ρ).of_isClosed_subset
    (isClosed_eq continuous_triGauge continuous_const) fun w hw => (show triGauge w = ρ from hw).le
  have hBA : ∀ w ∈ B, w ∈ A := fun w (hw : triGauge w = ρ) => by
    refine ⟨show triGauge w ≤ _ by rw [hw]; linarith, fun q hq => le_of_not_gt fun h => ?_⟩
    exact absurd (hδin q hq w (by linarith)) (by rw [hw]; exact lt_irrefl _)
  obtain ⟨ε₃, hε₃, -, -, hmem₃, hloc₃⟩ := hb.exists_turning hB (fun w hw => hAin w (hBA w hw))
    (O := {e | ∀ σ ∈ ({1, -1} : Finset ℝ), |(sideCoord σ e).re| < 1 - triGauge (base e)}) (by
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      exact (isOpen_lt ((Complex.continuous_re.comp (continuous_sideCoord 1)).abs)
        (continuous_const.sub (continuous_triGauge.comp continuous_base))).inter
        (isOpen_lt ((Complex.continuous_re.comp (continuous_sideCoord (-1))).abs)
        (continuous_const.sub (continuous_triGauge.comp continuous_base))))
    fun w (hw : triGauge w = ρ) σ _ => by
      simp only [sideCoord_zero (across_planePt w), base_planePt, hw, Complex.zero_re, abs_zero]
      linarith
  obtain ⟨s, ⟨hs₁, hs₂, hs₃⟩, hscirc⟩ : ∃ s : ℝ, (s ∈ Ioc 0 ε₁ ∧ s ∈ Ioc 0 ε₂ ∧ s ∈ Ioc 0 ε₃) ∧
      ∀ y (hy : y ∈ L.singular), (Complex.logChange fun t =>
        turning L back (Complex.smallCircle (base (L.map y)) δ t, s)).im = 4 * π * L.index y := by
    have h := (eventually_all_finset L.singular).2 fun y hy =>
      (hcirc y hy δ ⟨hδ0, hδc y hy⟩)
    exact ((Filter.Eventually.and (Ioc_mem_nhdsGT hε₁) (Filter.Eventually.and (Ioc_mem_nhdsGT hε₂)
      (Ioc_mem_nhdsGT hε₃))).and h).exists.imp fun s hs => ⟨hs.1, fun y hy => hs.2 y hy⟩
  obtain ⟨G, hGc, hG0, hGrim, hnear, hGside⟩ := hcollar s hs₁
  -- the turning round the loop is that round the spots
  let F : ℂ → ℂ := fun z => turning L back (awayFromSpots S δ z, s)
  have hpush : ∀ z ∈ U \ (S : Set ℂ), awayFromSpots S δ z ∈ A := fun z hz => by
    obtain ⟨hclose, hfar⟩ := awayFromSpots_spec hδ0 hδsep hz.2
    by_cases h : ∀ q ∈ S, δ ≤ ‖z - q‖
    · rw [hfar h]; exact ⟨hz.1, h⟩
    push Not at h
    obtain ⟨q, hq, hqz⟩ := h
    have hpos : 0 < ‖z - q‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun e => hz.2 (e ▸ Finset.mem_coe.2 hq))
    have hn : ‖(δ / ‖z - q‖ : ℝ) • (z - q)‖ = δ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
    rw [hclose q hq hqz]
    refine ⟨show triGauge _ ≤ _ from
      ((hδin q hq _ (by rw [add_sub_cancel_left, hn]; linarith)).trans
      (by linarith)).le, fun q' hq' => ?_⟩
    rcases eq_or_ne q q' with rfl | hne
    · rw [add_sub_cancel_left, hn]
    · have := norm_sub_le (q + (δ / ‖z - q‖ : ℝ) • (z - q) - q') ((δ / ‖z - q‖ : ℝ) • (z - q))
      rw [hn, show q + (δ / ‖z - q‖ : ℝ) • (z - q) - q' - (δ / ‖z - q‖ : ℝ) • (z - q) = q - q' by
        abel] at this
      linarith [hδsep q hq q' hq' hne]
  have hFcont : ContinuousOn F (U \ (S : Set ℂ)) :=
    hFc.comp (((continuousOn_awayFromSpots S δ).mono fun z hz => hz.2).prodMk continuousOn_const)
      fun z hz => ⟨hpush z hz, hs₂⟩
  have hFne : ∀ z ∈ U \ (S : Set ℂ), F z ≠ 0 := fun z hz => hF0 _ ⟨hpush z hz, hs₂⟩
  choose! m hm using fun y (hy : y ∈ L.singular) => exists_int_two_mul_index (L.hasIndexAt y hy)
  have hback : ∀ y ∈ L.singular, back (base (L.map y)) = y := fun y hy =>
    hb.back_map y (L.singular_interior hy).1 (L.singular_interior hy).2
  have hsmall : ∀ q ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Complex.logChange (fun t => F (Complex.smallCircle q r t)) =
        (m (back q) : ℤ) * (2 * π * Complex.I) := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    rw [hback y hy]
    filter_upwards [Ioo_mem_nhdsGT hδ0] with r hr
    set q := base (L.map y)
    have hcirc' : ∀ t,
        awayFromSpots S δ (Complex.smallCircle q r t) = Complex.smallCircle q δ t := fun t => by
      have hn := Complex.norm_smallCircle_sub q hr.1.le t
      have hzS : Complex.smallCircle q r t ∉ (S : Set ℂ) := fun h => by
        have hne : q ≠ Complex.smallCircle q r t := fun e => by
          rw [← e, sub_self, norm_zero] at hn; exact hr.1.ne hn
        have := hδsep q hq _ (Finset.mem_coe.1 h) hne
        rw [norm_sub_rev, hn] at this
        linarith [hr.2]
      rw [(awayFromSpots_spec hδ0 hδsep hzS).1 q hq (by rw [hn]; exact hr.2), hn]
      simp only [Complex.smallCircle, add_sub_cancel_left, Complex.real_smul, Complex.ofReal_div]
      field_simp [hr.1.ne']
    have hcA : ∀ t, Complex.smallCircle q δ t ∈ A := fun t => by
      have hn := Complex.norm_smallCircle_sub q hδ0.le t
      refine ⟨show triGauge _ ≤ _ from
        ((hδin q hq _ (by rw [hn]; linarith)).trans (by linarith)).le,
        fun q' hq' => ?_⟩
      rcases eq_or_ne q q' with rfl | hne
      · rw [hn]
      · have := norm_sub_le (Complex.smallCircle q δ t - q') (Complex.smallCircle q δ t - q)
        rw [hn, sub_sub_sub_cancel_left] at this
        linarith [hδsep q hq q' hq' hne]
    simp only [F, hcirc']
    obtain ⟨j, hj⟩ := Complex.exists_int_logChange
      (γ := fun t => turning L back (Complex.smallCircle q δ t, s))
      (hFc.comp_continuous ((continuous_smallCircle_time q δ).prodMk continuous_const)
        fun t => ⟨hcA t, hs₂⟩) (fun t => hF0 _ ⟨hcA t, hs₂⟩)
      (by simp only [Complex.smallCircle_zero_eq_one q δ])
    rw [hj]
    have him := hscirc y hy
    rw [hj] at him
    simp at him
    have : (j : ℝ) = m y := by
      rw [hm y hy]
      have hp : 2 * π * ((j : ℝ) - 2 * L.index y) = 0 := by linarith
      simpa [Real.pi_ne_zero, sub_eq_zero] using hp
    rw [show j = m y by exact_mod_cast this]
  have hγ : ∀ i, Continuous (loop ρ i) := fun i =>
    (continuous_loop i).comp (continuous_const.prodMk continuous_id)
  have hγB : ∀ i t, loop ρ i t ∈ B := fun i t => triGauge_loop hρ0.le i t
  have hγmem : ∀ i t, loop ρ i t ∈ U \ (S : Set ℂ) := fun i t =>
    ⟨(hBA _ (hγB i t)).1, (hAin _ (hBA _ (hγB i t))).2⟩
  have hsum := Complex.sum_logChange_eq_sum_mul (U := U) (c := 0)
    ((convex_triGauge_le _).starConvex (show triGauge 0 ≤ _ by simp [triGauge]; linarith))
    (show triGauge 0 ≤ _ by simp [triGauge]; linarith) S
    (fun q hq => mem_of_superset
      ((isOpen_lt continuous_triGauge continuous_const).mem_nhds (hη'S q hq))
      fun z (hz : triGauge z < 1 - η') => show triGauge z ≤ _ by linarith)
    hFcont hFne (fun q => m (back q)) hsmall (fun i : Fin 2 => loop ρ i) hγ hγmem (fun l => by
      obtain ⟨-, -, e1, e2⟩ := loop_ends ρ
      simp [Fin.sum_univ_two, e1, e2]
      ring)
  have hpushγ : ∀ i t, F (loop ρ i t) = turning L back (loop ρ i t, s) := fun i t => by
    simp only [F, (awayFromSpots_spec hδ0 hδsep (hγmem i t).2).2 (hBA _ (hγB i t)).2]
  simp only [hpushγ] at hsum
  have hwind : ∑ q ∈ S, (m (back q) : ℂ) * ∑ i, Complex.logChange (fun t => loop ρ i t - q) =
      ∑ q ∈ S, (m (back q) : ℂ) * (2 * π * Complex.I) :=
    Finset.sum_congr rfl fun q hq => by rw [sum_logChange_loop_sub hρ0 (hη'S q hq)]
  rw [hwind] at hsum
  -- the loop is moved to the boundary, where `G` is negative
  have hloopK : ∀ r ∈ Icc ρ 1, ∀ i t, loop r i t ∈ collar η := fun r hr i t => by
    have h := triGauge_loop (hρ0.le.trans hr.1) i t
    exact ⟨h.trans_le hr.2, by rw [h]; linarith [hr.1, hη'.trans (min_le_left η (1 / 4))]⟩
  let r : unitInterval → ℝ := fun u => (1 - (u : ℝ)) * ρ + u
  have hr : ∀ u, r u ∈ Icc ρ 1 := fun u => by
    have h0 := u.2.1; have h1 := u.2.2
    constructor <;> simp only [r] <;> nlinarith
  have hH : ∀ i : Fin 2, Continuous fun p : unitInterval × unitInterval =>
      G (loop (r p.1) i p.2) := fun i =>
    hGc.comp_continuous ((continuous_loop i).comp
      ((show Continuous fun p : unitInterval × unitInterval => r p.1 by fun_prop).prodMk
        continuous_snd))
      fun p => hloopK _ (hr _) i p.2
  have hsq := fun i => Complex.logChange_boundary (hH i) fun p => hG0 _ (hloopK _ (hr _) i p.2)
  have hrim : ∀ i : Fin 2, Complex.logChange (fun t => G (loop 1 i t)) =
      Complex.log (-G (loop 1 i 1)) - Complex.log (-G (loop 1 i 0)) := fun i => by
    have hK := hloopK 1 ⟨hρ.2.le, le_rfl⟩ i
    have hc' : Continuous fun t => G (loop 1 i t) :=
      hGc.comp_continuous ((continuous_loop i).comp (continuous_const.prodMk continuous_id)) hK
    have h := Complex.logChange_of_mem_slitPlane (γ := fun t => -G (loop 1 i t)) hc'.neg
      fun t => hGrim _ (hK t) (triGauge_loop zero_le_one i t)
    rw [← h, ← Complex.logChange_const_mul (neg_ne_zero.2 one_ne_zero) hc' fun t => hG0 _ (hK t)]
    simp only [neg_one_mul]
  have h0 := hsq 0
  have h1 := hsq 1
  simp only [r, Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, one_mul, add_zero, sub_self, zero_mul,
    zero_add] at h0 h1
  rw [hrim 0] at h0
  rw [hrim 1] at h1
  obtain ⟨eb, et, -, -⟩ := loop_ends ρ
  simp only [fun x => (loop_ends x).2.2.1, fun x => (loop_ends x).2.2.2] at h1
  -- compare with the coordinates across on each half
  have hK : ∀ i t, loop ρ i t ∈ collar η := fun i t => hloopK ρ ⟨le_rfl, hρ.2.le⟩ i t
  let side : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
  have hside : ∀ i, side i = 1 ∨ side i = -1 := fun i => by fin_cases i <;> simp [side]
  have hhalf : ∀ i, Complex.logChange (fun t => G (loop ρ i t)) =
      Complex.logChange (fun t => turning L back (loop ρ i t, s)) +
        (Sym2.lift (sumOp (sideRatio (side i))) (L.pair (back (loop ρ i 1)) s) -
          Sym2.lift (sumOp (sideRatio (side i))) (L.pair (back (loop ρ i 0)) s)) := fun i => by
    refine logChange_half (hside i) hs₃ (fun w hw e he => (hmem₃ w hw s hs₃ e he).2.2) hloc₃
      (hγ i) (hγB i) fun t => hGside _ (hK i t) ((hγB i t).trans_lt hρ.2) _ (hside i)
        (le_trans (by norm_num) (loop_side hρ0.le i t)) fun e he => ?_
    refine ((hmem₃ _ (hγB i t) s hs₃ e he).1 _ ?_).le
    rcases hside i with h | h <;> simp [h]
  have hbot : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → loop ρ 0 0 ∈ collar η →
      Sym2.lift (sumOp (sideRatio σ)) (L.pair (back (loop ρ 0 0)) s) = 0 := fun σ hσ hk => by
    have hv : ∀ e ∈ L.pair (back (loop ρ 0 0)) s, sideRatio σ e = 0 := fun e he => by
      refine sideRatio_bottom hσ (hmem₃ _ (hγB 0 0) s hs₃ e he).2.2 ?_
      have h := (Complex.abs_im_le_norm (base e - loop ρ 0 0)).trans
        (dist_eq_norm (base e) (loop ρ 0 0) ▸ (hnear _ hk e he).1)
      rw [Complex.sub_im, eb, abs_le] at h
      simp at h
      linarith [h.2, hρ.1]
    revert hv
    refine (L.pair (back (loop ρ 0 0)) s).ind fun a b hv => ?_
    simp [sumOp, hv a (Sym2.mem_mk_left _ _), hv b (Sym2.mem_mk_right _ _)]
  have htop : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → loop ρ 0 1 ∈ collar η →
      Sym2.lift (sumOp (sideRatio σ)) (L.pair (back (loop ρ 0 1)) s) =
        -((σ : ℂ) * π) * Complex.I := fun σ hσ hk => by
    have hv : ∀ e ∈ L.pair (back (loop ρ 0 1)) s,
        sideRatio σ e = -((σ : ℂ) * (π / 2)) * Complex.I := fun e he => by
      refine sideRatio_top hσ (hmem₃ _ (hγB 0 1) s hs₃ e he).2.2 ?_
        ((sideCoord_small hσ (hnear _ hk e he).2).1.trans (by norm_num))
      have h := (Complex.abs_im_le_norm (base e - loop ρ 0 1)).trans
        (dist_eq_norm (base e) (loop ρ 0 1) ▸ (hnear _ hk e he).1)
      rw [Complex.sub_im, et, abs_le] at h
      simp at h
      linarith [h.1, hρ.1]
    revert hv
    refine (L.pair (back (loop ρ 0 1)) s).ind fun a b hv => ?_
    simp only [Sym2.lift_mk, sumOp, hv a (Sym2.mem_mk_left _ _), hv b (Sym2.mem_mk_right _ _)]
    ring
  have g0 := hhalf 0
  have g1 := hhalf 1
  simp only [fun x => (loop_ends x).2.2.1, fun x => (loop_ends x).2.2.2] at g1
  rw [hbot _ (hside 0) (hK 0 0), htop _ (hside 0) (hK 0 1)] at g0
  rw [hbot _ (hside 1) (hK 0 0), htop _ (hside 1) (hK 0 1)] at g1
  simp [side] at g0 g1
  rw [Fin.sum_univ_two] at hsum
  have htotal : (∑ q ∈ S, (m (back q) : ℂ)) * (2 * π * Complex.I) = 2 * π * Complex.I := by
    rw [Finset.sum_mul, ← hsum]
    linear_combination -g0 - g1 - h0 - h1
  have hone : ∑ q ∈ S, (m (back q) : ℂ) = 1 :=
    (mul_eq_right₀ Complex.two_pi_I_ne_zero).1 htotal
  have himage : ∑ q ∈ S, (m (back q) : ℂ) = ∑ y ∈ L.singular, (m y : ℂ) := by
    refine (Finset.sum_image fun y hy z hz e => ?_).trans
      (Finset.sum_congr rfl fun y hy => by rw [hback y hy])
    rw [← hback y hy, ← hback z hz, e]
  have hre : ∑ y ∈ L.singular, (m y : ℝ) = 1 := by
    have := congrArg Complex.re (himage.symm.trans hone)
    simpa using this
  rw [RegionLineField.gleam]
  rw [Finset.sum_congr rfl fun y hy => hm y hy, ← Finset.mul_sum] at hre
  linarith

end Geometry.SimplicialComplex.HalfTurnTriangle

end
