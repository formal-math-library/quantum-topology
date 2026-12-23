/-
Nearby points of one short piece of the surface that lie over each other have one colour.
-/
import Canon.Lemmas.SurfaceKnot.Straighten
import Canon.Lemmas.SurfaceKnot.Colouring

/-!
# Nearby points over each other

If two points of the surface near one point lie over each other with nothing between them, the
small detours from them differ only near the surface, where it is straight.  So the two points
have one colour.  At a branch point this makes the weights of the triple points that the pair
forms with a third sheet trivial.

## Main results

* `SurfaceKnot.Family.exists_colour_eq_nhds`: the two colours agree.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology unitInterval Quandles

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} (e : Family A)

/-- The vertical from a point with the shifts of its detour, as a curve over the heights. -/
def detourCurve (τ : ℝ) (a : M) (δ ε : ℝ) : C(ℝ, E4) :=
  ⟨fun h => lift (e.shadow τ a + e.detourShift τ a δ ε h) h, continuous_lift.comp
    ((continuous_const.add (e.continuous_detourShift τ a δ ε)).prodMk continuous_id)⟩

open Classical in
/-- Away from the height of a point the shifts of the detour from below it are those from it. -/
theorem detourShift_eq_of_le {τ : ℝ} {a a' : M} (hfin : (e.above τ a').Finite)
    (habove : e.above τ a = insert a' (e.above τ a')) {δ ε h : ℝ} (hδ : 0 < δ)
    (hh : δ ≤ |h - e.level τ a'|) : e.detourShift τ a δ ε h = e.detourShift τ a' δ ε h := by
  have hfin' : (e.above τ a).Finite := habove ▸ hfin.insert a'
  have hnot : a' ∉ hfin.toFinset := fun hm => lt_irrefl _ (hfin.mem_toFinset.1 hm).2
  have hset : hfin'.toFinset = insert a' hfin.toFinset := by
    ext d
    simp [habove]
  rw [detourShift, detourShift, dif_pos hfin', dif_pos hfin, hset, Finset.sum_insert hnot,
    max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 hh)), zero_smul, zero_add]

/-- The shift of a detour is no longer than the sum of its shifts. -/
theorem norm_detourShift_le {τ : ℝ} {a : M} (hfin : (e.above τ a).Finite) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 ≤ ε) (h : ℝ) :
    ‖e.detourShift τ a δ ε h‖ ≤ ε * ∑ d ∈ hfin.toFinset, ‖e.normal τ d‖ := by
  rw [detourShift, dif_pos hfin, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg hε,
    Real.norm_of_nonneg (le_max_left _ _)]
  exact mul_le_of_le_one_left (mul_nonneg hε (norm_nonneg _))
    (max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) hδ.le)))

/-- A detour that is a leg gives, run in two stages, a leg homotopic to it. -/
theorem joined_two_stages {τ R δ ε h₁ : ℝ} {a : M} (hleg : IsLeg (e.surface τ) R (e.detour τ a R δ ε))
    (h₁a : e.level τ a < h₁) (h₁R : h₁ ≤ R + 1) {p y q : E4}
    {κ : Path p y} {β : Path y q}
    (hκ : ∀ s : I, κ s = e.detourCurve τ a δ ε ((1 - (s : ℝ)) * e.level τ a + s * h₁))
    (hβ : ∀ s : I, β s = e.detourCurve τ a δ ε ((1 - (s : ℝ)) * h₁ + s * (R + 1))) :
    (∀ s, s ≠ 0 → κ s ∉ e.surface τ) ∧ (∀ s, β s ∉ e.surface τ) ∧
      ∃ h : IsLeg (e.surface τ) R (κ.trans β).toContinuousMap,
        Joined (⟨_, h⟩ : Leg (e.surface τ) R) ⟨_, hleg⟩ := by
  set l := e.level τ a with hl
  have hpos : 0 < R + 1 - l := by linarith
  have hoff : ∀ h, l < h → h ≤ R + 1 → e.detourCurve τ a δ ε h ∉ e.surface τ := by
    intro h hlh hhR
    have hs : (h - l) / (R + 1 - l) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
    have := hleg.2.2 ⟨_, hs⟩ fun h0 =>
      (div_pos (by linarith : (0 : ℝ) < h - l) hpos).ne' (congrArg Subtype.val h0)
    have e1 : e.detourHeight τ a R ⟨_, hs⟩ = h := by
      simp only [detourHeight, ← hl]
      field_simp
      ring
    simpa only [detourCurve, detour, ContinuousMap.coe_mk, e1] using this
  let φ : Path l (R + 1) := (Path.segment l h₁).trans (Path.segment h₁ (R + 1))
  have hφ : ∀ s, φ s ∈ Icc l (R + 1) ∧ (φ s = l → s = 0) := by
    intro s
    simp only [φ, Path.trans_apply, Path.segment_apply, AffineMap.lineMap_apply_ring]
    have := s.2.1
    have := s.2.2
    split_ifs with hs
    · refine ⟨⟨by nlinarith, by nlinarith⟩, fun he => Subtype.ext (show (s : ℝ) = 0 from ?_)⟩
      nlinarith
    · refine ⟨⟨by nlinarith, by nlinarith⟩, fun he => ?_⟩
      exfalso
      nlinarith
  let f : C(I, I) := ⟨fun s => ⟨(φ s - l) / (R + 1 - l),
    div_nonneg (by linarith [(hφ s).1.1]) hpos.le,
    (div_le_one hpos).2 (by linarith [(hφ s).1.2])⟩, by fun_prop⟩
  obtain ⟨h, hj⟩ := Leg.joined_reparam hleg f (Subtype.ext (by simp [f]))
    (Subtype.ext (by simp [f, hpos.ne'])) fun s hs => (hφ s).2 (by
      have := congrArg Subtype.val hs
      simp [f, hpos.ne'] at this
      linarith)
  have hcomp : (κ.trans β).toContinuousMap = (e.detour τ a R δ ε).comp f := by
    refine ContinuousMap.ext fun s => ?_
    have e1 : e.detourHeight τ a R (f s) = φ s := by
      simp only [detourHeight, f, ← hl, ContinuousMap.coe_mk]
      field_simp
      ring
    show κ.trans β s = lift (_ + e.detourShift τ a δ ε _) _
    rw [e1, Path.trans_apply]
    simp only [φ, Path.trans_apply, Path.segment_apply, AffineMap.lineMap_apply_ring]
    split_ifs
    · exact hκ _
    · exact hβ _
  refine ⟨fun s hs => ?_, fun s => ?_, hcomp ▸ h, ?_⟩
  · rw [hκ]
    have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h0 => hs (Subtype.ext h0.symm)
    exact hoff _ (by nlinarith) (by nlinarith [s.2.2])
  · rw [hβ]
    exact hoff _ (by nlinarith [s.2.1, s.2.2]) (by nlinarith [s.2.1, s.2.2])
  · have e2 : (⟨_, hcomp ▸ h⟩ : Leg (e.surface τ) R) = ⟨_, h⟩ := Subtype.ext hcomp
    exact e2 ▸ hj

variable [CompactSpace M] [T2Space M]

/-- **Nearby points over each other with nothing between have one colour.** -/
theorem exists_colour_eq_nhds (t : ℝ) (b : M) :
    ∃ N ∈ 𝓝 (t, b), ∀ {τ R : ℝ} {X : Type*} [Quandle X] (K : e.Colouring τ R X) {a a' : M}
      {x x' : X}, (∀ d, e.level τ d ≤ R) → (τ, a) ∈ N → (τ, a') ∈ N →
        e.shadow τ a' = e.shadow τ a → e.level τ a < e.level τ a' → (e.above τ a').Finite →
        e.above τ a = insert a' (e.above τ a') → K.HasColour a x → K.HasColour a' x' → x = x' := by
  obtain ⟨W, hW, hjoin⟩ := e.exists_nhds_joined t b
  obtain ⟨T, hT, B, hB, hTB⟩ :=
    Filter.eventually_prod_iff.1 (nhds_prod_eq (x := t) (y := e.toFun t b) ▸
      (show ∀ᶠ q in 𝓝 (t, e.toFun t b), q ∈ W from hW))
  have hsplit : Tendsto (fun q : E3 × ℝ => lift q.1 q.2) (𝓝 (e.shadow t b, e.level t b))
      (𝓝 (e.toFun t b)) := by
    have := (continuous_lift.tendsto (e.shadow t b, e.level t b))
    rwa [show lift (e.shadow t b, e.level t b).1 (e.shadow t b, e.level t b).2 = e.toFun t b from
      lift_proj_lastCoord _] at this
  obtain ⟨r, hr, hrB⟩ := Metric.eventually_nhds_iff.1 (hsplit.eventually hB)
  let N : Set (ℝ × M) := {p | T p.1 ∧ dist (e.shadow p.1 p.2) (e.shadow t b) < r / 2 ∧
    dist (e.level p.1 p.2) (e.level t b) < r / 2}
  have hN : N ∈ 𝓝 (t, b) := by
    have h1 : ∀ᶠ p : ℝ × M in 𝓝 (t, b), T p.1 := continuousAt_fst.eventually hT
    have h2 : ∀ᶠ p : ℝ × M in 𝓝 (t, b), dist (e.shadow p.1 p.2) (e.shadow t b) < r / 2 :=
      (e.continuous_shadow.dist continuous_const).continuousAt.eventually_lt continuousAt_const
        (by rw [dist_self]; exact half_pos hr)
    have h3 : ∀ᶠ p : ℝ × M in 𝓝 (t, b), dist (e.level p.1 p.2) (e.level t b) < r / 2 :=
      (e.continuous_level.dist continuous_const).continuousAt.eventually_lt continuousAt_const
        (by rw [dist_self]; exact half_pos hr)
    exact h1.and (h2.and h3)
  refine ⟨N, hN, fun {τ R X} _ K {a a' x x'} hR ha ha' hsh hlt hfin habove hx hx' => ?_⟩
  have hfin' : (e.above τ a).Finite := habove ▸ hfin.insert a'
  obtain ⟨δ, ⟨hxδ, hx'δ⟩, hδ⟩ :=
    ((hx.and hx').and (Ioo_mem_nhdsGT (lt_min one_pos (half_pos hr)))).exists
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := hδ.2.trans_le (min_le_left _ _)
  have hδr : δ < r / 2 := hδ.2.trans_le (min_le_right _ _)
  have hsmall : ∀ {d : M} (hd : (e.above τ d).Finite), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε * ∑ d' ∈ hd.toFinset, ‖e.normal τ d'‖ < r / 2 := fun hd =>
    nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simpa using half_pos hr))
  obtain ⟨ε, ⟨⟨⟨hleg, hKa⟩, hleg', hKa'⟩, hs, hs'⟩, hε⟩ := (((hxδ.and hx'δ).and
    ((hsmall hfin').and (hsmall hfin))).and eventually_mem_nhdsWithin).exists
  set h₁ := e.level τ a' + δ with hh₁
  have hl' : h₁ ≤ R + 1 := by linarith [hR a']
  set G := e.detourCurve τ a δ ε
  set G' := e.detourCurve τ a' δ ε
  have hGG : ∀ h, h₁ ≤ h → G h = G' h := fun h hh => by
    show lift _ h = lift _ h
    rw [e.detourShift_eq_of_le hfin habove hδ0 (le_abs.2 (Or.inl (by linarith))), hsh]
  have hla : e.level τ a < h₁ := by linarith
  have hla' : e.level τ a' < h₁ := by linarith
  have hstart : ∀ (d : M), e.detourCurve τ d δ ε (e.level τ d) = e.detour τ d R δ ε 0 := by
    intro d
    show lift (_ + e.detourShift τ d δ ε _) _ = lift (_ + e.detourShift τ d δ ε _) _
    simp [detourHeight]
  let κ₁ : Path (G (e.level τ a)) (G h₁) := curvePath G (e.level τ a) h₁ rfl rfl
  let κ₂ : Path (G' (e.level τ a')) (G h₁) :=
    curvePath G' (e.level τ a') h₁ rfl (hGG h₁ le_rfl).symm
  let β : Path (G h₁) (G (R + 1)) := curvePath G h₁ (R + 1) rfl rfl
  have hβ' : ∀ s : I, β s = G' ((1 - (s : ℝ)) * h₁ + s * (R + 1)) := fun s =>
    hGG _ (by nlinarith [s.2.1])
  obtain ⟨hoff₁, hβoff, _, hj₁⟩ :=
    e.joined_two_stages (κ := κ₁) (β := β) hleg hla hl' (fun _ => rfl) fun _ => rfl
  obtain ⟨hoff₂, -, _, hj₂⟩ :=
    e.joined_two_stages (κ := κ₂) (β := β) hleg' hla' hl' (fun _ => rfl) hβ'
  -- both first stages stay near the point
  have hin : ∀ {d : M} (hd : (e.above τ d).Finite), (τ, d) ∈ N →
      ε * ∑ d' ∈ hd.toFinset, ‖e.normal τ d'‖ < r / 2 → ∀ h, e.level τ d ≤ h → h ≤ h₁ →
      (τ, e.detourCurve τ d δ ε h) ∈ W := by
    intro d hd hdN hsd h h0 h1
    refine hTB hdN.1 (@hrB (e.shadow τ d + e.detourShift τ d δ ε h, h) ?_)
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · show dist (e.shadow τ d + e.detourShift τ d δ ε h) (e.shadow t b) < r
      calc dist (e.shadow τ d + e.detourShift τ d δ ε h) (e.shadow t b)
          ≤ dist (e.shadow τ d + e.detourShift τ d δ ε h) (e.shadow τ d) +
            dist (e.shadow τ d) (e.shadow t b) := dist_triangle _ _ _
        _ < r := by
          rw [dist_self_add_left]
          linarith [e.norm_detourShift_le hd hδ0 (le_of_lt hε) h, hdN.2.1]
    · show dist h (e.level t b) < r
      have h2 := hdN.2.2
      have h3 := ha'.2.2
      rw [Real.dist_eq, abs_lt] at h2 h3 ⊢
      constructor <;> linarith
  have hp : G (e.level τ a) ∈ e.surface τ := (hstart a).symm ▸ hleg.1
  have hp' : G' (e.level τ a') ∈ e.surface τ := (hstart a').symm ▸ hleg'.1
  have hq : R < lastCoord (G (R + 1)) := by
    show R < lastCoord (lift _ _)
    rw [lastCoord_lift]
    linarith
  have hj := hjoin κ₁ κ₂ β hp hp' hq hoff₁ hoff₂ hβoff
    (fun s => hin hfin' ha hs _ (by nlinarith [s.2.1]) (by nlinarith [s.2.2]))
    (fun s => hin hfin ha' hs' _ (by nlinarith [s.2.1]) (by nlinarith [s.2.2]))
  rw [← hKa, ← hKa']
  exact K.joined _ _ ((hj₁.symm.trans hj).trans hj₂)

end Family

end SurfaceKnot
