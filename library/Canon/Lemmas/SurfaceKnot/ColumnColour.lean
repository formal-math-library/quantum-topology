/-
The colours seen along a column, in terms of the colours of its sheets.
-/
import Canon.Lemmas.SurfaceKnot.Flip
import Canon.Lemmas.SurfaceKnot.SheetSide
import Canon.Lemmas.Quandle.FlipProduct

/-!
# Colours along a column

The colour of the leg from a foot of a column that passes the higher sheets on given sides is the
colour of the foot acted on by the colours of those sheets that it passes on the positive side.
Hence, near a point under immersed sheets, the colour of a point changes by the flips of the
sheets on whose positive side it lies.

## Main results

* `SurfaceKnot.Family.Column.IsSmall.hasColour_foot`: the leg on the negative sides gives the
  colour.
* `SurfaceKnot.Family.Column.IsSmall.colour_footLeg`: the other legs.
* `SurfaceKnot.Family.exists_column`: a column over a point below immersed sheets.
* `SurfaceKnot.Family.Column.eventually_hasColour_flipProduct`: the colours near a foot.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology unitInterval Quandles

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable {e : Family A}

namespace Column

variable {t : ℝ} {ι : Type*} [Fintype ι] {C : e.Column t ι} {δ ρ R β : ℝ}
  {X : Type*} [Quandle X]

/-- Frames stay small for all widths between a positive one and the given one. -/
theorem IsSmall.exists_forall_isSmall (hS : C.IsSmall δ ρ) {δ₁ : ℝ} (h₁ : 0 < δ₁) :
    ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ∀ δ' ∈ Icc δ₁ δ, C.IsSmall δ' ρ₁ := by
  obtain ⟨ρ₂, hρ₂, hlevel⟩ := C.exists_sheetLevel_near h₁
  obtain ⟨hδ, hsep, hends⟩ := hS.separated
  refine ⟨min (min ρ ρ₂) δ₁, lt_min (lt_min hS.pos hρ₂) h₁,
    (min_le_left _ _).trans (min_le_left _ _), fun δ' hδ' => ?_⟩
  have hle : min (min ρ ρ₂) δ₁ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : min (min ρ ρ₂) δ₁ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨lt_min (lt_min hS.pos hρ₂) h₁,
    ⟨h₁.trans_le hδ'.1, fun i j hij => le_trans (by linarith [hδ'.2]) (hsep i j hij), fun j =>
      ⟨by linarith [(hends j).1, hδ'.2], by linarith [(hends j).2, hδ'.2]⟩⟩,
    (min_le_right _ _).trans hδ'.1, fun τ x η ℓ ς δ'' h0 h1 hτ hx hη hℓ =>
      hS.notMem τ x η ℓ ς δ'' h0 (h1.trans hδ'.2) (hτ.trans_le hle) (hx.trans_le hle)
        (fun j => (hη j).trans_le hle) fun j => (hℓ j).trans_le hle,
    fun τ x j η ℓ hτ hx hη hℓ θ hθ => le_trans (hlevel τ x j η ℓ (hτ.trans_le hle₂)
      (hx.trans_le hle₂) (hη.trans_le hle₂) (hℓ.trans_le hle₂) θ hθ) (by linarith [hδ'.1])⟩

/-- The small detours from a foot are legs along its column. -/
theorem IsFoot.detour_eq {a : M} (ha : C.IsFoot a) (hlev : ∀ d, e.level t d < C.top)
    (δ₁ ε : ℝ) : e.detour t a R δ₁ ε = C.footLeg a R δ₁ ε fun _ => false := by
  classical
  have habove : e.above t a =
      C.point '' {i | e.level t a < C.height₀ i} := by
    ext d
    refine ⟨fun hd => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := ha.complete hlev (hd.1.trans ha.1) hd.2
      exact ⟨i, hd.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(C.shadow_point i).trans ha.1.symm, hi⟩
  have hfin : (e.above t a).Finite := habove ▸ (Set.toFinite _).image _
  refine ContinuousMap.ext fun s => ?_
  show lift (_ + e.detourShift t a δ₁ ε _) _ = lift (_ + bumpShift _ _ _ _) _
  congr 2
  rw [detourShift, dif_pos hfin, bumpShift]
  have himg : hfin.toFinset =
      (Finset.univ.filter fun i => e.level t a < C.height₀ i).image C.point := by
    ext d
    simp [habove]
  rw [himg, Finset.sum_image fun i _ j _ h => C.point_injective h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [footShift]
  split_ifs
  · simp [sideSign, height₀, dir, neg_smul]
  · simp

variable (hS : C.IsSmall δ ρ) (htop : C.top = R + 1) (hR : ∀ d, e.level t d ≤ R) (hβ : 0 < β)
  (hβρ : ∀ i, β * ‖C.dir i‖ < ρ) (K : e.Colouring t R X)

include hS htop hR hβ hβρ in
/-- **The colour of a foot** is the colour of the leg that passes the higher sheets on their
negative sides. -/
theorem IsSmall.hasColour_foot {a : M} (ha : C.IsFoot a) :
    K.HasColour a (K.toFun ⟨_, hS.isLeg_footLeg htop hR hβ hβρ ha fun _ => false⟩) := by
  have hlev : ∀ d, e.level t d < C.top := fun d => by linarith [hR d]
  filter_upwards [Ioc_mem_nhdsGT hS.separated.1] with δ₁ hδ₁
  obtain ⟨ρ₁, hρ₁, hρ₁ρ, hsmall⟩ := hS.exists_forall_isSmall hδ₁.1
  have hεsmall : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * ‖C.dir i‖ < ρ₁ := fun i =>
    nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simpa using hρ₁))
  filter_upwards [eventually_all.2 hεsmall, eventually_mem_nhdsWithin] with ε hε hε0
  have hεpos : (0 : ℝ) < ε := hε0
  let δr : I → ℝ := fun r => (1 - (r : ℝ)) * δ₁ + (r : ℝ) * δ
  have hδr : ∀ r, δr r ∈ Icc δ₁ δ := fun r =>
    (convex_Icc _ _) ⟨le_rfl, hδ₁.2⟩ ⟨hδ₁.2, le_rfl⟩ (by linarith [r.2.2]) r.2.1 (by ring)
  have leg₁ : ∀ r, IsLeg (e.surface t) R (C.footLeg a R (δr r) ε fun _ => false) := fun r =>
    (hsmall _ (hδr r)).isLeg_footLeg htop hR hεpos hε ha _
  let βr : I → ℝ := fun r => (1 - (r : ℝ)) * ε + (r : ℝ) * β
  have hβr : ∀ r, 0 < βr r ∧ ∀ i, βr r * ‖C.dir i‖ < ρ := fun r => by
    refine ⟨?_, fun i => ?_⟩
    · exact (convex_Ioi (0 : ℝ)) hεpos hβ (by linarith [r.2.2]) r.2.1 (by ring)
    · have := (convex_Iio ρ) (x := ε * ‖C.dir i‖) ((hε i).trans_le hρ₁ρ)
        (y := β * ‖C.dir i‖) (hβρ i) (a := 1 - (r : ℝ)) (b := r) (by linarith [r.2.2]) r.2.1
        (by ring)
      simp only [smul_eq_mul, mem_Iio] at this
      simp only [βr]
      linarith
  have leg₂ : ∀ r, IsLeg (e.surface t) R (C.footLeg a R δ (βr r) fun _ => false) := fun r =>
    hS.isLeg_footLeg htop hR (hβr r).1 (hβr r).2 ha _
  have hdet : IsLeg (e.surface t) R (e.detour t a R δ₁ ε) := by
    rw [ha.detour_eq hlev]
    simpa [δr] using leg₁ 0
  refine ⟨hdet, K.joined _ _ ?_⟩
  have a1 : Joined (⟨_, leg₁ 0⟩ : Leg (e.surface t) R) ⟨_, leg₁ 1⟩ := ⟨{
    toFun := fun r => ⟨_, leg₁ r⟩
    continuous_toFun := (e.continuous_frameLeg R continuous_const continuous_const (by fun_prop)
      (fun r => hδ₁.1.trans_le (hδr r).1) continuous_const continuous_const).subtype_mk _
    source' := rfl
    target' := rfl }⟩
  have a2 : Joined (⟨_, leg₂ 0⟩ : Leg (e.surface t) R) ⟨_, leg₂ 1⟩ := ⟨{
    toFun := fun r => ⟨_, leg₂ r⟩
    continuous_toFun := (e.continuous_frameLeg R continuous_const continuous_const
      continuous_const (fun _ => hS.separated.1) continuous_const (by
        refine continuous_pi fun i => ?_
        unfold footShift
        split_ifs <;> fun_prop)).subtype_mk _
    source' := rfl
    target' := rfl }⟩
  have e0 : (⟨_, hdet⟩ : Leg (e.surface t) R) = ⟨_, leg₁ 0⟩ :=
    Subtype.ext ((ha.detour_eq hlev δ₁ ε).trans (by simp [δr]))
  have e1 : (⟨_, leg₁ 1⟩ : Leg (e.surface t) R) = ⟨_, leg₂ 0⟩ :=
    Subtype.ext (by simp [δr, βr])
  rw [e0]
  have e2 : (⟨_, leg₂ 1⟩ : Leg (e.surface t) R) =
      ⟨_, hS.isLeg_footLeg htop hR hβ hβρ ha fun _ => false⟩ := Subtype.ext (by simp [βr])
  exact a1.trans (e1 ▸ e2 ▸ a2)

include hS htop hR hβ hβρ in
/-- **The legs of a foot.**  Passing some of the higher sheets on their positive sides flips the
colour of the foot by the colours of these sheets, the lowest first. -/
theorem IsSmall.colour_footLeg [Nonempty X] {a : M} (ha : C.IsFoot a) (ς : ι → Bool) (l : List ι)
    (hl : l.Pairwise fun i k => C.height₀ i < C.height₀ k)
    (hal : ∀ i ∈ l, e.level t a < C.height₀ i)
    (hoff : ∀ k, e.level t a < C.height₀ k → k ∉ l → ς k = false) :
    K.toFun ⟨_, hS.isLeg_footLeg htop hR hβ hβρ ha ς⟩ =
      Quandle.flipProduct l ς (fun i => K.colour (C.point i)) (K.colour a) := by
  classical
  induction l generalizing a ς with
  | nil =>
    rw [Quandle.flipProduct, Equiv.Perm.one_apply,
      Colouring.colour_eq (hS.hasColour_foot htop hR hβ hβρ K ha)]
    refine congrArg K.toFun (Subtype.ext ?_)
    show e.frameLeg _ _ _ _ _ _ = e.frameLeg _ _ _ _ _ _
    congr 1
    funext i
    simp only [footShift]
    split_ifs with hi
    · rw [hoff i hi List.not_mem_nil]
    · rfl
  | cons i l ih =>
    obtain ⟨hil, hl'⟩ := List.pairwise_cons.1 hl
    have hal' : ∀ k ∈ l, e.level t a < C.height₀ k :=
      fun k hk => hal k (List.mem_cons_of_mem _ hk)
    cases hi : ς i
    · rw [ih ha ς hl' hal' fun k hk hkl => ?_, Quandle.flipProduct, hi]
      · simp
      · rcases eq_or_ne k i with rfl | hki
        exacts [hi, hoff k hk (by simp [hki, hkl])]
    · have hai := hal i List.mem_cons_self
      have hflip := hS.colour_flip htop hR hβ hβρ K ha ς hai
      have e1 : Function.update ς i true = ς := Function.update_eq_self_iff.2 hi.symm
      simp only [e1] at hflip
      rw [hflip, ih (C.isFoot_point i) ς hl' (fun k hk => hil k hk) fun k hk hkl => ?_,
        ih ha (Function.update ς i false) hl' hal' fun k hk hkl => ?_,
        Quandle.flipProduct_congr (l := l) (s := Function.update ς i false) (s' := ς)
          (c := fun j => K.colour (C.point j)) (c' := fun j => K.colour (C.point j))
          fun k hk => ⟨Function.update_of_ne (fun h => by subst h; exact lt_irrefl _ (hil k hk))
            _ _, fun _ => rfl⟩, Quandle.flipProduct, hi, if_pos rfl, Equiv.Perm.mul_apply]
      · set F := Quandle.flipProduct l ς fun j => K.colour (C.point j)
        show F (K.colour (C.point i)) ◃ F (K.colour a) = F (K.colour (C.point i) ◃ K.colour a)
        have h := DFunLike.congr_fun (Quandle.act'_flipProduct l ς
          (fun j => K.colour (C.point j)) (K.colour (C.point i))) (F (K.colour a))
        simpa [F] using h
      · rcases eq_or_ne k i with rfl | hki
        · exact Function.update_self _ _ _
        · rw [Function.update_of_ne hki]
          exact hoff k hk (by simp [hki, hkl])
      · rcases eq_or_ne k i with rfl | hki
        exacts [absurd (show C.height₀ k < C.height₀ k from hk) (lt_irrefl _), hoff k (hai.trans hk) (by simp [hki, hkl])]

end Column

variable [CompactSpace M] [T2Space M] {t R : ℝ}

omit [T2Space M] in
/-- A column over a point below finitely many immersed sheets, itself immersed. -/
theorem exists_column {a₀ : M} (ha₀ : e.IsImmersedAt t a₀) (hfin : (e.above t a₀).Finite)
    (himm : ∀ d ∈ e.above t a₀, e.IsImmersedAt t d) (hR : ∀ d, e.level t d ≤ R) :
    ∃ C : e.Column t (e.above t a₀), C.top = R + 1 ∧ C.base = e.shadow t a₀ ∧
      (∀ d, C.point d = d) ∧ (∀ d, (C.sheet d).side = (e.sheetData t (himm d d.2)).side) ∧
      C.bottom ≤ C.top ∧ ∀ᶠ p in 𝓝 (t, a₀), C.StartsAt p.1 p.2 := by
  have hlow : ∃ b, e.level t a₀ < b ∧ b ≤ R + 1 ∧ ∀ d ∈ e.above t a₀, b < e.level t d := by
    rcases (e.above t a₀).eq_empty_or_nonempty with hem | hne
    · exact ⟨R + 1, by linarith [hR a₀], le_rfl, by simp [hem]⟩
    · obtain ⟨d, hd, hmin⟩ := hfin.exists_minimalFor (e.level t) _ hne
      refine ⟨(e.level t a₀ + e.level t d) / 2, by linarith [hd.2], by linarith [hR d, hR a₀],
        fun d' hd' => ?_⟩
      rcases le_total (e.level t d) (e.level t d') with h | h
      · linarith [hd.2]
      · linarith [hd.2, hmin hd' h]
  obtain ⟨b, hb, hbR, hbabove⟩ := hlow
  let C : e.Column t (e.above t a₀) :=
    { base := e.shadow t a₀
      bottom := b
      top := R + 1
      point := Subtype.val
      point_injective := Subtype.val_injective
      shadow_point := fun d => d.2.1
      bottom_lt := fun d => hbabove d d.2
      lt_top := fun d => by linarith [hR d.1]
      complete := fun a h1 h2 => ⟨⟨a, h1, hb.trans_le h2.1⟩, rfl⟩
      immersed := fun d => himm d d.2
      sheet := fun d => e.sheetData t (himm d d.2) }
  refine ⟨C, rfl, rfl, fun _ => rfl, fun _ => rfl, hbR, ?_⟩
  obtain ⟨N, hN, hinj⟩ := e.eventually_eq_of_shadow_eq ha₀
  have hlt : ∀ᶠ p : ℝ × M in 𝓝 (t, a₀), e.level p.1 p.2 < b :=
    e.continuous_level.continuousAt.eventually_lt continuousAt_const hb
  have key : ∀ᶠ p : ℝ × M in 𝓝 (t, a₀), ∀ d ∈ (univ : Set M),
      e.shadow p.1 d = e.shadow p.1 p.2 → e.level p.1 p.2 < e.level p.1 d →
        b < e.level p.1 d := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun d _ => ?_
    have hl₁ : ContinuousAt (fun z : (ℝ × M) × M => e.level z.1.1 z.2) ((t, a₀), d) :=
      (e.continuous_level.comp (continuous_fst.fst.prodMk continuous_snd)).continuousAt
    have hs₁ : ContinuousAt (fun z : (ℝ × M) × M => e.shadow z.1.1 z.2) ((t, a₀), d) :=
      (e.continuous_shadow.comp (continuous_fst.fst.prodMk continuous_snd)).continuousAt
    rcases eq_or_ne (e.shadow t d) (e.shadow t a₀) with hs | hs
    · rcases lt_trichotomy (e.level t d) (e.level t a₀) with hlev | hlev | hlev
      · exact (hl₁.eventually_lt (e.continuous_level.comp continuous_fst).continuousAt hlev).mono
          fun z hz _ h2 => absurd h2 hz.not_gt
      · obtain rfl := e.eq_of_shadow_level hs hlev
        have h1 : Tendsto (fun z : (ℝ × M) × M => (z.1.1, z.1.2)) (𝓝 ((t, d), d)) (𝓝 (t, d)) :=
          (continuous_fst.fst.prodMk continuous_fst.snd).tendsto _
        have h2 : Tendsto (fun z : (ℝ × M) × M => (z.1.1, z.2)) (𝓝 ((t, d), d)) (𝓝 (t, d)) :=
          (continuous_fst.fst.prodMk continuous_snd).tendsto _
        filter_upwards [h1 hN, h2 hN] with z hz1 hz2 h h'
        exact absurd h' (by rw [hinj z.1.1 z.2 z.1.2 hz2 hz1 h]; exact lt_irrefl _)
      · exact (continuousAt_const.eventually_lt hl₁ (hbabove d ⟨hs, hlev⟩)).mono
          fun z hz _ _ => hz
    · exact ((hs₁.sub (e.continuous_shadow.comp continuous_fst).continuousAt).eventually_ne
        (sub_ne_zero.2 hs)).mono fun z hz h1 => absurd h1 (sub_ne_zero.1 hz)
  filter_upwards [hlt, key] with p hp hk
  refine ⟨hp, fun h hh hm => ?_⟩
  obtain ⟨d, hd⟩ := hm
  have hs : e.shadow p.1 d = e.shadow p.1 p.2 := by rw [Family.shadow, hd, proj_lift]
  have hl : e.level p.1 d = h := by rw [Family.level, hd, lastCoord_lift]
  exact absurd (hk d (mem_univ d) hs (hl ▸ hh.1)) (hl ▸ hh.2).not_gt

namespace Column

variable {ι : Type*} [Fintype ι] {C : e.Column t ι} {δ ρ β : ℝ} {X : Type*} [Quandle X]
  [Nonempty X] (H : e.Ambient) {J : Set ℝ} (hJ : Convex ℝ J) (hbelow : e.IsBelow J R)

include H hJ hbelow in
/-- **The colours near a foot**: at nearby times and points they change by the flips of the sheets
of the column on whose positive side the point lies. -/
theorem eventually_hasColour_flipProduct (hS : C.IsSmall δ ρ) (ht : t ∈ J)
    (hbt : C.bottom ≤ C.top) (htop : C.top = R + 1) (hβ : 0 < β)
    (hβρ : ∀ i, β * ‖C.dir i‖ < ρ) {a₀ : M} (ha₀ : e.shadow t a₀ = C.base)
    (hstart : ∀ᶠ p in 𝓝 (t, a₀), C.StartsAt p.1 p.2) (l : List ι)
    (hl : l.Pairwise fun i k => C.height₀ i < C.height₀ k) (hall : ∀ i, i ∈ l) :
    ∀ᶠ p in 𝓝 (t, a₀), ∀ hp : p.1 ∈ J, ∀ K : e.Colouring t R X,
      (H.moveColouring hJ hbelow ht hp K).HasColour p.2
        (Quandle.flipProduct l (C.sideOf p.1 (e.shadow p.1 p.2))
          (fun i => K.colour (C.point i)) (K.colour a₀)) := by
  have hst := hstart.self_of_nhds
  have ha : C.IsFoot a₀ := ⟨ha₀, Or.inl hst⟩
  have hlow : ∀ i, e.level t a₀ < C.height₀ i := fun i => hst.1.trans (C.bottom_lt i)
  have hkey := fun ς => C.eventually_hasColour (X := X) H hJ hbelow hS ht hbt htop ha₀ hstart hβ
    hβρ ς
  choose hleg hcol using hkey
  filter_upwards [eventually_all.2 hcol] with p hp' hp K
  have h := hp' (C.sideOf p.1 (e.shadow p.1 p.2)) hp rfl K
  have heq := hS.colour_footLeg htop (hbelow t ht) hβ hβρ K ha
    (C.sideOf p.1 (e.shadow p.1 p.2)) l hl (fun i _ => hlow i) fun k _ hk => absurd (hall k) hk
  rw [← heq]
  rwa [show (⟨_, hS.isLeg_footLeg htop (hbelow t ht) hβ hβρ ha
    (C.sideOf p.1 (e.shadow p.1 p.2))⟩ : Leg (e.surface t) R) = ⟨_, hleg _⟩ from
      Subtype.ext (C.footLeg_eq_refMap hlow _)]

end Column

end Family

end SurfaceKnot
