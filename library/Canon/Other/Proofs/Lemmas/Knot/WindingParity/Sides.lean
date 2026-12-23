import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Corner
import Canon.Other.Proofs.Lemmas.Knot.WindingParity.Basic
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SimpleBox

/-!
# The parity beside a strand

Near a point to which one parameter is drawn the parity of the winding takes one value on the left
of the strand and the other on the right. At a crossing the parity on the left changes along each
strand, and it is the same before the crossing on one strand and after it on the other.

## Main definitions

* `Canon.Link.leftOdd`: the parity just to the left of a point of a strand.

## Main results

* `Canon.Link.exists_windingOdd_near`, `Canon.Link.eventually_leftOdd_eq`;
* `Canon.Link.eventually_windingOdd_of_crosses`;
* `Canon.Link.exists_leftOdd_crossing`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.Link

variable (L : Link)

open scoped Classical in
/-- The winding about points just to the left of the strand is odd. -/
def leftOdd (i : Fin L.numComponents) (t : ℝ) : Bool :=
  decide (∀ᶠ h in 𝓝[>] (0 : ℝ),
    L.windingOdd (L.shadow i t + h • turnLeft (deriv (L.shadow i) t)) = true)

variable {L} {i j : Fin L.numComponents} {t u : ℝ}

open scoped Classical in
lemma leftOdd_eq {v : Bool} (h : ∀ᶠ h in 𝓝[>] (0 : ℝ),
    L.windingOdd (L.shadow i t + h • turnLeft (deriv (L.shadow i) t)) = v) : L.leftOdd i t = v := by
  cases v
  · refine decide_eq_false fun h' => ?_
    obtain ⟨s, hs, hs'⟩ := (h.and h').exists
    simp [hs] at hs'
  · exact decide_eq_true h

lemma leftOdd_add_int (k : ℤ) : L.leftOdd i (t + k) = L.leftOdd i t := by
  classical
  exact decide_eq_decide.2 (by rw [L.shadow_add_int, L.deriv_shadow_add_int])

/-- A point to which no second parameter is drawn. -/
lemma eq_of_shadow_eq (hs : ¬L.IsDoublePoint (i, t)) (h : L.shadow j u = L.shadow i t) :
    j = i ∧ ∃ k : ℤ, u = t + k := by
  by_contra hne
  exact hs (L.isDoublePoint_of_eq (q := (j, u)) h fun ⟨e, k, hk⟩ =>
    hne ⟨e, -k, by simp only at hk; push_cast; linarith⟩)

lemma isDoublePoint_congr {p q : Fin L.numComponents × ℝ} (h : SameParam p q) :
    L.IsDoublePoint p ↔ L.IsDoublePoint q := by
  obtain ⟨i, t⟩ := p
  obtain ⟨j, u⟩ := q
  obtain ⟨e, k, hk⟩ := h
  simp only at e hk
  subst e hk
  exact (L.isDoublePoint_iff_of_eq_add_int i t k).symm

/-- Near a point of the plane the shadow comes from given neighbourhoods of its parameters. -/
theorem eventually_mem_of_shadow_eq {p : ℝ × ℝ} {U : Fin L.numComponents → Set ℝ}
    (hU : ∀ l, IsOpen (U l)) (hper : ∀ l u (k : ℤ), u ∈ U l → u + k ∈ U l)
    (hp : ∀ l u, L.shadow l u = p → u ∈ U l) :
    ∀ᶠ q in 𝓝 p, ∀ l u, L.shadow l u = q → u ∈ U l := by
  have hK : IsClosed (⋃ l, L.shadow l '' (Icc (0 : ℝ) 1 \ U l)) :=
    isClosed_iUnion_of_finite fun l =>
      ((isCompact_Icc.diff (hU l)).image (L.contDiff_shadow_infty l).continuous).isClosed
  have hmem : p ∉ ⋃ l, L.shadow l '' (Icc (0 : ℝ) 1 \ U l) := fun h => by
    obtain ⟨l, u, hu, e⟩ := mem_iUnion.1 h
    exact hu.2 (hp l u e)
  filter_upwards [hK.isOpen_compl.mem_nhds hmem] with q hq l u hu
  by_contra hn
  refine hq (mem_iUnion.2 ⟨l, u + (-⌊u⌋ : ℤ), ⟨⟨?_, ?_⟩, fun h => hn ?_⟩, ?_⟩)
  · push_cast; linarith [Int.floor_le u]
  · push_cast; linarith [Int.lt_floor_add_one u]
  · simpa using hper l _ ⌊u⌋ h
  · rw [L.shadow_add_int]; exact hu

/-- In small coordinates about a point of the shadow the shadow lies on the axes. -/
theorem exists_axes (F : PlaneFrame) (hfst : F.fst = L.shadow i) {G : Fin L.numComponents → Prop}
    (hsnd : ∀ l, G l → F.snd = L.shadow l)
    (hpre : ∀ l u, L.shadow l u = F.fst F.fstTime →
      (l = i ∧ ∃ k : ℤ, u = F.fstTime + k) ∨ (G l ∧ ∃ k : ℤ, u = F.sndTime + k)) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), ⇑φ = F.map ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      F.square ρ ⊆ φ.source ∧ ∀ x ∈ F.square ρ, ∀ l u, L.shadow l u = F.map x →
        (x.2 = F.sndTime ∧ l = i ∧ ∃ k : ℤ, u = x.1 + k) ∨
          (x.1 = F.fstTime ∧ G l ∧ ∃ k : ℤ, u = x.2 + k) := by
  obtain ⟨r, hr, φ, hs, hφ⟩ := F.exists_planeChart
  refine ⟨φ, hφ, ?_⟩
  let U : Fin L.numComponents → Set ℝ := fun l =>
    {u | (l = i ∧ ∃ k : ℤ, |u - (F.fstTime + k)| < r) ∨
    (G l ∧ ∃ k : ℤ, |u - (F.sndTime + k)| < r)}
  have hU : ∀ l, IsOpen (U l) := fun l => isOpen_iff_eventually.2 fun u hu => by
    rcases hu with ⟨e, k, hk⟩ | ⟨e, k, hk⟩
    · exact ((continuous_id.sub continuous_const).abs.continuousAt.eventually
        (eventually_lt_nhds hk)).mono fun v hv => .inl ⟨e, k, hv⟩
    · exact ((continuous_id.sub continuous_const).abs.continuousAt.eventually
        (eventually_lt_nhds hk)).mono fun v hv => .inr ⟨e, k, hv⟩
  have hper : ∀ l u (k : ℤ), u ∈ U l → u + k ∈ U l := by
    rintro l u k (⟨e, m, hm⟩ | ⟨e, m, hm⟩)
    · exact .inl ⟨e, m + k, by push_cast; convert hm using 2; ring⟩
    · exact .inr ⟨e, m + k, by push_cast; convert hm using 2; ring⟩
  have hev := eventually_mem_of_shadow_eq hU hper fun l u h => by
    rcases hpre l u h with ⟨e, k, hk⟩ | ⟨e, k, hk⟩
    exacts [.inl ⟨e, k, by simpa [hk] using hr⟩, .inr ⟨e, k, by simpa [hk] using hr⟩]
  have hcont : Tendsto F.map (𝓝 (F.fstTime, F.sndTime)) (𝓝 (F.fst F.fstTime)) := by
    simpa [F.map_fst_axis] using F.contDiff_map.continuous.tendsto (F.fstTime, F.sndTime)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually hev)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hδ)] with ρ hρ
  have hρr : ρ ≤ r := (hρ.2.le).trans (min_le_left _ _)
  refine ⟨hs ▸ F.square_mono hρr, fun x hx l u hu => ?_⟩
  have hxd : dist x (F.fstTime, F.sndTime) < δ := by
    have hρd : ρ ≤ δ := (hρ.2.le).trans (min_le_right _ _)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith
  have hxs : x ∈ φ.source := hs ▸ F.square_mono hρr hx
  rcases hball hxd l u hu with ⟨e, k, hk⟩ | ⟨e, k, hk⟩
  · subst e
    have hmem : (u - k, F.sndTime) ∈ φ.source :=
      hs ▸ F.mem_square_of_pos (by convert hk using 2; ring)
    have hsh : L.shadow l (u - k) = L.shadow l u := by
      simpa using (L.shadow_add_int l (u - k) k).symm
    have := φ.injOn hmem hxs (by rw [hφ, F.map_fst_axis, hfst, hsh, hu])
    exact .inl ⟨(congrArg Prod.snd this).symm, rfl, k, by linarith [congrArg Prod.fst this]⟩
  · have hmem : (F.fstTime, u - k) ∈ φ.source := by
      have hk' : |u - k - F.sndTime| < r := by convert hk using 2; ring
      rw [abs_lt] at hk'
      rw [hs]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hk'.1], by linarith [hk'.2]⟩⟩
    have hsh : L.shadow l (u - k) = L.shadow l u := by
      simpa using (L.shadow_add_int l (u - k) k).symm
    have := φ.injOn hmem hxs (by rw [hφ, F.map_snd_axis, hsnd l e, hsh, hu])
    exact .inr ⟨(congrArg Prod.fst this).symm, e, k, by linarith [congrArg Prod.snd this]⟩

/-- **Beside a point to which one parameter is drawn the parity is left or right.** -/
theorem exists_windingOdd_near (hL : L.IsGeneric) (hs : ¬L.IsDoublePoint (i, t)) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      ⇑φ = (L.normalFrame i t (hL.immersed i t)).map ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        (L.normalFrame i t (hL.immersed i t)).square ρ ⊆ φ.source ∧
        ∀ x ∈ (L.normalFrame i t (hL.immersed i t)).square ρ,
          (0 < x.2 → L.IsOffShadow (φ x) ∧ L.windingOdd (φ x) = L.leftOdd i t) ∧
          (x.2 < 0 → L.IsOffShadow (φ x) ∧ L.windingOdd (φ x) = !L.leftOdd i t) := by
  set F := L.normalFrame i t (hL.immersed i t) with hF
  set n := turnLeft (deriv (L.shadow i) t) with hn
  obtain ⟨φ, hφ, hax⟩ := L.exists_axes F (i := i) rfl (G := fun _ => False) (fun _ h => h.elim)
    fun l u hu => .inl (eq_of_shadow_eq hs hu)
  refine ⟨φ, hφ, hax.mp (eventually_mem_nhdsWithin.mono fun ρ (hρ : 0 < ρ) hρax => ?_)⟩
  obtain ⟨hsrc, hoff⟩ := hρax
  have hoff' : ∀ x ∈ F.square ρ, x.2 ≠ 0 → L.IsOffShadow (φ x) := fun x hx hx0 l u hu => by
    rcases hoff x hx l u (by rw [hu, hφ]) with h | ⟨-, e, -⟩
    exacts [hx0 h.1, e]
  have hconv : ∀ P : Set (ℝ × ℝ), Convex ℝ P → (∀ x ∈ P, x.2 ≠ 0) →
      ∀ x ∈ F.square ρ ∩ P, ∀ y ∈ F.square ρ ∩ P,
        L.windingOdd (φ y) = L.windingOdd (φ x) := fun P hP hP0 x hx y hy => by
    have hsq : Convex ℝ (F.square ρ) := (convex_Ioo _ _).prod (convex_Ioo _ _)
    refine windingOdd_eq_of_isPreconnected ((hsq.inter hP).isPreconnected.image φ
      (φ.continuousOn.mono fun z hz => hsrc hz.1)) ?_ (mem_image_of_mem φ hx)
        (mem_image_of_mem φ hy)
    rintro _ ⟨z, hz, rfl⟩
    exact hoff' z hz.1 (hP0 z hz.2)
  have hjump := eventually_windingOdd_jump (L := L) (i := i) (t := t)
    (fun j u h => eq_of_shadow_eq hs h) (planeCross_turnLeft_pos (hL.immersed i t))
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), (t, h) ∈ F.square ρ ∧ (t, -h) ∈ F.square ρ ∧ 0 < h := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with h hh
    exact ⟨⟨⟨by simp [F, normalFrame, hρ], by simp [F, normalFrame, hρ]⟩,
      ⟨by simp [F, normalFrame]; linarith [hh.1], by simp [F, normalFrame]; linarith [hh.2]⟩⟩,
      ⟨⟨by simp [F, normalFrame, hρ], by simp [F, normalFrame, hρ]⟩,
      ⟨by simp [F, normalFrame]; linarith [hh.2], by simp [F, normalFrame]; linarith [hh.1]⟩⟩, hh.1⟩
  have hpt : ∀ h : ℝ, φ (t, h) = L.shadow i t + h • n := fun h => by
    simp [hφ, F, normalFrame, PlaneFrame.map, ← hn]
  have hleft : ∀ x ∈ F.square ρ, 0 < x.2 → L.leftOdd i t = L.windingOdd (φ x) := fun x hx hx0 =>
    leftOdd_eq <| hsmall.mono fun h ⟨h1, _, h2⟩ => by
      rw [← hn, ← hpt]
      exact hconv {z | 0 < z.2} (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
        (fun z hz => ne_of_gt hz) x ⟨hx, hx0⟩ (t, h) ⟨h1, h2⟩
  refine ⟨hsrc, fun x hx => ⟨fun hx0 => ⟨hoff' x hx hx0.ne', (hleft x hx hx0).symm⟩,
    fun hx0 => ⟨hoff' x hx hx0.ne, ?_⟩⟩⟩
  obtain ⟨h, ⟨h1, h1', h2⟩, -, -, hj⟩ := (hsmall.and hjump).exists
  rw [hleft (t, h) h1 h2, hpt, ← hj, sub_eq_add_neg, ← neg_smul, ← hpt]
  exact hconv {z | z.2 < 0} (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
    (fun z hz => ne_of_lt hz) (t, -h) ⟨h1', neg_lt_zero.2 h2⟩ x ⟨hx, hx0⟩

/-- Curves that cross a strand from its right to its left near a point to which one parameter is
drawn go from its right parity to its left parity. -/
theorem exists_windingOdd_of_crosses_near (hL : L.IsGeneric) (hs : ¬L.IsDoublePoint (i, t)) :
    ∃ ε > 0, ∀ a, |a - t| < ε → ∀ (c : ℝ → ℝ × ℝ) (c₀ : ℝ × ℝ), HasDerivAt c c₀ 0 →
      c 0 = L.shadow i a → 0 < planeCross (deriv (L.shadow i) a) c₀ → ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (L.IsOffShadow (c h) ∧ L.windingOdd (c h) = L.leftOdd i t) ∧
        (L.IsOffShadow (c (-h)) ∧ L.windingOdd (c (-h)) = !L.leftOdd i t) := by
  set F := L.normalFrame i t (hL.immersed i t) with hF
  obtain ⟨φ, hφ, hnear⟩ := exists_windingOdd_near hL hs
  obtain ⟨r', hr', hside⟩ := F.eventually_side
  obtain ⟨r₁, hr₁, hsign⟩ := F.exists_planeCross_mul_pos
  obtain ⟨ρ, ⟨hsrc, hval⟩, hρ, hρ'⟩ := (hnear.and (Ioo_mem_nhdsGT hr')).exists
  refine ⟨min ρ r₁, lt_min hρ hr₁, fun a ha c c₀ hc hc0 hpos => ?_⟩
  have haρ : |a - F.fstTime| < ρ := ha.trans_le (min_le_left _ _)
  have hK : 0 < planeCross (deriv F.fst a) (deriv F.snd F.sndTime) := by
    have h := hsign a (ha.trans_le (min_le_right _ _))
    have h0 : 0 < planeCross (deriv F.fst F.fstTime) (deriv F.snd F.sndTime) := by
      simp only [F, normalFrame]
      rw [deriv_const_add, deriv_smul_const differentiableAt_id, deriv_id'', one_smul]
      exact planeCross_turnLeft_pos (hL.immersed i t)
    exact (pos_iff_pos_of_mul_pos h).1 h0
  have hmem : (a, F.sndTime) ∈ F.square ρ := F.mem_square_of_pos haρ
  have hto : ∀ᶠ h in 𝓝 (0 : ℝ), ∃ x ∈ F.square ρ, φ x = c h := by
    have hopen : φ '' F.square ρ ∈ 𝓝 (c 0) := by
      have := φ.image_mem_nhds (hsrc hmem) ((F.isOpen_square ρ).mem_nhds hmem)
      rwa [show φ (a, F.sndTime) = c 0 by rw [hφ, F.map_fst_axis, hc0]; rfl] at this
    exact hc.continuousAt.preimage_mem_nhds hopen
  have hev := (hside a (haρ.trans hρ') c c₀ hc (by simpa [F, normalFrame] using hc0)
    (by simpa [F, normalFrame] using hpos.ne')).and hto
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have key : ∀ h : ℝ, h ≠ 0 → ((∀ p ∈ F.square r', F.map p = c h → h ≠ 0 →
      0 < h * (p.2 - F.sndTime) * planeCross (deriv F.fst a) (deriv F.snd F.sndTime) *
        planeCross (deriv F.fst a) c₀) ∧ ∃ x ∈ F.square ρ, φ x = c h) →
      L.IsOffShadow (c h) ∧
        L.windingOdd (c h) = if 0 < h then L.leftOdd i t else !L.leftOdd i t := by
    rintro h hh ⟨hp, x, hx, hxc⟩
    have hsgn := hp x (F.square_mono hρ'.le hx) (by rw [← hφ, hxc]) hh
    have h2 : 0 < h * x.2 := by
      have hc' : 0 < planeCross (deriv F.fst a) c₀ := by simpa [F, normalFrame] using hpos
      have := (pos_iff_pos_of_mul_pos ((pos_iff_pos_of_mul_pos hsgn).2 hc')).2 hK
      simpa [F, normalFrame] using this
    rw [← hxc]
    rcases hh.lt_or_gt with hneg | hpos'
    · rw [if_neg hneg.not_gt]
      exact (hval x hx).2 (by nlinarith)
    · rw [if_pos hpos']
      exact (hval x hx).1 (by nlinarith)
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds,
    (hneg.eventually hev).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with h h1 h2 (hh : 0 < h)
  refine ⟨?_, ?_⟩
  · simpa [if_pos hh] using key h hh.ne' h1
  · have := key (-h) (neg_ne_zero.2 hh.ne') h2
    rwa [if_neg (neg_nonpos.2 hh.le).not_gt] at this

/-- A curve that crosses a strand from its right to its left at a point to which one parameter is
drawn goes from its right parity to its left parity. -/
theorem eventually_windingOdd_of_crosses (hL : L.IsGeneric) (hs : ¬L.IsDoublePoint (i, t))
    {c : ℝ → ℝ × ℝ} {c₀ : ℝ × ℝ} (hc : HasDerivAt c c₀ 0) (h0 : c 0 = L.shadow i t)
    (hpos : 0 < planeCross (deriv (L.shadow i) t) c₀) : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (L.IsOffShadow (c h) ∧ L.windingOdd (c h) = L.leftOdd i t) ∧
      (L.IsOffShadow (c (-h)) ∧ L.windingOdd (c (-h)) = !L.leftOdd i t) :=
  let ⟨_, hε, h⟩ := exists_windingOdd_of_crosses_near hL hs
  h t (by simpa using hε) c c₀ hc h0 hpos

/-- **The parity on the left is constant near a point to which one parameter is drawn.** -/
theorem eventually_leftOdd_eq (hL : L.IsGeneric) (hs : ¬L.IsDoublePoint (i, t)) :
    ∀ᶠ a in 𝓝 t, L.leftOdd i a = L.leftOdd i t := by
  obtain ⟨ε, hε, h⟩ := exists_windingOdd_of_crosses_near hL hs
  filter_upwards [Metric.ball_mem_nhds t hε] with a ha
  refine leftOdd_eq ((h a (by simpa [Real.dist_eq] using ha)
    (fun v => L.shadow i a + v • turnLeft (deriv (L.shadow i) a))
    (turnLeft (deriv (L.shadow i) a)) ?_ (by simp)
    (planeCross_turnLeft_pos (hL.immersed i a))).mono fun _ h => h.1.2)
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (L.shadow i a)

/-- Between double points the parity on the left is constant. -/
theorem leftOdd_eq_of_isPreconnected (hL : L.IsGeneric) {S : Set ℝ} (hS : IsPreconnected S)
    (hoff : ∀ a ∈ S, ¬L.IsDoublePoint (i, a)) (ht : t ∈ S) (hu : u ∈ S) :
    L.leftOdd i u = L.leftOdd i t :=
  hS.constant (f := L.leftOdd i) (fun a ha => (continuousAt_const.congr
    ((eventually_leftOdd_eq hL (hoff a ha)).mono fun _ h => h.symm)).continuousWithinAt) hu ht

/-- The quarters at a crossing, the first strand crossed by the second from right to left. -/
private theorem exists_leftOdd_crossing_of_pos (hL : L.IsGeneric) (hne : ¬SameParam (i, t) (j, u))
    (hmeet : L.shadow i t = L.shadow j u)
    (hpos : 0 < planeCross (deriv (L.shadow i) t) (deriv (L.shadow j) u)) :
    ∃ v, ∀ᶠ a in 𝓝[>] (0 : ℝ), L.leftOdd i (t - a) = v ∧ L.leftOdd j (u + a) = v ∧
      L.leftOdd i (t + a) = !v ∧ L.leftOdd j (u - a) = !v := by
  let F : PlaneFrame := ⟨L.shadow i, L.shadow j, t, u, L.contDiff_shadow_infty i,
    L.contDiff_shadow_infty j, hmeet, hpos.ne'⟩
  obtain ⟨φ, hφ, hax⟩ := L.exists_axes F (i := i) rfl (G := fun l => l = j)
    (fun _ h => h ▸ rfl) fun l w hw => by
    rcases hL.sameParam_or (p := (i, t)) (q := (l, w)) (r := (j, u)) hw.symm hmeet with
      ⟨e, k, hk⟩ | h | ⟨e, k, hk⟩
    · exact .inl ⟨e.symm, k, hk⟩
    · exact absurd h hne
    · obtain rfl : l = j := e
      exact .inr ⟨rfl, -k, by
        simp only [F] at hk ⊢
        push_cast
        linarith⟩
  obtain ⟨ρ, ⟨hsrc, hoff⟩, hρ⟩ := (hax.and self_mem_nhdsWithin).exists
  replace hρ : 0 < ρ := hρ
  have hoff' : ∀ x ∈ F.square ρ, x.1 ≠ t → x.2 ≠ u → L.IsOffShadow (φ x) :=
    fun x hx h1 h2 l w hw => by
      rcases hoff x hx l w (by rw [hw, hφ]) with h | h
      exacts [h2 h.1, h1 h.1]
  -- one parity in each quarter
  let Q : Bool → Bool → Set (ℝ × ℝ) := fun s s' =>
    (if s then Ioo t (t + ρ) else Ioo (t - ρ) t) ×ˢ (if s' then Ioo u (u + ρ) else Ioo (u - ρ) u)
  have hQsub : ∀ s s', ∀ x ∈ Q s s', x ∈ F.square ρ ∧ x.1 ≠ t ∧ x.2 ≠ u := by
    rintro s s' ⟨x, y⟩ ⟨hx, hy⟩
    cases s <;> cases s' <;> simp only [Bool.false_eq_true, if_false, if_true, mem_Ioo] at hx hy <;>
      exact ⟨⟨⟨by simp only [F]; linarith, by simp only [F]; linarith⟩,
        ⟨by simp only [F]; linarith, by simp only [F]; linarith⟩⟩,
        by simp only; intro h; linarith, by simp only; intro h; linarith⟩
  have hQ : ∀ s s', ∀ x ∈ Q s s', ∀ y ∈ Q s s', L.windingOdd (φ y) = L.windingOdd (φ x) :=
    fun s s' x hx y hy => by
    have hc : IsPreconnected (Q s s') := by
      refine (Convex.prod ?_ ?_).isPreconnected <;> split <;> exact convex_Ioo _ _
    refine windingOdd_eq_of_isPreconnected (hc.image φ (φ.continuousOn.mono fun z hz =>
      hsrc (hQsub s s' z hz).1)) ?_ (mem_image_of_mem φ hx) (mem_image_of_mem φ hy)
    rintro _ ⟨z, hz, rfl⟩
    exact hoff' z (hQsub s s' z hz).1 (hQsub s s' z hz).2.1 (hQsub s s' z hz).2.2
  let q : Bool → Bool → Bool := fun s s' => L.windingOdd
    (φ (if s then t + ρ / 2 else t - ρ / 2, if s' then u + ρ / 2 else u - ρ / 2))
  have hqmem : ∀ s s', ((if s then t + ρ / 2 else t - ρ / 2,
      if s' then u + ρ / 2 else u - ρ / 2) : ℝ × ℝ) ∈ Q s s' := fun s s' => by
    cases s <;> cases s' <;> simp [Q, hρ]
  have hQq : ∀ s s', ∀ x ∈ Q s s', L.windingOdd (φ x) = q s s' := fun s s' x hx =>
    hQ s s' _ (hqmem s s') x hx
  -- a short way along a strand
  have hcr₁ : ∀ᶠ a in 𝓝 (0 : ℝ),
      0 < planeCross (deriv (L.shadow i) (t + a)) (deriv (L.shadow j) u) := by
    have := (L.contDiff_shadow_infty i).continuous_deriv (by simp)
    refine ContinuousAt.eventually_lt continuousAt_const ?_ (by simpa using hpos)
    unfold planeCross
    fun_prop
  have hcr₂ : ∀ᶠ a in 𝓝 (0 : ℝ),
      0 < planeCross (deriv (L.shadow i) t) (deriv (L.shadow j) (u + a)) := by
    have := (L.contDiff_shadow_infty j).continuous_deriv (by simp)
    refine ContinuousAt.eventually_lt continuousAt_const ?_ (by simpa using hpos)
    unfold planeCross
    fun_prop
  -- small parameters
  have hsmall : ∀ a : ℝ, a ≠ 0 → |a| < ρ →
      ¬L.IsDoublePoint (i, t + a) ∧ ¬L.IsDoublePoint (j, u + a) := by
    intro a ha ha'
    rw [abs_lt] at ha'
    refine ⟨?_, ?_⟩ <;> rintro ⟨⟨l, w⟩, -, hne', he⟩ <;> simp only at hne' he
    · have hmem : (t + a, u) ∈ F.square ρ :=
        F.mem_square_of_pos (by simpa [F, abs_lt] using ha')
      rcases hoff (t + a, u) hmem l w (by rw [he, F.map_fst_axis]) with ⟨-, rfl, k, hk⟩ | ⟨h, -, -⟩
      · exact hne' ⟨rfl, -k, by simp only at hk; push_cast; linarith⟩
      · simp [F, ha] at h
    · have hmem : (t, u + a) ∈ F.square ρ :=
        ⟨⟨by simp [F, hρ], by simp [F, hρ]⟩,
          ⟨by simp only [F]; linarith [ha'.1], by simp only [F]; linarith [ha'.2]⟩⟩
      rcases hoff (t, u + a) hmem l w (by rw [he]; exact (F.map_snd_axis _).symm) with
        ⟨h, -, -⟩ | ⟨-, rfl, k, hk⟩
      · simp [F, ha] at h
      · exact hne' ⟨rfl, -k, by simp only at hk; push_cast; linarith⟩
  refine ⟨q false true, ?_⟩
  filter_upwards [hcr₁.filter_mono nhdsWithin_le_nhds, hcr₂.filter_mono nhdsWithin_le_nhds,
    ((by simpa using (continuous_neg (G := ℝ)).tendsto 0 :
      Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0)).eventually hcr₁).filter_mono nhdsWithin_le_nhds,
    ((by simpa using (continuous_neg (G := ℝ)).tendsto 0 :
      Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0)).eventually hcr₂).filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT hρ] with a hi hj hi' hj' ha
  have hdi := ((L.contDiff_shadow_infty i).differentiable (by simp) t).hasDerivAt
  have hdj := ((L.contDiff_shadow_infty j).differentiable (by simp) u).hasDerivAt
  have hsh : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < ρ :=
    mem_of_superset (Ioo_mem_nhdsGT hρ) fun h hh => hh
  -- across the first strand
  have first : ∀ (b : ℝ) (s : Bool), b ≠ 0 → |b| < ρ →
      (∀ y ∈ Ioo 0 ρ, (t + b, u + y) ∈ Q s true ∧ (t + b, u - y) ∈ Q s false) →
      0 < planeCross (deriv (L.shadow i) (t + b)) (deriv (L.shadow j) u) →
      q s true = L.leftOdd i (t + b) ∧ q s false = !L.leftOdd i (t + b) := by
    intro b s hb hb' hmem hcr
    have hdc : HasDerivAt (fun h => F.map (t + b, u + h)) (deriv (L.shadow j) u) 0 := by
      simpa [F, PlaneFrame.map] using ((HasDerivAt.comp_const_add u 0
        (by simpa using hdj)).const_add (L.shadow i (t + b))).sub_const (L.shadow i t)
    obtain ⟨h, ⟨⟨-, h1⟩, -, h2⟩, hh⟩ := ((eventually_windingOdd_of_crosses hL
      (hsmall b hb hb').1 hdc (by simp [F, PlaneFrame.map, hmeet]) hcr).and hsh).exists
    obtain ⟨m1, m2⟩ := hmem h hh
    rw [← hQq s true _ m1, ← hQq s false _ m2, hφ]
    exact ⟨h1, by rwa [sub_eq_add_neg]⟩
  -- across the second strand
  have second : ∀ (b : ℝ) (s : Bool), b ≠ 0 → |b| < ρ →
      (∀ x ∈ Ioo 0 ρ, (t - x, u + b) ∈ Q false s ∧ (t + x, u + b) ∈ Q true s) →
      0 < planeCross (deriv (L.shadow i) t) (deriv (L.shadow j) (u + b)) →
      q false s = L.leftOdd j (u + b) ∧ q true s = !L.leftOdd j (u + b) := by
    intro b s hb hb' hmem hcr
    have hdc : HasDerivAt (fun h => F.map (t - h, u + b)) (-deriv (L.shadow i) t) 0 := by
      simpa [F, PlaneFrame.map] using ((HasDerivAt.comp_const_sub t 0
        (by simpa using hdi)).add_const (L.shadow j (u + b))).sub_const (L.shadow i t)
    obtain ⟨h, ⟨⟨-, h1⟩, -, h2⟩, hh⟩ := ((eventually_windingOdd_of_crosses hL
      (hsmall b hb hb').2 hdc (by simp [F, PlaneFrame.map])
      (by simp only [planeCross, Prod.fst_neg, Prod.snd_neg] at hcr ⊢; linarith)).and hsh).exists
    obtain ⟨m1, m2⟩ := hmem h hh
    rw [← hQq false s _ m1, ← hQq true s _ m2, hφ]
    exact ⟨h1, by rwa [sub_neg_eq_add] at h2⟩
  obtain ⟨ha0, haρ⟩ := ha
  have habs : |a| < ρ := by rwa [abs_of_pos ha0]
  have habs' : |-a| < ρ := by rwa [abs_neg]
  obtain ⟨A₁, A₂⟩ := first a true ha0.ne' habs (fun y hy => by
    obtain ⟨y1, y2⟩ := hy
    simp only [Q, if_true, Bool.false_eq_true, if_false, mem_prod, mem_Ioo]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith) hi
  obtain ⟨B₁, B₂⟩ := first (-a) false (neg_ne_zero.2 ha0.ne') habs' (fun y hy => by
    obtain ⟨y1, y2⟩ := hy
    simp only [Q, if_true, Bool.false_eq_true, if_false, mem_prod, mem_Ioo]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith) hi'
  obtain ⟨C₁, C₂⟩ := second a true ha0.ne' habs (fun x hx => by
    obtain ⟨x1, x2⟩ := hx
    simp only [Q, if_true, Bool.false_eq_true, if_false, mem_prod, mem_Ioo]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith) hj
  obtain ⟨E₁, E₂⟩ := second (-a) false (neg_ne_zero.2 ha0.ne') habs' (fun x hx => by
    obtain ⟨x1, x2⟩ := hx
    simp only [Q, if_true, Bool.false_eq_true, if_false, mem_prod, mem_Ioo]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith) hj'
  rw [← sub_eq_add_neg] at B₁ B₂ E₁ E₂
  exact ⟨B₁.symm, C₁.symm, by rw [← A₁, C₂, C₁], by rw [← E₁, B₂, B₁]⟩

/-- **At a crossing the parity on the left changes along each strand**, and it is the same before
it on one strand and after it on the other. -/
theorem exists_leftOdd_crossing (hL : L.IsGeneric) (hne : ¬SameParam (i, t) (j, u))
    (hmeet : L.shadow i t = L.shadow j u) :
    ∃ v, ∀ᶠ a in 𝓝[>] (0 : ℝ), L.leftOdd i (t - a) = v ∧ L.leftOdd j (u + a) = v ∧
      L.leftOdd i (t + a) = !v ∧ L.leftOdd j (u - a) = !v := by
  rcases (hL.planeCross_ne_zero hne hmeet).lt_or_gt with h | h
  · obtain ⟨v, hv⟩ := exists_leftOdd_crossing_of_pos hL (fun e => hne e.symm) hmeet.symm
      (by simp only [planeCross] at h ⊢; linarith)
    exact ⟨!v, hv.mono fun a ⟨h1, h2, h3, h4⟩ => ⟨h4, h3, by rw [h2, Bool.not_not],
      by rw [h1, Bool.not_not]⟩⟩
  · exact exists_leftOdd_crossing_of_pos hL hne hmeet h

end Canon.Link

end
