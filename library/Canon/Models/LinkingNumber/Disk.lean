import Canon.Models.LinkingNumber.Knots
import Canon.Models.LinkingNumber.Local

noncomputable section

open Set Function Real
open scoped unitInterval ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Linking.Disk

variable {c : C(I × I, E) → ℤ}

/-- The curve `u ↦ g (a + u (b - a))`. -/
def sg (g : C(ℝ, E)) (a b : ℝ) : C(I, E) := ⟨fun u => g (a + u * (b - a)), by fun_prop⟩

/-- Passages over a closed curve add up over a cut of a segment. -/
theorem pass_sg_split (hc : IsCount c) (g : C(ℝ, E)) (β : C(I, E)) (hβ : β 0 = β 1)
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hoff : ∀ x ∈ Icc a b, ∀ t, g x ≠ β t) :
    pass c (sg g a b) β = pass c (sg g a m) β + pass c (sg g m b) β := by
  have hmem : ∀ u τ : I, a + (u : ℝ) * (m - a + τ * (b - m)) ∈ Icc a b := by
    intro ⟨u, hu0, hu1⟩ ⟨τ, hτ0, hτ1⟩
    have h1 : 0 ≤ τ * (b - m) := mul_nonneg hτ0 (by linarith)
    have h2 : τ * (b - m) ≤ b - m := by nlinarith
    have h3 : 0 ≤ u * (m - a + τ * (b - m)) := mul_nonneg hu0 (by linarith)
    have h4 : u * (m - a + τ * (b - m)) ≤ m - a + τ * (b - m) := by nlinarith
    constructor <;> simp only <;> linarith
  let H : C(I × I × I, E) :=
    ⟨fun p => g (a + (p.2.1 : ℝ) * (m - a + p.1 * (b - m))) - β p.2.2, by fun_prop⟩
  have key := hc.cube H (fun p => sub_ne_zero.2 (hoff _ (hmem _ _) _))
  have f01 : face H 0 1 = (sg g a b).comp ContinuousMap.fst - β.comp ContinuousMap.snd :=
    ContinuousMap.ext fun p => by simp [face, H, sg]
  have f00 : face H 0 0 = (sg g a m).comp ContinuousMap.fst - β.comp ContinuousMap.snd :=
    ContinuousMap.ext fun p => by simp [face, H, sg]
  have f11 : face H 1 1 = (sg g m b).comp ContinuousMap.fst - β.comp ContinuousMap.snd :=
    ContinuousMap.ext fun p => by simp [face, H, sg]; ring_nf
  have f10 : c (face H 1 0) = 0 := by
    rw [show face H 1 0 = (⟨fun v => g a - β v, by fun_prop⟩ : C(I, E)).comp ContinuousMap.snd
      from ContinuousMap.ext fun p => by simp [face, H]]
    exact (hc.deg _ fun v => sub_ne_zero.2 (hoff a ⟨le_rfl, ham.trans hmb⟩ _)).2
  have f2 : c (face H 2 1) = c (face H 2 0) := by
    congr 1; ext p : 1
    show g _ - β 1 = g _ - β 0
    rw [hβ]; rfl
  unfold pass
  rw [f01, f00, f11, f10, f2] at key
  omega

/-- The horizontal line `x ↦ F (x, y)`. -/
def hor (F : C(ℝ × ℝ, E)) (y : ℝ) : C(ℝ, E) := ⟨fun x => F (x, y), by fun_prop⟩

/-- The vertical line `y ↦ F (x, y)`. -/
def ver (F : C(ℝ × ℝ, E)) (x : ℝ) : C(ℝ, E) := ⟨fun y => F (x, y), by fun_prop⟩

/-- Passages over `β` of the counterclockwise boundary of `[a, a'] × [b, b']` under `F`. -/
def bd (c : C(I × I, E) → ℤ) (F : C(ℝ × ℝ, E)) (β : C(I, E)) (a a' b b' : ℝ) : ℤ :=
  pass c (sg (hor F b) a a') β + pass c (sg (ver F a') b b') β -
    pass c (sg (hor F b') a a') β - pass c (sg (ver F a) b b') β

/-- A rectangle whose image misses `β` has no boundary passages (`cube`). -/
theorem bd_eq_zero (hc : IsCount c) (F : C(ℝ × ℝ, E)) (β : C(I, E)) (hβ : β 0 = β 1)
    {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b')
    (hoff : ∀ q ∈ Icc a a' ×ˢ Icc b b', ∀ t, F q ≠ β t) : bd c F β a a' b b' = 0 := by
  have hmem : ∀ x y : I,
      (a + (x : ℝ) * (a' - a), b + (y : ℝ) * (b' - b)) ∈ Icc a a' ×ˢ Icc b b' := by
    intro ⟨x, hx0, hx1⟩ ⟨y, hy0, hy1⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith
  let H : C(I × I × I, E) := ⟨fun p =>
    F (a + (p.1 : ℝ) * (a' - a), b + (p.2.1 : ℝ) * (b' - b)) - β p.2.2, by fun_prop⟩
  have key := hc.cube H (fun p => sub_ne_zero.2 (hoff _ (hmem _ _) _))
  have f01 : face H 0 1 = (sg (ver F a') b b').comp ContinuousMap.fst -
      β.comp ContinuousMap.snd := ContinuousMap.ext fun p => by simp [face, H, sg, ver]
  have f00 : face H 0 0 = (sg (ver F a) b b').comp ContinuousMap.fst -
      β.comp ContinuousMap.snd := ContinuousMap.ext fun p => by simp [face, H, sg, ver]
  have f11 : face H 1 1 = (sg (hor F b') a a').comp ContinuousMap.fst -
      β.comp ContinuousMap.snd := ContinuousMap.ext fun p => by simp [face, H, sg, hor]
  have f10 : face H 1 0 = (sg (hor F b) a a').comp ContinuousMap.fst -
      β.comp ContinuousMap.snd := ContinuousMap.ext fun p => by simp [face, H, sg, hor]
  have f2 : c (face H 2 1) = c (face H 2 0) := by
    congr 1; ext p : 1
    show F _ - β 1 = F _ - β 0
    rw [hβ]; rfl
  unfold bd pass
  rw [f01, f00, f11, f10, f2] at key
  omega

/-- `bd` adds up over a vertical cut. -/
theorem bd_split_x (hc : IsCount c) (F : C(ℝ × ℝ, E)) (β : C(I, E)) (hβ : β 0 = β 1)
    {a m a' b b' : ℝ} (ham : a ≤ m) (hma : m ≤ a')
    (hb : ∀ x ∈ Icc a a', ∀ t, F (x, b) ≠ β t) (hb' : ∀ x ∈ Icc a a', ∀ t, F (x, b') ≠ β t) :
    bd c F β a a' b b' = bd c F β a m b b' + bd c F β m a' b b' := by
  unfold bd
  rw [pass_sg_split hc (hor F b) β hβ ham hma hb, pass_sg_split hc (hor F b') β hβ ham hma hb']
  ring

/-- `bd` adds up over a horizontal cut. -/
theorem bd_split_y (hc : IsCount c) (F : C(ℝ × ℝ, E)) (β : C(I, E)) (hβ : β 0 = β 1)
    {a a' b m b' : ℝ} (hbm : b ≤ m) (hmb : m ≤ b')
    (ha : ∀ y ∈ Icc b b', ∀ t, F (a, y) ≠ β t) (ha' : ∀ y ∈ Icc b b', ∀ t, F (a', y) ≠ β t) :
    bd c F β a a' b b' = bd c F β a a' b m + bd c F β a a' m b' := by
  unfold bd
  rw [pass_sg_split hc (ver F a) β hβ hbm hmb ha, pass_sg_split hc (ver F a') β hβ hbm hmb ha']
  ring

/-- A part of a disjoint union with the other part nonempty has fewer elements. -/
theorem card_lt_left {T1 T2 : Finset (ℝ × ℝ)} (hd : Disjoint T1 T2) {q : ℝ × ℝ} (hq : q ∈ T2) :
    T1.card < (T1 ∪ T2).card := by
  rw [Finset.card_union_of_disjoint hd]
  have := Finset.card_pos.2 ⟨q, hq⟩
  omega

/-- A part of a disjoint union with the other part nonempty has fewer elements. -/
theorem card_lt_right {T1 T2 : Finset (ℝ × ℝ)} (hd : Disjoint T1 T2) {p : ℝ × ℝ} (hp : p ∈ T1) :
    T2.card < (T1 ∪ T2).card := by
  rw [Finset.card_union_of_disjoint hd]
  have := Finset.card_pos.2 ⟨p, hp⟩
  omega

/-- Boundary passages of a rectangle are the sum of the local values at the marked points
inside, when the zeros in a region `K` are marked, none lies on the boundary, and each marked
point has the value `sgn p` on all small rectangles around it. -/
theorem bd_eq_sum (hc : IsCount c) (F : C(ℝ × ℝ, E)) (β : C(I, E)) (hβ : β 0 = β 1)
    (K : Set (ℝ × ℝ)) (S : Finset (ℝ × ℝ)) (sgn : ℝ × ℝ → ℤ)
    (hZ : ∀ q ∈ K, ∀ t, F q = β t → q ∈ S)
    (hloc : ∀ p ∈ S, ∃ ε > 0, ∀ a a' b b' : ℝ, a < p.1 → p.1 < a' → b < p.2 → p.2 < b' →
      a' - a < ε → b' - b < ε → bd c F β a a' b b' = sgn p)
    {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hK : Icc a a' ×ˢ Icc b b' ⊆ K)
    (hS : ∀ p ∈ S, p ∈ Icc a a' ×ˢ Icc b b' → p ∈ Ioo a a' ×ˢ Ioo b b') :
    bd c F β a a' b b' = ∑ p ∈ S with p ∈ Ioo a a' ×ˢ Ioo b b', sgn p := by
  obtain ⟨n, hn⟩ : ∃ n, (S.filter (· ∈ Ioo a a' ×ˢ Ioo b b')).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing a a' b b' with
  | _ n ih =>
  have hZ' : ∀ q ∈ Icc a a' ×ˢ Icc b b', ∀ t, F q = β t →
      q ∈ S.filter (· ∈ Ioo a a' ×ˢ Ioo b b') := fun q hq t h =>
    Finset.mem_filter.2 ⟨hZ q (hK hq) t h, hS q (hZ q (hK hq) t h) hq⟩
  have hbot : ∀ x ∈ Icc a a', ∀ t, F (x, b) ≠ β t := fun x hx t h =>
    lt_irrefl b (Finset.mem_filter.1 (hZ' (x, b) ⟨hx, le_rfl, hb⟩ t h)).2.2.1
  have htop : ∀ x ∈ Icc a a', ∀ t, F (x, b') ≠ β t := fun x hx t h =>
    lt_irrefl b' (Finset.mem_filter.1 (hZ' (x, b') ⟨hx, hb, le_rfl⟩ t h)).2.2.2
  have hlft : ∀ y ∈ Icc b b', ∀ t, F (a, y) ≠ β t := fun y hy t h =>
    lt_irrefl a (Finset.mem_filter.1 (hZ' (a, y) ⟨⟨le_rfl, ha⟩, hy⟩ t h)).2.1.1
  have hrgt : ∀ y ∈ Icc b b', ∀ t, F (a', y) ≠ β t := fun y hy t h =>
    lt_irrefl a' (Finset.mem_filter.1 (hZ' (a', y) ⟨⟨ha, le_rfl⟩, hy⟩ t h)).2.1.2
  rcases Nat.lt_or_ge 1 n with h2 | h1
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (hn ▸ h2)
    have hp' := Finset.mem_filter.1 hp
    have hq' := Finset.mem_filter.1 hq
    by_cases hx : p.1 = q.1
    ·
      have hy : p.2 ≠ q.2 := fun hy => hpq (Prod.ext hx hy)
      obtain ⟨p, hp', q, hq', hlt⟩ : ∃ p, (p ∈ S ∧ p ∈ Ioo a a' ×ˢ Ioo b b') ∧ ∃ q,
          (q ∈ S ∧ q ∈ Ioo a a' ×ˢ Ioo b b') ∧ p.2 < q.2 :=
        (lt_or_gt_of_ne hy).elim (⟨p, hp', q, hq', ·⟩) (⟨q, hq', p, hp', ·⟩)
      obtain ⟨m, ⟨hm1, hm2⟩, hmS⟩ := (Set.Ioo_infinite hlt).exists_notMem_finset
        (S.image Prod.snd)
      have hsnd : ∀ r ∈ S, r.2 ≠ m := fun r hr h => hmS (Finset.mem_image.2 ⟨r, hr, h⟩)
      have hbm : b < m := hp'.2.2.1.trans hm1
      have hmb : m < b' := hm2.trans hq'.2.2.2
      rw [bd_split_y hc F β hβ hbm.le hmb.le hlft hrgt]
      set T1 := S.filter (· ∈ Ioo a a' ×ˢ Ioo b m)
      set T2 := S.filter (· ∈ Ioo a a' ×ˢ Ioo m b')
      have hT : S.filter (· ∈ Ioo a a' ×ˢ Ioo b b') = T1 ∪ T2 := by
        ext r
        simp only [T1, T2, Finset.mem_union, Finset.mem_filter, mem_prod, mem_Ioo]
        constructor
        · rintro ⟨hrS, h1, h2, h3⟩
          rcases lt_or_gt_of_ne (hsnd r hrS) with h | h
          · exact Or.inl ⟨hrS, h1, h2, h⟩
          · exact Or.inr ⟨hrS, h1, h, h3⟩
        · rintro (⟨hrS, h1, h2, h3⟩ | ⟨hrS, h1, h2, h3⟩)
          · exact ⟨hrS, h1, h2, h3.trans hmb⟩
          · exact ⟨hrS, h1, hbm.trans h2, h3⟩
      have hd : Disjoint T1 T2 := Finset.disjoint_left.2 fun r h h' => by
        simp only [T1, T2, Finset.mem_filter, mem_prod, mem_Ioo] at h h'
        linarith [h.2.2.2, h'.2.2.1]
      have hp1 : p ∈ T1 := Finset.mem_filter.2 ⟨hp'.1, hp'.2.1, hp'.2.2.1, hm1⟩
      have hq2 : q ∈ T2 := Finset.mem_filter.2 ⟨hq'.1, hq'.2.1, hm2, hq'.2.2.2⟩
      rw [hT, Finset.sum_union hd, ih _ (by rw [← hn, hT]; exact card_lt_left hd hq2) ha hbm.le
        (fun r hr => hK ⟨hr.1, hr.2.1, hr.2.2.trans hmb.le⟩) (fun r hr hr' => ?_) rfl,
        ih _ (by rw [← hn, hT]; exact card_lt_right hd hp1) ha hmb.le
        (fun r hr => hK ⟨hr.1, hbm.le.trans hr.2.1, hr.2.2⟩) (fun r hr hr' => ?_) rfl]
      · have := hS r hr ⟨hr'.1, hbm.le.trans hr'.2.1, hr'.2.2⟩
        exact ⟨this.1, lt_of_le_of_ne hr'.2.1 (hsnd r hr).symm, this.2.2⟩
      · have := hS r hr ⟨hr'.1, hr'.2.1, hr'.2.2.trans hmb.le⟩
        exact ⟨this.1, this.2.1, lt_of_le_of_ne hr'.2.2 (hsnd r hr)⟩
    ·
      obtain ⟨p, hp', q, hq', hlt⟩ : ∃ p, (p ∈ S ∧ p ∈ Ioo a a' ×ˢ Ioo b b') ∧ ∃ q,
          (q ∈ S ∧ q ∈ Ioo a a' ×ˢ Ioo b b') ∧ p.1 < q.1 :=
        (lt_or_gt_of_ne hx).elim (⟨p, hp', q, hq', ·⟩) (⟨q, hq', p, hp', ·⟩)
      obtain ⟨m, ⟨hm1, hm2⟩, hmS⟩ := (Set.Ioo_infinite hlt).exists_notMem_finset
        (S.image Prod.fst)
      have hfst : ∀ r ∈ S, r.1 ≠ m := fun r hr h => hmS (Finset.mem_image.2 ⟨r, hr, h⟩)
      have ham : a < m := hp'.2.1.1.trans hm1
      have hma : m < a' := hm2.trans hq'.2.1.2
      rw [bd_split_x hc F β hβ ham.le hma.le hbot htop]
      set T1 := S.filter (· ∈ Ioo a m ×ˢ Ioo b b')
      set T2 := S.filter (· ∈ Ioo m a' ×ˢ Ioo b b')
      have hT : S.filter (· ∈ Ioo a a' ×ˢ Ioo b b') = T1 ∪ T2 := by
        ext r
        simp only [T1, T2, Finset.mem_union, Finset.mem_filter, mem_prod, mem_Ioo]
        constructor
        · rintro ⟨hrS, ⟨h1, h2⟩, h3⟩
          rcases lt_or_gt_of_ne (hfst r hrS) with h | h
          · exact Or.inl ⟨hrS, ⟨h1, h⟩, h3⟩
          · exact Or.inr ⟨hrS, ⟨h, h2⟩, h3⟩
        · rintro (⟨hrS, ⟨h1, h2⟩, h3⟩ | ⟨hrS, ⟨h1, h2⟩, h3⟩)
          · exact ⟨hrS, ⟨h1, h2.trans hma⟩, h3⟩
          · exact ⟨hrS, ⟨ham.trans h1, h2⟩, h3⟩
      have hd : Disjoint T1 T2 := Finset.disjoint_left.2 fun r h h' => by
        simp only [T1, T2, Finset.mem_filter, mem_prod, mem_Ioo] at h h'
        linarith [h.2.1.2, h'.2.1.1]
      have hp1 : p ∈ T1 := Finset.mem_filter.2 ⟨hp'.1, ⟨hp'.2.1.1, hm1⟩, hp'.2.2⟩
      have hq2 : q ∈ T2 := Finset.mem_filter.2 ⟨hq'.1, ⟨hm2, hq'.2.1.2⟩, hq'.2.2⟩
      rw [hT, Finset.sum_union hd, ih _ (by rw [← hn, hT]; exact card_lt_left hd hq2) ham.le hb
        (fun r hr => hK ⟨⟨hr.1.1, hr.1.2.trans hma.le⟩, hr.2⟩) (fun r hr hr' => ?_) rfl,
        ih _ (by rw [← hn, hT]; exact card_lt_right hd hp1) hma.le hb
        (fun r hr => hK ⟨⟨ham.le.trans hr.1.1, hr.1.2⟩, hr.2⟩) (fun r hr hr' => ?_) rfl]
      · have := hS r hr ⟨⟨ham.le.trans hr'.1.1, hr'.1.2⟩, hr'.2⟩
        exact ⟨⟨lt_of_le_of_ne hr'.1.1 (hfst r hr).symm, this.1.2⟩, this.2⟩
      · have := hS r hr ⟨⟨hr'.1.1, hr'.1.2.trans hma.le⟩, hr'.2⟩
        exact ⟨⟨this.1.1, lt_of_le_of_ne hr'.1.2 (hfst r hr)⟩, this.2⟩
  interval_cases n
  ·
    have hT := Finset.card_eq_zero.1 hn
    rw [hT, Finset.sum_empty]
    refine bd_eq_zero hc F β hβ ha hb fun q hq t h => ?_
    have := hZ' q hq t h
    rw [hT] at this
    exact Finset.notMem_empty _ this
  ·
    obtain ⟨p, hT⟩ := Finset.card_eq_one.1 hn
    rw [hT, Finset.sum_singleton]
    have hp := Finset.mem_filter.1 (hT ▸ Finset.mem_singleton_self p)
    obtain ⟨hpS, ⟨hap, hpa⟩, hbp, hpb⟩ := hp
    have off : ∀ x y, a ≤ x → x ≤ a' → b ≤ y → y ≤ b' → (x ≠ p.1 ∨ y ≠ p.2) →
        ∀ t, F (x, y) ≠ β t := by
      intro x y h1 h2 h3 h4 hne t h
      have := hZ' (x, y) ⟨⟨h1, h2⟩, h3, h4⟩ t h
      rw [hT, Finset.mem_singleton] at this
      rcases hne with hne | hne
      · exact hne (congrArg Prod.fst this)
      · exact hne (congrArg Prod.snd this)
    obtain ⟨ε, hε, hloc'⟩ := hloc p hpS
    set m1 := max ((a + p.1) / 2) (p.1 - ε / 4)
    set m2 := min ((p.1 + a') / 2) (p.1 + ε / 4)
    set n1 := max ((b + p.2) / 2) (p.2 - ε / 4)
    set n2 := min ((p.2 + b') / 2) (p.2 + ε / 4)
    have h1a : a < m1 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have h1p : m1 < p.1 := max_lt (by linarith) (by linarith)
    have h1e : p.1 - ε / 4 ≤ m1 := le_max_right _ _
    have h2a : m2 < a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h2p : p.1 < m2 := lt_min (by linarith) (by linarith)
    have h2e : m2 ≤ p.1 + ε / 4 := min_le_right _ _
    have k1a : b < n1 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have k1p : n1 < p.2 := max_lt (by linarith) (by linarith)
    have k1e : p.2 - ε / 4 ≤ n1 := le_max_right _ _
    have k2a : n2 < b' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have k2p : p.2 < n2 := lt_min (by linarith) (by linarith)
    have k2e : n2 ≤ p.2 + ε / 4 := min_le_right _ _
    have z1 : bd c F β a m1 b b' = 0 := bd_eq_zero hc F β hβ h1a.le hb fun q hq =>
      off q.1 q.2 hq.1.1 (by linarith [hq.1.2]) hq.2.1 hq.2.2
        (Or.inl (by linarith [hq.1.2] : q.1 < p.1).ne)
    have z2 : bd c F β m2 a' b b' = 0 := bd_eq_zero hc F β hβ h2a.le hb fun q hq =>
      off q.1 q.2 (by linarith [hq.1.1]) hq.1.2 hq.2.1 hq.2.2
        (Or.inl (by linarith [hq.1.1] : p.1 < q.1).ne')
    have z3 : bd c F β m1 m2 b n1 = 0 := bd_eq_zero hc F β hβ (h1p.trans h2p).le k1a.le
      fun q hq => off q.1 q.2 (by linarith [hq.1.1]) (by linarith [hq.1.2]) hq.2.1
        (by linarith [hq.2.2]) (Or.inr (by linarith [hq.2.2] : q.2 < p.2).ne)
    have z4 : bd c F β m1 m2 n2 b' = 0 := bd_eq_zero hc F β hβ (h1p.trans h2p).le k2a.le
      fun q hq => off q.1 q.2 (by linarith [hq.1.1]) (by linarith [hq.1.2])
        (by linarith [hq.2.1]) hq.2.2 (Or.inr (by linarith [hq.2.1] : p.2 < q.2).ne')
    rw [bd_split_x hc F β hβ (b := b) (b' := b') h1a.le (by linarith) hbot htop, z1,
      bd_split_x hc F β hβ (b := b) (b' := b') (h1p.trans h2p).le h2a.le
        (fun x hx => off x b (by linarith [hx.1]) hx.2 le_rfl hb (Or.inr hbp.ne))
        (fun x hx => off x b' (by linarith [hx.1]) hx.2 hb le_rfl (Or.inr hpb.ne')), z2,
      bd_split_y hc F β hβ (a := m1) (a' := m2) k1a.le (k1p.trans hpb).le
        (fun y hy => off m1 y h1a.le (by linarith) hy.1 hy.2 (Or.inl h1p.ne))
        (fun y hy => off m2 y (by linarith) h2a.le hy.1 hy.2 (Or.inl h2p.ne')), z3,
      bd_split_y hc F β hβ (a := m1) (a' := m2) (k1p.trans k2p).le k2a.le
        (fun y hy => off m1 y h1a.le (by linarith) (by linarith [hy.1]) hy.2 (Or.inl h1p.ne))
        (fun y hy => off m2 y (by linarith) h2a.le (by linarith [hy.1]) hy.2
          (Or.inl h2p.ne')), z4,
      hloc' m1 m2 n1 n2 h1p h2p k1p k2p (by linarith) (by linarith)]
    ring

/-- The chart `(r, θ) ↦ (1 - r) c₀ + r e^{2πiθ}` of the closed unit disk, centred at `c₀`. -/
def chart (c₀ : ℂ) (q : ℝ × ℝ) : ℂ := (1 - q.1) * c₀ + q.1 * (Circle.exp (2 * π * q.2) : ℂ)

/-- The chart is smooth. -/
theorem chart_contDiff (c₀ : ℂ) : ContDiff ℝ ∞ (chart c₀) := by
  have hof : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold chart
  simp_rw [Circle.coe_exp]
  fun_prop

/-- The chart maps the unit square into the closed unit disk. -/
theorem norm_chart_le {c₀ : ℂ} (hc : ‖c₀‖ < 1) {q : ℝ × ℝ} (hq : q ∈ Icc 0 1 ×ˢ Icc 0 1) :
    ‖chart c₀ q‖ ≤ 1 := by
  obtain ⟨⟨h0, h1⟩, -⟩ := hq
  unfold chart
  calc _ ≤ ‖((1 - q.1 : ℝ) : ℂ) * c₀‖ + ‖(q.1 : ℂ) * (Circle.exp (2 * π * q.2) : ℂ)‖ := by
        push_cast; exact norm_add_le _ _
    _ = (1 - q.1) * ‖c₀‖ + q.1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0, mul_one]
    _ ≤ 1 := by nlinarith

/-- Points of the circle have `re² + im² = 1`. -/
theorem normSq_circle (θ : ℝ) :
    (Circle.exp θ : ℂ).re ^ 2 + (Circle.exp θ : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe (Circle.exp θ)
  rw [Complex.normSq_apply] at this
  nlinarith

/-- Points of the open disk have `re² + im² < 1`. -/
theorem normSq_lt {c₀ : ℂ} (hc : ‖c₀‖ < 1) : c₀.re ^ 2 + c₀.im ^ 2 < 1 := by
  have h := Complex.sq_norm c₀
  rw [Complex.normSq_apply] at h
  nlinarith [norm_nonneg c₀]

/-- The velocity `d/dt B(e^{it})` of a parametrized knot. -/
def vel (B : ParametrizedKnot) (t : ℝ) : ℝ³ := deriv (fun t => B (Circle.exp t)) t

/-- The frame determinant `det(∂₁G, ∂₂G, B'(t))` of a map of the plane at `p`. -/
def planeDet (G : ℝ × ℝ → ℝ³) (B : ParametrizedKnot) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  Matrix.det (Matrix.of ![⇑(fderiv ℝ G p (1, 0)), ⇑(fderiv ℝ G p (0, 1)), ⇑(vel B t)])

/-- The frame determinant `det(∂ₓD(w), ∂ᵧD(w), B'(t))` of a map `D : ℂ → ℝ³`. -/
def diskDet (D : ℂ → ℝ³) (B : ParametrizedKnot) (w : ℂ) (t : ℝ) : ℝ :=
  Matrix.det (Matrix.of ![⇑(fderiv ℝ D w 1), ⇑(fderiv ℝ D w Complex.I), ⇑(vel B t)])

/-- The parameters `w` of the closed unit disk with `D w` on `B`. -/
def diskHits (D : ℂ → ℝ³) (B : ParametrizedKnot) : Set ℂ :=
  {w | w ∈ Metric.closedBall (0 : ℂ) 1 ∧ D w ∈ range B}

open scoped Classical in
/-- The sign of `diskDet` at a point `w` of `D` on `B`, and `0` if `D w` is not on `B`. -/
def diskSign (D : ℂ → ℝ³) (B : ParametrizedKnot) (w : ℂ) : ℤ :=
  if ∃ t, D w = B (Circle.exp t) ∧ 0 < diskDet D B w t then 1
  else if ∃ t, D w = B (Circle.exp t) ∧ diskDet D B w t < 0 then -1 else 0

/-- The radial derivative of the chart. -/
theorem chart_d1 (c₀ : ℂ) (r θ : ℝ) :
    fderiv ℝ (chart c₀) (r, θ) (1, 0) = (Circle.exp (2 * π * θ) : ℂ) - c₀ := by
  have hd := (chart_contDiff c₀).differentiable (by simp) (r, θ)
  have h1 : HasDerivAt (fun s : ℝ => chart c₀ (s, θ)) (fderiv ℝ (chart c₀) (r, θ) (1, 0)) r :=
    hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, θ)) r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ))
  have h2 : HasDerivAt (fun s : ℝ => chart c₀ (s, θ)) ((Circle.exp (2 * π * θ) : ℂ) - c₀) r := by
    have := ((hasDerivAt_id r).ofReal_comp.mul_const ((Circle.exp (2 * π * θ) : ℂ) - c₀)
      ).const_add c₀
    have e : (fun s : ℝ => chart c₀ (s, θ)) =
        fun x => c₀ + ((id x : ℝ) : ℂ) * ((Circle.exp (2 * π * θ) : ℂ) - c₀) := by
      funext s; simp only [chart, id]; ring
    rw [e]
    exact this.congr_deriv (by simp)
  exact h1.unique h2

/-- The angular derivative of the chart. -/
theorem chart_d2 (c₀ : ℂ) (r θ : ℝ) :
    fderiv ℝ (chart c₀) (r, θ) (0, 1) =
      r * (Complex.exp ((2 * π * θ : ℝ) * Complex.I) * ((2 * π : ℝ) * Complex.I)) := by
  have hd := (chart_contDiff c₀).differentiable (by simp) (r, θ)
  have h1 : HasDerivAt (fun s : ℝ => chart c₀ (r, s)) (fderiv ℝ (chart c₀) (r, θ) (0, 1)) θ :=
    hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (r, s)) θ
      ((hasDerivAt_const θ r).prodMk (hasDerivAt_id θ))
  have h2 : HasDerivAt (fun s : ℝ => chart c₀ (r, s))
      (r * (Complex.exp ((2 * π * θ : ℝ) * Complex.I) * ((2 * π : ℝ) * Complex.I))) θ := by
    have hin : HasDerivAt (fun s : ℝ => ((2 * π * s : ℝ) : ℂ) * Complex.I)
        ((2 * π : ℝ) * Complex.I) θ := by
      have := (((hasDerivAt_id θ).const_mul (2 * π)).ofReal_comp).mul_const Complex.I
      simpa using this
    have := (hin.cexp.const_mul (r : ℂ)).const_add ((1 - r) * c₀)
    have e : (fun s : ℝ => chart c₀ (r, s)) =
        fun x => (1 - (r : ℂ)) * c₀ + r * Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I) := by
      funext s; simp only [chart, Circle.coe_exp]
    rw [e]
    exact this
  exact h1.unique h2

/-- The chart has positive Jacobian off `r = 0`, so it scales the frame determinant. -/
theorem planeDet_chart (D : ℂ → ℝ³) (hD : ContDiff ℝ ∞ D) (B : ParametrizedKnot)
    {c₀ : ℂ} (hc : ‖c₀‖ < 1) (q : ℝ × ℝ) (hq : 0 < q.1) (t : ℝ) :
    ∃ J > 0, planeDet (D ∘ chart c₀) B q t = J * diskDet D B (chart c₀ q) t := by
  obtain ⟨r, θ⟩ := q
  simp only at hq
  set L := fderiv ℝ D (chart c₀ (r, θ))
  have hD := hD.differentiable (by simp) (chart c₀ (r, θ))
  have hd := (chart_contDiff c₀).differentiable (by simp) (r, θ)
  have hcomp : ∀ v, fderiv ℝ (D ∘ chart c₀) (r, θ) v =
      L (fderiv ℝ (chart c₀) (r, θ) v) := by
    intro v; rw [fderiv_comp (r, θ) hD hd]; rfl
  have hL : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := by
    intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  set z1 := fderiv ℝ (chart c₀) (r, θ) (1, 0) with hz1
  set z2 := fderiv ℝ (chart c₀) (r, θ) (0, 1) with hz2
  have h1re : z1.re = Real.cos (2 * π * θ) - c₀.re := by
    rw [hz1, chart_d1, Circle.coe_exp]; generalize 2 * π * θ = φ
    simp [Complex.exp_ofReal_mul_I_re]
  have h1im : z1.im = Real.sin (2 * π * θ) - c₀.im := by
    rw [hz1, chart_d1, Circle.coe_exp]; generalize 2 * π * θ = φ
    simp [Complex.exp_ofReal_mul_I_im]
  have h2re : z2.re = -(r * (2 * π) * Real.sin (2 * π * θ)) := by
    rw [hz2, chart_d2]; generalize 2 * π * θ = φ
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  have h2im : z2.im = r * (2 * π) * Real.cos (2 * π * θ) := by
    rw [hz2, chart_d2]; generalize 2 * π * θ = φ
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  refine ⟨z1.re * z2.im - z1.im * z2.re, ?_, ?_⟩
  · have hn := normSq_lt hc
    have hcs := Real.sin_sq_add_cos_sq (2 * π * θ)
    have hlt : c₀.re * Real.cos (2 * π * θ) + c₀.im * Real.sin (2 * π * θ) < 1 := by
      nlinarith [sq_nonneg (c₀.re * Real.sin (2 * π * θ) - c₀.im * Real.cos (2 * π * θ)),
        sq_nonneg (c₀.re * Real.cos (2 * π * θ) + c₀.im * Real.sin (2 * π * θ) - 1)]
    rw [h1re, h1im, h2re, h2im]
    have : 0 < r * (2 * π) := by positivity
    nlinarith
  · unfold planeDet diskDet
    rw [hcomp, hcomp, ← hz1, ← hz2, hL z1, hL z2, Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring

/-- The local disk model for a count `c`: at a transverse point `p` of a smooth map of the
plane over `B`, the counterclockwise boundaries of all small rectangles around `p` pass `B`
with the sign of the frame determinant. -/
def LocalModel (c : C(I × I, E) → ℤ) : Prop :=
  ∀ (G : ℝ × ℝ → ℝ³) (hG : ContDiff ℝ ∞ G) (B : ParametrizedKnot) (p : ℝ × ℝ) (t₀ : ℝ),
    G p = B (Circle.exp t₀) → planeDet G B p t₀ ≠ 0 →
    ∃ ε > 0, ∀ a a' b b' : ℝ, a < p.1 → p.1 < a' → b < p.2 → p.2 < b' → a' - a < ε →
      b' - b < ε → bd c (coords.comp ⟨G, hG.continuous⟩) B.loop a a' b b' =
        SignType.sign (planeDet G B p t₀)

/-- The velocity has period `2π`. -/
theorem velocity_periodic (B : ParametrizedKnot) (t : ℝ) (m : ℤ) :
    vel B (t + m * (2 * π)) = vel B t := by
  unfold vel
  rw [← deriv_comp_add_const]
  congr 1
  funext x
  rw [Circle.periodic_exp.int_mul m x]

/-- At a transverse hit, `diskSign` is the sign of `diskDet` at any parameter of the hit. -/
theorem localSign_eq (D : ℂ → ℝ³) (B : ParametrizedKnot) (w : ℂ)
    (t₀ : ℝ) (hw : D w = B (Circle.exp t₀)) (hne : diskDet D B w t₀ ≠ 0) :
    diskSign D B w = SignType.sign (diskDet D B w t₀) := by
  have hall : ∀ t, D w = B (Circle.exp t) → diskDet D B w t = diskDet D B w t₀ := by
    intro t ht
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 (B.injective' (ht.symm.trans hw))
    unfold diskDet
    rw [velocity_periodic]
  unfold diskSign
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg, if_pos ⟨t₀, hw, h⟩, sign_neg h]
    · rfl
    · rintro ⟨t, ht, hpos⟩
      rw [hall t ht] at hpos
      linarith
  · rw [if_pos ⟨t₀, hw, h⟩, sign_pos h]
    rfl

/-- There is a centre `c₀` in the open disk whose segment to `1` carries no hit. -/
theorem exists_center {A B : ParametrizedKnot} (D : ℂ → ℝ³) (hbd : ∀ z : Circle, D z = A z)
    (hfin : (diskHits D B).Finite) (hAB : Disjoint (range A) (range B)) :
    ∃ c₀ : ℂ, ‖c₀‖ < 1 ∧ ∀ r ∈ Icc (0 : ℝ) 1, D ((1 - r) * c₀ + r) ∉ range B := by
  let g : ℂ → ℝ := fun w => w.im / (1 - w.re)
  obtain ⟨y, ⟨hy1, hy2⟩, hyg⟩ := (Set.Ioo_infinite (by norm_num : (-1 / 2 : ℝ) < 1 / 2)
    ).exists_notMem_finset (hfin.image g).toFinset
  have hc : ‖(y : ℂ) * Complex.I‖ < 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  refine ⟨y * Complex.I, hc, fun r hr hB => ?_⟩
  have e : chart (y * Complex.I) (r, 0) = (1 - r) * (y * Complex.I) + r := by simp [chart]
  rcases eq_or_lt_of_le hr.2 with h1 | h1
  · subst h1
    exact hAB.ne_of_mem ⟨1, rfl⟩ hB (by simpa using (hbd 1).symm)
  · apply hyg
    rw [Set.Finite.mem_toFinset]
    refine ⟨_, ⟨?_, hB⟩, ?_⟩
    · rw [← e]; simpa using norm_chart_le hc ⟨⟨hr.1, hr.2⟩, le_rfl, zero_le_one⟩
    · have : (1 - r) ≠ 0 := by linarith
      simp only [g, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im]
      rw [div_eq_iff (by intro h; apply this; linarith)]
      ring

/-- The chart is injective on the open square. -/
theorem chart_injOn {c₀ : ℂ} (hc : ‖c₀‖ < 1) : InjOn (chart c₀) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rintro ⟨r, θ⟩ ⟨⟨hr0, hr1⟩, hθ0, hθ1⟩ ⟨r', θ'⟩ ⟨⟨hr0', hr1'⟩, hθ0', hθ1'⟩ h
  simp only [chart] at h hr0 hr1 hθ0 hθ1 hr0' hr1' hθ0' hθ1'
  set e := (Circle.exp (2 * π * θ) : ℂ) with he
  set e' := (Circle.exp (2 * π * θ') : ℂ) with he'
  have hn : e.re ^ 2 + e.im ^ 2 = 1 := normSq_circle _
  have hn' : e'.re ^ 2 + e'.im ^ 2 = 1 := normSq_circle _
  have hk := normSq_lt hc
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im] at hre him
  have e1 : r' * e'.re = r * e.re + (r' - r) * c₀.re := by linear_combination -hre
  have e2 : r' * e'.im = r * e.im + (r' - r) * c₀.im := by linear_combination -him
  have hrr : r = r' := by
    have key : (r' - r) * (r' * (1 - (c₀.re ^ 2 + c₀.im ^ 2)) +
        r * ((e.re - c₀.re) ^ 2 + (e.im - c₀.im) ^ 2)) = 0 := by
      linear_combination (r' * e'.re + r * e.re + (r' - r) * c₀.re) * e1 +
        (r' * e'.im + r * e.im + (r' - r) * c₀.im) * e2 - r' ^ 2 * hn' + r' * r * hn
    have pos : 0 < r' * (1 - (c₀.re ^ 2 + c₀.im ^ 2)) +
        r * ((e.re - c₀.re) ^ 2 + (e.im - c₀.im) ^ 2) :=
      add_pos_of_pos_of_nonneg (mul_pos hr0' (by linarith)) (mul_nonneg hr0.le (by positivity))
    rcases mul_eq_zero.1 key with h | h <;> linarith
  subst hrr
  have hee : e = e' := by
    have : (r : ℂ) * e = r * e' := by linear_combination h
    exact mul_left_cancel₀ (by exact_mod_cast hr0.ne') this
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.coe_inj.1 hee)
  have hm' : θ = θ' + m := by have := Real.pi_pos; field_simp at hm; nlinarith
  obtain rfl : m = 0 := by
    have h1 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have h2 : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    omega
  simpa using hm'

/-- Every point of the open disk off the segment from `c₀` to `1` is in the chart. -/
theorem chart_surj {c₀ : ℂ} (hc : ‖c₀‖ < 1) (w : ℂ) (hw : ‖w‖ < 1)
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, w ≠ (1 - r) * c₀ + r) :
    ∃ q ∈ Ioo 0 1 ×ˢ Ioo 0 1, chart c₀ q = w := by
  set u := w - c₀ with hu
  have hu0 : u ≠ 0 := fun h => hseg 0 ⟨le_rfl, zero_le_one⟩ (by
    rw [hu, sub_eq_zero] at h; simp [h])
  set a := u.re ^ 2 + u.im ^ 2 with ha
  set b := c₀.re * u.re + c₀.im * u.im with hb
  set k := c₀.re ^ 2 + c₀.im ^ 2 with hk
  have hk1 : k < 1 := normSq_lt hc
  have hw1 : (c₀.re + u.re) ^ 2 + (c₀.im + u.im) ^ 2 < 1 := by simpa [hu] using normSq_lt hw
  have ha0 : 0 < a := by
    have := Complex.normSq_pos.2 hu0; rw [Complex.normSq_apply] at this; nlinarith
  set Δ := b ^ 2 + a * (1 - k) with hΔ
  have hΔ0 : 0 ≤ Δ := by nlinarith
  set s := Real.sqrt Δ with hs
  have hss : s ^ 2 = Δ := Real.sq_sqrt hΔ0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsab : a + b < s := by
    rcases lt_or_ge (a + b) 0 with h | h
    · linarith
    · rw [hs, Real.lt_sqrt h]; nlinarith
  set l := (s - b) / a with hl
  have hla : l * a = s - b := by rw [hl]; field_simp
  have hl1 : 1 < l := by
    rw [hl, lt_div_iff₀ ha0]; linarith
  have hquad : a * l ^ 2 + 2 * b * l + k - 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : a * (a * l ^ 2 + 2 * b * l + k - 1) = 0)).resolve_left ha0.ne'
    rw [show a * (a * l ^ 2 + 2 * b * l + k - 1) = (l * a) ^ 2 + 2 * b * (l * a) - a * (1 - k)
      by ring, hla]
    nlinarith
  set e : ℂ := c₀ + l * u with he
  have hen : ‖e‖ = 1 := by
    have h2 : ‖e‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [he, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have hexp : (Circle.exp (Complex.arg e) : ℂ) = e := by
    have := Complex.norm_mul_exp_arg_mul_I e
    rw [hen, Complex.ofReal_one, one_mul] at this
    rw [Circle.coe_exp, this]
  have hl0 : 0 < l := by linarith
  have hwe : w = (1 - (1 / l : ℝ)) * c₀ + (1 / l : ℝ) * e := by
    have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
    rw [he, hu]; push_cast; ring_nf; rw [mul_inv_cancel₀ hlc]; ring
  have harg : Complex.arg e ≠ 0 := by
    intro h0
    rw [h0] at hexp
    simp only [Circle.exp_zero, Circle.coe_one] at hexp
    refine hseg (1 / l) ⟨by positivity, ?_⟩ ?_
    · rw [div_le_one hl0]; linarith
    · rw [hwe, ← hexp]; push_cast; ring
  have hr : (1 / l) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [div_lt_one hl0]; exact hl1⟩
  have hπ := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg e
  have h2 := Complex.arg_le_pi e
  rcases lt_or_gt_of_ne harg with hneg | hpos
  · refine ⟨(1 / l, Complex.arg e / (2 * π) + 1), ⟨hr, ?_, ?_⟩, ?_⟩
    · have h3 : -1 < Complex.arg e / (2 * π) := by rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    · have : Complex.arg e / (2 * π) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      linarith
    · have hc2 : Circle.exp (2 * π * (Complex.arg e / (2 * π) + 1)) =
          Circle.exp (Complex.arg e) := by
        rw [show 2 * π * (Complex.arg e / (2 * π) + 1) = Complex.arg e + 2 * π by
          field_simp]
        exact Circle.periodic_exp _
      simp only [chart]
      rw [hc2, hexp, hwe]
  · refine ⟨(1 / l, Complex.arg e / (2 * π)), ⟨hr, by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · have hc2 : Circle.exp (2 * π * (Complex.arg e / (2 * π))) =
          Circle.exp (Complex.arg e) := by
        congr 1; field_simp
      simp only [chart]
      rw [hc2, hexp, hwe]

theorem coords_inj : Injective coords := by
  intro p q h
  simp only [coords, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  ext k
  fin_cases k <;> [exact h.2.2; exact h.1; exact h.2.1]

/-- The map of the plane `q ↦ D (chart c₀ q)`, in the coordinates of the count. -/
def fm (D : ℂ → ℝ³) (hD : ContDiff ℝ ∞ D) (c₀ : ℂ) : C(ℝ × ℝ, E) :=
  coords.comp ⟨fun q => D (chart c₀ q), (hD.comp (chart_contDiff c₀)).continuous⟩

/-- The loop of a knot is closed. -/
theorem loop_closed (B : ParametrizedKnot) : B.loop 0 = B.loop 1 := by
  simp [ParametrizedKnot.loop, loopOf, Circle.exp_two_pi]

/-- The passages of `A` over `B` are the boundary count of the unit square in the chart. -/
theorem pass_eq_bd {c : C(I × I, E) → ℤ} (hc : IsCount c) {A B : ParametrizedKnot}
    (D : ℂ → ℝ³) (hD : ContDiff ℝ ∞ D) (hbd : ∀ z : Circle, D z = A z) (c₀ : ℂ)
    (hc₀ : D c₀ ∉ range B) :
    pass c A.loop B.loop = bd c (fm D hD c₀) B.loop 0 1 0 1 := by
  have h1 : sg (hor (fm D hD c₀) 0) 0 1 = sg (hor (fm D hD c₀) 1) 0 1 :=
    ContinuousMap.ext fun u => by simp [sg, hor, fm, chart]
  have h2 : sg (ver (fm D hD c₀) 1) 0 1 = A.loop := ContinuousMap.ext fun u => by
    simp [sg, ver, fm, chart, ParametrizedKnot.loop, loopOf, -Circle.coe_exp, hbd]
  have h3 : pass c (sg (ver (fm D hD c₀) 0) 0 1) B.loop = 0 := by
    have e : (sg (ver (fm D hD c₀) 0) 0 1).comp ContinuousMap.fst - B.loop.comp ContinuousMap.snd =
        (⟨fun v => coords (D c₀) - B.loop v, by fun_prop⟩ : C(I, E)).comp
          ContinuousMap.snd := ContinuousMap.ext fun p => by simp [sg, ver, fm, chart]
    unfold pass
    rw [e]
    refine (hc.deg _ fun v h => hc₀ ?_).2
    have := coords_inj (sub_eq_zero.1 h)
    exact ⟨_, this.symm⟩
  unfold bd
  rw [h1, h2, h3]
  ring

/-- For every count with the local disk model, a transverse spanning disk of `A` counts the
passages of `A` over `B`. -/
theorem pass_eq_sum {c : C(I × I, E) → ℤ} (hcnt : IsCount c) (hm : LocalModel c)
    (A B : ParametrizedKnot) (hAB : Disjoint (range A) (range B)) (D : ℂ → ℝ³)
    (hD : ContDiff ℝ ∞ D) (hbd : ∀ z : Circle, D z = A z) (hT : (diskHits D B).Finite ∧
      ∀ w ∈ diskHits D B, ∀ t, D w = B (Circle.exp t) → diskDet D B w t ≠ 0) :
    pass c A.loop B.loop = ∑ᶠ w ∈ diskHits D B, diskSign D B w := by
  obtain ⟨c₀, hc, hseg⟩ := exists_center D hbd hT.1 hAB
  have hc₀ : D c₀ ∉ range B := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hA : ∀ z : Circle, D z ∉ range B := fun z h =>
    hAB.ne_of_mem ⟨z, rfl⟩ h (hbd z).symm
  set P := diskHits D B
  set S' := {q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | chart c₀ q ∈ P}
  have hinj : InjOn (chart c₀) S' := (chart_injOn hc).mono fun q hq => hq.1
  have himg : chart c₀ '' S' = P := by
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hq.2
    · intro hw
      have hlt : ‖w‖ < 1 := by
        refine lt_of_le_of_ne (by simpa using hw.1) fun h1 => hA (Circle.exp w.arg) ?_
        have e := Complex.norm_mul_exp_arg_mul_I w
        rw [h1, Complex.ofReal_one, one_mul] at e
        rw [Circle.coe_exp, e]
        exact hw.2
      obtain ⟨q, hq, hqw⟩ := chart_surj hc w hlt fun r hr h => hseg r hr (h ▸ hw.2)
      exact ⟨q, ⟨hq, hqw ▸ hw⟩, hqw⟩
  have hS'fin : S'.Finite := Set.Finite.of_finite_image (himg ▸ hT.1) hinj
  have hZ : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ t, fm D hD c₀ q = B.loop t →
      q ∈ hS'fin.toFinset := by
    intro q hq t h
    have hB : D (chart c₀ q) ∈ range B := ⟨_, (coords_inj h).symm⟩
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hq
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_⟩, lt_of_le_of_ne h2 ?_,
      lt_of_le_of_ne h3 ?_⟩, ?_, hB⟩
    · rintro e; apply hc₀; simpa [chart, ← e] using hB
    · rintro e; apply hA (Circle.exp (2 * π * q.2)); simpa [chart, e] using hB
    · rintro e; apply hseg q.1 ⟨h0, h1⟩; simpa [chart, ← e] using hB
    · rintro e; apply hseg q.1 ⟨h0, h1⟩; simpa [chart, e, Circle.exp_two_pi] using hB
    · simpa using norm_chart_le hc ⟨⟨h0, h1⟩, h2, h3⟩
  have hloc : ∀ p ∈ hS'fin.toFinset, ∃ ε > 0, ∀ a a' b b' : ℝ, a < p.1 → p.1 < a' →
      b < p.2 → p.2 < b' → a' - a < ε → b' - b < ε →
        bd c (fm D hD c₀) B.loop a a' b b' = diskSign D B (chart c₀ p) := by
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    obtain ⟨z, hz⟩ := hp.2.2
    obtain ⟨t₀, rfl⟩ := Circle.exp_surjective z
    have hne := hT.2 _ hp.2 t₀ hz.symm
    obtain ⟨J, hJ, hdet⟩ := planeDet_chart D hD B hc p hp.1.1.1 t₀
    obtain ⟨ε, hε, h⟩ := hm _ (hD.comp (chart_contDiff c₀)) B p t₀ hz.symm
      (by rw [hdet]; exact mul_ne_zero hJ.ne' hne)
    refine ⟨ε, hε, fun a a' b b' h1 h2 h3 h4 h5 h6 => ?_⟩
    rw [localSign_eq D B _ t₀ hz.symm hne]
    refine (h a a' b b' h1 h2 h3 h4 h5 h6).trans ?_
    rw [hdet, sign_mul, sign_pos hJ, one_mul]
  have key := bd_eq_sum hcnt (fm D hD c₀) B.loop (loop_closed B) _ hS'fin.toFinset
    (fun q => diskSign D B (chart c₀ q)) hZ hloc zero_le_one zero_le_one subset_rfl
    fun p hp _ => ((Set.Finite.mem_toFinset _).1 hp).1
  rw [pass_eq_bd hcnt D hD hbd c₀ hc₀, key,
    show P = chart c₀ '' S' from himg.symm,
    finsum_mem_image hinj, finsum_mem_eq_finite_toFinset_sum _ hS'fin,
    Finset.filter_true_of_mem fun q hq => ((Set.Finite.mem_toFinset _).1 hq).1]

open scoped Matrix

open Local (Mat toE Inner vec)

variable {c : C(I × I, E) → ℤ}

/-- The count of the point `P` against the arcs `g [u, v + λ (w - v)]`, `λ ∈ [0, 1]`. -/
def endCount (c : C(I × I, E) → ℤ) (g : C(ℝ, E)) (u v w : ℝ) (P : E) : ℤ :=
  c ⟨fun p => P - g (u + p.2 * (v + p.1 * (w - v) - u)), by fun_prop⟩

/-- Passages over arcs are additive along the second curve, up to the counts of the two ends of
the first curve. -/
theorem pass_arc_add_end (hc : IsCount c) (α : C(I, E)) (g : C(ℝ, E))
    (hne : ∀ s y, α s ≠ g y) (u v w : ℝ) :
    pass c α (arc g u w) = pass c α (arc g u v) + pass c α (arc g v w) +
      (endCount c g u v w (α 1) - endCount c g u v w (α 0)) := by
  let H : C(I × I × I, E) :=
    ⟨fun p => α p.2.1 - g (u + p.2.2 * (v + p.1 * (w - v) - u)), by fun_prop⟩
  have key := hc.cube H (fun p => sub_ne_zero.2 (hne _ _))
  have e : ∀ a' b', α.comp ContinuousMap.fst - (arc g a' b').comp ContinuousMap.snd =
      ⟨fun p => α p.1 - g (a' + p.2 * (b' - a')), by fun_prop⟩ := fun _ _ => rfl
  have f0 : ∀ e', face H 0 e' = ⟨fun p => α p.1 - g (u + p.2 * (v + e' * (w - v) - u)),
      by fun_prop⟩ := fun _ => rfl
  have f1 : ∀ e', face H 1 e' = ⟨fun p => α e' - g (u + p.2 * (v + p.1 * (w - v) - u)),
      by fun_prop⟩ := fun _ => rfl
  have f20 : face H 2 0 = (⟨fun s => α s - g u, by fun_prop⟩ : C(I, E)).comp
      ContinuousMap.snd := ContinuousMap.ext fun p => congrArg (fun x => α p.2 - g x) (by simp)
  have f21 : face H 2 1 = (α.comp ContinuousMap.fst - (arc g v w).comp ContinuousMap.snd).comp
      ContinuousMap.prodSwap :=
    ContinuousMap.ext fun p => congrArg (fun x => α p.2 - g x) (by simp)
  unfold pass endCount
  rw [f0, f0, f1, f1, f20, f21, (hc.deg _ fun s => sub_ne_zero.2 (hne _ _)).2,
    hc.swap _ fun p => sub_ne_zero.2 (hne _ _)] at key
  simp only [e, Set.Icc.coe_one, Set.Icc.coe_zero, one_mul, zero_mul, add_zero,
    add_sub_cancel] at key ⊢
  omega

/-- The boundary count is additive along the second curve when the boundary of the rectangle
misses it. -/
theorem bd_arc_add (hc : IsCount c) (F : C(ℝ × ℝ, E)) (g : C(ℝ, E)) {a a' b b' : ℝ}
    (hne : ∀ x ∈ Icc a a' ×ˢ Icc b b', (x.1 = a ∨ x.1 = a' ∨ x.2 = b ∨ x.2 = b') →
      ∀ t, F x ≠ g t) (ha : a ≤ a') (hb : b ≤ b') (u v w : ℝ) :
    bd c F (arc g u w) a a' b b' = bd c F (arc g u v) a a' b b' + bd c F (arc g v w) a a' b b' := by
  have m1 : ∀ s : I, a + (s : ℝ) * (a' - a) ∈ Icc a a' := fun ⟨s, h0, h1⟩ => by
    constructor <;> simp only <;> nlinarith
  have m2 : ∀ s : I, b + (s : ℝ) * (b' - b) ∈ Icc b b' := fun ⟨s, h0, h1⟩ => by
    constructor <;> simp only <;> nlinarith
  have k1 := pass_arc_add_end hc (sg (hor F b) a a') g (fun s y =>
    hne (a + s * (a' - a), b) ⟨m1 s, le_rfl, hb⟩ (.inr (.inr (.inl rfl))) y) u v w
  have k2 := pass_arc_add_end hc (sg (ver F a') b b') g (fun s y =>
    hne (a', b + s * (b' - b)) ⟨⟨ha, le_rfl⟩, m2 s⟩ (.inr (.inl rfl)) y) u v w
  have k3 := pass_arc_add_end hc (sg (hor F b') a a') g (fun s y =>
    hne (a + s * (a' - a), b') ⟨m1 s, hb, le_rfl⟩ (.inr (.inr (.inr rfl))) y) u v w
  have k4 := pass_arc_add_end hc (sg (ver F a) b b') g (fun s y =>
    hne (a, b + s * (b' - b)) ⟨⟨le_rfl, ha⟩, m2 s⟩ (.inl rfl) y) u v w
  have c1 : sg (hor F b) a a' 1 = sg (ver F a') b b' 0 := by simp [sg, hor, ver]
  have c2 : sg (ver F a') b b' 1 = sg (hor F b') a a' 1 := by simp [sg, hor, ver]
  have c3 : sg (hor F b') a a' 0 = sg (ver F a) b b' 1 := by simp [sg, hor, ver]
  have c4 : sg (ver F a) b b' 0 = sg (hor F b) a a' 0 := by simp [sg, hor, ver]
  rw [c1] at k1; rw [c2] at k2; rw [c3] at k3; rw [c4] at k4
  unfold bd
  omega

/-- The box `[a, a'] × [b, b'] × [u, v] ∋ (x, y, t) ↦ F (x, y) - g t` as a map of the cube. -/
def boxK (F : C(ℝ × ℝ, E)) (g : C(ℝ, E)) (a a' b b' u v : ℝ) : C(I × I × I, E) :=
  ⟨fun p => F (a + p.1 * (a' - a), b + p.2.1 * (b' - b)) - g (u + p.2.2 * (v - u)), by fun_prop⟩

/-- The rectangle minus the point `g t`, as a map of the square. -/
def slab (F : C(ℝ × ℝ, E)) (g : C(ℝ, E)) (a a' b b' t : ℝ) : C(I × I, E) :=
  ⟨fun p => F (a + p.1 * (a' - a), b + p.2 * (b' - b)) - g t, by fun_prop⟩

/-- The faces of the box: its alternating face sum is the boundary count over the arc plus the
difference of its two end slabs. -/
theorem bd_boxK (F : C(ℝ × ℝ, E)) (g : C(ℝ, E)) (a a' b b' u v : ℝ) :
    Local.bd c (boxK F g a a' b b' u v) = bd c F (arc g u v) a a' b b' +
      (c (slab F g a a' b b' v) - c (slab F g a a' b b' u)) := by
  have f01 : face (boxK F g a a' b b' u v) 0 1 =
      (sg (ver F a') b b').comp ContinuousMap.fst - (arc g u v).comp ContinuousMap.snd := by
    ext p <;> simp [face, boxK, sg, ver]
  have f00 : face (boxK F g a a' b b' u v) 0 0 =
      (sg (ver F a) b b').comp ContinuousMap.fst - (arc g u v).comp ContinuousMap.snd := by
    ext p <;> simp [face, boxK, sg, ver]
  have f11 : face (boxK F g a a' b b' u v) 1 1 =
      (sg (hor F b') a a').comp ContinuousMap.fst - (arc g u v).comp ContinuousMap.snd := by
    ext p <;> simp [face, boxK, sg, hor]
  have f10 : face (boxK F g a a' b b' u v) 1 0 =
      (sg (hor F b) a a').comp ContinuousMap.fst - (arc g u v).comp ContinuousMap.snd := by
    ext p <;> simp [face, boxK, sg, hor]
  have f21 : face (boxK F g a a' b b' u v) 2 1 = slab F g a a' b b' v := by
    ext p <;> simp [face, boxK, slab]
  have f20 : face (boxK F g a a' b b' u v) 2 0 = slab F g a a' b b' u := by
    ext p <;> simp [face, boxK, slab]
  unfold Local.bd bd pass
  rw [f01, f00, f11, f10, f21, f20]
  ring

/-- A box which misses the curve has face sum `0`. -/
theorem bd_boxK_eq_zero (hc : IsCount c) (F : C(ℝ × ℝ, E)) (g : C(ℝ, E)) (a a' b b' u v : ℝ)
    (h : ∀ p, boxK F g a a' b b' u v p ≠ 0) : Local.bd c (boxK F g a a' b b' u v) = 0 :=
  hc.cube _ h

/-- `coords` as a continuous linear map. -/
def coordsL : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
  (EuclideanSpace.proj 1).prod ((EuclideanSpace.proj 2).prod (EuclideanSpace.proj 0))

lemma coords_eq (x : EuclideanSpace ℝ (Fin 3)) : coords x = coordsL x := rfl

/-- The curve `u ↦ B (e^{2πiu})` of period `1` in viewing coordinates. -/
def kcurve (B : ParametrizedKnot) : C(ℝ, E) :=
  coords.comp ⟨fun u => B (Circle.exp (2 * π * u)), B.contDiff'.continuous.comp (by fun_prop)⟩

lemma kcurve_add_one (B : ParametrizedKnot) (u : ℝ) : kcurve B (u + 1) = kcurve B u := by
  simp only [kcurve, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_add, mul_one]
  rw [Circle.exp_add, Circle.exp_two_pi, mul_one]

lemma loop_eq_arc (B : ParametrizedKnot) : B.loop = arc (kcurve B) 0 1 := by
  ext u <;> simp [ParametrizedKnot.loop, loopOf, kcurve, arc]

lemma hasDerivAt_kcurve (B : ParametrizedKnot) (t : ℝ) :
    HasDerivAt (kcurve B) ((2 * π) • coords (vel B (2 * π * t))) t := by
  have hB : HasDerivAt (fun s => B (Circle.exp s)) (vel B (2 * π * t)) (2 * π * t) :=
    ((B.contDiff'.differentiable (by simp)) _).hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have := (coordsL.hasFDerivAt (x := B (Circle.exp (2 * π * t)))).comp_hasDerivAt t
    (hB.scomp t h2)
  simpa [kcurve, Function.comp_def, ← coords_eq] using this

lemma aff_eq (a a' x z : ℝ) (h : a < a') :
    a + x * (a' - a) = z + (a' - a) * (x - (z - a) / (a' - a)) := by
  have : a' - a ≠ 0 := by linarith
  field_simp; ring

/-- The map `(x, y, t) ↦ G (x, y) - B (e^{2πit})` in viewing coordinates. -/
def psi (G : ℝ × ℝ → ℝ³) (hG : Continuous G) (B : ParametrizedKnot) (x : E) : E :=
  coords (G (x.1, x.2.1)) - kcurve B x.2.2

lemma continuous_psi (G : ℝ × ℝ → ℝ³) (hG : Continuous G) (B : ParametrizedKnot) :
    Continuous (psi G hG B) := by
  unfold psi; fun_prop

/-- At a transverse point `G p = B (e^{it₀})`, the map `psi` has no other zero nearby, and every
small box around `(p, t₀ / 2π)` has face sum the sign of the frame determinant. -/
theorem exists_box (hc : IsCount c) (G : ℝ × ℝ → ℝ³) (hG : ContDiff ℝ ∞ G) (B : ParametrizedKnot)
    (p : ℝ × ℝ) (t₀ : ℝ) (hGp : G p = B (Circle.exp t₀)) (hdet : planeDet G B p t₀ ≠ 0) :
    ∃ ρ > 0, (∀ h : E, h ≠ 0 → ‖h‖ < ρ →
        psi G hG.continuous B ((p.1, p.2, t₀ / (2 * π)) + h) ≠ 0) ∧
      ∀ d : Fin 3 → ℝ, (∀ i, 0 < d i ∧ d i < ρ) → ∀ q, Inner q →
        Local.bd c (boxMap (psi G hG.continuous B) (continuous_psi G hG.continuous B)
          (p.1, p.2, t₀ / (2 * π)) d q) = SignType.sign (planeDet G B p t₀) := by
  set g := kcurve B with hg
  set t₁ := t₀ / (2 * π) with ht₁
  have h2π : 2 * π * t₁ = t₀ := by rw [ht₁]; field_simp
  let Ψ : E → E := psi G hG.continuous B
  have hΨc : Continuous Ψ := continuous_psi G hG.continuous B
  let p₀ : E := (p.1, p.2, t₁)
  have hΨ0 : Ψ p₀ = 0 := by
    simp only [Ψ, psi, p₀, kcurve, ContinuousMap.comp_apply, ContinuousMap.coe_mk, h2π,
      Prod.mk.eta, hGp, sub_self]
  set DG := fderiv ℝ G p with hDG
  set c1 := coords (DG (1, 0))
  set c2 := coords (DG (0, 1))
  set c3 := (2 * π) • coords (vel B t₀)
  let π12 : E →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let π3 : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L : E →L[ℝ] E :=
    coordsL.comp (DG.comp π12) - ((1 : ℝ →L[ℝ] ℝ).smulRight c3).comp π3
  have hd : HasFDerivAt Ψ L p₀ := by
    have hG' : HasFDerivAt G DG (π12 p₀) := ((hG.differentiable (by simp)) _).hasFDerivAt
    have h1 := coordsL.hasFDerivAt.comp p₀ (hG'.comp p₀ π12.hasFDerivAt)
    have h3 : HasDerivAt g c3 (π3 p₀) := by
      simpa [π3, p₀, h2π] using hasDerivAt_kcurve B t₁
    have h2 := h3.hasFDerivAt.comp p₀ π3.hasFDerivAt
    exact h1.sub h2
  let M : Mat := Matrix.of ![![c1.1, c2.1, -c3.1], ![c1.2.1, c2.2.1, -c3.2.1],
    ![c1.2.2, c2.2.2, -c3.2.2]]
  have hLM : ∀ v, L (toE v) = toE (M *ᵥ v) := by
    intro v
    have e : π12 (toE v) = v 0 • ((1 : ℝ), (0 : ℝ)) + v 1 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [π12, toE]
    have e3 : π3 (toE v) = v 2 := rfl
    simp only [L, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, e, e3,
      map_add, map_smul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply]
    simp only [← coords_eq]
    ext <;> simp [toE, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, c1, c2, coords] <;>
      ring
  have hdetM : M.det = -(2 * π) * planeDet G B p t₀ := by
    simp [Matrix.det_fin_three, planeDet, M, c1, c2, c3, coords, ← hDG]
    ring
  have hM : M.det ≠ 0 := by
    rw [hdetM]; exact mul_ne_zero (by simp [pi_ne_zero]) hdet
  obtain ⟨ρ, hρ, hnz, hbox⟩ := bd_box hc Ψ hΨc L M hLM hM p₀ hd hΨ0
  refine ⟨ρ, hρ, hnz, fun d hd q hq => ?_⟩
  rw [hbox d hd q hq, hdetM, sign_mul, sign_neg (by simp [pi_pos] : -(2 * π) < 0)]
  simp

theorem localModel (hc : IsCount c) : LocalModel c := by
  intro G hG B p t₀ hGp hdet
  set F : C(ℝ × ℝ, E) := coords.comp ⟨G, hG.continuous⟩ with hF
  set g := kcurve B with hg
  have hper : Function.Periodic g 1 := kcurve_add_one B
  set t₁ := t₀ / (2 * π) with ht₁
  have h2π : 2 * π * t₁ = t₀ := by rw [ht₁]; field_simp
  obtain ⟨ρ, hρ, hnz, hbox⟩ := exists_box hc G hG B p t₀ hGp hdet
  set η := min (ρ / 4) (1 / 4) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ ρ / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 4 := min_le_right _ _
  set W := Icc (t₁ + η) (t₁ + 1 - η) with hW
  obtain ⟨r, hr, hrS⟩ : ∃ r > 0, ∀ y, dist y (F p) < r → ∀ t ∈ W, y ≠ g t := by
    have hS : IsClosed (g '' W) := (isCompact_Icc.image g.continuous).isClosed
    have hpS : F p ∉ g '' W := by
      rintro ⟨t, ⟨ht1, ht2⟩, he⟩
      have hFp : F p = coords (B (Circle.exp t₀)) := by simp [F, hGp]
      have h0 : coords (B (Circle.exp (2 * π * t))) = coords (B (Circle.exp t₀)) := he.trans hFp
      have h1 : B (Circle.exp (2 * π * t)) = B (Circle.exp t₀) := coords_injective h0
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (B.injective' h1)
      have hm' : t = t₁ + m := by
        rw [ht₁]; field_simp; linarith
      have hm1 : (0 : ℝ) < m := by linarith
      have hm2 : (m : ℝ) < 1 := by linarith
      have h0 : (0 : ℤ) < m := by exact_mod_cast hm1
      have h1' : m < (1 : ℤ) := by exact_mod_cast hm2
      omega
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS.isOpen_compl (F p) hpS
    exact ⟨r, hr, fun y hy t ht h => hball (Metric.mem_ball.2 hy) ⟨t, ht, h.symm⟩⟩
  obtain ⟨ε₂, hε₂, hFc⟩ := Metric.continuous_iff.1 F.continuous p r hr
  refine ⟨min ρ ε₂, by positivity, fun a a' b b' ha ha' hb hb' hsa hsb => ?_⟩
  have hsa1 : a' - a < ρ := lt_of_lt_of_le hsa (min_le_left _ _)
  have hsa2 : a' - a < ε₂ := lt_of_lt_of_le hsa (min_le_right _ _)
  have hsb1 : b' - b < ρ := lt_of_lt_of_le hsb (min_le_left _ _)
  have hsb2 : b' - b < ε₂ := lt_of_lt_of_le hsb (min_le_right _ _)
  set R := Icc a a' ×ˢ Icc b b' with hRdef
  have hfarR : ∀ x ∈ R, ∀ t ∈ W, F x ≠ g t := fun x hx t ht => by
    refine hrS _ (hFc x ?_) t ht
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hnear : ∀ x ∈ R, x ≠ p → ∀ t, |t - t₁| ≤ η → F x ≠ g t := fun x hx hxp t ht h => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    refine hnz (x.1 - p.1, x.2 - p.2, t - t₁) (fun h0 => hxp ?_) ?_ ?_
    · simp only [Prod.mk_eq_zero, sub_eq_zero] at h0; exact Prod.ext h0.1 h0.2.1
    · simp only [Prod.norm_def, Real.norm_eq_abs]
      refine max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (max_lt (abs_lt.2 ⟨by linarith,
        by linarith⟩) (by linarith))
    · have et : t₀ / (2 * π) + (t - t₁) = t := by rw [← ht₁]; ring
      simp only [psi, Prod.mk_add_mk, add_sub_cancel, Prod.mk.eta, et]
      exact sub_eq_zero.2 h
  have hall : ∀ x ∈ R, x ≠ p → ∀ t, F x ≠ g t := fun x hx hxp t => by
    set k : ℤ := ⌊t - t₁ + 1 / 2⌋
    have hk1 := Int.floor_le (t - t₁ + 1 / 2)
    have hk2 := Int.lt_floor_add_one (t - t₁ + 1 / 2)
    have e : g t = g (t - k * 1) := (hper.sub_int_mul_eq k).symm
    rw [e]
    set t' := t - k * 1
    rcases le_or_gt |t' - t₁| η with h | h
    · exact hnear x hx hxp _ h
    · rcases lt_abs.1 h with h | h
      · exact hfarR x hx _ ⟨by linarith, by linarith⟩
      · rw [← hper t']; exact hfarR x hx _ ⟨by linarith, by linarith⟩
  have hbdry : ∀ x ∈ R, (x.1 = a ∨ x.1 = a' ∨ x.2 = b ∨ x.2 = b') → ∀ t, F x ≠ g t :=
    fun x hx he => hall x hx fun hxp => by
      subst hxp; rcases he with h | h | h | h <;> linarith
  have hadd := bd_arc_add hc F g hbdry (by linarith) (by linarith)
  set a₀ := t₁ - 1 / 2
  have hrot : bd c F (arc g 1 (a₀ + 1)) a a' b b' = bd c F (arc g 0 a₀) a a' b b' := by
    congr 1; ext s : 1; simp only [arc_apply]
    rw [show (1 : ℝ) + s * (a₀ + 1 - 1) = (0 + s * (a₀ - 0)) + 1 by ring, hper]
  have hslab : c (slab F g a a' b b' (a₀ + 1)) = c (slab F g a a' b b' a₀) := by
    congr 1; ext s <;> simp [slab, hper a₀]
  have k1 := bd_boxK (c := c) F g a a' b b' a₀ (t₁ - η)
  have k2 := bd_boxK (c := c) F g a a' b b' (t₁ - η) (t₁ + η)
  have k3 := bd_boxK (c := c) F g a a' b b' (t₁ + η) (a₀ + 1)
  have hxR : ∀ x y : I, (a + (x : ℝ) * (a' - a), b + (y : ℝ) * (b' - b)) ∈ R :=
    fun ⟨x, hx0, hx1⟩ ⟨y, hy0, hy1⟩ => by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith
  have z1 : Local.bd c (boxK F g a a' b b' a₀ (t₁ - η)) = 0 :=
    bd_boxK_eq_zero hc F g _ _ _ _ _ _ fun ⟨x, y, ⟨z, hz0, hz1⟩⟩ h0 => by
      have h0' : F (a + x * (a' - a), b + y * (b' - b)) - g (a₀ + z * (t₁ - η - a₀)) = 0 :=
        h0
      refine hfarR _ (hxR x y) (a₀ + z * (t₁ - η - a₀) + 1) ⟨?_, ?_⟩ ?_
      · simp only [a₀]; nlinarith
      · simp only [a₀]; nlinarith
      · rw [hper]; exact sub_eq_zero.1 h0'
  have z3 : Local.bd c (boxK F g a a' b b' (t₁ + η) (a₀ + 1)) = 0 :=
    bd_boxK_eq_zero hc F g _ _ _ _ _ _ fun ⟨x, y, ⟨z, hz0, hz1⟩⟩ h0 => by
      have h0' : F (a + x * (a' - a), b + y * (b' - b)) -
          g (t₁ + η + z * (a₀ + 1 - (t₁ + η))) = 0 := h0
      refine hfarR _ (hxR x y) (t₁ + η + z * (a₀ + 1 - (t₁ + η))) ⟨?_, ?_⟩ (sub_eq_zero.1 h0')
      · have e : a₀ + 1 - (t₁ + η) = 1 / 2 - η := by simp only [a₀]; ring
        rw [e]; linarith [mul_nonneg hz0 (show (0 : ℝ) ≤ 1 / 2 - η by linarith)]
      · have e : a₀ + 1 - (t₁ + η) = 1 / 2 - η := by simp only [a₀]; ring
        rw [e]; linarith [mul_nonneg (sub_nonneg.2 hz1) (show (0 : ℝ) ≤ 1 / 2 - η by linarith)]
  have z2 : Local.bd c (boxK F g a a' b b' (t₁ - η) (t₁ + η)) =
      SignType.sign (planeDet G B p t₀) := by
    let d : Fin 3 → ℝ := ![a' - a, b' - b, 2 * η]
    let q : Fin 3 → ℝ := ![(p.1 - a) / (a' - a), (p.2 - b) / (b' - b), 1 / 2]
    have hK : boxK F g a a' b b' (t₁ - η) (t₁ + η) = boxMap (psi G hG.continuous B)
        (continuous_psi G hG.continuous B) (p.1, p.2, t₁) d q := by
      ext r : 1
      have e1 := aff_eq a a' (r.1 : ℝ) p.1 (by linarith)
      have e2 := aff_eq b b' (r.2.1 : ℝ) p.2 (by linarith)
      have e3 : t₁ - η + (r.2.2 : ℝ) * (t₁ + η - (t₁ - η)) = t₁ + 2 * η * (r.2.2 - 1 / 2) := by
        ring
      simp only [boxK, boxMap, ContinuousMap.coe_mk, psi, toE, vec, d, q, Prod.mk_add_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [e1, e2, e3]
      rfl
    rw [hK]
    refine hbox d (fun i => ?_) q (fun i => ?_)
    · fin_cases i
      · exact ⟨show 0 < a' - a by linarith, hsa1⟩
      · exact ⟨show 0 < b' - b by linarith, hsb1⟩
      · exact ⟨show 0 < 2 * η by linarith, show 2 * η < ρ by linarith⟩
    · have ha0 : 0 < a' - a := by linarith
      have hb0 : 0 < b' - b := by linarith
      fin_cases i
      · exact ⟨show 0 < (p.1 - a) / (a' - a) from div_pos (by linarith) ha0,
          show (p.1 - a) / (a' - a) < 1 from (div_lt_one ha0).2 (by linarith)⟩
      · exact ⟨show 0 < (p.2 - b) / (b' - b) from div_pos (by linarith) hb0,
          show (p.2 - b) / (b' - b) < 1 from (div_lt_one hb0).2 (by linarith)⟩
      · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 : ℝ) / 2 < 1 by norm_num⟩
  have s1 := hadd a₀ 1 (a₀ + 1)
  have s2 := hadd 0 a₀ 1
  have s3 := hadd a₀ (t₁ - η) (a₀ + 1)
  have s4 := hadd (t₁ - η) (t₁ + η) (a₀ + 1)
  have hfin : bd c F (arc g 0 1) a a' b b' = SignType.sign (planeDet G B p t₀) := by
    rw [z1] at k1; rw [z2] at k2; rw [z3] at k3
    linarith
  rw [loop_eq_arc, hfin]

/-- The local disk model holds for the chosen count. -/
theorem _root_.Linking.localModel_theCount : LocalModel theCount := localModel isCount_theCount

end Linking.Disk

namespace Linking.Disk

/-- A map `D : ℂ → ℝ³` spanning `A` on the unit circle, and transverse to `B` on the closed unit
disk, counts the passage-count linking number `lk(A, B)` by the signs of its hits with `B`. -/
theorem lkCount_eq_sum (A B : ParametrizedKnot) (hAB : Disjoint (range A) (range B))
    (D : ℂ → ℝ³) (hD : ContDiff ℝ ∞ D) (hbd : ∀ z : Circle, D z = A z)
    (hT : (diskHits D B).Finite ∧
      ∀ w ∈ diskHits D B, ∀ t, D w = B (Circle.exp t) → diskDet D B w t ≠ 0) :
    A.lkCount B = ∑ᶠ w ∈ diskHits D B, diskSign D B w :=
  pass_eq_sum isCount_theCount localModel_theCount A B hAB D hD hbd hT

end Linking.Disk
