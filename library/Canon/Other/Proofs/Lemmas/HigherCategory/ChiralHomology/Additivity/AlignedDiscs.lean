import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.AlignedBoxes
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.PreorderExhaustion

/-!
# Aligned discs in the discs of a grid

Aligned discs are the discs of a small grid inside those of a given one: discs of one radius, one
around a point in each given disc, whose centres along an axis are equal or two radii apart. They
span aligned boxes. The aligned discs in one box have a contractible order: those of radius bounded
below are pushed, by zigzags, towards a configuration constant on equal intervals.

## Main definitions

* `Canon.AlignedDiscs`, with `box`

## Main statements

* `Canon.AlignedDiscs.isContractible_nerve_inside`
-/

open CategoryTheory Simplicial Opposite Filter Topology Set

namespace Canon

variable {n T : ℕ}

/-- Discs of one radius in the given discs of radius `R`, their centres along each axis equal or
two radii apart. -/
structure AlignedDiscs (y : Fin T → EuclideanSpace ℝ (Fin n)) (R : ℝ) where
  /-- The centres. -/
  centre : Fin T → EuclideanSpace ℝ (Fin n)
  /-- The common radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  aligned : ∀ s s' i, centre s i = centre s' i ∨ centre s i + 2 * radius ≤ centre s' i ∨
    centre s' i + 2 * radius ≤ centre s i
  injective : Function.Injective centre
  dist_le : ∀ s, dist (centre s) (y s) + radius ≤ R

theorem abs_sub_apply_le_dist (p q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |p i - q i| ≤ dist p q := by
  simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (p - q) i

namespace AlignedDiscs

variable {y : Fin T → EuclideanSpace ℝ (Fin n)} {R : ℝ}

/-- Nested discs. -/
instance : Preorder (AlignedDiscs y R) where
  le d d' := ∀ s, dist (d.centre s) (d'.centre s) + d.radius ≤ d'.radius
  le_refl d s := by simp
  le_trans d d' d'' h h' s := by
    linarith [h s, h' s, dist_triangle (d.centre s) (d'.centre s) (d''.centre s)]

/-- The intervals of the discs. -/
def box (d : AlignedDiscs y R) : AlignedBox y R where
  lo s i := d.centre s i - d.radius
  hi s i := d.centre s i + d.radius
  le_lo s i := by
    have := abs_le.1 (abs_sub_apply_le_dist (d.centre s) (y s) i)
    linarith [d.dist_le s]
  hi_le s i := by
    have := abs_le.1 (abs_sub_apply_le_dist (d.centre s) (y s) i)
    linarith [d.dist_le s]
  aligned s s' i := by
    rcases d.aligned s s' i with h | h | h
    · exact .inl ⟨by rw [h], by rw [h]⟩
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (by linarith))
  separated s s' hne := by
    obtain ⟨i, hi⟩ : ∃ i, d.centre s i ≠ d.centre s' i := by
      by_contra hc
      push Not at hc
      exact hne (d.injective (PiLp.ext hc))
    rcases d.aligned s s' i with h | h | h
    · exact absurd h hi
    · exact ⟨i, .inl (by linarith)⟩
    · exact ⟨i, .inr (by linarith)⟩
  nonempty := ⟨d.centre, fun s ↦ ⟨by linarith [d.dist_le s, d.radius_pos],
    fun _ ↦ ⟨by linarith [d.radius_pos], by linarith [d.radius_pos]⟩⟩⟩

theorem monotone_box : Monotone (box : AlignedDiscs y R → _) := fun d d' h s i ↦ by
  have := abs_le.1 (abs_sub_apply_le_dist (d.centre s) (d'.centre s) i)
  constructor <;> simp only [box] <;> linarith [h s]

variable (hy : ∀ s s' i, y s i = y s' i ∨ 2 * R ≤ |y s i - y s' i|) (b : AlignedBox y R)

include hy in
/-- An aligned box holds a configuration constant on its equal intervals. -/
theorem exists_mem_points_constant : ∃ c ∈ b.points,
    ∀ s s' i, b.lo s i = b.lo s' i → b.hi s i = b.hi s' i → c s i = c s' i := by
  classical
  obtain ⟨q, hq⟩ := b.nonempty
  let G : Fin T → Fin n → Finset ℝ := fun s i ↦
    (Finset.univ.filter fun s' ↦ b.lo s' i = b.lo s i ∧ b.hi s' i = b.hi s i).image fun s' ↦ q s' i
  have hmem : ∀ s i, q s i ∈ G s i := fun s i ↦
    Finset.mem_image.2 ⟨s, by simp, rfl⟩
  have hG : ∀ s s' i, b.lo s i = b.lo s' i → b.hi s i = b.hi s' i → G s i = G s' i :=
    fun s s' i h h' ↦ by simp only [G, h, h']
  have hy' : ∀ s s' i, b.lo s i = b.lo s' i → b.hi s i = b.hi s' i → y s i = y s' i :=
    fun s s' i h h' ↦ (hy s s' i).resolve_right fun hle ↦ by
      have h₁ := (hq s).2 i
      rw [mem_Ioo] at h₁
      rcases le_abs.1 hle with hle | hle <;>
        linarith [b.le_lo s i, b.le_lo s' i, b.hi_le s i, b.hi_le s' i]
  let v : Fin T → Fin n → ℝ := fun s i ↦
    min (max (y s i) ((G s i).min' ⟨_, hmem s i⟩)) ((G s i).max' ⟨_, hmem s i⟩)
  have hrange : ∀ s i, (G s i).min' ⟨_, hmem s i⟩ ≤ v s i ∧
      v s i ≤ (G s i).max' ⟨_, hmem s i⟩ := fun s i ↦
    ⟨le_min (le_max_right _ _) (((G s i).min'_le _ (hmem s i)).trans
        ((G s i).le_max' _ (hmem s i))),
      min_le_right _ _⟩
  have hG' : ∀ s i x, x ∈ G s i → x ∈ Ioo (b.lo s i) (b.hi s i) := fun s i x hx ↦ by
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h, h'⟩ := (Finset.mem_filter.1 hs').2
    exact h ▸ h' ▸ (hq s').2 i
  refine ⟨fun s ↦ WithLp.toLp 2 (v s), fun s ↦ ⟨?_, fun i ↦ ?_⟩, fun s s' i h h' ↦ ?_⟩
  · refine lt_of_le_of_lt ?_ (hq s).1
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg ?_ 2)
    rw [Real.dist_eq, Real.dist_eq]
    show |v s i - y s i| ≤ _
    have h₁ := (G s i).min'_le _ (hmem s i)
    have h₂ := (G s i).le_max' _ (hmem s i)
    simp only [v]
    rcases le_total ((G s i).min' ⟨_, hmem s i⟩) (y s i) with h | h <;>
      rcases le_total (y s i) ((G s i).max' ⟨_, hmem s i⟩) with h' | h' <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h, h', h₁.trans h₂] <;>
      rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (q s i - y s i), neg_abs_le (q s i - y s i)]
  · exact ⟨(hG' s i _ (Finset.min'_mem _ _)).1.trans_le (hrange s i).1,
      (hrange s i).2.trans_lt (hG' s i _ (Finset.max'_mem _ _)).2⟩
  · show v s i = v s' i
    simp only [v, hG s s' i h h', hy' s s' i h h']

/-- The discs inside a box. -/
abbrev Inside : Type := {d : AlignedDiscs y R // d.box ≤ b}

variable {b} {c : Fin T → EuclideanSpace ℝ (Fin n)} (hc : c ∈ b.points)
  (hconst : ∀ s s' i, b.lo s i = b.lo s' i → b.hi s i = b.hi s' i → c s i = c s' i)

include hconst in
theorem scaled_aligned (d : Inside b) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (s s' : Fin T)
    (i : Fin n) (hc : c ∈ b.points) :
    a * d.1.centre s i + (1 - a) * c s i = a * d.1.centre s' i + (1 - a) * c s' i ∨
      a * d.1.centre s i + (1 - a) * c s i + 2 * (a * d.1.radius) ≤
        a * d.1.centre s' i + (1 - a) * c s' i ∨
      a * d.1.centre s' i + (1 - a) * c s' i + 2 * (a * d.1.radius) ≤
        a * d.1.centre s i + (1 - a) * c s i := by
  have h₁ := d.2 s i
  have h₂ := d.2 s' i
  simp only [box] at h₁ h₂
  have hc₁ := (hc s).2 i
  have hc₂ := (hc s').2 i
  rw [mem_Ioo] at hc₁ hc₂
  rcases b.aligned s s' i with ⟨h, h'⟩ | h | h
  · rcases d.1.aligned s s' i with e | e | e
    · exact .inl (by rw [e, hconst s s' i h h'])
    · refine .inr (.inl ?_)
      rw [hconst s s' i h h']
      nlinarith
    · refine .inr (.inr ?_)
      rw [hconst s s' i h h']
      nlinarith
  · exact .inr (.inl (by nlinarith))
  · exact .inr (.inr (by nlinarith))

/-- Shrinking towards the configuration and reducing the radius. -/
noncomputable def towards (d : Inside b) {a η : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hη : 0 ≤ η)
    (hpos : η < a * d.1.radius) : Inside b :=
  ⟨{ centre := fun s ↦ a • d.1.centre s + (1 - a) • c s
     radius := a * d.1.radius - η
     radius_pos := by linarith
     aligned := fun s s' i ↦ by
       simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
       rcases scaled_aligned hconst d ha.le ha₁ s s' i hc with h | h | h
       · exact .inl h
       · exact .inr (.inl (by linarith))
       · exact .inr (.inr (by linarith))
     injective := fun s s' e ↦ by
       by_contra hne
       obtain ⟨i, hi⟩ := b.separated s s' hne
       have he := congrArg (fun p : EuclideanSpace ℝ (Fin n) ↦ p i) e
       simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at he
       have h₁ := d.2 s i
       have h₂ := d.2 s' i
       simp only [box] at h₁ h₂
       have hc₁ := (hc s).2 i
       have hc₂ := (hc s').2 i
       rw [mem_Ioo] at hc₁ hc₂
       rcases hi with hi | hi <;> nlinarith
     dist_le := fun s ↦ by
       have h₁ : dist (a • d.1.centre s + (1 - a) • c s) (y s) ≤
           a * dist (d.1.centre s) (y s) + (1 - a) * dist (c s) (y s) := by
         rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, show a • d.1.centre s + (1 - a) • c s - y s =
           a • (d.1.centre s - y s) + (1 - a) • (c s - y s) by module]
         refine (norm_add_le _ _).trans ?_
         rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (by linarith)]
       have := mul_le_mul_of_nonneg_left (d.1.dist_le s) ha.le
       have := mul_le_mul_of_nonneg_left (hc s).1.le (show 0 ≤ 1 - a by linarith)
       linarith },
    fun s i ↦ by
      have h₁ := d.2 s i
      have hc₁ := (hc s).2 i
      simp only [box, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Ioo] at h₁ hc₁ ⊢
      constructor <;> nlinarith⟩

variable {δ δ' : ℝ}

/-- The discs inside a box of radius bounded below. -/
abbrev atLeast (b : AlignedBox y R) (δ : ℝ) : Set (Inside b)ᵒᵈ :=
  {d | δ ≤ (OrderDual.ofDual (d : (Inside b)ᵒᵈ)).1.radius}

/-- `towards` as a monotone map of discs of bounded radius. -/
noncomputable def push {a η : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hη : 0 ≤ η) (hδ' : 0 < δ')
    (h : δ' + η ≤ a * δ) :
    atLeast b δ ⥤ atLeast b δ' :=
  have hr : ∀ d : atLeast b δ, δ' + η ≤ a * d.1.1.radius := fun d ↦
    h.trans (mul_le_mul_of_nonneg_left d.2 ha.le)
  Monotone.functor (f := fun d ↦ ⟨towards hc hconst d.1 ha ha₁ hη (by linarith [hr d]),
      show δ' ≤ a * d.1.1.radius - η by linarith [hr d]⟩) fun d d' hd s ↦ by
    show dist (a • d'.1.1.centre s + (1 - a) • c s) (a • d.1.1.centre s + (1 - a) • c s) +
      (a * d'.1.1.radius - η) ≤ a * d.1.1.radius - η
    rw [dist_add_right, dist_smul₀, Real.norm_of_nonneg ha.le]
    linarith [mul_le_mul_of_nonneg_left (hd s) ha.le]

include hy in
/-- **The aligned discs inside a box have a contractible order.** -/
theorem isContractible_nerve_inside (hR : 0 < R) (b : AlignedBox y R) :
    IsContractibleSSet (nerve (Inside b)ᵒᵈ) := by
  obtain ⟨c, hc, hconst⟩ := exists_mem_points_constant hy b
  -- the target
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ R ∧ ∀ s, dist (c s) (y s) + r ≤ R ∧
      ∀ i, b.lo s i + r ≤ c s i ∧ c s i + r ≤ b.hi s i := by
    have small : ∀ {u v : ℝ}, u < v → ∀ᶠ r in 𝓝[>] (0 : ℝ), u + r ≤ v := fun {u v} h ↦
      ((Continuous.tendsto' (by fun_prop) 0 u (add_zero u)).eventually_le_const h).filter_mono
        nhdsWithin_le_nhds
    refine ((small hR).mono fun r hr ↦ by linarith).and
      (eventually_all.2 fun s ↦ (small (hc s).1).and
        (eventually_all.2 fun i ↦ (small ((hc s).2 i).1).and (small ((hc s).2 i).2)))
  obtain ⟨r, hr, hrR, hr'⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hr : 0 < r := hr
  let p₀ : Inside b := ⟨
    { centre := c
      radius := r
      radius_pos := hr
      aligned := fun s s' i ↦ by
        rcases b.aligned s s' i with ⟨h, h'⟩ | h | h
        · exact .inl (hconst s s' i h h')
        · exact .inr (.inl (by linarith [(hr' s).2 i, (hr' s').2 i]))
        · exact .inr (.inr (by linarith [(hr' s).2 i, (hr' s').2 i]))
      injective := AlignedBox.injective_of_mem_points hc
      dist_le := fun s ↦ (hr' s).1 },
    fun s i ↦ by
      have := (hr' s).2 i
      constructor <;> simp only [box] <;> linarith⟩
  -- the bounds
  let θ : ℝ := r / (3 * R)
  have hθ : 0 < θ := by positivity
  have hθ₁ : θ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  let δ : ℕ → ℝ := fun k ↦ r * (θ / 2) ^ k
  have hδ : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hδs : ∀ k, δ (k + 1) = θ * δ k / 2 := fun k ↦ by simp only [δ, pow_succ]; ring
  let S : ℕ → Set (Inside b)ᵒᵈ := fun k ↦ atLeast b (δ k)
  have hS : Monotone S := monotone_nat_of_le_succ fun k d (hd : δ k ≤ _) ↦ by
    show δ (k + 1) ≤ _
    have := mul_le_mul_of_nonneg_right hθ₁ (hδ k).le
    linarith [hδs k, hδ k]
  refine isContractible_nerve_of_exhaustion (P := (Inside b)ᵒᵈ) hS (fun d ↦
      ?_) (p₀ := p₀) ?_ fun k ↦ ?_
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos d.1.radius_pos hr)
      (show θ / 2 < 1 by linarith)
    exact ⟨k, (mul_comm r _).trans_le ((lt_div_iff₀ hr).1 hk).le⟩
  · show r * (θ / 2) ^ 0 ≤ r
    simp
  -- the zigzag from the inclusion to the constant
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * R / (θ * δ k))
  have hθδ : 0 < θ * δ k := mul_pos hθ (hδ k)
  set h : ℝ := 1 / (N + 1) with hh
  have hpos : 0 < h := by positivity
  have hstep : 2 * R * h ≤ θ * δ k / 2 := by
    rw [div_le_iff₀ hθδ] at hN
    rw [hh, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  let a : ℕ → ℝ := fun j ↦ max θ (1 - j * h)
  have ha : ∀ j, θ ≤ a j ∧ a j ≤ 1 := fun j ↦
    ⟨le_max_left _ _, max_le hθ₁ (by nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])⟩
  have hb : ∀ j η, η ≤ θ * δ k / 2 → δ (k + 1) + η ≤ a j * δ k := fun j η hη ↦ by
    nlinarith [hδs k, (ha j).1, hδ k]
  let T₀ : ℕ → (S k ⥤ S (k + 1)) := fun j ↦ push (δ := δ k) hc hconst
    (hθ.trans_le (ha j).1) (ha j).2 le_rfl (hδ _) (hb j 0 (by linarith))
  let T₁ : ℕ → (S k ⥤ S (k + 1)) := fun j ↦ push (δ := δ k) hc hconst
    (hθ.trans_le (ha j).1) (ha j).2 (η := 2 * R * h) (by positivity) (hδ _) (hb j _ hstep)
  have hrel : ∀ {F G : S k ⥤ S (k + 1)}, (∀ x, G.obj x ≤ F.obj x) →
      Relation.EqvGen HasNatTrans F G :=
    fun {F G} hle ↦ .symm _ _ (.rel _ _ ⟨{ app := fun x ↦ homOfLE (hle x) }⟩)
  have hfar : ∀ (x : S k) s, dist (x.1.1.centre s) (c s) ≤ 2 * R := fun x s ↦ by
    linarith [dist_triangle_right (x.1.1.centre s) (c s) (y s), x.1.1.dist_le s, x.1.1.radius_pos,
      (hc s).1]
  have hgap : ∀ j, a (j + 1) ≤ a j ∧ a j ≤ a (j + 1) + h := fun j ↦ by
    simp only [a, Nat.cast_succ]
    exact ⟨max_le_max_left _ (by linarith),
      max_le (by linarith [le_max_left θ (1 - ((j : ℝ) + 1) * h)])
        (by linarith [le_max_right θ (1 - ((j : ℝ) + 1) * h)])⟩
  have hnext : ∀ j, Relation.EqvGen HasNatTrans (T₀ j) (T₀ (j + 1)) := fun j ↦
    .trans _ (T₁ (j + 1)) _ (.symm _ _ (hrel fun x s ↦ by
      show dist (a (j + 1) • x.1.1.centre s + (1 - a (j + 1)) • c s)
          (a j • x.1.1.centre s + (1 - a j) • c s) + (a (j + 1) * x.1.1.radius - 2 * R * h) ≤
        a j * x.1.1.radius - 0
      rw [dist_eq_norm, show a (j + 1) • x.1.1.centre s + (1 - a (j + 1)) • c s -
        (a j • x.1.1.centre s + (1 - a j) • c s) =
          (a (j + 1) - a j) • (x.1.1.centre s - c s) by module, norm_smul,
        Real.norm_eq_abs, abs_of_nonpos (by linarith [hgap j]), ← dist_eq_norm]
      have := mul_le_mul (show -(a (j + 1) - a j) ≤ h by linarith [hgap j]) (hfar x s)
        dist_nonneg hpos.le
      have := mul_le_mul_of_nonneg_right (hgap j).1 x.1.1.radius_pos.le
      linarith)) (hrel fun x s ↦ by
      show dist (a (j + 1) • x.1.1.centre s + (1 - a (j + 1)) • c s)
          (a (j + 1) • x.1.1.centre s + (1 - a (j + 1)) • c s) +
          (a (j + 1) * x.1.1.radius - 2 * R * h) ≤ a (j + 1) * x.1.1.radius - 0
      rw [dist_self]
      linarith [mul_nonneg (mul_nonneg zero_le_two hR.le) hpos.le])
  have hchain : ∀ j, Relation.EqvGen HasNatTrans (T₀ 0) (T₀ j) := fun j ↦ by
    induction j with
    | zero => exact .refl _
    | succ j ih => exact .trans _ _ _ ih (hnext j)
  refine .trans _ (T₀ 0) _ (hrel fun x s ↦ ?_)
    (.trans _ _ _ (hchain (N + 1)) (hrel fun x s ↦ ?_))
  · show dist (x.1.1.centre s) (a 0 • x.1.1.centre s + (1 - a 0) • c s) + x.1.1.radius ≤
      a 0 * x.1.1.radius - 0
    simp [show a 0 = 1 by simp [a, hθ₁]]
  · show dist (a (N + 1) • x.1.1.centre s + (1 - a (N + 1)) • c s) (c s) +
      (a (N + 1) * x.1.1.radius - 0) ≤ r
    rw [show a (N + 1) = θ from max_eq_left (by
      rw [hh, Nat.cast_succ, mul_one_div, div_self (by positivity), sub_self]; exact hθ.le)]
    rw [dist_eq_norm, show θ • x.1.1.centre s + (1 - θ) • c s - c s =
      θ • (x.1.1.centre s - c s) by module, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg hθ.le]
    have := mul_le_mul_of_nonneg_left (hfar x s) hθ.le
    have hrad : x.1.1.radius ≤ R := by
      have : 0 ≤ dist (x.1.1.centre s) (y s) := dist_nonneg
      linarith [x.1.1.dist_le s]
    have := mul_le_mul_of_nonneg_left hrad hθ.le
    have : θ * (3 * R) = r := div_mul_cancel₀ _ (by positivity)
    linarith

end AlignedDiscs

end Canon
