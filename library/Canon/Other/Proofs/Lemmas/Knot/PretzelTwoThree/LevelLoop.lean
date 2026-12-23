import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.LevelShear

/-!
# Loops on a level of the straight coordinates

On a level the model knot has two points, the sides. A loop there is an embedded curve of the
torus that misses both, given by a lift to the plane; loops are moved into one another by smooth
families of loops, and a shear of the torus that fixes the sides moves loops to loops.

## Main definitions

* `Canon.PretzelTwoThree.stair`
* `Canon.PretzelTwoThree.IsLevelLoop`
* `Canon.PretzelTwoThree.IsSideShear`
* `Canon.PretzelTwoThree.LevelMove`

## Main results

* `Canon.PretzelTwoThree.IsLevelLoop.map`
* `Canon.PretzelTwoThree.LevelMove.map`
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-- The staircase that rises by one between `a` and `b` in every unit interval. -/
def stair (a b t : ℝ) : ℝ := ⌊t⌋ + step a b (Int.fract t)

variable {a b : ℝ}

lemma stair_add_int (a b t : ℝ) (k : ℤ) : stair a b (t + k) = stair a b t + k := by
  simp only [stair, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

lemma stair_of_mem (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {t : ℝ}
    (h : t ∈ Icc (b - 1) (a + 1)) : stair a b t = step a b t := by
  rcases lt_or_ge t 0 with h0 | h0
  · have hf : (⌊t⌋ : ℤ) = -1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith [h.1], by push_cast; linarith⟩
    rw [stair, Int.fract, hf, step_of_ge hab (by push_cast; linarith [h.1]),
      step_of_le hab (by linarith)]
    simp
  rcases lt_or_ge t 1 with h1 | h1
  · rw [stair, Int.fract_eq_self.2 ⟨h0, h1⟩, Int.floor_eq_zero_iff.2 ⟨h0, h1⟩]
    simp
  · have hf : (⌊t⌋ : ℤ) = 1 :=
      Int.floor_eq_iff.2 ⟨by simpa using h1, by push_cast; linarith [h.2]⟩
    rw [stair, Int.fract, hf, step_of_le hab (by push_cast; linarith [h.2]),
      step_of_ge hab (by linarith)]
    simp

lemma contDiff_stair (ha : 0 < a) (hab : a < b) (hb : b < 1) : ContDiff ℝ ∞ (stair a b) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  have hm : Int.fract t ∈ Ioo (b - 1) (a + 1) :=
    ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩
  have h : ContDiffAt ℝ ∞ (fun x => step a b (x - ⌊t⌋) + ⌊t⌋) t :=
    (((contDiff_step a b).comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt
  refine h.congr_of_eventuallyEq ?_
  have hc : Continuous fun x : ℝ => x - ⌊t⌋ := by fun_prop
  filter_upwards [(isOpen_Ioo.preimage hc).mem_nhds (show t ∈ _ from hm)] with x hx
  rw [show stair a b x = stair a b (x - ⌊t⌋) + ⌊t⌋ by rw [← stair_add_int, sub_add_cancel],
    stair_of_mem ha.le hab hb.le (Ioo_subset_Icc_self hx)]

lemma step_mono {a b : ℝ} (hab : a < b) : Monotone (step a b) := fun _ _ h =>
  smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

lemma monotone_stair (hab : a < b) : Monotone (stair a b) := fun s t h => by
  rcases (Int.floor_le_floor h).lt_or_eq with hl | he
  · have h1 : (⌊s⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast hl
    simp only [stair]
    linarith [step_le_one a b (Int.fract s), step_nonneg a b (Int.fract t)]
  · have hs : Int.fract s ≤ Int.fract t := by rw [Int.fract, Int.fract, he]; linarith
    simp only [stair, he]
    linarith [step_mono hab hs]

/-- A point of the plane lies over neither side. -/
def IsSideFree (x : ℝ × ℝ) : Prop :=
  ∀ k l : ℤ, x ≠ (3 / 4 + (k : ℝ), 1 / 4 + (l : ℝ)) ∧ x ≠ (1 / 4 + (k : ℝ), 3 / 4 + (l : ℝ))

/-- A lift of an embedded closed curve of a level that misses the sides. -/
structure IsLevelLoop (b : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  periodic : ∃ k l : ℤ, ∀ t, b (t + 1) = b t + ((k : ℝ), (l : ℝ))
  injective : ∀ s t, (∃ k l : ℤ, b s = b t + ((k : ℝ), (l : ℝ))) → ∃ m : ℤ, t = s + m
  moving : ∀ t, deriv b t ≠ 0
  free : ∀ t, IsSideFree (b t)

/-- A shear of the plane over a diffeomorphism of the torus that fixes both sides. -/
structure IsSideShear (Φ : ℝ × ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  add_int : ∀ x, ∀ k l : ℤ, Φ (x + ((k : ℝ), (l : ℝ))) = Φ x + ((k : ℝ), (l : ℝ))
  inverse : ∃ Ψ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ Ψ ∧ ∀ x, Ψ (Φ x) = x
  moving_side : ∃ k l : ℤ, Φ (3 / 4, 1 / 4) = (3 / 4 + (k : ℝ), 1 / 4 + (l : ℝ))
  fixed_side : ∃ k l : ℤ, Φ (1 / 4, 3 / 4) = (1 / 4 + (k : ℝ), 3 / 4 + (l : ℝ))

variable {Φ Φ' : ℝ × ℝ → ℝ × ℝ}

lemma IsSideShear.injective (h : IsSideShear Φ) : Injective Φ := by
  obtain ⟨Ψ, -, hΨ⟩ := h.inverse
  exact LeftInverse.injective hΨ

/-- Only the sides go to the sides. -/
lemma IsSideShear.isSideFree (h : IsSideShear Φ) {x : ℝ × ℝ} (hx : IsSideFree x) :
    IsSideFree (Φ x) := fun k l => by
  obtain ⟨a₁, b₁, e₁⟩ := h.moving_side
  obtain ⟨a₂, b₂, e₂⟩ := h.fixed_side
  constructor <;> intro e
  · refine (hx (k - a₁) (l - b₁)).1 (h.injective ?_)
    have := h.add_int (3 / 4, 1 / 4) (k - a₁) (l - b₁)
    simp only [e₁, Prod.mk_add_mk] at this
    rw [e, this]
    push_cast
    ring_nf
  · refine (hx (k - a₂) (l - b₂)).2 (h.injective ?_)
    have := h.add_int (1 / 4, 3 / 4) (k - a₂) (l - b₂)
    simp only [e₂, Prod.mk_add_mk] at this
    rw [e, this]
    push_cast
    ring_nf

theorem IsSideShear.comp (h : IsSideShear Φ) (h' : IsSideShear Φ') : IsSideShear (Φ ∘ Φ') where
  smooth := h.smooth.comp h'.smooth
  add_int x k l := by simp only [comp_apply, h'.add_int, h.add_int]
  inverse := by
    obtain ⟨Ψ, hs, hΨ⟩ := h.inverse
    obtain ⟨Ψ', hs', hΨ'⟩ := h'.inverse
    exact ⟨Ψ' ∘ Ψ, hs'.comp hs, fun x => by simp only [comp_apply, hΨ, hΨ']⟩
  moving_side := by
    obtain ⟨k, l, e⟩ := h'.moving_side
    obtain ⟨k', l', e'⟩ := h.moving_side
    refine ⟨k + k', l + l', ?_⟩
    have := h.add_int (3 / 4, 1 / 4) k l
    simp only [Prod.mk_add_mk, e'] at this
    rw [comp_apply, e, this]
    push_cast
    ring_nf
  fixed_side := by
    obtain ⟨k, l, e⟩ := h'.fixed_side
    obtain ⟨k', l', e'⟩ := h.fixed_side
    refine ⟨k + k', l + l', ?_⟩
    have := h.add_int (1 / 4, 3 / 4) k l
    simp only [Prod.mk_add_mk, e'] at this
    rw [comp_apply, e, this]
    push_cast
    ring_nf

theorem isSideShear_alongShear (c : ℤ) : IsSideShear (alongShear c) where
  smooth := (contDiff_fst.add (contDiff_const.mul (contDiff_shortBump.comp contDiff_snd))).prodMk
    contDiff_snd
  add_int := alongShear_add_int _
  inverse := ⟨alongShear (-c),
    (contDiff_fst.add (contDiff_const.mul (contDiff_shortBump.comp contDiff_snd))).prodMk
      contDiff_snd, fun x => by simp [alongShear]⟩
  moving_side := ⟨c, 0, by
    simp only [alongShear, shortBump_quarter, mul_one, Int.cast_zero, add_zero]⟩
  fixed_side := ⟨0, 0, by simp [alongShear, shortBump_three_quarters]⟩

theorem isSideShear_aroundShear (c : ℤ) : IsSideShear (aroundShear c) where
  smooth := contDiff_fst.prodMk
    (contDiff_snd.add (contDiff_const.mul (contDiff_longBump.comp contDiff_fst)))
  add_int := aroundShear_add_int _
  inverse := ⟨aroundShear (-c),
    contDiff_fst.prodMk (contDiff_snd.add (contDiff_const.mul (contDiff_longBump.comp contDiff_fst))),
    fun x => by simp [aroundShear]⟩
  moving_side := ⟨0, c, by simp [aroundShear, longBump_three_quarters]⟩
  fixed_side := ⟨0, 0, by
    simp only [aroundShear, longBump_quarter, mul_zero, Int.cast_zero, add_zero]⟩

theorem isSideShear_translate (k l : ℤ) :
    IsSideShear fun x : ℝ × ℝ => x + ((k : ℝ), (l : ℝ)) where
  smooth := contDiff_id.add contDiff_const
  add_int _ _ _ := add_right_comm _ _ _
  inverse := ⟨fun x => x - ((k : ℝ), (l : ℝ)), contDiff_id.sub contDiff_const,
    fun x => add_sub_cancel_right x _⟩
  moving_side := ⟨k, l, rfl⟩
  fixed_side := ⟨k, l, rfl⟩

/-- A shear carries loops to loops. -/
theorem IsLevelLoop.map {b : ℝ → ℝ × ℝ} (hb : IsLevelLoop b) (h : IsSideShear Φ) :
    IsLevelLoop fun t => Φ (b t) where
  smooth := h.smooth.comp hb.smooth
  periodic := by
    obtain ⟨k, l, e⟩ := hb.periodic
    exact ⟨k, l, fun t => by rw [e, h.add_int]⟩
  injective s t := fun ⟨k, l, e⟩ => hb.injective s t ⟨k, l, h.injective (by rw [e, h.add_int])⟩
  moving t e := by
    obtain ⟨Ψ, hs, hΨ⟩ := h.inverse
    have hd := ((h.smooth.differentiable (by simp)) (b t)).hasFDerivAt.comp_hasDerivAt t
      ((hb.smooth.differentiable (by simp)) t).hasDerivAt
    have := ((hs.differentiable (by simp)) (Φ (b t))).hasFDerivAt.comp_hasDerivAt t hd
    rw [show deriv (fun t => Φ (b t)) t = _ from hd.deriv] at e
    rw [e, map_zero] at this
    exact hb.moving t ((this.congr_of_eventuallyEq (.of_forall fun s => (hΨ _).symm)).deriv)
  free t := h.isSideFree (hb.free t)

/-- A smooth family of loops that stays on `J` leads from one loop to another. -/
def LevelMove (J : Set ℝ) (b₀ b₁ : ℝ → ℝ × ℝ) : Prop :=
  ∃ f : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ f ∧
    (∀ s ∈ Icc (0 : ℝ) 1, IsLevelLoop fun t => f (s, t)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ J, f (s, t) = f (0, t)) ∧
    (∀ t, f (0, t) = b₀ t) ∧ ∀ t, f (1, t) = b₁ t

variable {J : Set ℝ} {b₀ b₁ : ℝ → ℝ × ℝ}

/-- The ends of a move agree where it stays. -/
lemma LevelMove.eqOn (h : LevelMove J b₀ b₁) : EqOn b₁ b₀ J := fun t ht => by
  obtain ⟨f, -, -, hJ, h0, h1⟩ := h
  rw [← h0, ← h1, hJ 1 ⟨zero_le_one, le_rfl⟩ t ht]

lemma LevelMove.isLevelLoop (h : LevelMove J b₀ b₁) : IsLevelLoop b₀ ∧ IsLevelLoop b₁ := by
  obtain ⟨f, -, hl, -, h0, h1⟩ := h
  exact ⟨funext h0 ▸ hl 0 ⟨le_rfl, zero_le_one⟩, funext h1 ▸ hl 1 ⟨zero_le_one, le_rfl⟩⟩

/-- A shear carries moves to moves. -/
theorem LevelMove.map (h : LevelMove J b₀ b₁) (hΦ : IsSideShear Φ) :
    LevelMove J (fun t => Φ (b₀ t)) fun t => Φ (b₁ t) := by
  obtain ⟨f, hf, hl, hJ, h0, h1⟩ := h
  exact ⟨fun x => Φ (f x), hΦ.smooth.comp hf, fun s hs => (hl s hs).map hΦ,
    fun s hs t ht => congrArg Φ (hJ s hs t ht), fun t => congrArg Φ (h0 t),
    fun t => congrArg Φ (h1 t)⟩

end Canon.PretzelTwoThree

end
