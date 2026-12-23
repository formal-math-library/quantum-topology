import Canon.Models.TangleStacking.UnitLawLeft

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The affine parametrisation of a piece, as a real number. -/
theorem pieceParam_val (a b v : I) :
    (pieceParam a b v : ℝ) = (1 - (v : ℝ)) * a + (v : ℝ) * b := by
  unfold pieceParam
  have h0 := a.2.1
  have h1 := a.2.2
  have h2 := b.2.1
  have h3 := b.2.2
  have h4 := v.2.1
  have h5 := v.2.2
  rw [projIcc_of_mem _ ⟨by nlinarith, by nlinarith⟩]

/-- A piece of a piece is a piece. -/
theorem pieceParam_comp (a b c d v : I) :
    pieceParam a b (pieceParam c d v) = pieceParam (pieceParam a b c) (pieceParam a b d) v := by
  apply Subtype.ext
  simp only [pieceParam_val]
  ring

/-- The affine parametrisation of a piece is monotone. -/
theorem pieceParam_mono {a b : I} (hab : a ≤ b) {c d : I} (hcd : c ≤ d) :
    pieceParam a b c ≤ pieceParam a b d := by
  show (pieceParam a b c : ℝ) ≤ pieceParam a b d
  rw [pieceParam_val, pieceParam_val]
  have : (a : ℝ) ≤ b := hab
  have : (c : ℝ) ≤ d := hcd
  nlinarith

/-- The piece starts at `a`. -/
theorem pieceParam_zero (a b : I) : pieceParam a b 0 = a :=
  Subtype.ext (by rw [pieceParam_val]; simp)

/-- The piece ends at `b`. -/
theorem pieceParam_one (a b : I) : pieceParam a b 1 = b :=
  Subtype.ext (by rw [pieceParam_val]; simp)

/-- The part of a labelled path over `[a, b]`, read affinely on `[0, 1]`. -/
def partOf (q : (I → ℝ × ℝ × ℝ) × Lab) (a b : I) : (I → ℝ × ℝ × ℝ) × Lab :=
  (fun v => q.1 (pieceParam a b v), q.2)

/-- `q` over `[a, b]` is cut, by a finite binary tree of cuts, into parts lying in `G`. -/
inductive Covers (G : Set ((I → ℝ × ℝ × ℝ) × Lab)) (q : (I → ℝ × ℝ × ℝ) × Lab) : I → I → Prop
  /-- One part. -/
  | piece {a b : I} (hab : a ≤ b) (h : partOf q a b ∈ G) : Covers G q a b
  /-- A cut at `m`. -/
  | split {a m b : I} (ham : a ≤ m) (hmb : m ≤ b) (h₁ : Covers G q a m) (h₂ : Covers G q m b) :
      Covers G q a b

/-- A cover is over an interval in order. -/
theorem Covers.le {G : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab} {a b : I}
    (h : Covers G q a b) : a ≤ b := by
  induction h with
  | piece hab _ => exact hab
  | split ham hmb _ _ _ _ => exact ham.trans hmb

/-- A flat subdivision, as in `IsAssembledFrom`, is a cover. -/
theorem covers_of_subdivision {G : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab}
    {n : ℕ} {u : Fin (n + 2) → I} (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last _) = 1)
    (hp : ∀ i : Fin (n + 1),
      (fun v : I => q.1 (projIcc 0 1 zero_le_one ((1 - v) * u i.castSucc + v * u i.succ)), q.2) ∈
        G) :
    Covers G q 0 1 := by
  have key : ∀ k : ℕ, ∀ hk : k + 1 < n + 2, Covers G q (u 0) (u ⟨k + 1, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact .piece (hu (Fin.zero_le _)) (hp ⟨0, by omega⟩)
    | succ k ih =>
      intro hk
      have h₁ := ih (by omega)
      exact .split (hu (Fin.zero_le _)) (hu (show (⟨k + 1, _⟩ : Fin (n + 2)) ≤ ⟨k + 2, hk⟩ from
        Fin.mk_le_mk.2 (by omega))) h₁ (.piece (hu (Fin.mk_le_mk.2 (by omega)))
          (hp ⟨k + 1, by omega⟩))
  have := key n (by omega)
  rw [h0] at this
  have hl : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last _ := rfl
  rw [hl, h1] at this
  exact this

/-- A cover of a part is a cover of the path over the corresponding interval. -/
theorem Covers.of_part {G : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab} {a b : I}
    (hab : a ≤ b) {c d : I} (h : Covers G (partOf q a b) c d) :
    Covers G q (pieceParam a b c) (pieceParam a b d) := by
  induction h with
  | @piece a' b' hcd hG =>
    refine .piece (pieceParam_mono hab hcd) ?_
    have e : partOf q (pieceParam a b a') (pieceParam a b b') = partOf (partOf q a b) a' b' := by
      unfold partOf
      simp only [pieceParam_comp]
    rw [e]
    exact hG
  | split hcm hmd _ _ ih₁ ih₂ =>
    exact .split (pieceParam_mono hab hcm) (pieceParam_mono hab hmd) ih₁ ih₂

/-- Covers compose: a path covered by parts each covered by `G'` is covered by `G'`. -/
theorem Covers.trans {G G' : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab} {a b : I}
    (h : Covers G q a b) (hG : ∀ p ∈ G, Covers G' p 0 1) : Covers G' q a b := by
  induction h with
  | piece hab hp =>
    have := (hG _ hp).of_part hab
    rwa [pieceParam_zero, pieceParam_one] at this
  | split ham hmb _ _ ih₁ ih₂ => exact .split ham hmb ih₁ ih₂

/-- A cover enlarges with its set. -/
theorem Covers.mono {G G' : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab} {a b : I}
    (h : Covers G q a b) (hG : G ⊆ G') : Covers G' q a b := by
  induction h with
  | piece hab hp => exact .piece hab (hG hp)
  | split ham hmb _ _ ih₁ ih₂ => exact .split ham hmb ih₁ ih₂

/-- A function monotone along every part in `G` is monotone along a cover. -/
theorem Covers.monotoneOn {G : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab}
    {a b : I} (h : Covers G q a b) (f : I → ℝ)
    (hf : ∀ a' b' : I, a' ≤ b' → partOf q a' b' ∈ G → Monotone fun v => f (pieceParam a' b' v)) :
    MonotoneOn f (Icc a b) := by
  induction h with
  | piece hab hp => exact monotoneOn_of_pieceParam hab (hf _ _ hab hp)
  | @split a m b ham hmb _ _ ih₁ ih₂ =>
    rw [← Icc_union_Icc_eq_Icc ham hmb]
    exact ih₁.union_right ih₂ (isGreatest_Icc ham) (isLeast_Icc hmb)

/-- Every forward flag on an annulus of `T` is covered by flags of `T'`. -/
def AnnuliCover (T T' : RibbonTangle Lab) : Prop :=
  ∀ (j : Fin T.annuli), ∀ q ∈ T.flagsOf (.inr j), Covers (⋃ c, T'.flagsOf c) q 0 1

/-- On a part that is a flag of `T'`, a forward annulus path of `T`, carried by `ρ`, is forward. -/
theorem part_forward {T T' : RibbonTangle Lab} {j : Fin T.annuli} {j' : Fin T'.annuli}
    {ρ : Circle × I ≃ₜ Circle × I}
    (hρ : ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (j', ρ q))) {θ : C(I, ℝ)} {s : C(I, I)}
    {a b : I}
    (hp : partOf (T.toFun ∘ fun w => .inr (j, Circle.exp (θ w), s w), T.label (.inr j)) a b ∈
      ⋃ c, T'.flagsOf c) :
    ∃ (θ' : C(I, ℝ)) (s' : C(I, I)), Monotone θ' ∧ Monotone s' ∧
      ∀ v : I, ρ (Circle.exp (θ (pieceParam a b v)), s (pieceParam a b v)) =
        (Circle.exp (θ' v), s' v) := by
  obtain ⟨c, γ', hγ', hq'⟩ := mem_iUnion.1 hp
  have hpt : ∀ v : I, T'.toFun (.inr (j', ρ (Circle.exp (θ (pieceParam a b v)),
      s (pieceParam a b v)))) = T'.toFun (γ' v) := by
    intro v
    have := congrFun (congrArg Prod.fst hq') v
    rw [← hρ]
    exact this
  rcases c with b' | j''
  · exfalso
    obtain ⟨t, s'', -, -, rfl⟩ := hγ'
    have := T'.isEmbedding.injective (hpt 0)
    cases this
  · obtain ⟨θ', s', hθ', hs', rfl⟩ := hγ'
    refine ⟨θ', s', hθ', hs', fun v => ?_⟩
    have := T'.isEmbedding.injective (hpt v)
    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
    exact this.2

section Side

variable {T T' : RibbonTangle Lab} (h : AnnuliCover T T') {j : Fin T.annuli}
  {j' : Fin T'.annuli} {ρ : Circle × I ≃ₜ Circle × I}
  (hρ : ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (j', ρ q)))
include h hρ

/-- Along a forward path of `T` on the annulus, the side coordinate after `ρ` is monotone. -/
theorem side_monotone_cov {θ : C(I, ℝ)} {s : C(I, I)} (hθ : Monotone θ) (hs : Monotone s) :
    Monotone fun w => ((ρ (Circle.exp (θ w), s w)).2 : ℝ) := by
  have hc := h j _ ⟨_, ⟨θ, s, hθ, hs, rfl⟩, rfl⟩
  have hm := hc.monotoneOn (fun w => ((ρ (Circle.exp (θ w), s w)).2 : ℝ)) fun a b _ hp => by
    obtain ⟨θ', s', -, hs', heq⟩ := part_forward hρ hp
    intro v v' hvv'
    simp only [heq]
    exact hs' hvv'
  intro x y hxy
  exact hm ⟨x.2.1, x.2.2⟩ ⟨y.2.1, y.2.2⟩ hxy

/-- On every level circle the side coordinate after `ρ` is constant. -/
theorem side_const_cov (s₀ : I) (z z' : Circle) : (ρ (z, s₀)).2 = (ρ (z', s₀)).2 := by
  have hpi := Real.pi_pos
  set a := Complex.arg (z : ℂ)
  set a' := Complex.arg (z' : ℂ)
  have hθ : Monotone (fun w : I => a + 2 * Real.pi * (w : ℝ)) := fun w w' hww' => by
    have : (w : ℝ) ≤ w' := hww'
    nlinarith
  have hm := side_monotone_cov h hρ
    (θ := ⟨fun w : I => a + 2 * Real.pi * (w : ℝ), by fun_prop⟩)
    (s := ContinuousMap.const I s₀) hθ monotone_const
  have hz : Circle.exp a = z := Circle.exp_arg z
  have hz1 : Circle.exp (a + 2 * Real.pi * ((1 : I) : ℝ)) = z := by
    rw [Set.Icc.coe_one, mul_one, Circle.exp_add_two_pi, hz]
  have hz0 : Circle.exp (a + 2 * Real.pi * ((0 : I) : ℝ)) = z := by
    rw [Set.Icc.coe_zero, mul_zero, add_zero, hz]
  have hconst : ∀ w : I, (ρ (Circle.exp (a + 2 * Real.pi * (w : ℝ)), s₀)).2 = (ρ (z, s₀)).2 := by
    intro w
    have h0w := hm (show (0 : I) ≤ w from w.2.1)
    have hw1 := hm (show w ≤ (1 : I) from w.2.2)
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, hz0, hz1] at h0w hw1
    exact Subtype.ext (le_antisymm hw1 h0w)
  have ha := Complex.neg_pi_lt_arg (z : ℂ)
  have ha' := Complex.arg_le_pi (z : ℂ)
  have hb := Complex.neg_pi_lt_arg (z' : ℂ)
  have hb' := Complex.arg_le_pi (z' : ℂ)
  by_cases hd : a ≤ a'
  · have hw0 : 0 ≤ (a' - a) / (2 * Real.pi) := div_nonneg (by linarith) (by linarith)
    have hw1 : (a' - a) / (2 * Real.pi) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have := hconst ⟨_, hw0, hw1⟩
    have he : a + 2 * Real.pi * ((a' - a) / (2 * Real.pi)) = a' := by field_simp; ring
    simp only [he] at this
    rw [← this, Circle.exp_arg]
  · have hw0 : 0 ≤ (a' - a + 2 * Real.pi) / (2 * Real.pi) :=
      div_nonneg (by linarith) (by linarith)
    have hw1 : (a' - a + 2 * Real.pi) / (2 * Real.pi) ≤ 1 :=
      (div_le_one (by linarith)).2 (by linarith)
    have := hconst ⟨_, hw0, hw1⟩
    have he : a + 2 * Real.pi * ((a' - a + 2 * Real.pi) / (2 * Real.pi)) = a' + 2 * Real.pi := by
      field_simp; ring
    simp only [he, Circle.exp_add_two_pi] at this
    rw [← this, Circle.exp_arg]

/-- The reparametrisation keeps the side `s = 0`. -/
theorem side_zero_cov (z : Circle) : (ρ (z, 0)).2 = 0 := by
  have hm := side_monotone_cov h hρ (θ := ContinuousMap.const I 0)
    (s := ContinuousMap.id I) monotone_const monotone_id
  obtain ⟨q, hq⟩ := ρ.surjective (1, 0)
  have h1 : (ρ q).2 = (ρ (1, q.2)).2 := side_const_cov h hρ q.2 q.1 1
  have h2 : ((ρ (1, 0)).2 : ℝ) ≤ (ρ (1, q.2)).2 := by
    have := hm (show (0 : I) ≤ q.2 from q.2.2.1)
    simpa [Circle.exp_zero] using this
  rw [← h1, hq] at h2
  rw [side_const_cov h hρ 0 z 1]
  exact Subtype.ext (le_antisymm h2 (ρ (1, 0)).2.2.1)

/-- Any continuous angle lift `Θ` of the reparametrisation is monotone along every level loop. -/
theorem lift_monotone_cov (Θ : C(ℝ × I, ℝ))
    (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) (s₀ : I) :
    Monotone fun w : I => Θ (2 * Real.pi * (w : ℝ), s₀) := by
  have hθ : Monotone (fun w : I => 2 * Real.pi * (w : ℝ)) := fun w w' hww' => by
    have : (w : ℝ) ≤ w' := hww'
    have := Real.pi_pos
    nlinarith
  set θ : C(I, ℝ) := ⟨fun w : I => 2 * Real.pi * (w : ℝ), by fun_prop⟩
  have hc := h j _ ⟨_, ⟨θ, ContinuousMap.const I s₀, hθ, monotone_const, rfl⟩, rfl⟩
  have hm := hc.monotoneOn (fun w : I => Θ (2 * Real.pi * (w : ℝ), s₀)) fun a b _ hp => by
    obtain ⟨θ', s', hθ', -, heq⟩ := part_forward hρ hp
    set pw := pieceParam a b
    have hpw : Continuous pw := by
      show Continuous fun v : I => projIcc (0 : ℝ) 1 zero_le_one
        ((1 - (v : ℝ)) * (a : ℝ) + (v : ℝ) * (b : ℝ))
      exact continuous_projIcc.comp (by fun_prop)
    have hZ : ∀ v : I, ∃ k : ℤ, Θ (2 * Real.pi * (pw v : ℝ), s₀) - θ' v = k * (2 * Real.pi) := by
      intro v
      have h1 := hΘ (2 * Real.pi * (pw v : ℝ)) s₀
      have h2 := congrArg Prod.fst (heq v)
      simp only [θ, ContinuousMap.coe_mk, ContinuousMap.const_apply] at h2
      rw [h2] at h1
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1.symm
      exact ⟨m, by rw [hm]; ring⟩
    have hD : Continuous fun v : I => Θ (2 * Real.pi * (pw v : ℝ), s₀) - θ' v := by
      have : Continuous fun v : I => ((2 * Real.pi * (pw v : ℝ)), s₀) :=
        (continuous_const.mul (continuous_subtype_val.comp hpw)).prodMk continuous_const
      exact (Θ.continuous.comp this).sub θ'.continuous
    intro v v' hvv'
    have e1 := eq_of_forall_mem hD hZ v 0
    have e2 := eq_of_forall_mem hD hZ v' 0
    have := hθ' hvv'
    show Θ (2 * Real.pi * (pw v : ℝ), s₀) ≤ Θ (2 * Real.pi * (pw v' : ℝ), s₀)
    linarith
  intro x y hxy
  exact hm ⟨x.2.1, x.2.2⟩ ⟨y.2.1, y.2.2⟩ hxy

/-- The angle lift turns exactly once along every level loop. -/
theorem lift_turns_once_cov (Θ : C(ℝ × I, ℝ))
    (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) (s₀ : I) :
    Θ (2 * Real.pi, s₀) = Θ (0, s₀) + 2 * Real.pi := by
  have hpi := Real.pi_pos
  have hmono := lift_monotone_cov h hρ Θ hΘ s₀
  have h01 := hmono (show (0 : I) ≤ 1 from zero_le_one)
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one] at h01
  obtain ⟨d, hd⟩ : ∃ d : ℤ, Θ (2 * Real.pi, s₀) = Θ (0, s₀) + d * (2 * Real.pi) := by
    have e := hΘ (2 * Real.pi) s₀
    rw [Circle.exp_two_pi, ← Circle.exp_zero, hΘ] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e.symm
    exact ⟨m, hm⟩
  have hpt : ∀ x y : ℝ, Circle.exp (Θ (x, s₀)) = Circle.exp (Θ (y, s₀)) →
      Circle.exp x = Circle.exp y := by
    intro x y hxy
    have e : ρ (Circle.exp x, s₀) = ρ (Circle.exp y, s₀) :=
      Prod.ext (by rw [hΘ, hΘ, hxy]) (side_const_cov h hρ s₀ _ _)
    exact congrArg Prod.fst (ρ.injective e)
  have hd0 : 0 ≤ d := by
    have : (0 : ℝ) ≤ d * (2 * Real.pi) := by linarith
    have : (0 : ℝ) ≤ d := nonneg_of_mul_nonneg_left this (by linarith)
    exact_mod_cast this
  rcases lt_trichotomy d 1 with hlt | heq | hgt
  · have hd0' : d = 0 := by omega
    subst hd0'
    have hmid := hmono (show (0 : I) ≤ ⟨1 / 2, by norm_num, by norm_num⟩ from by
      show (0 : ℝ) ≤ 1 / 2; norm_num)
    have hmid' := hmono (show (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≤ 1 from by
      show (1 / 2 : ℝ) ≤ 1; norm_num)
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one] at hmid hmid'
    have heqΘ : Θ (2 * Real.pi * (1 / 2), s₀) = Θ (0, s₀) := by
      simp only [Int.cast_zero, zero_mul, add_zero] at hd
      linarith
    have := hpt _ _ (congrArg Circle.exp heqΘ)
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring] at this
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 this
    have h1 : (1 : ℝ) = 2 * m := by nlinarith
    have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
    omega
  · rw [hd, heq]
    simp
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have hc : ContinuousOn (fun x : ℝ => Θ (x, s₀)) (Icc 0 (2 * Real.pi)) :=
      (by fun_prop : Continuous fun x : ℝ => Θ (x, s₀)).continuousOn
    obtain ⟨x, hx, hxΘ⟩ := intermediate_value_Icc (by linarith) hc
      (show Θ (0, s₀) + 2 * Real.pi ∈ Icc (Θ (0, s₀)) (Θ (2 * Real.pi, s₀)) from
        ⟨by linarith, by rw [hd]; nlinarith⟩)
    have e : Circle.exp (Θ (x, s₀)) = Circle.exp (Θ (0, s₀)) := by
      simp only at hxΘ
      rw [hxΘ, Circle.exp_add_two_pi]
    have := hpt _ _ e
    rw [Circle.exp_zero, Circle.exp_eq_one] at this
    obtain ⟨m, hm⟩ := this
    have hm0 : (0 : ℝ) ≤ m := by
      have : (0 : ℝ) ≤ m * (2 * Real.pi) := hm ▸ hx.1
      exact nonneg_of_mul_nonneg_left this (by linarith)
    have hm1 : (m : ℝ) ≤ 1 := by
      have : m * (2 * Real.pi) ≤ 1 * (2 * Real.pi) := by rw [← hm]; linarith [hx.2]
      exact le_of_mul_le_mul_right this (by linarith)
    have hm0' : 0 ≤ m := by exact_mod_cast hm0
    have hm1' : m ≤ 1 := by exact_mod_cast hm1
    interval_cases m
    · simp only [Int.cast_zero, zero_mul] at hm
      simp only at hxΘ
      rw [hm] at hxΘ
      linarith
    · simp only [Int.cast_one, one_mul] at hm
      simp only at hxΘ
      rw [hm, hd] at hxΘ
      nlinarith

/-- The annulus clause of isotopy for a reparametrisation between corresponding annuli. -/
theorem annulus_reparam_clause_cov :
    (∀ z, (ρ (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
      (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
      ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi := by
  obtain ⟨Θ, hΘ⟩ := exists_angle_lift ρ
  exact ⟨side_zero_cov h hρ, Θ, hΘ, lift_turns_once_cov h hρ Θ hΘ⟩

end Side

/-- The criterion with covers: two tangles with the same labelled points and the same ends, the
forward annulus flags of the first covered by flags of the second, are isotopic. -/
theorem isotopic_of_labelledPoints_eq_cov {T T' : RibbonTangle Lab}
    (h₁ : labelledPointsU T ⊆ labelledPointsU T') (h₂ : labelledPointsU T' ⊆ labelledPointsU T)
    (ha : AnnuliCover T T') (hs : T.source = T'.source) (ht : T.target = T'.target) :
    T.Isotopic T' := by
  have hmem : ∀ (R : RibbonTangle Lab) (x : (Fin R.bands × I × I) ⊕ (Fin R.annuli × Circle × I)),
      (R.toFun x, R.label (compOf x)) ∈ labelledPointsU R := fun R x => ⟨x, rfl, rfl⟩
  have hK : range T.toFun = range T'.toFun := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x', hx', -⟩ := h₁ (hmem T x)
      exact ⟨x', hx'⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x', hx', -⟩ := h₂ (hmem T' x)
      exact ⟨x', hx'⟩
  have hl : ∀ x, ∃ x', T'.toFun x' = T.toFun x ∧ T'.label (compOf x') = T.label (compOf x) :=
    fun x => by
      obtain ⟨x', hx', hlx⟩ := h₁ (hmem T x)
      exact ⟨x', hx', hlx⟩
  have hρb : ∀ b : Fin T.bands, ∃ ρ : I × I ≃ₜ I × I,
      ∀ p, T.toFun (.inl (b, p)) = T'.toFun (.inl (bandEquiv hK b, ρ p)) := fun b => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Continuous fun p : I × I => S.toFun (.inl (c, p)) := fun S c =>
      S.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Function.Injective fun p : I × I => S.toFun (.inl (c, p)) := fun S c p p' hpp => by
      have := S.isEmbedding.injective hpp
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T b) (hi T b) (hc T' _) (hi T' _)
      (compImage_bandEquiv hK b)
  have hρa : ∀ j : Fin T.annuli, ∃ ρ : Circle × I ≃ₜ Circle × I,
      ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (annulusEquiv hK j, ρ q)) := fun j => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Continuous fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c =>
      S.toFun.continuous.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Function.Injective fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c q q' hqq => by
      have := S.isEmbedding.injective hqq
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T j) (hi T j) (hc T' _) (hi T' _)
      (compImage_annulusEquiv hK j)
  choose ρb hb using hρb
  choose ρa hra using hρa
  exact ⟨hs, ht, Prod.snd, bandEquiv hK, annulusEquiv hK, ρb, ρa, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, label_sumMap_of_range_eq hK hl,
    fun b p => (hb b p).symm ▸ rfl, fun j q => (hra j q).symm ▸ rfl,
    fun j => annulus_reparam_clause_cov ha (hra j)⟩

end TangleStacking
