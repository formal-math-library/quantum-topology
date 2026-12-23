import Canon.Models.TangleStacking.StackingFlagMem
import Canon.Models.TangleStacking.FlagCuts

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source}

/-- The flag of a squeezed band of a factor along a monotone path is a squeezed flag of that
factor. -/
theorem pieceFlag_mem_squeezed (p : StackPiece T₁ T₂) (t s : C(I, I)) (ht : Monotone t)
    (hs : Monotone s) :
    ((fun v => pieceVal T₁ T₂ p (t v) (s v)), pieceLabel T₁ T₂ p) ∈
      (flagMap (fun p => (p.1, p.2.1, p.2.2 / 2)) '' ⋃ c, T₁.flagsOf c) ∪
      (flagMap (fun p => (p.1, p.2.1, (1 + p.2.2) / 2)) '' ⋃ c, T₂.flagsOf c) := by
  rcases p with b | b
  · left
    exact ⟨(T₁.toFun ∘ fun v => .inl (b, t v, s v), T₁.label (.inl b)),
      mem_iUnion.2 ⟨.inl b, _, ⟨t, s, ht, hs, rfl⟩, rfl⟩, rfl⟩
  · right
    exact ⟨(T₂.toFun ∘ fun v => .inl (b, t v, s v), T₂.label (.inl b)),
      mem_iUnion.2 ⟨.inl b, _, ⟨t, s, ht, hs, rfl⟩, rfl⟩, rfl⟩

/-- The flag of a squeezed annulus of a factor along a forward path is a squeezed flag of that
factor. -/
theorem annFlag_mem_squeezed (a : Fin T₁.annuli ⊕ Fin T₂.annuli) (θ : C(I, ℝ)) (s : C(I, I))
    (hθ : Monotone θ) (hs : Monotone s) :
    ((fun v => annVal T₁ T₂ h (.inl a) (Circle.exp (θ v), s v)), annLabel T₁ T₂ h (.inl a)) ∈
      (flagMap (fun p => (p.1, p.2.1, p.2.2 / 2)) '' ⋃ c, T₁.flagsOf c) ∪
      (flagMap (fun p => (p.1, p.2.1, (1 + p.2.2) / 2)) '' ⋃ c, T₂.flagsOf c) := by
  rcases a with a | a
  · left
    exact ⟨(T₁.toFun ∘ fun v => .inr (a, Circle.exp (θ v), s v), T₁.label (.inr a)),
      mem_iUnion.2 ⟨.inr a, _, ⟨θ, s, hθ, hs, rfl⟩, rfl⟩, rfl⟩
  · right
    exact ⟨(T₂.toFun ∘ fun v => .inr (a, Circle.exp (θ v), s v), T₂.label (.inr a)),
      mem_iUnion.2 ⟨.inr a, _, ⟨θ, s, hθ, hs, rfl⟩, rfl⟩, rfl⟩

/-- The parameter of the piece `[a, b]` of `I`. -/
def pieceParamU (a b : I) : C(I, I) :=
  ⟨fun v => projIcc (0 : ℝ) 1 zero_le_one ((1 - v) * a + v * b),
    continuous_projIcc.comp (((continuous_const.sub continuous_subtype_val).mul
      continuous_const).add (continuous_subtype_val.mul continuous_const))⟩

/-- The parameter of a piece is monotone. -/
theorem monotone_pieceParamU {a b : I} (hab : a ≤ b) : Monotone (pieceParamU a b) := by
  intro v v' hvv
  have h1 : (v : ℝ) ≤ v' := hvv
  have hab' : (a : ℝ) ≤ b := hab
  have key : (1 - (v' : ℝ)) * a + v' * b - ((1 - v) * a + v * b) = (v' - v) * (b - a) := by
    ring
  have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hab')
  exact monotone_projIcc zero_le_one (by linarith)

/-- The parameter of a piece stays in the piece. -/
theorem pieceParamU_mem {a b : I} (hab : a ≤ b) (v : I) :
    a ≤ pieceParamU a b v ∧ pieceParamU a b v ≤ b :=
  projIcc_mem_piece hab v

/-- A value in `[0, L]` and in an integer segment `[m, m + 1]` lies in a segment `[j, j + 1]`
with `j < L`, chosen from `m` alone. -/
theorem exists_nat_segment {L : ℕ} (hL : 0 < L) (m : ℤ) :
    ∃ j < L, ∀ x : ℝ, 0 ≤ x → x ≤ L → (m : ℝ) ≤ x → x ≤ m + 1 → (j : ℝ) ≤ x ∧ x ≤ j + 1 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  by_cases hm0 : m < 0
  · refine ⟨0, hL, fun x h0 _ _ h4 => ?_⟩
    have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    simp only [Nat.cast_zero, zero_add]
    constructor <;> linarith
  · by_cases hmL : (L : ℤ) ≤ m
    · refine ⟨L - 1, by omega, fun x _ h2 h3 _ => ?_⟩
      have : (L : ℝ) ≤ m := by exact_mod_cast hmL
      rw [Nat.cast_sub hL]
      simp only [Nat.cast_one]
      constructor <;> linarith
    · push Not at hm0 hmL
      refine ⟨m.toNat, by omega, fun x _ _ h3 h4 => ?_⟩
      have : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm0
      rw [this]
      exact ⟨h3, h4⟩

/-- Every flag of the stacked tangle is a finite concatenation of squeezed flags of the two
factors. -/
theorem flag_split {q : (I → ℝ × ℝ × ℝ) × Lab}
    (hq : q ∈ ⋃ c, (stackTangle T₁ T₂ h).flagsOf c) :
    ∃ (n : ℕ) (u : Fin (n + 2) → I), Monotone u ∧ u 0 = 0 ∧ u (Fin.last _) = 1 ∧
      ∀ i : Fin (n + 1),
        (fun v : I => q.1 (projIcc 0 1 zero_le_one ((1 - v) * u i.castSucc + v * u i.succ)),
          q.2) ∈
        (flagMap (fun p => (p.1, p.2.1, p.2.2 / 2)) '' ⋃ c, T₁.flagsOf c) ∪
        (flagMap (fun p => (p.1, p.2.1, (1 + p.2.2) / 2)) '' ⋃ c, T₂.flagsOf c) := by
  obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq
  rcases c with i | j'
  ·
    obtain ⟨τ, s, hτ, hs, rfl⟩ := hγ
    have hpos := bandLen_pos h i
    have hL : (0 : ℝ) < bandLen T₁ T₂ h i := by exact_mod_cast hpos
    obtain ⟨n, u, hu, hu0, hu1, hcut⟩ := exists_cuts (f := fun v => (bandLen T₁ T₂ h i : ℝ) * τ v)
      (continuous_const.mul (continuous_subtype_val.comp τ.continuous))
      (fun a b hab => mul_le_mul_of_nonneg_left (hτ hab) hL.le)
    refine ⟨n, u, hu, hu0, hu1, fun k => ?_⟩
    obtain ⟨m, hm⟩ := hcut k
    have hab : u k.castSucc ≤ u k.succ := hu (Fin.castSucc_le_succ k)
    set P := pieceParamU (u k.castSucc) (u k.succ)
    obtain ⟨j, hj, hjx⟩ := exists_nat_segment hpos m
    have hx : ∀ v : I, (j : ℝ) ≤ bandLen T₁ T₂ h i * (τ (P v) : ℝ) ∧
        (bandLen T₁ T₂ h i : ℝ) * (τ (P v) : ℝ) ≤ j + 1 := fun v => by
      have hm' := hm (P v) (pieceParamU_mem hab v).1 (pieceParamU_mem hab v).2
      have t0 := (τ (P v)).2.1
      have t1 := (τ (P v)).2.2
      exact hjx _ (by positivity) (by nlinarith) hm'.1 hm'.2
    have hp := rampParams_chain hpos j stackWidth_pos (stackWidth_le (T₁ := T₁) (T₂ := T₂))
    let t' : C(I, I) := ⟨fun v => ⟨ramp (slopeIn (bandLen T₁ T₂ h i) j)
      (slopeOut (bandLen T₁ T₂ h i) j) (stackWidth T₁ T₂)
        (bandLen T₁ T₂ h i * (τ (P v) : ℝ) - j),
      ramp_mem_I hp ⟨by linarith [(hx v).1], by linarith [(hx v).2]⟩⟩,
      ((contDiff_ramp _ _ _).continuous.comp ((continuous_const.mul (continuous_subtype_val.comp
        (τ.continuous.comp P.continuous))).sub continuous_const)).subtype_mk _⟩
    have ht' : Monotone t' := fun a b hab' => by
      show ramp _ _ _ _ ≤ ramp _ _ _ _
      apply (strictMono_ramp hp).monotone
      have : (τ (P a) : ℝ) ≤ τ (P b) := hτ (monotone_pieceParamU hab hab')
      nlinarith
    have hs' : Monotone (s.comp P) := fun a b hab' => hs (monotone_pieceParamU hab hab')
    convert pieceFlag_mem_squeezed (bandChain T₁ T₂ h i j) t' (s.comp P) ht' hs' using 1
    refine Prod.ext (funext fun v => ?_) ?_
    · show stackBandMap T₁ T₂ h i ((τ (P v) : ℝ), (s (P v) : ℝ)) = _
      unfold stackBandMap
      rw [chainMap_coe hpos (bandChain_next h i) stackWidth_pos stackWidth_le stackWidth_le_eps'
        hj (hx v).1 (hx v).2 (s (P v))]
      rfl
    · exact (bandLabel_const i j hj).symm
  · obtain ⟨θ, s, hθ, hs, rfl⟩ := hγ
    rcases hk : annEquiv T₁ T₂ h j' with a | c
    ·
      obtain ⟨n, u, hu, hu0, hu1, -⟩ := exists_cuts (f := fun _ : I => (0 : ℝ)) continuous_const
        (fun _ _ _ => le_rfl)
      refine ⟨n, u, hu, hu0, hu1, fun k => ?_⟩
      have hab : u k.castSucc ≤ u k.succ := hu (Fin.castSucc_le_succ k)
      set P := pieceParamU (u k.castSucc) (u k.succ)
      convert annFlag_mem_squeezed (h := h) a (θ.comp P) (s.comp P)
        (fun x y hxy => hθ (monotone_pieceParamU hab hxy))
        (fun x y hxy => hs (monotone_pieceParamU hab hxy)) using 1
      refine Prod.ext (funext fun v => ?_) ?_
      · show annVal T₁ T₂ h (annEquiv T₁ T₂ h j') (Circle.exp (θ (P v)), s (P v)) = _
        rw [hk]
        rfl
      · show annLabel T₁ T₂ h (annEquiv T₁ T₂ h j') = _
        rw [hk]
    ·
      set q := cycleRep T₁ T₂ h c
      have hL : (0 : ℝ) < cycleLen partialInj_stackNext q := by
        exact_mod_cast cycleLen_pos partialInj_stackNext q
      have hπ : 0 < 2 * π := by positivity
      obtain ⟨n, u, hu, hu0, hu1, hcut⟩ := exists_cuts
        (f := fun v => (cycleLen partialInj_stackNext q : ℝ) * (θ v / (2 * π)))
        (continuous_const.mul (θ.continuous.div_const _))
        (fun a b hab => mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hθ hab) hπ.le) hL.le)
      refine ⟨n, u, hu, hu0, hu1, fun k => ?_⟩
      obtain ⟨m, hm⟩ := hcut k
      have hab : u k.castSucc ≤ u k.succ := hu (Fin.castSucc_le_succ k)
      set P := pieceParamU (u k.castSucc) (u k.succ)
      have hx : ∀ v : I, (m : ℝ) ≤ cycleLen partialInj_stackNext q * (θ (P v) / (2 * π)) ∧
          (cycleLen partialInj_stackNext q : ℝ) * (θ (P v) / (2 * π)) ≤ m + 1 := fun v =>
        hm (P v) (pieceParamU_mem hab v).1 (pieceParamU_mem hab v).2
      let t' : C(I, I) := ⟨fun v => ⟨cycleLen partialInj_stackNext q * (θ (P v) / (2 * π)) - m,
        by linarith [(hx v).1], by linarith [(hx v).2]⟩,
        ((continuous_const.mul ((θ.continuous.comp P.continuous).div_const _)).sub
          continuous_const).subtype_mk _⟩
      have ht' : Monotone t' := fun a b hab' => by
        show cycleLen partialInj_stackNext q * (θ (P a) / (2 * π)) - m ≤
          cycleLen partialInj_stackNext q * (θ (P b) / (2 * π)) - m
        have := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hθ (monotone_pieceParamU hab hab')) hπ.le) hL.le
        linarith
      have hs' : Monotone (s.comp P) := fun a b hab' => hs (monotone_pieceParamU hab hab')
      convert pieceFlag_mem_squeezed (cyclePiece h q m) t' (s.comp P) ht' hs' using 1
      refine Prod.ext (funext fun v => ?_) ?_
      · show annVal T₁ T₂ h (annEquiv T₁ T₂ h j') (Circle.exp (θ (P v)), s (P v)) = _
        rw [hk]
        show circleLift (cycleAnn T₁ T₂ h c) (Circle.exp (θ (P v)), s (P v)) = _
        rw [circleLift_exp (cycleAnn_periodic c)]
        have hw := stackWidth_pos (T₁ := T₁) (T₂ := T₂)
        show cycleGlue T₁ T₂ h q (cycleLen partialInj_stackNext q * (θ (P v) / (2 * π)),
          (s (P v) : ℝ)) = _
        rw [cycleGlue_eq q m (by simp only; linarith [(hx v).1])
          (by simp only; linarith [(hx v).2])]
        exact pieceMap_coe _ (t' v) (s (P v))
      · show annLabel T₁ T₂ h (annEquiv T₁ T₂ h j') = _
        rw [hk]
        exact (pieceLabel_zpow q m).symm

end TangleStacking
