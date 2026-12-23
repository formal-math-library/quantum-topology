import Canon.Models.TangleStacking.StackingTangle
import Canon.Models.TangleStacking.StackingFlags

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source}

/-- One step along a cycle keeps the label. -/
theorem pieceLabel_cyclePerm (q : CyclePoint (stackNext T₁ T₂ h)) :
    pieceLabel T₁ T₂ (stackCycle T₁ T₂ h q).1 = pieceLabel T₁ T₂ q.1 :=
  pieceLabel_next (next_cyclePerm partialInj_stackNext q)

/-- Steps along a cycle keep the label. -/
theorem pieceLabel_iterate (q : CyclePoint (stackNext T₁ T₂ h)) :
    ∀ j : ℕ, pieceLabel T₁ T₂ ((stackCycle T₁ T₂ h)^[j] q).1 = pieceLabel T₁ T₂ q.1
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', pieceLabel_cyclePerm, pieceLabel_iterate q j]

/-- Steps of any sign along a cycle keep the label. -/
theorem pieceLabel_zpow (q : CyclePoint (stackNext T₁ T₂ h)) (n : ℤ) :
    pieceLabel T₁ T₂ ((stackCycle T₁ T₂ h ^ n) q).1 = pieceLabel T₁ T₂ q.1 := by
  induction n using Int.induction_on with
  | zero => simp only [zpow_zero, Equiv.Perm.coe_one, id_eq]
  | succ i ih =>
    rw [show (i : ℤ) + 1 = 1 + i by ring, zpow_one_add, Equiv.Perm.mul_apply,
      pieceLabel_cyclePerm, ih]
  | pred i ih =>
    have hy : stackCycle T₁ T₂ h ((stackCycle T₁ T₂ h ^ (-(i : ℤ) - 1)) q) =
        (stackCycle T₁ T₂ h ^ (-(i : ℤ))) q := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring]
    rw [← pieceLabel_cyclePerm, hy, ih]

/-- A piece on a path is a piece of a composite band. -/
theorem exists_bandChain_of_onPath {p : StackPiece T₁ T₂} (hp : OnPath (stackNext T₁ T₂ h) p) :
    ∃ i j, j < bandLen T₁ T₂ h i ∧ bandChain T₁ T₂ h i j = p := by
  obtain ⟨st, hst, j, hj⟩ := hp
  set i := (stackBandEquiv T₁ T₂ h).symm ⟨st, hst⟩
  have hi : stackBandEquiv T₁ T₂ h i = ⟨st, hst⟩ := Equiv.apply_symm_apply _ _
  have hlt : j < chainLen (stackNext T₁ T₂ h) st := by
    by_contra hge
    push Not at hge
    have := walk_eq_none_of_le (walk_chainLen partialInj_stackNext hst) hge
    rw [hj] at this
    cases this
  have hlen : bandLen T₁ T₂ h i = chainLen (stackNext T₁ T₂ h) st := by
    unfold bandLen
    rw [hi]
  refine ⟨i, j, hlen ▸ hlt, ?_⟩
  have := walk_eq_piece partialInj_stackNext hst hlt
  rw [hj] at this
  unfold bandChain
  rw [hi]
  exact (Option.some.inj this).symm

/-- The flag of a squeezed band of a factor along a monotone path is a flag of the stacked
tangle. -/
theorem pieceFlag_mem (p : StackPiece T₁ T₂) (t s : C(I, I)) (ht : Monotone t) (hs : Monotone s) :
    ((fun u => pieceVal T₁ T₂ p (t u) (s u)), pieceLabel T₁ T₂ p) ∈
      ⋃ c, (stackTangle T₁ T₂ h).flagsOf c := by
  rw [mem_iUnion]
  by_cases hp : OnPath (stackNext T₁ T₂ h) p
  · obtain ⟨i, j, hj, hc⟩ := exists_bandChain_of_onPath hp
    obtain ⟨τ, hτ, hval⟩ := stackBand_piece_path i hj t ht
    refine ⟨.inl i, fun u => .inl (i, τ u, s u), ⟨τ, s, hτ, hs, rfl⟩, ?_⟩
    refine Prod.ext (funext fun u => ?_) ?_
    · show pieceVal T₁ T₂ p (t u) (s u) = stackBandMap T₁ T₂ h i ((τ u : ℝ), (s u : ℝ))
      rw [hval, hc]
    · show pieceLabel T₁ T₂ p = stackLabel T₁ T₂ h i
      rw [← hc]
      exact bandLabel_const i j hj
  · set qp : CyclePoint (stackNext T₁ T₂ h) := ⟨p, hp⟩ with hqp
    set cls : StackCycleClass T₁ T₂ h := Quotient.mk _ qp with hcls
    set c := Fintype.equivFin (StackCycleClass T₁ T₂ h) cls with hcdef
    have hrep : cycleRep T₁ T₂ h c = cls.out := by
      simp only [cycleRep, hcdef, Equiv.symm_apply_apply]
    have hsame : (stackCycle T₁ T₂ h).SameCycle (cycleRep T₁ T₂ h c) qp := by
      rw [hrep]
      exact Quotient.exact (Quotient.out_eq cls)
    obtain ⟨j, -, hjq⟩ := hsame.exists_pow_eq'
    rw [Equiv.Perm.coe_pow] at hjq
    set q := cycleRep T₁ T₂ h c
    set L : ℝ := (cycleLen partialInj_stackNext q : ℝ) with hLdef
    have hL : 0 < L := by rw [hLdef]; exact_mod_cast cycleLen_pos partialInj_stackNext q
    have hπ : 0 < 2 * π := by positivity
    let θ : C(I, ℝ) := ⟨fun u => 2 * π * (j + (t u : ℝ)) / L,
      ((continuous_const.mul (continuous_const.add (continuous_subtype_val.comp
        t.continuous))).div_const _)⟩
    have hθ : Monotone θ := fun a b hab => by
      show 2 * π * (j + (t a : ℝ)) / L ≤ 2 * π * (j + (t b : ℝ)) / L
      have : (t a : ℝ) ≤ t b := ht hab
      apply div_le_div_of_nonneg_right _ hL.le
      nlinarith
    refine ⟨.inr ((annEquiv T₁ T₂ h).symm (.inr c)),
      fun u => .inr ((annEquiv T₁ T₂ h).symm (.inr c), Circle.exp (θ u), s u),
      ⟨θ, s, hθ, hs, rfl⟩, ?_⟩
    refine Prod.ext (funext fun u => ?_) ?_
    · show pieceVal T₁ T₂ p (t u) (s u) = annVal T₁ T₂ h
        (annEquiv T₁ T₂ h ((annEquiv T₁ T₂ h).symm (.inr c))) (Circle.exp (θ u), s u)
      rw [Equiv.apply_symm_apply]
      show _ = circleLift (cycleAnn T₁ T₂ h c) (Circle.exp (θ u), s u)
      rw [circleLift_exp (cycleAnn_periodic c)]
      have hx : L * (θ u / (2 * π)) = j + (t u : ℝ) := by
        show L * (2 * π * (j + (t u : ℝ)) / L / (2 * π)) = _
        field_simp
      have h1 : (j : ℝ) ≤ j + (t u : ℝ) := by linarith [(t u).2.1]
      have h2 : (j : ℝ) + (t u : ℝ) ≤ j + 1 := by linarith [(t u).2.2]
      show _ = cycleGlue T₁ T₂ h q (L * (θ u / (2 * π)), (s u : ℝ))
      rw [hx, cycleGlue_coe q j h1 h2 (s u), hjq]
      congr 1
      apply Subtype.ext
      simp
    · show pieceLabel T₁ T₂ p = annLabel T₁ T₂ h
        (annEquiv T₁ T₂ h ((annEquiv T₁ T₂ h).symm (.inr c)))
      rw [Equiv.apply_symm_apply]
      show pieceLabel T₁ T₂ p = pieceLabel T₁ T₂ q.1
      rw [← pieceLabel_iterate q j, hjq]

/-- The lower squeeze of a flag of `T₁` is a flag of the stacked tangle. -/
theorem lower_flag_mem {c : Fin T₁.bands ⊕ Fin T₁.annuli} {q : (I → ℝ × ℝ × ℝ) × Lab}
    (hq : q ∈ T₁.flagsOf c) :
    flagMap (fun p => (p.1, p.2.1, p.2.2 / 2)) q ∈ ⋃ c', (stackTangle T₁ T₂ h).flagsOf c' := by
  obtain ⟨γ, hγ, rfl⟩ := hq
  rcases c with b | a
  · obtain ⟨t, s, ht, hs, rfl⟩ := hγ
    exact pieceFlag_mem (.inl b) t s ht hs
  · obtain ⟨θ, s, hθ, hs, rfl⟩ := hγ
    rw [mem_iUnion]
    refine ⟨.inr ((annEquiv T₁ T₂ h).symm (.inl (.inl a))),
      fun u => .inr ((annEquiv T₁ T₂ h).symm (.inl (.inl a)), Circle.exp (θ u), s u),
      ⟨θ, s, hθ, hs, rfl⟩, ?_⟩
    refine Prod.ext (funext fun u => ?_) ?_
    · show lowerSqueeze (T₁.toFun (.inr (a, Circle.exp (θ u), s u))) = annVal T₁ T₂ h
        (annEquiv T₁ T₂ h ((annEquiv T₁ T₂ h).symm (.inl (.inl a)))) (Circle.exp (θ u), s u)
      rw [Equiv.apply_symm_apply]
      rfl
    · show T₁.label (.inr a) = annLabel T₁ T₂ h
        (annEquiv T₁ T₂ h ((annEquiv T₁ T₂ h).symm (.inl (.inl a))))
      rw [Equiv.apply_symm_apply]
      rfl

/-- The upper squeeze of a flag of `T₂` is a flag of the stacked tangle. -/
theorem upper_flag_mem {c : Fin T₂.bands ⊕ Fin T₂.annuli} {q : (I → ℝ × ℝ × ℝ) × Lab}
    (hq : q ∈ T₂.flagsOf c) :
    flagMap (fun p => (p.1, p.2.1, (1 + p.2.2) / 2)) q ∈
      ⋃ c', (stackTangle T₁ T₂ h).flagsOf c' := by
  obtain ⟨γ, hγ, rfl⟩ := hq
  rcases c with b | a
  · obtain ⟨t, s, ht, hs, rfl⟩ := hγ
    exact pieceFlag_mem (.inr b) t s ht hs
  · obtain ⟨θ, s, hθ, hs, rfl⟩ := hγ
    rw [mem_iUnion]
    refine ⟨.inr ((annEquiv T₁ T₂ h).symm (.inl (.inr a))),
      fun u => .inr ((annEquiv T₁ T₂ h).symm (.inl (.inr a)), Circle.exp (θ u), s u),
      ⟨θ, s, hθ, hs, rfl⟩, ?_⟩
    refine Prod.ext (funext fun u => ?_) ?_
    · show upperSqueeze (T₂.toFun (.inr (a, Circle.exp (θ u), s u))) = annVal T₁ T₂ h
        (annEquiv T₁ T₂ h ((annEquiv T₁ T₂ h).symm (.inl (.inr a)))) (Circle.exp (θ u), s u)
      rw [Equiv.apply_symm_apply]
      rfl
    · show T₂.label (.inr a) = annLabel T₁ T₂ h
        (annEquiv T₁ T₂ h ((annEquiv T₁ T₂ h).symm (.inl (.inr a))))
      rw [Equiv.apply_symm_apply]
      rfl

end TangleStacking
