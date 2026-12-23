import Canon.Lemmas.NgDGA.StabChain
import Canon.Lemmas.NgDGA.SwapTame
import Canon.Lemmas.NgDGA.Transport

/-!
# Stabilisation

The differential algebra of a stabilised twist is tame isomorphic to a stabilisation of the
algebra of the smaller twist: the generators with an index on the new strand cancel in pairs
along the chain map of the stabilisation.
-/

namespace NgDGA

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The pairs of generators that cancel in a stabilisation. -/
inductive StabPair (ι : Type*) where
  /-- The new row of `c`, with that of `a`. -/
  | ca (j : ι)
  /-- The new column of `d`, with that of `a`. -/
  | da (i : ι)
  /-- The new row of `e`, with that of `b`. -/
  | eb (j : ι)
  /-- The new column of `f`, with that of `b`. -/
  | fb (i : ι)
  /-- The new column of `e`, with that of `c`. -/
  | ec (i : ι)
  /-- The new row of `f`, with that of `d`. -/
  | fd (j : ι)
  /-- The new corner of `e`, with that of `c`. -/
  | ee
  /-- The new corner of `f`, with that of `d`. -/
  | ff

/-- There are finitely many pairs. -/
instance [Finite ι] : Finite (StabPair ι) :=
  Finite.of_injective
    (fun x : StabPair ι => match x with
      | .ca j => Sum.inl ((0 : Fin 6), j) | .da i => .inl (1, i) | .eb j => .inl (2, j)
      | .fb i => .inl (3, i) | .ec i => .inl (4, i) | .fd j => .inl (5, j)
      | .ee => .inr false | .ff => .inr true)
    (by intro x y; cases x <;> cases y <;> simp)

/-- The upper generator of a pair. -/
def StabPair.x : StabPair ι → Gen (Option ι)
  | .ca j => .c none (some j)
  | .da i => .d (some i) none
  | .eb j => .e none (some j)
  | .fb i => .f (some i) none
  | .ec i => .e (some i) none
  | .fd j => .f none (some j)
  | .ee => .e none none
  | .ff => .f none none

/-- The lower generator of a pair. -/
def StabPair.y : StabPair ι → Gen (Option ι)
  | .ca j => .a ⟨(none, some j), nofun⟩
  | .da i => .a ⟨(some i, none), nofun⟩
  | .eb j => .b ⟨(none, some j), nofun⟩
  | .fb i => .b ⟨(some i, none), nofun⟩
  | .ec i => .c (some i) none
  | .fd j => .d none (some j)
  | .ee => .c none none
  | .ff => .d none none

/-- An old generator among those with one strand more. -/
def Gen.some : Gen ι → Gen (Option ι)
  | .a x => .a (somePair x)
  | .b x => .b (somePair x)
  | .c i j => .c i j
  | .d i j => .d i j
  | .e i j => .e i j
  | .f i j => .f i j

/-- A generator is old or belongs to one pair. -/
def splitGen : Gen (Option ι) → Gen ι ⊕ (StabPair ι ⊕ StabPair ι)
  | .a ⟨(.some i, .some j), h⟩ => .inl (.a ⟨(i, j), fun e => h (congrArg Option.some e)⟩)
  | .a ⟨(none, .some j), _⟩ => .inr (.inr (.ca j))
  | .a ⟨(.some i, none), _⟩ => .inr (.inr (.da i))
  | .a ⟨(none, none), h⟩ => absurd rfl h
  | .b ⟨(.some i, .some j), h⟩ => .inl (.b ⟨(i, j), fun e => h (congrArg Option.some e)⟩)
  | .b ⟨(none, .some j), _⟩ => .inr (.inr (.eb j))
  | .b ⟨(.some i, none), _⟩ => .inr (.inr (.fb i))
  | .b ⟨(none, none), h⟩ => absurd rfl h
  | .c (.some i) (.some j) => .inl (.c i j)
  | .c none (.some j) => .inr (.inl (.ca j))
  | .c (.some i) none => .inr (.inr (.ec i))
  | .c none none => .inr (.inr .ee)
  | .d (.some i) (.some j) => .inl (.d i j)
  | .d none (.some j) => .inr (.inr (.fd j))
  | .d (.some i) none => .inr (.inl (.da i))
  | .d none none => .inr (.inr .ff)
  | .e (.some i) (.some j) => .inl (.e i j)
  | .e none (.some j) => .inr (.inl (.eb j))
  | .e (.some i) none => .inr (.inl (.ec i))
  | .e none none => .inr (.inl .ee)
  | .f (.some i) (.some j) => .inl (.f i j)
  | .f none (.some j) => .inr (.inl (.fd j))
  | .f (.some i) none => .inr (.inl (.fb i))
  | .f none none => .inr (.inl .ff)

/-- The old generators and the pairs make up all generators. -/
def stabEquiv (ι : Type*) : Gen ι ⊕ (StabPair ι ⊕ StabPair ι) ≃ Gen (Option ι) where
  toFun := Sum.elim Gen.some (Sum.elim StabPair.x StabPair.y)
  invFun := splitGen
  left_inv x := by
    rcases x with g | q | q
    · cases g <;> rfl
    all_goals cases q <;> rfl
  right_inv g := by
    cases g with
    | a x => obtain ⟨⟨_ | i, _ | j⟩, h⟩ := x <;> first | rfl | exact absurd rfl h
    | b x => obtain ⟨⟨_ | i, _ | j⟩, h⟩ := x <;> first | rfl | exact absurd rfl h
    | c i j => cases i <;> cases j <;> rfl
    | d i j => cases i <;> cases j <;> rfl
    | e i j => cases i <;> cases j <;> rfl
    | f i j => cases i <;> cases j <;> rfl

/-- The degree of the lower generator of a pair. -/
def StabPair.deg (q : StabPair ι) : ℕ := q.y.deg

/-- The bijection respects degrees. -/
theorem deg_stabEquiv (x : Gen ι ⊕ (StabPair ι ⊕ StabPair ι)) :
    (stabEquiv ι x).deg = stabDeg Gen.deg StabPair.deg x := by
  rcases x with g | q | q
  · cases g <;> rfl
  all_goals cases q <;> rfl

/-- The ranking of the generators for the cancellation: the lower generators of the pairs above
the others, in the order `a`, `b`, the corners, the rest. -/
def stabRank : Gen (Option ι) → ℕ
  | .a ⟨(none, _), _⟩ => 1
  | .a ⟨(_, none), _⟩ => 1
  | .b ⟨(none, _), _⟩ => 2
  | .b ⟨(_, none), _⟩ => 2
  | .c none none => 3
  | .d none none => 3
  | .c (.some _) none => 4
  | .d none (.some _) => 4
  | _ => 0

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- All cords have rank at most one. -/
theorem stabRank_a (x : OffDiag (Option ι)) : stabRank (Gen.a x) ≤ 1 := by
  obtain ⟨⟨_ | i, _ | j⟩, h⟩ := x <;> simp [stabRank]

omit [Fintype ι] [DecidableEq ι] in
/-- The old cords have rank zero. -/
theorem incl_rename_mem_below {r : ℕ} (hr : 0 < r) (x : CordAlg R ι) :
    incl (rename R somePair x) ∈ below R stabRank r := by
  induction x using FreeAlgebra.induction with
  | grade0 s => simp
  | grade1 y =>
    rw [rename_ι, incl_ι]
    exact ι_mem_below (by simpa [stabRank, somePair] using hr)
  | mul a b ha hb => rw [map_mul, map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb

namespace Stab

variable {w : Weight R ι} {p : ι} (σ : Stab w p) (lam : Option ι → Rˣ) {t : Twist R ι}

/-- The new row of the left matrix of a stabilised twist. -/
theorem twist_L_none (b : Option ι) :
    incl ((twist lam t (p := p)).L none b) ∈ below R stabRank 1 := by
  simp only [twist, Twist.mul_L, scaleTwist, swapTwist, swapMat_map,
    Matrix.diagonal_map (map_zero _), AlgHom.commutes, Matrix.diagonal_mul, swapMat_mul_apply,
    reduceCtorEq, if_false, Equiv.swap_apply_right, sub_zero, map_mul]
  refine mul_mem (by simp) ?_
  rcases b with _ | l
  · simp [Twist.extend, optOne]
  · exact incl_rename_mem_below Nat.one_pos _

/-- The new column of the right matrix of a stabilised twist. -/
theorem twist_R'_none (a : Option ι) :
    incl ((twist lam t (p := p)).R' a none) ∈ below R stabRank 1 := by
  simp only [twist, Twist.mul_R', scaleTwist, swapTwist, swapMat_map,
    Matrix.diagonal_map (map_zero _), AlgHom.commutes, Matrix.mul_diagonal, mul_swapMat_apply,
    reduceCtorEq, if_false, Equiv.swap_apply_right, sub_zero, map_mul]
  refine mul_mem ?_ (by simp)
  rcases a with _ | l
  · simp [Twist.extend, optOne]
  · exact incl_rename_mem_below Nat.one_pos _

/-- The new row of a product with the left matrix involves only the old rows. -/
theorem twist_L_mul_none (X : Matrix (Option ι) (Option ι) (Alg R (Option ι))) (b : Option ι)
    {r : ℕ} (hr : 0 < r) (hX : ∀ l, X (some l) b ∈ below R stabRank r) :
    ((twist lam t (p := p)).L.map incl * X) none b ∈ below R stabRank r := by
  rw [Matrix.mul_apply, Fintype.sum_option]
  have h0 : (twist lam t (p := p)).L none none = 0 := by
    simp [twist, Twist.mul_L, scaleTwist, swapTwist, swapMat_map, swapMat_mul_apply,
      Twist.extend, optOne]
  simp only [Matrix.map_apply, h0, map_zero, zero_mul, zero_add]
  exact Subalgebra.sum_mem _ fun l _ =>
    mul_mem (below_mono hr (twist_L_none lam (some l))) (hX l)

/-- The new column of a product with the right matrix involves only the old columns. -/
theorem mul_twist_R'_none (X : Matrix (Option ι) (Option ι) (Alg R (Option ι))) (a : Option ι)
    {r : ℕ} (hr : 0 < r) (hX : ∀ l, X a (some l) ∈ below R stabRank r) :
    (X * (twist lam t (p := p)).R'.map incl) a none ∈ below R stabRank r := by
  rw [Matrix.mul_apply, Fintype.sum_option]
  have h0 : (twist lam t (p := p)).R' none none = 0 := by
    simp [twist, Twist.mul_R', scaleTwist, swapTwist, swapMat_map, mul_swapMat_apply,
      Twist.extend, optOne]
  simp only [Matrix.map_apply, h0, map_zero, mul_zero, zero_add]
  exact Subalgebra.sum_mem _ fun l _ =>
    mul_mem (hX l) (below_mono hr (twist_R'_none lam (some l)))

/-- The differential of an upper generator is a unit times the lower one and terms of lower
rank. -/
theorem exists_unit_dGen_x (q : StabPair ι) :
    ∃ u : Rˣ, (twist lam t (p := p)).dGen σ.weight q.x -
      (u : R) • FreeAlgebra.ι R q.y ∈ below R stabRank (stabRank q.y) := by
  have hb : ∀ {r : ℕ} (g : Gen (Option ι)), stabRank g < r →
      (FreeAlgebra.ι R g : Alg R (Option ι)) ∈ below R stabRank r := fun g => ι_mem_below
  have hold : ∀ (α : ι → ι → R) (α' : Option ι → Option ι → R) (δ : R) (i j : ι),
      weighted α' δ (fun x => FreeAlgebra.ι R (Gen.a x)) (some i) (some j) ∈
        below R stabRank 1 := by
    intro α α' δ i j
    by_cases h : i = j
    · subst h; simp
    · rw [weighted_ne _ _ _ ((Option.some_injective ι).ne h)]
      exact Subalgebra.smul_mem _ (hb _ (by simp [stabRank])) _
  have hA : ∀ i j, σ.weight.gA (some i) (some j) ∈ below R stabRank 1 := fun i j => by
    rw [Weight.gA, Weight.mA, weighted_map]
    simpa [Function.comp_def] using hold w.α σ.weight.α σ.weight.δ i j
  have hH : ∀ i j, σ.weight.gH (some i) (some j) ∈ below R stabRank 1 := fun i j => by
    rw [Weight.gH, Weight.mH, weighted_map]
    simpa [Function.comp_def] using hold w.β σ.weight.β σ.weight.γ i j
  have hfull : ∀ M : Matrix (Option ι) (Option ι) (CordAlg R (Option ι)),
      MatBelow stabRank 4 (M.map incl : Matrix _ _ (Alg R (Option ι))) := fun M i j =>
    incl_mem_below (fun x => lt_of_le_of_lt (stabRank_a x) (by norm_num)) _
  cases q with
  | ca j =>
    refine ⟨σ.βr, ?_⟩
    simp only [StabPair.x, StabPair.y, Twist.dGen, Matrix.sub_apply]
    rw [sub_right_comm]
    refine sub_mem ?_ (twist_L_mul_none lam _ _ Nat.one_pos fun l => hA l j)
    simp [Weight.gH, Weight.mH, weight, Weight.extend, weighted_ne]
  | da i =>
    refine ⟨σ.αc, ?_⟩
    simp only [StabPair.x, StabPair.y, Twist.dGen, Matrix.sub_apply]
    rw [sub_right_comm]
    refine sub_mem ?_ (mul_twist_R'_none lam _ _ Nat.one_pos fun l => hH i l)
    simp [Weight.gA, Weight.mA, weight, Weight.extend, weighted_ne]
  | eb j =>
    refine ⟨σ.βr, ?_⟩
    simp only [StabPair.x, StabPair.y, Twist.dGen, Matrix.sub_apply]
    rw [show ∀ a b c d : Alg R (Option ι), a - b - c - d = (a - d) - b - c from
      fun a b c d => by abel]
    refine sub_mem (sub_mem ?_ (hb _ ?_)) (twist_L_mul_none lam _ _ ?_ fun l => hb _ ?_)
    · simp [Weight.gBH, weight, Weight.extend, weighted_ne]
    all_goals simp [stabRank]
  | fb i =>
    refine ⟨σ.αc, ?_⟩
    simp only [StabPair.x, StabPair.y, Twist.dGen, Matrix.sub_apply]
    rw [show ∀ a b c d : Alg R (Option ι), a - b - c - d = (a - d) - b - c from
      fun a b c d => by abel]
    refine sub_mem (sub_mem ?_ (hb _ ?_)) (mul_twist_R'_none lam _ _ ?_ fun l => hb _ ?_)
    · simp [Weight.gB, weight, Weight.extend, weighted_ne]
    all_goals simp [stabRank]
  | ec i =>
    refine ⟨-1, ?_⟩
    simp only [StabPair.x, StabPair.y, Twist.dGen, Matrix.sub_apply, gC, Units.val_neg,
      Units.val_one, neg_smul, one_smul]
    rw [show ∀ a b c : Alg R (Option ι), a - b - c - -b = a - c from fun a b c => by abel]
    refine sub_mem ?_ ?_
    · rw [Weight.gBH, weighted_ne _ _ _ (Option.some_ne_none i)]
      exact Subalgebra.smul_mem _ (hb _ (by simp [stabRank])) _
    · rw [Matrix.mul_apply, Fintype.sum_option]
      refine add_mem (mul_mem (hfull _ _ _) (hb _ (by simp [stabRank])))
        (Subalgebra.sum_mem _ fun l _ => mul_mem (hfull _ _ _) (hb _ (by simp [stabRank])))
  | fd j =>
    refine ⟨-1, ?_⟩
    simp only [StabPair.x, StabPair.y, Twist.dGen, Matrix.sub_apply, gD, Units.val_neg,
      Units.val_one, neg_smul, one_smul]
    rw [show ∀ a b c : Alg R (Option ι), a - b - c - -b = a - c from fun a b c => by abel]
    refine sub_mem ?_ ?_
    · rw [Weight.gB, weighted_ne _ _ _ (Option.some_ne_none j).symm]
      exact Subalgebra.smul_mem _ (hb _ (by simp [stabRank])) _
    · rw [Matrix.mul_apply, Fintype.sum_option]
      refine add_mem (mul_mem (hb _ (by simp [stabRank])) (hfull _ _ _))
        (Subalgebra.sum_mem _ fun l _ => mul_mem (hb _ (by simp [stabRank])) (hfull _ _ _))
  | ee =>
    refine ⟨-1, ?_⟩
    simp only [StabPair.x, StabPair.y, Twist.dGen, Matrix.sub_apply, gC, Units.val_neg,
      Units.val_one, neg_smul, one_smul, Weight.gBH, weighted_self, map_zero]
    rw [show ∀ b c : Alg R (Option ι), 0 - b - c - -b = -c from fun b c => by abel]
    exact neg_mem (twist_L_mul_none lam _ _ (by simp [stabRank]) fun l =>
      hb _ (by simp [stabRank]))
  | ff =>
    refine ⟨-1, ?_⟩
    simp only [StabPair.x, StabPair.y, Twist.dGen, Matrix.sub_apply, gD, Units.val_neg,
      Units.val_one, neg_smul, one_smul, Weight.gB, weighted_self, map_zero]
    rw [show ∀ b c : Alg R (Option ι), 0 - b - c - -b = -c from fun b c => by abel]
    exact neg_mem (mul_twist_R'_none lam _ _ (by simp [stabRank]) fun l =>
      hb _ (by simp [stabRank]))

/-- The stabilised twist is valid. -/
theorem twist_isValid (ht : t.IsValid w) : (twist lam t (p := p)).IsValid σ.weight := by
  have hc : ∀ (α : Option ι → Option ι → R) (δ r c : R),
      (∀ j, p ≠ j → α (some p) (some j) = r) → (∀ i, i ≠ p → α (some i) (some p) = c) →
      (∀ j, α none (some j) = r) → (∀ i, α (some i) none = c) → r + c = δ →
      SwapCompatible α δ (some p) none := by
    intro α δ r c h1 h2 h3 h4 hsum
    refine ⟨by rw [h3, h4, add_comm]; exact hsum, fun a b hab hn1 hn2 => ?_⟩
    have hsw : ∀ i, i ≠ p → Equiv.swap (some p) none (some i) = some i := fun i hi =>
      Equiv.swap_apply_of_ne_of_ne ((Option.some_injective ι).ne hi) (Option.some_ne_none i)
    rcases a with _ | i <;> rcases b with _ | j
    · exact absurd rfl hab
    · have hj : j ≠ p := fun e => hn2 ⟨rfl, by rw [e]⟩
      rw [Equiv.swap_apply_right, hsw j hj, h1 j hj.symm, h3]
    · have hi : i ≠ p := fun e => hn1 ⟨by rw [e], rfl⟩
      rw [Equiv.swap_apply_right, hsw i hi, h2 i hi, h4]
    · by_cases hi : i = p
      · subst hi
        have hj : j ≠ i := fun e => hab (by rw [e])
        rw [Equiv.swap_apply_left, hsw j hj, h3, h1 j hj.symm]
      · rw [hsw i hi]
        by_cases hj : j = p
        · subst hj
          rw [Equiv.swap_apply_left, h4, h2 i hi]
        · rw [hsw j hj]
  exact ((ht.extend _ _ _ _).mul (swapTwist_isValid _
    (hc _ w.δ σ.αr σ.αc σ.hαr σ.hαc (fun _ => rfl) (fun _ => rfl) σ.hδ)
    (hc _ w.γ σ.βr σ.βc σ.hβr σ.hβc (fun _ => rfl) (fun _ => rfl) σ.hγ))).mul
    (scaleTwist_isValid _ _)

/-- The algebra of a stabilised twist is tame isomorphic to a stabilisation of the algebra of
the smaller twist. -/
theorem exists_tame_chain (ht : t.IsValid w) :
    ∃ F ∈ tame R (stabDeg (Gen.deg (ι := ι)) StabPair.deg),
      ∀ x, signedDer (stabDeg Gen.deg StabPair.deg)
          (fun g => rename R (stabEquiv ι).symm
            ((twist lam t (p := p)).dGen σ.weight (stabEquiv ι g))) (F x) =
        F (signedDer (stabDeg Gen.deg StabPair.deg)
          (stabGen ((σ.small lam t).dGen w)) x) := by
  choose u hu using σ.exists_unit_dGen_x lam (t := t)
  refine exists_tame_chain_of_cancellation_equiv (stabEquiv ι) deg_stabEquiv
    (fun g => Twist.dGen_mem_homog g) (fun g => ?_) (fun g hg => ?_)
    (fun g => Twist.dGen_mem_homog g) (fun g => ?_) (fun g hg => ?_)
    (σ.chainMap lam t) (σ.chainMap_mem_homog lam) (fun g => σ.chainMap_dGen lam ht g)
    (fun q => ?_) (fun g => ?_) stabRank u hu
  · simpa [Twist.diff] using
      Twist.diff_diff (σ.twist_isValid lam ht) (FreeAlgebra.ι R g)
  · cases g <;> simp_all [Gen.deg, Twist.dGen]
  · simpa [Twist.diff, small] using
      Twist.diff_diff (ht.mul (scaleTwist_isValid _ (σ.scale lam))) (FreeAlgebra.ι R g)
  · cases g <;> simp_all [Gen.deg, Twist.dGen]
  · cases q <;> simp [stabEquiv, StabPair.x, chainMap, chainVal]
  · cases g <;> simp [stabEquiv, Gen.some, chainMap, chainVal, somePair, cordVal]

end Stab

end NgDGA
