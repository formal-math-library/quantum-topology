import Canon.Lemmas.Topology.TorusChain.Topology

/-!
# A chain of tori is connected

Each piece of `StandardSurface.ChainSpace g` is connected, and neighbouring pieces share a neck.
-/

open Set Real Topology StandardSurface

noncomputable section

namespace StandardSurface.TorusChain.Conn

/-- `arg (exp t) ^ 2 = t ^ 2` for `-π ≤ t ≤ π` (both ends included). -/
theorem arg_exp_sq {t : ℝ} (h1 : -π ≤ t) (h2 : t ≤ π) :
    Complex.arg (Circle.exp t : ℂ) ^ 2 = t ^ 2 := by
  rw [← sq_abs, Topo.abs_arg_eq_arccos (Circle.norm_coe _), Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, arccos_cos (abs_nonneg t) (abs_le.2 ⟨h1, h2⟩),
    sq_abs]

/-- `exp (π + s) = - exp s` on the circle. -/
theorem exp_pi_add (s : ℝ) : (Circle.exp (π + s) : ℂ) = -(Circle.exp s : ℂ) := by
  rw [Circle.coe_exp, Circle.coe_exp]
  have h : ((π + s : ℝ) : ℂ) * Complex.I = π * Complex.I + (s : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- `t x` stays in `[-π, π]` for `0 ≤ t ≤ 1` and `|x| ≤ π`. -/
theorem mul_mem_pi {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : |x| ≤ π) :
    -π ≤ t * x ∧ t * x ≤ π := by
  refine abs_le.1 ?_
  rw [abs_mul, abs_of_nonneg ht0]
  nlinarith [abs_nonneg x]

/-- The circle `w = -1` lies in every piece of `Σ_{g+1}`. -/
theorem base_mem {g : ℕ} (k : Fin (chainLength (g + 1))) (s : ℝ) :
    (Circle.exp s, Circle.exp π) ∈ chainRegion (g + 1) k := by
  have hpi : Complex.arg (Circle.exp π : ℂ) = π := Circle.arg_exp (by linarith [pi_pos]) le_rfl
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · show 1 / 16 < Complex.arg (Circle.exp s : ℂ) ^ 2 + Complex.arg (Circle.exp π : ℂ) ^ 2
    rw [hpi]
    nlinarith [sq_nonneg (Complex.arg (Circle.exp s : ℂ)), two_le_pi]
  · show 1 / 16 < Complex.arg (-(Circle.exp s : ℂ)) ^ 2 + Complex.arg (Circle.exp π : ℂ) ^ 2
    rw [hpi]
    nlinarith [sq_nonneg (Complex.arg (-(Circle.exp s : ℂ))), two_le_pi]

/-- Moving `w` away from `1` (a larger `arg w ^ 2`) keeps a point in its piece of `Σ_{g+1}`. -/
theorem region_of_sq_le {g : ℕ} (k : Fin (chainLength (g + 1))) {z w w' : Circle}
    (h : (z, w) ∈ chainRegion (g + 1) k)
    (hw : Complex.arg (w : ℂ) ^ 2 ≤ Complex.arg (w' : ℂ) ^ 2) :
    (z, w') ∈ chainRegion (g + 1) k := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have h1 : 1 / 16 < Complex.arg (z : ℂ) ^ 2 + Complex.arg (w : ℂ) ^ 2 := h.1 hk
    show 1 / 16 < Complex.arg (z : ℂ) ^ 2 + Complex.arg (w' : ℂ) ^ 2
    linarith
  · have h1 : 1 / 16 < Complex.arg (-(z : ℂ)) ^ 2 + Complex.arg (w : ℂ) ^ 2 := h.2 hk
    show 1 / 16 < Complex.arg (-(z : ℂ)) ^ 2 + Complex.arg (w' : ℂ) ^ 2
    linarith

/-- `exp (-π) = exp π` on the circle. -/
theorem exp_neg_pi : Circle.exp (-π) = Circle.exp π := by
  apply Circle.ext
  rw [Circle.coe_exp, Circle.coe_exp]
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- Each piece of `Σ_{g+1}` is connected: vertical segments to the circle `w = -1`. -/
theorem isPreconnected_region_succ {g : ℕ} (k : Fin (chainLength (g + 1))) :
    IsPreconnected (chainRegion (g + 1) k) := by
  let C := range fun s : ℝ => (Circle.exp s, Circle.exp π)
  have hC : IsPreconnected C := isPreconnected_range (by fun_prop)
  have hCsub : C ⊆ chainRegion (g + 1) k := by
    rintro _ ⟨s, rfl⟩
    exact base_mem k s
  refine isPreconnected_of_forall (Circle.exp 0, Circle.exp π) fun p hp => ?_
  obtain ⟨z, w⟩ := p
  have hw : Circle.exp (Complex.arg (w : ℂ)) = w := Circle.exp_arg w
  have hlo := Complex.neg_pi_lt_arg (w : ℂ)
  have hhi := Complex.arg_le_pi (w : ℂ)
  by_cases hy : 0 ≤ Complex.arg (w : ℂ)
  · let T := (fun t : ℝ => (z, Circle.exp t)) '' Icc (Complex.arg (w : ℂ)) π
    have hT : IsPreconnected T := isPreconnected_Icc.image _ (by fun_prop)
    have hzπ : (z, Circle.exp π) ∈ T := ⟨π, ⟨hhi, le_rfl⟩, rfl⟩
    have hTsub : T ⊆ chainRegion (g + 1) k := by
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine region_of_sq_le k hp ?_
      rw [arg_exp_sq (by linarith) ht2]
      nlinarith
    refine ⟨T ∪ C, union_subset hTsub hCsub, Or.inr ⟨0, rfl⟩, Or.inl ?_,
      hT.union (z, Circle.exp π) hzπ ⟨Complex.arg (z : ℂ), ?_⟩ hC⟩
    · refine ⟨Complex.arg (w : ℂ), ⟨le_rfl, hhi⟩, ?_⟩
      show (z, Circle.exp (Complex.arg (w : ℂ))) = (z, w)
      rw [hw]
    · show (Circle.exp (Complex.arg (z : ℂ)), Circle.exp π) = (z, Circle.exp π)
      rw [Circle.exp_arg]
  · let T := (fun t : ℝ => (z, Circle.exp t)) '' Icc (-π) (Complex.arg (w : ℂ))
    have hT : IsPreconnected T := isPreconnected_Icc.image _ (by fun_prop)
    have hzπ : (z, Circle.exp π) ∈ T := ⟨-π, ⟨le_rfl, hlo.le⟩, by
      show (z, Circle.exp (-π)) = (z, Circle.exp π)
      rw [exp_neg_pi]⟩
    have hTsub : T ⊆ chainRegion (g + 1) k := by
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine region_of_sq_le k hp ?_
      rw [arg_exp_sq ht1 (by linarith)]
      nlinarith
    refine ⟨T ∪ C, union_subset hTsub hCsub, Or.inr ⟨0, rfl⟩, Or.inl ?_,
      hT.union (z, Circle.exp π) hzπ ⟨Complex.arg (z : ℂ), ?_⟩ hC⟩
    · refine ⟨Complex.arg (w : ℂ), ⟨hlo.le, le_rfl⟩, ?_⟩
      show (z, Circle.exp (Complex.arg (w : ℂ))) = (z, w)
      rw [hw]
    · show (Circle.exp (Complex.arg (z : ℂ)), Circle.exp π) = (z, Circle.exp π)
      rw [Circle.exp_arg]

/-- The cap about `(1, 1)` is connected: rays to its centre. -/
theorem isPreconnected_cap0 : IsPreconnected {p : Circle × Circle | distSqOne p < 1} := by
  refine isPreconnected_of_forall (Circle.exp 0, Circle.exp 0) fun p hp => ?_
  obtain ⟨z, w⟩ := p
  have hp' : Complex.arg (z : ℂ) ^ 2 + Complex.arg (w : ℂ) ^ 2 < 1 := hp
  let T := (fun t : ℝ => (Circle.exp (t * Complex.arg (z : ℂ)),
    Circle.exp (t * Complex.arg (w : ℂ)))) '' Icc 0 1
  have hT : IsPreconnected T := isPreconnected_Icc.image _ (by fun_prop)
  refine ⟨T, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [zero_mul]⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only [one_mul, Circle.exp_arg]⟩, hT⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  obtain ⟨a1, a2⟩ := mul_mem_pi ht0 ht1 (Complex.abs_arg_le_pi (z : ℂ))
  obtain ⟨b1, b2⟩ := mul_mem_pi ht0 ht1 (Complex.abs_arg_le_pi (w : ℂ))
  show Complex.arg (Circle.exp (t * Complex.arg (z : ℂ)) : ℂ) ^ 2 +
    Complex.arg (Circle.exp (t * Complex.arg (w : ℂ)) : ℂ) ^ 2 < 1
  rw [arg_exp_sq a1 a2, arg_exp_sq b1 b2]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (Complex.arg (z : ℂ)), sq_nonneg (Complex.arg (w : ℂ))]

/-- The cap about `(-1, 1)` is connected: rays to its centre. -/
theorem isPreconnected_cap1 : IsPreconnected {p : Circle × Circle | distSqNegOne p < 1} := by
  refine isPreconnected_of_forall (Circle.exp (π + 0 * 0), Circle.exp (0 * 0)) fun p hp => ?_
  obtain ⟨z, w⟩ := p
  have hp' : Complex.arg (-(z : ℂ)) ^ 2 + Complex.arg (w : ℂ) ^ 2 < 1 := hp
  let T := (fun t : ℝ => (Circle.exp (π + t * Complex.arg (-(z : ℂ))),
    Circle.exp (t * Complex.arg (w : ℂ)))) '' Icc 0 1
  have hT : IsPreconnected T := isPreconnected_Icc.image _ (by fun_prop)
  have hz : Circle.exp (π + Complex.arg (-(z : ℂ))) = z := by
    apply Circle.ext
    rw [exp_pi_add, Topo.exp_arg_neg, neg_neg]
  refine ⟨T, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [zero_mul]⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only [one_mul, hz, Circle.exp_arg]⟩, hT⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  obtain ⟨a1, a2⟩ := mul_mem_pi ht0 ht1 (Complex.abs_arg_le_pi (-(z : ℂ)))
  obtain ⟨b1, b2⟩ := mul_mem_pi ht0 ht1 (Complex.abs_arg_le_pi (w : ℂ))
  show Complex.arg (-(Circle.exp (π + t * Complex.arg (-(z : ℂ))) : ℂ)) ^ 2 +
    Complex.arg (Circle.exp (t * Complex.arg (w : ℂ)) : ℂ) ^ 2 < 1
  rw [exp_pi_add, neg_neg, arg_exp_sq a1 a2, arg_exp_sq b1 b2]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (Complex.arg (-(z : ℂ))), sq_nonneg (Complex.arg (w : ℂ))]

/-- Each piece of `Σ_g` is connected. -/
theorem isPreconnected_region (g : ℕ) (k : Fin (chainLength g)) :
    IsPreconnected (chainRegion g k) := by
  cases g with
  | zero =>
    by_cases hk : k.val = 0
    · simp only [chainRegion, hk, if_true]
      exact isPreconnected_cap0
    · simp only [chainRegion, hk, if_false]
      exact isPreconnected_cap1
  | succ g => exact isPreconnected_region_succ k

/-- The neck point `p₀ = (e^{i/2}, 1)`, at `ρ = ε`. -/
def p0 : Circle × Circle := (Circle.exp (1 / 2), Circle.exp 0)

/-- `ρ(p₀)² = 1/4`. -/
theorem distSqOne_p0 : distSqOne p0 = 1 / 4 := by
  show Complex.arg (Circle.exp (1 / 2) : ℂ) ^ 2 + Complex.arg (Circle.exp 0 : ℂ) ^ 2 = 1 / 4
  rw [arg_exp_sq (by linarith [pi_pos]) (by linarith [two_le_pi]),
    arg_exp_sq (by linarith [pi_pos]) (by linarith [pi_pos])]
  norm_num

/-- `ρ'(neckMap p₀)² = 1/4`: the partner of `p₀` is at `ρ' = ε` about `(-1, 1)`. -/
theorem distSqNegOne_neckMap_p0 : distSqNegOne (neckMap p0) = 1 / 4 := by
  have hx : Complex.arg (Circle.exp (1 / 2) : ℂ) = 1 / 2 :=
    Circle.arg_exp (by linarith [pi_pos]) (by linarith [two_le_pi])
  have hy : Complex.arg (Circle.exp 0 : ℂ) = 0 := Circle.arg_exp (by linarith [pi_pos]) pi_pos.le
  have h1 : neckMap p0 = (Circle.exp (π + -(1 / 2)), Circle.exp 0) := by
    show (Circle.exp (π - Complex.arg (Circle.exp (1 / 2) : ℂ) / (4 * distSqOne p0)),
      Circle.exp (Complex.arg (Circle.exp 0 : ℂ) / (4 * distSqOne p0))) = _
    rw [hx, hy, distSqOne_p0]
    norm_num
    rfl
  rw [h1]
  show Complex.arg (-(Circle.exp (π + -(1 / 2)) : ℂ)) ^ 2 +
    Complex.arg (Circle.exp 0 : ℂ) ^ 2 = 1 / 4
  rw [exp_pi_add, neg_neg, arg_exp_sq (by linarith [two_le_pi]) (by linarith [pi_pos]), hy]
  norm_num

/-- `p₀` lies in every piece with a successor. -/
theorem p0_mem {g : ℕ} (k : Fin (chainLength g)) (hk : k.val + 1 < chainLength g) :
    p0 ∈ chainRegion g k := by
  have h0 := distSqOne_p0
  cases g with
  | zero =>
    have hk0 : k.val = 0 := by
      have hc : chainLength 0 = 2 := rfl
      omega
    simp only [chainRegion, hk0, if_true, mem_ofPred_eq]
    linarith
  | succ g =>
    refine ⟨fun _ => by linarith, fun _ => ?_⟩
    by_contra hn
    exact Topo.not_near_both p0 (by linarith) (by linarith)

/-- `neckMap p₀` lies in every piece with a predecessor. -/
theorem neckMap_p0_mem {g : ℕ} (k : Fin (chainLength g)) (hk : 0 < k.val) :
    neckMap p0 ∈ chainRegion g k := by
  have h0 := distSqNegOne_neckMap_p0
  cases g with
  | zero =>
    have hk0 : k.val ≠ 0 := Nat.pos_iff_ne_zero.mp hk
    simp only [chainRegion, hk0, if_false, mem_ofPred_eq]
    linarith
  | succ g =>
    refine ⟨fun _ => ?_, fun _ => by linarith⟩
    by_contra hn
    exact Topo.not_near_both (neckMap p0) (by linarith) (by linarith)

/-- The piece map `[k, ·] : chainRegion g k → Σ_g`. -/
def pieceMap {g : ℕ} (k : Fin (chainLength g)) (p : chainRegion g k) : ChainSpace g :=
  Quot.mk (Neck g) ⟨(k, p.1), p.2⟩

/-- The image of each piece in `Σ_g` is connected. -/
theorem isPreconnected_piece (g : ℕ) (k : Fin (chainLength g)) :
    IsPreconnected (range (pieceMap k)) := by
  have := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_region g k)
  exact isPreconnected_range
    (continuous_quot_mk.comp (Continuous.subtype_mk
      (continuous_const.prodMk continuous_subtype_val) _))

/-- Every piece is non-empty. -/
theorem region_nonempty (g : ℕ) (k : Fin (chainLength g)) : (chainRegion g k).Nonempty := by
  cases g with
  | zero =>
    have hc : chainLength 0 = 2 := rfl
    by_cases hk : k.val = 0
    · exact ⟨p0, p0_mem k (by omega)⟩
    · exact ⟨neckMap p0, neckMap_p0_mem k (by omega)⟩
  | succ g => exact ⟨_, base_mem k 0⟩

/-- `Σ_g` is connected, for every `g`. -/
theorem chainConnected : ∀ g, ConnectedSpace (ChainSpace g) := by
  intro g
  have hlen : 0 < chainLength g := by
    cases g with
    | zero => exact Nat.two_pos
    | succ g => exact Nat.succ_pos g
  let k0 : Fin (chainLength g) := ⟨0, hlen⟩
  obtain ⟨a0, ha0⟩ := region_nonempty g k0
  let x0 : ChainSpace g := pieceMap k0 ⟨a0, ha0⟩
  have key : ∀ n (hn : n < chainLength g),
      range (pieceMap (⟨n, hn⟩ : Fin (chainLength g))) ⊆ connectedComponent x0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact (isPreconnected_piece g _).subset_connectedComponent ⟨⟨a0, ha0⟩, rfl⟩
    | succ n ih =>
      intro hn
      have hn' : n < chainLength g := by omega
      let y := pieceMap (⟨n, hn'⟩ : Fin (chainLength g)) ⟨p0, p0_mem _ hn⟩
      have hy1 : y ∈ connectedComponent x0 := ih hn' ⟨_, rfl⟩
      have h0 := distSqOne_p0
      have hy2 : y ∈ range (pieceMap (⟨n + 1, hn⟩ : Fin (chainLength g))) :=
        ⟨⟨neckMap p0, neckMap_p0_mem _ (Nat.succ_pos n)⟩,
          (Quot.sound ⟨rfl, by linarith, by linarith, rfl⟩).symm⟩
      rw [connectedComponent_eq hy1]
      exact (isPreconnected_piece g _).subset_connectedComponent hy2
  have hall : connectedComponent x0 = univ := by
    refine eq_univ_of_forall fun u => ?_
    obtain ⟨a, rfl⟩ := Quot.exists_rep u
    exact key a.1.1.val a.1.1.isLt ⟨⟨a.1.2, a.2⟩, rfl⟩
  exact connectedSpace_iff_connectedComponent.mpr ⟨x0, hall⟩

end StandardSurface.TorusChain.Conn
