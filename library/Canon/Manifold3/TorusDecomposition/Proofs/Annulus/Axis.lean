/-
The axis of a commutative group acting on a tree without a fixed vertex.
-/
import Canon.Manifold3.Fibration.Proofs.TreeAxis
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TreePotential

/-!
# The axis of a commutative group

A commutative group acts on a tree without inversion and one of its elements fixes no vertex.
Then the group translates an injective line of the tree through a homomorphism to the integers,
which kills every element that fixes a vertex.  Two lines that stay at bounded distance are the
same line, so the group carries the line of the translation onto itself.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_axis_of_commute`
-/

open Canon.TreeSplitting SimpleGraph

namespace NormalSurfaces.TorusUniqueness

variable {V : Type*} {T : SimpleGraph V}

/-- A piece of an injective line of a tree is the path between its ends. -/
theorem exists_segment {γ : ℤ → V} (hγ : Function.Injective γ)
    (hstep : ∀ i, T.Adj (γ i) (γ (i + 1))) (i : ℤ) :
    ∀ n : ℕ, ∃ p : T.Walk (γ i) (γ (i + n)), p.IsPath ∧ p.length = n ∧
      ∀ z, z ∈ p.support ↔ ∃ k ≤ n, z = γ (i + (k : ℕ))
  | 0 => ⟨Walk.nil.copy rfl (by simp), by simp, by simp, fun z => by simp⟩
  | n + 1 => by
    obtain ⟨p, hp, hl, hs⟩ := exists_segment hγ hstep i n
    have h : T.Adj (γ (i + n)) (γ (i + (n + 1 : ℕ))) := by
      simpa [add_assoc] using hstep (i + n)
    refine ⟨p.concat h, Walk.concat_isPath_iff h |>.2 ⟨hp, fun hm => ?_⟩, by simp [hl],
      fun z => ?_⟩
    · obtain ⟨k, hk, e⟩ := (hs _).1 hm
      have := hγ e
      omega
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton, hs]
      constructor
      · rintro (⟨k, hk, rfl⟩ | rfl)
        exacts [⟨k, by omega, rfl⟩, ⟨n + 1, le_rfl, rfl⟩]
      · rintro ⟨k, hk, rfl⟩
        rcases hk.lt_or_eq with hk | rfl
        exacts [.inl ⟨k, by omega, rfl⟩, .inr rfl]

/-- The distance along an injective line of a tree is the difference of the numbers. -/
theorem dist_of_line (hT : T.IsTree) {γ : ℤ → V} (hγ : Function.Injective γ)
    (hstep : ∀ i, T.Adj (γ i) (γ (i + 1))) (i j : ℤ) :
    T.dist (γ i) (γ j) = (j - i).natAbs := by
  have key : ∀ (i : ℤ) (n : ℕ), T.dist (γ i) (γ (i + n)) = n := fun i n => by
    obtain ⟨p, hp, hl, -⟩ := exists_segment hγ hstep i n
    obtain ⟨q, hq, hql⟩ := hT.connected.exists_path_of_dist (γ i) (γ (i + n))
    rw [← hql, (hT.existsUnique_path _ _).unique hq hp, hl]
  rcases le_total i j with h | h
  · obtain ⟨n, rfl⟩ := Int.le.dest h
    simp [key]
  · obtain ⟨n, rfl⟩ := Int.le.dest h
    rw [SimpleGraph.dist_comm, key]
    omega

/-- Two lines of a tree that stay at bounded distance along a progression are one line. -/
theorem mem_range_of_bounded (hT : T.IsTree) {γ γ' : ℤ → V} (hγ : Function.Injective γ)
    (hstep : ∀ i, T.Adj (γ i) (γ (i + 1))) (hγ' : Function.Injective γ')
    (hstep' : ∀ i, T.Adj (γ' i) (γ' (i + 1))) {d c : ℕ} (hd : 0 < d)
    (hc : ∀ k : ℤ, T.dist (γ' (k * d)) (γ (k * d)) ≤ c) (i : ℤ) : γ' i ∈ Set.range γ := by
  classical
  let k : ℕ := i.natAbs + c + 1
  let N : ℕ := k * d
  have hN : i.natAbs + c < N := (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ hd)
  have hNp : T.dist (γ' N) (γ N) ≤ c := by simpa [N] using hc k
  have hNn : T.dist (γ' (-N)) (γ (-N)) ≤ c := by simpa [N, neg_mul] using hc (-k)
  obtain ⟨q₁, -, hq₁⟩ := hT.connected.exists_path_of_dist (γ' (-N)) (γ (-N))
  obtain ⟨q₂, -, hq₂⟩ := hT.connected.exists_path_of_dist (γ N) (γ' N)
  obtain ⟨p, -, -, hps⟩ := exists_segment hγ hstep (-N) (2 * N)
  obtain ⟨p', hp', -, hps'⟩ := exists_segment hγ' hstep' (-N) (2 * N)
  have e : ∀ f : ℤ → V, f (-(N : ℤ) + (2 * N : ℕ)) = f N := fun f =>
    congrArg f (by push_cast; ring)
  let W := q₁.append ((p.copy rfl (e γ)).append q₂)
  have hmem : γ' i ∈ W.support := by
    refine W.support_bypass_subset_support ?_
    rw [(hT.existsUnique_path _ _).unique W.bypass_isPath
      ((Walk.isPath_copy p' rfl (e γ')).2 hp'), Walk.support_copy, hps']
    exact ⟨(i + N).toNat, by omega, congrArg γ' (by omega)⟩
  simp only [W, Walk.mem_support_append_iff, Walk.support_copy] at hmem
  rcases hmem with h | h | h
  · have h1 : T.dist (γ' (-N)) (γ' i) ≤ c :=
      ((T.dist_le (q₁.takeUntil _ h)).trans (q₁.length_takeUntil_le_length h)).trans (hq₁ ▸ hNn)
    rw [dist_of_line hT hγ' hstep'] at h1
    omega
  · obtain ⟨j, -, e⟩ := (hps _).1 h
    exact ⟨_, e.symm⟩
  · have h1 : T.dist (γ' i) (γ' N) ≤ c :=
      ((T.dist_le (q₂.dropUntil _ h)).trans (q₂.length_dropUntil_le_length h)).trans
        (hq₂ ▸ SimpleGraph.dist_comm (G := T) ▸ hNp)
    rw [dist_of_line hT hγ' hstep'] at h1
    omega

variable {G : Type*} [Group G] [MulAction G V]

/-- An element without fixed vertex translates an injective line. -/
theorem exists_translated_line (hT : T.IsTree) (hadj : PreservesAdj G T) (hinv : NoInversion G T)
    {g : G} (hg : ∀ v : V, g • v ≠ v) :
    ∃ (γ : ℤ → V) (d : ℕ), 0 < d ∧ Function.Injective γ ∧ (∀ i, T.Adj (γ i) (γ (i + 1))) ∧
      ∀ i, g • γ i = γ (i + d) := by
  classical
  have hex : ∃ d x, T.dist x (g • x) = d :=
    let ⟨v⟩ := hT.connected.nonempty
    ⟨_, v, rfl⟩
  obtain ⟨x, hxd⟩ := Nat.find_spec hex
  set d := Nat.find hex
  obtain ⟨P, hP, hPl⟩ := hT.connected.exists_path_of_dist x (g • x)
  rw [hxd] at hPl
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => hg x
    (Walk.eq_of_length_eq_zero (hPl.trans h0)).symm
  let γ : ℤ → V := fun i => g ^ (i / d) • P.getVert (i % d).toNat
  have hγ : ∀ (q : ℤ) (r : ℕ), r ≤ d → γ (q * d + r) = g ^ q • P.getVert r := fun q r hr => by
    rcases hr.lt_or_eq with hr | rfl
    · simp only [γ]
      rw [show (q * (d : ℤ) + r) / d = q by
          rw [add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega)
            (by exact_mod_cast hr), zero_add],
        show (q * (d : ℤ) + r) % d = r by
          rw [add_comm, Int.add_mul_emod_self_right]
          exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr)]
      simp
    · simp only [γ]
      rw [show q * (d : ℤ) + d = (q + 1) * d by ring, Int.mul_ediv_cancel _ (by omega),
        Int.mul_emod_left]
      simp [zpow_add, mul_smul, ← hPl]
  have hsplit : ∀ i : ℤ, ∃ (q : ℤ) (r : ℕ), r < d ∧ i = q * d + r := fun i =>
    ⟨i / d, (i % d).toNat, by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega)
      omega, by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      exact (Int.ediv_mul_add_emod i d).symm⟩
  have hstep : ∀ i, T.Adj (γ i) (γ (i + 1)) := fun i => by
    obtain ⟨q, r, hr, rfl⟩ := hsplit i
    rw [hγ q r hr.le, show q * (d : ℤ) + r + 1 = q * d + (r + 1 : ℕ) by push_cast; ring,
      hγ q (r + 1) hr]
    exact hadj _ (P.adj_getVert_succ (by omega))
  refine ⟨γ, d, hd, hT.injective_of_adj_succ γ hstep fun i => ?_, hstep, fun i => ?_⟩
  · obtain ⟨q, r, hr, rfl⟩ := hsplit i
    rcases (show r + 2 ≤ d ∨ r + 1 = d by omega) with hr2 | hr2
    · rw [hγ q r hr.le, show q * (d : ℤ) + r + 2 = q * d + (r + 2 : ℕ) by push_cast; ring,
        hγ q (r + 2) hr2]
      intro e
      have := hP.getVert_injOn (show r + 2 ≤ P.length by omega) (show r ≤ P.length by omega)
        (MulAction.injective _ e)
      omega
    · rw [hγ q r hr.le, show q * (d : ℤ) + r + 2 = (q + 1) * d + (1 : ℕ) by
          rw [show (d : ℤ) = r + 1 by omega]; push_cast; ring, hγ (q + 1) 1 hd,
        zpow_add, zpow_one, mul_smul]
      intro e
      replace e : g • P.getVert 1 = P.getVert r := MulAction.injective (g ^ q) e
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · have hadj' : T.Adj x (g • x) := SimpleGraph.dist_eq_one_iff_adj.1 (by omega)
        rw [P.getVert_of_length_le (show P.length ≤ 1 by omega), P.getVert_zero] at e
        exact hinv g hadj' rfl e
      · have hle : T.dist (P.getVert 1) (g • P.getVert 1) ≤ d - 2 := by
          rw [e]
          refine (T.dist_le (((P.take r).drop 1).copy ?_ rfl)).trans ?_
          · rw [Walk.take_getVert, Nat.min_eq_right hr0]
          · simp only [Walk.length_copy, Walk.drop_length, Walk.take_length]
            omega
        have := Nat.find_min' hex ⟨P.getVert 1, rfl⟩
        omega
  · obtain ⟨q, r, hr, rfl⟩ := hsplit i
    rw [show q * (d : ℤ) + r + d = (q + 1) * d + r by ring, hγ q r hr.le, hγ (q + 1) r hr.le,
      smul_smul, ← zpow_one_add, add_comm]

/-- **An element that commutes with a translation of a line shifts this line**: it keeps the
direction. -/
theorem exists_shift_of_commute (hT : T.IsTree) (hadj : PreservesAdj G T) {γ : ℤ → V}
    (hγ : Function.Injective γ) (hstep : ∀ i, T.Adj (γ i) (γ (i + 1))) {g : G} {d : ℕ} (hd : 0 < d)
    (hshift : ∀ i, g • γ i = γ (i + d)) (hpow : ∀ k i : ℤ, g ^ k • γ i = γ (i + k * d)) (a : G)
    (hcomm : ∀ b : G, a * b = b * a) : ∃ c : ℤ, ∀ i, a • γ i = γ (i + c) := by
  have hbd : ∀ i, a • γ i ∈ Set.range γ := mem_range_of_bounded hT hγ hstep
    (fun i j e => hγ (MulAction.injective a e)) (fun i => hadj a (hstep i)) hd
    (c := T.dist (a • γ 0) (γ 0)) fun k => by
      rw [show γ (k * d) = g ^ k • γ 0 by rw [hpow, zero_add], ← mul_smul, hcomm, mul_smul,
        Canon.TreePotential.dist_smul hT hadj]
  choose σ hσ using hbd
  have hinj : Function.Injective σ := fun i j e =>
    hγ (MulAction.injective a (((hσ i).symm.trans (congrArg γ e)).trans (hσ j)))
  have hone : ∀ i, σ (i + 1) = σ i + 1 ∨ σ (i + 1) = σ i - 1 := fun i => by
    have h := SimpleGraph.dist_eq_one_iff_adj.2 (hadj a (hstep i))
    rw [← hσ, ← hσ, dist_of_line hT hγ hstep] at h
    omega
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ σ 1 = σ 0 + ε := by
    rcases hone 0 with h | h
    exacts [⟨1, .inl rfl, h⟩, ⟨-1, .inr rfl, by rw [zero_add] at h; omega⟩]
  have hconst : ∀ i, σ (i + 1) = σ i + ε := fun i => by
    have hnext : ∀ j, σ (j + 1 + 1) - σ (j + 1) = σ (j + 1) - σ j := fun j => by
      have := hone j
      have := hone (j + 1)
      have h2 : σ (j + 1 + 1) ≠ σ j := fun e => by have := hinj e; omega
      omega
    suffices σ (i + 1) - σ i = ε by omega
    induction i using Int.induction_on with
    | zero => simp [he]
    | succ n ih => rw [hnext, ih]
    | pred n ih =>
      have h := hnext (-n - 1)
      rw [show -(n : ℤ) - 1 + 1 = -n by ring] at h ⊢
      omega
  have hlin : ∀ i : ℤ, σ i = σ 0 + ε * i := fun i => by
    induction i using Int.induction_on with
    | zero => simp
    | succ n ih => rw [hconst, ih]; ring
    | pred n ih =>
      have h := hconst (-n - 1)
      rw [show -(n : ℤ) - 1 + 1 = -n by ring, ih] at h
      linarith
  have hd' : σ (0 + (d : ℤ)) = σ 0 + d := hγ <| by
    rw [hσ, ← hshift, ← mul_smul, hcomm, mul_smul, ← hσ, hshift]
  rw [zero_add, hlin (d : ℤ)] at hd'
  refine ⟨σ 0, fun i => ?_⟩
  rw [← hσ, hlin]
  rcases hε with rfl | rfl
  · exact congrArg γ (by ring)
  · omega

/-- An element that shifts a line and fixes a vertex fixes the line. -/
theorem shift_eq_zero_of_fixed (hT : T.IsTree) (hadj : PreservesAdj G T) {γ : ℤ → V}
    (hγ : Function.Injective γ) (hstep : ∀ i, T.Adj (γ i) (γ (i + 1))) {a : G} {v : V} {n : ℤ}
    (hn : ∀ i, a • γ i = γ (i + n)) (hv : a • v = v) : n = 0 := by
  by_contra h0
  have hk : ∀ k : ℕ, T.dist (γ 0) (γ (k * n)) ≤ 2 * T.dist (γ 0) v := fun k => by
    have hp : ∀ j : ℕ, a ^ j • γ 0 = γ (j * n) ∧ a ^ j • v = v := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', mul_smul, mul_smul, ih.1, ih.2, hv, hn]
        exact ⟨congrArg γ (by push_cast; ring), rfl⟩
    rw [← (hp k).1]
    refine (hT.connected.dist_triangle (v := v)).trans ?_
    have h := Canon.TreePotential.dist_smul hT hadj (a ^ k) v (γ 0)
    rw [(hp k).2, SimpleGraph.dist_comm (u := v) (v := γ 0)] at h
    omega
  have := hk (2 * T.dist (γ 0) v + 1)
  rw [dist_of_line hT hγ hstep, sub_zero, Int.natAbs_mul] at this
  have := Nat.le_mul_of_pos_right (2 * T.dist (γ 0) v + 1) (Int.natAbs_pos.2 h0)
  simp only [Int.natAbs_natCast] at *
  omega

/-- A homomorphism to the integers that is not trivial is a positive step times a surjection. -/
theorem exists_surjective_step {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hne : ∃ g, φ g ≠ 1) : ∃ (L : ℕ) (χ : G →* Multiplicative ℤ), 0 < L ∧
      Function.Surjective χ ∧ ∀ a, (L : ℤ) * (χ a).toAdd = (φ a).toAdd := by
  let c : G → ℤ := fun a => (φ a).toAdd
  let H : AddSubgroup ℤ :=
    { carrier := Set.range c
      zero_mem' := ⟨1, congrArg Multiplicative.toAdd φ.map_one⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, congrArg Multiplicative.toAdd (φ.map_mul a b)⟩
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨a⁻¹, congrArg Multiplicative.toAdd (φ.map_inv a)⟩ }
  obtain ⟨L, hL⟩ := Int.subgroup_cyclic H
  have hmem : ∀ m : ℤ, (∃ a, c a = m) ↔ L ∣ m := fun m => by
    rw [← Int.mem_zmultiples_iff, AddSubgroup.zmultiples_eq_closure, ← hL]
    rfl
  have hL0 : L ≠ 0 := fun h => by
    obtain ⟨g, hg⟩ := hne
    have := (hmem _).1 ⟨g, rfl⟩
    rw [h, zero_dvd_iff] at this
    exact hg (Multiplicative.toAdd.injective this)
  choose q hq using fun a => (hmem (c a)).1 ⟨a, rfl⟩
  let χ : G →* Multiplicative ℤ :=
    { toFun := fun a => Multiplicative.ofAdd (L.sign * q a)
      map_one' := congrArg Multiplicative.ofAdd (by
        have h : c 1 = 0 := congrArg Multiplicative.toAdd φ.map_one
        have := (hq 1).symm.trans h
        rw [mul_eq_zero] at this
        simp [this.resolve_left hL0])
      map_mul' := fun a b => by
        rw [← ofAdd_add, ← mul_add]
        refine congrArg (fun n => Multiplicative.ofAdd (L.sign * n)) (mul_left_cancel₀ hL0 ?_)
        rw [mul_add, ← hq, ← hq, ← hq]
        exact congrArg Multiplicative.toAdd (φ.map_mul a b) }
  have hχ : ∀ a, (L.natAbs : ℤ) * (χ a).toAdd = c a := fun a => by
    show (L.natAbs : ℤ) * (L.sign * q a) = c a
    rw [← mul_assoc, mul_comm (L.natAbs : ℤ), Int.sign_mul_natAbs, ← hq]
  refine ⟨L.natAbs, χ, Int.natAbs_pos.2 hL0, fun m => ?_, hχ⟩
  obtain ⟨a, ha⟩ := (hmem (L.natAbs * m.toAdd)).2
    (Dvd.dvd.mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
  refine ⟨a, Multiplicative.toAdd.injective (mul_left_cancel₀ (Int.natCast_ne_zero.2
    (Int.natAbs_ne_zero.2 hL0)) ?_)⟩
  rw [hχ, ha]

/-- **The axis.**  A commutative group that acts on a tree without inversion, some element fixing
no vertex, translates a line through a surjection to the integers times a positive step, and this
surjection kills the elements that fix a vertex. -/
theorem exists_axis_of_commute (hT : T.IsTree) (hadj : PreservesAdj G T) (hinv : NoInversion G T)
    (hcomm : ∀ a b : G, a * b = b * a) (hfree : ∃ g : G, ∀ v : V, g • v ≠ v) :
    ∃ (γ : ℤ → V) (L : ℕ) (χ : G →* Multiplicative ℤ), 0 < L ∧ Function.Surjective χ ∧
      Function.Injective γ ∧ (∀ i, T.Adj (γ i) (γ (i + 1))) ∧
      (∀ a i, a • γ i = γ (i + L * (χ a).toAdd)) ∧ ∀ (a : G) (v : V), a • v = v → χ a = 1 := by
  classical
  obtain ⟨g, hg⟩ := hfree
  obtain ⟨γ, d, hd, hγ, hstep, hshift⟩ := exists_translated_line hT hadj hinv hg
  have hpow : ∀ (k i : ℤ), g ^ k • γ i = γ (i + k * d) := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro i
      rw [zpow_add_one, mul_smul, hshift, ih]
      exact congrArg γ (by ring)
    | pred n ih =>
      intro i
      refine MulAction.injective g ?_
      change g • _ = g • _
      rw [hshift, smul_smul, ← zpow_one_add, show (1 : ℤ) + (-n - 1) = -n by ring, ih]
      exact congrArg γ (by ring)
  -- every element carries the line to itself, keeping the direction
  choose c hc using fun a : G =>
    exists_shift_of_commute hT hadj hγ hstep hd hshift hpow a (hcomm a)
  let φ : G →* Multiplicative ℤ :=
    { toFun := fun a => Multiplicative.ofAdd (c a)
      map_one' := congrArg Multiplicative.ofAdd (by
        have h := hc 1 0
        rw [one_smul] at h
        have := hγ h
        omega)
      map_mul' := fun a b => by
        rw [← ofAdd_add]
        refine congrArg Multiplicative.ofAdd ?_
        have h := hc (a * b) 0
        rw [mul_smul, hc, hc] at h
        have := hγ h
        omega }
  have hg1 : φ g ≠ 1 := fun h => by
    have h1 := hγ ((hc g 0).symm.trans (hshift 0))
    have h2 : c g = 0 := congrArg Multiplicative.toAdd h
    omega
  obtain ⟨L, χ, hL, hsurj, hχ⟩ := exists_surjective_step φ ⟨g, hg1⟩
  refine ⟨γ, L, χ, hL, hsurj, hγ, hstep, fun a i => ?_, fun a v hv => ?_⟩
  · rw [hχ]
    exact hc a i
  · have h := hχ a
    rw [show (φ a).toAdd = c a from rfl,
      shift_eq_zero_of_fixed hT hadj hγ hstep (hc a) hv, mul_eq_zero] at h
    exact Multiplicative.toAdd.injective (h.resolve_left (by omega))

end NormalSurfaces.TorusUniqueness
