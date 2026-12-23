/-
The homology of the plus complex of a Heegaard diagram that belongs to complexes of all levels.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LogFamilies
import Canon.Lemmas.MonopoleFloer.Levels.MatrixHomology
import Canon.Lemmas.MonopoleFloer.Levels.PlusComplex
import Canon.Lemmas.MonopoleFloer.Levels.PolynomialHomology
import Canon.Lemmas.MonopoleFloer.Levels.Twist
import Canon.Lemmas.MonopoleFloer.Levels.Windows

/-!
# The homology of the plus complex

For a sequence of data some complexes of large perturbations contain parts of the plus complex of a
Heegaard diagram, up to levels that tend to infinity.  The distance of these complexes from one
complex grows more slowly.  Then the plus complex has the homology of this complex, with its action.

## Main results

* `MonopoleFloer.LevelComplex.nonempty_levelHomology_equiv`
-/

open Filter Finsupp HeegaardFloer Topology
open scoped Polynomial

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {G : Type} {A : G → ℝ} {c : G → G → ℤ → R}

/-- The action lowers degrees by two. -/
theorem IsPlusPart.degree_eq_add [Nontrivial R] {d : G × ℕ → ZMod N} {S : Set ℤ} {a η : ℝ}
    {K : LevelComplex N R} {w : G × ℕ → K.Generator} {ε : G × ℕ → Rˣ}
    (h : IsPlusPart A c d S a η K w ε) {x : G} {i : ℕ} (hx : A x + i ≤ a) :
    d (x, i) = d (x, 0) + 2 * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast at hx ⊢
    have hx' : A x + i ≤ a := by linarith
    have h1 : K.degree (w (x, i)) = K.degree (w (x, i + 1)) - 2 := by
      refine K.action_mem _ (mem_support_iff.2 ?_)
      rw [h.action_succ hx, single_eq_same]
      exact (ε _ * ε _).ne_zero
    rw [h.degree_eq hx', h.degree_eq (m := (x, i + 1)) (by push_cast; exact hx), ih hx'] at h1
    linear_combination -h1

/-- **The homology** with its action does not depend on the signs of the degrees. -/
theorem nonempty_polynomialHomology_twist_equiv [Fact (∀ u : Rˣ, u * u = 1)] (K : LevelComplex N R)
    {s : ZMod N → Rˣ} (hs : Function.Periodic s 2) :
    Nonempty (polynomialHomology (K.twist hs).action (K.twist hs).differential ≃ₗ[R[X]]
      polynomialHomology K.action K.differential) := by
  have h1 : stableCycles K.action (K.differential ∘ₗ K.signMap s) =
      stableCycles K.action K.differential := by
    ext v
    refine forall_congr' fun P => ?_
    rw [← LinearMap.mem_ker, K.ker_differential_comp_signMap, LinearMap.mem_ker]
  have h2 : polynomialHomology K.action (K.differential ∘ₗ K.signMap s) =
      polynomialHomology K.action K.differential := by
    rw [polynomialHomology, polynomialHomology, h1, K.range_differential_comp_signMap]
  change Nonempty (polynomialHomology K.action (K.differential ∘ₗ K.signMap s) ≃ₗ[R[X]] _)
  rw [h2]
  exact ⟨.refl _ _⟩

/-- The degrees of the pairs are those of their generators and twice their numbers. -/
theorem IsPlusPart.degree_add [Nontrivial R] {d : G × ℕ → ZMod N} {S : Set ℤ} {a η : ℝ}
    {K : LevelComplex N R} {w : G × ℕ → K.Generator} {ε : G × ℕ → Rˣ}
    (hn : ∀ p m : G × ℕ, c p.1 m.1 (p.2 - m.2) ≠ 0 → A m.1 + m.2 < A p.1 + p.2)
    (h : IsPlusPart A c d S a η K w ε) :
    IsPlusPart A c (fun p => d (p.1, 0) + 2 * (p.2 : ZMod N)) S a η K w ε :=
  ⟨h.restrict hn le_rfl fun _ hp => h.degree_eq_add hp, h.action_zero, h.action_succ⟩

variable [Fact (∀ u : Rˣ, u * u = 1)]

/-- The signs of the degrees as a part of the matrix. -/
private theorem IsCounterpart.of_twist {G : Type*} {A : G → ℝ} {n : G → G → R} {d : G → ZMod N}
    {S : Set ℤ} {a η : ℝ} {K : LevelComplex N R} {w : G → K.Generator} {ε : G → Rˣ}
    {σ : ZMod N → Rˣ} {hσ : Function.Periodic σ 2}
    (h : IsCounterpart A n d S a η (K.twist hσ) w ε) :
    IsCounterpart A (fun p m => σ (d p) * n p m) d S a η K w ε where
  injOn := h.injOn
  degree_eq := h.degree_eq
  abs_level_sub_le := h.abs_level_sub_le
  exists_eq := h.exists_eq
  differential_apply {p m} hp hm := by
    have h1 := (twist_differential_single hσ (w p) (w m)).symm.trans (h.differential_apply hp hm)
    rw [show K.degree (w p) = d p from h.degree_eq hp] at h1
    linear_combination (σ (d p) : R) * h1 -
      K.differential (single (w p) 1) (w m) * sign_mul_self (σ (d p))
  differential_eq_zero {p} hp x hx := (Units.mul_right_eq_zero _).1
    ((twist_differential_single hσ (w p) x).symm.trans (h.differential_eq_zero hp hx))

omit [Fact (∀ u : Rˣ, u * u = 1)] in
/-- There are finitely many signs of the degrees. -/
theorem finite_periodic [Finite Rˣ] :
    Finite {σ : ZMod N → Rˣ // Function.Periodic σ 2} := by
  refine Finite.of_injective (fun σ => (σ.1 0, σ.1 1)) fun σ τ h => Subtype.ext (funext fun k => ?_)
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
  have h1 {σ : ZMod N → Rˣ} (hσ : Function.Periodic σ 2) : σ k = σ ((k % 2 : ℤ) : ZMod N) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
    push_cast
    rw [mul_comm]
    exact hσ.int_mul _ _
  rw [h1 σ.2, h1 τ.2]
  obtain h2 | h2 := Int.emod_two_eq_zero_or_one k
  · simpa [h2] using congrArg Prod.fst h
  · simpa [h2] using congrArg Prod.snd h

variable {D : ℕ → ℝ → ℝ → Set (LevelComplex N R)} {a : ℕ → ℝ}

/-- **The degrees** of the generators are constant again and again. -/
theorem exists_frequently_eq [Nontrivial R] [Finite G] (hc : ∀ x y n, c x y n ≠ 0 → A y < A x + n)
    {σ : ℕ → ZMod N → Rˣ} (hσ : ∀ j, Function.Periodic (σ j) 2) {θ : ℕ → ℝ}
    (hD : ∀ j, ∃ t, |t| ≤ θ j ∧ AreLogClose (D j) (D (j + 1)) t (θ j))
    (hθ : Tendsto θ atTop (𝓝 0)) (ha : Tendsto a atTop atTop) {d : ℕ → G → ZMod N}
    (hd : ∀ j, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0, ∃ K ∈ D j r δ, ∃ w ε,
      IsPlusCounterpart A c (fun p => d j p.1 + 2 * (p.2 : ZMod N)) S (a j) η
        (K.twist (hσ j)) w ε) :
    ∃ d₀, ∃ᶠ j in atTop, d j = d₀ := by
  have hn (p m : G × ℕ) (hpm : c p.1 m.1 (p.2 - m.2) ≠ 0) : A m.1 + m.2 < A p.1 + p.2 := by
    have h := hc _ _ _ hpm
    push_cast at h
    linarith
  let d' (j : ℕ) (p : G × ℕ) : ZMod N := d j p.1 + 2 * (p.2 : ZMod N)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : G × ℕ → ZMod N, ∀ b, ∃ᶠ j in atTop,
      ∀ p : G × ℕ, A p.1 + p.2 ≤ b → d' j p = d₀ p := by
    refine exists_forall_frequently_eq (finite_setOf_add_le A) fun b => ?_
    obtain ⟨ρ, hρ, hb⟩ := exists_gap (finite_setOf_add_le A) b
    have h₁ : ∀ᶠ j in atTop, (b + ρ + 2) * (Real.exp (2 * θ j) - 1) < ρ / 7 := by
      have h : Tendsto (fun j => (b + ρ + 2) * (Real.exp (2 * θ j) - 1)) atTop (𝓝 0) := by
        simpa using (((hθ.const_mul 2).rexp).sub_const 1).const_mul (b + ρ + 2)
      exact h.eventually_lt_const (by linarith)
    obtain ⟨j₀, h₀⟩ := (h₁.and (tendsto_atTop.1 ha (b + ρ))).exists_forall_of_atTop
    have h₂ (k : ZMod N) (j : ℕ) (hj : j₀ ≤ j) :
        {p : G × ℕ | A p.1 + p.2 = b ∧ d' j p = k}.ncard =
          {p : G × ℕ | A p.1 + p.2 = b ∧ d' j₀ p = k}.ncard := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        rw [← ih]
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
        have hS : ({k - 1, k, k + 1} : Set ℤ).Finite := Set.toFinite _
        obtain ⟨t, ht, h₃⟩ := hD j
        obtain ⟨r, ⟨δ, hδ, h₄⟩, h₅, h₆⟩ := ((h₃.eventually_isClose ht hS (by linarith)
          (h₀ j hj).1).and ((hd j _ hS (ρ / 7) (by linarith)).and
            (hd (j + 1) _ hS (ρ / 7) (by linarith)))).exists
        obtain ⟨K, hK, w, ε, h₇⟩ := h₅ δ hδ
        obtain ⟨K', hK', w', ε', h₈⟩ := h₆ δ hδ
        exact ((h₇.restrict hn (h₀ j hj).2 fun _ _ => rfl).of_twist.ncard_eq
          (finite_setOf_add_le A) (fun p m h => hn p m (right_ne_zero_of_mul h))
          (fun p m h => hn p m (right_ne_zero_of_mul h)) (by linarith) (by linarith) hb le_rfl
          le_rfl (by simp) (by simp) (by simp)
          (h₈.restrict hn (h₀ (j + 1) (by omega)).2 fun _ _ => rfl).of_twist (h₄ K hK K' hK')).symm
    exact ⟨j₀, fun j hj j' hj' k => (h₂ k j hj).trans (h₂ k j' hj').symm⟩
  obtain ⟨b, hb⟩ := (Set.finite_range A).bddAbove
  refine ⟨fun x => d₀ (x, 0), (hd₀ b).mono fun j hj => funext fun x => ?_⟩
  simpa [d'] using hj (x, 0) (by simpa using hb ⟨x, rfl⟩)

omit [Fact (∀ u : Rˣ, u * u = 1)] in
/-- **Complexes close to a given one** that contain large parts of another one: the levels of the
complexes `D j r δ` differ from those of `D₀ r δ`, which are close to `K₀`, by factors up to
`exp (θ j)`, and some of them give complexes with the property `P`, up to levels much larger. -/
theorem exists_forall_eventually_isClose {K₀ K₁ : LevelComplex N R} {S : Set ℤ} (hS : S.Finite)
    (hK₀ : ∃ V, ∀ k ∈ S, ∀ x, K₀.degree x = k → |K₀.level x k| ≤ V)
    {D₀ : ℝ → ℝ → Set (LevelComplex N R)} (hD₀ : ∀ᶠ r in atTop, ∀ δ > 0, (D₀ r δ).Nonempty)
    (hm₀ : ∀ r, Monotone (D₀ r)) (hclose : ∀ V, ∃ η ≥ 0, ∀ᶠ r in atTop, ∃ δ > 0, ∀ K ∈ D₀ r δ,
      IsClose S (V + 2 * η) η K₀ K) (hm : ∀ j r, Monotone (D j r)) {θ : ℕ → ℝ}
    (h₀ : ∀ j, ∃ t, |t| ≤ θ j ∧ θ j ≤ t + 1 ∧ AreLogClose D₀ (D j) t (θ j))
    (ha : Tendsto (fun j => a j / Real.exp (2 * θ j)) atTop atTop) {B : ℝ} (hB : 0 ≤ B)
    {P : ℝ → LevelComplex N R → Prop}
    (h : ∃ᶠ j in atTop, ∀ᶠ r in atTop, ∀ δ > 0, ∃ K ∈ D j r δ, ∃ K', P (a j - B) K' ∧
      ∀ b ζ, IsClose S b ζ K₀ K → IsClose S b (ζ + B) K₁ K') :
    ∃ (K : ℕ → LevelComplex N R) (b : ℕ → ℝ), (∀ i, P (b i) (K i)) ∧ ∀ V : ℝ, ∀ᶠ i in atTop,
      ∃ η ≥ 0, V + 2 * η ≤ b i ∧ IsClose S (V + 2 * η) η K₁ (K i) := by
  obtain ⟨V₀, hV₀⟩ := hK₀
  choose L hL using fun i : ℕ => exists_forall_isClose_of_areLogClose hS (V := max V₀ (i + 2 * B))
    (fun k hk x hx => (hV₀ k hk x hx).trans (le_max_left _ _)) hD₀ hm₀ hclose
  have h1 (i : ℕ) : ∃ K : LevelComplex N R, ∃ b : ℝ, P b K ∧ ∀ l ∈ Set.Iic i, ∃ η ≥ 0,
      l + 2 * η ≤ b ∧ IsClose S (l + 2 * η) η K₁ K := by
    obtain ⟨j, hj, hja⟩ := (h.and_eventually ((eventually_all_finite (Set.finite_Iic i)).2
      fun l _ => tendsto_atTop.1 ha (l + 3 * B + 2 * L l))).exists
    obtain ⟨t, ht, ht', hlog⟩ := h₀ j
    choose ζ hζ hζL hcl using fun l => hL l (D j) t (θ j) (hm j) ht ht' hlog
    obtain ⟨r, hr, h3⟩ := (hj.and
      ((eventually_all_finite (Set.finite_Iic i)).2 fun l _ => hcl l)).exists
    obtain ⟨δ, h4, hδ⟩ := (((eventually_all_finite (l := 𝓝[>] (0 : ℝ)) (Set.finite_Iic i)).2
      fun l hl => by
        obtain ⟨δ, hδ, h⟩ := h3 l hl
        exact mem_of_superset (Ioc_mem_nhdsGT hδ) fun δ' h' K hK => h K (hm j r h'.2 hK)).and
          self_mem_nhdsWithin).exists
    obtain ⟨K, hK, K', h5, h6⟩ := hr δ hδ
    refine ⟨K', _, h5, fun l hl => ⟨ζ l + B, add_nonneg (hζ l) hB, ?_,
      (h6 _ _ (h4 l hl K hK)).mono subset_rfl ?_ le_rfl⟩⟩
    · have h7 : 1 ≤ Real.exp (2 * θ j) := Real.one_le_exp (by linarith [abs_nonneg t])
      have h8 := (le_div_iff₀ (Real.exp_pos _)).1 (hja l hl)
      have h9 : 0 ≤ l + 3 * B := by positivity
      linarith [hζL l, le_mul_of_one_le_right h9 h7]
    · linarith [le_max_right V₀ (l + 2 * B)]
  choose K b h3 h4 using h1
  refine ⟨K, b, h3, fun V => (eventually_ge_atTop ⌈V⌉₊).mono fun i hi => ?_⟩
  obtain ⟨η, hη, h5, h6⟩ := h4 i _ hi
  have h7 := Nat.le_ceil V
  exact ⟨η, hη, by linarith, h6.mono subset_rfl (by linarith) le_rfl⟩

/-- **The homology of the plus complex.**  The complexes `D j r δ`, `r` large and `δ` small, contain
the part of the plus complex of action at most `a j`, up to signs `σ` of the degrees.  Their levels
differ from those of `D₀` by factors up to `exp (θ j)`, much smaller than `a j`, and from those of
the next ones by factors near one. -/
theorem nonempty_levelHomology_equiv [Nontrivial R] [Finite Rˣ] [Finite G]
    (hc0 : ∀ x y n, n < 0 → c x y n = 0) (hc : ∀ x y n, c x y n ≠ 0 → A y < A x + n)
    {K₀ : LevelComplex N R}
    (hK₀ : ∀ S : Set ℤ, S.Finite → ∃ V, ∀ k ∈ S, ∀ x, K₀.degree x = k → |K₀.level x k| ≤ V)
    {D₀ : ℝ → ℝ → Set (LevelComplex N R)}
    (hD₀ : ∀ᶠ r in atTop, ∀ δ > 0, (D₀ r δ).Nonempty) (hm₀ : ∀ r, Monotone (D₀ r))
    (hclose : ∀ S : Set ℤ, S.Finite → ∀ V, ∃ η ≥ 0, ∀ᶠ r in atTop, ∃ δ > 0, ∀ K ∈ D₀ r δ,
      IsClose S (V + 2 * η) η K₀ K) (hm : ∀ j r, Monotone (D j r)) {θ θ' : ℕ → ℝ}
    (h₀ : ∀ j, ∃ t, |t| ≤ θ j ∧ θ j ≤ t + 1 ∧ AreLogClose D₀ (D j) t (θ j))
    (h₁ : ∀ j, ∃ t, |t| ≤ θ' j ∧ AreLogClose (D j) (D (j + 1)) t (θ' j))
    (hθ' : Tendsto θ' atTop (𝓝 0))
    (ha : Tendsto (fun j => a j / Real.exp (2 * θ j)) atTop atTop)
    (h : ∀ j, ∃ (σ : ZMod N → Rˣ) (hσ : Function.Periodic σ 2) (d : G × ℕ → ZMod N),
      ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0, ∃ K ∈ D j r δ, ∃ w ε,
        IsPlusPart A c d S (a j) η (K.twist hσ) w ε) :
    Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[R[X]]
      polynomialHomology K₀.action K₀.differential) := by
  have ha' : Tendsto a atTop atTop := tendsto_atTop_mono' _ ((ha.eventually_ge_atTop 0).mono
    fun j hj => by
      obtain ⟨t, ht, -⟩ := h₀ j
      exact div_le_self (by simpa using (le_div_iff₀ (Real.exp_pos _)).1 hj)
        (Real.one_le_exp (by linarith [abs_nonneg t]))) ha
  have hn (p m : G × ℕ) (hpm : c p.1 m.1 (p.2 - m.2) ≠ 0) : A m.1 + m.2 < A p.1 + p.2 := by
    have h := hc _ _ _ hpm
    push_cast at h
    linarith
  choose σ' hσ' d' hd' using h
  replace hd' (j : ℕ) (S : Set ℤ) (hS : S.Finite) (η : ℝ) (hη : 0 < η) : ∀ᶠ r in atTop, ∀ δ > 0,
      ∃ K ∈ D j r δ, ∃ w ε, IsPlusPart A c (fun p => d' j (p.1, 0) + 2 * (p.2 : ZMod N)) S (a j) η
        (K.twist (hσ' j)) w ε :=
    (hd' j S hS η hη).mono fun r h δ hδ =>
      (h δ hδ).imp fun K hK => hK.imp_right fun ⟨w, ε, h⟩ => ⟨w, ε, h.degree_add hn⟩
  -- the same degrees and signs, again and again
  obtain ⟨σ, hσ, d, hd⟩ : ∃ (σ : ZMod N → Rˣ) (hσ : Function.Periodic σ 2) (d : G → ZMod N),
      ∃ᶠ j in atTop, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0, ∃ K ∈ D j r δ, ∃ w ε,
        IsPlusPart A c (fun p => d p.1 + 2 * (p.2 : ZMod N)) S (a j) η (K.twist hσ) w ε := by
    obtain ⟨d, hd⟩ := exists_frequently_eq (d := fun j x => d' j (x, 0)) hc hσ' h₁ hθ' ha'
      fun j S hS η hη => (hd' j S hS η hη).mono fun r h δ hδ => (h δ hδ).imp fun K hK =>
        hK.imp_right fun ⟨w, ε, h⟩ => ⟨w, ε, h.toIsCounterpart⟩
    have := finite_periodic (R := R) (N := N)
    by_contra h
    simp only [not_exists, not_frequently] at h
    have h2 := eventually_all.2 fun σ : {σ : ZMod N → Rˣ // Function.Periodic σ 2} => h σ.1 σ.2 d
    refine hd (h2.mono fun j hj hjd => hj ⟨σ' j, hσ' j⟩ fun S hS η hη => ?_)
    subst hjd
    exact hd' j S hS η hη
  obtain ⟨C, ⟨e⟩, hU, hC, ⟨M, hM⟩, hbdd, B, hB0, hB⟩ :=
    exists_plusComplex (d := d) hc0 hc fun b => by
      obtain ⟨j, hj, hjb⟩ := (hd.and_eventually (tendsto_atTop.1 ha' b)).exists
      obtain ⟨r, hr⟩ := (hj ∅ Set.finite_empty 1 one_pos).exists
      obtain ⟨K, -, w, ε, h⟩ := hr 1 one_pos
      exact ⟨a j, hjb, ∅, 1, _, w, ε, h.toIsCounterpart⟩
  -- complexes that contain large parts of `C` and are close to the given one
  have key (S : Set ℤ) (hS : S.Finite) : ∃ (K : ℕ → LevelComplex N R) (b : ℕ → ℝ),
      (∀ i, ∃ J, IsCorrespondence C (K i) S (b i) J) ∧ ∀ V : ℝ, ∀ᶠ i in atTop, ∃ η ≥ 0,
        V + 2 * η ≤ b i ∧ IsClose S (V + 2 * η) η (K₀.twist hσ) (K i) :=
    exists_forall_eventually_isClose (P := fun b K => ∃ J, IsCorrespondence C K S b J) hS (hK₀ S hS)
      hD₀ hm₀ (hclose S hS) hm h₀ ha hB0 <| hd.mono fun j hj =>
        (hj S hS 1 one_pos).mono fun r hr δ hδ => by
          obtain ⟨K, hK, w, ε, h⟩ := hr δ hδ
          obtain ⟨l, hl, J, -, hJ⟩ := hB S _ 1 _ w ε le_rfl h.toIsCounterpart
          exact ⟨K, hK, { K.twist hσ with level := l }, ⟨J, hJ h⟩,
            fun b ζ h => (h.twist hσ).of_abs_level_sub_le hB0 hl⟩
  have hV (S : Set ℤ) (hS : S.Finite) : ∃ V, ∀ k ∈ S,
      (K₀.twist hσ).chains k ≤ (K₀.twist hσ).chainsBelow k V :=
    (hK₀ S hS).imp fun V hV k hk => supported_mono fun x hx => ⟨hx, le_of_abs_le (hV k hk x hx)⟩
  obtain ⟨e'⟩ : Nonempty (polynomialHomology C.action C.differential ≃ₗ[R[X]]
      polynomialHomology (K₀.twist hσ).action (K₀.twist hσ).differential) := by
    obtain rfl | hN := eq_or_ne N 0
    · refine nonempty_polynomialHomology_equiv_of_windows (hM rfl).1 (hM rfl).2 fun n => ?_
      have hS : (Set.Icc (-n) n).Finite := Set.finite_Icc _ _
      obtain ⟨K, b, hJ, hK⟩ := key _ hS
      obtain ⟨V, hV⟩ := hV _ hS
      choose v hv using hbdd rfl
      obtain ⟨v', hv'⟩ := (hS.image v).bddAbove
      have hC' (k : ℤ) (hk : k ∈ Set.Icc (-n) n) : C.chains k ≤ C.chainsBelow k v' :=
        (hv k).trans (C.chainsBelow_mono k (hv' ⟨k, hk, rfl⟩))
      obtain ⟨i, η, hη, hb, hcl⟩ := (hK (max V (v' + 1) + 1)).exists
      obtain ⟨J, hJ⟩ := hJ i
      have h2 := le_max_right V (v' + 1)
      obtain ⟨T, hT⟩ := hJ.exists_isHomologyEquiv hη
        (hcl.mono subset_rfl (by linarith) le_rfl)
        (fun k hk => (hV k hk).trans (chainsBelow_mono _ k (le_max_left _ _))) hC
        (by linarith) h2
        (fun k hk _ _ x hx => ⟨0, zero_mem _, by simpa using hC' k hk hx.2⟩)
        fun k hk hk' hk'' x hx h => by
          obtain ⟨y, hy, rfl⟩ := exists_mem_chains_of_mem_range (C.chainsBelow_le _ _ hx) h
          exact ⟨y, C.chainsBelow_mono _ (by linarith) (hC' _ hk'' hy), rfl⟩
      exact ⟨v', T, hC', hT.mono (by linarith)⟩
    · have hS : (Set.Icc (-3 : ℤ) (N + 3)).Finite := Set.finite_Icc _ _
      have hS' (k : ℤ) : ∃ j ∈ Set.Icc (-3 : ℤ) (N + 3), (j : ZMod N) = k ∧
          j - 2 ∈ Set.Icc (-3 : ℤ) (N + 3) ∧ j - 1 ∈ Set.Icc (-3 : ℤ) (N + 3) ∧
          j + 1 ∈ Set.Icc (-3 : ℤ) (N + 3) := by
        have h2 := Int.emod_nonneg k (Int.natCast_ne_zero.2 hN)
        have h3 := Int.emod_lt_of_pos k (Int.natCast_pos.2 (Nat.pos_of_ne_zero hN))
        refine ⟨k % N, ?_, ZMod.intCast_mod k N, ?_⟩ <;> simp only [Set.mem_Icc] <;> omega
      obtain ⟨K, b, hJ, hK⟩ := key _ hS
      obtain ⟨a₁, h2⟩ := hU.exists_isHomologyEquiv hS' (hV _ hS) hK hC (.of_forall hJ)
      obtain ⟨T, hT⟩ := h2 a₁
      exact hT.nonempty_polynomialHomology_equiv le_rfl hS' hU.level_eq fun k b x hx => by
        simpa using hU.pow_action_mem_chainsBelow 1 hx
  exact ⟨e.trans (e'.trans (K₀.nonempty_polynomialHomology_twist_equiv hσ).some)⟩

end MonopoleFloer.LevelComplex
