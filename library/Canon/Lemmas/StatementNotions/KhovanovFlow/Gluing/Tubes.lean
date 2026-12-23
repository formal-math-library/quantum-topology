/-
The tubes of a continuous family of framed flow categories fill neighbourhoods.
-/
import Canon.Lemmas.StatementNotions.FlowRealization.Glues
import Canon.Lemmas.StatementNotions.KhovanovFlow.Embeddings.Frontier

/-!
# Tubes of a family

The tubes of every member of a continuous family of framed flow categories fill neighbourhoods of
their points.  By the frontier lemma these neighbourhoods can be chosen for all members near a given
one at once.

## Main results

* `StatementNotions.KhovanovFlow.eventually_exists_tube_eq`: the tubes of the members of a family near
  a given one fill one and the same neighbourhood.
-/

universe w v u

open CategoryTheory Set Topology Filter

namespace StatementNotions.KhovanovFlow

variable {N : ℕ} {d : Fin N → ℕ}

/-- The part of the space between two levels, as a linear subspace. -/
def betweenSpace (d : Fin N → ℕ) (m n : ℕ) : Submodule ℝ (FlowSpace d) where
  carrier := {v | v.IsBetween m n}
  add_mem' := FlowSpace.IsBetween.add
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' c v h := ⟨fun i hi => by simp [h.1 i hi], fun k hk => by simp [h.2 k hk]⟩

/-- The quadrant of the points between two levels whose coordinates `rᵢ` are positive. -/
def quadrant (d : Fin N → ℕ) (m n : ℕ) : Set (betweenSpace d m n) :=
  {v | ∀ i : Fin N, m < i → i < n → 0 < v.1 (.inl i)}

/-- The quadrant is open. -/
theorem isOpen_quadrant (m n : ℕ) : IsOpen (quadrant d m n) := by
  simp only [quadrant, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)

/-- The quadrant is convex. -/
theorem convex_quadrant (m n : ℕ) : Convex ℝ (quadrant d m n) := by
  intro v hv w hw a b ha hb hab i hi hi'
  change 0 < a * v.1 (.inl i) + b * w.1 (.inl i)
  have h1 := hv i hi hi'
  have h2 := hw i hi hi'
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    rw [hab]
    linarith
  · linarith [mul_pos ha h1, mul_nonneg hb h2.le]

/-- The points whose coordinates `rᵢ` are not negative lie in the closure of the quadrant. -/
theorem mem_closure_quadrant {m n : ℕ} {v : betweenSpace d m n}
    (hv : ∀ i : Fin N, 0 ≤ v.1 (.inl i)) : v ∈ closure (quadrant d m n) := by
  let e : betweenSpace d m n := ⟨WithLp.toLp 2 (Sum.elim
    (fun i => if m < i ∧ i < n then 1 else 0) fun _ => 0), fun i hi => if_neg hi, fun _ _ => rfl⟩
  have h1 : Tendsto (fun δ : ℝ => v + δ • e) (𝓝[>] 0) (𝓝 (v + (0 : ℝ) • e)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [zero_smul, add_zero] at h1
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ i hi hi'
  change 0 < v.1 (.inl i) + δ * (if m < i ∧ i < n then 1 else 0)
  rw [if_pos ⟨hi, hi'⟩, mul_one]
  exact add_pos_of_nonneg_of_pos (hv i) hδ

variable {Λ : Type w} [TopologicalSpace Λ] {C : Type u} [Category.{v} C]
  [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ} {J : Λ → FlowFraming C g d}
  {T : ∀ t, (J t).Thickening}

variable (T) in
/-- A family of framings and sizes of cells is continuous if all its data are continuous in the
parameter and the morphism. -/
structure IsContinuousFamily : Prop where
  immersion : ∀ x y : C, Continuous fun p : Λ × (x ⟶ y) => (J p.1).immersion p.2
  frame : ∀ (x y : C) (k : Σ i : Fin N, Fin (d i)),
    Continuous fun p : Λ × (x ⟶ y) => (J p.1).frame p.2 k
  radius : Continuous fun t => (T t).radius
  bound : Continuous fun t => (T t).bound

/-- The tubes of a continuous family depend continuously on the parameter, the morphism and the
coefficients. -/
theorem IsContinuousFamily.continuous_tube (hT : IsContinuousFamily T) (x y : C) :
    Continuous fun p : (Λ × (x ⟶ y)) × ((Σ i : Fin N, Fin (d i)) → ℝ) =>
      (J p.1.1).tube p.1.2 p.2 := by
  refine ((hT.immersion x y).comp continuous_fst).add (continuous_finsetSum _ fun k _ => ?_)
  exact ((continuous_apply k).comp continuous_snd).smul ((hT.frame x y k).comp continuous_fst)

/-- The bound `1` for the coordinates between two levels, and `0` for the others. -/
def unitBound (d : Fin N → ℕ) (m n : ℕ) (k : Σ i : Fin N, Fin (d i)) : ℝ :=
  if m ≤ k.1 ∧ k.1 < n then 1 else 0

variable (T) in
/-- The tube of the morphisms from `x` to `y` of a member of a family, with coefficients between
`-1` and `1`. -/
noncomputable def unitTube (x y : C) (t : Λ)
    (p : (x ⟶ y) × Icc (-unitBound d (g y) (g x)) (unitBound d (g y) (g x))) :
    betweenSpace d (g y) (g x) :=
  ⟨(J t).tube p.1 ((T t).radius • p.2.1), (J t).isBetween_tube _ _⟩

/-- The tubes of a continuous family with coefficients between `-1` and `1` are continuous. -/
theorem IsContinuousFamily.continuous_unitTube (hT : IsContinuousFamily T) (x y : C) :
    Continuous (Function.uncurry (unitTube T x y)) := by
  have h : Continuous fun p : Λ × (x ⟶ y) ×
      Icc (-unitBound d (g y) (g x)) (unitBound d (g y) (g x)) =>
        ((p.1, p.2.1), (T p.1).radius • p.2.2.1) :=
    (continuous_fst.prodMk continuous_snd.fst).prodMk
      ((hT.radius.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd.snd))
  exact ((hT.continuous_tube x y).comp h).subtype_mk _

omit [TopologicalSpace Λ] in
/-- The absolute values of coefficients between `-1` and `1`. -/
theorem abs_radius_smul_le {m n : ℕ} (t : Λ) (q : Icc (-unitBound d m n) (unitBound d m n))
    (k : Σ i : Fin N, Fin (d i)) : |((T t).radius • q.1) k| ≤ (T t).radius := by
  have h : |q.1 k| ≤ 1 := (abs_le.2 ⟨q.2.1 k, q.2.2 k⟩).trans (by
    rw [unitBound]
    split_ifs
    exacts [le_rfl, zero_le_one])
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (T t).radius_pos]
  exact mul_le_of_le_one_right (T t).radius_pos.le h

/-- The coefficients for the coordinates that are not between the two levels are zero. -/
theorem coefficient_eq_zero {m n : ℕ} (q : Icc (-unitBound d m n) (unitBound d m n))
    {k : Σ i : Fin N, Fin (d i)} (hk : ¬ (m ≤ k.1 ∧ k.1 < n)) : q.1 k = 0 := by
  have h1 := q.2.1 k
  have h2 := q.2.2 k
  rw [Pi.neg_apply, unitBound, if_neg hk, neg_zero] at h1
  rw [unitBound, if_neg hk] at h2
  exact le_antisymm h2 h1

omit [TopologicalSpace Λ] in
/-- The tubes with coefficients between `-1` and `1` are injective. -/
theorem unitTube_injective {x y : C} (hxy : g y < g x) (t : Λ) :
    Function.Injective (unitTube T x y t) := by
  rintro ⟨f, q⟩ ⟨f', q'⟩ h
  obtain ⟨h1, h2⟩ := (T t).tube_injective f f' _ _ rfl rfl hxy (abs_radius_smul_le t q)
    (abs_radius_smul_le t q') (congrArg Subtype.val h)
  cases h1
  refine congrArg (Prod.mk f) (Subtype.ext (funext fun k => ?_))
  by_cases hk : g y ≤ k.1 ∧ k.1 < g x
  · exact mul_left_cancel₀ (T t).radius_pos.ne' (h2 k hk.1 hk.2)
  · exact (coefficient_eq_zero q hk).trans (coefficient_eq_zero q' hk).symm

omit [TopologicalSpace Λ] in
/-- The coefficients of a tube can be changed to coefficients between `-1` and `1`. -/
theorem exists_unitTube_eq {x y : C} (t : Λ) (f : x ⟶ y) {s : (Σ i : Fin N, Fin (d i)) → ℝ}
    (hs : ∀ k : Σ i : Fin N, Fin (d i), g y ≤ k.1 → k.1 < g x → |s k| ≤ (T t).radius) :
    ∃ q, (unitTube T x y t (f, q)).1 = (J t).tube f s ∧
      ∀ k : Σ i : Fin N, Fin (d i), g y ≤ k.1 → k.1 < g x → (T t).radius * q.1 k = s k := by
  have hp := (T t).radius_pos
  refine ⟨⟨fun k => if g y ≤ k.1 ∧ k.1 < g x then s k / (T t).radius else 0, fun k => ?_,
    fun k => ?_⟩, ?_, fun k hk hk' => ?_⟩
  · rw [Pi.neg_apply, unitBound]
    beta_reduce
    split_ifs with hk
    · rw [le_div_iff₀ hp]
      linarith [(abs_le.1 (hs k hk.1 hk.2)).1]
    · rw [neg_zero]
  · rw [unitBound]
    beta_reduce
    split_ifs with hk
    · exact (div_le_one hp).2 (abs_le.1 (hs k hk.1 hk.2)).2
    · exact le_rfl
  · refine (J t).tube_congr f fun k hk hk' => ?_
    change (T t).radius * (if g y ≤ k.1 ∧ k.1 < g x then s k / (T t).radius else 0) = s k
    rw [if_pos ⟨hk, hk'⟩, mul_div_cancel₀ _ hp.ne']
  · change (T t).radius * (if g y ≤ k.1 ∧ k.1 < g x then s k / (T t).radius else 0) = s k
    rw [if_pos ⟨hk, hk'⟩, mul_div_cancel₀ _ hp.ne']

omit [TopologicalSpace Λ] in
/-- The tubes of one member of a family, with coefficients between `-1` and `1`, fill a
neighbourhood of their points in the quadrant. -/
theorem eventually_mem_range_unitTube {x y : C} (hxy : g y < g x) (t : Λ)
    {p : (x ⟶ y) × Icc (-unitBound d (g y) (g x)) (unitBound d (g y) (g x))}
    (hp : ∀ k : Σ i : Fin N, Fin (d i), g y ≤ k.1 → k.1 < g x → |p.2.1 k| ≠ 1) :
    ∀ᶠ v in 𝓝 (unitTube T x y t p), (∀ i : Fin N, 0 ≤ v.1 (.inl i)) →
      v ∈ range (unitTube T x y t) := by
  have h1 : ∀ k, |((T t).radius • p.2.1) k| < (T t).radius := by
    intro k
    refine lt_of_le_of_ne (abs_radius_smul_le t p.2 k) fun h => ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (T t).radius_pos,
      mul_eq_left₀ (T t).radius_pos.ne'] at h
    by_cases hk : g y ≤ k.1 ∧ k.1 < g x
    · exact hp k hk.1 hk.2 h
    · rw [coefficient_eq_zero p.2 hk, abs_zero] at h
      exact zero_ne_one h
  have h2 := (T t).tube_surjective p.1 _ hxy h1
  filter_upwards [continuous_subtype_val.continuousAt.eventually h2] with v hv hr
  obtain ⟨f, s, hs, h3⟩ := hv v.2 hr
  obtain ⟨q, hq, -⟩ := exists_unitTube_eq t f fun k _ _ => hs k
  exact ⟨(f, q), Subtype.ext (hq.trans h3)⟩

/-- **The tubes of a continuous family fill common neighbourhoods.** -/
theorem IsContinuousFamily.exists_nhds_eventually_exists_tube_eq (hT : IsContinuousFamily T)
    {x y : C} [CompactSpace (x ⟶ y)] (hxy : g y < g x) (t : Λ) (f : x ⟶ y)
    {s : (Σ i : Fin N, Fin (d i)) → ℝ}
    (hs : ∀ k : Σ i : Fin N, Fin (d i), g y ≤ k.1 → k.1 < g x → |s k| < (T t).radius) :
    ∃ W ∈ 𝓝 ((J t).tube f s), ∀ᶠ t' in 𝓝 t, ∀ v ∈ W, v.IsBetween (g y) (g x) →
      (∀ i : Fin N, 0 ≤ v (.inl i)) → ∃ (f' : x ⟶ y) (s' : (Σ i : Fin N, Fin (d i)) → ℝ),
        (∀ k, |s' k| ≤ (T t').radius) ∧ (J t').tube f' s' = v := by
  -- the set of the coefficients of absolute value one
  set A : Set ((x ⟶ y) × Icc (-unitBound d (g y) (g x)) (unitBound d (g y) (g x))) :=
    {p | ∃ k : Σ i : Fin N, Fin (d i), (g y ≤ k.1 ∧ k.1 < g x) ∧ |p.2.1 k| = 1} with hA
  have hAc : IsClosed A := by
    have e : A = ⋃ k : Σ i : Fin N, Fin (d i), ⋃ (_ : g y ≤ k.1 ∧ k.1 < g x),
        {p | |p.2.1 k| = 1} := by
      ext p
      simp [hA]
    rw [e]
    exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
      isClosed_eq ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)).abs
        continuous_const
  obtain ⟨q, hq, hqs⟩ := exists_unitTube_eq (T := T) t f fun k hk hk' => (hs k hk hk').le
  have hqA : (f, q) ∉ A := by
    rintro ⟨k, hk, h1⟩
    have h2 := hs k hk.1 hk.2
    rw [← hqs k hk.1 hk.2, abs_mul, abs_of_pos (T t).radius_pos, h1, mul_one] at h2
    exact lt_irrefl _ h2
  have hopen : ∀ (t' : Λ), ∀ p ∉ A, ∀ᶠ v in 𝓝 (unitTube T x y t' p),
      (∀ i : Fin N, 0 ≤ v.1 (.inl i)) → v ∈ range (unitTube T x y t') := fun t' p hp =>
    eventually_mem_range_unitTube hxy t' fun k hk hk' h1 => hp ⟨k, ⟨hk, hk'⟩, h1⟩
  have hclos : (f, q) ∈ closure (unitTube T x y t ⁻¹' quadrant d (g y) (g x)) := by
    refine mem_closure_iff.2 fun U hU hqU => ?_
    have hcont : Continuous (unitTube T x y t) :=
      (hT.continuous_unitTube x y).comp (Continuous.prodMk_right t)
    have h1 : unitTube T x y t (f, q) ∉ unitTube T x y t '' Uᶜ := by
      rintro ⟨p, hp, h1⟩
      exact hp (unitTube_injective hxy t h1 ▸ hqU)
    have h2 := mem_closure_iff_frequently.1 (mem_closure_quadrant (v := unitTube T x y t (f, q))
      fun i => ((T t).tube_nonneg f _ hxy (abs_radius_smul_le t q) i).1)
    obtain ⟨v, hv, h3, h4⟩ := (h2.and_eventually ((hopen t _ hqA).and
      ((hU.isClosed_compl.isCompact.image hcont).isClosed.isOpen_compl.mem_nhds h1))).exists
    obtain ⟨p, rfl⟩ := h3 fun i => by
      by_cases hi : g y < i ∧ i < g x
      · exact (hv i hi.1 hi.2).le
      · exact (v.2.1 i hi).ge
    exact ⟨p, by_contra fun hp => h4 ⟨p, hp, rfl⟩, hv⟩
  obtain ⟨W, hW, h1⟩ := exists_nhds_eventually_subset_range (hT.continuous_unitTube x y)
    (isOpen_quadrant _ _) (convex_quadrant _ _) hAc (l := t) (.of_forall fun t' p hp hpO => by
      filter_upwards [hopen t' p hp, (isOpen_quadrant _ _).mem_nhds hpO] with v hv hvO
      refine hv fun i => ?_
      by_cases hi : g y < i ∧ i < g x
      · exact (hvO i hi.1 hi.2).le
      · exact (v.2.1 i hi).ge) hclos (by
      rintro ⟨p, hp, h1⟩
      exact hqA (unitTube_injective hxy t h1 ▸ hp))
  obtain ⟨W', hW', h2⟩ := mem_nhds_induced _ _ _ |>.1 hW
  refine ⟨W', hq ▸ hW', ?_⟩
  filter_upwards [h1] with t' h3 v hv hv1 hv2
  obtain ⟨p, hp⟩ := h3 ⟨h2 (a := ⟨v, hv1⟩) hv, mem_closure_quadrant hv2⟩
  exact ⟨p.1, _, abs_radius_smul_le t' p.2, congrArg Subtype.val hp⟩

end StatementNotions.KhovanovFlow
