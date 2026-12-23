/-
A separated family of upward arcs as the product of its arcs.
-/
import Canon.Lemmas.QuantumTrace.Classical.PeelHeights
import Canon.Lemmas.QuantumTrace.SLn.Classical.SeparatedArcs

/-!
# Separated arcs multiply

Suppose that two ends which follow each other on a wall may exchange their heights without changing
the class of separated upward arcs, as happens at `q = 1`.  Then an arc with no arc above it is a
left factor: its ends are raised past the others one at a time, and then the arc is lifted as a
whole.  So a multiplicative map to a commutative monoid takes the family to the product of the
values on its arcs.

## Main statements

* `Skein.RiseArcs.mk_riseWeb_eq_mul_of_exchange`: an arc with no arc above it is a left factor.
* `Skein.RiseArcs.map_mk_riseWeb_eq_prod`: the product over the arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RiseArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {m n : ℕ}

/-- The wall of an end. -/
def endWall (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    (γ : Fin m → ℝ → S) (p : Fin m × Bool) : Set S :=
  connectedComponentIn (I.boundary S) (γ p.1 (endTime p.2))

/-- The height of an end. -/
def endHeight (η : Fin m → ℝ → ℝ) (p : Fin m × Bool) : ℝ :=
  η p.1 (endTime p.2)

/-- The heights `η'` differ from `η` by an exchange of the heights of two ends which follow each
other on their wall. -/
def IsEndExchange (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    (γ : Fin m → ℝ → S) (η η' : Fin m → ℝ → ℝ) (a c : Fin m × Bool) : Prop :=
  endWall I γ a = endWall I γ c ∧ γ a.1 (endTime a.2) ≠ γ c.1 (endTime c.2) ∧
    endHeight η a < endHeight η c ∧
    (∀ d, endWall I γ d = endWall I γ a →
      ¬(endHeight η a < endHeight η d ∧ endHeight η d < endHeight η c)) ∧
    ∀ p q, endWall I γ p = endWall I γ q → (endHeight η p < endHeight η q ↔
      endHeight η' (Equiv.swap a c p) < endHeight η' (Equiv.swap a c q))

/-- The two notations for the time of an end agree. -/
theorem endParam_eq_endTime (b : Bool) : endParam b = endTime b := by
  cases b <;> rfl

variable [IsManifold I ∞ S]

variable {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {v : Rˣ}

variable (o R v n) in
/-- Consecutive ends of separated families of arcs with the property `P` may be exchanged. -/
def HasEndExchange [FiniteDimensional ℝ E] (P : (ℝ → S) → Prop) : Prop :=
  ∀ {m : ℕ} {γ : Fin m → ℝ → S} {η η' : Fin m → ℝ → ℝ} {above : Fin m → Fin m → Prop}
    (hγ : IsArcs I γ) (h : IsSeparated I γ η above) (h' : IsSeparated I γ η' above)
    (a c : Fin m × Bool), (∀ j, P (γ j)) → IsEndExchange I γ η η' a c →
    ∀ s : Fin m → Bool → Fin n,
      StatedSLnSkein.mk o R v (riseWeb hγ h s) = StatedSLnSkein.mk o R v (riseWeb hγ h' s)

variable {γ : Fin (m + 1) → ℝ → S} {η η' : Fin (m + 1) → ℝ → ℝ}
  {above : Fin (m + 1) → Fin (m + 1) → Prop}

/-- The ends of other arcs which lie above an end of the arc `j₀` on its wall. -/
def endsOver (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    {m : ℕ} (γ : Fin m → ℝ → S) (η : Fin m → ℝ → ℝ) (j₀ : Fin m) :
    Set (Bool × (Fin m × Bool)) :=
  {x | x.2.1 ≠ j₀ ∧ endWall I γ x.2 = endWall I γ (j₀, x.1) ∧
    endHeight η (j₀, x.1) < endHeight η x.2}

omit [IsManifold I ∞ S] in
/-- **One step of raising an arc.** -/
theorem exists_raise (h : IsSeparated I γ η above) (j₀ : Fin (m + 1))
    (htop : ∀ j, ¬above j j₀) (hne : (endsOver I γ η j₀).Nonempty) :
    ∃ η' : Fin (m + 1) → ℝ → ℝ, IsSeparated I γ η' above ∧ (∀ j, j ≠ j₀ → η' j = η j) ∧
      (∀ e e' : Bool, endWall I γ (j₀, e) = endWall I γ (j₀, e') →
        (endHeight η (j₀, e) < endHeight η (j₀, e') ↔
          endHeight η' (j₀, e) < endHeight η' (j₀, e'))) ∧
      (endsOver I γ η' j₀).ncard < (endsOver I γ η j₀).ncard ∧
      ∃ a c, IsEndExchange I γ η η' a c := by
  classical
  obtain ⟨⟨e, c₁⟩, hx₁, hmax⟩ := Set.exists_max_image (endsOver I γ η j₀)
    (fun x => endHeight η (j₀, x.1)) (Set.toFinite _) hne
  obtain ⟨⟨e', c⟩, ⟨hx₀, hx₀e⟩, hmin⟩ := Set.exists_min_image {x ∈ endsOver I γ η j₀ | x.1 = e}
    (fun x => endHeight η x.2) (Set.toFinite _) ⟨(e, c₁), hx₁, rfl⟩
  simp only at hx₀e
  subst hx₀e
  obtain ⟨hcj, hca, hlt⟩ := hx₀
  simp only at hcj hca hlt hmax hmin
  set a : Fin (m + 1) × Bool := (j₀, e') with ha
  have hcons : ∀ d, endWall I γ d = endWall I γ a →
      ¬(endHeight η a < endHeight η d ∧ endHeight η d < endHeight η c) := by
    rintro ⟨j, b⟩ hd ⟨h1, h2⟩
    by_cases hdj : j = j₀
    · subst hdj
      exact not_lt.2 (hmax (b, c) ⟨hcj, hca.trans hd.symm, h2⟩) h1
    · exact absurd h2 (not_lt.2 (hmin (e', (j, b)) ⟨⟨hdj, hd, h1⟩, rfl⟩))
  obtain ⟨ρ, hρ, hgap⟩ : ∃ ρ > 0, ∀ p q : Fin (m + 1) × Bool, p ≠ q →
      endWall I γ p = endWall I γ q → 2 * ρ < |endHeight η p - endHeight η q| := by
    let T := {x : (Fin (m + 1) × Bool) × (Fin (m + 1) × Bool) //
      x.1 ≠ x.2 ∧ endWall I γ x.1 = endWall I γ x.2}
    have : Nonempty T := ⟨⟨(a, c), fun e => hcj (congrArg Prod.fst e).symm, hca.symm⟩⟩
    obtain ⟨x, hx⟩ := Finite.exists_min fun x : T => |endHeight η x.1.1 - endHeight η x.1.2|
    have hx0 : 0 < |endHeight η x.1.1 - endHeight η x.1.2| :=
      abs_pos.2 (sub_ne_zero.2 (h.end_ne _ _ x.2.1 x.2.2))
    exact ⟨_, div_pos hx0 (by norm_num : (0 : ℝ) < 4), fun p q hpq e => by
      have := hx ⟨(p, q), hpq, e⟩
      dsimp only at this
      linarith⟩
  set δ : ℝ := endHeight η c + ρ - endHeight η a with hδ
  have hδ0 : 0 ≤ δ := by linarith
  set η' : Fin (m + 1) → ℝ → ℝ :=
    Function.update η j₀ fun t => η j₀ t + δ * endBump e' t with hη'def
  have hH'ne : ∀ p, p ≠ a → endHeight η' p = endHeight η p := by
    rintro ⟨j, b⟩ hp
    by_cases hpj : j = j₀
    · subst hpj
      obtain rfl : b = !e' := by
        revert hp
        rw [ha]
        cases b <;> cases e' <;> simp
      simp only [endHeight, hη'def, Function.update_self, ← endParam_eq_endTime,
        endBump_endParam_not, mul_zero, add_zero]
    · simp only [endHeight, hη'def, Function.update_of_ne hpj]
  have hH'a : endHeight η' a = endHeight η c + ρ := by
    simp only [endHeight, hη'def, ha, Function.update_self, ← endParam_eq_endTime,
      endBump_endParam, mul_one, hδ]
    ring
  obtain ⟨hord, hgap', hkeep⟩ :=
    order_of_raise (endWall I γ) hρ hca hlt hgap hcons hH'ne hH'a
  have hsep' : IsSeparated I γ η' above := by
    refine ⟨fun j => ?_, h.above_or_above, fun j j' hab t ht t' ht' => ?_, fun p q hpq e he => ?_⟩
    · exact contDiffOn_update_add h.contDiffOn j₀ (contDiff_const.mul (contDiff_endBump _)) j
    · have hj' : j' ≠ j₀ := fun e => htop j (e ▸ hab)
      have h1 := h.lt_of_above j j' hab t ht t' ht'
      simp only [hη'def, Function.update_of_ne hj']
      by_cases hj : j = j₀
      · subst hj
        rw [Function.update_self]
        linarith [mul_nonneg hδ0 (endBump_nonneg e' ht)]
      · rwa [Function.update_of_ne hj]
    · have := hgap' p q hpq e
      change endHeight η' p = endHeight η' q at he
      rw [he, sub_self, abs_zero] at this
      linarith
  refine ⟨η', hsep', fun j hj => Function.update_of_ne hj _ _, fun e₁ e₂ he => ?_, ?_,
    a, c, hca.symm, fun e => ?_, hlt, hcons, hord⟩
  · by_cases h12 : e₁ = e₂
    · subst h12
      simp
    · by_cases h1 : e₁ = e'
      · subst h1
        exact (hkeep (j₀, e₂) he.symm (fun e => h12 (congrArg Prod.snd e).symm)
          fun e => hcj (congrArg Prod.fst e).symm).1
      · obtain rfl : e₂ = e' := by
          revert h12 h1
          cases e₁ <;> cases e₂ <;> cases e' <;> simp
        exact (hkeep (j₀, e₁) he (fun e => h1 (congrArg Prod.snd e))
          fun e => hcj (congrArg Prod.fst e).symm).2
  · refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (Set.toFinite _)
    · rintro ⟨e₁, d⟩ ⟨hdj, hd, hdlt⟩
      refine ⟨hdj, hd, ?_⟩
      simp only at hdj hdlt ⊢
      rw [hH'ne d fun e => hdj (congrArg Prod.fst e)] at hdlt
      by_cases he1 : e₁ = e'
      · subst he1
        rw [hH'a] at hdlt
        linarith
      · rwa [hH'ne (j₀, e₁) fun e => he1 (congrArg Prod.snd e)] at hdlt
    · have h3 : endHeight η' a < endHeight η' c := (hsub ⟨hcj, hca, hlt⟩ : (e', c) ∈ _).2.2
      rw [hH'a, hH'ne c fun e => hcj (congrArg Prod.fst e)] at h3
      linarith
  · rcases h.above_or_above j₀ c.1 (Ne.symm hcj) _ (endTime_mem e') _ (endTime_mem c.2) e with
      hb | hb
    · exact absurd hlt (not_lt.2 (h.lt_of_above _ _ hb _ (endTime_mem e') _ (endTime_mem c.2)).le)
    · exact htop _ hb

omit [IsManifold I ∞ S] in
/-- Lifting an arc with no arc above it and no end above its ends keeps all relations. -/
theorem exists_lift (h : IsSeparated I γ η above) (j₀ : Fin (m + 1))
    (htop : ∀ j, ¬above j j₀) (hne : endsOver I γ η j₀ = ∅) :
    ∃ η' : Fin (m + 1) → ℝ → ℝ, IsSeparated I γ η' above ∧ (∀ j, j ≠ j₀ → η' j = η j) ∧
      (∀ p q, endWall I γ p = endWall I γ q →
        (endHeight η p < endHeight η q ↔ endHeight η' p < endHeight η' q)) ∧
      ∀ j, j ≠ j₀ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, η' j t' < η' j₀ t := by
  classical
  choose B hB using fun j => isCompact_Icc.exists_bound_of_continuousOn
    (h.contDiffOn j).continuousOn
  set C : ℝ := 2 * ∑ j, |B j| + 1 with hC
  have hM : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, |η j t| ≤ ∑ j, |B j| := fun j t ht =>
    ((hB j t ht).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have hC0 : 0 < C := by positivity
  have hbelow : ∀ (e : Bool) (d : Fin (m + 1) × Bool), d.1 ≠ j₀ →
      endWall I γ d = endWall I γ (j₀, e) → endHeight η d < endHeight η (j₀, e) := by
    intro e d hd hw
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_)
      (h.end_ne d (j₀, e) (fun e' => hd (congrArg Prod.fst e')) hw)
    exact (Set.eq_empty_iff_forall_notMem.1 hne) (e, d) ⟨hd, hw, hlt⟩
  set η' : Fin (m + 1) → ℝ → ℝ := Function.update η j₀ fun t => η j₀ t + C with hη'
  have hself : ∀ t, η' j₀ t = η j₀ t + C := fun t => by rw [hη', Function.update_self]
  have hother : ∀ j, j ≠ j₀ → η' j = η j := fun j hj => Function.update_of_ne hj _ _
  have hend : ∀ p, endHeight η' p = endHeight η p + if p.1 = j₀ then C else 0 := by
    rintro ⟨j, b⟩
    by_cases hj : j = j₀
    · subst hj
      simp [endHeight, hself]
    · simp [endHeight, hother j hj, hj]
  have hordp : ∀ p q, endWall I γ p = endWall I γ q →
      (endHeight η p < endHeight η q ↔ endHeight η' p < endHeight η' q) := by
    intro p q hw
    rw [hend, hend]
    by_cases hp : p.1 = j₀ <;> by_cases hq : q.1 = j₀ <;> simp only [hp, hq, if_true, if_false]
    · exact (add_lt_add_iff_right C).symm
    · have := hbelow p.2 q hq (hw.symm.trans (by rw [← hp]))
      rw [← hp] at this
      exact ⟨fun h1 => by linarith, fun h1 => by linarith⟩
    · have := hbelow q.2 p hp (hw.trans (by rw [← hq]))
      rw [← hq] at this
      exact ⟨fun h1 => by linarith, fun h1 => by linarith⟩
    · simp
  refine ⟨η', ⟨fun j => ?_, h.above_or_above, fun j j' hab t ht t' ht' => ?_,
    fun p q hpq hw he => ?_⟩, hother, hordp, fun j hj t ht t' ht' => ?_⟩
  · by_cases hj : j = j₀
    · subst hj
      exact ((h.contDiffOn j).add contDiffOn_const).congr fun t _ => hself t
    · rw [hother j hj]
      exact h.contDiffOn j
  · have h1 := h.lt_of_above j j' hab t ht t' ht'
    rw [hother j' fun e => htop j (e ▸ hab)]
    by_cases hj : j = j₀
    · subst hj
      rw [hself]
      linarith
    · rwa [hother j hj]
  · change endHeight η' p = endHeight η' q at he
    rcases lt_or_gt_of_ne (h.end_ne p q hpq hw) with hlt | hlt
    · exact ((hordp p q hw).1 hlt).ne he
    · exact ((hordp q p hw.symm).1 hlt).ne he.symm
  · rw [hother j hj, hself]
    linarith [abs_le.1 (hM j t' ht'), abs_le.1 (hM j₀ t ht)]

/-- Heights which agree off `j₀` and order the ends of `j₀` alike give the same two factors. -/
theorem isotopic_factors (hγ : IsArcs I γ) (h : IsSeparated I γ η above)
    (h' : IsSeparated I γ η' above) (s : Fin (m + 1) → Bool → Fin n) (j₀ : Fin (m + 1))
    (hrest : ∀ j, j ≠ j₀ → η' j = η j)
    (hown : ∀ e e' : Bool, endWall I γ (j₀, e) = endWall I γ (j₀, e') →
      (endHeight η (j₀, e) < endHeight η (j₀, e') ↔
        endHeight η' (j₀, e) < endHeight η' (j₀, e'))) :
    (riseWeb (hγ.comp fun _ : Fin 1 => j₀)
        (h'.comp (Function.injective_of_subsingleton _)) fun _ => s j₀).Isotopic
      (riseWeb (hγ.comp fun _ : Fin 1 => j₀)
        (h.comp (Function.injective_of_subsingleton _)) fun _ => s j₀) ∧
    (riseWeb (hγ.comp j₀.succAbove) (h'.comp Fin.succAbove_right_injective)
        fun i => s (j₀.succAbove i)).Isotopic
      (riseWeb (hγ.comp j₀.succAbove) (h.comp Fin.succAbove_right_injective)
        fun i => s (j₀.succAbove i)) := by
  refine ⟨isotopic_riseWeb (hγ.comp fun _ : Fin 1 => j₀)
      (h'.comp (Function.injective_of_subsingleton _))
      (h.comp (Function.injective_of_subsingleton _)) ?_ _,
    isotopic_riseWeb (hγ.comp j₀.succAbove) (h'.comp Fin.succAbove_right_injective)
      (h.comp Fin.succAbove_right_injective) (fun p q _ => ?_) _⟩
  · intro p q e
    exact (hown p.2 q.2 e).symm
  simp [hrest _ (Fin.succAbove_ne j₀ _)]

variable [FiniteDimensional ℝ E]

/-- Isotopic webs have one class in the skein. -/
theorem mk_eq_of_isotopic {W W' : FramedWeb I S n} (h : W.Isotopic W') :
    StatedSLnSkein.mk o R v W = StatedSLnSkein.mk o R v W' :=
  RingQuot.mkAlgHom_rel R (.inl ⟨W, W', h, rfl, rfl⟩)

/-- **An arc with no arc above it is a left factor** when ends may be exchanged. -/
theorem mk_riseWeb_eq_mul_of_exchange {P : (ℝ → S) → Prop} (hX : HasEndExchange n o R v P)
    (hP : ∀ j, P (γ j)) (hγ : IsArcs I γ) (h : IsSeparated I γ η above)
    (s : Fin (m + 1) → Bool → Fin n) (j₀ : Fin (m + 1)) (htop : ∀ j, ¬above j j₀) :
    StatedSLnSkein.mk o R v (riseWeb hγ h s) =
      StatedSLnSkein.mk o R v (riseWeb (hγ.comp fun _ : Fin 1 => j₀)
          (h.comp (Function.injective_of_subsingleton _)) fun _ => s j₀) *
        StatedSLnSkein.mk o R v (riseWeb (hγ.comp j₀.succAbove)
          (h.comp Fin.succAbove_right_injective) fun i => s (j₀.succAbove i)) := by
  obtain ⟨N, hN⟩ : ∃ N, (endsOver I γ η j₀).ncard ≤ N := ⟨_, le_rfl⟩
  induction N using Nat.strong_induction_on generalizing η with
  | _ N ih =>
    by_cases hne : (endsOver I γ η j₀).Nonempty
    · obtain ⟨η', h', hrest, hown, hcard, a, c, hex⟩ := exists_raise h j₀ htop hne
      obtain ⟨h1, h2⟩ := isotopic_factors hγ h h' s j₀ hrest hown
      rw [hX hγ h h' a c hP hex s, ih _ (lt_of_lt_of_le hcard hN) h' le_rfl,
        mk_eq_of_isotopic h1, mk_eq_of_isotopic h2]
    · obtain ⟨η', h', hrest, hordp, htop'⟩ :=
        exists_lift h j₀ htop (Set.not_nonempty_iff_eq_empty.1 hne)
      obtain ⟨h1, h2⟩ := isotopic_factors hγ h h' s j₀ hrest fun e e' hw => hordp _ _ hw
      rw [mk_eq_of_isotopic (isotopic_riseWeb hγ h h' hordp s),
        mk_riseWeb_eq_mul o R v hγ h' s j₀ htop', mk_eq_of_isotopic h1, mk_eq_of_isotopic h2]

/-- The class of no arcs is `1`. -/
theorem mk_riseWeb_zero {γ : Fin 0 → ℝ → S} {η : Fin 0 → ℝ → ℝ} {above : Fin 0 → Fin 0 → Prop}
    (hγ : IsArcs I γ) (h : IsSeparated I γ η above) (s : Fin 0 → Bool → Fin n) :
    StatedSLnSkein.mk o R v (riseWeb hγ h s) = 1 := by
  have e : riseWeb hγ h s = ∅ := by
    refine FramedWeb.ext ?_ ?_ (funext fun k => ?_) <;>
      refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
    · rcases hp with hp | hp <;> obtain ⟨i, -⟩ := mem_iUnion.1 hp <;> exact i.elim0
    · obtain ⟨-, x, -⟩ := hp
      exact x.1.elim0
    · obtain ⟨-, x, -⟩ := hp
      exact x.1.elim0
  rw [e, StatedSLnSkein.mk, RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩))), map_one]

/-- **Separated arcs multiply.**  A multiplicative map to a commutative monoid takes a separated
family to the product of its values on the arcs, each with its own heights and states. -/
theorem map_mk_riseWeb_eq_prod {P : (ℝ → S) → Prop} (hX : HasEndExchange n o R v P) {C : Type*}
    [CommMonoid C] (Φ : StatedSLnSkein n o R v →* C) {m : ℕ} {γ : Fin m → ℝ → S}
    {η : Fin m → ℝ → ℝ} {above : Fin m → Fin m → Prop} (hP : ∀ j, P (γ j)) (hγ : IsArcs I γ)
    (h : IsSeparated I γ η above) (s : Fin m → Bool → Fin n) :
    Φ (StatedSLnSkein.mk o R v (riseWeb hγ h s)) =
      ∏ j, Φ (StatedSLnSkein.mk o R v (riseWeb (hγ.comp fun _ : Fin 1 => j)
        (h.comp (Function.injective_of_subsingleton _)) fun _ => s j)) := by
  induction m with
  | zero => rw [mk_riseWeb_zero, map_one, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j => η j 0
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have htop : ∀ j, ¬above j j₀ := fun j hb =>
      absurd (hj₀ j) (not_le.2 (h.lt_of_above j j₀ hb 0 h0 0 h0))
    rw [mk_riseWeb_eq_mul_of_exchange hX hP hγ h s j₀ htop, map_mul,
      Fin.prod_univ_succAbove _ j₀]
    congr 1
    exact ih (fun j => hP _) _ _ _

end Skein.RiseArcs
