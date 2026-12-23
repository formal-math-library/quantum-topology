import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Antisymmetriser
import Canon.Lemmas.SatakeTheory.Existence.StepTuples

/-!
# Powers of the value of a monoidal functor over one label

Let a monoidal functor to the objects over one label have tuples of values over several steps.
Arrows from an object over some steps to one value have powers: successive convolutions.  If a
relation of arrows out of that object is kept by convolution and pairs, and an endomorphism of
`V ⊗ V` that exchanges the factors with a sign fixes the product of two of the arrows, then all
permutations fix the powers.  So an additive map with one value on the endomorphisms of a large
power that fix it is zero there.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Lemma 5.3.6.

## Main definitions

* `SatakeTheory.Powers.cutSteps`: some first steps convolved, and the next one.
* `SatakeTheory.Powers.IsPower`: the powers of arrows to one value.
* `SatakeTheory.Powers.IsPairCongruence`: relations of arrows kept by convolution and pairs.

## Main results

* `SatakeTheory.Powers.exists_isPower`: powers exist.
* `SatakeTheory.Powers.eq_zero_of_isPower`: no element is fixed by the permutations of a power.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad FDComod
open scoped TensorProduct
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

noncomputable section

namespace SatakeTheory.Powers

variable {N n : ℕ}

/-- The first `n + 1` steps convolved, and the next one alone. -/
def cutSteps (h : n < N) : steps.{w} (N + 1) ⟶ steps 2 :=
  regroup (convolveSteps N)
    (fun a => if a.val ≤ n then some 0 else if a.val = n + 1 then some 1 else none)
    (Fin.forall_fin_two.2 ⟨⟨0, by simp⟩, ⟨n + 1, by omega⟩, by simp⟩)
    fun _ _ _ _ _ => ⟨0, rfl, rfl⟩

/-- The inputs of the first step. -/
theorem output_cutSteps_zero (h : n < N) {a : Fin (N + 1)} :
    output (cutSteps.{w} h) a = some 0 ↔ a.val ≤ n := by
  change (if a.val ≤ n then some (0 : Fin 2) else if a.val = n + 1 then some 1 else none) = _ ↔ _
  split_ifs <;> simp_all

/-- The input of the second step. -/
theorem output_cutSteps_one (h : n < N) {a : Fin (N + 1)} :
    output (cutSteps.{w} h) a = some 1 ↔ a.val = n + 1 := by
  change (if a.val ≤ n then some (0 : Fin 2) else if a.val = n + 1 then some 1 else none) = _ ↔ _
  split_ifs <;> simp_all; omega

/-- One step is alone. -/
theorem cutSteps_zero (h : 0 < N) : cutSteps.{w} h ≫ firstSteps 1 = singleStep 0 :=
  firstSteps_one ▸ eq_singleStep fun a => output_comp_singleStep.trans
    ((output_cutSteps_zero h).trans (by rw [Nat.le_zero, Fin.ext_iff]; rfl))

/-- The second step is the next one. -/
theorem cutSteps_last (h : n < N) :
    cutSteps.{w} h ≫ lastSteps 1 = singleStep ⟨n + 1, Nat.succ_lt_succ h⟩ :=
  lastSteps_one ▸ eq_singleStep fun a => output_comp_singleStep.trans
    ((output_cutSteps_one h).trans (by rw [Fin.ext_iff]))

/-- More steps convolved are the convolution of fewer steps and the next one. -/
theorem cutSteps_succ (h : n + 1 < N) :
    cutSteps.{w} h ≫ firstSteps 1 = cutSteps (n.lt_succ_self.trans h) ≫ convolveSteps 1 := by
  have h' := n.lt_succ_self.trans h
  rw [firstSteps_one]
  refine stepsHom_ext_of_imp (fun a => Option.ext fun c => ?_) fun a a' ha => ?_
  · obtain rfl := Subsingleton.elim 0 c
    rw [output_comp_singleStep, output_comp, Option.bind_eq_some_iff, output_cutSteps_zero]
    refine ⟨fun ha => ?_, fun ⟨b, hb, _⟩ => ?_⟩
    · obtain ha | ha := Nat.le_succ_iff.1 ha
      exacts [⟨0, (output_cutSteps_zero h').2 ha, rfl⟩, ⟨1, (output_cutSteps_one h').2 ha, rfl⟩]
    · obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      exacts [((output_cutSteps_zero h').1 hb).trans n.le_succ, ((output_cutSteps_one h').1 hb).le]
  · obtain ⟨⟨b, hb, hb', hlt⟩, hn⟩ | ⟨_, _, -, -, hlt⟩ := precedes_comp.1 ha
    · have hb₀ : b = 0 := by
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hn
        obtain rfl := Subsingleton.elim 0 c
        exact Option.some_injective _ (hb.symm.trans (output_comp_singleStep.1 hc))
      subst hb₀
      have h₀ := (output_cutSteps_zero.{w} h).1 hb
      have h₁ := (output_cutSteps_zero.{w} h).1 hb'
      have hlt' : a < a' := (precedes_stepsMap.1 hlt).2
      have h₂ : a.val ≤ n := by omega
      obtain h₁ | h₁ := Nat.le_succ_iff.1 h₁
      · exact precedes_comp.2 (Or.inl ⟨⟨0, (output_cutSteps_zero.{w} h').2 h₂,
          (output_cutSteps_zero.{w} h').2 h₁, hlt⟩, by
            rw [output_comp, (output_cutSteps_zero h').2 h₂]
            exact Option.some_ne_none _⟩)
      · exact precedes_comp.2 (Or.inr ⟨0, 1, (output_cutSteps_zero h').2 h₂,
          (output_cutSteps_one h').2 h₁, precedes_stepsMap.2 ⟨rfl, by decide⟩⟩)
    · exact (not_precedes_selectSteps hlt).elim

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A] {V : FDComod k A}
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {F : OneLabelFunctor (FDComod k A) P} {Z : 𝒳}

/-- Convolution is associative after universal arrows to three steps. -/
theorem mul_assoc_of_fac (hP : HasStepTuples P) {U V W : FDComod k A} {R : FactorisationOperad.{w}}
    (τ : R ⟶ steps 3) {a : Z ⟶ F.pair U V} {b : Z ⟶ F.pair V W} {l : Z ⟶ F.pair (U ⊗ V) W}
    {r : Z ⟶ F.pair U (V ⊗ W)} (ha : P.IsHomLift (τ ≫ firstSteps 2) a)
    (hb : P.IsHomLift (τ ≫ lastSteps 2) b)
    (hl : P.IsHomLift (τ ≫ stepsMap joinFirst surjective_joinFirst) l)
    (hr : P.IsHomLift (τ ≫ stepsMap joinLast surjective_joinLast) r)
    (hab : a ≫ F.snd U V = b ≫ F.fst V W) (l₁ : l ≫ F.fst (U ⊗ V) W = a ≫ F.mul U V)
    (l₂ : l ≫ F.snd (U ⊗ V) W = b ≫ F.snd V W) (r₁ : r ≫ F.fst U (V ⊗ W) = a ≫ F.fst U V)
    (r₂ : r ≫ F.snd U (V ⊗ W) = b ≫ F.mul V W) :
    l ≫ F.mul (U ⊗ V) W ≫ F.toFunctor.map (α_ U V W).hom = r ≫ F.mul U (V ⊗ W) := by
  obtain ⟨Z', σ, hσ⟩ := hP.exists_lift τ (IsHomLift.domain_eq P (τ ≫ firstSteps 2) a)
  obtain ⟨a, ha', rfl⟩ := exists_fac hσ ha rfl
  obtain ⟨b, hb', rfl⟩ := exists_fac hσ hb rfl
  obtain ⟨l, hl', rfl⟩ := exists_fac hσ hl rfl
  obtain ⟨r, hr', rfl⟩ := exists_fac hσ hr rfl
  have h₁ := fun U V => (F.isStronglyCocartesian_fst U V).toIsHomLift
  have h₂ := fun U V => (F.isStronglyCocartesian_snd U V).toIsHomLift
  have h₃ := fun U V => (F.isStronglyCocartesian_mul U V).toIsHomLift
  have e : firstSteps.{w} 2 ≫ lastSteps 1 = lastSteps 2 ≫ firstSteps 1 := by
    rw [lastSteps_one, firstSteps_one, selectSteps_singleStep, selectSteps_singleStep]
    rfl
  simp only [Category.assoc] at hab l₁ l₂ r₁ r₂ ⊢
  rw [F.mul_assoc a b l r (eq_of_fac hσ (isHomLift_comp ha' (h₂ _ _) rfl)
      (isHomLift_comp hb' (h₁ _ _) e) hab)
    (eq_of_fac hσ (isHomLift_comp hl' (h₁ _ _) rfl) (isHomLift_comp ha' (h₃ _ _)
      joinFirst_firstSteps) l₁)
    (eq_of_fac hσ (isHomLift_comp hl' (h₂ _ _) rfl) (isHomLift_comp hb' (h₂ _ _)
      joinFirst_lastSteps) l₂)
    (eq_of_fac hσ (isHomLift_comp hr' (h₁ _ _) rfl) (isHomLift_comp ha' (h₁ _ _)
      joinLast_firstSteps) r₁)
    (eq_of_fac hσ (isHomLift_comp hr' (h₂ _ _) rfl) (isHomLift_comp hb' (h₃ _ _)
      joinLast_lastSteps) r₂)]

variable (a : Fin (N + 1) → (Z ⟶ F.toFunctor.obj V))

/-- **The powers of arrows to one value**: successive convolutions of the first ones. -/
inductive IsPower : ∀ n, (Z ⟶ F.toFunctor.obj (power V n)) → Prop
  | zero : IsPower 0 (a 0)
  | succ {n : ℕ} (h : n < N) {φ : Z ⟶ F.toFunctor.obj (power V n)}
      {w : Z ⟶ F.pair (power V n) V} (hw : P.IsHomLift (cutSteps h) w) (hφ : IsPower n φ)
      (h₁ : w ≫ F.fst _ _ = φ) (h₂ : w ≫ F.snd _ _ = a ⟨n + 1, Nat.succ_lt_succ h⟩) :
      IsPower (n + 1) (w ≫ F.mul _ _)

variable {a} (ha : ∀ i, P.IsHomLift (singleStep i) (a i))
include ha

/-- Powers lie over maps of steps. -/
theorem IsPower.exists_isHomLift {φ : Z ⟶ F.toFunctor.obj (power V n)} (hφ : IsPower a n φ) :
    ∃ f : steps (N + 1) ⟶ steps 1, P.IsHomLift f φ := by
  obtain _ | ⟨h, hw, -, -, -⟩ := hφ
  exacts [⟨_, ha 0⟩, ⟨_, isHomLift_comp hw (F.isStronglyCocartesian_mul _ _).toIsHomLift rfl⟩]

/-- Powers lie over convolutions. -/
theorem IsPower.isHomLift {φ : Z ⟶ F.toFunctor.obj (power V n)} (hφ : IsPower a n φ)
    (h : n < N) : P.IsHomLift (cutSteps h ≫ firstSteps 1) φ := by
  obtain _ | ⟨h', hw, -, -, -⟩ := hφ
  · rw [cutSteps_zero]
    exact ha 0
  · rw [cutSteps_succ]
    exact isHomLift_comp hw (F.isStronglyCocartesian_mul _ _).toIsHomLift rfl

/-- **Powers exist.** -/
theorem exists_isPower (hP : HasStepTuples P) (h : n ≤ N) : ∃ φ, IsPower a n φ := by
  induction n with
  | zero => exact ⟨_, .zero⟩
  | succ n ih =>
    obtain ⟨φ, hφ⟩ := ih (n.le_succ.trans h)
    have := F.isStronglyCocartesian_fst (power V n) V
    have := F.isStronglyCocartesian_snd (power V n) V
    have := hφ.isHomLift ha h
    have : P.IsHomLift (cutSteps h ≫ lastSteps 1) (a ⟨n + 1, Nat.succ_lt_succ h⟩) := by
      rw [cutSteps_last]
      exact ha _
    obtain ⟨w, ⟨hw, h₁, h₂⟩, -⟩ := hP.existsUnique_pair (F.fst (power V n) V) (F.snd (power V n) V)
      (cutSteps h) φ (a ⟨n + 1, Nat.succ_lt_succ h⟩)
    exact ⟨_, .succ h hw hφ h₁ h₂⟩

omit ha

/-- Powers are unique. -/
theorem IsPower.unique (hP : HasStepTuples P) {φ φ' : Z ⟶ F.toFunctor.obj (power V n)}
    (hφ : IsPower a n φ) (hφ' : IsPower a n φ') : φ = φ' := by
  induction hφ with
  | zero =>
    cases hφ'
    rfl
  | @succ n h φ w hw hφ h₁ h₂ ih =>
    obtain _ | ⟨h', hw', hφ', h₁', h₂'⟩ := hφ'
    have := fun U => F.isStronglyCocartesian_fst U V
    have := fun U => F.isStronglyCocartesian_snd U V
    rw [hP.pair_ext (F.fst _ _) (F.snd _ _) (cutSteps h) ((h₁.trans (ih hφ')).trans h₁'.symm)
      (h₂.trans h₂'.symm)]

/-- Pairs of maps of values. -/
theorem exists_pairMap (hP : HasStepTuples P) {U U' W W' : FDComod k A} (f : U ⟶ U')
    (g : W ⟶ W') : ∃ h : F.pair U W ⟶ F.pair U' W', P.IsHomLift (𝟙 (steps 2)) h ∧
      h ≫ F.fst U' W' = F.fst U W ≫ F.toFunctor.map f ∧
      h ≫ F.snd U' W' = F.snd U W ≫ F.toFunctor.map g ∧
      h ≫ F.mul U' W' = F.mul U W ≫ F.toFunctor.map (f ⊗ₘ g) := by
  have := F.isStronglyCocartesian_fst U' W'
  have := F.isStronglyCocartesian_snd U' W'
  have h₁ : P.IsHomLift (𝟙 (steps 2) ≫ firstSteps 1) (F.fst U W ≫ F.toFunctor.map f) :=
    isHomLift_comp (F.isStronglyCocartesian_fst U W).toIsHomLift (F.isHomLift_map f)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  have h₂ : P.IsHomLift (𝟙 (steps 2) ≫ lastSteps 1) (F.snd U W ≫ F.toFunctor.map g) :=
    isHomLift_comp (F.isStronglyCocartesian_snd U W).toIsHomLift (F.isHomLift_map g)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨h, ⟨hh, e₁, e₂⟩, -⟩ := hP.existsUnique_pair (F.fst U' W') (F.snd U' W') (𝟙 (steps 2))
    (F.fst U W ≫ F.toFunctor.map f) (F.snd U W ≫ F.toFunctor.map g)
  exact ⟨h, hh, e₁, e₂, F.mul_natural f g h e₁ e₂⟩

/-- A relation of arrows from an object over some steps that is kept by arrows over maps of steps
and by pairs. -/
structure IsPairCongruence (F : OneLabelFunctor (FDComod k A) P) (p : ℕ)
    (r : ∀ {B : 𝒳}, (Z ⟶ B) → (Z ⟶ B) → Prop) : Prop where
  refl {B : 𝒳} (φ : Z ⟶ B) : r φ φ
  trans {B : 𝒳} {φ φ' φ'' : Z ⟶ B} : r φ φ' → r φ' φ'' → r φ φ''
  comp {B C : 𝒳} {q q' : ℕ} {f : steps p ⟶ steps q} {g : steps q ⟶ steps q'} {φ φ' : Z ⟶ B}
    {ψ : B ⟶ C} : P.IsHomLift f φ → P.IsHomLift f φ' → P.IsHomLift g ψ → r φ φ' →
      r (φ ≫ ψ) (φ' ≫ ψ)
  pair {U W : FDComod k A} {f : steps p ⟶ steps 2} {φ φ' : Z ⟶ F.pair U W} :
    P.IsHomLift f φ → P.IsHomLift f φ' → r (φ ≫ F.fst U W) (φ' ≫ F.fst U W) →
      r (φ ≫ F.snd U W) (φ' ≫ F.snd U W) → r φ φ'

variable {r : ∀ {B : 𝒳}, (Z ⟶ B) → (Z ⟶ B) → Prop} (hr : IsPairCongruence F (N + 1) r)
include hr

/-- Products of arrows are fixed by tensor products of maps that fix their factors. -/
theorem fixes_tensorHom (hP : HasStepTuples P) {U W : FDComod k A} {f : U ⟶ U} {g : W ⟶ W}
    {θ : steps (N + 1) ⟶ steps 2} {w : Z ⟶ F.pair U W} (hw : P.IsHomLift θ w)
    (h₁ : r ((w ≫ F.fst U W) ≫ F.toFunctor.map f) (w ≫ F.fst U W))
    (h₂ : r ((w ≫ F.snd U W) ≫ F.toFunctor.map g) (w ≫ F.snd U W)) :
    r ((w ≫ F.mul U W) ≫ F.toFunctor.map (f ⊗ₘ g)) (w ≫ F.mul U W) := by
  obtain ⟨h, hh, e₁, e₂, e₃⟩ := exists_pairMap hP f g
  have hwh : P.IsHomLift θ (w ≫ h) := isHomLift_comp hw hh (Category.comp_id _).symm
  rw [Category.assoc, ← e₃, ← Category.assoc]
  refine hr.comp hwh hw (F.isStronglyCocartesian_mul U W).toIsHomLift (hr.pair hwh hw ?_ ?_)
  · rwa [Category.assoc, e₁, ← Category.assoc]
  · rwa [Category.assoc, e₂, ← Category.assoc]

/-- Endomorphisms that fix a power fix its product with the next arrow. -/
theorem fixes_whiskerRight (hP : HasStepTuples P) {f : power V n ⟶ power V n}
    (hf : ∀ φ, IsPower a n φ → r (φ ≫ F.toFunctor.map f) φ)
    {φ : Z ⟶ F.toFunctor.obj (power V (n + 1))} (hφ : IsPower a (n + 1) φ) :
    r (φ ≫ F.toFunctor.map (f ▷ V)) φ := by
  obtain _ | ⟨h, hw, hφ, h₁, h₂⟩ := hφ
  rw [← tensorHom_id]
  refine fixes_tensorHom hr hP hw (h₁ ▸ hf _ hφ) ?_
  rw [F.toFunctor.map_id, Category.comp_id]
  exact hr.refl _

variable {c : V ⊗ V ⟶ V ⊗ V} (ha : ∀ i, P.IsHomLift (singleStep i) (a i))
  (hc : ∀ {f : steps (N + 1) ⟶ steps 2} {i j : Fin (N + 1)} {w : Z ⟶ F.pair V V}, i < j →
    P.IsHomLift f w → w ≫ F.fst V V = a i → w ≫ F.snd V V = a j →
      r ((w ≫ F.mul V V) ≫ F.toFunctor.map c) (w ≫ F.mul V V))
include ha hc

/-- **Exchanges of the last two factors fix powers.** -/
theorem fixes_onLastFactors (hP : HasStepTuples P) {φ : Z ⟶ F.toFunctor.obj (power V (n + 1))}
    (hφ : IsPower a (n + 1) φ) : r (φ ≫ F.toFunctor.map (onLastFactors c n)) φ := by
  have h₁ := F.isStronglyCocartesian_fst
  have h₂ := F.isStronglyCocartesian_snd
  have h₃ := fun U W => (F.isStronglyCocartesian_mul U W).toIsHomLift
  obtain _ | @⟨_, h, φ, w, hw, hφ, w₁, w₂⟩ := hφ
  obtain _ | @⟨n, h', φ, w', hw', hφ, w₁', w₂'⟩ := hφ
  · exact hc (Fin.mk_lt_mk.2 Nat.one_pos) hw w₁ w₂
  obtain ⟨τ, hτ, hτ'⟩ := exists_three_steps (θ := cutSteps h) (θ' := cutSteps h')
    (firstSteps_one ▸ cutSteps_succ h)
  have e₁ : (τ ≫ lastSteps 2) ≫ firstSteps 1 = singleStep ⟨n + 1, Nat.succ_lt_succ h'⟩ := by
    rw [← cutSteps_last h', ← hτ', Category.assoc, Category.assoc, lastSteps_one, firstSteps_one,
      selectSteps_singleStep, selectSteps_singleStep]
    rfl
  have e₂ : (τ ≫ lastSteps 2) ≫ lastSteps 1 = singleStep ⟨n + 1 + 1, Nat.succ_lt_succ h⟩ := by
    rw [← cutSteps_last h, ← hτ, Category.assoc, Category.assoc, joinFirst_lastSteps]
  have e₃ : (τ ≫ stepsMap joinLast surjective_joinLast) ≫ firstSteps 1 =
      cutSteps h' ≫ firstSteps 1 := by
    rw [← hτ', Category.assoc, Category.assoc, joinLast_firstSteps]
  have e₄ : (τ ≫ stepsMap joinLast surjective_joinLast) ≫ lastSteps 1 =
      (τ ≫ lastSteps 2) ≫ convolveSteps 1 := by
    rw [Category.assoc, Category.assoc, joinLast_lastSteps]
  obtain ⟨b, ⟨hb, b₁, b₂⟩, -⟩ :=
    have := isHomLift_congr (ha ⟨n + 1, Nat.succ_lt_succ h'⟩) e₁.symm
    have := isHomLift_congr (ha ⟨n + 1 + 1, Nat.succ_lt_succ h⟩) e₂.symm
    hP.existsUnique_pair (F.fst V V) (F.snd V V) (τ ≫ lastSteps 2)
      (a ⟨n + 1, Nat.succ_lt_succ h'⟩) (a ⟨n + 1 + 1, Nat.succ_lt_succ h⟩)
  obtain ⟨x, ⟨hx, x₁, x₂⟩, -⟩ :=
    have := isHomLift_congr (hφ.isHomLift ha h') e₃.symm
    have := isHomLift_comp hb (h₃ V V) e₄
    hP.existsUnique_pair (F.fst (power V n) (V ⊗ V)) (F.snd (power V n) (V ⊗ V))
      (τ ≫ stepsMap joinLast surjective_joinLast) φ (b ≫ F.mul V V)
  have key := mul_assoc_of_fac hP τ (isHomLift_congr hw' hτ'.symm) hb (isHomLift_congr hw hτ.symm)
    hx (w₂'.trans b₁.symm) w₁ (w₂.trans b₂.symm) (x₁.trans w₁'.symm) x₂
  have h₄ : r ((x ≫ F.mul _ _) ≫ F.toFunctor.map (𝟙 (power V n) ⊗ₘ c)) (x ≫ F.mul _ _) := by
    refine fixes_tensorHom hr hP hx ?_ ?_
    · rw [F.toFunctor.map_id, Category.comp_id]
      exact hr.refl _
    · rw [x₂]
      exact hc (Fin.mk_lt_mk.2 (Nat.lt_succ_self _)) hb b₁ b₂
  have h₅ := isHomLift_comp hx (h₃ (power V n) (V ⊗ V)) rfl
  have h₆ := hr.comp (isHomLift_comp h₅ (F.isHomLift_map (𝟙 (power V n) ⊗ₘ c))
    (Category.comp_id _).symm) h₅ (F.isHomLift_map (α_ (power V n) V V).inv) h₄
  rw [← key, id_tensorHom] at h₆
  have e₅ : ∀ {X Y Y' : FDComod k A} {B : 𝒳} (p : Z ⟶ B) (q : B ⟶ F.toFunctor.obj X) (i : X ≅ Y)
      (g : Y ⟶ Y') (j : Y' ⟶ X), ((p ≫ q ≫ F.toFunctor.map i.hom) ≫ F.toFunctor.map g) ≫
        F.toFunctor.map j = (p ≫ q) ≫ F.toFunctor.map (i.hom ≫ g ≫ j) ∧
          (p ≫ q ≫ F.toFunctor.map i.hom) ≫ F.toFunctor.map i.inv = p ≫ q := fun p q i g j =>
    ⟨by simp, by simp [← F.toFunctor.map_comp]⟩
  obtain ⟨h₇, h₈⟩ := e₅ w (F.mul (power V n ⊗ V) V) (α_ (power V n) V V) (power V n ◁ c)
    (α_ (power V n) V V).inv
  exact cast (congrArg₂ r h₇ h₈) h₆

variable (hc' : ∀ v w : V, Hom.toLinearMap (M := V ⊗ V) (N := V ⊗ V) c (v ⊗ₜ[k] w) = -(w ⊗ₜ[k] v))
include hc'

/-- **No element is fixed by the permutations of a large power**: an additive map with one value on
the endomorphisms that fix the power is zero there. -/
theorem eq_zero_of_isPower (hP : HasStepTuples P) (hN : Module.finrank k V ≤ N)
    {φ : Z ⟶ F.toFunctor.obj (power V N)} (hφ : IsPower a N φ) {M : Type*} [AddCommGroup M]
    [IsAddTorsionFree M] (ψ : (power V N ⟶ power V N) →+ M) {y : M}
    (hψ : ∀ f, r (φ ≫ F.toFunctor.map f) φ → ψ f = y) : y = 0 := by
  refine eq_zero_of_fixed c hc' (S := fun n f => ∀ φ, IsPower a n φ → r (φ ≫ F.toFunctor.map f) φ)
    (fun n φ _ => ?_) (fun {n f g} hf hg φ hφ => ?_)
    (fun hf φ hφ => fixes_whiskerRight hr hP hf hφ)
    (fun n φ hφ => fixes_onLastFactors ha hr hc hP hφ) hN ψ fun f hf => hψ f (hf φ hφ)
  · rw [F.toFunctor.map_id, Category.comp_id]
    exact hr.refl _
  · obtain ⟨θ, hθ⟩ := hφ.exists_isHomLift ha
    rw [F.toFunctor.map_comp, ← Category.assoc]
    exact hr.trans (hr.comp (isHomLift_comp hθ (F.isHomLift_map f) (Category.comp_id _).symm) hθ
      (F.isHomLift_map g) (hf φ hφ)) (hg φ hφ)

end SatakeTheory.Powers
