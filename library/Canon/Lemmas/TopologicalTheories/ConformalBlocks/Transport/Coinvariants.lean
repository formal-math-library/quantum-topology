/-
Coinvariants of a moving space of functions: generators with coefficients which move with it.
-/
import Canon.Lemmas.ConformalBlock.Integrable.Affine
import Canon.Lemmas.ConformalBlock.Sugawara.ConformalRelations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Reduction
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SeriesFamilies

/-!
# Coinvariants in families

When the tuples of functions `X t` move, so that each of their members lies in a family of them
and every monomial is a family of them plus finitely many fixed polar parts and a family of power
series, the coinvariants of integrable modules are spanned by finitely many fixed vectors with
coefficients of the class of the families: the argument for one space of functions, run over the
ring of these coefficients.  A vector field which carries families of functions to functions makes
the families of relations stable.

## Main definitions

* `FarTopology.ConformalBlocks.functionFamilies`: the families of tuples of functions.
* `FarTopology.ConformalBlocks.relationFamilies`: the families of relations which they give.

## Main results

* `FarTopology.ConformalBlocks.isRelationFamilies_relationFamilies`.
* `FarTopology.ConformalBlocks.isStableAlong_relationFamilies`.
* `FarTopology.ConformalBlocks.exists_isReduction_relationFamilies`.
-/

noncomputable section

open Function LieAlgebra CFT Submodule
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 1100] HahnSeries.instAlgebra

namespace FarTopology.ConformalBlocks

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {J : Set P}
  {X : P → Submodule ℂ (ι → LaurentSeries ℂ)}

omit [Fintype ι] [DecidableEq ι] in
/-- The families of tuples of series which on `J` lie in the spaces `X t`. -/
def functionFamilies (n : WithTop ℕ∞) (J : Set P) (X : P → Submodule ℂ (ι → LaurentSeries ℂ)) :
    Submodule ℂ (P → ι → LaurentSeries ℂ) where
  carrier := {c | (∀ i, IsSeriesFamily n J fun t => c t i) ∧ ∀ t ∈ J, c t ∈ X t}
  zero_mem' := ⟨fun _ => IsSeriesFamily.const 0, fun t _ => (X t).zero_mem⟩
  add_mem' hc hd :=
    ⟨fun i => (hc.1 i).add (hd.1 i), fun t ht => add_mem (hc.2 t ht) (hd.2 t ht)⟩
  smul_mem' r _ hc := ⟨fun i => (hc.1 i).funSmul (g := fun _ => r) contDiffOn_const,
    fun t ht => smul_mem _ r (hc.2 t ht)⟩

variable (ρ) in
/-- The families of relations given by the families of functions. -/
def relationFamilies (n : WithTop ℕ∞) (J : Set P) (X : P → Submodule ℂ (ι → LaurentSeries ℂ)) :
    Submodule ℂ (P → ⨂[ℂ] i, H i) :=
  span ℂ {w | ∃ c ∈ functionFamilies n J X, ∃ (x : g),
    ∃ v ∈ finiteFamilies (⨂[ℂ] i, H i) n J, w = fun t => tupleAction ρ (c t) x (v t)}

/-- A family of functions acting on a family of vectors is a family of relations. -/
theorem tupleAction_mem_relationFamilies {c : P → ι → LaurentSeries ℂ}
    (hc : c ∈ functionFamilies n J X) (x : g) {v : P → ⨂[ℂ] i, H i}
    (hv : v ∈ finiteFamilies (⨂[ℂ] i, H i) n J) :
    (fun t => tupleAction ρ (c t) x (v t)) ∈ relationFamilies ρ n J X :=
  subset_span ⟨c, hc, x, v, hv, rfl⟩

/-- The families of relations are closed under multiples by functions. -/
theorem funSmul_mem_relationFamilies {a : P → ℂ} (ha : ContDiffOn ℝ n a J)
    {w : P → ⨂[ℂ] i, H i} (hw : w ∈ relationFamilies ρ n J X) :
    (fun t => a t • w t) ∈ relationFamilies ρ n J X := by
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨c, hc, x, v, hv, rfl⟩ := hw
    simpa only [map_smul] using
      tupleAction_mem_relationFamilies hc x (funSmul_mem_finiteFamilies ha hv)
  | zero => simpa only [Pi.zero_apply, smul_zero, ← Pi.zero_def] using! zero_mem _
  | add a b _ _ ha hb => simpa only [Pi.add_apply, smul_add] using! add_mem ha hb
  | smul r a _ ha => simpa only [Pi.smul_apply, smul_comm _ r] using! smul_mem _ r ha

/-- **The families of relations fill the relations.** -/
theorem isRelationFamilies_relationFamilies (hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i))
    (hext : ∀ t ∈ J, ∀ f ∈ X t, ∃ c ∈ functionFamilies n J X, c t = f) :
    IsRelationFamilies n J (fun t => tupleRelations ρ (X t)) (relationFamilies ρ n J X) := by
  refine ⟨span_le.2 ?_, fun w hw t ht => ?_, fun t ht r hr => ?_, fun a ha w hw => ?_⟩
  · rintro _ ⟨c, hc, x, v, hv, rfl⟩
    exact operator_mem_finiteFamilies (fun u => tupleAction_mem_finiteFamilies hρ hc.1 x u) hv
  · induction hw using span_induction with
    | mem w hw =>
      obtain ⟨c, hc, x, v, -, rfl⟩ := hw
      exact subset_span ⟨c t, hc.2 t ht, x, v t, rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact smul_mem _ r ha
  · induction hr using span_induction with
    | mem r hr =>
      obtain ⟨f, hf, x, v, rfl⟩ := hr
      obtain ⟨c, hc, rfl⟩ := hext t ht f hf
      exact ⟨_, tupleAction_mem_relationFamilies hc x (const_mem_finiteFamilies v), rfl⟩
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu, rfl⟩ := ha
      obtain ⟨u', hu', rfl⟩ := hb
      exact ⟨u + u', add_mem hu hu', rfl⟩
    | smul r a _ ha =>
      obtain ⟨u, hu, rfl⟩ := ha
      exact ⟨r • u, smul_mem _ r hu, rfl⟩
  · exact funSmul_mem_relationFamilies ha hw

/-- **The families of relations are stable** for operators which move the loops as a vector field
does, when that vector field carries families of functions to functions. -/
theorem isStableAlong_relationFamilies (hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i))
    (hJ : IsOpen J) (hn : n + 1 ≤ n) {e : P} {A : P → Module.End ℂ (⨂[ℂ] i, H i)}
    (hA : ∀ u, (fun t => A t u) ∈ finiteFamilies (⨂[ℂ] i, H i) n J)
    {D : P → ι → LaurentSeries ℂ} (hD : ∀ i, IsSeriesFamily n J fun t => D t i)
    (hAD : ∀ t (f : ι → LaurentSeries ℂ) (x : g),
      A t * tupleAction ρ f x - tupleAction ρ f x * A t =
        tupleAction ρ (fun i => D t i * LaurentSeries.eulerDerivation ℂ (f i)) x)
    (hX : ∀ c ∈ functionFamilies n J X, ∀ c' : P → ι → LaurentSeries ℂ,
      (∀ i k, ∀ t ∈ J, HasLineDerivAt ℝ (fun s => (c s i).coeff k) ((c' t i).coeff k) t e) →
      ∀ t ∈ J, (fun i => c' t i + D t i * LaurentSeries.eulerDerivation ℂ (c t i)) ∈ X t) :
    IsStableAlong n J e A (relationFamilies ρ n J X) := by
  refine ⟨hA, fun w hw => ?_⟩
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨c, hc, x, v, hv, rfl⟩ := hw
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    choose c' hc' hcd using fun i => (hc.1 i).exists_lineDeriv hJ hn e
    obtain ⟨v', hv', hvd⟩ := exists_hasWeakLineDerivAt hJ hn e hv
    have hT : ∀ {d : P → ι → LaurentSeries ℂ}, (∀ i, IsSeriesFamily n J fun t => d t i) →
        ∀ {u : P → ⨂[ℂ] i, H i}, u ∈ finiteFamilies (⨂[ℂ] i, H i) n J →
          (fun t => tupleAction ρ (d t) x (u t)) ∈ finiteFamilies (⨂[ℂ] i, H i) n J :=
      fun hd _ hu => operator_mem_finiteFamilies
        (fun u => tupleAction_mem_finiteFamilies hρ hd x u) hu
    refine ⟨fun t => tupleAction ρ (fun i => c' i t) x (v t) + tupleAction ρ (c t) x (v' t),
      add_mem (hT hc' hv) (hT hc.1 hv'), fun t ht φ => ?_, ?_⟩
    · rw [map_add]
      exact hasLineDerivAt_apply_family (φ := fun s => φ.comp (tupleAction ρ (c s) x))
        (φ' := fun u => φ (tupleAction ρ (fun i => c' i t) x u)) hJ hn0 ht
        (fun u => hasWeakLineDerivAt_tupleAction hρ hc.1 hc' (fun i k => hcd i k t ht) x u φ)
        hv (hvd t ht)
    · let d : P → ι → LaurentSeries ℂ := fun t i =>
        c' i t + D t i * LaurentSeries.eulerDerivation ℂ (c t i)
      have hd : d ∈ functionFamilies n J X :=
        ⟨fun i => (hc' i).add ((hD i).mul (hc.1 i).euler),
          fun t ht => hX c hc _ (fun i k t ht => hcd i k t ht) t ht⟩
      convert add_mem (tupleAction_mem_relationFamilies (ρ := ρ) hd x hv)
        (tupleAction_mem_relationFamilies (ρ := ρ) hc x
          (add_mem hv' (operator_mem_finiteFamilies hA hv))) using 1
      funext t
      have h := LinearMap.congr_fun (hAD t (c t) x) (v t)
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, sub_eq_iff_eq_add] at h
      have hd' : d t = (fun i => c' i t) +
          fun i => D t i * LaurentSeries.eulerDerivation ℂ (c t i) := rfl
      simp only [Pi.add_apply, hd', map_add, LinearMap.add_apply, h]
      abel
  | zero => exact ⟨0, zero_mem _, fun t _ => hasWeakLineDerivAt_const 0 t e, by
      simpa only [Pi.zero_apply, map_zero, add_zero, ← Pi.zero_def] using! zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha', had, haP⟩ := ha
    obtain ⟨b', hb', hbd, hbP⟩ := hb
    refine ⟨a' + b', add_mem ha' hb', fun t ht => (had t ht).add (hbd t ht), ?_⟩
    simpa only [Pi.add_def, map_add, add_add_add_comm] using! add_mem haP hbP
  | smul r a _ ha =>
    obtain ⟨a', ha', had, haP⟩ := ha
    refine ⟨r • a', smul_mem _ r ha', fun t ht => (had t ht).smul r, ?_⟩
    simpa only [Pi.smul_apply, map_smul, ← smul_add] using! smul_mem _ r haP

section Ring

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The ring of functions of class `C^n` on `J`. -/
def coefficientRing (n : WithTop ℕ∞) (J : Set P) : Subalgebra ℂ (P → ℂ) where
  carrier := {a | ContDiffOn ℝ n a J}
  mul_mem' ha hb := ha.mul hb
  add_mem' ha hb := ha.add hb
  algebraMap_mem' r := contDiffOn_const (c := r)

variable (M) in
/-- The families of finite type, over the ring of their coefficients. -/
def familyModule (n : WithTop ℕ∞) (J : Set P) : Submodule (coefficientRing n J) (P → M) where
  carrier := finiteFamilies M n J
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' a _ hw := funSmul_mem_finiteFamilies a.2 hw

/-- The families of finite type as a module over the ring of their coefficients, named so that
it is found at once. -/
abbrev familyModuleModule (n : WithTop ℕ∞) (J : Set P) :
    Module (coefficientRing n J) (familyModule M n J) :=
  (familyModule M n J).module

/-- The multiples of families by functions, named so that they are found at once. -/
abbrev familyModuleSMul (n : WithTop ℕ∞) (J : Set P) :
    SMul (coefficientRing n J) (familyModule M n J) :=
  (familyModuleModule (M := M) n J).toSMul

/-- The group of families, named so that it is found at once. -/
abbrev familyModuleGroup (n : WithTop ℕ∞) (J : Set P) : AddCommGroup (familyModule M n J) :=
  (familyModule M n J).addCommGroup

/-- The ring of operators on the families, named so that it is found at once. -/
abbrev familyEndRing (n : WithTop ℕ∞) (J : Set P) :
    Ring (Module.End (coefficientRing n J) (familyModule M n J)) :=
  @Module.End.instRing (coefficientRing n J) (familyModule M n J) _ (familyModuleGroup n J)
    (familyModuleModule n J)

attribute [local instance 2000] familyModuleModule familyModuleSMul familyModuleGroup familyEndRing

/-- The multiples of operators on the families by functions, named so that they are found at
once. -/
abbrev familyEndModule (n : WithTop ℕ∞) (J : Set P) :
    Module (coefficientRing n J) (Module.End (coefficientRing n J) (familyModule M n J)) :=
  LinearMap.module

/-- The multiples of operators on the families by functions, named so that they are found at
once. -/
abbrev familyEndSMul (n : WithTop ℕ∞) (J : Set P) :
    SMul (coefficientRing n J) (Module.End (coefficientRing n J) (familyModule M n J)) :=
  (familyEndModule (M := M) n J).toSMul

/-- A family of operators, on the families of finite type. -/
def familyOperator (T : P → Module.End ℂ M)
    (hT : ∀ u, (fun t => T t u) ∈ finiteFamilies M n J) :
    Module.End (coefficientRing n J) (familyModule M n J) where
  toFun w := ⟨fun t => T t (w.1 t), operator_mem_finiteFamilies hT w.2⟩
  map_add' _ _ := Subtype.ext (funext fun t => map_add (T t) _ _)
  map_smul' a w := Subtype.ext (funext fun t => map_smul (T t) (a.1 t) (w.1 t))

/-- A fixed operator, on the families of finite type. -/
def constOperator : Module.End ℂ M →ₗ[ℂ] Module.End (coefficientRing n J) (familyModule M n J) where
  toFun f := familyOperator (fun _ => f) fun u => const_mem_finiteFamilies (f u)
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl)
  map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl)

/-- A fixed vector, as a family. -/
def constFamily : M →ₗ[ℂ] familyModule M n J where
  toFun u := ⟨fun _ => u, const_mem_finiteFamilies u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A locally nilpotent fixed operator is locally nilpotent on families. -/
theorem exists_constOperator_pow_apply_eq_zero {f : Module.End ℂ M}
    (hf : ∀ u, ∃ d, (f ^ d) u = 0) (w : familyModule M n J) :
    ∃ d, ((constOperator f : Module.End (coefficientRing n J) (familyModule M n J)) ^ d) w = 0 := by
  obtain ⟨w, hw⟩ := w
  have hpow : ∀ d (u : familyModule M n J) t,
      (((constOperator f : Module.End (coefficientRing n J) (familyModule M n J)) ^ d) u).1 t =
        (f ^ d) (u.1 t) := fun d => by
    induction d with
    | zero => intro u t; rfl
    | succ d ih =>
      intro u t
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  suffices h : ∃ d, ∀ t, (f ^ d) (w t) = 0 by
    obtain ⟨d, hd⟩ := h
    exact ⟨d, Subtype.ext (funext fun t => (hpow d ⟨w, hw⟩ t).trans (hd t))⟩
  have mono : ∀ {d d' : ℕ} {u : M}, d ≤ d' → (f ^ d) u = 0 → (f ^ d') u = 0 :=
    fun {d d' u} hd hu => by
      rw [← Nat.sub_add_cancel hd, pow_add, Module.End.mul_apply, hu, map_zero]
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨a, v, -, rfl⟩ := hw
    obtain ⟨d, hd⟩ := hf v
    exact ⟨d, fun t => by rw [map_smul, hd, smul_zero]⟩
  | zero => exact ⟨0, fun t => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨d, hd⟩ := ha
    obtain ⟨d', hd'⟩ := hb
    exact ⟨max d d', fun t => by
      rw [Pi.add_apply, map_add, mono (le_max_left _ _) (hd t), mono (le_max_right _ _) (hd' t),
        add_zero]⟩
  | smul r a _ ha =>
    obtain ⟨d, hd⟩ := ha
    exact ⟨d, fun t => by rw [Pi.smul_apply, map_smul, hd t, smul_zero]⟩

/-- The families with values in finitely many vectors. -/
theorem exists_eq_linearCombination {w : P → M} (hw : w ∈ finiteFamilies M n J) :
    ∃ s : Finset M, ∃ a : P → s → ℂ, ContDiffOn ℝ n a J ∧
      w = fun t => Fintype.linearCombination ℂ ((↑) : s → M) (a t) := by
  classical
  have hmono : ∀ {s s' : Finset M}, s ⊆ s' → ∀ {a : P → s → ℂ}, ContDiffOn ℝ n a J →
      ∃ b : P → s' → ℂ, ContDiffOn ℝ n b J ∧ ∀ t,
        Fintype.linearCombination ℂ ((↑) : s → M) (a t) =
          Fintype.linearCombination ℂ ((↑) : s' → M) (b t) := by
    intro s s' hs a ha
    refine ⟨fun t x => if h : x.1 ∈ s then a t ⟨x.1, h⟩ else 0, contDiffOn_pi.2 fun x => ?_,
      fun t => ?_⟩
    · split_ifs with h
      exacts [contDiffOn_pi.1 ha _, contDiffOn_const]
    · let f : M → M := fun y => if h : y ∈ s then a t ⟨y, h⟩ • y else 0
      have e1 : Fintype.linearCombination ℂ ((↑) : s → M) (a t) = ∑ y ∈ s, f y := by
        rw [Fintype.linearCombination_apply, ← Finset.sum_coe_sort s f]
        exact Finset.sum_congr rfl fun y _ => by simp [f, y.2]
      have e2 : Fintype.linearCombination ℂ ((↑) : s' → M)
          (fun x => if h : x.1 ∈ s then a t ⟨x.1, h⟩ else 0) = ∑ y ∈ s', f y := by
        rw [Fintype.linearCombination_apply, ← Finset.sum_coe_sort s' f]
        exact Finset.sum_congr rfl fun y _ => by simp only [f]; split_ifs <;> simp
      rw [e1, e2]
      exact Finset.sum_subset hs fun y _ hy => dif_neg hy
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨b, v, hb, rfl⟩ := hw
    refine ⟨{v}, fun t _ => b t, contDiffOn_pi.2 fun _ => hb, funext fun t => ?_⟩
    simp [Fintype.linearCombination_apply]
  | zero => exact ⟨∅, 0, contDiffOn_const, funext fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, a, ha, rfl⟩ := hx
    obtain ⟨s', a', ha', rfl⟩ := hy
    obtain ⟨b, hb, hbe⟩ := hmono Finset.subset_union_left (s' := s ∪ s') ha
    obtain ⟨b', hb', hbe'⟩ := hmono Finset.subset_union_right (s' := s ∪ s') ha'
    exact ⟨s ∪ s', b + b', hb.add hb', funext fun t => by simp [hbe, hbe']⟩
  | smul r x _ hx =>
    obtain ⟨s, a, ha, rfl⟩ := hx
    exact ⟨s, r • a, ha.const_smul r, funext fun t => by simp⟩

/-- A family with values in a subspace is a combination of fixed vectors of it. -/
theorem mem_span_constFamily {W : Submodule ℂ M} {w : familyModule M n J} (hw : ∀ t, w.1 t ∈ W) :
    w ∈ span (coefficientRing n J) (constFamily '' (W : Set M)) := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : M →ₗ[ℂ] W, ∀ u : W, L u.1 = u := by
    obtain ⟨L, hL⟩ := (LinearMap.id (R := ℂ) (M := W)).exists_extend
    exact ⟨L, fun u => LinearMap.congr_fun hL u⟩
  obtain ⟨q, a, ha, hqa⟩ := exists_eq_linearCombination w.2
  have e : w = ∑ y : q, (⟨fun t => a t y, contDiffOn_pi.1 ha y⟩ : coefficientRing n J) •
      constFamily ((L y.1 : W) : M) := by
    refine Subtype.ext (funext fun t => ?_)
    have h1 : w.1 t = ((L (w.1 t) : W) : M) := congrArg Subtype.val (hL ⟨_, hw t⟩).symm
    conv_lhs => rw [h1, congrFun hqa t, Fintype.linearCombination_apply, map_sum]
    simp only [map_smul, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Submodule.coe_smul_of_tower]
    rfl
  rw [e]
  exact sum_mem fun y _ => smul_mem _ _ (subset_span ⟨_, (L y.1).2, rfl⟩)

/-- Finitely generated submodules of families take their values in finitely many vectors. -/
theorem exists_vectors_of_fg {U : Submodule (coefficientRing n J) (familyModule M n J)}
    (hU : U.FG) : ∃ (r : ℕ) (v : Fin r → M), ∀ z ∈ U, ∃ b : P → Fin r → ℂ,
      ContDiffOn ℝ n b J ∧ z.1 = fun t => Fintype.linearCombination ℂ v (b t) := by
  classical
  obtain ⟨G, hG⟩ := hU
  choose q a ha hqa using fun y : G => exists_eq_linearCombination (y.1 : familyModule M n J).2
  set Q : Finset M := Finset.univ.biUnion q
  refine ⟨Q.card, fun j => (Q.equivFin.symm j).1, fun z hz => ?_⟩
  let Z : Submodule ℂ (P → M) :=
    { carrier := {w | ∃ b : P → Fin Q.card → ℂ, ContDiffOn ℝ n b J ∧
        w = fun t => Fintype.linearCombination ℂ (fun j => (Q.equivFin.symm j).1) (b t)}
      zero_mem' := ⟨0, contDiffOn_const, funext fun t => by simp⟩
      add_mem' := by
        rintro _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
        exact ⟨b + b', hb.add hb', funext fun t => by simp⟩
      smul_mem' := by
        rintro r _ ⟨b, hb, rfl⟩
        exact ⟨r • b, hb.const_smul r, funext fun t => by simp⟩ }
  have hZ : ∀ (g' : P → ℂ), ContDiffOn ℝ n g' J → ∀ y ∈ Q, (fun t => g' t • y) ∈ Z :=
    fun g' hg' y hy => ⟨fun t => Pi.single (Q.equivFin ⟨y, hy⟩) (g' t),
      contDiffOn_pi.2 fun j => by
        rcases eq_or_ne j (Q.equivFin ⟨y, hy⟩) with rfl | h
        · simpa using hg'
        · simpa [Pi.single_eq_of_ne h] using contDiffOn_const,
      funext fun t => by simp [Fintype.linearCombination_apply_single]⟩
  rw [← hG] at hz
  obtain ⟨cf, -, rfl⟩ := mem_span_finset.1 hz
  suffices h : (((∑ y ∈ G, cf y • y) : familyModule M n J) : P → M) ∈ Z from h
  rw [AddSubmonoidClass.coe_finsetSum]
  refine sum_mem fun y hy => ?_
  have e : ((cf y • y : familyModule M n J) : P → M) =
      ∑ w : q ⟨y, hy⟩, fun t => ((cf y).1 t * a ⟨y, hy⟩ t w) • w.1 := funext fun t => by
    rw [Finset.sum_apply]
    show (cf y).1 t • y.1 t = _
    rw [show y.1 t = _ from congrFun (hqa ⟨y, hy⟩) t, Fintype.linearCombination_apply,
      Finset.smul_sum]
    simp only [smul_smul]
  rw [e]
  exact sum_mem fun w _ => hZ _ ((cf y).2.mul (contDiffOn_pi.1 (ha ⟨y, hy⟩) w)) _
    (Finset.mem_biUnion.2 ⟨⟨y, hy⟩, Finset.mem_univ _, w.2⟩)

end Ring

attribute [local instance 2000] familyModuleModule familyModuleSMul familyModuleGroup familyEndRing
  familyEndModule familyEndSMul

omit [Fintype ι] in
/-- The bracket of two loops at one point. -/
theorem loopMap_commutator (i : ι) (c d : LaurentSeries ℂ) (x y : g) :
    loopMap ρ i c x * loopMap ρ i d y - loopMap ρ i d y * loopMap ρ i c x =
      loopMap ρ i (c * d) ⁅x, y⁆ + (LaurentSeries.residuePairing ℂ c d * κ x y * ℓ) • 1 := by
  simp only [loopMap_apply, factorMap_mul, ← map_sub]
  rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, AffineLaurent.loop_lie_loop,
    map_add, map_smul, AffineLaurent.LevelModule.map_center, smul_smul, map_add, map_smul,
    factorMap_one]

omit [Fintype ι] in
/-- A submodule which holds the tensors of `V` and is stable under the loops is everything, when
each module is generated by `V`. -/
theorem eq_top_of_tprod_mem {V : ∀ i, Submodule ℂ (H i)} [Finite ι]
    (hgen : ∀ i, ∀ N : Submodule ℂ (H i), V i ≤ N → (∀ (c : LaurentSeries ℂ) (x : g), ∀ v ∈ N,
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ N) → N = ⊤)
    {N : Submodule ℂ (⨂[ℂ] i, H i)}
    (hVN : ∀ v : ∀ i, H i, (∀ i, v i ∈ V i) → PiTensorProduct.tprod ℂ v ∈ N)
    (hN : ∀ i c x, ∀ u ∈ N, loopMap ρ i c x u ∈ N) : N = ⊤ := by
  have := Fintype.ofFinite ι
  rw [← top_le_iff, ← PiTensorProduct.span_tprod_eq_top, span_le]
  rintro _ ⟨v, rfl⟩
  suffices h : ∀ (s : Finset ι) (v : ∀ i, H i), (∀ i ∉ s, v i ∈ V i) →
      PiTensorProduct.tprod ℂ v ∈ N from
    h Finset.univ v fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction with
  | empty => exact fun v hv => hVN v fun i => hv i (by simp)
  | insert a s ha ih =>
    intro v hv
    have htop := hgen a (N.comap ((PiTensorProduct.tprod ℂ).toLinearMap v a)) (fun y hy => ?_)
      fun c x y hy => ?_
    · have h : v a ∈ N.comap ((PiTensorProduct.tprod ℂ).toLinearMap v a) := htop ▸ mem_top
      simpa using h
    · refine ih _ fun i hi => ?_
      rcases eq_or_ne i a with rfl | h
      · simpa using hy
      · simpa [update_of_ne h] using hv i (by simp [h, hi])
    · have h := hN a c x _ hy
      simpa [loopMap_apply, factorMap_tprod] using h

omit [Fintype ι] [DecidableEq ι] in
/-- The normalisation of a family on the complement of `J`. -/
theorem exists_power_residual {F : Type*} [Fintype F] (E : F → ι → LaurentSeries ℂ)
    (m : ι → LaurentSeries ℂ) {c : P → ι → LaurentSeries ℂ} (hc : c ∈ functionFamilies n J X)
    {β : P → F → ℂ} (hβ : ContDiffOn ℝ n β J)
    (h : ∀ t ∈ J, c t - m - ∑ a, β t a • E a ∈ InsertionData.powerTuples ι) :
    ∃ c' ∈ functionFamilies n J X, ∃ β' : P → F → ℂ, ContDiffOn ℝ n β' J ∧
      ∃ p : P → ι → LaurentSeries ℂ, (∀ i, IsSeriesFamily n J fun t => p t i) ∧
        ∀ t, p t ∈ InsertionData.powerTuples ι ∧ m = c' t - p t - ∑ a, β' t a • E a := by
  classical
  let c' : P → ι → LaurentSeries ℂ := fun t => if t ∈ J then c t else m
  let β' : P → F → ℂ := fun t => if t ∈ J then β t else 0
  have hβ' : ContDiffOn ℝ n β' J := hβ.congr fun t ht => if_pos ht
  have hc' : c' ∈ functionFamilies n J X := by
    refine ⟨fun i => ⟨fun k => ((hc.1 i).1 k).congr fun t ht => by simp [c', if_pos ht], ?_⟩,
      fun t ht => by simpa [c', if_pos ht] using hc.2 t ht⟩
    obtain ⟨b, hb⟩ := (hc.1 i).2
    refine ⟨min b (m i).order, fun t k hk => ?_⟩
    simp only [c']
    split_ifs
    exacts [hb t k (by omega), HahnSeries.coeff_eq_zero_of_lt_order (by omega)]
  let p : P → ι → LaurentSeries ℂ := fun t => c' t - m - ∑ a, β' t a • E a
  have hp : ∀ t, p t ∈ InsertionData.powerTuples ι := fun t => by
    by_cases ht : t ∈ J
    · simpa [p, c', β', ht] using h t ht
    · intro i k hk
      simp [p, c', β', ht]
  refine ⟨c', hc', β', hβ', p, fun i => ⟨fun k => ?_, 0, fun t k hk => hp t i k hk⟩,
    fun t => ⟨hp t, by simp only [p]; abel⟩⟩
  simp only [p, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, HahnSeries.coeff_sub,
    HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul]
  exact (((hc'.1 i).1 k).sub contDiffOn_const).sub
    (ContDiffOn.sum fun a _ => (contDiffOn_pi.1 hβ' a).mul contDiffOn_const)

variable (ρ) in
/-- A family of loops at one point, on the families of finite type. -/
def loopOperator (hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i)) (i : ι)
    (c : {c : P → LaurentSeries ℂ // IsSeriesFamily n J c}) (x : g) :
    Module.End (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J) :=
  familyOperator (fun t => loopMap ρ i (c.1 t) x) (loopMap_mem_finiteFamilies hρ i c.2 x)

variable (ρ) in
/-- A family of tuples of loops, on the families of finite type. -/
def tupleOperatorFamily (hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i))
    (c : {c : P → ι → LaurentSeries ℂ // ∀ i, IsSeriesFamily n J fun t => c t i}) (x : g) :
    Module.End (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J) :=
  familyOperator (fun t => tupleAction ρ (c.1 t) x) (tupleAction_mem_finiteFamilies hρ c.2 x)

variable (ρ) in
/-- The span of the identity and of the families of loops. -/
def loopOperators (hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i)) (n : WithTop ℕ∞) (J : Set P) :
    Submodule (coefficientRing n J)
      (Module.End (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J)) :=
  span (coefficientRing n J) (insert 1 (Set.range
    fun p : ι × {c // IsSeriesFamily n J c} × g => loopOperator ρ hρ p.1 p.2.1 p.2.2))

variable {hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i)}

omit [Fintype ι] in
/-- A family of loops at one point is in the span. -/
theorem loopOperator_mem (i : ι) (c : {c : P → LaurentSeries ℂ // IsSeriesFamily n J c}) (x : g) :
    loopOperator ρ hρ i c x ∈ loopOperators ρ hρ n J :=
  subset_span (Set.mem_insert_of_mem _ ⟨(i, c, x), rfl⟩)

omit [Fintype ι] in
/-- A fixed loop is a family of loops. -/
theorem constOperator_loopMap_mem (i : ι) (c : LaurentSeries ℂ) (x : g) :
    (constOperator (loopMap ρ i c x) :
      Module.End (coefficientRing (P := P) n J) (familyModule (⨂[ℂ] i, H i) n J)) ∈
      loopOperators ρ hρ n J :=
  loopOperator_mem (hρ := hρ) i ⟨fun _ => c, IsSeriesFamily.const c⟩ x

/-- A family of tuples of loops is in the span. -/
theorem tupleOperatorFamily_mem
    (c : {c : P → ι → LaurentSeries ℂ // ∀ i, IsSeriesFamily n J fun t => c t i}) (x : g) :
    tupleOperatorFamily ρ hρ c x ∈ loopOperators ρ hρ n J := by
  have h : tupleOperatorFamily ρ hρ c x = ∑ i, loopOperator ρ hρ i ⟨fun t => c.1 t i, c.2 i⟩ x := by
    refine LinearMap.ext fun w => Subtype.ext (funext fun t => ?_)
    rw [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    exact (LinearMap.congr_fun (tupleAction_apply ρ (c.1 t) x) (w.1 t)).trans
      (LinearMap.sum_apply ..)
  rw [h]
  exact sum_mem fun i _ => loopOperator_mem i _ x

omit [Fintype ι] in
/-- The span is closed under commutators. -/
theorem loopOperators_commutator
    {a b : Module.End (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J)}
    (ha : a ∈ loopOperators ρ hρ n J) (hb : b ∈ loopOperators ρ hρ n J) :
    a * b - b * a ∈ loopOperators ρ hρ n J := by
  refine span_induction₂ (p := fun a b _ _ => a * b - b * a ∈ loopOperators ρ hρ n J)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ (rfl | ⟨⟨i, c, x⟩, rfl⟩) hy
    · simp
    · rcases hy with rfl | ⟨⟨j, d, y⟩, rfl⟩
      · simp
      rcases eq_or_ne i j with rfl | hij
      · have hres : ContDiffOn ℝ n
            (fun t => LaurentSeries.residuePairing ℂ (c.1 t) (d.1 t) * κ x y * ℓ) J :=
          ((((c.2.euler).mul d.2).1 0).mul contDiffOn_const).mul contDiffOn_const
        have h : loopOperator ρ hρ i c x * loopOperator ρ hρ i d y -
            loopOperator ρ hρ i d y * loopOperator ρ hρ i c x =
            loopOperator ρ hρ i ⟨fun t => c.1 t * d.1 t, c.2.mul d.2⟩ ⁅x, y⁆ +
              (⟨_, hres⟩ : coefficientRing n J) • 1 :=
          LinearMap.ext fun w => Subtype.ext (funext fun t =>
            LinearMap.congr_fun (loopMap_commutator i (c.1 t) (d.1 t) x y) (w.1 t))
        rw [h]
        exact add_mem (loopOperator_mem i _ _)
          (smul_mem _ _ (subset_span (Set.mem_insert _ _)))
      · have h : loopOperator ρ hρ i c x * loopOperator ρ hρ j d y =
            loopOperator ρ hρ j d y * loopOperator ρ hρ i c x :=
          LinearMap.ext fun w => Subtype.ext (funext fun t =>
            LinearMap.congr_fun (factorMap_commute hij _ _) (w.1 t))
        rw [h, sub_self]
        exact zero_mem _
  · intro y _; simp
  · intro x _; simp
  · intro x y z _ _ _ hxz hyz
    rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem hxz hyz
  · intro x y z _ _ _ hxy hxz
    rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem hxy hxz
  · intro r x y _ _ h
    have e1 : r • x * y = r • (x * y) := LinearMap.ext fun w => rfl
    have e2 : y * r • x = r • (y * x) := LinearMap.ext fun w => map_smul y r (x w)
    rw [e1, e2, show r • (x * y) - r • (y * x) = r • (x * y - y * x) from
      LinearMap.ext fun w => (smul_sub r _ _).symm]
    exact smul_mem _ r h
  · intro r x y _ _ h
    have e1 : x * r • y = r • (x * y) := LinearMap.ext fun w => map_smul x r (y w)
    have e2 : r • y * x = r • (y * x) := LinearMap.ext fun w => rfl
    rw [e1, e2, show r • (x * y) - r • (y * x) = r • (x * y - y * x) from
      LinearMap.ext fun w => (smul_sub r _ _).symm]
    exact smul_mem _ r h

/-- A family of loops is made of families of functions and of power series and of the fixed polar
parts. -/
theorem loopOperator_mem_of_decomposition {F : Type*} [Fintype F] {E : F → ι → LaurentSeries ℂ}
    (hfam : ∀ p : ι × ℕ, ∃ c ∈ functionFamilies n J X, ∃ β : P → F → ℂ, ContDiffOn ℝ n β J ∧
      ∀ t ∈ J, c t - InsertionData.polarMonomial p - ∑ a, β t a • E a ∈
        InsertionData.powerTuples ι) {x : g}
    {Q : Submodule (coefficientRing n J)
      (Module.End (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J))}
    (hfun : ∀ c, c.1 ∈ functionFamilies n J X → tupleOperatorFamily ρ hρ c x ∈ Q)
    (hpow : ∀ c, (∀ t, c.1 t ∈ InsertionData.powerTuples ι) → tupleOperatorFamily ρ hρ c x ∈ Q)
    (hfix : ∀ a, constOperator (tupleAction ρ (E a) x) ∈ Q) (i : ι)
    (c : {c : P → LaurentSeries ℂ // IsSeriesFamily n J c}) : loopOperator ρ hρ i c x ∈ Q := by
  classical
  have hmono : ∀ k : ℕ,
      constOperator (tupleAction ρ (InsertionData.polarMonomial (i, k)) x) ∈ Q := fun k => by
    obtain ⟨d, hd, β, hβ, hdb⟩ := hfam (i, k)
    obtain ⟨d', hd', β', hβ', p, hp, hpe⟩ := exists_power_residual E _ hd hβ hdb
    have e : constOperator (tupleAction ρ (InsertionData.polarMonomial (i, k)) x) =
        tupleOperatorFamily ρ hρ ⟨d', hd'.1⟩ x - tupleOperatorFamily ρ hρ ⟨p, hp⟩ x -
          ∑ a, (⟨fun t => β' t a, contDiffOn_pi.1 hβ' a⟩ : coefficientRing n J) •
            constOperator (tupleAction ρ (E a) x) :=
      LinearMap.ext fun w => Subtype.ext (funext fun t => by
        show tupleAction ρ (InsertionData.polarMonomial (i, k)) x (w.1 t) = _
        rw [(hpe t).2, LinearMap.sub_apply, LinearMap.sub_apply]
        simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, AddSubgroupClass.coe_sub, Pi.sub_apply,
          AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        rfl)
    rw [e]
    exact sub_mem (sub_mem (hfun _ hd') (hpow _ fun t => (hpe t).1))
      (sum_mem fun a _ => smul_mem _ _ (hfix a))
  obtain ⟨b, hb⟩ := c.2.2
  let m : P → LaurentSeries ℂ := fun t => ∑ k ∈ Finset.range (-b).toNat,
    (c.1 t).coeff (-(k + 1 : ℤ)) • HahnSeries.single (-(k + 1 : ℤ)) (1 : ℂ)
  have hm : ∀ t (j : ℤ), (m t).coeff j = if j < 0 then (c.1 t).coeff j else 0 := fun t j => by
    simp only [m, HahnSeries.coeff_sum, HahnSeries.coeff_smul, HahnSeries.coeff_single,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases lt_or_ge j 0 with hj | hj
    · rw [if_pos hj]
      obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = -(q + 1 : ℤ) := ⟨(-j - 1).toNat, by omega⟩
      rcases lt_or_ge q (-b).toNat with hq | hq
      · rw [Finset.sum_eq_single q (fun k _ hk => if_neg (by omega))
          (fun h => absurd (Finset.mem_range.2 hq) h), if_pos rfl]
      · rw [Finset.sum_eq_zero fun k hk => if_neg (by
          have := Finset.mem_range.1 hk; omega), hb t _ (by omega)]
    · rw [if_neg (by omega)]
      exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
  let pw : P → ι → LaurentSeries ℂ := fun t => Pi.single i (c.1 t - m t)
  have hp0 : ∀ t j, ∀ k < (0 : ℤ), (pw t j).coeff k = 0 := fun t j k hk => by
    rcases eq_or_ne j i with rfl | h
    · simp [pw, hm, hk]
    · simp [pw, Pi.single_eq_of_ne h]
  have hpw : ∀ j, IsSeriesFamily n J fun t => pw t j := fun j => ⟨fun k => by
    rcases eq_or_ne j i with rfl | h
    · simp only [pw, Pi.single_eq_same, HahnSeries.coeff_sub, hm]
      split_ifs
      exacts [(c.2.1 k).sub (c.2.1 k), (c.2.1 k).sub contDiffOn_const]
    · simp only [pw, Pi.single_eq_of_ne h, HahnSeries.coeff_zero]
      exact contDiffOn_const, 0, fun t => hp0 t j⟩
  have e : loopOperator ρ hρ i c x = tupleOperatorFamily ρ hρ ⟨pw, hpw⟩ x +
      ∑ k ∈ Finset.range (-b).toNat,
        (⟨fun t => (c.1 t).coeff (-(k + 1 : ℤ)), c.2.1 _⟩ : coefficientRing n J) •
          constOperator (tupleAction ρ (InsertionData.polarMonomial (i, k)) x) :=
    LinearMap.ext fun w => Subtype.ext (funext fun t => by
      rw [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, LinearMap.sum_apply,
        AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      show loopMap ρ i (c.1 t) x (w.1 t) = tupleAction ρ (Pi.single i (c.1 t - m t)) x (w.1 t) +
        ∑ k ∈ Finset.range (-b).toNat, (c.1 t).coeff (-(k + 1 : ℤ)) •
          tupleAction ρ (InsertionData.polarMonomial (i, k)) x (w.1 t)
      simp only [InsertionData.polarMonomial, tupleAction_single, map_sub, LinearMap.sub_apply]
      simp only [m, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sub_add_cancel])
  rw [e]
  exact add_mem (hpow _ fun t j k hk => hp0 t j k hk) (sum_mem fun k _ => smul_mem _ _ (hmono k))

/-- Tensors of vectors in finitely spanned subspaces lie in the span of finitely many. -/
theorem tprod_mem_span_piFinset [DecidableEq (⨂[ℂ] i, H i)] {s : ∀ i, Finset (H i)}
    {v : ∀ i, H i} (hv : ∀ i, v i ∈ span ℂ (s i : Set (H i))) :
    PiTensorProduct.tprod ℂ v ∈
      span ℂ (((Fintype.piFinset s).image (PiTensorProduct.tprod ℂ) : Finset _) :
        Set (⨂[ℂ] i, H i)) := by
  choose f _ hf using fun i => mem_span_finset.1 (hv i)
  rw [show v = fun i => ∑ a ∈ s i, f i a • a from funext fun i => (hf i).symm,
    MultilinearMap.map_sum_finset]
  refine sum_mem fun r hr => ?_
  rw [MultilinearMap.map_smul_univ]
  exact smul_mem _ _ (subset_span (Finset.mem_image_of_mem _ hr))

/-- A polar tuple acts on families by a combination of the monomials with members of a spanning
set of the Lie algebra. -/
theorem constOperator_tupleAction_mem_span {Nil : Set g} (hspan : span ℂ Nil = ⊤)
    {e : ι → LaurentSeries ℂ} (he : e ∈ InsertionData.monomialTuples ι) (x : g) :
    (constOperator (tupleAction ρ e x) :
        Module.End (coefficientRing (P := P) n J) (familyModule (⨂[ℂ] i, H i) n J)) ∈
      span (coefficientRing n J) (Set.range fun p : ι × ℕ × Nil =>
        constOperator (loopMap ρ p.1 (HahnSeries.single (-(p.2.1 + 1 : ℤ)) (1 : ℂ)) p.2.2)) := by
  set S := Set.range fun p : ι × ℕ × Nil => (constOperator
    (loopMap ρ p.1 (HahnSeries.single (-(p.2.1 + 1 : ℤ)) (1 : ℂ)) p.2.2) :
      Module.End (coefficientRing (P := P) n J) (familyModule (⨂[ℂ] i, H i) n J))
  suffices h : map₂ (tupleAction ρ) (InsertionData.monomialTuples ι) ⊤ ≤
      ((span (coefficientRing n J) S).restrictScalars ℂ).comap constOperator from
    h (apply_mem_map₂ _ he mem_top)
  rw [← hspan, InsertionData.monomialTuples, map₂_span_span, span_le]
  rintro _ ⟨_, ⟨⟨i, k⟩, rfl⟩, y, hy, rfl⟩
  show constOperator (tupleAction ρ (InsertionData.polarMonomial (i, k)) y) ∈
    span (coefficientRing n J) S
  rw [show tupleAction ρ (InsertionData.polarMonomial (i, k)) y =
    loopMap ρ i (HahnSeries.single (-(k + 1 : ℤ)) (1 : ℂ)) y from tupleAction_single ρ _ _ _]
  exact subset_span ⟨(i, k, ⟨y, hy⟩), rfl⟩

/-- A family of loops whose members preserve a subspace preserves the families in it. -/
theorem tupleOperatorFamily_apply_mem
    (c : {c : P → ι → LaurentSeries ℂ // ∀ i, IsSeriesFamily n J fun t => c t i}) (x : g)
    {W : Submodule ℂ (⨂[ℂ] i, H i)} (hW : ∀ t, ∀ u ∈ W, tupleAction ρ (c.1 t) x u ∈ W)
    {v : familyModule (⨂[ℂ] i, H i) n J}
    (hv : v ∈ span (coefficientRing n J) (constFamily '' (W : Set (⨂[ℂ] i, H i)))) :
    tupleOperatorFamily ρ hρ c x v ∈
      span (coefficientRing n J) (constFamily '' (W : Set (⨂[ℂ] i, H i))) := by
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    exact mem_span_constFamily fun t => hW t u hu
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact smul_mem _ r ha

variable (ρ) in
/-- The families of relations, over the ring of the coefficients. -/
def relationModule (n : WithTop ℕ∞) (J : Set P) (X : P → Submodule ℂ (ι → LaurentSeries ℂ)) :
    Submodule (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J) where
  carrier := {w | w.1 ∈ relationFamilies ρ n J X}
  zero_mem' := (relationFamilies ρ n J X).zero_mem
  add_mem' hx hy := (relationFamilies ρ n J X).add_mem hx hy
  smul_mem' a _ hx := funSmul_mem_relationFamilies a.2 hx

/-- Families of functions take every family to a family of relations. -/
theorem map₂_le_relationModule :
    map₂ (LinearMap.id : Module.End (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J) →ₗ[
        coefficientRing n J] familyModule (⨂[ℂ] i, H i) n J →ₗ[coefficientRing n J]
          familyModule (⨂[ℂ] i, H i) n J)
      (span (coefficientRing n J)
        {f | ∃ c, c.1 ∈ functionFamilies n J X ∧ ∃ x, f = tupleOperatorFamily ρ hρ c x}) ⊤ ≤
      relationModule ρ n J X := by
  refine map₂_le.2 fun f hf w _ => ?_
  induction hf using span_induction generalizing w with
  | mem f hf =>
    obtain ⟨c, hc, x, rfl⟩ := hf
    exact tupleAction_mem_relationFamilies hc x w.2
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem (ha w trivial) (hb w trivial)
  | smul r a _ ha => exact smul_mem _ r (ha w trivial)

/-- A module of families which holds the tensors of `V` and is stable under the families of loops
is everything, when each module is generated by `V`. -/
theorem eq_top_of_constFamily_mem {V : ∀ i, Submodule ℂ (H i)}
    (hgen : ∀ i, ∀ N : Submodule ℂ (H i), V i ≤ N → (∀ (c : LaurentSeries ℂ) (x : g), ∀ v ∈ N,
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ N) → N = ⊤)
    {N : Submodule (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J)}
    (hVN : ∀ v : ∀ i, H i, (∀ i, v i ∈ V i) → constFamily (PiTensorProduct.tprod ℂ v) ∈ N)
    (hN : ∀ f ∈ loopOperators ρ hρ n J, ∀ w ∈ N, f w ∈ N) : N = ⊤ := by
  have htop : (N.restrictScalars ℂ).comap constFamily = ⊤ :=
    eq_top_of_tprod_mem hgen (fun v hv => hVN v hv) fun i c x u hu =>
      hN _ (loopOperator_mem i ⟨fun _ => c, IsSeriesFamily.const c⟩ x) _ hu
  refine eq_top_iff.2 fun w _ => ?_
  refine (span_le.2 ?_ : span (coefficientRing n J)
    (constFamily '' ((⊤ : Submodule ℂ (⨂[ℂ] i, H i)) : Set (⨂[ℂ] i, H i))) ≤ N)
    (mem_span_constFamily fun t => mem_top)
  rintro _ ⟨u, -, rfl⟩
  exact (htop ▸ mem_top : u ∈ (N.restrictScalars ℂ).comap constFamily)

/-- The families of loops are made of families of functions, families of power series and
finitely many fixed operators. -/
theorem loopOperators_le_sup {F : Type*} [Fintype F] {E : F → ι → LaurentSeries ℂ}
    (hfam : ∀ p : ι × ℕ, ∃ c ∈ functionFamilies n J X, ∃ β : P → F → ℂ, ContDiffOn ℝ n β J ∧
      ∀ t ∈ J, c t - InsertionData.polarMonomial p - ∑ a, β t a • E a ∈
        InsertionData.powerTuples ι)
    {A B Q : Submodule (coefficientRing n J)
      (Module.End (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J))}
    (hone : 1 ∈ B)
    (hfun : ∀ c, c.1 ∈ functionFamilies n J X → ∀ x, tupleOperatorFamily ρ hρ c x ∈ A)
    (hpow : ∀ c, (∀ t, c.1 t ∈ InsertionData.powerTuples ι) → ∀ x,
      tupleOperatorFamily ρ hρ c x ∈ B)
    (hfix : ∀ a x, constOperator (tupleAction ρ (E a) x) ∈ Q) :
    loopOperators ρ hρ n J ≤ A ⊔ B ⊔ Q := by
  refine span_le.2 ?_
  rintro _ (rfl | ⟨⟨i, c, x⟩, rfl⟩)
  · exact mem_sup_left (mem_sup_right hone)
  exact loopOperator_mem_of_decomposition hfam (fun d hd => mem_sup_left (mem_sup_left (hfun d hd x)))
    (fun d hd => mem_sup_left (mem_sup_right (hpow d hd x))) (fun a => mem_sup_right (hfix a x)) i c

/-- Finitely generated coinvariants of the families, from polar parts which act nilpotently and
families of power series which preserve the generators. -/
theorem exists_fg_sup_relationModule
    {A B Q : Submodule (coefficientRing n J)
      (Module.End (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J))}
    {S : Set (Module.End (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J))}
    {V' : Submodule (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J)}
    (hA : A ≤ loopOperators ρ hρ n J) (hB : B ≤ loopOperators ρ hρ n J)
    (hAX : map₂ (LinearMap.id : Module.End (coefficientRing n J)
      (familyModule (⨂[ℂ] i, H i) n J) →ₗ[coefficientRing n J]
        familyModule (⨂[ℂ] i, H i) n J →ₗ[coefficientRing n J]
          familyModule (⨂[ℂ] i, H i) n J) A ⊤ ≤ relationModule ρ n J X)
    (hS : S ⊆ loopOperators ρ hρ n J) (hnil : ∀ f ∈ S, ∀ w, ∃ d, (f ^ d) w = 0)
    (hQ : Q.FG) (hQS : Q ≤ span (coefficientRing n J) S)
    (hdec : loopOperators ρ hρ n J ≤ A ⊔ B ⊔ Q) (hV : V'.FG) (hBV : ∀ b ∈ B, ∀ v ∈ V', b v ∈ V')
    (hgen : ∀ N, V' ≤ N → (∀ x ∈ loopOperators ρ hρ n J, ∀ w ∈ N, x w ∈ N) → N = ⊤) :
    ∃ U : Submodule (coefficientRing n J) (familyModule (⨂[ℂ] i, H i) n J),
      U.FG ∧ relationModule ρ n J X ⊔ U = ⊤ := by
  have hcomm : ∀ x ∈ loopOperators ρ hρ n J, ∀ y ∈ loopOperators ρ hρ n J,
      x * y - y * x ∈ loopOperators ρ hρ n J := fun a ha b hb => loopOperators_commutator ha hb
  obtain ⟨U, hU, htop⟩ := Module.End.exists_fg_sup_map₂_eq_top (R := coefficientRing n J)
    (M := familyModule (⨂[ℂ] i, H i) n J) (𝓛 := loopOperators ρ hρ n J) (A := A) (B := B)
    (V := V') hcomm hA hB hS hnil hQ hQS hdec hV hBV hgen
  exact ⟨U, hU, top_unique (htop.ge.trans (sup_le_sup_right hAX _))⟩

/-- **Coinvariants in families.**  Finitely many vectors span the coinvariants at every point,
with coefficients of class `C^n`, and have a reduction. -/
theorem exists_isReduction_relationFamilies [Module.Finite ℂ g]
    (hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i))
    {V : ∀ i, Submodule ℂ (H i)} (hV : ∀ i, (V i).FG)
    (hstab : ∀ i, ∀ c : LaurentSeries ℂ, (∀ k < 0, c.coeff k = 0) → ∀ x : g, ∀ v ∈ V i,
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ V i)
    (hgen : ∀ i, ∀ N : Submodule ℂ (H i), V i ≤ N → (∀ (c : LaurentSeries ℂ) (x : g), ∀ v ∈ N,
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ N) → N = ⊤)
    {Nil : Set g} (hspan : span ℂ Nil = ⊤)
    (hnil : ∀ i, ∀ x ∈ Nil, ∀ (k : ℕ) (v : H i), ∃ d,
      ((ρ i).toLieHom (AffineLaurent.loop hκ hκs
        (HahnSeries.single (-(k + 1 : ℤ)) (1 : ℂ) ⊗ₜ x)) ^ d) v = 0)
    {F : Type*} [Fintype F] {E : F → ι → LaurentSeries ℂ}
    (hE : ∀ a, E a ∈ InsertionData.monomialTuples ι)
    (hfam : ∀ p : ι × ℕ, ∃ c ∈ functionFamilies n J X, ∃ β : P → F → ℂ, ContDiffOn ℝ n β J ∧
      ∀ t ∈ J, c t - InsertionData.polarMonomial p - ∑ a, β t a • E a ∈
        InsertionData.powerTuples ι) :
    ∃ (r : ℕ) (U : Fin r → ⨂[ℂ] i, H i) (π : P → (⨂[ℂ] i, H i) →ₗ[ℂ] Fin r → ℂ),
      IsReduction n J (relationFamilies ρ n J X) U π := by
  classical
  set T := ⨂[ℂ] i, H i
  set R := coefficientRing (P := P) n J
  set M := familyModule T n J
  set A : Submodule R (Module.End R M) :=
    span R {f | ∃ c, c.1 ∈ functionFamilies n J X ∧ ∃ x, f = tupleOperatorFamily ρ hρ c x}
  set B : Submodule R (Module.End R M) :=
    span R (insert 1 {f | ∃ c, (∀ t, c.1 t ∈ InsertionData.powerTuples ι) ∧
      ∃ x, f = tupleOperatorFamily ρ hρ c x})
  set S : Set (Module.End R M) := Set.range fun p : ι × ℕ × Nil =>
    constOperator (loopMap ρ p.1 (HahnSeries.single (-(p.2.1 + 1 : ℤ)) (1 : ℂ)) p.2.2)
  let bg := Module.finBasis ℂ g
  set Fop : Submodule R (Module.End R M) := span R (Set.range
    fun p : F × Fin (Module.finrank ℂ g) => constOperator (tupleAction ρ (E p.1) (bg p.2)))
  have hA : A ≤ loopOperators ρ hρ n J :=
    span_le.2 (by rintro _ ⟨c, -, x, rfl⟩; exact tupleOperatorFamily_mem c x)
  have hB : B ≤ loopOperators ρ hρ n J := span_le.2 (by
    rintro _ (rfl | ⟨c, -, x, rfl⟩)
    exacts [subset_span (Set.mem_insert _ _), tupleOperatorFamily_mem c x])
  have hS : S ⊆ loopOperators ρ hρ n J :=
    Set.range_subset_iff.2 fun p => constOperator_loopMap_mem (hρ := hρ) _ _ _
  have hFS : Fop ≤ span R S :=
    span_le.2 <| Set.range_subset_iff.2 fun p => constOperator_tupleAction_mem_span hspan (hE p.1) _
  have hFfix : ∀ a x, constOperator (tupleAction ρ (E a) x) ∈ Fop := fun a => by
    suffices h : (⊤ : Submodule ℂ g) ≤
        (Fop.restrictScalars ℂ).comap (constOperator.comp (tupleAction ρ (E a))) from
      fun x => h (mem_top (x := x))
    rw [← bg.span_eq, span_le]
    rintro _ ⟨j, rfl⟩
    exact subset_span ⟨(a, j), rfl⟩
  have hnil' : ∀ f ∈ S, ∀ w : M, ∃ d, (f ^ d) w = 0 := by
    rintro _ ⟨⟨i, k, x⟩, rfl⟩ w
    exact exists_constOperator_pow_apply_eq_zero
      (exists_factorMap_pow_eq_zero (hnil i x x.2 k)) w
  have hdec : loopOperators ρ hρ n J ≤ A ⊔ B ⊔ Fop :=
    loopOperators_le_sup hfam (subset_span (Set.mem_insert _ _))
      (fun d hd x => subset_span ⟨d, hd, x, rfl⟩)
      (fun d hd x => subset_span (Set.mem_insert_of_mem _ ⟨d, hd, x, rfl⟩)) hFfix
  choose s hs using fun i => hV i
  set W₀ : Finset T := (Fintype.piFinset s).image (PiTensorProduct.tprod ℂ)
  have hW₀ : ∀ v : ∀ i, H i, (∀ i, v i ∈ V i) → PiTensorProduct.tprod ℂ v ∈ span ℂ (W₀ : Set T) :=
    fun v hv => tprod_mem_span_piFinset fun i => (hs i).symm ▸ hv i
  set V' : Submodule R M := span R (constFamily '' (W₀ : Set T))
  have hV'fg : V'.FG := fg_span (W₀.finite_toSet.image _)
  have hWV : span R (constFamily '' (span ℂ (W₀ : Set T) : Set T)) ≤ V' := span_le.2 <| by
    rintro _ ⟨u, hu, rfl⟩
    have h : span ℂ (W₀ : Set T) ≤ (V'.restrictScalars ℂ).comap constFamily :=
      span_le.2 fun u hu => subset_span ⟨u, hu, rfl⟩
    exact h hu
  have hV'W : V' ≤ span R (constFamily '' (span ℂ (W₀ : Set T) : Set T)) :=
    span_mono (Set.image_mono subset_span)
  have hW : ∀ c : {c : P → ι → LaurentSeries ℂ // ∀ i, IsSeriesFamily n J fun t => c t i},
      (∀ t, c.1 t ∈ InsertionData.powerTuples ι) → ∀ x t, ∀ u ∈ span ℂ (W₀ : Set T),
        tupleAction ρ (c.1 t) x u ∈ span ℂ (W₀ : Set T) := fun c hc x t u hu => by
    induction hu using span_induction with
    | mem u hu =>
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.1 hu
      rw [tupleAction_apply, LinearMap.sum_apply]
      refine sum_mem fun j _ => ?_
      rw [loopMap_apply, factorMap_tprod]
      refine hW₀ _ fun i' => ?_
      have hv' : ∀ i, v₀ i ∈ V i := fun i => hs i ▸ subset_span (Fintype.mem_piFinset.1 hv₀ i)
      rcases eq_or_ne i' j with rfl | h
      · rw [update_self]; exact hstab i' _ (hc t i') x _ (hv' i')
      · rw [update_of_ne h]; exact hv' i'
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact smul_mem _ r ha
  have hBV : ∀ f ∈ B, ∀ v ∈ V', f v ∈ V' := fun f hf v hv => by
    induction hf using span_induction with
    | mem f hf =>
      obtain rfl | ⟨c, hc, x, rfl⟩ := hf
      · exact hv
      · exact hWV (tupleOperatorFamily_apply_mem c x (hW c hc x) (hV'W hv))
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact smul_mem _ r ha
  have hgen' : ∀ N : Submodule R M, V' ≤ N →
      (∀ f ∈ loopOperators ρ hρ n J, ∀ w ∈ N, f w ∈ N) → N = ⊤ := fun N hVN hN =>
    eq_top_of_constFamily_mem hgen (fun v hv => hVN (hWV (subset_span ⟨_, hW₀ v hv, rfl⟩))) hN
  have hFop : Fop.FG := fg_span (Set.finite_range _)
  obtain ⟨U', hU', hUtop⟩ := exists_fg_sup_relationModule hA hB map₂_le_relationModule hS hnil'
    hFop hFS hdec hV'fg hBV hgen'
  obtain ⟨r, U, hU⟩ := exists_vectors_of_fg hU'
  refine exists_isReduction U fun u => ?_
  obtain ⟨f, hf, z, hz, hfz⟩ := mem_sup.1 (hUtop ▸ mem_top : constFamily u ∈ _)
  obtain ⟨b, hb, hbz⟩ := hU z hz
  refine ⟨b, hb, ?_⟩
  convert (show f.1 ∈ relationFamilies ρ n J X from hf) using 1
  funext t
  have h1 : f.1 t + z.1 t = u := congrFun (congrArg Subtype.val hfz) t
  rw [← congrFun hbz t, ← h1, add_sub_cancel_right]

end FarTopology.ConformalBlocks

end
