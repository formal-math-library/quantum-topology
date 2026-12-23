import Canon.Lemmas.Manifold.SuperPoint.MixedDegree
import Canon.Lemmas.Manifold.SuperPoint.OddTangentAlgebra
import Canon.Lemmas.Supergeometry.OddPathPoint

/-!
# The classifying homomorphisms of a map `S × ℝ^{0|1} → X`

A map `P : S × ℝ^{0|1} → X` gives homomorphisms from the functions on the odd tangent bundle over
an open set `V` of `X` to the functions on the preimage of `V` in `S`, natural in `V` and
respecting parity, taking a function `f` to the constant part of its pullback and `df` to the
coefficient of `θ`; they are unique as such.

## Main definitions

* `Supermanifold.OddPath.classify`: the homomorphisms.

## Main results

* `Supermanifold.OddPath.classify_restrict`, `Supermanifold.OddPath.classify_parity`: naturality.
* `Supermanifold.OddPath.classify_eq_const`, `Supermanifold.OddPath.classify_eq_coeff`: their
  values on functions and differentials.
* `Supermanifold.OddPath.eq_classify`: uniqueness.
-/

open TopologicalSpace Set Filter Manifold.SuperPoint
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A generated family is a finite sum of monomials at every universal point. -/
theorem exists_eq_sum_evalMonomial_universal {σ : M → CotangentExterior E}
    (hσ : σ ∈ oddTangentGenerated I M) :
    ∃ (κ : Type) (_ : Fintype κ) (deg : κ → ℕ) (f : κ → C^∞⟮I, M; ℝ⟯)
      (g : (s : κ) → Fin (deg s) → C^∞⟮I, M; ℝ⟯),
      ∀ y, σ y = ∑ s, evalMonomial (universalHom I y) (universalDer I y) (f s) (g s) := by
  induction hσ using Algebra.adjoin_induction with
  | mem σ hσ =>
    rcases hσ with ⟨f, rfl⟩ | ⟨g, rfl⟩
    · refine ⟨Fin 1, inferInstance, fun _ => 0, fun _ => f, fun _ a => a.elim0, fun y => ?_⟩
      simp [evalMonomial, universalHom_apply, scalarFamily]
    · refine ⟨Fin 1, inferInstance, fun _ => 1, fun _ => 1, fun _ _ => g, fun y => ?_⟩
      simp [evalMonomial, covectorFamily]
      rfl
  | algebraMap r =>
    refine ⟨Fin 1, inferInstance, fun _ => 0, fun _ => algebraMap ℝ _ r, fun _ a => a.elim0,
      fun y => ?_⟩
    simp [evalMonomial]
  | add σ τ _ _ h₁ h₂ =>
    obtain ⟨κ, _, deg, f, g, h⟩ := h₁
    obtain ⟨κ', _, deg', f', g', h'⟩ := h₂
    refine ⟨κ ⊕ κ', inferInstance, Sum.elim deg deg', Sum.elim f f',
      fun s => match s with
        | Sum.inl s => g s
        | Sum.inr s => g' s, fun y => ?_⟩
    rw [Pi.add_apply, h y, h' y, Fintype.sum_sum_type]
    rfl
  | mul σ τ _ _ h₁ h₂ =>
    obtain ⟨κ, _, deg, f, g, h⟩ := h₁
    obtain ⟨κ', _, deg', f', g', h'⟩ := h₂
    refine ⟨κ × κ', inferInstance, fun s => deg s.1 + deg' s.2, fun s => f s.1 * f' s.2,
      fun s => Fin.append (g s.1) (g' s.2), fun y => ?_⟩
    rw [Pi.mul_apply, h y, h' y, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      evalMonomial_mul_evalMonomial (commute_universalHom y) _ _ _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A homomorphism fixing the values of `φ` and changing the sign of those of `D` multiplies the
value of a monomial of degree `k` by `(-1)^k`. -/
theorem map_evalMonomial_of_neg {A : Type*} [Ring A] [Algebra ℝ A] (J : A →ₐ[ℝ] A)
    {φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A} {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A} (hφ : ∀ f, J (φ f) = φ f)
    (hD : ∀ g, J (D g) = -D g) {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (g : Fin k → C^∞⟮I, M; ℝ⟯) :
    J (evalMonomial φ D f g) = evalMonomial φ D (((-1 : ℝ) ^ k) • f) g := by
  have h : ∀ {k : ℕ} (g : Fin k → C^∞⟮I, M; ℝ⟯), J (List.ofFn fun a => D (g a)).prod =
      ((-1 : ℝ) ^ k) • (List.ofFn fun a => D (g a)).prod := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro g
      rw [List.ofFn_succ, List.prod_cons, map_mul, ih fun a => g a.succ, hD, pow_succ',
        mul_smul, neg_one_smul, mul_smul_comm, neg_mul, smul_neg]
  rw [evalMonomial, evalMonomial, map_mul, hφ, h, map_smul φ, mul_smul_comm, smul_mul_assoc]

end Manifold.SuperPoint

namespace Supermanifold.OddPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ X] [T2Space X]
  {S : Supermanifold.{u}} (P : OddPath I X S)

/-- `σ` represents the section `s` near the point `y`. -/
def Represents {V : Opens X} (s : oddTangentSections I V) (y : X) {κ : Type*} [Fintype κ]
    (deg : κ → ℕ) (f : κ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (g : (a : κ) → Fin (deg a) → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) : Prop :=
  ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ V,
    s.1 ⟨z, hz⟩ = ∑ a, evalMonomial (universalHom I z) (universalDer I z) (f a) (g a)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [T2Space X] in
/-- Every section has representatives near every point of its domain. -/
theorem exists_represents {V : Opens X} (s : oddTangentSections I V) {y : X} (hy : y ∈ V) :
    ∃ (κ : Type) (_ : Fintype κ) (deg : κ → ℕ) (f : κ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
      (g : (a : κ) → Fin (deg a) → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯), Represents s y deg f g := by
  obtain ⟨σ, hσ, hev⟩ := s.2 ⟨y, hy⟩
  obtain ⟨κ, hκ, deg, f, g, h⟩ := exists_eq_sum_evalMonomial_universal hσ
  refine ⟨κ, hκ, deg, f, g, ?_⟩
  have h2 : ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ V, s.1 ⟨z, hz⟩ = σ z := by
    have h3 := (V.isOpenEmbedding'.map_nhds_eq ⟨y, hy⟩).symm
    rw [h3, eventually_map]
    exact hev.mono fun z hz _ => hz
  exact h2.mono fun z hz hzV => (hz hzV).trans (h z)

/-- The representatives of a section all have the same value at a point of `S`. -/
theorem exists_value {V : Opens X} (s : oddTangentSections I V) {x₀ p : S.space}
    (hp : p ∈ S.chartDomain x₀) (hpV : P.toContinuousMap p ∈ V) :
    ∃ v : ExteriorAlgebra ℝ (Fin S.oddDim → ℝ), ∀ (κ : Type) [Fintype κ] (deg : κ → ℕ)
      (f : κ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (g : (a : κ) → Fin (deg a) → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      Represents s (P.toContinuousMap p) deg f g →
        v = ∑ a, evalMonomial (P.pointHom hp) (P.pointDer hp) (f a) (g a) := by
  obtain ⟨κ₀, _, deg₀, f₀, g₀, h₀⟩ := exists_represents s hpV
  refine ⟨∑ a, evalMonomial (P.pointHom hp) (P.pointDer hp) (f₀ a) (g₀ a),
    fun κ _ deg f g h => ?_⟩
  let G : (a : κ₀ ⊕ κ) → Fin (Sum.elim deg₀ deg a) → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ := fun a =>
    match a with
    | Sum.inl a => g₀ a
    | Sum.inr a => g a
  have key := sum_evalMonomial_eq_zero_of_universal
    (φ := P.pointHom hp) (D := P.pointDer hp) ker_augmentation_pow (P.algebraMapInv_pointHom hp)
    (P.pointDer_mul hp) (fun f g => P.commute_pointHom hp f _) (P.anticommute_pointDer hp)
    (Sum.elim deg₀ deg) (Sum.elim f₀ fun a => -f a) G (by
      filter_upwards [h₀, h, V.2.mem_nhds hpV] with z h1 h2 hz
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, G, evalMonomial, map_neg, neg_mul,
        Finset.sum_neg_distrib]
      exact add_neg_eq_zero.2 ((h1 hz).symm.trans (h2 hz)))
  rw [Fintype.sum_sum_type] at key
  simp only [Sum.elim_inl, Sum.elim_inr, G, evalMonomial, map_neg, neg_mul,
    Finset.sum_neg_distrib] at key
  exact add_neg_eq_zero.1 key

/-- The value of a section at a point of `S`, in the chart at `x₀`. -/
def classifyValue {V : Opens X} (s : oddTangentSections I V) {x₀ p : S.space}
    (hp : p ∈ S.chartDomain x₀) (hpV : P.toContinuousMap p ∈ V) :
    ExteriorAlgebra ℝ (Fin S.oddDim → ℝ) :=
  (P.exists_value s hp hpV).choose

variable {P}

/-- **The value is that of any representative.** -/
theorem classifyValue_eq {V : Opens X} {s : oddTangentSections I V} {x₀ p : S.space}
    (hp : p ∈ S.chartDomain x₀) (hpV : P.toContinuousMap p ∈ V) {κ : Type} [Fintype κ]
    {deg : κ → ℕ} {f : κ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯}
    {g : (a : κ) → Fin (deg a) → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯}
    (h : Represents s (P.toContinuousMap p) deg f g) :
    P.classifyValue s hp hpV = ∑ a, evalMonomial (P.pointHom hp) (P.pointDer hp) (f a) (g a) :=
  (P.exists_value s hp hpV).choose_spec κ deg f g h

variable (P)

/-- The values of a section are, near each point, those of a function. -/
theorem existsUnique_classify {V : Opens X} (s : oddTangentSections I V) :
    ∃! a : S.functions (Opens.comap P.toContinuousMap V),
      ∀ x₀ q (hq : q ∈ S.chartDomain x₀) (hqV : q ∈ Opens.comap P.toContinuousMap V),
        S.chartEval x₀ hq hqV a = P.classifyValue s hq hqV := by
  refine S.existsUnique_chartEval _ _ fun p hpV => ?_
  obtain ⟨κ, _, deg, f, g, h⟩ := exists_represents s (show P.toContinuousMap p ∈ V from hpV)
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 h.eventually_nhds
  let U' : Opens X := ⟨U, hUo⟩ ⊓ V
  refine ⟨Opens.comap P.toContinuousMap U', fun q hq => hq.2,
    S.restrict le_top (∑ a, evalMonomial P.constGlobal P.coeffGlobal (f a) (g a)),
    ⟨hpU, hpV⟩, fun x₀ q hq hqU => ?_⟩
  rw [chartEval_restrict, classifyValue_eq hq hqU.2 (hU _ hqU.1), map_sum]
  exact Finset.sum_congr rfl fun a _ => map_evalMonomial _ _ _ _ _

/-- The function classified by a section. -/
def classifyFun {V : Opens X} (s : oddTangentSections I V) :
    S.functions (Opens.comap P.toContinuousMap V) :=
  (P.existsUnique_classify s).choose

/-- The values of the classified function. -/
theorem chartEval_classifyFun {V : Opens X} (s : oddTangentSections I V) {x₀ q : S.space}
    (hq : q ∈ S.chartDomain x₀) (hqV : q ∈ Opens.comap P.toContinuousMap V) :
    S.chartEval x₀ hq hqV (P.classifyFun s) = P.classifyValue s hq hqV :=
  (P.existsUnique_classify s).choose_spec.1 x₀ q hq hqV

/-- The classified function is additive. -/
theorem classifyFun_add {V : Opens X} (s t : oddTangentSections I V) :
    P.classifyFun (s + t) = P.classifyFun s + P.classifyFun t := by
  refine S.ext_chartEval fun x₀ q hq hqV => ?_
  rw [map_add, chartEval_classifyFun, chartEval_classifyFun, chartEval_classifyFun]
  obtain ⟨κ, _, deg, f, g, h⟩ := exists_represents s (show P.toContinuousMap q ∈ V from hqV)
  obtain ⟨κ', _, deg', f', g', h'⟩ := exists_represents t (show P.toContinuousMap q ∈ V from hqV)
  let G : (a : κ ⊕ κ') → Fin (Sum.elim deg deg' a) → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ := fun a =>
    match a with
    | Sum.inl a => g a
    | Sum.inr a => g' a
  have hsum : Represents (s + t) (P.toContinuousMap q) (Sum.elim deg deg') (Sum.elim f f') G := by
    filter_upwards [h, h'] with z h1 h2 hz
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (h1 hz) (h2 hz)
  rw [classifyValue_eq hq hqV h, classifyValue_eq hq hqV h', classifyValue_eq hq hqV hsum,
    Fintype.sum_sum_type]
  rfl

/-- The classified function is multiplicative. -/
theorem classifyFun_mul {V : Opens X} (s t : oddTangentSections I V) :
    P.classifyFun (s * t) = P.classifyFun s * P.classifyFun t := by
  refine S.ext_chartEval fun x₀ q hq hqV => ?_
  rw [map_mul, chartEval_classifyFun, chartEval_classifyFun, chartEval_classifyFun]
  obtain ⟨κ, _, deg, f, g, h⟩ := exists_represents s (show P.toContinuousMap q ∈ V from hqV)
  obtain ⟨κ', _, deg', f', g', h'⟩ := exists_represents t (show P.toContinuousMap q ∈ V from hqV)
  have hmul : Represents (s * t) (P.toContinuousMap q) (fun a : κ × κ' => deg a.1 + deg' a.2)
      (fun a => f a.1 * f' a.2) (fun a => Fin.append (g a.1) (g' a.2)) := by
    filter_upwards [h, h'] with z h1 h2 hz
    refine (congrArg₂ (· * ·) (h1 hz) (h2 hz)).trans ?_
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      evalMonomial_mul_evalMonomial (commute_universalHom z) _ _ _ _
  rw [classifyValue_eq hq hqV h, classifyValue_eq hq hqV h', classifyValue_eq hq hqV hmul,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    (evalMonomial_mul_evalMonomial (fun f g => P.commute_pointHom hq f _) _ _ _ _).symm

/-- The classified function of a constant. -/
theorem classifyFun_algebraMap {V : Opens X} (r : ℝ) :
    P.classifyFun (algebraMap ℝ (oddTangentSections I V) r) = algebraMap ℝ _ r := by
  refine S.ext_chartEval fun x₀ q hq hqV => ?_
  have h : Represents (algebraMap ℝ (oddTangentSections I V) r) (P.toContinuousMap q)
      (fun _ : Fin 1 => 0) (fun _ => algebraMap ℝ _ r) (fun _ a => a.elim0) := by
    refine Eventually.of_forall fun z hz => ?_
    simp [evalMonomial]
  rw [AlgHom.commutes, chartEval_classifyFun, classifyValue_eq hq hqV h]
  simp [evalMonomial]

/-- **The classifying homomorphism** over an open set of `X`. -/
def classify (V : Opens X) :
    oddTangentSections I V →ₐ[ℝ] S.functions (Opens.comap P.toContinuousMap V) where
  toFun := P.classifyFun
  map_one' := by simpa using P.classifyFun_algebraMap (V := V) 1
  map_mul' := P.classifyFun_mul
  map_zero' := by simpa using P.classifyFun_algebraMap (V := V) 0
  map_add' := P.classifyFun_add
  commutes' := P.classifyFun_algebraMap

/-- The values of the classifying homomorphism are those of any representative. -/
theorem chartEval_classify {V : Opens X} {s : oddTangentSections I V} {x₀ q : S.space}
    (hq : q ∈ S.chartDomain x₀) (hqV : q ∈ Opens.comap P.toContinuousMap V) {κ : Type} [Fintype κ]
    {deg : κ → ℕ} {f : κ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯}
    {g : (a : κ) → Fin (deg a) → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯}
    (h : Represents s (P.toContinuousMap q) deg f g) :
    S.chartEval x₀ hq hqV (P.classify V s) =
      ∑ a, evalMonomial (P.pointHom hq) (P.pointDer hq) (f a) (g a) :=
  (P.chartEval_classifyFun s hq hqV).trans (classifyValue_eq hq hqV h)

/-- **Classifying commutes with restriction.** -/
theorem classify_restrict {U V : Opens X} (hUV : U ≤ V) (s : oddTangentSections I V) :
    P.classify U (oddTangentRestrict hUV s) =
      S.restrict (OrderHomClass.mono (Opens.comap P.toContinuousMap) hUV) (P.classify V s) := by
  refine S.ext_chartEval fun x₀ q hq hqU => ?_
  obtain ⟨κ, _, deg, f, g, h⟩ := exists_represents s
    (show P.toContinuousMap q ∈ V from hUV hqU)
  have h' : Represents (oddTangentRestrict hUV s) (P.toContinuousMap q) deg f g :=
    h.mono fun z hz hzU => hz (hUV hzU)
  rw [chartEval_restrict, P.chartEval_classify hq hqU h', P.chartEval_classify hq _ h]

/-- **Classifying respects parity.** -/
theorem classify_parity {V : Opens X} (s : oddTangentSections I V) :
    P.classify V (oddTangentParity V s) = (S.functions _).parity (P.classify V s) := by
  refine S.ext_chartEval fun x₀ q hq hqV => ?_
  obtain ⟨κ, _, deg, f, g, h⟩ := exists_represents s (show P.toContinuousMap q ∈ V from hqV)
  have hu : ∀ (z : X) (b : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      CliffordAlgebra.involute (universalHom I z b) = universalHom I z b ∧
      CliffordAlgebra.involute (universalDer I z b) = -universalDer I z b := fun z b =>
    ⟨AlgHom.commutes _ _, CliffordAlgebra.involute_ι _⟩
  have h' : Represents (oddTangentParity V s) (P.toContinuousMap q) deg
      (fun a => ((-1 : ℝ) ^ deg a) • f a) g := by
    filter_upwards [h] with z hz hzV
    refine (congrArg CliffordAlgebra.involute (hz hzV)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ =>
      map_evalMonomial_of_neg _ (fun b => (hu z b).1) (fun b => (hu z b).2) _ _
  rw [chartEval_parity, P.chartEval_classify hq hqV h', P.chartEval_classify hq hqV h, map_sum]
  refine Finset.sum_congr rfl fun a _ => (map_evalMonomial_of_neg _ (fun b => ?_) (fun b => ?_)
    _ _).symm
  · show CliffordAlgebra.involute (S.chartEval x₀ hq _ (P.constGlobal b)) =
      S.chartEval x₀ hq _ (P.constGlobal b)
    rw [← chartEval_parity, parity_constGlobal]
  · show CliffordAlgebra.involute (S.chartEval x₀ hq _ (P.coeffGlobal b)) =
      -S.chartEval x₀ hq _ (P.coeffGlobal b)
    rw [← chartEval_parity, parity_coeffGlobal, map_neg]

/-- **A function goes to the constant part of its pullback.** -/
theorem classify_eq_const {V : Opens X} (f : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯) (s : oddTangentSections I V)
    (h : ∀ y : V, ∃ F : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯, ∀ᶠ z in 𝓝 y, f z = F z.1 ∧
      s.1 z = scalarFamily F z.1) :
    P.classify V s = (P.pullback V f).const := by
  refine S.ext_chartEval fun x₀ q hq hqV => ?_
  obtain ⟨F, hF⟩ := h ⟨P.toContinuousMap q, hqV⟩
  have hF' : ∀ᶠ z in 𝓝 (P.toContinuousMap q), ∀ hz : z ∈ V, f ⟨z, hz⟩ = F z ∧
      s.1 ⟨z, hz⟩ = scalarFamily F z := by
    have h3 := (V.isOpenEmbedding'.map_nhds_eq ⟨P.toContinuousMap q, hqV⟩).symm
    rw [h3, eventually_map]
    exact hF.mono fun z hz _ => hz
  obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 hF'
  have hr : Represents s (P.toContinuousMap q) (fun _ : Fin 1 => 0) (fun _ => F)
      (fun _ a => a.elim0) := by
    filter_upwards [hF'] with z hz hzV
    rw [(hz hzV).2]
    simp [evalMonomial, universalHom_apply, scalarFamily]
  rw [P.chartEval_classify hq hqV hr, (P.chartEval_pullback hq hqV f F
    (W := ⟨U, hUo⟩ ⊓ V) ⟨hqU, hqV⟩ inf_le_right fun y => (hU y.1 y.2.1 y.2.2).1).1]
  simp [evalMonomial]

/-- **A differential goes to the coefficient of `θ` in the pullback.** -/
theorem classify_eq_coeff {V : Opens X} (f : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯) (s : oddTangentSections I V)
    (h : ∀ y : V, ∃ F : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯, ∀ᶠ z in 𝓝 y, f z = F z.1 ∧
      s.1 z = covectorFamily I F z.1) :
    P.classify V s = (P.pullback V f).coeff := by
  refine S.ext_chartEval fun x₀ q hq hqV => ?_
  obtain ⟨F, hF⟩ := h ⟨P.toContinuousMap q, hqV⟩
  have hF' : ∀ᶠ z in 𝓝 (P.toContinuousMap q), ∀ hz : z ∈ V, f ⟨z, hz⟩ = F z ∧
      s.1 ⟨z, hz⟩ = covectorFamily I F z := by
    have h3 := (V.isOpenEmbedding'.map_nhds_eq ⟨P.toContinuousMap q, hqV⟩).symm
    rw [h3, eventually_map]
    exact hF.mono fun z hz _ => hz
  obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 hF'
  have hr : Represents s (P.toContinuousMap q) (fun _ : Fin 1 => 1) (fun _ => 1)
      (fun _ _ => F) := by
    filter_upwards [hF'] with z hz hzV
    rw [(hz hzV).2]
    simp [evalMonomial, covectorFamily]
    rfl
  rw [P.chartEval_classify hq hqV hr, (P.chartEval_pullback hq hqV f F
    (W := ⟨U, hUo⟩ ⊓ V) ⟨hqU, hqV⟩ inf_le_right fun y => (hU y.1 y.2.1 y.2.2).1).2]
  simp [evalMonomial]

/-- **Uniqueness**: natural homomorphisms which take global functions and their differentials to
the constant parts and coefficients of their pullbacks are the classifying ones. -/
theorem eq_classify
    (T : ∀ V : Opens X, oddTangentSections I V →ₐ[ℝ]
      S.functions (Opens.comap P.toContinuousMap V))
    (hres : ∀ {U V : Opens X} (hUV : U ≤ V) s, T U (oddTangentRestrict hUV s) =
      S.restrict (OrderHomClass.mono (Opens.comap P.toContinuousMap) hUV) (T V s))
    (hc : ∀ V (F : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      T V ⟨_, comp_val_mem_oddTangentSections V (scalarFamily_mem (I := I) F)⟩ =
        S.restrict le_top (P.constGlobal F))
    (hd : ∀ V (F : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      T V ⟨_, comp_val_mem_oddTangentSections V (covectorFamily_mem (I := I) F)⟩ =
        S.restrict le_top (P.coeffGlobal F))
    (V : Opens X) (s : oddTangentSections I V) : T V s = P.classify V s := by
  refine S.ext_chartEval fun x₀ q hq hqV => ?_
  obtain ⟨κ, _, deg, f, g, h⟩ := exists_represents s (show P.toContinuousMap q ∈ V from hqV)
  obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 h
  let W : Opens X := ⟨U, hUo⟩ ⊓ V
  have hWV : W ≤ V := inf_le_right
  have hqW : q ∈ Opens.comap P.toContinuousMap W := ⟨hqU, hqV⟩
  let φW : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] oddTangentSections I W :=
    { toFun := fun F => ⟨_, comp_val_mem_oddTangentSections W (scalarFamily_mem (I := I) F)⟩
      map_one' := Subtype.ext (funext fun _ => map_one (algebraMap ℝ _))
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul (algebraMap ℝ _) _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero (algebraMap ℝ _))
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add (algebraMap ℝ _) _ _)
      commutes' := fun _ => rfl }
  let DW : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ] oddTangentSections I W :=
    { toFun := fun F => ⟨_, comp_val_mem_oddTangentSections W (covectorFamily_mem (I := I) F)⟩
      map_add' := fun F G => Subtype.ext (funext fun z => map_add (universalDer I z.1) F G)
      map_smul' := fun r F => Subtype.ext (funext fun z => map_smul (universalDer I z.1) r F) }
  have hs : oddTangentRestrict hWV s = ∑ a, evalMonomial φW DW (f a) (g a) := by
    refine Subtype.ext (funext fun z => ?_)
    refine (hU z.1 z.2.1 z.2.2).trans ?_
    let ev : oddTangentSections I W →ₐ[ℝ] CotangentExterior E :=
      (Pi.evalAlgHom ℝ (fun _ : W => CotangentExterior E) z).comp (Subalgebra.val _)
    show _ = ev (∑ a, evalMonomial φW DW (f a) (g a))
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => (map_evalMonomial ev φW DW _ _).symm
  have e : S.chartEval x₀ hq hqV (T V s) = S.chartEval x₀ hq hqW (T W (oddTangentRestrict hWV s)) :=
    by rw [hres hWV s, chartEval_restrict]
  rw [e, hs, map_sum, map_sum, P.chartEval_classify hq hqV h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_evalMonomial, map_evalMonomial]
  congr 1
  · refine AlgHom.ext fun F => ?_
    show S.chartEval x₀ hq hqW (T W (φW F)) = _
    rw [show T W (φW F) = S.restrict le_top (P.constGlobal F) from hc W F, chartEval_restrict]
    rfl
  · refine LinearMap.ext fun F => ?_
    show S.chartEval x₀ hq hqW (T W (DW F)) = _
    rw [show T W (DW F) = S.restrict le_top (P.coeffGlobal F) from hd W F, chartEval_restrict]
    rfl

end Supermanifold.OddPath

end
