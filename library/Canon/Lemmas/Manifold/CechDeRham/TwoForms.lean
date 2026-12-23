/-
Closed two-forms are the forms of cocycles, up to exact forms.
-/
import Canon.Lemmas.Manifold.CechDeRham.Primitives
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.SingularCohomology.SmallCocycle
import Mathlib.Tactic.LinearCombination

/-!
# The forms of singular cocycles

For a singular cochain on a retract and a fine partition of unity the form of its values on the
straight simplices of the centres is a differential form; coboundaries give exact forms, and
every closed two-form is the form of a singular cocycle up to an exact form, for every fine
partition.

## Main definitions

* `CechDeRham.Retract.form`: the form of a singular cochain.

## Main results

* `CechDeRham.exists_eq_extDeriv_sub_cochainForm`: the algebra of local primitives.
* `CechDeRham.Retract.exists_cocycle`: every closed two-form comes from a cocycle.
* `CechDeRham.Retract.form_singularCoboundary`: coboundaries give exact forms.
-/

open Set Finset Metric CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham

open Manifold

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Type*} [Fintype A] {ρ : A → M → ℝ}

/-- The wedge of a differential with a one-form. -/
theorem diffWedge_one_apply (f : M → ℝ) (a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    diffWedge I f a x v =
      differential I f x ![v 0] * a x ![v 1] - differential I f x ![v 1] * a x ![v 0] := by
  have h0 : (0 : Fin 2).removeNth v = ![v 1] := by funext i; fin_cases i; rfl
  have h1 : (1 : Fin 2).removeNth v = ![v 0] := by funext i; fin_cases i; rfl
  rw [diffWedge_apply, Fin.sum_univ_two, h0, h1]
  simp [sub_eq_add_neg]

/-- The wedge of a differential with the constant function one. -/
theorem diffWedge_functionForm_one (f : M → ℝ) :
    diffWedge I f (functionForm I fun _ : M => (1 : ℝ)) = differential I f := by
  funext y
  ext v
  have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
  rw [diffWedge_apply, hv]
  simp [functionForm]

/-- The value of the form of a cochain of degree two. -/
theorem cochainForm_two_apply (c : (Fin 3 → A) → ℝ) (x : M) (v : Fin 2 → TangentSpace I x) :
    cochainForm I ρ 2 c x v = ∑ a, ∑ b, ∑ e, c ![a, b, e] * (ρ a x *
      (differential I (ρ b) x ![v 0] * differential I (ρ e) x ![v 1] -
        differential I (ρ b) x ![v 1] * differential I (ρ e) x ![v 0])) := by
  have h0 : ∀ a b e : A, (Fin.cons a (Fin.cons b (Fin.cons e ![])) : Fin 3 → A) = ![a, b, e] :=
    fun a b e => rfl
  simp only [cochainForm, tupleForm, diffWedge_smul, diffWedge_functionForm_one,
    Finset.sum_apply, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    diffWedge_one_apply, Pi.smul_apply, smul_eq_mul, h0, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun e _ => by ring

/-- The differentials of a partition add up to zero. -/
theorem IsPartition.sum_differential (hρ : IsPartition I ρ) (x : M) (w : TangentSpace I x) :
    ∑ b, differential I (ρ b) x ![w] = 0 := by
  have h := differential_sum (I := I) univ fun b _ => hρ.smooth b
  rw [hρ.sum_eq_const, differential_const] at h
  rw [← ContinuousAlternatingMap.sum_apply, ← Finset.sum_apply, ← h]
  rfl

omit [IsManifold I ∞ M] [Fintype A] in
/-- A product with a member of the family vanishes off its support. -/
theorem mul_eq_of_mem_tsupport {a : A} {x : M} {u w : ℝ} (h : x ∈ tsupport (ρ a) → u = w) :
    ρ a x * u = ρ a x * w := by
  by_cases ha : x ∈ tsupport (ρ a)
  · rw [h ha]
  · simp [image_eq_zero_of_notMem_tsupport ha]

omit [Fintype A] in
/-- A product with a differential of the family vanishes off its support. -/
theorem differential_mul_eq_of_mem_tsupport {a : A} {x : M} (v : TangentSpace I x) {u w : ℝ}
    (h : x ∈ tsupport (ρ a) → u = w) :
    differential I (ρ a) x ![v] * u = differential I (ρ a) x ![v] * w := by
  by_cases ha : x ∈ tsupport (ρ a)
  · rw [h ha]
  · simp [differential_eq_zero ha]

/-- **A form with local primitives whose differences have potentials is minus the form of the
cocycle of the potentials, up to an exact form.** -/
theorem exists_eq_extDeriv_sub_cochainForm (hρ : IsPartition I ρ)
    {α : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {θ : A → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} {f : A → A → M → ℝ}
    {c : (Fin 3 → A) → ℝ} (hθs : ∀ a, IsSmoothForm I (θ a))
    (hfs : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f a b))
    (hθ : ∀ a x, x ∈ tsupport (ρ a) → Manifold.extDeriv I (θ a) x = α x)
    (hf : ∀ a b x, x ∈ tsupport (ρ a) → x ∈ tsupport (ρ b) →
      differential I (f a b) x = θ b x - θ a x)
    (hc : ∀ a b e x, x ∈ tsupport (ρ a) → x ∈ tsupport (ρ b) → x ∈ tsupport (ρ e) →
      c ![a, b, e] = f b e x - f a e x + f a b x) :
    ∃ γ, IsSmoothForm I γ ∧ α = Manifold.extDeriv I γ - cochainForm I ρ 2 c := by
  classical
  set T₁ : A → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ := fun b x => ρ b x • θ b x with hT₁
  set T₂ : A × A → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
    fun q x => (ρ q.1 x * f q.1 q.2 x) • differential I (ρ q.2) x with hT₂
  have h1 : ∀ b, IsSmoothForm I (T₁ b) := fun b => (hθs b).fun_smul (hρ.smooth b)
  have hprod : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => ρ a x * f a b x :=
    fun a b => (hρ.smooth a).mul (hfs a b)
  have h2 : ∀ q, IsSmoothForm I (T₂ q) := fun q =>
    (isSmoothForm_differential (hρ.smooth q.2)).fun_smul (hprod q.1 q.2)
  refine ⟨(∑ b, T₁ b) + ∑ q, T₂ q,
    (isSmoothForm_sum univ fun b _ => h1 b).add (isSmoothForm_sum univ fun q _ => h2 q), ?_⟩
  funext x
  ext v
  rw [Manifold.extDeriv_add (isSmoothForm_sum univ fun b _ => h1 b)
    (isSmoothForm_sum univ fun q _ => h2 q), extDeriv_sum univ fun b _ => h1 b,
    extDeriv_sum univ fun q _ => h2 q, Fintype.sum_prod_type]
  have e1 : ∀ b, Manifold.extDeriv I (T₁ b) = diffWedge I (ρ b) (θ b) +
      fun y => ρ b y • Manifold.extDeriv I (θ b) y := fun b => extDeriv_fun_smul (hρ.smooth b) (hθs b)
  have e2 : ∀ a b, Manifold.extDeriv I (T₂ (a, b)) =
      diffWedge I (fun y => ρ a y * f a b y) (differential I (ρ b)) := fun a b => by
    rw [hT₂, extDeriv_fun_smul (hprod a b) (isSmoothForm_differential (hρ.smooth b))]
    have : Manifold.extDeriv I (differential I (ρ b)) = 0 :=
      extDeriv_extDeriv (isSmoothForm_functionForm (hρ.smooth b))
    rw [this]
    simp [diffWedge]
    rfl
  simp only [e1, e2, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, diffWedge_one_apply,
    smul_eq_mul,
    differential_mul (fun y => (hρ.smooth _).mdifferentiable (by simp) y)
      (fun y => (hfs _ _).mdifferentiable (by simp) y)]
  set R : A → TangentSpace I x → ℝ := fun b w => differential I (ρ b) x ![w] with hR
  set T : A → TangentSpace I x → ℝ := fun b w => θ b x ![w] with hT
  rw [cochainForm_two_apply]
  have eR : ∀ b w, differential I (ρ b) x ![w] = R b w := fun _ _ => rfl
  have eT : ∀ b w, θ b x ![w] = T b w := fun _ _ => rfl
  simp only [eR, eT]
  have hR0 : ∀ w, ∑ b, R b w = 0 := fun w => hρ.sum_differential x w
  have hρ1 : ∑ b, ρ b x = 1 := hρ.sum_eq x
  -- the potentials
  have hF : ∀ a b w, ρ a x * (differential I (f a b) x ![w] * R b (v 1)) =
      ρ a x * ((T b w - T a w) * R b (v 1)) ∧
      ρ a x * (differential I (f a b) x ![w] * R b (v 0)) =
        ρ a x * ((T b w - T a w) * R b (v 0)) := by
    intro a b w
    refine ⟨mul_eq_of_mem_tsupport fun ha => ?_, mul_eq_of_mem_tsupport fun ha => ?_⟩ <;>
      · rw [mul_comm _ (R b _), mul_comm _ (R b _)]
        exact differential_mul_eq_of_mem_tsupport _ fun hb => by
          rw [hf a b x ha hb]
          rfl
  -- the cocycle
  have hC : ∀ a b e, c ![a, b, e] * (ρ a x * (R b (v 0) * R e (v 1) - R b (v 1) * R e (v 0))) =
      (f b e x - f a e x + f a b x) *
        (ρ a x * (R b (v 0) * R e (v 1) - R b (v 1) * R e (v 0))) := by
    intro a b e
    by_cases h : x ∈ tsupport (ρ a) ∧ x ∈ tsupport (ρ b) ∧ x ∈ tsupport (ρ e)
    · rw [hc a b e x h.1 h.2.1 h.2.2]
    · rcases not_and_or.1 h with h' | h'
      · simp [image_eq_zero_of_notMem_tsupport h']
      rcases not_and_or.1 h' with h'' | h'' <;> simp [hR, differential_eq_zero h'']
  -- the sums
  have s1 : ∑ a, ∑ b, ∑ e, f a e x * (ρ a x * (R b (v 0) * R e (v 1) - R b (v 1) * R e (v 0))) =
      0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hR0]
    ring
  have s2 : ∑ a, ∑ b, ∑ e, f a b x * (ρ a x * (R b (v 0) * R e (v 1) - R b (v 1) * R e (v 0))) =
      0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hR0]
    ring
  have s3 : ∑ a, ∑ b, ∑ e, f b e x * (ρ a x * (R b (v 0) * R e (v 1) - R b (v 1) * R e (v 0))) =
      ∑ b, ∑ e, f b e x * (R b (v 0) * R e (v 1) - R b (v 1) * R e (v 0)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, hρ1, one_mul]
  have hWc : ∑ a, ∑ b, ∑ e, c ![a, b, e] *
        (ρ a x * (R b (v 0) * R e (v 1) - R b (v 1) * R e (v 0))) =
      ∑ b, ∑ e, f b e x * (R b (v 0) * R e (v 1) - R b (v 1) * R e (v 0)) := by
    simp only [hC, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, s1, s2, s3]
    ring
  have hmid : ∀ b, ∑ a, (ρ a x * ((T b (v 0) - T a (v 0)) * R b (v 1)) -
      ρ a x * ((T b (v 1) - T a (v 1)) * R b (v 0))) =
      (T b (v 0) * R b (v 1) - T b (v 1) * R b (v 0)) -
        ((∑ a, ρ a x * T a (v 0)) * R b (v 1) - (∑ a, ρ a x * T a (v 1)) * R b (v 0)) := by
    intro b
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_assoc, hρ1,
      one_mul]
    ring
  have hD : ∑ b, ρ b x * Manifold.extDeriv I (θ b) x v = α x v := by
    have : ∀ b, ρ b x * Manifold.extDeriv I (θ b) x v = ρ b x * α x v := fun b =>
      mul_eq_of_mem_tsupport fun hb => by rw [hθ b x hb]
    simp only [this, ← Finset.sum_mul, hρ1, one_mul]
  have hexp : ∀ a b, (ρ a x * differential I (f a b) x ![v 0] + f a b x * R a (v 0)) * R b (v 1) -
      (ρ a x * differential I (f a b) x ![v 1] + f a b x * R a (v 1)) * R b (v 0) =
      (ρ a x * ((T b (v 0) - T a (v 0)) * R b (v 1)) -
        ρ a x * ((T b (v 1) - T a (v 1)) * R b (v 0))) +
        f a b x * (R a (v 0) * R b (v 1) - R a (v 1) * R b (v 0)) := fun a b => by
    linear_combination (hF a b (v 0)).1 - (hF a b (v 1)).2
  simp only [hexp, hWc, Finset.sum_add_distrib, hD]
  rw [Finset.sum_comm (f := fun a b => ρ a x * ((T b (v 0) - T a (v 0)) * R b (v 1)) -
    ρ a x * ((T b (v 1) - T a (v 1)) * R b (v 0)))]
  simp only [hmid, Finset.sum_sub_distrib, ← Finset.mul_sum, hR0]
  simp only [hR, hT, mul_comm]
  ring

end Algebra

namespace Retract

variable {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (R : Retract n M) {A : Type*} [Fintype A] (ρ : A → M → ℝ) (p : A → M)

/-- The form of a singular cochain for a partition of unity with centres. -/
def form (φ : singularCochain M ℝ k) : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ :=
  cochainForm (𝓡 n) ρ k fun a => R.pull φ (p ∘ a)

/-- The form is additive. -/
theorem form_add (φ ψ : singularCochain M ℝ k) :
    R.form ρ p (φ + ψ) = R.form ρ p φ + R.form ρ p ψ :=
  cochainForm_add _ _

/-- The form commutes with multiples. -/
theorem form_smul (t : ℝ) (φ : singularCochain M ℝ k) :
    R.form ρ p (t • φ) = t • R.form ρ p φ :=
  cochainForm_smul t _

variable {ρ p}

/-- The form of a cochain is smooth. -/
theorem isSmoothForm_form (hρ : IsPartition (𝓡 n) ρ) (φ : singularCochain M ℝ k) :
    IsSmoothForm (𝓡 n) (R.form ρ p φ) :=
  hρ.isSmoothForm_cochainForm _

variable {δ : ℝ} (hρ : IsPartition (𝓡 n) ρ)
  (hp : ∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < δ) (hδ : 2 * δ ≤ R.radius)
include hρ hp hδ

/-- **The form of a coboundary is exact.** -/
theorem form_singularCoboundary (χ : singularCochain M ℝ k) :
    R.form ρ p (singularCoboundary ℝ M ℝ k χ) = Manifold.extDeriv (𝓡 n) (R.form ρ p χ) := by
  rw [form, form, hρ.extDeriv_cochainForm]
  refine funext fun x => cochainForm_congr fun a ha => ?_
  exact (R.coboundary_pull χ ((near_of_mem_tsupport R hp ha).mono hδ)).symm

/-- The form of a cocycle is closed. -/
theorem extDeriv_form_eq_zero {φ : singularCochain M ℝ k}
    (hφ : singularCoboundary ℝ M ℝ k φ = 0) : Manifold.extDeriv (𝓡 n) (R.form ρ p φ) = 0 := by
  rw [← R.form_singularCoboundary hρ hp hδ, hφ]
  exact cochainForm_zero

end Retract

namespace Retract

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] (R : Retract n M)

/-- **A closed two-form has, on tuples of nearby points, a cocycle whose forms differ from it by
exact forms.** -/
theorem exists_tuple_cocycle {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) (hd : Manifold.extDeriv (𝓡 n) α = 0) :
    ∃ (δ : ℝ) (c : (Fin 3 → M) → ℝ), 0 < δ ∧
      (∀ v : Fin 4 → M, R.Near δ v → coboundary c v = 0) ∧
      ∀ (A : Type) [Fintype A] (ρ : A → M → ℝ) (p : A → M), IsPartition (𝓡 n) ρ →
        (∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < δ / 2) →
          ∃ γ, IsSmoothForm (𝓡 n) γ ∧
            α = cochainForm (𝓡 n) ρ 2 (fun a => c (p ∘ a)) + Manifold.extDeriv (𝓡 n) γ := by
  classical
  -- the radii
  have hr := R.radius_pos
  obtain ⟨s, hs, hsR, hsp⟩ := R.exists_forall_dist_proj (δ := R.radius / 4) (by linarith)
  obtain ⟨t, ht, htR, htp⟩ := R.exists_forall_dist_proj (δ := s / 4) (by linarith)
  set δ := min t (s / 4) with hδ
  have hδt : δ ≤ t := min_le_left _ _
  have hδs : δ ≤ s / 4 := min_le_right _ _
  have hδ0 : 0 < δ := lt_min ht (by linarith)
  -- the primitives and the potentials
  choose θ hθs hθ using fun q => R.exists_primitive hα q hr le_rfl fun z _ => congrFun hd _
  have hsub : ∀ q x, dist (R.emb x) (R.emb q) < R.radius / 2 → Manifold.extDeriv (𝓡 n) (θ q) x = α x :=
    fun q x hx => hθ q x (mem_ball.2 hx)
  have hpot : ∀ q q', dist (R.emb q) (R.emb q') < R.radius / 4 → ∃ f : M → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, dist (R.emb x) (R.emb q) < s / 2 →
        differential (𝓡 n) f x = θ q' x - θ q x := by
    intro q q' hqq
    obtain ⟨f, hf, hfd⟩ := R.exists_potential ((hθs q').sub (hθs q)) q hs hsR fun z hz => by
      have h1 := hsp q z hz
      have h2 : dist (R.emb (R.proj z)) (R.emb q') < R.radius / 2 :=
        (dist_triangle _ (R.emb q) _).trans_lt (by linarith)
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (θ q), Manifold.extDeriv_add (hθs q')
        ((hθs q).const_smul _), Manifold.extDeriv_smul, Pi.add_apply, Pi.smul_apply, hsub q' _ h2,
        hsub q _ (h1.trans (by linarith)), neg_one_smul, add_neg_cancel]
    exact ⟨f, hf, fun x hx => hfd x (mem_ball.2 hx)⟩
  have hpot' : ∀ q q', ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      (dist (R.emb q) (R.emb q') < R.radius / 4 → ∀ x, dist (R.emb x) (R.emb q) < s / 2 →
        differential (𝓡 n) f x = θ q' x - θ q x) := by
    intro q q'
    by_cases h : dist (R.emb q) (R.emb q') < R.radius / 4
    · obtain ⟨f, hf, hfd⟩ := hpot q q' h
      exact ⟨f, hf, fun _ => hfd⟩
    · exact ⟨fun _ => 0, contMDiff_const, fun h' => absurd h' h⟩
  choose f hfs hf using hpot'
  set F : M → M → M → M → ℝ := fun q q' q'' x => f q' q'' x - f q q'' x + f q q' x with hF
  -- the values are constant near the first point
  have hconst : ∀ (v : Fin 3 → M), R.Near δ v → ∀ x, dist (R.emb x) (R.emb (v 0)) < t →
      F (v 0) (v 1) (v 2) x = F (v 0) (v 1) (v 2) (v 0) := by
    intro v hv x hx
    have hF' : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F (v 0) (v 1) (v 2)) :=
      ((hfs _ _).sub (hfs _ _)).add (hfs _ _)
    refine R.apply_eq_of_differential_eq_zero hF' htR (fun z hz => ?_) (mem_ball.2 hx)
    have h0 : dist (R.emb (R.proj z)) (R.emb (v 0)) < s / 4 := htp _ z hz
    have h1 : dist (R.emb (R.proj z)) (R.emb (v 1)) < s / 2 :=
      (dist_triangle _ (R.emb (v 0)) _).trans_lt (by linarith [hv 0 1])
    have hR4 : δ ≤ R.radius / 4 := by linarith
    have e12 := hf (v 1) (v 2) ((hv 1 2).trans_le hR4) _ h1
    have e02 := hf (v 0) (v 2) ((hv 0 2).trans_le hR4) (R.proj z) (h0.trans (by linarith))
    have e01 := hf (v 0) (v 1) ((hv 0 1).trans_le hR4) (R.proj z) (h0.trans (by linarith))
    have hfun : functionForm (𝓡 n) (F (v 0) (v 1) (v 2)) = functionForm (𝓡 n) (f (v 1) (v 2)) +
        ((-1 : ℝ) • functionForm (𝓡 n) (f (v 0) (v 2)) +
          functionForm (𝓡 n) (f (v 0) (v 1))) := by
      funext x
      ext u
      simp [functionForm, hF]
      ring
    have hsm : ∀ a b, IsSmoothForm (𝓡 n) (functionForm (𝓡 n) (f a b)) :=
      fun a b => isSmoothForm_functionForm (hfs a b)
    rw [differential, hfun, Manifold.extDeriv_add (hsm _ _) (((hsm _ _).const_smul _).add (hsm _ _)),
      Manifold.extDeriv_add ((hsm _ _).const_smul _) (hsm _ _), Manifold.extDeriv_smul]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [show Manifold.extDeriv (𝓡 n) (functionForm (𝓡 n) (f (v 1) (v 2))) (R.proj z) = _ from e12,
      show Manifold.extDeriv (𝓡 n) (functionForm (𝓡 n) (f (v 0) (v 2))) (R.proj z) = _ from e02,
      show Manifold.extDeriv (𝓡 n) (functionForm (𝓡 n) (f (v 0) (v 1))) (R.proj z) = _ from e01,
      neg_one_smul]
    abel
  set c : (Fin 3 → M) → ℝ := fun v => -F (v 0) (v 1) (v 2) (v 0) with hc
  refine ⟨δ, c, hδ0, fun v hv => ?_, fun A _ ρ p hρ hp => ?_⟩
  · have h := hconst ![v 1, v 2, v 3]
      (fun i j => by fin_cases i <;> fin_cases j <;> exact hv _ _) (v 0)
      (by simpa using (hv 0 1).trans_le hδt)
    simp only [coboundary, hc]
    rw [Fin.sum_univ_succ, Fin.sum_univ_three]
    simp [Fin.removeNth, Fin.succAbove, hF] at h ⊢
    linear_combination h
  · obtain ⟨γ, hγ, hα'⟩ := exists_eq_extDeriv_sub_cochainForm hρ (α := α)
      (θ := fun a => θ (p a)) (f := fun a b => f (p a) (p b)) (c := fun a => -c (p ∘ a))
      (fun a => hθs _) (fun a b => hfs _ _)
      (fun a x ha => hsub _ x ((hp a x ha).trans (by linarith)))
      (fun a b x ha hb => hf _ _ ((dist_triangle_left _ _ (R.emb x)).trans_lt
        (by linarith [hp a x ha, hp b x hb])) x ((hp a x ha).trans (by linarith)))
      (fun a b e x ha hb he => by
        have hx : ∀ i : Fin 3, x ∈ tsupport (ρ (![a, b, e] i)) := fun i => by
          fin_cases i <;> assumption
        have hv : R.Near δ (p ∘ ![a, b, e]) :=
          (near_of_mem_tsupport R hp hx).mono (by linarith)
        have := hconst (p ∘ ![a, b, e]) hv x ((hp a x ha).trans_le (by linarith))
        simp [hc, hF] at this ⊢
        linarith)
    refine ⟨γ, hγ, hα'.trans ?_⟩
    rw [show (fun a : Fin 3 → A => -c (p ∘ a)) = (-1 : ℝ) • fun a => c (p ∘ a) from
      funext fun a => by simp, cochainForm_smul]
    funext x
    ext u
    simp
    ring

/-- **Every closed two-form is the form of a singular cocycle up to an exact form, for every fine
partition.** -/
theorem exists_cocycle {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) (hd : Manifold.extDeriv (𝓡 n) α = 0) :
    ∃ (φ : singularCochain M ℝ 2) (ε : ℝ), singularCoboundary ℝ M ℝ 2 φ = 0 ∧ 0 < ε ∧
      ∀ (A : Type) [Fintype A] (ρ : A → M → ℝ) (p : A → M), IsPartition (𝓡 n) ρ →
        (∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < ε) →
          ∃ γ, IsSmoothForm (𝓡 n) γ ∧ α = R.form ρ p φ + Manifold.extDeriv (𝓡 n) γ := by
  obtain ⟨δ, c, hδ, hc, hex⟩ := R.exists_tuple_cocycle hα hd
  set 𝒰 : Set (Set M) := range fun x : M => R.emb ⁻¹' ball (R.emb x) (δ / 2) with h𝒰
  have hcov : ⋃ V ∈ 𝒰, interior V = Set.univ := eq_univ_of_forall fun x => mem_iUnion₂.2
    ⟨_, mem_range_self x, by
      rw [(isOpen_ball.preimage R.smooth_emb.continuous).interior_eq]
      exact mem_ball_self (half_pos hδ)⟩
  have hψ : IsVanishingOnSmall 𝒰 (singularCoboundary ℝ M ℝ 2 (toSingular c)) := by
    intro σ hσ
    obtain ⟨_, ⟨x, rfl⟩, hσx⟩ := hσ
    rw [singularCoboundary_toSingular]
    refine hc _ fun i j => ?_
    have h : ∀ i, dist (R.emb (SingularSimplex.toMap σ (stdSimplex.vertex i))) (R.emb x) < δ / 2 :=
      fun i => hσx ⟨_, rfl⟩
    exact (dist_triangle_right _ _ (R.emb x)).trans_lt (by linarith [h i, h j])
  obtain ⟨φ, hφ, heq, -⟩ := exists_cocycle_eq_on_small hcov hψ
  obtain ⟨e, he, heR, hst⟩ := R.exists_forall_dist_straight (half_pos hδ)
  refine ⟨φ, min (e / 2) (δ / 2), hφ, lt_min (half_pos he) (half_pos hδ), fun A _ ρ p hρ hp => ?_⟩
  obtain ⟨γ, hγ, h⟩ := hex A ρ p hρ fun a x ha => (hp a x ha).trans_le (min_le_right _ _)
  refine ⟨γ, hγ, h.trans (congrArg (· + _) (funext fun x => cochainForm_congr fun a ha => ?_))⟩
  have hnear : R.Near e (p ∘ a) := (near_of_mem_tsupport R hp ha).mono (by
    linarith [min_le_left (e / 2) (δ / 2)])
  rw [pull, heq _ ⟨_, ⟨p (a 0), rfl⟩, fun t => mem_ball.2 (hst _ _ hnear t 0)⟩]
  exact (R.pull_toSingular c (hnear.mono heR)).symm

end Retract

end CechDeRham
