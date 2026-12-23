/-
The generic cokernel of an operator on the product of a representation and a Verma module.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.FiniteType

/-!
# The quotient of lowest weight

Lemmas only.

## Main result

* `StatementNotions.GenusOne.exists_forall_coker`
-/

open Module

universe u v

namespace StatementNotions.GenusOne

variable {k I Λ : Type*} [Field k] [AddCommGroup Λ]

/-- The combinations of the words of weight `y`. -/
private def words (k : Type*) [Field k] (α : I → Λ) (y : Λ) : Submodule k (FreeAlgebra k I) :=
  .span k {f | ∃ s : List I, (s.map α).sum = y ∧ (s.map (FreeAlgebra.ι k)).prod = f}

/-- A letter in front of words. -/
private theorem mul_mem_words {α : I → Λ} {y : Λ} {f : FreeAlgebra k I} (hf : f ∈ words k α y)
    (i : I) : FreeAlgebra.ι k i * f ∈ words k α (α i + y) := by
  have h : words k α y ≤ (words k α (α i + y)).comap (LinearMap.mulLeft k (FreeAlgebra.ι k i)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl, rfl⟩
    exact Submodule.subset_span ⟨i :: s, List.sum_cons, List.prod_cons⟩
  exact h hf

/-- There are few words of small weight. -/
private theorem eq_algebraMap_of_mem_words {α : I → Λ} {ht : Λ →+ ℤ} (hα : ∀ i, ht (α i) = 1)
    {y : Λ} (hy : ht y ≤ 0) {f : FreeAlgebra k I} (hf : f ∈ words k α y) :
    (y ≠ 0 → f = 0) ∧ ∃ c : k, f = algebraMap k _ c := by
  have h (s : List I) (hs : (s.map α).sum = y) : s = [] := by
    have h1 : ht (s.map α).sum = s.length := by
      simp [map_list_sum, Function.comp_def, hα]
    rw [hs] at h1
    exact List.length_eq_zero_iff.1 (by omega)
  constructor
  · intro h0
    have h1 : words k α y ≤ ⊥ := Submodule.span_le.2 (by
      rintro _ ⟨s, hs, -⟩
      rw [h s hs] at hs
      exact (h0 hs.symm).elim)
    exact (Submodule.mem_bot k).1 (h1 hf)
  · have h1 : words k α y ≤ LinearMap.range (Algebra.linearMap k (FreeAlgebra k I)) :=
      Submodule.span_le.2 (by
        rintro _ ⟨s, hs, rfl⟩
        rw [h s hs]
        exact ⟨1, by simp⟩)
    obtain ⟨c, hc⟩ := h1 hf
    exact ⟨c, hc.symm⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : I → Matrix ι ι k} {κ : I → ι → kˣ}

/-- The lowering operators on a product. -/
private theorem single_lowering {A Z : Type*} [CommRing A] [AddCommGroup Z] [Module A Z]
    [Module k Z] {F : I → End A Z} {δ : I → End A (ι → Z)}
    (hδ : ∀ i w b, δ i w b = ∑ b', r i b b' • w b' + κ i b • F i (w b)) (i : I) (b : ι) (z : Z) :
    Pi.single b (F i z) = ((κ i b)⁻¹ : kˣ).val •
      (δ i (Pi.single b z) - ∑ b', r i b' b • Pi.single b' z) := by
  funext a
  have h1 : ∑ b', r i a b' • (Pi.single b z : ι → Z) b' = r i a b • z := by
    rw [Finset.sum_eq_single b (fun b' _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp),
      Pi.single_eq_same]
  have h2 : ∑ b', r i b' b • (Pi.single b' z : ι → Z) a = r i a b • z := by
    rw [Finset.sum_eq_single a (fun b' _ h => by rw [Pi.single_eq_of_ne' h, smul_zero]) (by simp),
      Pi.single_eq_same]
  rw [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, hδ, h1]
  simp only [Pi.smul_apply]
  rw [h2, add_sub_cancel_left]
  obtain rfl | h := eq_or_ne a b
  · rw [Pi.single_eq_same, Pi.single_eq_same, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero, smul_zero, smul_zero]

/-- Vectors of a product in terms of the lowering operators. -/
private theorem exists_single_eq {α : I → Λ} {wt : ι → Λ}
    (hr : ∀ i a b, r i a b ≠ 0 → wt a + α i = wt b) (κ : I → ι → kˣ) {y : Λ} {f : FreeAlgebra k I}
    (hf : f ∈ words k α y) (b : ι) :
    ∃ T : ι → FreeAlgebra k I, (∀ b', T b' ∈ words k α (y - wt b + wt b')) ∧
      ∀ {A Z : Type u} [CommRing A] [Algebra k A] [AddCommGroup Z] [Module A Z] [Module k Z]
        [IsScalarTower k A Z] {F : I → End A Z} {δ : I → End A (ι → Z)},
        (∀ i w b, δ i w b = ∑ b', r i b b' • w b' + κ i b • F i (w b)) → ∀ v : Z,
          Pi.single b (FreeAlgebra.lift k F f v) =
            ∑ b', FreeAlgebra.lift k δ (T b') (Pi.single b' v) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    induction s generalizing y b with
    | nil =>
      refine ⟨Pi.single b 1, fun b' => ?_, fun hδ v => ?_⟩
      · obtain rfl | h := eq_or_ne b' b
        · rw [Pi.single_eq_same, sub_add_cancel]
          exact Submodule.subset_span ⟨[], hs, rfl⟩
        · rw [Pi.single_eq_of_ne h]
          exact zero_mem _
      · rw [Finset.sum_eq_single b (fun b' _ h => by
          rw [Pi.single_eq_of_ne h, map_zero, LinearMap.zero_apply]) (by simp), Pi.single_eq_same]
        simp
    | cons i s ih =>
      choose T hT hTδ using fun b => ih b rfl
      rw [List.map_cons, List.sum_cons] at hs
      refine ⟨fun b' => ((κ i b)⁻¹ : kˣ).val •
        (FreeAlgebra.ι k i * T b b' - ∑ b'', r i b'' b • T b'' b'), fun b' => ?_, fun hδ v => ?_⟩
      · refine Submodule.smul_mem _ _ (sub_mem ?_ (sum_mem fun b'' _ => ?_))
        · have h := mul_mem_words (hT b b') i
          rwa [← add_assoc, ← add_sub_assoc, hs] at h
        · obtain h | h := eq_or_ne (r i b'' b) 0
          · rw [h, zero_smul]
            exact zero_mem _
          · have h1 := hT b'' b'
            rw [show (s.map α).sum - wt b'' + wt b' = y - wt b + wt b' by
              rw [← hr i b'' b h, ← hs]; abel] at h1
            exact Submodule.smul_mem _ _ h1
      · rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, FreeAlgebra.lift_ι_apply,
          single_lowering hδ, hTδ b hδ]
        simp only [hTδ _ hδ, map_sum, map_smul, map_sub, map_mul, FreeAlgebra.lift_ι_apply,
          LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply]
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_comm]
        simp only [Finset.smul_sum]
  | zero => exact ⟨0, fun _ => zero_mem _, fun _ v => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨T, hT, hf⟩ := hf
    obtain ⟨T', hT', hg⟩ := hg
    refine ⟨T + T', fun b' => add_mem (hT b') (hT' b'), fun hδ v => ?_⟩
    rw [map_add, LinearMap.add_apply, Pi.single_add, hf hδ, hg hδ]
    simp [Finset.sum_add_distrib]
  | smul c f _ hf =>
    obtain ⟨T, hT, hf⟩ := hf
    refine ⟨c • T, fun b' => Submodule.smul_mem _ c (hT b'), fun hδ v => ?_⟩
    rw [map_smul, LinearMap.smul_apply, Pi.single_smul, hf hδ]
    simp [Finset.smul_sum]

section Module

variable {A Z M J : Type*} [CommRing A] [Algebra k A] [AddCommGroup Z] [Module A Z] [Module k Z]
  [IsScalarTower k A Z] [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

/-- Submodules that are stable under the generators of an algebra. -/
private theorem lift_mem {δ : I → End A M} {N : Submodule A M} (hN : ∀ i, ∀ w ∈ N, δ i w ∈ N)
    (f : FreeAlgebra k I) : ∀ w ∈ N, FreeAlgebra.lift k δ f w ∈ N := by
  induction f using FreeAlgebra.induction with
  | grade0 c =>
    intro w hw
    rw [AlgHom.commutes, Module.algebraMap_end_apply, ← algebraMap_smul A]
    exact N.smul_mem _ hw
  | grade1 i => simpa using hN i
  | mul f g hf hg => exact fun w hw => by simpa using hf _ (hg w hw)
  | add f g hf hg => exact fun w hw => by simpa using N.add_mem (hf w hw) (hg w hw)

/-- **The vectors `e_b ⊗ v` generate the product.** -/
private theorem eq_top_of_stable {F : I → End A Z} {δ : I → End A (ι → Z)}
    (hδ : ∀ i w b, δ i w b = ∑ b', r i b b' • w b' + κ i b • F i (w b)) {u : J → FreeAlgebra k I}
    {v : Z} {b : Basis J A Z} (hb : ∀ j, b j = FreeAlgebra.lift k F (u j) v)
    {N : Submodule A (ι → Z)} (hN : ∀ i, ∀ w ∈ N, δ i w ∈ N) (hv : ∀ a, Pi.single a v ∈ N) :
    N = ⊤ := by
  have h1 (a : ι) : N.comap (LinearMap.single A _ a) ≥ ⨅ a, N.comap (LinearMap.single A _ a) :=
    iInf_le _ a
  have h2 : ⨅ a, N.comap (LinearMap.single A (fun _ => Z) a) = ⊤ := by
    rw [← top_le_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [hb]
    refine lift_mem (fun i z hz => ?_) (u j) v (Submodule.mem_iInf _ |>.2 hv)
    simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_single] at hz ⊢
    intro a
    rw [single_lowering hδ, ← algebraMap_smul A]
    refine N.smul_mem _ (sub_mem (hN i _ (hz a)) (sum_mem fun b' _ => ?_))
    rw [← algebraMap_smul A]
    exact N.smul_mem _ (hz b')
  refine top_le_iff.1 fun w _ => ?_
  rw [← Finset.univ_sum_single w]
  exact sum_mem fun a _ => h1 a (h2 ▸ Submodule.mem_top)

omit [Algebra k A] [Module k Z] [IsScalarTower k A Z] in
/-- A small submodule that is a complement of a factor does not meet it. -/
private theorem eq_zero_of_single_mem [Fintype J] (b : Basis J A Z) {j₀ : ι} {g : ι → J → ι → Z}
    (h : Submodule.span A {w | ∃ a ≠ j₀, ∃ j, g a j = w} ⊔
      LinearMap.range (LinearMap.single A (fun _ => Z) j₀) = ⊤) {z : Z}
    (hz : Pi.single j₀ z ∈ Submodule.span A {w | ∃ a ≠ j₀, ∃ j, g a j = w}) : z = 0 := by
  have : Module.Finite A Z := .of_basis b
  let φ : (ι → Z) →ₗ[A] ι → Z := LinearMap.lsum A (fun _ => Z) A fun a =>
    if a = j₀ then LinearMap.single A (fun _ => Z) a else b.constr A (g a)
  have h0 (a : ι) (z : Z) : φ (Pi.single a z) =
      (if a = j₀ then LinearMap.single A (fun _ => Z) a else b.constr A (g a)) z :=
    LinearMap.lsum_piSingle ..
  have h1 (z : Z) : φ (Pi.single j₀ z) = Pi.single j₀ z := by simp [h0]
  have h2 : Submodule.span A {w | ∃ a ≠ j₀, ∃ j, g a j = w} ≤
      (LinearMap.ker (LinearMap.proj (R := A) (φ := fun _ => Z) j₀)).map φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, j, rfl⟩
    exact ⟨Pi.single a (b j), Pi.single_eq_of_ne' ha _, by
      rw [h0, if_neg ha, b.constr_basis]⟩
  have h3 : Function.Injective φ := OrzechProperty.injective_of_surjective_endomorphism φ
    (LinearMap.range_eq_top.1 (top_le_iff.1 (h.ge.trans (sup_le (h2.trans LinearMap.map_le_range)
      (by rintro _ ⟨z, rfl⟩; exact ⟨_, h1 z⟩)))))
  obtain ⟨w, hw, hwz⟩ := h2 hz
  rw [h3 (hwz.trans (h1 z).symm)] at hw
  simpa using hw

end Module

/-- A generic multiple of a matrix with constant coefficients has no given constant eigenvalue. -/
private theorem det_ne_zero {A B : Type*} [CommRing A] [IsDomain A] [Algebra k A] [Fintype B]
    [DecidableEq B] (P : Matrix B B k) {a : k} (ha : a ≠ 0) {c c₀ : Aˣ}
    (hc : Transcendental k (c / c₀ : Aˣ).val) :
    (c.val • P.map (algebraMap k A) - (a • c₀.val) • 1).det ≠ 0 := by
  let Q : Matrix B B (Polynomial k) :=
    (Polynomial.X : Polynomial k) • P.map Polynomial.C - Polynomial.C a • 1
  have h1 : Q.det ≠ 0 := fun h => by
    have h2 := congrArg (Polynomial.evalRingHom 0) h
    have h3 : (Polynomial.evalRingHom 0).mapMatrix Q = (-a) • (1 : Matrix B B k) := by
      ext i j
      obtain rfl | h := eq_or_ne i j
      · simp [Q]
      · simp [Q, h]
    rw [RingHom.map_det, h3, map_zero, Matrix.det_smul, Matrix.det_one, mul_one] at h2
    exact pow_ne_zero _ (neg_ne_zero.2 ha) h2
  have h2 : c.val • P.map (algebraMap k A) - (a • c₀.val) • 1 =
      c₀.val • (Polynomial.aeval (c / c₀ : Aˣ).val).mapMatrix Q := by
    have h3 (x : A) : c₀.val * x * (c / c₀ : Aˣ).val = c * x := by
      rw [mul_right_comm, ← Units.val_mul, mul_div_cancel]
    ext i j
    obtain rfl | h := eq_or_ne i j
    · simp [Q, mul_sub, ← mul_assoc, h3, Algebra.smul_def a c₀.val, mul_comm _ c₀.val]
    · simp [Q, h, ← mul_assoc, h3]
  rw [h2, Matrix.det_smul, ← AlgHom.map_det]
  exact mul_ne_zero (pow_ne_zero _ c₀.ne_zero) fun h => h1 (transcendental_iff.1 hc _ h)

/-- The solutions of a system of equations whose determinant does not vanish. -/
private theorem mem_of_det_ne_zero {A B M : Type*} [CommRing A] [Fintype B] [DecidableEq B]
    [AddCommGroup M] [Module A M] {N : Submodule A M} (hN : ∀ s : A, s ≠ 0 → ∀ w, s • w ∈ N → w ∈ N)
    {Q : Matrix B B A} (hQ : Q.det ≠ 0) {e : B → M} (h : ∀ b, ∑ b', Q b' b • e b' ∈ N) (b : B) :
    e b ∈ N := by
  refine hN _ hQ _ ?_
  have h1 : ∑ b', (Q * Q.adjugate) b' b • e b' ∈ N := by
    simp only [Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine sum_mem fun b'' _ => ?_
    simp only [mul_comm (Q _ _), mul_smul]
    rw [← Finset.smul_sum]
    exact N.smul_mem _ (h b'')
  simpa [Matrix.mul_adjugate, Matrix.one_apply] using h1

/-- **The quotient of lowest weight.** Let `V` be a representation with the weights `wt` and the
lowest weight `wt j₀`, and let `Z` be generated by a highest vector `v`, over a ring `A` where the
weights `c` of `v` are generic. If an endomorphism of `V ⊗ Z` commutes with the lowering operators
and is triangular on the vectors `e_b ⊗ v`, then its cokernel for the eigenvalue of the lowest
weight is `Z`, up to torsion, and the `e_b ⊗ v` of other weights are torsion there. -/
theorem exists_forall_coker {k I ι Λ : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    [AddCommGroup Λ] {α : I → Λ} {ht : Λ →+ ℤ} (hα : ∀ i, ht (α i) = 1) {wt : ι → Λ} {j₀ : ι}
    (hj₀ : ∀ j ≠ j₀, ht (wt j₀) < ht (wt j)) {r : I → Matrix ι ι k}
    (hr : ∀ i a b, r i a b ≠ 0 → wt a + α i = wt b) (κ : I → ι → kˣ) {x : ι → ι → FreeAlgebra k I}
    (hx : ∀ a b, x a b ∈ Submodule.span k {f | ∃ s : List I, (s.map α).sum = wt a - wt b ∧
      (s.map (FreeAlgebra.ι k)).prod = f}) :
    ∃ a : k, ∀ {A Z : Type u} {J : Type v} [CommRing A] [IsDomain A] [Algebra k A] [AddCommGroup Z]
      [Module A Z] [Module k Z] [IsScalarTower k A Z] [Fintype J] (F : I → End A Z)
      (δ : I → End A (ι → Z)),
      (∀ i w b, δ i w b = ∑ b', r i b b' • w b' + κ i b • F i (w b)) →
      ∀ (u : J → FreeAlgebra k I), (∀ f, ∃ a : J → A, ∀ w, FreeAlgebra.lift k δ f w =
        ∑ j, a j • FreeAlgebra.lift k δ (u j) w) →
      ∀ (v : Z) (b : Basis J A Z), (∀ j, b j = FreeAlgebra.lift k F (u j) v) →
      ∀ c : Λ → Aˣ, (∀ j ≠ j₀, Transcendental k (c (wt j) / c (wt j₀) : Aˣ).val) →
      ∀ X : End A (ι → Z), Function.Surjective X → (∀ i, Commute X (δ i)) →
      (∀ b, X (Pi.single b v) = fun a => (c (wt b)).val • FreeAlgebra.lift k F (x a b) v) →
      (∀ z, Pi.single j₀ z ∈ LinearMap.range (X - a • (c (wt j₀)).val • 1) → z = 0) ∧
        (∀ w : ι → Z, ∃ s : A, s ≠ 0 ∧ ∃ z,
          s • (w - Pi.single j₀ z) ∈ LinearMap.range (X - a • (c (wt j₀)).val • 1)) ∧
        ∀ j ≠ j₀, ∃ s : A, s ≠ 0 ∧
          s • (Pi.single j v : ι → Z) ∈ LinearMap.range (X - a • (c (wt j₀)).val • 1) := by
  choose T hT hTδ using fun a b => exists_single_eq.{u} hr κ (hx a b) a
  let Y (b' b : ι) : FreeAlgebra k I := ∑ a, T a b b'
  have hY (b' b : ι) : Y b' b ∈ words k α (wt b' - wt b) := sum_mem fun a _ => by
    have h := hT a b b'
    rwa [sub_sub_cancel_left, neg_add_eq_sub] at h
  have h0 (b' b : ι) : ∃ p : k, (wt b' ≠ wt b → p = 0) ∧
      (ht (wt b') ≤ ht (wt b) → Y b' b = algebraMap k _ p) := by
    by_cases h : wt b' = wt b
    · obtain ⟨p, hp⟩ := (eq_algebraMap_of_mem_words hα (by rw [h, sub_self, map_zero]) (hY b' b)).2
      exact ⟨p, fun h1 => (h1 h).elim, fun _ => hp⟩
    · exact ⟨0, fun _ => rfl, fun h1 => by
        rw [map_zero, (eq_algebraMap_of_mem_words hα (by simpa using h1) (hY b' b)).1
          (sub_ne_zero.2 h)]⟩
  choose P hP hYP using h0
  refine ⟨P j₀ j₀, fun {A Z J} _ _ _ _ _ _ _ _ F δ hδ u hu v b hb c hc X hX hXδ hXv => ?_⟩
  let D := FreeAlgebra.lift k δ
  let M : Submodule A (ι → Z) := .span A {w | ∃ a ≠ j₀, ∃ j, D (u j) (Pi.single a v) = w}
  set L := X - P j₀ j₀ • (c (wt j₀)).val • (1 : End A (ι → Z)) with hL
  have h1 (b : ι) : X (Pi.single b v) = (c (wt b)).val • ∑ b', D (Y b' b) (Pi.single b' v) := by
    rw [hXv, ← Finset.univ_sum_single fun a => (c (wt b)).val • FreeAlgebra.lift k F (x a b) v]
    simp only [Pi.single_smul, hTδ _ _ hδ, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp [Y, D]
  have hD (p : k) (w : ι → Z) : D (algebraMap k _ p) w = p • w := by simp [D]
  have h2 (i : I) (b : ι) : r i b j₀ = 0 := by
    by_contra h
    have h3 := congrArg ht (hr i b j₀ h)
    rw [map_add, hα] at h3
    obtain rfl | h4 := eq_or_ne b j₀
    · omega
    · have := hj₀ b h4
      omega
  have h3 (i : I) (z : Z) : δ i (Pi.single j₀ z) = Pi.single j₀ ((κ i j₀).val • F i z) := by
    have h := single_lowering hδ i j₀ z
    simp only [h2, zero_smul, Finset.sum_const_zero, sub_zero] at h
    rw [Pi.single_smul, h, smul_smul, Units.mul_inv, one_smul]
  have hM (f : FreeAlgebra k I) {a : ι} (ha : a ≠ j₀) : D f (Pi.single a v) ∈ M := by
    obtain ⟨s, hs⟩ := hu f
    rw [hs]
    exact sum_mem fun j _ => M.smul_mem _ (Submodule.subset_span ⟨a, ha, j, rfl⟩)
  have hM' (i : I) : M ≤ M.comap (δ i) := Submodule.span_le.2 (by
    rintro _ ⟨a, ha, j, rfl⟩
    simpa [D] using hM (FreeAlgebra.ι k i * u j) ha)
  have h4 : M ⊔ LinearMap.range (LinearMap.single A (fun _ => Z) j₀) = ⊤ := by
    refine eq_top_of_stable hδ hb (fun i w hw => ?_) fun a => ?_
    · obtain ⟨m, hm, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
      rw [map_add]
      exact Submodule.add_mem_sup (hM' i hm) ⟨_, (h3 i z).symm⟩
    · obtain rfl | h := eq_or_ne a j₀
      · exact Submodule.mem_sup_right ⟨v, rfl⟩
      · exact Submodule.mem_sup_left (by simpa using hM 1 h)
  have hLδ (i : I) : Commute L (δ i) :=
    (hXδ i).sub_left (((Commute.one_left _).smul_left _).smul_left _)
  have h5 (w : ι → Z) : L w ∈ M := by
    have h : M.comap L = ⊤ := by
      refine eq_top_of_stable hδ hb (fun i w hw => ?_) fun b => ?_
      · have h := LinearMap.congr_fun (hLδ i).eq w
        exact (congrArg (· ∈ M) h).mpr (hM' i hw)
      · have h7 : L (Pi.single b v) = (c (wt b)).val • D (Y j₀ b) (Pi.single j₀ v) -
            P j₀ j₀ • (c (wt j₀)).val • (Pi.single b v : ι → Z) +
              (c (wt b)).val • ∑ b' ∈ Finset.univ.erase j₀, D (Y b' b) (Pi.single b' v) := by
          rw [hL, LinearMap.sub_apply, h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            smul_add, add_sub_right_comm]
          rfl
        rw [Submodule.mem_comap, h7]
        refine add_mem ?_ (M.smul_mem _ (sum_mem fun b' h => hM _ (Finset.ne_of_mem_erase h)))
        obtain rfl | h8 := eq_or_ne b j₀
        · rw [hYP _ _ le_rfl, hD, smul_comm, sub_self]
          exact zero_mem _
        · rw [hYP _ _ (hj₀ b h8).le, hP _ _ fun h => (hj₀ b h8).ne (congrArg ht h)]
          rw [map_zero, map_zero, LinearMap.zero_apply, smul_zero, zero_sub, ← algebraMap_smul A]
          exact neg_mem (M.smul_mem _ (M.smul_mem _ (by simpa using hM 1 h8)))
    exact (h ▸ Submodule.mem_top : w ∈ M.comap L)
  let N : Submodule A (ι → Z) :=
    (Submodule.torsion A ((ι → Z) ⧸ LinearMap.range L)).comap (LinearMap.range L).mkQ
  have hN (w : ι → Z) : w ∈ N ↔ ∃ s : A, s ≠ 0 ∧ s • w ∈ LinearMap.range L := by
    rw [Submodule.mem_comap, Submodule.mem_torsion_iff]
    simp [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  have hN' (i : I) (w) (hw : w ∈ N) : δ i w ∈ N := by
    obtain ⟨s, hs, w', hw'⟩ := (hN w).1 hw
    refine (hN _).2 ⟨s, hs, δ i w', ?_⟩
    rw [← map_smul, ← hw']
    exact LinearMap.congr_fun (hLδ i).eq w'
  have h6 (b : ι) (hb : b ≠ j₀) : Pi.single b v ∈ N := by
    obtain ha | ha := eq_or_ne (P j₀ j₀) 0
    · obtain ⟨w, hw⟩ := hX (Pi.single b v)
      exact (hN _).2 ⟨1, one_ne_zero, w, by simp [hL, ha, hw]⟩
    have hwf : WellFounded fun b' b : ι => ht (wt b) < ht (wt b') :=
      have : IsTrans ι fun b' b => ht (wt b) < ht (wt b') := ⟨fun _ _ _ h h' => h'.trans h⟩
      have : Std.Irrefl fun b' b : ι => ht (wt b) < ht (wt b') := ⟨fun _ => lt_irrefl _⟩
      Finite.wellFounded_of_trans_of_irrefl _
    induction b using hwf.induction with
    | _ b ih
    classical
    let e (b' : ι) : ι → Z := if wt b' = wt b then Pi.single b' v else 0
    have hQ (b' b₁ : ι) : ((c (wt b)).val • (Matrix.of P).map (algebraMap k A) -
        (P j₀ j₀ • (c (wt j₀)).val) • 1) b' b₁ = (c (wt b)).val * algebraMap k A (P b' b₁) -
          if b' = b₁ then P j₀ j₀ • (c (wt j₀)).val else 0 := by
      simp [Matrix.one_apply]
    have h : e b ∈ N := by
      refine mem_of_det_ne_zero (fun s hs w hw => ?_) (det_ne_zero (.of P) ha (hc b hb))
        (fun b₁ => ?_) b
      · obtain ⟨t, ht, hw⟩ := (hN _).1 hw
        exact (hN w).2 ⟨t * s, mul_ne_zero ht hs, by rwa [mul_smul]⟩
      simp only [hQ]
      by_cases h8 : wt b₁ = wt b
      · have h9 : ∑ b', ((c (wt b)).val * algebraMap k A (P b' b₁) -
          if b' = b₁ then P j₀ j₀ • (c (wt j₀)).val else 0) • e b' = L (Pi.single b₁ v) -
              ∑ b', (c (wt b)).val • (D (Y b' b₁) (Pi.single b' v) - P b' b₁ • e b') := by
          have h10 : e b₁ = Pi.single b₁ v := if_pos h8
          simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true, mul_smul, algebraMap_smul, smul_sub, ← Finset.smul_sum, h10,
            hL, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, h1, h8, smul_assoc]
          abel
        rw [h9]
        refine sub_mem ((hN _).2 ⟨1, one_ne_zero, _, (one_smul _ _).symm⟩)
          (sum_mem fun b' _ => N.smul_mem _ ?_)
        obtain h | h := le_or_gt (ht (wt b')) (ht (wt b₁))
        · rw [hYP _ _ h, hD]
          by_cases h' : wt b' = wt b₁
          · simp [e, h', h8]
          · simp [hP _ _ h']
        · rw [hP _ _ fun h' => h.ne' (congrArg ht h'), zero_smul, sub_zero]
          rw [h8] at h
          exact lift_mem hN' _ _ (ih b' h fun h' => (hj₀ b hb).not_gt (h' ▸ h))
      · refine sum_mem fun b' _ => ?_
        by_cases h' : wt b' = wt b
        · have h9 : wt b' ≠ wt b₁ := h' ▸ Ne.symm h8
          rw [hP _ _ h9, if_neg fun h => h9 (congrArg wt h), map_zero, mul_zero, sub_zero,
            zero_smul]
          exact zero_mem _
        · simp [e, h']
    simpa [e] using h
  have h7 : M ≤ N := Submodule.span_le.2 (by
    rintro _ ⟨a, ha, j, rfl⟩
    exact lift_mem hN' (u j) _ (h6 a ha))
  refine ⟨fun z ⟨w, hw⟩ => eq_zero_of_single_mem b h4 (hw ▸ h5 w), fun w => ?_,
    fun j hj => (hN _).1 (h6 j hj)⟩
  obtain ⟨m, hm, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h4 ▸ Submodule.mem_top : w ∈ M ⊔ _)
  obtain ⟨s, hs, h⟩ := (hN m).1 (h7 hm)
  exact ⟨s, hs, z, by simpa using h⟩

end StatementNotions.GenusOne
