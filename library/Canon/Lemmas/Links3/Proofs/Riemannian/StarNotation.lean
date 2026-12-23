import Canon.Lemmas.Links3.Proofs.Riemannian.LeviCivitaData
import Canon.Lemmas.Riemannian.Tensor.Quadratic
import Canon.Published3.Riemannian.StarNotation

/-!
# Hamilton's star notation

The proofs about Ricci flow call a tensor linear in the `k`-th covariant derivative of the curvature
when it is built from this derivative by linear combinations, reorderings and contractions of
indices. In local coordinates these are the tensors that are officially formed from the derivative
by contraction, `Published3.Riemannian.IsContractionOf`.

## Main definitions

* `Published3.Links.StarNotation.contrPairs`: the contraction of several pairs of indices.
* `Published3.Links.StarNotation.values`: the tensor fields with the values of a tensor of the
  proofs, continued by zero.

## Main results

* `Published3.Links.StarNotation.isLin_iff_isContractionOf`: the two classes of tensors agree.
* `Published3.Links.StarNotation.isLin_flow_iff`: the case of a Ricci flow.
-/

open Riemannian.Coord TensorCalc Finset
open Published3.Links.LeviCivitaData (IsRealised eval_G)

namespace Published3.Links.StarNotation

section Contraction

variable {ι A : Type*} [Fintype ι] [CommRing A] (G : ι → ι → A) {κ κ' : Type*}

/-- The contraction by `G` of `r` pairs of indices. -/
def contrPairs {r : ℕ} (S : (κ ⊕ Fin r ⊕ Fin r → ι) → A) : (κ → ι) → A := fun I =>
  ∑ p : Fin r → ι, ∑ q : Fin r → ι, (∏ s, G (p s) (q s)) * S (Sum.elim I (Sum.elim p q))

/-- The reordering that puts the first pair in front. -/
def firstPair (κ : Type*) (r : ℕ) :
    κ ⊕ Fin (r + 1) ⊕ Fin (r + 1) ≃ Option (Option (κ ⊕ Fin r ⊕ Fin r)) where
  toFun := Sum.elim (fun k => some (some (Sum.inl k))) (Sum.elim
    (Fin.cases none fun i => some (some (Sum.inr (Sum.inl i))))
    (Fin.cases (some none) fun i => some (some (Sum.inr (Sum.inr i)))))
  invFun := fun o => o.elim (Sum.inr (Sum.inl 0)) fun o => o.elim (Sum.inr (Sum.inr 0))
    (Sum.map id (Sum.map Fin.succ Fin.succ))
  left_inv := by
    rintro (k | i | i)
    · rfl
    all_goals exact Fin.cases rfl (fun _ => rfl) i
  right_inv := by rintro (_ | _ | k | i | i) <;> rfl

/-- The reordering that puts two outer slots in front of the pairs. -/
def outerPair (κ : Type*) (r : ℕ) :
    Option (Option κ) ⊕ Fin r ⊕ Fin r ≃ Option (Option (κ ⊕ Fin r ⊕ Fin r)) where
  toFun := Sum.elim (fun o => o.map fun o => o.map Sum.inl) fun x => some (some (Sum.inr x))
  invFun := fun o => o.elim (Sum.inl none) fun o => o.elim (Sum.inl (some none))
    (Sum.map (fun k => some (some k)) id)
  left_inv := by rintro ((_ | _ | k) | x) <;> rfl
  right_inv := by rintro (_ | _ | k | x) <;> rfl

/-- The contraction of no pair. -/
theorem contrPairs_zero (S : (κ ⊕ Fin 0 ⊕ Fin 0 → ι) → A) :
    contrPairs G S = reindex (Equiv.sumEmpty κ (Fin 0 ⊕ Fin 0)) S := by
  funext I
  have h : ∀ p q : Fin 0 → ι, Sum.elim I (Sum.elim p q) =
      fun s => I (Equiv.sumEmpty κ (Fin 0 ⊕ Fin 0) s) := fun p q => by
    funext s
    rcases s with k | i | i
    · rfl
    all_goals exact i.elim0
  simp [contrPairs, h, reindex]

/-- The contraction of `r + 1` pairs. -/
theorem contrPairs_succ {r : ℕ} (S : (κ ⊕ Fin (r + 1) ⊕ Fin (r + 1) → ι) → A) :
    contrPairs G S = contrPairs G (contr G (reindex (firstPair κ r) S)) := by
  funext I
  have h : ∀ F : (Fin (r + 1) → ι) → A, ∑ p, F p = ∑ a, ∑ p : Fin r → ι, F (Fin.cons a p) :=
    fun F => by
      rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
      rfl
  have hS : ∀ a b (p q : Fin r → ι),
      reindex (firstPair κ r) S (cons a (cons b (Sum.elim I (Sum.elim p q)))) =
        S (Sum.elim I (Sum.elim (Fin.cons a p) (Fin.cons b q))) := fun a b p q => by
    refine congrArg S (funext ?_)
    rintro (k | i | i)
    · rfl
    all_goals exact Fin.cases rfl (fun _ => rfl) i
  simp only [contrPairs, h, contr, hS, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => (sum_congr rfl fun a _ => sum_comm).trans (sum_comm.trans
    (sum_congr rfl fun q _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_))
  ring

/-- The contraction of two further indices. -/
theorem contr_contrPairs {r : ℕ} (S : (Option (Option κ) ⊕ Fin r ⊕ Fin r → ι) → A) :
    contr G (contrPairs G S) = contrPairs G (contr G (reindex (outerPair κ r) S)) := by
  funext I
  have hS : ∀ a b (p q : Fin r → ι),
      reindex (outerPair κ r) S (cons a (cons b (Sum.elim I (Sum.elim p q)))) =
        S (Sum.elim (cons a (cons b I)) (Sum.elim p q)) := fun a b p q =>
    congrArg S (funext (by rintro ((_ | _ | k) | x) <;> rfl))
  simp only [contrPairs, contr, hS, mul_sum]
  refine (sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun p _ => sum_comm)).trans
    (sum_comm.trans (sum_congr rfl fun p _ => sum_comm.trans (sum_congr rfl fun q _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)))
  ring

/-- Contraction of pairs commutes with reordering. -/
theorem reindex_contrPairs {r : ℕ} (e : κ ≃ κ') (S : (κ ⊕ Fin r ⊕ Fin r → ι) → A) :
    reindex e (contrPairs G S) = contrPairs G (reindex (e.sumCongr (Equiv.refl _)) S) := by
  funext I
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => congrArg (_ * S ·) (funext ?_)
  rintro (k | x) <;> rfl

variable [Algebra ℝ A] {κ₀ : Type*}

/-- The linear combinations of the tensors formed from `T₀` by contraction of pairs of indices. -/
def contractions (T₀ : (κ₀ → ι) → A) (κ : Type*) : Submodule ℝ ((κ → ι) → A) :=
  Submodule.span ℝ {B | ∃ (r : ℕ) (σ : κ₀ ≃ κ ⊕ Fin r ⊕ Fin r), B = contrPairs G (reindex σ T₀)}

variable {G} {T₀ : (κ₀ → ι) → A}

/-- The tensor itself is a contraction, of no pair. -/
theorem self_mem_contractions : T₀ ∈ contractions G T₀ κ₀ :=
  Submodule.subset_span ⟨0, (Equiv.sumEmpty κ₀ (Fin 0 ⊕ Fin 0)).symm, by
    rw [contrPairs_zero]
    exact funext fun I => congrArg T₀ (funext fun s =>
      congrArg I (Equiv.apply_symm_apply (Equiv.sumEmpty κ₀ (Fin 0 ⊕ Fin 0)) s).symm)⟩

/-- Reordering keeps the linear combinations of contractions. -/
theorem reindex_mem_contractions (e : κ ≃ κ') {T : (κ → ι) → A} (hT : T ∈ contractions G T₀ κ) :
    reindex e T ∈ contractions G T₀ κ' := by
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨r, σ, rfl⟩ := h
    exact Submodule.subset_span ⟨r, σ.trans (e.sumCongr (Equiv.refl _)), reindex_contrPairs G e _⟩
  | zero => exact zero_mem _
  | add T S _ _ hT hS => exact add_mem hT hS
  | smul c T _ hT => exact Submodule.smul_mem _ c hT

/-- Contraction keeps the linear combinations of contractions. -/
theorem contr_mem_contractions {T : (Option (Option κ) → ι) → A}
    (hT : T ∈ contractions G T₀ (Option (Option κ))) : contr G T ∈ contractions G T₀ κ := by
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨r, σ, rfl⟩ := h
    refine Submodule.subset_span
      ⟨r + 1, σ.trans ((outerPair κ r).trans (firstPair κ r).symm), ?_⟩
    rw [contr_contrPairs, contrPairs_succ]
    exact congrArg (fun S => contrPairs G (contr G S)) (funext fun I => congrArg T₀
      (funext fun s => congrArg I ((firstPair κ r).apply_symm_apply _).symm))
  | zero =>
    have h : contr G (0 : (Option (Option κ) → ι) → A) = 0 := by funext I; simp [contr]
    exact h ▸ zero_mem _
  | add T S _ _ hT hS => rw [contr_add]; exact add_mem hT hS
  | smul c T _ hT =>
    have h : contr G (c • T) = c • contr G T := by funext I; simp [contr, smul_sum]
    exact h ▸ Submodule.smul_mem _ c hT

end Contraction

section LeviCivita

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A] {C : LeviCivita ι A}

/-- The contraction of pairs of indices of an expression linear in a derivative of the curvature is
such an expression. -/
theorem isLin_contrPairs {k : ℕ} : ∀ {r : ℕ} {κ : Type} {S : (κ ⊕ Fin r ⊕ Fin r → ι) → A},
    C.IsLin k S → C.IsLin k (contrPairs C.G S)
  | 0, κ, S, h => by
    rw [contrPairs_zero]
    exact h.reindex _
  | r + 1, κ, S, h => by
    rw [contrPairs_succ]
    exact isLin_contrPairs (h.reindex _).contr

/-- The expressions linear in the `k`-th covariant derivative of the curvature are the linear
combinations of its contractions. -/
theorem isLin_iff_mem_contractions {k : ℕ} {κ : Type} {T : (κ → ι) → A} :
    C.IsLin k T ↔ T ∈ contractions C.G (C.curvDeriv k) κ := by
  constructor
  · intro h
    induction h with
    | atom => exact self_mem_contractions
    | zero => exact zero_mem _
    | add _ _ hT hS => exact add_mem hT hS
    | smul c _ hT => exact Submodule.smul_mem _ c hT
    | reindex e _ hT => exact reindex_mem_contractions e hT
    | contr _ hT => exact contr_mem_contractions hT
  · intro h
    induction h using Submodule.span_induction with
    | mem T h =>
      obtain ⟨r, σ, rfl⟩ := h
      exact isLin_contrPairs ((LeviCivita.IsLin.atom k).reindex σ)
    | zero => exact .zero k κ
    | add T S _ _ hT hS => exact hT.add hS
    | smul c T _ hT => exact hT.smul c

end LeviCivita

section Values

variable {n : ℕ} {Θ A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
  {g : Θ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Θ → Set (Space n)}

open Classical in
/-- The tensor fields with the values of a tensor of the proofs on the sets `U t`, continued by
zero. -/
noncomputable def values (φ : ∀ t, U t → A →ₐ[ℝ] ℝ) (m : ℕ) :
    ((Fin m → Fin n) → A) →ₗ[ℝ] (Θ → Riemannian.CovariantTensor n m) where
  toFun T t I y := if h : y ∈ U t then φ t ⟨y, h⟩ (T I) else 0
  map_add' T S := by
    funext t I y
    by_cases h : y ∈ U t <;> simp [h]
  map_smul' c T := by
    funext t I y
    by_cases h : y ∈ U t <;> simp [h]

variable {φ : ∀ t, U t → A →ₐ[ℝ] ℝ}

/-- The values of a contraction are the official contraction of the values. -/
theorem values_contrPairs (h : ∀ t, IsRealised C (g t) (U t) (φ t)) {m k r : ℕ}
    (σ : Fin m ≃ Fin k ⊕ Fin r ⊕ Fin r) (T : (Fin m → Fin n) → A) :
    values φ k (contrPairs C.G (reindex σ T)) =
      fun t => Riemannian.contraction (g t) σ (values φ m T t) := by
  funext t I y
  by_cases hy : y ∈ U t
  · simp only [values, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hy, contrPairs,
      Riemannian.contraction, map_sum, map_mul, map_prod, eval_G (h t)]
    rfl
  · simp [values, hy, Riemannian.contraction]

/-- **Star notation.** Let the data `C` be realised by the metrics `g t`, and let the elements of
the algebra be determined by their values. Then a tensor is an expression linear in the `k`-th
covariant derivative of the curvature exactly when it is officially formed from this derivative by
contraction. -/
theorem isLin_iff_isContractionOf (h : ∀ t, IsRealised C (g t) (U t) (φ t))
    (hφ : ∀ f : A, (∀ t y, φ t y f = 0) → f = 0) {k m : ℕ} {T : (Fin m → Fin n) → A} :
    C.IsLin k T ↔ Riemannian.IsContractionOf g (values φ _ (C.curvDeriv k)) (values φ m T) := by
  have hinj : Function.Injective (values φ m) := (injective_iff_map_eq_zero _).2 fun T hT => by
    funext I
    refine hφ _ fun t y => ?_
    have h1 := congrFun (congrFun (congrFun hT t) I) y
    simpa [values] using h1
  have hset : {B | ∃ (r : ℕ) (σ : Fin (4 + k) ≃ Fin m ⊕ Fin r ⊕ Fin r),
      B = fun t => Riemannian.contraction (g t) σ (values φ _ (C.curvDeriv k) t)} =
      values φ m '' {B | ∃ (r : ℕ) (σ : Fin (4 + k) ≃ Fin m ⊕ Fin r ⊕ Fin r),
        B = contrPairs C.G (reindex σ (C.curvDeriv k))} := by
    ext B
    constructor
    · rintro ⟨r, σ, rfl⟩
      exact ⟨_, ⟨r, σ, rfl⟩, values_contrPairs h σ _⟩
    · rintro ⟨_, ⟨r, σ, rfl⟩, rfl⟩
      exact ⟨r, σ, values_contrPairs h σ _⟩
  rw [isLin_iff_mem_contractions, Riemannian.IsContractionOf, hset, Submodule.span_image,
    contractions]
  exact ⟨fun hT => Submodule.mem_map_of_mem hT, fun hT => by
    obtain ⟨S, hS, hST⟩ := Submodule.mem_map.1 hT
    exact hinj hST ▸ hS⟩

end Values

/-- The value at a time and a point of a smooth function on the domain of a Ricci flow. -/
noncomputable def flowValue {n : ℕ} (α : FlowData n) (t : α.I) (y : α.U) :
    smoothAlgebra α.dom →ₐ[ℝ] ℝ :=
  evalAt ⟨((t : ℝ), (y : Space n)), t.2, y.2⟩

/-- **Ricci flows.** The expressions linear in the `k`-th covariant derivative of the curvature of a
Ricci flow are the tensors officially formed from it by contraction, with coefficients that do not
depend on the time. -/
theorem isLin_flow_iff {n k m : ℕ} (α : FlowData n) {T : (Fin m → Fin n) → smoothAlgebra α.dom} :
    α.leviCivita.IsLin k T ↔ Riemannian.IsContractionOf (fun t : α.I => α.G t)
      (values (flowValue α) _ (α.leviCivita.curvDeriv k)) (values (flowValue α) m T) :=
  isLin_iff_isContractionOf (fun t => LeviCivitaData.isRealised_flow α t.2) fun _ hf =>
    smoothAlgebra_ext fun p => (hf ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩).trans (map_zero _).symm

end Published3.Links.StarNotation
