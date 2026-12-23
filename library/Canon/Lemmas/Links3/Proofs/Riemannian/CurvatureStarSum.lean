import Canon.Lemmas.Links3.Proofs.Riemannian.CurvatureNorms
import Canon.Lemmas.Links3.Proofs.Riemannian.StarNotation
import Canon.Published3.Riemannian.CurvatureStarSum

/-!
# Quadratic expressions in the derivatives of the curvature

The proofs about Ricci flow call a tensor quadratic in the curvature, with derivatives of total
order `k`, when it is built from products of expressions linear in `∇ⁱRm` and `∇ʲRm`, for
`i + j = k`, by linear combinations, reorderings and contractions of indices.  In local coordinates
these are the tensors that are officially of the form `∑_{i+j=k} ∇ⁱRm * ∇ʲRm`.

## Main results

* `Published3.Links.StarNotation.isQuad_iff_isCurvatureStarSum`: the two classes of tensors agree.
* `Published3.Links.StarNotation.isQuad_flow_iff`: the case of a Ricci flow.
-/

open Riemannian.Coord TensorCalc Finset
open Published3.Links.LeviCivitaData (IsRealised eval_G curvDeriv_eq)

namespace Published3.Links.StarNotation

section Product

variable {ι A : Type*} [Fintype ι] [CommRing A] (G : ι → ι → A) {κ κ' : Type*}

/-- A product with a contraction as the first factor. -/
theorem prod_contr_left (T : (Option (Option κ) → ι) → A) (S : (κ' → ι) → A) :
    prod (contr G T) S = contr G (reindex ((covLeftEquiv (Option κ) κ').trans
      (covLeftEquiv κ κ').optionCongr) (prod T S)) := by
  funext I
  simp only [prod, contr, sum_mul, mul_assoc]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg (fun J => G a b * (T J * S fun s => I (Sum.inr s))) (funext ?_)
  rintro (_ | _ | s) <;> rfl

/-- A product with a contraction as the second factor. -/
theorem prod_contr_right (T : (κ → ι) → A) (S : (Option (Option κ') → ι) → A) :
    prod T (contr G S) = contr G (reindex ((covRightEquiv κ (Option κ')).trans
      (covRightEquiv κ κ').optionCongr) (prod T S)) := by
  funext I
  simp only [prod, contr, mul_sum, mul_left_comm (T _)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg (fun J => G a b * ((T fun s => I (Sum.inl s)) * S J)) (funext ?_)
  rintro (_ | _ | s) <;> rfl

variable [Algebra ℝ A]

/-- The contraction of two indices is linear. -/
def contrLinear (κ : Type*) : ((Option (Option κ) → ι) → A) →ₗ[ℝ] ((κ → ι) → A) :=
  IsLinearMap.mk' (contr G) ⟨contr_add G, fun c T => by funext I; simp [contr, smul_sum]⟩

/-- The product of tensors is bilinear. -/
def prodBilinear (κ κ' : Type*) :
    ((κ → ι) → A) →ₗ[ℝ] ((κ' → ι) → A) →ₗ[ℝ] ((κ ⊕ κ' → ι) → A) :=
  LinearMap.mk₂ ℝ prod (fun _ _ _ => by funext I; simp [prod, add_mul])
    (fun _ _ _ => by funext I; simp [prod]) (fun _ _ _ => by funext I; simp [prod, mul_add])
    fun _ _ _ => by funext I; simp [prod]

end Product

section LeviCivita

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]

/-- The linear combinations of the contractions of the products `∇ⁱRm ⊗ ∇ʲRm` with `i + j = k`. -/
def quadratics (C : LeviCivita ι A) (k : ℕ) (κ : Type*) : Submodule ℝ ((κ → ι) → A) :=
  Submodule.span ℝ {T | ∃ p ∈ antidiagonal k,
    T ∈ contractions C.G (prod (C.curvDeriv p.1) (C.curvDeriv p.2)) κ}

variable {C : LeviCivita ι A}

/-- A product of expressions linear in `∇ⁱRm` and in `∇ʲRm` is a linear combination of contractions
of `∇ⁱRm ⊗ ∇ʲRm`. -/
theorem prod_mem_contractions {i j : ℕ} {κ κ' : Type} {T : (κ → ι) → A} {S : (κ' → ι) → A}
    (hT : C.IsLin i T) (hS : C.IsLin j S) :
    prod T S ∈ contractions C.G (prod (C.curvDeriv i) (C.curvDeriv j)) (κ ⊕ κ') := by
  change T ∈ (contractions C.G (prod (C.curvDeriv i) (C.curvDeriv j)) (κ ⊕ κ')).comap
    ((prodBilinear κ κ').flip S)
  induction hT with
  | atom =>
    change S ∈ (contractions C.G (prod (C.curvDeriv i) (C.curvDeriv j)) (_ ⊕ κ')).comap
      (prodBilinear _ κ' (C.curvDeriv i))
    induction hS with
    | atom => exact self_mem_contractions
    | zero => exact zero_mem _
    | add _ _ hS hS' => exact add_mem hS hS'
    | smul c _ hS => exact Submodule.smul_mem _ c hS
    | reindex e _ hS => exact reindex_mem_contractions ((Equiv.refl _).sumCongr e) hS
    | contr _ hS =>
      change prod (C.curvDeriv i) (contr C.G _) ∈ contractions C.G _ _
      rw [prod_contr_right]
      exact contr_mem_contractions (reindex_mem_contractions _ hS)
  | zero => exact zero_mem _
  | add _ _ hT hT' => exact add_mem hT hT'
  | smul c _ hT => exact Submodule.smul_mem _ c hT
  | reindex e _ hT => exact reindex_mem_contractions (e.sumCongr (Equiv.refl _)) hT
  | contr _ hT =>
    change prod (contr C.G _) S ∈ contractions C.G _ _
    rw [prod_contr_left]
    exact contr_mem_contractions (reindex_mem_contractions _ hT)

/-- The contraction of pairs of indices of a quadratic expression is quadratic. -/
theorem isQuad_contrPairs {k : ℕ} : ∀ {r : ℕ} {κ : Type} {S : (κ ⊕ Fin r ⊕ Fin r → ι) → A},
    C.IsQuad k S → C.IsQuad k (contrPairs C.G S)
  | 0, κ, S, h => by
    rw [contrPairs_zero]
    exact h.reindex _
  | r + 1, κ, S, h => by
    rw [contrPairs_succ]
    exact isQuad_contrPairs (h.reindex _).contr

/-- The quadratic expressions are the linear combinations of contractions of products of derivatives
of the curvature. -/
theorem isQuad_iff_mem_quadratics {k : ℕ} {κ : Type} {T : (κ → ι) → A} :
    C.IsQuad k T ↔ T ∈ quadratics C k κ := by
  constructor
  · intro h
    induction h with
    | @prod i j _ _ _ _ hT hS =>
      exact Submodule.subset_span ⟨(i, j), mem_antidiagonal.2 rfl, prod_mem_contractions hT hS⟩
    | zero => exact zero_mem _
    | add _ _ hT hS => exact add_mem hT hS
    | smul c _ hT => exact Submodule.smul_mem _ c hT
    | reindex e _ hT =>
      refine Submodule.span_le (p := (quadratics C _ _).comap
        (LinearMap.funLeft ℝ A fun I s => I (e s))).2 (fun T h => ?_) hT
      obtain ⟨p, hp, hT⟩ := h
      exact Submodule.subset_span ⟨p, hp, reindex_mem_contractions e hT⟩
    | contr _ hT =>
      refine Submodule.span_le (p := (quadratics C _ _).comap (contrLinear C.G _)).2
        (fun T h => ?_) hT
      obtain ⟨p, hp, hT⟩ := h
      exact Submodule.subset_span ⟨p, hp, contr_mem_contractions hT⟩
  · intro h
    induction h using Submodule.span_induction with
    | mem T h =>
      obtain ⟨p, hp, hT⟩ := h
      induction hT using Submodule.span_induction with
      | mem T h =>
        obtain ⟨r, σ, rfl⟩ := h
        exact mem_antidiagonal.1 hp ▸ isQuad_contrPairs (.reindex σ (.prod (.atom _) (.atom _)))
      | zero => exact .zero k κ
      | add T S _ _ hT hS => exact hT.add hS
      | smul c T _ hT => exact hT.smul c
    | zero => exact .zero k κ
    | add T S _ _ hT hS => exact hT.add hS
    | smul c T _ hT => exact hT.smul c

end LeviCivita

section Values

variable {n : ℕ} {Θ A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
  {g : Θ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Θ → Set (Space n)}
  {φ : ∀ t, U t → A →ₐ[ℝ] ℝ}

/-- The components of tensor fields on the sets `U t`. -/
def restrict (U : Θ → Set (Space n)) (m : ℕ) :
    (Θ → Riemannian.CovariantTensor n m) →ₗ[ℝ] ∀ t, U t → (Fin m → Fin n) → ℝ where
  toFun D t y I := D t I y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The components of a tensor of the proofs. -/
def components (φ : ∀ t, U t → A →ₐ[ℝ] ℝ) (m : ℕ) :
    ((Fin m → Fin n) → A) →ₗ[ℝ] ∀ t, U t → (Fin m → Fin n) → ℝ where
  toFun T t y I := φ t y (T I)
  map_add' T S := by funext t y I; simp
  map_smul' c T := by funext t y I; simp

/-- The contractions of a product of two derivatives of the curvature have the components of the
tensors of the form `∇ⁱRm * ∇ʲRm`. -/
theorem map_contractions (h : ∀ t, IsRealised C (g t) (U t) (φ t)) (i j m : ℕ) :
    (contractions C.G (prod (C.curvDeriv i) (C.curvDeriv j)) (Fin m)).map (components φ m) =
      (Submodule.span ℝ {D | ∃ (r : ℕ) (σ : Fin (4 + i + (4 + j)) ≃ Fin m ⊕ Fin r ⊕ Fin r),
        D = fun t => Riemannian.contraction (g t) σ (Riemannian.tensorProduct
          (Riemannian.iteratedCovariantDerivative (g t) (Riemannian.riemannTensor (g t)) i)
          (Riemannian.iteratedCovariantDerivative (g t) (Riemannian.riemannTensor (g t)) j))}).map
        (restrict U m) := by
  have key : ∀ (r : ℕ) (σ : Fin (4 + i + (4 + j)) ≃ Fin m ⊕ Fin r ⊕ Fin r),
      components φ m (contrPairs C.G (reindex (finSumFinEquiv.trans σ)
        (prod (C.curvDeriv i) (C.curvDeriv j)))) =
      restrict U m fun t => Riemannian.contraction (g t) σ (Riemannian.tensorProduct
        (Riemannian.iteratedCovariantDerivative (g t) (Riemannian.riemannTensor (g t)) i)
        (Riemannian.iteratedCovariantDerivative (g t) (Riemannian.riemannTensor (g t)) j)) := by
    intro r σ
    funext t y I
    simp only [components, restrict, LinearMap.coe_mk, AddHom.coe_mk, contrPairs,
      Riemannian.contraction, map_sum, map_mul, map_prod, eval_G (h t), reindex, prod,
      curvDeriv_eq (h t)]
    rfl
  rw [contractions, Submodule.map_span, Submodule.map_span]
  congr 1
  ext F
  constructor
  · rintro ⟨_, ⟨r, σ, rfl⟩, rfl⟩
    refine ⟨_, ⟨r, finSumFinEquiv.symm.trans σ, rfl⟩, (key r _).symm.trans ?_⟩
    rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  · rintro ⟨_, ⟨r, σ, rfl⟩, rfl⟩
    exact ⟨_, ⟨r, finSumFinEquiv.trans σ, rfl⟩, key r σ⟩

/-- **Quadratic terms.** Let the data `C` be realised by the metrics `g t`, and let the elements of
the algebra be determined by their values. Then a tensor is quadratic in the curvature, with
derivatives of total order `k`, exactly when its components are those of a tensor that is officially
of the form `∑_{i+j=k} ∇ⁱRm * ∇ʲRm`. -/
theorem isQuad_iff_isCurvatureStarSum (h : ∀ t, IsRealised C (g t) (U t) (φ t))
    (hφ : ∀ f : A, (∀ t y, φ t y f = 0) → f = 0) {k m : ℕ} {T : (Fin m → Fin n) → A} :
    C.IsQuad k T ↔ ∃ D, Riemannian.IsCurvatureStarSum g k D ∧
      ∀ t (y : U t) I, D t I y = φ t y (T I) := by
  rw [isQuad_iff_mem_quadratics]
  constructor
  · intro hT
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨p, hp, hT⟩ := hT
      obtain ⟨D, hD, e⟩ := (map_contractions h p.1 p.2 m).le (Submodule.mem_map_of_mem hT)
      refine ⟨D, ⟨Pi.single p D, fun q _ => ?_, by rw [sum_pi_single', if_pos hp]⟩,
        fun t y I => congrFun (congrFun (congrFun e t) y) I⟩
      rcases eq_or_ne q p with rfl | hq
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hq]
        exact zero_mem _
    | zero => exact ⟨0, ⟨0, fun p _ => zero_mem _, by simp⟩, by simp⟩
    | add T S _ _ hT hS =>
      obtain ⟨_, ⟨B, hB, rfl⟩, e⟩ := hT
      obtain ⟨_, ⟨B', hB', rfl⟩, e'⟩ := hS
      refine ⟨_, ⟨B + B', fun p hp => add_mem (hB p hp) (hB' p hp), rfl⟩, fun t y I => ?_⟩
      rw [Pi.add_apply, map_add, ← e, ← e']
      simp [sum_add_distrib]
    | smul c T _ hT =>
      obtain ⟨_, ⟨B, hB, rfl⟩, e⟩ := hT
      refine ⟨_, ⟨c • B, fun p hp => Submodule.smul_mem _ c (hB p hp), rfl⟩, fun t y I => ?_⟩
      rw [Pi.smul_apply, map_smul, ← e]
      simp [mul_sum]
  · rintro ⟨_, ⟨B, hB, rfl⟩, e⟩
    have hS : ∀ p ∈ antidiagonal k, ∃ S ∈ contractions C.G (prod (C.curvDeriv p.1)
        (C.curvDeriv p.2)) (Fin m), components φ m S = restrict U m (B p) := fun p hp =>
      (map_contractions h p.1 p.2 m).ge (Submodule.mem_map_of_mem (hB p hp))
    choose! S hS hSB using hS
    have hinj : Function.Injective (components φ m) := (injective_iff_map_eq_zero _).2 fun T hT =>
      funext fun I => hφ _ fun t y => congrFun (congrFun (congrFun hT t) y) I
    have hT : T = ∑ p ∈ antidiagonal k, S p := hinj <| by
      rw [map_sum, sum_congr rfl hSB, ← map_sum]
      exact funext fun t => funext fun y => funext fun I => (e t y I).symm
    exact hT ▸ sum_mem fun p hp => Submodule.subset_span ⟨p, hp, hS p hp⟩

end Values

/-- **Ricci flows.** The expressions quadratic in the curvature of a Ricci flow are the tensors that
are officially of the form `∑_{i+j=k} ∇ⁱRm * ∇ʲRm`, with coefficients that do not depend on the
time. -/
theorem isQuad_flow_iff {n k m : ℕ} (α : FlowData n) {T : (Fin m → Fin n) → smoothAlgebra α.dom} :
    α.leviCivita.IsQuad k T ↔ ∃ D, Riemannian.IsCurvatureStarSum (fun t : α.I => α.G t) k D ∧
      ∀ t (y : α.U) I, D t I y = flowValue α t y (T I) :=
  isQuad_iff_isCurvatureStarSum (fun t => LeviCivitaData.isRealised_flow α t.2) fun _ hf =>
    smoothAlgebra_ext fun p => (hf ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩).trans (map_zero _).symm

end Published3.Links.StarNotation
