import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace Given_389036b4

namespace GivenExample

end GivenExample

open CategoryTheory Limits

namespace GivenExample

universe v u

section SplitFac

variable {C : Type u} [Category.{v} C]

/-- Every morphism factors as a split epi followed by a split mono. -/
def HasSplitFac (C : Type u) [Category.{v} C] : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), ∃ (I : C) (p : X ⟶ I) (i : I ⟶ Y) (s : I ⟶ X) (t : Y ⟶ I),
    p ≫ i = f ∧ s ≫ p = 𝟙 I ∧ i ≫ t = 𝟙 I

theorem split_idem (H : HasSplitFac C) {X : C} (e : X ⟶ X) (he : e ≫ e = e) :
    ∃ (K : C) (q : X ⟶ K) (j : K ⟶ X), q ≫ j = e ∧ j ≫ q = 𝟙 K := by
  obtain ⟨K, p, i, s, t, hpi, hsp, hit⟩ := H e
  refine ⟨K, p, i, hpi, ?_⟩
  calc i ≫ p = (s ≫ p) ≫ (i ≫ p) ≫ (i ≫ t) := by rw [hsp, hit, Category.id_comp, Category.comp_id]
    _ = s ≫ ((p ≫ i) ≫ (p ≫ i)) ≫ t := by simp only [Category.assoc]
    _ = s ≫ (p ≫ i) ≫ t := by rw [hpi, he]
    _ = (s ≫ p) ≫ (i ≫ t) := by simp only [Category.assoc]
    _ = 𝟙 K := by rw [hsp, hit, Category.id_comp]

variable [Preadditive C]

theorem split_kernel (H : HasSplitFac C) {X Y : C} (f : X ⟶ Y) :
    ∃ (K : C) (j : K ⟶ X) (q : X ⟶ K) (g : Y ⟶ X),
      j ≫ q = 𝟙 K ∧ j ≫ f = 0 ∧ q ≫ j + f ≫ g = 𝟙 X := by
  obtain ⟨I, p, i, s, t, hpi, hsp, hit⟩ := H f
  have he : (𝟙 X - p ≫ s) ≫ (𝟙 X - p ≫ s) = 𝟙 X - p ≫ s := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc]
    rw [← Category.assoc s p, hsp, Category.id_comp]
    abel
  obtain ⟨K, q, j, hqj, hjq⟩ := split_idem H _ he
  refine ⟨K, j, q, t ≫ s, hjq, ?_, ?_⟩
  · have h1 : (q ≫ j) ≫ p = 0 := by
      rw [hqj, Preadditive.sub_comp, Category.id_comp, Category.assoc, hsp, Category.comp_id, sub_self]
    have h2 : j ≫ p = 0 := by
      calc j ≫ p = (j ≫ q) ≫ j ≫ p := by rw [hjq, Category.id_comp]
        _ = j ≫ (q ≫ j) ≫ p := by simp only [Category.assoc]
        _ = 0 := by rw [h1, comp_zero]
    rw [← hpi, ← Category.assoc, h2, zero_comp]
  · rw [hqj, ← hpi]
    have : (p ≫ i) ≫ t ≫ s = p ≫ s := by
      rw [Category.assoc, ← Category.assoc i t s, hit, Category.id_comp]
    rw [this]
    abel

theorem split_cokernel (H : HasSplitFac C) {X Y : C} (f : X ⟶ Y) :
    ∃ (Q : C) (π : Y ⟶ Q) (σ : Q ⟶ Y) (g : Y ⟶ X),
      σ ≫ π = 𝟙 Q ∧ f ≫ π = 0 ∧ π ≫ σ + g ≫ f = 𝟙 Y := by
  obtain ⟨I, p, i, s, t, hpi, hsp, hit⟩ := H f
  have he : (𝟙 Y - t ≫ i) ≫ (𝟙 Y - t ≫ i) = 𝟙 Y - t ≫ i := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc]
    rw [← Category.assoc i t, hit, Category.id_comp]
    abel
  obtain ⟨Q, π, σ, hπσ, hσπ⟩ := split_idem H _ he
  refine ⟨Q, π, σ, t ≫ s, hσπ, ?_, ?_⟩
  · have h1 : i ≫ (π ≫ σ) = 0 := by
      rw [hπσ, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hit, Category.id_comp, sub_self]
    have h2 : i ≫ π = 0 := by
      calc i ≫ π = (i ≫ π) ≫ σ ≫ π := by rw [hσπ, Category.comp_id]
        _ = (i ≫ π ≫ σ) ≫ π := by simp only [Category.assoc]
        _ = 0 := by rw [h1, zero_comp]
    rw [← hpi, Category.assoc, h2, comp_zero]
  · rw [hπσ, ← hpi]
    have : (t ≫ s) ≫ p ≫ i = t ≫ i := by
      rw [Category.assoc, ← Category.assoc s p i, hsp, Category.id_comp]
    rw [this]
    abel

theorem hasKernels_of_splitFac (H : HasSplitFac C) : HasKernels C where
  has_limit {X Y} f := by
    obtain ⟨K, j, q, g, hjq, hjf, hsum⟩ := split_kernel H f
    refine HasLimit.mk ⟨KernelFork.ofι j hjf, KernelFork.IsLimit.ofι j hjf
      (fun g' _ => g' ≫ q) ?_ ?_⟩
    · intro W' g' hg'
      have : g' ≫ (q ≫ j + f ≫ g) = g' := by rw [hsum, Category.comp_id]
      rw [Preadditive.comp_add, ← Category.assoc g' f g, hg', zero_comp, add_zero] at this
      rw [Category.assoc]; exact this
    · intro W' g' hg' m hm
      rw [← hm, Category.assoc, hjq, Category.comp_id]

theorem hasCokernels_of_splitFac (H : HasSplitFac C) : HasCokernels C where
  has_colimit {X Y} f := by
    obtain ⟨Q, π, σ, g, hσπ, hfπ, hsum⟩ := split_cokernel H f
    refine HasColimit.mk ⟨CokernelCofork.ofπ π hfπ, CokernelCofork.IsColimit.ofπ π hfπ
      (fun g' _ => σ ≫ g') ?_ ?_⟩
    · intro W' g' hg'
      have : (π ≫ σ + g ≫ f) ≫ g' = g' := by rw [hsum, Category.id_comp]
      rw [Preadditive.add_comp, Category.assoc g f g', hg', comp_zero, add_zero] at this
      rw [← Category.assoc]; exact this
    · intro W' g' hg' m hm
      rw [← hm, ← Category.assoc, hσπ, Category.id_comp]

theorem isNormalMonoCategory_of_splitFac (H : HasSplitFac C) : IsNormalMonoCategory C where
  normalMonoOfMono {X Y} f _ := by
    obtain ⟨K, j, q, g, hjq, hjf, hsum⟩ := split_kernel H f
    have hj : j = 0 := by
      rw [← cancel_mono f, hjf, zero_comp]
    have hfg : f ≫ g = 𝟙 X := by
      rw [hj, comp_zero, zero_add] at hsum
      exact hsum
    have w : f ≫ (𝟙 Y - g ≫ f) = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hfg, Category.id_comp, sub_self]
    refine ⟨⟨Y, 𝟙 Y - g ≫ f, w, KernelFork.IsLimit.ofι f w (fun h _ => h ≫ g) ?_ ?_⟩⟩
    · intro W' h hh
      rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hh
      rw [Category.assoc]; exact hh.symm
    · intro W' h hh m hm
      rw [← hm, Category.assoc, hfg, Category.comp_id]

theorem isNormalEpiCategory_of_splitFac (H : HasSplitFac C) : IsNormalEpiCategory C where
  normalEpiOfEpi {X Y} f _ := by
    obtain ⟨Q, π, σ, g, hσπ, hfπ, hsum⟩ := split_cokernel H f
    have hπ : π = 0 := by
      rw [← cancel_epi f, hfπ, comp_zero]
    have hgf : g ≫ f = 𝟙 Y := by
      rw [hπ, zero_comp, zero_add] at hsum
      exact hsum
    have w : (𝟙 X - f ≫ g) ≫ f = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hgf, Category.comp_id, sub_self]
    refine ⟨⟨X, 𝟙 X - f ≫ g, w, CokernelCofork.IsColimit.ofπ f w (fun h _ => g ≫ h) ?_ ?_⟩⟩
    · intro W' h hh
      rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hh
      rw [← Category.assoc]; exact hh.symm
    · intro W' h hh m hm
      rw [← hm, ← Category.assoc, hgf, Category.id_comp]

/-- A preadditive category with finite products in which every morphism factors as a split
epimorphism followed by a split monomorphism is abelian. -/
@[instance_reducible]
def abelianOfSplitFac [HasFiniteProducts C] (H : HasSplitFac C) : Abelian C :=
  { (inferInstance : Preadditive C) with
    normalMonoOfMono := (isNormalMonoCategory_of_splitFac H).normalMonoOfMono
    normalEpiOfEpi := (isNormalEpiCategory_of_splitFac H).normalEpiOfEpi
    has_finite_products := inferInstance
    has_kernels := hasKernels_of_splitFac H
    has_cokernels := hasCokernels_of_splitFac H }

end SplitFac

/-- Codes for finite types. -/
inductive Code : Type
  | fin : ℕ → Code
  | prod : Code → Code → Code
  | sum : Code → Code → Code

/-- The finite type attached to a code. -/
def Code.Idx : Code → Type
  | .fin n => Fin n
  | .prod a b => a.Idx × b.Idx
  | .sum a b => a.Idx ⊕ b.Idx

instance Code.instFintypeIdx : (c : Code) → Fintype c.Idx
  | .fin n => inferInstanceAs (Fintype (Fin n))
  | .prod a b => @instFintypeProd _ _ (Code.instFintypeIdx a) (Code.instFintypeIdx b)
  | .sum a b => @instFintypeSum _ _ (Code.instFintypeIdx a) (Code.instFintypeIdx b)

instance Code.instDecidableEqIdx : (c : Code) → DecidableEq c.Idx
  | .fin n => inferInstanceAs (DecidableEq (Fin n))
  | .prod a b => @instDecidableEqProd _ _ (Code.instDecidableEqIdx a) (Code.instDecidableEqIdx b)
  | .sum a b => @instDecidableEqSum _ _ (Code.instDecidableEqIdx a) (Code.instDecidableEqIdx b)

/-- The category of matrices over `k`: objects are codes of finite types. -/
structure Mat (k : Type) : Type where
  code : Code

namespace Mat

variable {k : Type}

/-- The index type of an object. -/
abbrev ι (X : Mat k) : Type := X.code.Idx

section Cat

variable [CommRing k]

instance : Category (Mat k) where
  Hom X Y := Matrix X.ι Y.ι k
  id X := (1 : Matrix X.ι X.ι k)
  comp f g := f * g
  id_comp f := Matrix.one_mul f
  comp_id f := Matrix.mul_one f
  assoc f g h := Matrix.mul_assoc f g h

instance : Preadditive (Mat k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Matrix X.ι Y.ι k))
  add_comp _ _ _ f f' g := Matrix.add_mul f f' g
  comp_add _ _ _ f g g' := Matrix.mul_add f g g'

end Cat

section Products

variable [CommRing k]

theorem isZero_fin_zero : IsZero (⟨.fin 0⟩ : Mat k) := by
  rw [IsZero.iff_id_eq_zero]
  have : IsEmpty (Mat.ι (⟨.fin 0⟩ : Mat k)) := inferInstanceAs (IsEmpty (Fin 0))
  exact Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) k) _ _

instance : HasTerminal (Mat k) := (isZero_fin_zero (k := k)).isTerminal.hasTerminal

section Generic

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The inclusion of the first summand. -/
def inlM (k : Type) [CommRing k] (α β : Type) [DecidableEq α] [DecidableEq β] :
    Matrix α (α ⊕ β) k :=
  Matrix.of fun i j => if Sum.inl i = j then 1 else 0

/-- The inclusion of the second summand. -/
def inrM (k : Type) [CommRing k] (α β : Type) [DecidableEq α] [DecidableEq β] :
    Matrix β (α ⊕ β) k :=
  Matrix.of fun i j => if Sum.inr i = j then 1 else 0

/-- The projection to the first summand. -/
def fstM (k : Type) [CommRing k] (α β : Type) [DecidableEq α] [DecidableEq β] :
    Matrix (α ⊕ β) α k :=
  Matrix.of fun i j => if i = Sum.inl j then 1 else 0

/-- The projection to the second summand. -/
def sndM (k : Type) [CommRing k] (α β : Type) [DecidableEq α] [DecidableEq β] :
    Matrix (α ⊕ β) β k :=
  Matrix.of fun i j => if i = Sum.inr j then 1 else 0

theorem inlM_fstM : inlM k α β * fstM k α β = 1 := by
  ext i j
  simp [inlM, fstM, Matrix.mul_apply, Matrix.one_apply]

theorem inlM_sndM : inlM k α β * sndM k α β = 0 := by
  ext i j
  simp [inlM, sndM, Matrix.mul_apply]

theorem inrM_fstM : inrM k α β * fstM k α β = 0 := by
  ext i j
  simp [inrM, fstM, Matrix.mul_apply]

theorem inrM_sndM : inrM k α β * sndM k α β = 1 := by
  ext i j
  simp [inrM, sndM, Matrix.mul_apply, Matrix.one_apply]

theorem fstM_inlM_add_sndM_inrM :
    fstM k α β * inlM k α β + sndM k α β * inrM k α β = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [inlM, inrM, fstM, sndM, Matrix.mul_apply, Matrix.one_apply]

end Generic

/-- The binary bicone given by the disjoint sum of index types. -/
def bicone (X Y : Mat k) : BinaryBicone X Y where
  pt := ⟨.sum X.code Y.code⟩
  fst := fstM k X.ι Y.ι
  snd := sndM k X.ι Y.ι
  inl := inlM k X.ι Y.ι
  inr := inrM k X.ι Y.ι
  inl_fst := inlM_fstM
  inl_snd := inlM_sndM
  inr_fst := inrM_fstM
  inr_snd := inrM_sndM

instance : HasBinaryBiproducts (Mat k) where
  has_binary_biproduct X Y := hasBinaryBiproduct_of_total (bicone X Y) fstM_inlM_add_sndM_inrM

instance : HasFiniteProducts (Mat k) := hasFiniteProducts_of_has_binary_and_terminal

end Products

section RankFactorization

/-- Rank factorization: every matrix over a field is the product of a matrix with a left inverse
and a matrix with a right inverse. -/
theorem rank_factorization {k : Type} [Field k] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n k) :
    ∃ (r : ℕ) (P : Matrix m (Fin r) k) (Q : Matrix (Fin r) n k) (S : Matrix (Fin r) m k)
      (T : Matrix n (Fin r) k), P * Q = A ∧ S * P = 1 ∧ Q * T = 1 := by
  classical
  let f : (n → k) →ₗ[k] (m → k) := Matrix.toLin' A
  let R : Submodule k (m → k) := LinearMap.range f
  let b := Module.finBasis k R
  let e : R ≃ₗ[k] (Fin (Module.finrank k R) → k) := b.equivFun
  let j : (Fin (Module.finrank k R) → k) →ₗ[k] (m → k) := R.subtype ∘ₗ e.symm.toLinearMap
  let q : (n → k) →ₗ[k] (Fin (Module.finrank k R) → k) := e.toLinearMap ∘ₗ f.rangeRestrict
  have hjq : j ∘ₗ q = f := by
    ext v i
    simp [j, q]
  have hj : LinearMap.ker j = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (Submodule.injective_subtype R).comp e.symm.injective
  have hq : LinearMap.range q = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact e.surjective.comp f.surjective_rangeRestrict
  obtain ⟨j', hj'⟩ := j.exists_leftInverse_of_injective hj
  obtain ⟨q', hq'⟩ := q.exists_rightInverse_of_surjective hq
  refine ⟨Module.finrank k R, LinearMap.toMatrix' j, LinearMap.toMatrix' q, LinearMap.toMatrix' j',
    LinearMap.toMatrix' q', ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hjq, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, hj', LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hq', LinearMap.toMatrix'_id]

end RankFactorization

section Abelian

variable [Field k]

theorem hasSplitFac : HasSplitFac (Mat k) := by
  intro X Y f
  obtain ⟨r, P, Q, S, T, h1, h2, h3⟩ := rank_factorization (show Matrix X.ι Y.ι k from f)
  exact ⟨⟨.fin r⟩, P, Q, S, T, h1, h2, h3⟩

instance : Abelian (Mat k) := abelianOfSplitFac hasSplitFac

end Abelian

section Perm

open scoped Kronecker

variable [CommRing k] {α β γ δ : Type}

/-- The permutation matrix of an equivalence. -/
def permM (k : Type) [CommRing k] {α β : Type} [DecidableEq β] (σ : α ≃ β) : Matrix α β k :=
  Matrix.of fun i j => if σ i = j then 1 else 0

theorem permM_apply [DecidableEq β] (σ : α ≃ β) (i : α) (j : β) :
    permM k σ i j = if σ i = j then 1 else 0 := rfl

theorem permM_mul [Fintype β] [DecidableEq β] (σ : α ≃ β) (A : Matrix β γ k) :
    permM k σ * A = A.submatrix σ id := by
  ext i j
  simp [permM, Matrix.mul_apply]

theorem mul_permM [Fintype β] [DecidableEq γ] (A : Matrix α β k) (σ : β ≃ γ) :
    A * permM k σ = A.submatrix id σ.symm := by
  ext i j
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_eq_single (σ.symm j)]
  · simp [permM]
  · intro b _ hb
    have : σ b ≠ j := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
    simp [permM, this]
  · simp

theorem permM_refl [DecidableEq α] : permM k (Equiv.refl α) = 1 := by
  ext i j
  rw [permM_apply, Matrix.one_apply]
  rfl

theorem permM_trans [Fintype β] [DecidableEq β] [DecidableEq γ] (σ : α ≃ β) (τ : β ≃ γ) :
    permM k σ * permM k τ = permM k (σ.trans τ) := by
  rw [permM_mul]
  ext i j
  rfl

theorem permM_kron [DecidableEq β] [DecidableEq δ] (σ : α ≃ β) (τ : γ ≃ δ) :
    permM k σ ⊗ₖ permM k τ = permM k (σ.prodCongr τ) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  rw [Matrix.kroneckerMap_apply, permM_apply, permM_apply, permM_apply]
  by_cases h1 : σ i = j <;> by_cases h2 : τ i' = j' <;> simp [h1, h2]

theorem permM_kron_one [DecidableEq β] [DecidableEq γ] (σ : α ≃ β) :
    permM k σ ⊗ₖ (1 : Matrix γ γ k) = permM k (σ.prodCongr (Equiv.refl γ)) := by
  rw [← permM_refl, permM_kron]

theorem one_kron_permM [DecidableEq β] [DecidableEq γ] (σ : α ≃ β) :
    (1 : Matrix γ γ k) ⊗ₖ permM k σ = permM k ((Equiv.refl γ).prodCongr σ) := by
  rw [← permM_refl, permM_kron]

end Perm

section KronLemmas

open scoped Kronecker

variable [CommRing k] {α α' β β' γ γ' δ : Type}

theorem kron_eq_whisker [Fintype α'] [Fintype β] [DecidableEq α'] [DecidableEq β]
    (A : Matrix α α' k) (B : Matrix β β' k) :
    A ⊗ₖ B = (A ⊗ₖ (1 : Matrix β β k)) * ((1 : Matrix α' α' k) ⊗ₖ B) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem kron_assoc_nat [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ'] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ]
    (A : Matrix α α' k) (B : Matrix β β' k) (C : Matrix γ γ' k) :
    ((A ⊗ₖ B) ⊗ₖ C) * permM k (Equiv.prodAssoc α' β' γ') =
      permM k (Equiv.prodAssoc α β γ) * (A ⊗ₖ (B ⊗ₖ C)) := by
  rw [mul_permM, permM_mul]
  ext ⟨⟨i, j⟩, l⟩ ⟨i', j', l'⟩
  simp [mul_assoc]

theorem kron_lu_nat [Fintype α] [Fintype α'] [DecidableEq α] [DecidableEq α']
    (A : Matrix α α' k) :
    ((1 : Matrix (Fin 1) (Fin 1) k) ⊗ₖ A) * permM k (Equiv.uniqueProd α' (Fin 1)) =
      permM k (Equiv.uniqueProd α (Fin 1)) * A := by
  rw [mul_permM, permM_mul]
  ext ⟨u, i⟩ j
  simp [Subsingleton.elim u default]

theorem kron_ru_nat [Fintype α] [Fintype α'] [DecidableEq α] [DecidableEq α']
    (A : Matrix α α' k) :
    (A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) k)) * permM k (Equiv.prodUnique α' (Fin 1)) =
      permM k (Equiv.prodUnique α (Fin 1)) * A := by
  rw [mul_permM, permM_mul]
  ext ⟨i, u⟩ j
  simp [Subsingleton.elim u default]

theorem perm_pentagon [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] :
    (permM k (Equiv.prodAssoc α β γ) ⊗ₖ (1 : Matrix δ δ k)) *
        (permM k (Equiv.prodAssoc α (β × γ) δ) *
          ((1 : Matrix α α k) ⊗ₖ permM k (Equiv.prodAssoc β γ δ))) =
      permM k (Equiv.prodAssoc (α × β) γ δ) * permM k (Equiv.prodAssoc α β (γ × δ)) := by
  rw [permM_kron_one, one_kron_permM, permM_trans, permM_trans, permM_trans]
  rfl

theorem perm_triangle [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    permM k (Equiv.prodAssoc α (Fin 1) β) *
        ((1 : Matrix α α k) ⊗ₖ permM k (Equiv.uniqueProd β (Fin 1))) =
      permM k (Equiv.prodUnique α (Fin 1)) ⊗ₖ (1 : Matrix β β k) := by
  rw [permM_kron_one, one_kron_permM, permM_trans]
  rfl

end KronLemmas

section Monoidal

open scoped Kronecker
open MonoidalCategory

variable [CommRing k]

/-- The isomorphism given by a bijection of index types. -/
def permIso {X Y : Mat k} (σ : X.ι ≃ Y.ι) : X ≅ Y where
  hom := permM k σ
  inv := permM k σ.symm
  hom_inv_id := by
    show permM k σ * permM k σ.symm = 1
    rw [permM_trans, Equiv.self_trans_symm, permM_refl]
  inv_hom_id := by
    show permM k σ.symm * permM k σ = 1
    rw [permM_trans, Equiv.symm_trans_self, permM_refl]

instance : MonoidalCategory (Mat k) where
  tensorObj X Y := ⟨.prod X.code Y.code⟩
  whiskerLeft X _ _ f := (1 : Matrix X.ι X.ι k) ⊗ₖ (show Matrix _ _ k from f)
  whiskerRight f Y := (show Matrix _ _ k from f) ⊗ₖ (1 : Matrix Y.ι Y.ι k)
  tensorHom f g := (show Matrix _ _ k from f) ⊗ₖ (show Matrix _ _ k from g)
  tensorUnit := ⟨.fin 1⟩
  associator X Y Z := permIso (Equiv.prodAssoc X.ι Y.ι Z.ι)
  leftUnitor X := permIso (Equiv.uniqueProd X.ι (Fin 1))
  rightUnitor X := permIso (Equiv.prodUnique X.ι (Fin 1))
  tensorHom_def _ _ := kron_eq_whisker _ _
  id_tensorHom_id _ _ := Matrix.one_kronecker_one
  tensorHom_comp_tensorHom _ _ _ _ := (Matrix.mul_kronecker_mul _ _ _ _).symm
  whiskerLeft_id _ _ := Matrix.one_kronecker_one
  id_whiskerRight _ _ := Matrix.one_kronecker_one
  associator_naturality _ _ _ := kron_assoc_nat _ _ _
  leftUnitor_naturality _ := kron_lu_nat _
  rightUnitor_naturality _ := kron_ru_nat _
  pentagon _ _ _ _ := perm_pentagon
  triangle _ _ := perm_triangle

instance : MonoidalPreadditive (Mat k) where
  whiskerLeft_zero := Matrix.kronecker_zero _
  zero_whiskerRight := Matrix.zero_kronecker _
  whiskerLeft_add _ _ := Matrix.kronecker_add _ _ _
  add_whiskerRight _ _ := Matrix.add_kronecker _ _ _

end Monoidal

section MapFunctor

open scoped Kronecker
open MonoidalCategory

variable {K : Type} [CommRing k] [CommRing K] {α β γ δ : Type}

/-- Base change of matrices along a ring homomorphism. -/
def mapF (φ : k →+* K) : Mat k ⥤ Mat K where
  obj X := ⟨X.code⟩
  map {X Y} f := (show Matrix X.ι Y.ι k from f).map φ
  map_id _ := Matrix.map_one φ φ.map_zero φ.map_one
  map_comp _ _ := Matrix.map_mul

instance (φ : k →+* K) : (mapF φ).Additive where
  map_add := Matrix.map_add φ φ.map_add _ _

theorem map_kron (φ : k →+* K) (A : Matrix α β k) (B : Matrix γ δ k) :
    (A ⊗ₖ B).map φ = A.map φ ⊗ₖ B.map φ := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp

theorem map_permM (φ : k →+* K) [DecidableEq β] (σ : α ≃ β) :
    (permM k σ).map φ = permM K σ := by
  ext i j
  rw [Matrix.map_apply, permM_apply, permM_apply, apply_ite φ, φ.map_one, φ.map_zero]

theorem map_kron_one [DecidableEq γ] (φ : k →+* K) (A : Matrix α β k) :
    (A ⊗ₖ (1 : Matrix γ γ k)).map φ = A.map φ ⊗ₖ (1 : Matrix γ γ K) := by
  rw [map_kron, Matrix.map_one φ φ.map_zero φ.map_one]

theorem map_one_kron [DecidableEq γ] (φ : k →+* K) (A : Matrix α β k) :
    ((1 : Matrix γ γ k) ⊗ₖ A).map φ = (1 : Matrix γ γ K) ⊗ₖ A.map φ := by
  rw [map_kron, Matrix.map_one φ φ.map_zero φ.map_one]

theorem mapF_natural_left [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (φ : k →+* K) (A : Matrix α β k) :
    (A.map φ ⊗ₖ (1 : Matrix γ γ K)) * (1 : Matrix (β × γ) (β × γ) K) =
      (1 : Matrix (α × γ) (α × γ) K) * (A ⊗ₖ (1 : Matrix γ γ k)).map φ := by
  rw [Matrix.mul_one, Matrix.one_mul, map_kron_one]

theorem mapF_natural_right [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (φ : k →+* K) (A : Matrix α β k) :
    ((1 : Matrix γ γ K) ⊗ₖ A.map φ) * (1 : Matrix (γ × β) (γ × β) K) =
      (1 : Matrix (γ × α) (γ × α) K) * ((1 : Matrix γ γ k) ⊗ₖ A).map φ := by
  rw [Matrix.mul_one, Matrix.one_mul, map_one_kron]

theorem mapF_assoc [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (φ : k →+* K) :
    ((1 : Matrix (α × β) (α × β) K) ⊗ₖ (1 : Matrix γ γ K)) *
        ((1 : Matrix ((α × β) × γ) ((α × β) × γ) K) *
          (permM k (Equiv.prodAssoc α β γ)).map φ) =
      permM K (Equiv.prodAssoc α β γ) *
        (((1 : Matrix α α K) ⊗ₖ (1 : Matrix (β × γ) (β × γ) K)) *
          (1 : Matrix (α × (β × γ)) (α × (β × γ)) K)) := by
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one, map_permM]

theorem mapF_left_unit [Fintype α] [DecidableEq α] (φ : k →+* K) :
    permM K (Equiv.uniqueProd α (Fin 1)) =
      ((1 : Matrix (Fin 1) (Fin 1) K) ⊗ₖ (1 : Matrix α α K)) *
        ((1 : Matrix (Fin 1 × α) (Fin 1 × α) K) *
          (permM k (Equiv.uniqueProd α (Fin 1))).map φ) := by
  rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.one_mul, map_permM]

theorem mapF_right_unit [Fintype α] [DecidableEq α] (φ : k →+* K) :
    permM K (Equiv.prodUnique α (Fin 1)) =
      ((1 : Matrix α α K) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) K)) *
        ((1 : Matrix (α × Fin 1) (α × Fin 1) K) *
          (permM k (Equiv.prodUnique α (Fin 1))).map φ) := by
  rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.one_mul, map_permM]

theorem mapF_id_nat [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β k) :
    A.map (RingHom.id k) * (1 : Matrix β β k) = (1 : Matrix α α k) * A := by
  rw [Matrix.mul_one, Matrix.one_mul]
  rfl

theorem mapF_comp_nat {L : Type} [CommRing L] [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (φ : k →+* K) (ψ : K →+* L) (A : Matrix α β k) :
    A.map (ψ.comp φ) * (1 : Matrix β β L) = (1 : Matrix α α L) * (A.map φ).map ψ := by
  rw [Matrix.mul_one, Matrix.one_mul]
  rfl

/-- Base change is (strictly) monoidal. -/
def mapFCore (φ : k →+* K) : (mapF φ).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f _ := mapF_natural_left φ f
  μIso_hom_natural_right _ f := mapF_natural_right φ f
  associativity _ _ _ := mapF_assoc φ
  left_unitality _ := mapF_left_unit φ
  right_unitality _ := mapF_right_unit φ

instance (φ : k →+* K) : (mapF φ).Monoidal := (mapFCore φ).toMonoidal

end MapFunctor

section Final

variable {K : Type} [CommRing k] [CommRing K]

theorem not_isZero_fin_one [Nontrivial K] : ¬ IsZero (⟨.fin 1⟩ : Mat K) := by
  intro h
  have h1 : (1 : Matrix (Fin 1) (Fin 1) K) = 0 := (IsZero.iff_id_eq_zero _).1 h
  have h2 := congrFun (congrFun h1 0) 0
  simp at h2

theorem not_full_mapF (φ : k →+* K) (x : K) (hx : ∀ q, φ q ≠ x) : ¬ (mapF φ).Full := by
  intro h
  obtain ⟨A, hA⟩ := (mapF φ).map_surjective (X := (⟨.fin 1⟩ : Mat k)) (Y := (⟨.fin 1⟩ : Mat k))
    (show Matrix (Fin 1) (Fin 1) K from Matrix.of fun _ _ => x)
  have h2 := congrFun (congrFun hA (0 : Fin 1)) (0 : Fin 1)
  exact hx _ h2

end Final

end Mat

open Polynomial in
/-- The big field: rational functions over `ℚ`. -/
abbrev BigField : Type := FractionRing ℚ[X]

/-- The two points of the base category. -/
inductive Pt : Type
  | small : Pt
  | big : Pt

/-- The field attached to a point. -/
def Pt.K : Pt → Type
  | .small => ℚ
  | .big => BigField

noncomputable instance Pt.instFieldK : (x : Pt) → Field x.K
  | .small => inferInstanceAs (Field ℚ)
  | .big => inferInstanceAs (Field BigField)

noncomputable instance : Category Pt where
  Hom X Y := Y.K →+* X.K
  id X := RingHom.id X.K
  comp f g := f.comp g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

open Polynomial in
/-- The inclusion of `ℚ` in the big field. -/
noncomputable def toBig : ℚ →+* BigField := (algebraMap ℚ[X] BigField).comp C

open Polynomial in
theorem toBig_ne (q : ℚ) : toBig q ≠ algebraMap ℚ[X] BigField X := by
  intro h
  have h2 : (C q : ℚ[X]) = X := IsFractionRing.injective ℚ[X] BigField h
  exact X_ne_C q h2.symm

end GivenExample

end Given_389036b4
