/-
The action of the quantum group on a tensor power, split into two bundles of factors.
-/
import Canon.Lemmas.QuantumInvariant.TorusKnot.TensorPowerRep
import Canon.Lemmas.QuantumInvariant.TensorLatticeOps
import Canon.QuantumInvariant.Braiding

/-!
# A tensor power split into two bundles

For matrices `A`, `A'` from a space to two tensor powers, `QuantumInvariant.pairMat φ₁ φ₂ A A'`
is the matrix from the tensor square of the space to a tensor power with `A` on the factors
`φ₁` and `A'` on the factors `φ₂`.  When the two bundles are the first and the last factors and
`A`, `A'` intertwine, it intertwines the coproduct with the action on the tensor power.
-/

open scoped Kronecker

namespace QuantumInvariant

open IsLinkValue SiteMatrix QuantumGroup

variable {K : Type*} [Field K] {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- The matrix with `A` on the factors `φ₁` and `A'` on the factors `φ₂`. -/
def pairMat {M a b : ℕ} (φ₁ : Fin a → Fin M) (φ₂ : Fin b → Fin M)
    (A : Matrix (Fin a → ι) σ K) (A' : Matrix (Fin b → ι) σ K) :
    Matrix (Fin M → ι) (σ × σ) K :=
  Matrix.of fun f p => A (f ∘ φ₁) p.1 * A' (f ∘ φ₂) p.2

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
/-- The value on a product of vectors. -/
theorem pairMat_mulVec {M a b : ℕ} (φ₁ : Fin a → Fin M) (φ₂ : Fin b → Fin M)
    (A : Matrix (Fin a → ι) σ K) (A' : Matrix (Fin b → ι) σ K) (x y : σ → K) :
    (pairMat φ₁ φ₂ A A').mulVec (fun p => x p.1 * y p.2) =
      fun f => A.mulVec x (f ∘ φ₁) * A'.mulVec y (f ∘ φ₂) := by
  funext f
  simp only [Matrix.mulVec, dotProduct, pairMat, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
/-- Products with a Kronecker product on the right. -/
theorem pairMat_mul_kronecker {M a b : ℕ} (φ₁ : Fin a → Fin M) (φ₂ : Fin b → Fin M)
    (A : Matrix (Fin a → ι) σ K) (A' : Matrix (Fin b → ι) σ K) (P Q : Matrix σ σ K) :
    pairMat φ₁ φ₂ A A' * (P ⊗ₖ Q) = pairMat φ₁ φ₂ (A * P) (A' * Q) := by
  ext f ⟨p, q⟩
  simp only [Matrix.mul_apply, pairMat, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq σ] [Fintype σ] [DecidableEq ι] in
/-- A sum of products of operators on the two bundles acts factorwise. -/
theorem mul_pairMat_eq {a b : ℕ}
    {Z : Matrix (Fin (a + b) → ι) (Fin (a + b) → ι) K}
    {X₁ X₂ : Matrix (Fin a → ι) (Fin a → ι) K} {Y₁ Y₂ : Matrix (Fin b → ι) (Fin b → ι) K}
    (hZ : ∀ f f' g g', Z (Fin.append f f') (Fin.append g g') =
      X₁ f g * Y₁ f' g' + X₂ f g * Y₂ f' g')
    (A : Matrix (Fin a → ι) σ K) (A' : Matrix (Fin b → ι) σ K) :
    Z * pairMat (Fin.castAdd b) (Fin.natAdd a) A A' =
      pairMat (Fin.castAdd b) (Fin.natAdd a) (X₁ * A) (Y₁ * A') +
        pairMat (Fin.castAdd b) (Fin.natAdd a) (X₂ * A) (Y₂ * A') := by
  ext h ⟨p, q⟩
  obtain ⟨⟨f, f'⟩, rfl⟩ := (Fin.appendEquiv a b).surjective h
  rw [Matrix.mul_apply, ← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, hZ, pairMat, Matrix.of_apply, Matrix.add_apply,
    Matrix.mul_apply, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
    Function.comp_def, Fin.append_left, Fin.append_right]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => by ring

omit [Fintype ι] [DecidableEq ι] in
/-- A tensor power of a matrix splits. -/
theorem powOp_append {a b : ℕ} (G : Matrix ι ι K) (f g : Fin a → ι) (f' g' : Fin b → ι) :
    powOp G (Fin.append f f') (Fin.append g g') = powOp G f g * powOp G f' g' := by
  simp only [powOp, Matrix.of_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : Kˣ)
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The entries of the operator of `E_i` with the last factor split off. -/
theorem slotE_snoc (i : I) {m : ℕ} (u v : Fin m → ι) (x y : ι) :
    slotE C s ρ i (m + 1) (Fin.snoc u x) (Fin.snoc v y) =
      (if x = y then slotE C s ρ i m u v else 0) +
        powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))) u v *
          ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) x y := by
  simp only [slotE_succ, Matrix.add_apply, extend_mul_single_last_apply, extend_apply,
    Fin.snoc_last, Fin.init_snoc]

/-- The entries of the operator of `F_i` with the last factor split off. -/
theorem slotF_snoc (i : I) {m : ℕ} (u v : Fin m → ι) (x y : ι) :
    slotF C s ρ i (m + 1) (Fin.snoc u x) (Fin.snoc v y) =
      slotF C s ρ i m u v *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) x y +
        if u = v then ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) x y else 0 := by
  simp only [slotF_succ, Matrix.add_apply, extend_mul_single_last_apply, single_apply,
    Fin.snoc_last, Fin.init_snoc]
  congr 1
  refine if_congr ⟨fun h => funext fun l => ?_, fun h l hl => ?_⟩ rfl rfl
  · simpa using h l.castSucc (Fin.castSucc_lt_last l).ne
  · obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hl
    simp [h]

omit [Fintype ι] [DecidableEq ι] in
/-- Appending agrees only for equal halves. -/
theorem append_eq_append_iff {a b : ℕ} (f g : Fin a → ι) (f' g' : Fin b → ι) :
    Fin.append f f' = Fin.append g g' ↔ f = g ∧ f' = g' := by
  refine ⟨fun h => ⟨funext fun l => ?_, funext fun l => ?_⟩, fun h => by rw [h.1, h.2]⟩
  · simpa using congrFun h (Fin.castAdd b l)
  · simpa using congrFun h (Fin.natAdd a l)

/-- The operator of `E_i` on a tensor power splits. -/
theorem slotE_append (i : I) {a : ℕ} : ∀ {b : ℕ} (f g : Fin a → ι) (f' g' : Fin b → ι),
    slotE C s ρ i (a + b) (Fin.append f f') (Fin.append g g') =
      slotE C s ρ i a f g * (1 : Matrix (Fin b → ι) (Fin b → ι) K) f' g' +
        powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))) f g *
          slotE C s ρ i b f' g'
  | 0, f, g, f', g' => by
    have e : ∀ (u : Fin a → ι) (v : Fin 0 → ι), Fin.append u v = u := fun u v =>
      funext fun i => Fin.append_left u v i
    rw [e, e, Subsingleton.elim f' g', Matrix.one_apply_eq, mul_one]
    simp [slotE]
  | b + 1, f, g, f', g' => by
    obtain ⟨f', x, rfl⟩ : ∃ u x, f' = Fin.snoc u x := ⟨_, _, (Fin.snoc_init_self f').symm⟩
    obtain ⟨g', y, rfl⟩ : ∃ u y, g' = Fin.snoc u y := ⟨_, _, (Fin.snoc_init_self g').symm⟩
    rw [Fin.append_snoc, Fin.append_snoc]
    show slotE C s ρ i ((a + b) + 1) _ _ = _
    rw [slotE_snoc, slotE_snoc, slotE_append i f g f' g', powOp_append, Matrix.one_apply,
      Matrix.one_apply]
    by_cases hxy : x = y <;> by_cases hfg : f' = g' <;>
      simp [hxy, hfg, Fin.snoc_inj] <;> ring

/-- The operator of `F_i` on a tensor power splits. -/
theorem slotF_append (i : I) {a : ℕ} : ∀ {b : ℕ} (f g : Fin a → ι) (f' g' : Fin b → ι),
    slotF C s ρ i (a + b) (Fin.append f f') (Fin.append g g') =
      slotF C s ρ i a f g *
          powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) f' g' +
        (1 : Matrix (Fin a → ι) (Fin a → ι) K) f g * slotF C s ρ i b f' g'
  | 0, f, g, f', g' => by
    have e : ∀ (u : Fin a → ι) (v : Fin 0 → ι), Fin.append u v = u := fun u v =>
      funext fun i => Fin.append_left u v i
    rw [e, e, Subsingleton.elim f' g', powOp_fin_zero, Matrix.one_apply_eq, mul_one]
    simp [slotF]
  | b + 1, f, g, f', g' => by
    obtain ⟨f', x, rfl⟩ : ∃ u x, f' = Fin.snoc u x := ⟨_, _, (Fin.snoc_init_self f').symm⟩
    obtain ⟨g', y, rfl⟩ : ∃ u y, g' = Fin.snoc u y := ⟨_, _, (Fin.snoc_init_self g').symm⟩
    rw [Fin.append_snoc, Fin.append_snoc]
    show slotF C s ρ i ((a + b) + 1) _ _ = _
    rw [slotF_snoc, slotF_snoc, slotF_append i f g f' g', Matrix.one_apply]
    have hp : ∀ (H : Matrix ι ι K), powOp H (Fin.snoc f' x : Fin (b + 1) → ι) (Fin.snoc g' y) =
        powOp H f' g' * H x y := fun H => by
      simp [powOp, Fin.prod_univ_castSucc]
    rw [hp]
    simp only [append_eq_append_iff]
    by_cases hfg : f = g <;> by_cases hfg' : f' = g' <;> simp [hfg, hfg'] <;> ring

end QuantumInvariant
