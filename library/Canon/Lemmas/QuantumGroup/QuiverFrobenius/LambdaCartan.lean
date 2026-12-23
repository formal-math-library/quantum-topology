/-
The entries of the block homomorphisms next to the diagonal.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentGauge
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.PowerInvariant

/-!
# The diagonal and the next entries of `Λ^±`

`Λ^+` takes values in lower and `Λ^-` in upper triangular matrices, and in diagonal ones when
`q = q⁻¹`.  An interval of indices gives a matrix of operators with the coproduct of matrix
coefficients, so it is determined by its values on the vector representation and its dual: the
diagonal entries are the actions of `K_(±ε_a)`, the next ones those of multiples of
`K_(ε_p) F_p` and of `K_(-ε_p) E_p`.

* `QuantumGroup.QuiverFrobenius.blockTriangular_detLambdaHom`: triangularity.
* `QuantumGroup.QuiverFrobenius.detLambdaHom_apply_self`, `detLambdaHom_true_succ`,
  `detLambdaHom_false_succ`: the entries.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped TensorProduct

namespace QuantumGroup.QuiverFrobenius

/-- The order of the indices in which the values of `Λ^σ` are upper triangular. -/
def side (σ : Bool) {n : ℕ} (a : Fin n) : ℤ := if σ then -(a : ℤ) else a

theorem side_injective (σ : Bool) {n : ℕ} : Function.Injective (side σ (n := n)) := fun a b h => by
  cases σ <;> simpa [side, Fin.ext_iff] using h

section Triangular

variable {k : Type*} [Field k] {q : kˣ}

/-- The blocks are triangular, and diagonal if `q = q⁻¹`. -/
theorem blockTriangular_glBlock {N : ℕ} (σ τ : Bool) (h : σ = τ ∨ q = q⁻¹) (p : kˣ)
    (hp : p = q ∨ p = q⁻¹) (i u : Fin N) : (glBlock p N σ i u).BlockTriangular (side τ) := by
  intro a b hab
  have hab' : a ≠ b := fun e => lt_irrefl _ (e ▸ hab)
  rcases h with rfl | hq
  · cases σ <;> simp [side] at hab
    · rw [glBlock_false_apply, if_neg (by tauto), if_neg (by omega), add_zero]
    · rw [glBlock_true_apply, if_neg (by tauto), if_neg (by omega), add_zero]
  · have hp' : p⁻¹ = p := by rcases hp with rfl | rfl <;> simp [← hq]
    cases σ
    · rw [glBlock_false_apply, if_neg (by tauto), hp', sub_self, ite_self, add_zero]
    · rw [glBlock_true_apply, if_neg (by tauto), hp', sub_self, ite_self, add_zero]

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

theorem blockTriangular_vertexFamily (v r : V) (σ τ : Bool) (h : σ = τ ∨ q = q⁻¹) (p : kˣ)
    (hp : p = q ∨ p = q⁻¹) (i u : Fin (d r)) :
    (vertexFamily d v (glBlock p (d v) σ) r i u).BlockTriangular (side τ) := by
  by_cases hr : r = v
  · subst hr
    rw [vertexFamily_self]
    exact blockTriangular_glBlock σ τ h p hp i u
  · rw [vertexFamily_ne d v _ hr, Matrix.one_apply]
    split_ifs
    exacts [blockTriangular_one, blockTriangular_zero]

variable {A : Type*} [Ring A] [Algebra k A]

/-- A matrix transformed by the blocks has triangular images. -/
theorem IsGauged.blockTriangular {v r c : V} {σ : Bool}
    {Λ : A →ₐ[k] Matrix (Fin (d v)) (Fin (d v)) A} {P : Matrix (Fin (d r)) (Fin (d c)) A}
    (h : IsGauged Λ (vertexFamily d v (glBlock q (d v) σ) r)
      (vertexFamily d v (glBlock q⁻¹ (d v) σ) c) P) (τ : Bool) (hτ : σ = τ ∨ q = q⁻¹)
    (i : Fin (d r)) (j : Fin (d c)) : (Λ (P i j)).BlockTriangular (side τ) := fun a b hab => by
  rw [h.apply]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
  rw [((blockTriangular_vertexFamily v r σ τ hτ q (.inl rfl) i u).mul
    (blockTriangular_vertexFamily v c σ τ hτ q⁻¹ (.inr rfl) w j)) hab, zero_smul]

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- **`Λ^σ_v` is triangular**, and diagonal if `q = q⁻¹`. -/
theorem blockTriangular_detLambdaHom (v : Q.I₀) (σ τ : Bool) (hτ : σ = τ ∨ q = q⁻¹)
    (f : DetLocalizedQuantumQuiverAlgebra q Q d) :
    (detLambdaHom q Q d v σ f).BlockTriangular (side τ) := by
  have h : ∀ g, (lambdaHom q Q d v σ g).BlockTriangular (side τ) := fun g => by
    have hS := isExchangeFamily_glBlock (q := q) d v σ
    induction g using localizedInduction with
    | scalar r =>
      rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      exact blockTriangular_diagonal _
    | gen x i j => exact (isGauged_gaugeHom_gen hS x).blockTriangular τ hτ i j
    | sourceInv e i j => exact (isGauged_gaugeHom_sourceInv hS e).blockTriangular τ hτ i j
    | targetInv e i j => exact (isGauged_gaugeHom_targetInv hS e).blockTriangular τ hτ i j
    | add a b ha hb => rw [map_add]; exact ha.add hb
    | mul a b ha hb => rw [map_mul]; exact ha.mul hb
  obtain ⟨g, rfl⟩ := (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).surjective f
  rw [detLambdaHom_localizationEquiv]
  exact (h g).map (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d)

end Triangular

open ReductiveDatum

variable {q : ℂˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {n : Type*} [Fintype n] [DecidableEq n]
  {ρ : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d)}

/-- Elements with the coproduct and counit of matrix coefficients give a homomorphism to
matrices. -/
def comatrixHom {H A : Type*} [Ring H] [Bialgebra ℂ H] [Ring A] [Algebra ℂ A]
    (M : Bialgebra.ModuleAlgebra ℂ H A) (h : n → n → H)
    (hΔ : ∀ a b, Coalgebra.comul (R := ℂ) (h a b) = ∑ m, h a m ⊗ₜ h m b)
    (hε : ∀ a b, Coalgebra.counit (R := ℂ) (h a b) = (1 : Matrix n n ℂ) a b) :
    A →ₐ[ℂ] Matrix n n A :=
  AlgHom.ofLinearMap
    { toFun := fun f => Matrix.of fun a b => M.act (h a b) f
      map_add' := fun f g => Matrix.ext fun a b => (M.act (h a b)).map_add f g
      map_smul' := fun c f => Matrix.ext fun a b => (M.act (h a b)).map_smul c f }
    (Matrix.ext fun a b => (M.act_one _).trans (by
      rw [hε, Matrix.one_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul]))
    fun f g => Matrix.ext fun a b => (M.act_mul _ f g).trans (by
      simp [hΔ, TensorProduct.sum_tmul, Matrix.mul_apply])

/-- **Operators on an interval of indices are those of elements with the coproduct of matrix
coefficients whose values on the vector representation and its dual are the blocks.** -/
theorem detLambdaHom_eq_act (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ)
    (v : Q.I₀) (σ : Bool) (e : n → Fin (d v)) (he : Function.Injective e)
    (hmid : ∀ a b x, side σ (e a) ≤ side σ x → side σ x ≤ side σ (e b) → x ∈ Set.range e)
    (h : n → n → VertexUq d q v)
    (hΔ : ∀ a b, Coalgebra.comul (R := ℂ) (h a b) = ∑ m, h a m ⊗ₜ h m b)
    (hε : ∀ a b, Coalgebra.counit (R := ℂ) (h a b) = (1 : Matrix n n ℂ) a b)
    (hrow : ∀ i u a b, glBlock q (d v) σ i u (e a) (e b) = vectorRep (d v) q (h a b) u i)
    (hcol : ∀ w j a b, glBlock q⁻¹ (d v) σ w j (e a) (e b) =
      dualVectorRep (d v) q (h a b) w j)
    (f : DetLocalizedQuantumQuiverAlgebra q Q d) (a b : n) :
    detLambdaHom q Q d v σ f (e a) (e b) = (ρ.atVertex v).act (h a b) f := by
  have hsum : ∀ {R : Type} [AddCommMonoid R] (a b : n) (F : Fin (d v) → R),
      (∀ x, ¬(side σ (e a) ≤ side σ x ∧ side σ x ≤ side σ (e b)) → F x = 0) →
      ∑ x, F x = ∑ m, F (e m) := fun {R} _ a b F hF =>
    (Fintype.sum_of_injective e he _ F (fun x hx => hF x fun h' => hx (hmid a b x h'.1 h'.2))
      fun _ => rfl).symm
  let Φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ]
      Matrix n n (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    AlgHom.ofLinearMap
      { toFun := fun f => (detLambdaHom q Q d v σ f).submatrix e e
        map_add' := fun f g => by rw [map_add]; rfl
        map_smul' := fun c f => by rw [map_smul]; rfl }
      (by simp [submatrix_one e he])
      fun f g => Matrix.ext fun a b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, submatrix_apply, Matrix.mul_apply]
        refine (Fintype.sum_of_injective e he _ _ (fun x hx => ?_) fun _ => rfl).symm
        by_cases h1 : side σ (e a) ≤ side σ x
        · by_cases h2 : side σ x ≤ side σ (e b)
          · exact absurd (hmid a b x h1 h2) hx
          · rw [blockTriangular_detLambdaHom v σ σ (.inl rfl) g (not_le.1 h2), mul_zero]
        · rw [blockTriangular_detLambdaHom v σ σ (.inl rfl) f (not_le.1 h1), zero_mul]
  suffices hΦ : Φ = comatrixHom (ρ.atVertex v) h hΔ hε by
    have := congrFun (congrFun (DFunLike.congr_fun hΦ f) a) b
    simpa [Φ, comatrixHom] using this
  refine DetLocalizedQuantumQuiverAlgebra.algHom_ext fun x i j => Matrix.ext fun a b => ?_
  simp only [Φ, comatrixHom, AlgHom.ofLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.submatrix_apply, Matrix.of_apply]
  rw [(isGauged_detLambdaHom_gen v σ x).apply, act_gen_eq v hρ, actSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_apply, kronRep_of_comul _ _ _ _ _ (hΔ a b), Matrix.sum_apply,
    hsum a b _ fun y hy => ?_]
  · refine congrArg (· • _) (Finset.sum_congr rfl fun m _ => ?_)
    rw [kroneckerMap_apply]
    congr 1
    · generalize Q.doubledSource x = r at i u ⊢
      by_cases hr : r = v
      · subst hr
        rw [vertexFamily_self, vertexRep_self]
        exact hrow i u a m
      · rw [vertexFamily_ne d v _ hr, vertexRep_ne d q hr, scalarRep_apply, hε]
        by_cases hiu : i = u <;> simp [Matrix.one_apply, hiu, eq_comm, he.eq_iff]
    · generalize Q.doubledTarget x = c at j w ⊢
      by_cases hc : c = v
      · subst hc
        rw [vertexFamily_self, dualVertexRep_self]
        exact hcol w j m b
      · rw [vertexFamily_ne d v _ hc, dualVertexRep_ne d q hc, scalarRep_apply, hε]
        by_cases hwj : w = j <;> simp [Matrix.one_apply, hwj, eq_comm, he.eq_iff]
  · by_cases h1 : side σ (e a) ≤ side σ y
    · rw [blockTriangular_vertexFamily v _ σ σ (.inl rfl) q⁻¹ (.inr rfl) w j
        (not_le.1 fun h2 => hy ⟨h1, h2⟩), mul_zero]
    · rw [blockTriangular_vertexFamily v _ σ σ (.inl rfl) q (.inl rfl) i u (not_le.1 h1),
        zero_mul]

/-- The coproduct of a product of a grouplike element and an element with two terms. -/
theorem comul_grouplike_mul_add {H : Type*} [Ring H] [Bialgebra ℂ H] {g x a b c e : H}
    (hg : Coalgebra.comul (R := ℂ) g = g ⊗ₜ g)
    (hx : Coalgebra.comul (R := ℂ) x = a ⊗ₜ b + c ⊗ₜ e) :
    Coalgebra.comul (R := ℂ) (g * x) = (g * a) ⊗ₜ (g * b) + (g * c) ⊗ₜ (g * e) := by
  simp [Bialgebra.comul_mul, hg, hx, mul_add]

/-- The coweight `±ε_a^*` with the sign of `σ`. -/
def signedCoweight (σ : Bool) {N : ℕ} (a : Fin N) : (Fin N → ℤ) →+ ℤ :=
  (if σ then 1 else -1 : ℤ) • Pi.evalAddMonoidHom (fun _ => ℤ) a

theorem signedCoweight_single (σ : Bool) {N : ℕ} (a i : Fin N) :
    signedCoweight σ a (Pi.single i 1) = if a = i then (if σ then 1 else -1) else 0 := by
  rw [signedCoweight, AddMonoidHom.smul_apply, Pi.evalAddMonoidHom_apply, Pi.single_apply]
  split_ifs <;> simp

theorem signedCoweight_add_root (σ : Bool) {N : ℕ} (p : Fin (N - 1)) :
    signedCoweight σ (lowIdx p) + (if σ then -1 else 1 : ℤ) • (gl N).latticeDatum.root p =
      signedCoweight σ (highIdx p) := by
  refine AddMonoidHom.functions_ext' _ _ _ fun i => AddMonoidHom.ext_int ?_
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.single_apply, AddMonoidHom.add_apply,
    AddMonoidHom.smul_apply, latticeDatum_gl_root, coroot_single, signedCoweight_single]
  cases σ <;> simp <;> grind [lowIdx_ne_highIdx]

variable (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ) (v : Q.I₀)
include hρ

/-- The diagonal entries are the actions of `K_(±ε_a)`. -/
theorem detLambdaHom_apply_self (σ : Bool) (a : Fin (d v))
    (f : DetLocalizedQuantumQuiverAlgebra q Q d) :
    detLambdaHom q Q d v σ f a a =
      (ρ.atVertex v).act (RestrictedUq.K _ ℂ q (signedCoweight σ a)) f := by
  refine detLambdaHom_eq_act (n := Unit) hρ v σ (fun _ => a) (fun _ _ _ => rfl)
    (fun _ _ x h1 h2 => ⟨(), side_injective σ (le_antisymm h1 h2)⟩)
    (fun _ _ => RestrictedUq.K _ ℂ q (signedCoweight σ a)) (fun _ _ => by simp [RestrictedUq.comul_K])
    (fun _ _ => by simp [RestrictedUq.counit_K]) (fun i u _ _ => ?_) (fun w j _ _ => ?_) f () ()
  · rw [vectorRep_K, kMat, Matrix.diagonal_apply, signedCoweight_single]
    cases σ
    · rw [glBlock_false_apply]; split_ifs <;> simp <;> grind
    · rw [glBlock_true_apply]; split_ifs <;> simp <;> grind
  · rw [dualVectorRep_K, kMat, Matrix.diagonal_apply, AddMonoidHom.neg_apply,
      signedCoweight_single]
    cases σ
    · rw [glBlock_false_apply]; split_ifs <;> simp <;> grind
    · rw [glBlock_true_apply]; split_ifs <;> simp <;> grind

/-- The entry below the diagonal of `Λ^+` is `(q - q⁻¹) K_(ε_p) F_p`. -/
theorem detLambdaHom_true_succ (p : Fin (d v - 1)) (f : DetLocalizedQuantumQuiverAlgebra q Q d) :
    detLambdaHom q Q d v true f (highIdx p) (lowIdx p) =
      ((q : ℂ) - ↑q⁻¹) • (ρ.atVertex v).act (RestrictedUq.K _ ℂ q (signedCoweight true (lowIdx p)) *
        RestrictedUq.F _ ℂ q p 1) f := by
  let K := fun a => RestrictedUq.K (gl (d v)).latticeDatum ℂ q (signedCoweight true a)
  let h : Matrix (Fin 2) (Fin 2) (VertexUq d q v) := !![K (lowIdx p), 0;
    ((q : ℂ) - ↑q⁻¹) • (K (lowIdx p) * RestrictedUq.F _ ℂ q p 1), K (highIdx p)]
  refine Eq.trans (detLambdaHom_eq_act hρ v true ![lowIdx p, highIdx p]
    (by intro a b; fin_cases a <;> fin_cases b <;> simp) (fun a b x => ?_) h (fun a b => ?_)
    (fun a b => ?_) (fun i u a b => ?_) (fun w j a b => ?_) f 1 0) ?_
  · fin_cases a <;> fin_cases b <;>
      simp [side, lowIdx, highIdx, Fin.ext_iff] <;> omega
  · have hK : K (lowIdx p) * RestrictedUq.K _ ℂ q (-(gl (d v)).latticeDatum.root p) =
        K (highIdx p) := by
      rw [RestrictedUq.K_mul_K, ← neg_one_zsmul]
      exact congrArg _ (signedCoweight_add_root true p)
    have hX : Coalgebra.comul (R := ℂ) (K (lowIdx p) * RestrictedUq.F _ ℂ q p 1) = _ :=
      comul_grouplike_mul_add (RestrictedUq.comul_K _ _ _ _) (RestrictedUq.comul_F_one _ _ _ _)
    rw [hK, mul_one] at hX
    fin_cases a <;> fin_cases b <;>
      simp [h, K, RestrictedUq.comul_K, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        -Bialgebra.comul_mul]
    simp only [K] at hX
    rw [hX]
    simp [smul_add, add_comm]
  · fin_cases a <;> fin_cases b <;>
      simp [h, K, RestrictedUq.counit_K, Bialgebra.counit_mul, RestrictedUq.counit_F]
  · fin_cases a <;> fin_cases b <;>
      simp [h, K, glBlock_true_apply, vectorRep_K, vectorRep_F, kMat, fMat, Matrix.diagonal_apply,
        signedCoweight_single, Matrix.single_apply, lowIdx, highIdx, Fin.ext_iff, Fin.lt_def] <;>
      (try split_ifs) <;> (try simp) <;> grind
  · fin_cases a <;> fin_cases b <;>
      simp [h, K, glBlock_true_apply, dualVectorRep_K, dualVectorRep_F, kMat,
        Matrix.diagonal_apply, signedCoweight_single, Matrix.single_apply, lowIdx, highIdx,
        Fin.ext_iff, Fin.lt_def] <;>
      (try split_ifs) <;> (try simp) <;> grind
  · simp [h, K]

/-- The entry above the diagonal of `Λ^-` is `(1 - q²) K_(-ε_p) E_p`. -/
theorem detLambdaHom_false_succ (p : Fin (d v - 1)) (f : DetLocalizedQuantumQuiverAlgebra q Q d) :
    detLambdaHom q Q d v false f (lowIdx p) (highIdx p) =
      (-(((q : ℂ) - ↑q⁻¹) * q)) • (ρ.atVertex v).act
        (RestrictedUq.K _ ℂ q (signedCoweight false (lowIdx p)) * RestrictedUq.E _ ℂ q p 1) f := by
  let K := fun a => RestrictedUq.K (gl (d v)).latticeDatum ℂ q (signedCoweight false a)
  let h : Matrix (Fin 2) (Fin 2) (VertexUq d q v) := !![K (lowIdx p),
    (-(((q : ℂ) - ↑q⁻¹) * q)) • (K (lowIdx p) * RestrictedUq.E _ ℂ q p 1); 0, K (highIdx p)]
  refine Eq.trans (detLambdaHom_eq_act hρ v false ![lowIdx p, highIdx p]
    (by intro a b; fin_cases a <;> fin_cases b <;> simp) (fun a b x => ?_) h (fun a b => ?_)
    (fun a b => ?_) (fun i u a b => ?_) (fun w j a b => ?_) f 0 1) ?_
  · fin_cases a <;> fin_cases b <;>
      simp [side, lowIdx, highIdx, Fin.ext_iff] <;> omega
  · have hK : K (lowIdx p) * RestrictedUq.K _ ℂ q ((gl (d v)).latticeDatum.root p) =
        K (highIdx p) := by
      rw [RestrictedUq.K_mul_K, ← one_zsmul ((gl (d v)).latticeDatum.root p)]
      exact congrArg _ (signedCoweight_add_root false p)
    have hX : Coalgebra.comul (R := ℂ) (K (lowIdx p) * RestrictedUq.E _ ℂ q p 1) = _ :=
      comul_grouplike_mul_add (RestrictedUq.comul_K _ _ _ _) (RestrictedUq.comul_E_one _ _ _ _)
    rw [hK, mul_one] at hX
    fin_cases a <;> fin_cases b <;>
      simp [h, K, RestrictedUq.comul_K, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        -Bialgebra.comul_mul]
    simp only [K] at hX
    rw [hX]
    simp [smul_add, add_comm]
  · fin_cases a <;> fin_cases b <;>
      simp [h, K, RestrictedUq.counit_K, Bialgebra.counit_mul, RestrictedUq.counit_E]
  · fin_cases a <;> fin_cases b <;>
      simp [h, K, glBlock_false_apply, vectorRep_K, vectorRep_E, kMat, eMat, Matrix.diagonal_apply,
        signedCoweight_single, Matrix.single_apply, lowIdx, highIdx, Fin.ext_iff, Fin.lt_def] <;>
      (try split_ifs) <;> (try simp) <;> grind
  · fin_cases a <;> fin_cases b <;>
      simp [h, K, glBlock_false_apply, dualVectorRep_K, dualVectorRep_E, kMat,
        Matrix.diagonal_apply, signedCoweight_single, Matrix.single_apply, lowIdx, highIdx,
        Fin.ext_iff, Fin.lt_def] <;>
      (try split_ifs) <;> (try simp) <;> grind
  · simp [h, K]

end QuantumGroup.QuiverFrobenius

end
