/-
The moment map of a quiver is a quantum moment map.
-/
import Canon.FurtherTheory.QuantumDModule.MomentMap
import Canon.Lemmas.ChainFactorization.QuiverMomentReflection
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Equivariant
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.GlLOperator
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentNormalise
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionCoaction

/-!
# The quantum moment map of a quiver

Lusztig's quantum group of `GL_n` acts on the reflection algebra `O_q(GL_n)` by the adjoint action
and coacts on it through its L-operators.  The moment matrices of a quiver are the images of the
generating matrices under algebra maps `O_q(GL_(d v)) → D_q(Mat(Q, d))°`, and these are quantum
moment maps.

## Main definitions

* `QuantumGroup.QuiverFrobenius.glCoaction`: the coaction on `O_q(GL_n)`.
* `QuantumGroup.QuiverFrobenius.glAdjointAction`: the adjoint action on `O_q(GL_n)`.

## Main results

* `QuantumGroup.QuiverFrobenius.IsLOperatorPair.isQuantumMomentMap`: a criterion on the generating
  matrix.
* `QuantumGroup.QuiverFrobenius.exists_isQuantumMomentMap_momentMap`: the moment matrices form a
  quantum moment map.
-/

noncomputable section

open Matrix WithConv
open scoped TensorProduct

namespace QuantumGroup.QuiverFrobenius

open FurtherTheory ReductiveDatum

section Mul

variable {k : Type*} [CommRing k] {q : kˣ} {H : Type*} [Ring H] [HopfAlgebra k H] {N : ℕ}
  {A : Type*} [Ring A] [Algebra k A]

/-- If `F (L ▷ a) = (M ▷ a) F` for all `a`, then `F a` is the sum of the `(M S(L) ▷ a) F`. -/
theorem mul_eq_sum_act {L M : Matrix (Fin N) (Fin N) H} (hL : Hopf.IsComatrix k L)
    (act : Bialgebra.ModuleAlgebra k H A) {F : Matrix (Fin N) (Fin N) A}
    (hF : ∀ a i j, ∑ m, F i m * act.act (L m j) a = ∑ m, act.act (M i m) a * F m j)
    (a : A) (i l : Fin N) :
    F i l * a = ∑ m, ∑ j, act.act (M i m * HopfAlgebra.antipode k (L j l)) a * F m j := by
  have h1 : ∀ j, ∑ m, F i m * act.act (L m j * HopfAlgebra.antipode k (L j l)) a =
      ∑ m, act.act (M i m * HopfAlgebra.antipode k (L j l)) a * F m j := fun j => by
    simpa only [map_mul, Module.End.mul_apply] using
      hF (act.act (HopfAlgebra.antipode k (L j l)) a) i j
  rw [Finset.sum_comm, ← Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  have h2 : ∀ m, ∑ j, F i m * act.act (L m j * HopfAlgebra.antipode k (L j l)) a =
      if m = l then F i m * a else 0 := fun m => by
    have e := congrFun (congrFun (mul_map_antipode hL) m) l
    rw [Matrix.mul_apply] at e
    simp only [Matrix.map_apply] at e
    rw [← Finset.mul_sum, ← LinearMap.sum_apply, ← map_sum, e, Matrix.one_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun m _ => h2 m]
  simp

/-- The exchange with the inverse matrix. -/
theorem inv_mul_act {L M : Matrix (Fin N) (Fin N) H}
    (act : Bialgebra.ModuleAlgebra k H A) {F F' : Matrix (Fin N) (Fin N) A} (h₁ : F * F' = 1)
    (h₂ : F' * F = 1)
    (hF : ∀ a i j, ∑ m, F i m * act.act (L m j) a = ∑ m, act.act (M i m) a * F m j)
    (a : A) (i j : Fin N) :
    ∑ m, F' i m * act.act (M m j) a = ∑ m, act.act (L i m) a * F' m j := by
  let X : Matrix (Fin N) (Fin N) A := Matrix.of fun i j => act.act (L i j) a
  let Y : Matrix (Fin N) (Fin N) A := Matrix.of fun i j => act.act (M i j) a
  have e : F * X = Y * F := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact hF a i j
  have e' : F' * Y = X * F' := by
    calc F' * Y = F' * (Y * F) * F' := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h₁, Matrix.mul_one]
      _ = X * F' := by rw [← e, ← Matrix.mul_assoc F', h₂, Matrix.one_mul]
  have := congrFun (congrFun e' i) j
  rwa [Matrix.mul_apply, Matrix.mul_apply] at this

set_option backward.isDefEq.respectTransparency false in
/-- The image of an entry of the inverse matrix. -/
theorem IsLOperatorPair.coactHom_inv {L M : Matrix (Fin N) (Fin N) H} (h : IsLOperatorPair q L M)
    (i l : Fin N) : h.coactHom (reflInv q N i l) =
      ∑ a, ∑ b, (L i a * HopfAlgebra.antipode k (M b l)) ⊗ₜ reflInv q N a b := by
  refine (reflectionLift_inv _ _ _ i l).trans ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine (congrArg (· * _) (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _)).trans
    ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_)
  rw [mul_one, one_mul, mul_one]

/-- The moment map equation holds for products. -/
theorem moment_mul {O : Type*} [Ring O] [Algebra k O] {act : Bialgebra.ModuleAlgebra k H A}
    {δ : O →ₐ[k] H ⊗[k] O} {μ : O →ₐ[k] A} {x y : O}
    (hx : ∀ a, μ x * a = LinearMap.mul' k A
      (TensorProduct.map (act.act.toLinearMap.flip a) μ.toLinearMap (δ x)))
    (hy : ∀ a, μ y * a = LinearMap.mul' k A
      (TensorProduct.map (act.act.toLinearMap.flip a) μ.toLinearMap (δ y))) (a : A) :
    μ (x * y) * a = LinearMap.mul' k A
      (TensorProduct.map (act.act.toLinearMap.flip a) μ.toLinearMap (δ (x * y))) := by
  rw [map_mul, mul_assoc, hy, map_mul]
  generalize δ y = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w w' hw hw' => simp only [map_add, mul_add, hw, hw']
  | tmul g z =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, ← mul_assoc]
    refine (congrArg (· * μ z) (hx (act.act g a))).trans ?_
    generalize δ x = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, add_mul, hw, hw']
    | tmul g' z' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, LinearMap.mul'_apply]
      simp [mul_assoc]

/-- The moment map equation follows from that on generators. -/
theorem moment_of_adjoin {O : Type*} [Ring O] [Algebra k O] {act : Bialgebra.ModuleAlgebra k H A}
    {δ : O →ₐ[k] H ⊗[k] O} {μ : O →ₐ[k] A} {s : Set O} (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ x ∈ s, ∀ a, μ x * a = LinearMap.mul' k A
      (TensorProduct.map (act.act.toLinearMap.flip a) μ.toLinearMap (δ x))) (x : O) (a : A) :
    μ x * a = LinearMap.mul' k A
      (TensorProduct.map (act.act.toLinearMap.flip a) μ.toLinearMap (δ x)) := by
  revert a
  refine Algebra.adjoin_induction (s := s) (p := fun x _ => ∀ a, μ x * a = LinearMap.mul' k A
    (TensorProduct.map (act.act.toLinearMap.flip a) μ.toLinearMap (δ x))) h (fun r a => ?_)
    (fun x y _ _ hx hy a => ?_) (fun x y _ _ hx hy => moment_mul hx hy)
    (hs ▸ Algebra.mem_top : x ∈ Algebra.adjoin k s)
  · rw [AlgHom.commutes, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
      TensorProduct.map_tmul, LinearMap.mul'_apply]
    simp [Algebra.algebraMap_eq_smul_one]
  · rw [map_add, add_mul, hx, hy, map_add, map_add, map_add]

/-- The moment map equation of a reflection matrix. -/
theorem IsLOperatorPair.moment_eq {L M : Matrix (Fin N) (Fin N) H} (h : IsLOperatorPair q L M)
    (act : Bialgebra.ModuleAlgebra k H A) (μ : ReflectionAlgebra q N →ₐ[k] A)
    (hμ : ∀ a i j, ∑ m, μ (reflGen q N i m) * act.act (L m j) a =
      ∑ m, act.act (M i m) a * μ (reflGen q N m j)) (x : ReflectionAlgebra q N) (a : A) :
    μ x * a = LinearMap.mul' k A
      (TensorProduct.map (act.act.toLinearMap.flip a) μ.toLinearMap (h.coactHom x)) := by
  refine moment_of_adjoin (adjoin_reflGen_union k q N) ?_ x a
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) a
  · simp only [h.coactHom_gen, map_sum]
    exact mul_eq_sum_act h.left act (F := (reflGen q N).map μ) hμ a x.1 x.2
  · simp only [h.coactHom_inv, map_sum]
    exact mul_eq_sum_act h.right act (F := (reflInv q N).map μ)
      (inv_mul_act act (map_mul_map_eq_one μ (isReflection_reflGen q).2.1)
        (map_mul_map_eq_one μ (isReflection_reflGen q).2.2) hμ) a x.1 x.2

end Mul

section Complex

variable {q : ℂˣ} {H : Type*} [Ring H] [HopfAlgebra ℂ H] {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- **A reflection matrix that transforms as an endomorphism and satisfies the moment map equation
gives a quantum moment map.** -/
theorem IsLOperatorPair.isQuantumMomentMap {L M : Matrix (Fin N) (Fin N) H}
    (h : IsLOperatorPair q L M) {ρ σ : H →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hρ : IsExchangePair q ρ σ) (ad : Bialgebra.ModuleAlgebra ℂ H (ReflectionAlgebra q N))
    (had : ∀ x a, ad.act x a = (hρ.adjointHom a).ofConv x) (act : Bialgebra.ModuleAlgebra ℂ H A)
    (μ : ReflectionAlgebra q N →ₐ[ℂ] A)
    (hμ : ∀ a i j, ∑ m, μ (reflGen q N i m) * act.act (L m j) a =
      ∑ m, act.act (M i m) a * μ (reflGen q N m j))
    (hg : IsGaugedBy ρ σ (actionHom act) ((reflGen q N).map μ)) :
    IsQuantumMomentMap h.coaction ad act μ where
  map_act x a := by
    refine ((orbit_eq_iff act μ ad (BialgHom.id ℂ H)).1 (reflectionAlgHom_ext fun i j =>
      WithConv.ext (LinearMap.ext fun x => ?_)) x a).symm
    change act.act x (μ (reflGen q N i j)) = μ (ad.act x (reflGen q N i j))
    rw [had, hρ.isGaugedBy_reflGen.apply, map_sum]
    simp only [map_smul]
    exact hg.apply i j x
  mul_eq x a := h.moment_eq act μ hμ x a

end Complex

section Map

variable {k : Type*} [CommRing k] {q : kˣ} {K H : Type*} [Ring K] [HopfAlgebra k K] [Ring H]
  [HopfAlgebra k H] {N : ℕ} (f : K →ₐc[k] H)

/-- The image of a comatrix. -/
theorem isComatrix_map {X : Matrix (Fin N) (Fin N) K} (h : Hopf.IsComatrix k X) :
    Hopf.IsComatrix k (X.map f) where
  comul_eq a b := by
    rw [Matrix.map_apply, ← CoalgHomClass.map_comp_comul_apply, h.comul_eq, map_sum]
    rfl
  counit_eq a b := by rw [Matrix.map_apply, CoalgHomClass.counit_comp_apply, h.counit_eq]

/-- The image of a pair of L-operators. -/
theorem IsLOperatorPair.map {L M : Matrix (Fin N) (Fin N) K} (h : IsLOperatorPair q L M) :
    IsLOperatorPair q (L.map f) (M.map f) :=
  ⟨isComatrix_map f h.left, isComatrix_map f h.right, (h.exch₁.map (f : K →ₐ[k] H)).exch,
    (h.exch₂.map (f : K →ₐ[k] H)).exch, (h.exch₃.map (f : K →ₐ[k] H)).exch⟩

end Map

variable (n : ℕ) (q : ℂˣ)

/-- The two L-operators of `GL_n` form a pair. -/
theorem isLOperatorPair_restrictedLOp :
    IsLOperatorPair q (restrictedLOp n q true) (restrictedLOp n q false) where
  left := ⟨comul_restrictedLOp q true, counit_restrictedLOp q true⟩
  right := ⟨comul_restrictedLOp q false, counit_restrictedLOp q false⟩
  exch_left := rMat_mul_restrictedLOp q (AlgHom.id ℂ _) true true (.inl rfl)
  exch_right := rMat_mul_restrictedLOp q (AlgHom.id ℂ _) false false (.inr rfl)
  exch_mixed := rMat_mul_restrictedLOp q (AlgHom.id ℂ _) false true (.inl rfl)

/-- The same in Lusztig's quantum group with the divided powers of the torus. -/
theorem isLOperatorPair_lusztig :
    IsLOperatorPair q ((restrictedLOp n q true).map (LusztigUq.ofRestricted (gl n).latticeDatum q))
      ((restrictedLOp n q false).map (LusztigUq.ofRestricted (gl n).latticeDatum q)) :=
  (isLOperatorPair_restrictedLOp n q).map (LusztigUq.ofRestricted (gl n).latticeDatum q)

/-- The **natural coaction** of Lusztig's quantum group of `GL_n` on `O_q(GL_n)`: it takes the
generating matrix `F` to `M F L⁻¹` for the matrices `L` and `M` of the L-operators `(π ⊗ 1) R` and
`(π ⊗ 1) R₂₁⁻¹` of the vector representation `π`, acting on rows. -/
def glCoaction :
    Bialgebra.ComoduleAlgebra ℂ (LusztigUq (gl n).latticeDatum q) (ReflectionAlgebra q n) :=
  (isLOperatorPair_lusztig n q).coaction

/-- The **adjoint action** of Lusztig's quantum group of `GL_n` on `O_q(GL_n)`: the generating
matrix transforms as an endomorphism of the vector representation. -/
def glAdjointAction :
    Bialgebra.ModuleAlgebra ℂ (LusztigUq (gl n).latticeDatum q) (ReflectionAlgebra q n) :=
  (isExchangePair_full n q).exists_adjointAction.choose

variable {n q}

/-- The coaction on a generator, by the L-operators `M` and `L`. -/
theorem glCoaction_coact_reflGen (i l : Fin n) : (glCoaction n q).coact (reflGen q n i l) =
    ∑ a, ∑ b,
      ((restrictedLOp n q false).map (LusztigUq.ofRestricted (gl n).latticeDatum q) i a *
        HopfAlgebra.antipode ℂ
          ((restrictedLOp n q true).map (LusztigUq.ofRestricted (gl n).latticeDatum q) b l)) ⊗ₜ
        reflGen q n a b :=
  (isLOperatorPair_lusztig n q).coactHom_gen i l

/-- The adjoint action on a generator. -/
theorem glAdjointAction_act_reflGen (h : LusztigUq (gl n).latticeDatum q) (i j : Fin n) :
    (glAdjointAction n q).act h (reflGen q n i j) = ∑ x : Fin n × Fin n,
      kronRep (fullVectorRep n q) (fullDualVectorRep n q) h x (i, j) • reflGen q n x.1 x.2 :=
  ((isExchangePair_full n q).exists_adjointAction.choose_spec h _).trans
    ((isExchangePair_full n q).isGaugedBy_reflGen.apply i j h)

/-- The moment map equation for the image of two matrices under a homomorphism of bialgebras. -/
theorem sum_mul_act_map {k : Type*} [CommRing k] {K H : Type*} [Ring K] [Bialgebra k K] [Ring H]
    [Bialgebra k H] (f : K →ₐc[k] H) {A : Type*} [Ring A] [Algebra k A]
    (act : Bialgebra.ModuleAlgebra k H A) {N : ℕ} {L M : Matrix (Fin N) (Fin N) K}
    {F : Matrix (Fin N) (Fin N) A} {Λ Λ' : A → Matrix (Fin N) (Fin N) A}
    (h₁ : ∀ a i j, Λ a i j = (act.comap f).act (L i j) a)
    (h₂ : ∀ a i j, Λ' a i j = (act.comap f).act (M i j) a) (h : ∀ a, F * Λ a = Λ' a * F)
    (a : A) (i j : Fin N) :
    ∑ m, F i m * act.act (L.map f m j) a = ∑ m, act.act (M.map f i m) a * F m j := by
  have e := congrFun (congrFun (h a) i) j
  rw [Matrix.mul_apply, Matrix.mul_apply] at e
  simp only [h₁, h₂] at e
  exact e

/-- The image of a quantum moment map commutes with the invariants. -/
theorem commute_of_isQuantumMomentMap {k : Type*} [CommRing k] {H O A : Type*} [Ring H]
    [HopfAlgebra k H] [Ring O] [Algebra k O] [Ring A] [Algebra k A]
    {δ : Bialgebra.ComoduleAlgebra k H O} {ad : Bialgebra.ModuleAlgebra k H O}
    {act : Bialgebra.ModuleAlgebra k H A} {μ : O →ₐ[k] A} (h : IsQuantumMomentMap δ ad act μ)
    {a : A} (ha : ∀ g, act.act g a = Coalgebra.counit (R := k) g • a) (x : O) :
    Commute (μ x) a := by
  refine (h.mul_eq x a).trans ?_
  conv_rhs => rw [← LinearMap.id_apply (R := k) (M := O) x, ← δ.counit_coact]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  generalize δ.coact x = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w w' hw hw' => simp only [map_add, mul_add, hw, hw']
  | tmul g y => simp [ha]

/-- A matrix gauged by trivial representations is invariant. -/
theorem IsGaugedBy.map_eq {H : Type*} [Ring H] [Bialgebra ℂ H] {A : Type*} [Ring A] [Algebra ℂ A]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {θ : A →ₐ[ℂ] WithConv (H →ₗ[ℂ] A)} {M : Matrix m n A}
    (h : IsGaugedBy (scalarRep H m) (scalarRep H n) θ M) : M.map θ = M.map constHom := by
  rwa [IsGaugedBy, rowCoeff_scalarRep, colCoeff_scalarRep, Matrix.one_mul, Matrix.mul_one] at h

section Quiver

universe u v

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ}

variable (q Q d) in
/-- The moment matrix is the image of the generating matrix under an algebra map. -/
theorem exists_momentHom (v : Q.I₀) :
    ∃ μ : ReflectionAlgebra q (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
      (reflGen q (d v)).map μ = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v := by
  obtain ⟨h₁, h₂⟩ := isReflection_momentProduct
    (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q) (d := d)) v
  rw [← DetLocalizedQuantumQuiverAlgebra.momentMap_eq] at h₁ h₂
  obtain ⟨F', h₃, h₄⟩ := isUnit_iff_exists.1 h₂
  exact ⟨reflectionLift _ F' h₁ h₃ h₄, Matrix.ext fun i j => reflectionLift_gen _ _ _ i j⟩

/-- The moment matrix of a vertex transforms as an endomorphism there and is invariant at the
others. -/
theorem isGaugedBy_momentMap (v w : Q.I₀) : IsGaugedBy (fullVertexRep d q w v)
    (fullDualVertexRep d q w v)
    (actionHom ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex w))
    (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v) := by
  have hgen : ∀ x, IsGaugedBy (fullVertexRep d q w (Q.doubledSource x))
      (fullDualVertexRep d q w (Q.doubledTarget x))
      (actionHom ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex w))
      (DetLocalizedQuantumQuiverAlgebra.gen q Q d x) := fun x =>
    Matrix.ext fun i j => WithConv.ext (LinearMap.ext fun u => by
      rw [Matrix.map_apply, actionHom_apply,
        fullAct_gen_eq (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q),
        coeff_conj_apply])
  have h := momentShift_map_gauge (isExchangeFamily_extendRep d q w
    (DetLocalizedQuantumQuiverAlgebra q Q d) (isExchangePair_full (d w) q))
    (actionHom ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex w)) constHom hgen v 0
  rwa [zero_smul, sub_zero] at h

/-- The moment map equation `μ (L ▷ a) = (M ▷ a) μ`. -/
theorem momentMap_mul_act (v : Q.I₀) (a : DetLocalizedQuantumQuiverAlgebra q Q d)
    (i j : Fin (d v)) :
    ∑ m, DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v i m *
        ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex v).act
          ((restrictedLOp (d v) q true).map (LusztigUq.ofRestricted (gl (d v)).latticeDatum q) m j)
          a =
      ∑ m, ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex v).act
          ((restrictedLOp (d v) q false).map (LusztigUq.ofRestricted (gl (d v)).latticeDatum q) i m)
          a * DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v m j :=
  sum_mul_act_map (LusztigUq.ofRestricted (gl (d v)).latticeDatum q)
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex v)
    (fun a => detLambdaHom_eq_act_restrictedLOp
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) v true a)
    (fun a => detLambdaHom_eq_act_restrictedLOp
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) v false a)
    (fun a => momentMap_mul_detLambdaHom (q := q) v a) a i j

/-- The quantum group of another vertex acts trivially on the image of the moment map. -/
theorem act_momentMap_of_ne {v w : Q.I₀} (hvw : v ≠ w)
    {μ : ReflectionAlgebra q (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    (hμ : (reflGen q (d v)).map μ = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v)
    (h : LusztigUq (gl (d w)).latticeDatum q) (x : ReflectionAlgebra q (d v)) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex w).act h (μ x) =
      Coalgebra.counit (R := ℂ) h • μ x := by
  have e : (actionHom ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex w)).comp μ =
      constHom.comp μ := reflectionAlgHom_ext fun i j => by
    have e := isGaugedBy_momentMap (q := q) (Q := Q) (d := d) v w
    rw [fullVertexRep, fullDualVertexRep, extendRep_ne d hvw, extendRep_ne d hvw, ← hμ] at e
    exact congrFun (congrFun e.map_eq i) j
  have := congrArg (fun φ => φ.ofConv h) (DFunLike.congr_fun e x)
  simpa using this

variable (q Q d) in
/-- **The moment matrices of a quiver form a quantum moment map**: the matrix at `v` is the image of
the generating matrix under an algebra map `μ v` from `O_q(GL_(d v))`, which is a quantum moment map
for the action of the quantum group at `v`.  The images at two vertices commute, and the quantum
group of one vertex acts trivially on the image at another.  So together they are a quantum moment
map from `O_q(GL_d)`. -/
theorem exists_isQuantumMomentMap_momentMap :
    ∃ μ : ∀ v, ReflectionAlgebra q (d v) →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
      ∀ v, (reflGen q (d v)).map (μ v) = DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v ∧
        IsQuantumMomentMap (glCoaction (d v) q) (glAdjointAction (d v) q)
          ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex v) (μ v) ∧
        ∀ w, v ≠ w → ∀ x, (∀ y, Commute (μ v x) (μ w y)) ∧
          ∀ h, ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex w).act h (μ v x) =
            (Coalgebra.counit h : ℂ) • μ v x := by
  choose μ hμ using exists_momentHom q Q d
  have h : ∀ v, IsQuantumMomentMap (glCoaction (d v) q) (glAdjointAction (d v) q)
      ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex v) (μ v) := fun v =>
    (isLOperatorPair_lusztig (d v) q).isQuantumMomentMap (isExchangePair_full (d v) q) _
      (isExchangePair_full (d v) q).exists_adjointAction.choose_spec _ _
      (fun a i j => by
        have := momentMap_mul_act (q := q) (Q := Q) (d := d) v a i j
        rw [← hμ v] at this
        exact this)
      (by
        have e := isGaugedBy_momentMap (q := q) (Q := Q) (d := d) v v
        rw [fullVertexRep, fullDualVertexRep, extendRep_self, extendRep_self, ← hμ v] at e
        exact e)
  exact ⟨μ, fun v => ⟨hμ v, h v, fun w hvw x => ⟨fun y =>
    commute_of_isQuantumMomentMap (h v) (fun g => act_momentMap_of_ne hvw.symm (hμ w) g y) x,
    fun g => act_momentMap_of_ne hvw (hμ v) g x⟩⟩⟩

end Quiver

end QuantumGroup.QuiverFrobenius
