/-
The braiding of the vector module of type C.
-/
import Canon.Lemmas.Tilting.TypeC.VectorModule

/-!
# The braiding of the vector module of `𝔰𝔭_(2n)`

An endomorphism of a tensor square that commutes with the lowering operators is known from its
values on the tensors that start with the highest weight vector.  So the braiding of the R-matrix
on the vector module of type `C_n` is the matrix `YangBaxter.vectorBraiding (-1) (2 n) q` in a
basis of multiples of the weight vectors.

* `QuantumGroup.TypeCVector.ext_of_lowering`: the endomorphism is known from those values.
* `QuantumGroup.TypeCVector.braiding_eq`: the braiding of the vector module.
-/

open CategoryTheory TensorProduct

namespace QuantumGroup.TypeCVector

open ClassicalSeries Matrix FurtherTheory.ClassicalRMatrix Bialgebra.FRT

section Lowering

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {N : ℕ} {r : Type*}

/-- Two endomorphisms of a tensor square that commute with the lowering operators agree if they
agree on the tensors that start with the highest vector. -/
theorem ext_of_lowering (e : Module.Basis (Fin N) k V) {F K : r → Module.End k V}
    (hF : ∀ b c : Fin N, (c : ℕ) = b + 1 → ∃ (i : r) (ε : k), ε ≠ 0 ∧ F i (e c) = ε • e b)
    (hK : ∀ i c, ∃ κ : k, K i (e c) = κ • e c) {φ ψ : Module.End k (V ⊗[k] V)}
    (hφ : ∀ i, Commute φ (TensorProduct.map (F i) LinearMap.id + TensorProduct.map (K i) (F i)))
    (hψ : ∀ i, Commute ψ (TensorProduct.map (F i) LinearMap.id + TensorProduct.map (K i) (F i)))
    {top : Fin N} (htop : (top : ℕ) + 1 = N) (h : ∀ v, φ (e top ⊗ₜ v) = ψ (e top ⊗ₜ v)) :
    φ = ψ := by
  have key : ∀ (m : ℕ) (a : Fin N), (a : ℕ) + m + 1 = N → ∀ v, φ (e a ⊗ₜ v) = ψ (e a ⊗ₜ v) := by
    intro m
    induction m with
    | zero =>
      intro a ha
      obtain rfl : a = top := Fin.ext (by omega)
      exact h
    | succ m ih =>
      intro a ha v
      have hc := ih ⟨a + 1, by omega⟩ (by simp only; omega)
      obtain ⟨i, ε, hε, hi⟩ := hF a ⟨a + 1, by omega⟩ rfl
      obtain ⟨κ, hκ⟩ := hK i ⟨a + 1, by omega⟩
      set c : Fin N := ⟨a + 1, by omega⟩
      have e1 : ∀ χ : Module.End k (V ⊗[k] V),
          Commute χ (TensorProduct.map (F i) LinearMap.id + TensorProduct.map (K i) (F i)) →
          ε • χ (e a ⊗ₜ v) = (TensorProduct.map (F i) LinearMap.id +
            TensorProduct.map (K i) (F i) : Module.End k (V ⊗[k] V)) (χ (e c ⊗ₜ v)) -
              κ • χ (e c ⊗ₜ F i v) := by
        intro χ hχ
        have h1 := LinearMap.congr_fun hχ.eq (e c ⊗ₜ v)
        rw [Module.End.mul_apply, Module.End.mul_apply] at h1
        rw [← h1, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, hi, hκ,
          map_add, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, map_smul,
          LinearMap.id_apply, add_sub_cancel_right]
      have h2 := e1 φ (hφ i)
      rw [hc, hc, ← e1 ψ (hψ i)] at h2
      exact smul_right_injective _ hε h2
  exact Module.Basis.ext (e.tensorProduct e) fun p => by
    rw [Module.Basis.tensorProduct_apply]
    exact key (N - 1 - p.1) p.1 (by omega) _

end Lowering

section Datum

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- A braiding datum commutes with the coproduct of each of its symmetries. -/
theorem commute_toLin (f : Module.Basis ι k V) {d : BMW.Datum k k ι} {E : ι → ι → k} {P : ι → k}
    (h : d.IsSymmetry E P fun _ => 1) {F K : Module.End k V}
    (hF : ∀ b, F (f b) = ∑ a, E a b • f a) (hK : ∀ a, K (f a) = P a • f a) :
    Commute (Matrix.toLin (f.tensorProduct f) (f.tensorProduct f)
      (Matrix.of fun p r : ι × ι => d.X p.1 p.2 r.1 r.2))
      (TensorProduct.map F LinearMap.id + TensorProduct.map K F) := by
  have hF' : F = Matrix.toLin f f (Matrix.of E) := f.ext fun b => by
    rw [hF, Matrix.toLin_self]
    rfl
  have hK' : K = Matrix.toLin f f (Matrix.diagonal P) := f.ext fun b => by
    rw [hK, Matrix.toLin_self, Finset.sum_eq_single b (fun a _ ha => by
      rw [Matrix.diagonal_apply_ne _ ha, zero_smul]) (by simp), Matrix.diagonal_apply_eq]
  rw [hF', hK', ← Matrix.toLin_one f, ← Matrix.toLin_kronecker, ← Matrix.toLin_kronecker,
    ← map_add, Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← Matrix.toLin_mul, ← Matrix.toLin_mul]
  congr 1
  ext ⟨c, e⟩ ⟨a, b⟩
  have := h.comm c e a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.add_apply, Matrix.kronecker_apply,
    Matrix.of_apply, Matrix.one_apply, Matrix.diagonal_apply, mul_add, add_mul, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at this ⊢
  simp only [mul_assoc, mul_left_comm _ (P a), ← Finset.mul_sum]
  exact this.symm

end Datum

variable {n : ℕ}

/-- The braiding matrix on the tensors that start with the last basis vector. -/
theorem vectorBraiding_last {k : Type*} [Field k] (ε : ℤˣ) (q : k)
    {top : Fin (C.dim n)} (htop : (top : ℕ) + 1 = C.dim n) (b : Fin (C.dim n))
    (p : Fin (C.dim n) × Fin (C.dim n)) :
    YangBaxter.vectorBraiding ε (C.dim n) q p (top, b) =
      if p = (b, top) then q ^ ((if top = b then (1 : ℤ) else 0) - if top = b.rev then 1 else 0)
      else 0 := by
  have hN : C.dim n = 2 * n := rfl
  have hb := b.isLt
  have h1 : ¬ top < b := by rw [Fin.lt_def]; omega
  have h2 : ¬ top < p.2 := by rw [Fin.lt_def]; omega
  have h3 : top ≠ top.rev := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_rev] at this
    omega
  have h4 : top = b.rev ↔ b = top.rev := by rw [eq_comm, Fin.rev_eq_iff]
  simp only [YangBaxter.vectorBraiding, h1, h2, and_false, if_false, add_zero, sub_zero, h3, h4,
    Prod.ext_iff]
  refine if_congr Iff.rfl ?_ rfl
  rcases eq_or_ne top b with rfl | h
  · simp [h3]
  · by_cases h5 : b = top.rev
    · simp [h5, h3]
    · simp [h, h5]

/-- **The braiding of the vector module.** -/
theorem braiding_eq {s : ℂˣ} (hn : 1 ≤ n) (hC : (C.cartanDatum n).IsFiniteType)
    {d : BMW.Datum ℂ ℂ (Fin (C.dim n))}
    (hd : BMW.IsVector C.formParity (C.dim n)
      (((s ^ (C.cartanDatum n).index) ^ C.scale : ℂˣ) : ℂ) d)
    {top : Fin (C.dim n)} (htop : (top : ℕ) + 1 = C.dim n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : RestrictedUq (RootDatum.rootLattice (C.cartanDatum n)) ℂ
      (s ^ (C.cartanDatum n).index) →ₐ[ℂ] Module.End ℂ V} (hρ : RestrictedUq.IsTypeOne ρ)
    (hmax : ∀ y, RestrictedUq.weightSpace ρ y ≠ ⊥ →
      y - coordinate C n top ∈ AddSubmonoid.closure (Set.range (C.cartanDatum n).simpleRoot) →
      y = coordinate C n top)
    {e : Module.Basis (Fin (C.dim n)) ℂ V}
    (hF : ∀ i b, ρ (RestrictedUq.F (RootDatum.rootLattice (C.cartanDatum n)) ℂ
      (s ^ (C.cartanDatum n).index) i 1) (e b) = ∑ a, (raise i b a : ℂ) • e a)
    (he : ∀ a, e a ∈ RestrictedUq.weightSpace ρ (coordinate C n a)) {w : List (Fin (C.rank n))}
    (hw : (C.cartanDatum n).IsLongestWord w) {f : Module.Basis (Fin (C.dim n)) ℂ V}
    (hf : ∀ a, f a = C.gauge n (s ^ (C.cartanDatum n).index) a • e a) :
    RestrictedUq.braiding (C.cartanDatum n) s ρ ρ w =
      Matrix.toLin (f.tensorProduct f) (f.tensorProduct f)
        (Matrix.of fun p r => d.X p.1 p.2 r.1 r.2) := by
  have hK : ∀ i a, ρ (RestrictedUq.K (RootDatum.rootLattice (C.cartanDatum n)) ℂ
      (s ^ (C.cartanDatum n).index) (-(RootDatum.rootLattice (C.cartanDatum n)).root i)) (e a) =
        (((s ^ (C.cartanDatum n).index) ^ (-C.rootWeightPairing n i a) : ℂˣ) : ℂ) • e a :=
    fun i a => by
      rw [RestrictedUq.K_neg_root_apply_of_mem_weightSpace (he a) i, ← d_mul_coordinate hn,
        _root_.zpow_neg, _root_.zpow_mul, zpow_natCast]
  refine ext_of_lowering e
    (F := fun i => ρ (RestrictedUq.F (RootDatum.rootLattice (C.cartanDatum n)) ℂ
      (s ^ (C.cartanDatum n).index) i 1))
    (K := fun i => ρ (RestrictedUq.K (RootDatum.rootLattice (C.cartanDatum n)) ℂ
      (s ^ (C.cartanDatum n).index) (-(RootDatum.rootLattice (C.cartanDatum n)).root i)))
    ?_ (fun i a => ⟨_, hK i a⟩) ?_ ?_ htop ?_
  · intro b c hbc
    obtain ⟨i, ε, h⟩ := exists_raise_eq hbc
    refine ⟨i, ((ε : ℤ) : ℂ), by simp, ?_⟩
    rw [hF]
    simp [h]
  · intro i
    have h := (RestrictedUq.isRepHom_braiding (C.cartanDatum n) s hρ hρ hw)
      (RestrictedUq.F (RootDatum.rootLattice (C.cartanDatum n)) ℂ
      (s ^ (C.cartanDatum n).index) i 1)
    have e1 : Hopf.tensorRep ρ ρ (RestrictedUq.F (RootDatum.rootLattice (C.cartanDatum n)) ℂ
        (s ^ (C.cartanDatum n).index) i 1) =
          TensorProduct.map (ρ (RestrictedUq.F (RootDatum.rootLattice (C.cartanDatum n)) ℂ
            (s ^ (C.cartanDatum n).index) i 1)) LinearMap.id +
          TensorProduct.map (ρ (RestrictedUq.K (RootDatum.rootLattice (C.cartanDatum n)) ℂ
            (s ^ (C.cartanDatum n).index) (-(RootDatum.rootLattice (C.cartanDatum n)).root i)))
            (ρ (RestrictedUq.F (RootDatum.rootLattice (C.cartanDatum n)) ℂ
              (s ^ (C.cartanDatum n).index) i 1)) :=
      TensorProduct.ext' fun u v => RestrictedUq.tensorRep_F_one_tmul ..
    rw [e1] at h
    exact h
  · intro i
    refine commute_toLin f (isSymmetry_gauged (by decide) hn hd i).2 (fun b => ?_) fun a => ?_
    · rw [hf, map_smul, hF, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := gauge_ne_zero C n (s ^ (C.cartanDatum n).index) a
      rw [hf, rescale_apply, vectorF_eq, smul_smul, smul_smul, Matrix.map_apply,
        Matrix.transpose_apply, eq_intCast, smul_eq_mul]
      congr 1
      field_simp
    · rw [hf, map_smul, hK, smul_comm]
  · suffices h : ∀ b, RestrictedUq.braiding (C.cartanDatum n) s ρ ρ w (e top ⊗ₜ e b) =
        Matrix.toLin (f.tensorProduct f) (f.tensorProduct f)
          (Matrix.of fun p r => d.X p.1 p.2 r.1 r.2) (e top ⊗ₜ e b) from
      LinearMap.congr_fun (f := RestrictedUq.braiding (C.cartanDatum n) s ρ ρ w ∘ₗ
        TensorProduct.mk ℂ V V (e top)) (g := Matrix.toLin (f.tensorProduct f) (f.tensorProduct f)
          (Matrix.of fun p r => d.X p.1 p.2 r.1 r.2) ∘ₗ TensorProduct.mk ℂ V V (e top)) (e.ext h)
    intro b
    have h := RestrictedUq.endTensorEnd_rMatrixAlong_apply_tmul_sub_mem_higherPart hC hρ hρ
      hw.1 (fun r t _ _ hu' => RestrictedUq.braidConjugate_E_apply_mem_weightSpace w r t hu')
      (he top) (he b)
    rw [Tilting.higherPart_eq_bot_of_maximal hC V hmax, Submodule.mem_bot, sub_eq_zero] at h
    rw [RestrictedUq.braiding, LinearMap.comp_apply,
      RestrictedUq.rMatrix_eq_rMatrixAlong s ρ ρ hw, h, map_smul, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, scaledWeightForm_of_ne_A (by decide) hn]
    have hX : (Matrix.of fun p r : Fin (C.dim n) × Fin (C.dim n) => d.X p.1 p.2 r.1 r.2) =
        YangBaxter.vectorBraiding C.formParity (C.dim n)
          (((s ^ (C.cartanDatum n).index) ^ C.scale : ℂˣ) : ℂ) :=
      Matrix.ext fun p r => hd.X_eq ..
    have h1 := Matrix.toLin_self (f.tensorProduct f) (f.tensorProduct f)
      (YangBaxter.vectorBraiding C.formParity (C.dim n)
          (((s ^ (C.cartanDatum n).index) ^ C.scale : ℂˣ) : ℂ)) (top, b)
    simp only [vectorBraiding_last _ _ htop, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Module.Basis.tensorProduct_apply, hf,
      TensorProduct.smul_tmul_smul, map_smul] at h1
    rw [smul_comm, mul_comm (C.gauge n _ b)] at h1
    rw [hX, smul_right_injective _ (mul_ne_zero (gauge_ne_zero C n _ top)
      (gauge_ne_zero C n _ b)) h1, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast,
      Units.val_zpow_eq_zpow_val]

end QuantumGroup.TypeCVector
