import Canon.Lemmas.FurtherNotions.Agreement.RMatrixBraiding

/-!
# Operators that reverse the generators and the universal R-matrix

An operator `X` on a representation of a quantum group *reverses the generators* if `X E_i` is
`-F_(τ i) X` and `X F_i` is `-E_(τ i) X`, for a permutation `τ` of the indices. Let `a`, `b` and `Y`
be such operators on two modules `V`, `W` and on `V ⊗ W`. If `Y (v ⊗ w) = q ^ (x, y) (a v ⊗ b w)`
for all vectors `v` of weight `x` that the `E_i` kill and all vectors `w` of weight `y`, then
`Y = (a ⊗ b) R` with the universal R-matrix `R`.

## Main definitions and results

* `QuantumGroup.HalfTwist.ReversesGenerators`: operators that reverse the generators.
* `QuantumGroup.HalfTwist.eq_map_comp_universalRMatrix`: the result.
-/

open scoped TensorProduct

namespace QuantumGroup.HalfTwist

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k]

/-- An operator `X` on a representation of the quantum group *reverses the generators* along `τ` and
`κ`: `X E_i = -F_(τ i) X`, `X F_i = -E_(τ i) X` and `X K_μ = K_(κ μ) X`. -/
structure ReversesGenerators {q : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V) (τ : I → I)
    (κ : (I →₀ ℤ) →+ (I →₀ ℤ)) (X : Module.End k V) : Prop where
  /-- `X E_i = -F_(τ i) X`. -/
  E (i : I) : X * ρ (Uq.E k q _ i) = -(ρ (Uq.F k q _ (τ i)) * X)
  /-- `X F_i = -E_(τ i) X`. -/
  F (i : I) : X * ρ (Uq.F k q _ i) = -(ρ (Uq.E k q _ (τ i)) * X)
  /-- `X K_μ = K_(κ μ) X`. -/
  K (μ : I →₀ ℤ) : X * ρ (Uq.K k q _ μ) = ρ (Uq.K k q _ (κ μ)) * X

variable [Fintype I] [DecidableEq I] {s : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  {τ : I → I} {κ : (I →₀ ℤ) →+ (I →₀ ℤ)}

open FurtherNotions

/-- **Operators that reverse the generators and the universal R-matrix.** Let the operators `a` on
`V`, `b` on `W` and `Y` on `V ⊗ W` reverse the generators, and let `Y (v ⊗ w)` be
`q ^ (x, y) (a v ⊗ b w)` for `v` of weight `x` killed by every `E_i` and `w` of weight `y`. Then
`Y = (a ⊗ b) R`, where `R` is the universal R-matrix. -/
theorem eq_map_comp_universalRMatrix [FiniteDimensional k V] [FiniteDimensional k W]
    (h2 : (2 : k) ≠ 0) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (w : {w : List I // C.IsLongestWord w})
    (hV : IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) V)
    (hW : IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) W)
    (hκ : ∀ i, κ (Finsupp.single i 1) = -Finsupp.single (τ i) 1)
    {a : Module.End k V} {b : Module.End k W} {Y : Module.End k (V ⊗[k] W)}
    (ha : ReversesGenerators (C := C) (q := s ^ C.index) (Algebra.lsmul k k V) τ κ a)
    (hb : ReversesGenerators (C := C) (q := s ^ C.index) (Algebra.lsmul k k W) τ κ b)
    (hY : ReversesGenerators
      (Hopf.tensorRep (A := Uq k (s ^ C.index) (RootDatum.rootLattice C)) (Algebra.lsmul k k V)
        (Algebra.lsmul k k W)) τ κ Y)
    (h : ∀ (x y : I → ℤ) (v : V) (u : W),
      v ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight x) →
        (∀ i, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • v = 0) →
          u ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) W (C.weight y) →
            Y (v ⊗ₜ u) = ((s ^ C.scaledWeightForm x y : kˣ) : k) • a v ⊗ₜ b u) :
    Y = TensorProduct.map a b ∘ₗ universalRMatrix C s V W w := by
  have hR : IsRMatrixBraiding C s (rMatrixBraiding C s V W w) :=
    (isRMatrixBraiding_iff_eq_rMatrixBraiding w hs h2 hV hW).2 rfl
  obtain ⟨hE, hF, hK⟩ := (isRepHom_tensorRep_iff C s _).1 hR.2.2.2.2.1
  have key {f : Module.End k (V ⊗[k] W)} {g : Module.End k (W ⊗[k] V)}
      {p : Module.End k (V ⊗[k] W)}
      (hf : rMatrixBraiding C s V W w ∘ₗ f = g ∘ₗ rMatrixBraiding C s V W w)
      (hp : ∀ v u, TensorProduct.map a b ((TensorProduct.comm k V W).symm (g (u ⊗ₜ v))) =
        p (a v ⊗ₜ b u)) :
      (TensorProduct.map a b ∘ₗ universalRMatrix C s V W w) ∘ₗ f =
        p ∘ₗ TensorProduct.map a b ∘ₗ universalRMatrix C s V W w := by
    have hp' : TensorProduct.map a b ∘ₗ (TensorProduct.comm k V W).symm.toLinearMap ∘ₗ g ∘ₗ
        (TensorProduct.comm k V W).toLinearMap = p ∘ₗ TensorProduct.map a b :=
      TensorProduct.ext' hp
    refine LinearMap.ext fun t => ?_
    have h₁ := congrArg (TensorProduct.comm k V W).symm (LinearMap.congr_fun hf t)
    have h₂ := LinearMap.congr_fun hp' (universalRMatrix C s V W w t)
    refine Eq.trans (congrArg (TensorProduct.map a b) ?_) h₂
    exact ((TensorProduct.comm k V W).symm_apply_apply _).symm.trans h₁
  have haE (i v) := LinearMap.congr_fun (ha.E i) v
  have haF (i v) := LinearMap.congr_fun (ha.F i) v
  have haK (μ v) := LinearMap.congr_fun (ha.K μ) v
  have hbE (i v) := LinearMap.congr_fun (hb.E i) v
  have hbF (i v) := LinearMap.congr_fun (hb.F i) v
  have hbK (μ v) := LinearMap.congr_fun (hb.K μ) v
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Algebra.lsmul_coe] at haE haF haK
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Algebra.lsmul_coe] at hbE hbF hbK
  refine ext_of_comp_tensorAct (fun i => -tensorActF C s V W (τ i))
    (fun i => -tensorActE C s V W (τ i)) (fun μ => tensorActK C s V W (κ μ)) hR.2.2.1 hR.2.2.2.1
    (fun i => ?_) (fun i => ?_) (fun μ => ?_) (fun i => key (hE i) fun v u => ?_)
    (fun i => key (hF i) fun v u => ?_) (fun μ => key (hK μ) fun v u => ?_)
    fun x y v u hv hE hu => ?_
  · rw [← tensorRep_E, ← tensorRep_F]
    exact hY.E i
  · rw [← tensorRep_E, ← tensorRep_F]
    exact hY.F i
  · rw [← tensorRep_K, ← tensorRep_K]
    exact hY.K μ
  · simp [tensorActE_tmul, tensorActF_tmul, haE, haK, hbE, hκ, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg]
  · simp [tensorActE_tmul, tensorActF_tmul, haF, hbK, hbF, hκ, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg]
  · simp [tensorActK_tmul, haK, hbK]
  · have hc : universalRMatrix C s V W w (v ⊗ₜ u) = _ := (TensorProduct.comm k V W).eq_symm_apply.2
      (hR.2.2.2.2.2.1 x y v u hv hE hu)
    rw [h x y v u hv hE hu, LinearMap.comp_apply, hc]
    simp

end QuantumGroup.HalfTwist
