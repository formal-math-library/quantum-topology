import Canon.NumberTheory.PAdicHodge.Overconvergent.Representation

open TensorProduct

noncomputable section

namespace WittVector

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p] [PerfectRing F p]
  (v : AddValuation F (WithTop ℝ)) {R : Type*} [CommRing R] (ι : R →+* WittVector p F) (ε : F)

/-- The retraction `R_{K,n} : Ã^{(0,1]} → A_{K,n}^{(0,1]}`, where
`A_{K,n}^{(0,1]} = ϕ^{-n}(A_K) ∩ Ã^{(0,1]} = ϕ^{-n}(A_K^{(0,p^{-n}]})`: a map of `Ã^{(0,1]}` to
itself, continuous for the topology of `v^{(0,1]}`, equal to `ϕ^{-n} ∘ ψ^k ∘ ϕ^{n+k}` on
`A_{K,n+k}^{(0,1]}` for every `k` (there `ϕ^{n+k}(x) = Σ_{i<p^k} [ε]^i ϕ^k(y_i)` with `y_i ∈ A_K`,
and `R_{K,n}(x) = ϕ^{-n}(y_0)`), with values in `A_{K,n}^{(0,1]}`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.3.2, proof of Theorem 5.56,
pp. 110-111.
Catalogue: nt-con-the-retraction-operator-rk-n-0-1-ak-n-0-1. -/
structure OverconvergentRetraction (n : ℕ) where
  /-- The map `R_{K,n}` on `Ã^{(0,1]}`. -/
  toFun : overconvergent (p := p) v 1 → overconvergent (p := p) v 1
  /-- `R_{K,n}` is continuous for the topology of `v^{(0,1]}`. -/
  continuous_toFun :
    @Continuous _ _ (overconvergentTopology p v 1) (overconvergentTopology p v 1) toFun
  /-- `R_{K,n}(ϕ^{-n-k}(Σ_{i<p^k} [ε]^i ϕ^k(y_i))) = ϕ^{-n}(y_0)` for `y_i ∈ A_K` such that
  `ϕ^{-n-k}(Σ_{i<p^k} [ε]^i ϕ^k(y_i))` lies in `Ã^{(0,1]}`, i.e. in `A_{K,n+k}^{(0,1]}`. -/
  apply_expansion : ∀ (k : ℕ) (y : Fin (p ^ k) → R)
    (hx : (frobeniusEquiv p F).symm^[n + k]
      (∑ i : Fin (p ^ k), teichmuller p ε ^ (i : ℕ) * frobenius^[k] (ι (y i))) ∈
        overconvergent v 1),
    (toFun ⟨_, hx⟩ : WittVector p F) =
      (frobeniusEquiv p F).symm^[n] (ι (y ⟨0, pow_pos (Fact.out : p.Prime).pos k⟩))
  /-- `R_{K,n}` takes values in `A_{K,n}^{(0,1]} = ϕ^{-n}(A_K) ∩ Ã^{(0,1]}` (the membership in
  `Ã^{(0,1]}` is that of `toFun x`). -/
  mem_range : ∀ x, ∃ a : R, (toFun x : WittVector p F) = (frobeniusEquiv p F).symm^[n] (ι a)

variable {p v ι ε}

/-- `R*_{K,n} = R_{K,n+1} - R_{K,n} : Ã^{(0,1]} → Ã`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.3.2, proof of Theorem 5.56,
pp. 110-111.
Catalogue: nt-con-the-retraction-operator-rk-n-0-1-ak-n-0-1. -/
def OverconvergentRetraction.diff {n : ℕ} (R₁ : OverconvergentRetraction p v ι ε (n + 1))
    (R₀ : OverconvergentRetraction p v ι ε n) (x : overconvergent (p := p) v 1) :
    WittVector p F :=
  (R₁.toFun x : WittVector p F) - R₀.toFun x

end WittVector

namespace Representation

variable (p : ℕ) [Fact p.Prime] (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
  {F : Type*} [CommRing F] [CharP F p] [PerfectRing F p] (v : AddValuation F (WithTop ℝ))
  {R : Type*} [CommRing R] {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  {B : Type*} [CommRing B] [Algebra R B] [Algebra Λ B] [IsScalarTower Λ R B]
  [DistribMulAction Gal(Kbar/K) B] [SMulCommClass Gal(Kbar/K) Λ B]
  [SMulCommClass (IntermediateField.cyclotomicZpGal p K Kbar) R B] (ι : B →+* WittVector p F)
  {V : Type*} [AddCommGroup V] [Module Λ V] (ρ : Representation Λ Gal(Kbar/K) V)

/-- The valuation `v^{(0,r]}(x) = min_{1 ≤ i ≤ d} v^{(0,r]}(x_i)` on `D^{(0,r]}(V)`, where
`x = Σ x_i b_i` in a basis `b = (b_1, …, b_d)` of `D(V)` over `A_K` (the source's `b_i = ϕ(e_i)`,
`(e_i)` a basis of `D^{(0,pr]}(V)` over `A_K^{(0,pr]}`) and `v^{(0,r]}(x_i) = v^{(0,r]}(ι x_i)` in
`Ã`; `+∞` when `d = 0`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.3.2, p. 108, prose.
Catalogue: nt-con-the-valuation-v-0-r-on-d-0-r-v. -/
def overconvergentPhiModuleVal {d : ℕ}
    (b : Module.Basis (Fin d) R (cyclotomicPhiModule p K Kbar (R := R) B ρ)) (r : ℝ)
    (x : overconvergentPhiModule p K Kbar v (R := R) ι ρ r) : EReal :=
  ⨅ i, WittVector.overconvergentVal v r
    (ι (algebraMap R B (b.repr ⟨x, (Submodule.mem_inf.1 x.2).2⟩ i)))

end Representation
