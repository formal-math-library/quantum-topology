import Canon.NumberTheory.PAdicHodge.Overconvergent.Decompletion

namespace OverconvergentDecompletionSanity

open WittVector

noncomputable section

section Val

variable {p : ℕ} [Fact p.Prime] {F : Type*} [CommRing F] [CharP F p] [PerfectRing F p]
  (v : AddValuation F (WithTop ℝ))

/-- The Teichmüller coordinates of `p[a]` are `(0, a, 0, …)`. -/
theorem teichmullerCoeff_teichmuller_mul_p (a : F) (k : ℕ) :
    teichmullerCoeff p (teichmuller p a * (p : WittVector p F)) k = if k = 1 then a else 0 := by
  rw [teichmullerCoeff, ← verschiebung_frobenius]
  rcases k with _ | k
  · rw [verschiebung_coeff_zero, map_zero, if_neg zero_ne_one]
  · rw [show k + 1 = Nat.succ k from rfl, verschiebung_coeff_succ, coeff_frobenius_charP]
    rcases k with _ | k
    · rw [teichmuller_coeff_zero, if_pos rfl, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def,
        pow_one]
    · rw [teichmuller_coeff_pos p a _ k.succ_pos, zero_pow (Fact.out : p.Prime).ne_zero, map_zero,
        if_neg (by omega)]

/-- `v^{(0,r]}(0) = +∞`. -/
theorem overconvergentVal_zero (r : ℝ) : overconvergentVal v r (0 : WittVector p F) = ⊤ := by
  refine iInf_eq_top.2 fun k => ?_
  rw [teichmullerCoeff, zero_coeff, map_zero, AddValuation.map_zero, top_add]
  rfl

/-- `v^{(0,r]}(p) = 1/r`. -/
theorem overconvergentVal_p (r : ℝ) :
    overconvergentVal v r (p : WittVector p F) = ((1 / r : ℝ) : EReal) := by
  rw [← one_mul (p : WittVector p F), ← map_one (teichmuller p)]
  refine le_antisymm ((iInf_le _ 1).trans_eq ?_) (le_iInf fun k => ?_)
  · rw [teichmullerCoeff_teichmuller_mul_p, if_pos rfl, AddValuation.map_one, Nat.cast_one,
      zero_add]
    rfl
  · rw [teichmullerCoeff_teichmuller_mul_p]
    split_ifs with hk
    · subst hk
      rw [AddValuation.map_one, Nat.cast_one, zero_add]
      exact le_rfl
    · rw [AddValuation.map_zero, top_add]
      exact le_top

end Val

namespace Representation

variable (p : ℕ) [Fact p.Prime] (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
  {F : Type*} [CommRing F] [CharP F p] [PerfectRing F p] (v : AddValuation F (WithTop ℝ))
  {R : Type*} [CommRing R] {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  {B : Type*} [CommRing B] [Algebra R B] [Algebra Λ B] [IsScalarTower Λ R B]
  [DistribMulAction Gal(Kbar/K) B] [SMulCommClass Gal(Kbar/K) Λ B]
  [SMulCommClass (IntermediateField.cyclotomicZpGal p K Kbar) R B] (ι : B →+* WittVector p F)
  {V : Type*} [AddCommGroup V] [Module Λ V] (ρ : _root_.Representation Λ Gal(Kbar/K) V)

/-- For `d = 0` (`D(V) = 0`), `v^{(0,r]}` is `+∞`, the valuation of `0`.
Catalogue: nt-con-the-valuation-v-0-r-on-d-0-r-v. -/
theorem overconvergentPhiModuleVal_fin_zero
    (b : Module.Basis (Fin 0) R (_root_.Representation.cyclotomicPhiModule p K Kbar (R := R) B ρ))
    (r : ℝ) (x : _root_.Representation.overconvergentPhiModule p K Kbar v (R := R) ι ρ r) :
    _root_.Representation.overconvergentPhiModuleVal p K Kbar v ι ρ b r x = ⊤ :=
  iInf_of_empty _

/-- `v^{(0,r]}(x) ≤ v^{(0,r]}(x_i)` for every coordinate `x_i` of `x`: the minimum, not the maximum.
Catalogue: nt-con-the-valuation-v-0-r-on-d-0-r-v. -/
theorem overconvergentPhiModuleVal_le_coord {d : ℕ}
    (b : Module.Basis (Fin d) R (_root_.Representation.cyclotomicPhiModule p K Kbar (R := R) B ρ))
    (r : ℝ) (x : _root_.Representation.overconvergentPhiModule p K Kbar v (R := R) ι ρ r)
    (i : Fin d) :
    _root_.Representation.overconvergentPhiModuleVal p K Kbar v ι ρ b r x ≤
      overconvergentVal v r (ι (algebraMap R B (b.repr ⟨x, (Submodule.mem_inf.1 x.2).2⟩ i))) :=
  iInf_le _ i

/-- If `x = p e_i` in the basis, `v^{(0,r]}(x) = v^{(0,r]}(p) = 1/r`: the radius is `r`, not that
of the basis of `D^{(0,pr]}(V)`, and the zero coordinates do not count.
Catalogue: nt-con-the-valuation-v-0-r-on-d-0-r-v. -/
theorem overconvergentPhiModuleVal_eq_of_repr_single {d : ℕ}
    (b : Module.Basis (Fin d) R (_root_.Representation.cyclotomicPhiModule p K Kbar (R := R) B ρ))
    (r : ℝ) (x : _root_.Representation.overconvergentPhiModule p K Kbar v (R := R) ι ρ r)
    (i : Fin d) (hx : b.repr ⟨x, (Submodule.mem_inf.1 x.2).2⟩ = Finsupp.single i (p : R)) :
    _root_.Representation.overconvergentPhiModuleVal p K Kbar v ι ρ b r x =
      ((1 / r : ℝ) : EReal) := by
  unfold _root_.Representation.overconvergentPhiModuleVal
  rw [hx]
  refine le_antisymm ((iInf_le _ i).trans_eq ?_) (le_iInf fun j => ?_)
  · rw [Finsupp.single_eq_same, map_natCast, map_natCast, overconvergentVal_p]
  · by_cases hj : j = i
    · subst hj
      rw [Finsupp.single_eq_same, map_natCast, map_natCast, overconvergentVal_p]
    · rw [Finsupp.single_eq_of_ne hj, map_zero, map_zero, overconvergentVal_zero]
      exact le_top

end Representation

section Retraction

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p] [PerfectRing F p]
  {v : AddValuation F (WithTop ℝ)} {R : Type*} [CommRing R] {ι : R →+* WittVector p F} {ε : F}

/-- `R_{K,n}` is the identity on `A_{K,n}^{(0,1]}`: `R_{K,n}(ϕ^{-n}(a)) = ϕ^{-n}(a)`.
Catalogue: nt-con-the-retraction-operator-rk-n-0-1-ak-n-0-1. -/
theorem retraction_apply_of_mem {n : ℕ} (Rn : OverconvergentRetraction p v ι ε n) (a : R)
    (hx : (frobeniusEquiv p F).symm^[n] (ι a) ∈ overconvergent v 1) :
    (Rn.toFun ⟨_, hx⟩ : WittVector p F) = (frobeniusEquiv p F).symm^[n] (ι a) := by
  have hs : ∑ i : Fin (p ^ 0), teichmuller p ε ^ (i : ℕ) * frobenius^[0] (ι ((fun _ => a) i)) =
      ι a := by
    rw [Fin.sum_univ_eq_sum_range (fun i => teichmuller p ε ^ i * frobenius^[0] (ι a)), pow_zero,
      Finset.sum_range_one, pow_zero, one_mul, Function.iterate_zero, id]
  have hx' : (frobeniusEquiv p F).symm^[n + 0] (∑ i : Fin (p ^ 0),
      teichmuller p ε ^ (i : ℕ) * frobenius^[0] (ι ((fun _ => a) i))) ∈ overconvergent v 1 := by
    rw [hs, add_zero]
    exact hx
  rw [show (⟨_, hx⟩ : overconvergent (p := p) v 1) = ⟨_, hx'⟩ from
    Subtype.ext (by dsimp only; rw [hs, add_zero])]
  exact Rn.apply_expansion 0 _ hx'

/-- `R_{K,n}` fixes `ϕ^{-n}(a)` as soon as `ϕ^{-n}(a) ∈ Ã^{(0,1]}`, with no condition
`a ∈ Ã^{(0,1]}`: its fixed points are all of `ϕ^{-n}(A_K) ∩ Ã^{(0,1]}`, not only
`ϕ^{-n}(A_K^{(0,1]})`.
Catalogue: nt-con-the-retraction-operator-rk-n-0-1-ak-n-0-1. -/
theorem retraction_apply_eq_self {n : ℕ} (Rn : OverconvergentRetraction p v ι ε n) (a : R)
    (hx : (frobeniusEquiv p F).symm^[n] (ι a) ∈ overconvergent v 1) :
    Rn.toFun ⟨_, hx⟩ = ⟨_, hx⟩ :=
  Subtype.ext (retraction_apply_of_mem Rn a hx)

/-- `R_{K,n}(ϕ^{-n-1}([ε] ϕ(a))) = 0`: `ψ([ε] ϕ(a)) = 0`, the coefficient `y_0` is read off, not
another coefficient or their sum.
Catalogue: nt-con-the-retraction-operator-rk-n-0-1-ak-n-0-1. -/
theorem retraction_apply_teichmuller_mul {n : ℕ} (Rn : OverconvergentRetraction p v ι ε n) (a : R)
    (hx : (frobeniusEquiv p F).symm^[n + 1] (teichmuller p ε * frobenius (ι a)) ∈
      overconvergent v 1) :
    (Rn.toFun ⟨_, hx⟩ : WittVector p F) = 0 := by
  let g : ℕ → R := fun m => if m = 1 then a else 0
  have hp : 1 < p ^ 1 := by rw [pow_one]; exact (Fact.out : p.Prime).one_lt
  have hsum : ∑ i : Fin (p ^ 1), teichmuller p ε ^ (i : ℕ) * frobenius^[1] (ι (g i)) =
      teichmuller p ε * frobenius (ι a) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => teichmuller p ε ^ i * frobenius^[1] (ι (g i))),
      Finset.sum_eq_single 1]
    · simp only [g, if_pos rfl, pow_one, Function.iterate_one]
    · intro m _ hm
      simp only [g, if_neg hm, map_zero, Function.iterate_one, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 hp) h
  have hx' : (frobeniusEquiv p F).symm^[n + 1] (∑ i : Fin (p ^ 1),
      teichmuller p ε ^ (i : ℕ) * frobenius^[1] (ι (g i))) ∈ overconvergent v 1 := by
    rw [hsum]
    exact hx
  rw [show (⟨_, hx⟩ : overconvergent (p := p) v 1) = ⟨_, hx'⟩ from
    Subtype.ext (by dsimp only; rw [hsum])]
  rw [Rn.apply_expansion 1 (fun i => g i) hx']
  simp only [g, Nat.zero_ne_one, if_false, map_zero]
  exact Function.iterate_fixed (map_zero _) n

/-- `R*_{K,n} = R_{K,n+1} - R_{K,n}` vanishes on `A_{K,n}^{(0,1]}` (for `A_K` stable under `ϕ`).
Catalogue: nt-con-the-retraction-operator-rk-n-0-1-ak-n-0-1. -/
theorem retractionDiff_apply_of_mem {n : ℕ} (R₁ : OverconvergentRetraction p v ι ε (n + 1))
    (R₀ : OverconvergentRetraction p v ι ε n) (a a' : R) (ha' : ι a' = frobenius (ι a))
    (hx : (frobeniusEquiv p F).symm^[n] (ι a) ∈ overconvergent v 1) :
    R₁.diff R₀ ⟨_, hx⟩ = 0 := by
  have he : (frobeniusEquiv p F).symm^[n + 1] (ι a') = (frobeniusEquiv p F).symm^[n] (ι a) := by
    rw [Function.iterate_succ_apply, ha']
    exact congrArg _ ((frobeniusEquiv p F).symm_apply_apply (ι a))
  have hx' : (frobeniusEquiv p F).symm^[n + 1] (ι a') ∈ overconvergent v 1 := he ▸ hx
  rw [OverconvergentRetraction.diff, retraction_apply_of_mem R₀ a hx,
    show (⟨_, hx⟩ : overconvergent (p := p) v 1) = ⟨_, hx'⟩ from Subtype.ext he.symm,
    retraction_apply_of_mem R₁ a' hx', he, sub_self]

end Retraction

section RetractionDegenerate

/-- The trivial valuation on `𝔽_2`, as an additive valuation. -/
def trivialAddValuationZModTwo : AddValuation (ZMod 2) (WithTop ℝ) :=
  AddValuation.ofValuation 1

/-- Degenerate witness (not the source's object): `p = 2`, `F = 𝔽_2` with the trivial valuation,
`A_K = W(F)` with `ι = id`, `ε = 0` (so `[ε] = 0`, not a system of `p`-power roots of unity) and
`n = 0`; then `R_{K,0} = id`. It shows only that the fields are jointly satisfiable. -/
def overconvergentRetractionDegenerate :
    OverconvergentRetraction 2 trivialAddValuationZModTwo
      (RingHom.id (WittVector 2 (ZMod 2))) 0 0 where
  toFun := id
  continuous_toFun := @continuous_id _ (overconvergentTopology 2 trivialAddValuationZModTwo 1)
  apply_expansion k y _ := by
    have hs : ∑ i : Fin (2 ^ k), teichmuller 2 (0 : ZMod 2) ^ (i : ℕ) *
        frobenius^[k] (RingHom.id (WittVector 2 (ZMod 2)) (y i)) =
        frobenius^[k] (y ⟨0, pow_pos (Fact.out : (2 : ℕ).Prime).pos k⟩) := by
      rw [Fintype.sum_eq_single ⟨0, pow_pos (Fact.out : (2 : ℕ).Prime).pos k⟩]
      · rw [pow_zero, one_mul, RingHom.id_apply]
      · intro i hi
        have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        rw [teichmuller_zero, zero_pow hi', zero_mul]
    change (frobeniusEquiv 2 (ZMod 2)).symm^[0 + k] (∑ i : Fin (2 ^ k),
        teichmuller 2 (0 : ZMod 2) ^ (i : ℕ) *
          frobenius^[k] (RingHom.id (WittVector 2 (ZMod 2)) (y i))) =
      (frobeniusEquiv 2 (ZMod 2)).symm^[0] (RingHom.id (WittVector 2 (ZMod 2)) (y _))
    rw [hs, zero_add, Function.iterate_zero, id, RingHom.id_apply]
    refine Function.LeftInverse.iterate (fun x => ?_) k _
    have h := (frobeniusEquiv 2 (ZMod 2)).symm_apply_apply x
    rwa [WittVector.frobeniusEquiv_apply] at h
  mem_range x := ⟨x, rfl⟩

end RetractionDegenerate

end

end OverconvergentDecompletionSanity
