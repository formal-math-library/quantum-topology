import Canon.Lemmas.Subfactor.IndexGap.IdempotentSummand
import Canon.Lemmas.Subfactor.IndexGap.RankFPdim
import Canon.Lemmas.TensorCat.FullSubcategory

/-!
# The trace of `∑ j, b j * x * bs j` on the relative commutant

Let `N` be a subalgebra of a complex algebra `M` with a trace `tr`, a map `E : M → N` of
bimodules over `N` that preserves it and a finite dual basis `b`, `bs` of `M` over `N` of index
`r = ∑ j, b j * bs j`. For an element `x` of `M` that commutes with `N`, the element
`∑ j, b j * x * bs j` commutes with `M` (`Subfactor.sum_mul_mul_comm_of_commute`).

When the even bimodules of `N` in `M` form a fusion category,
`tr (∑ j, b j * p * bs j) = r * tr p` for every idempotent `p` commuting with `N`: the bimodules
`p M` and `M p` are dual to each other, so that they have the same Frobenius–Perron dimension,
which is their right rank over `N`; the ranks are `r * tr p` and `tr (∑ j, b j * p * bs j)`. If
moreover the centre of `M` consists of the scalars and the elements commuting with `N` are
spanned by idempotents, then `∑ j, b j * x * bs j = (r * tr x) • 1` for every `x` commuting with
`N`. For a subfactor of finite index this is extremality.

## Main results

* `Subfactor.trace_sum_mul_mul_of_idempotent`: the trace of `∑ j, b j * p * bs j` for an
  idempotent `p` commuting with `N`.
* `Subfactor.sum_mul_mul_eq_smul_one`: the value of `∑ j, b j * x * bs j`.
-/

open CategoryTheory

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
  (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {r : ℝ} (hbr : ∑ j, b j * bs j = (r : ℂ) • (1 : M))
  (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)
  (htr1 : tr 1 = 1)
  (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl (TensorPowerSucc.traceRestrict N tr)
    (TensorPowerSucc N k))
  (hfus : TensorCat.IsFusion ℂ (EvenBimod N))

include hEN hEl hEr hb hbs hbr htr htrE htr1 hX hfus in
/-- When the even bimodules form a fusion category, `tr (∑ j, b j * p * bs j) = r * tr p` for
every idempotent `p` of `M` that commutes with `N`: the two sides are the right ranks of the
bimodules `M p` and `p M`, which are dual to each other and so have the same Frobenius–Perron
dimension. -/
theorem trace_sum_mul_mul_of_idempotent {p : M} (hp : p * p = p)
    (hpN : ∀ n ∈ N, n * p = p * n) : tr (∑ j, b j * p * bs j) = r * tr p := by
  obtain ⟨Y, Y', hY, hY', ⟨hpair⟩, h1, h2⟩ :=
    exists_exactPairing_of_idempotent hEN hEl hEr b bs hb hbs hbr tr htr htrE hp hpN
  have hτ : ∀ a b : ↥N, TensorPowerSucc.traceRestrict N tr (a * b) =
      TensorPowerSucc.traceRestrict N tr (b * a) := fun a b => htr _ _
  obtain ⟨ρ, hρ, -, -⟩ := hY.exists_hasRightRank hX
  obtain ⟨ρ', hρ', -, -⟩ := hY'.exists_hasRightRank hX
  have e1 : (r : ℂ) * tr p = ρ := HasRightRank.unique hτ h1 hρ
  have e2 : tr (∑ j, b j * p * bs j) = ρ' := HasRightRank.unique hτ h2 hρ'
  have r1 : rightRank (TensorPowerSucc.traceRestrict N tr) Y = ρ := by
    rw [rightRank_eq hτ hρ, Complex.ofReal_re]
  have r2 : rightRank (TensorPowerSucc.traceRestrict N tr) Y' = ρ' := by
    rw [rightRank_eq hτ hρ', Complex.ofReal_re]
  let Z : EvenBimod N := ⟨Y, hY⟩
  let Z' : EvenBimod N := ⟨Y', hY'⟩
  have : ExactPairing Z.obj Z'.obj := hpair
  have : ExactPairing Z Z' := (IsEvenBimodule N).exactPairingFullSubcategory Z Z'
  have := hfus
  have hF : TensorCat.FPdim Z' = TensorCat.FPdim Z :=
    TensorCat.GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ Z Z'
  have q1 := rightRank_eq_FPdim hEN hEr b bs hb hbr tr htr htrE htr1 hX hfus Z
  have q2 := rightRank_eq_FPdim hEN hEr b bs hb hbr tr htr htrE htr1 hX hfus Z'
  have hρρ : ρ' = ρ := by
    rw [← r2, ← r1]
    exact q2.trans (hF.trans q1.symm)
  rw [e2, e1, hρρ]

include hEN hEl hEr hb hbs hbr htr htrE htr1 hX hfus in
/-- **The algebraic form of extremality.** Let the even bimodules of `N` in `M` form a fusion
category, let the centre of `M` consist of the scalars and let the elements of `M` that commute
with `N` be spanned by idempotents. Then `∑ j, b j * x * bs j = (r * tr x) • 1` for every `x`
that commutes with `N`. -/
theorem sum_mul_mul_eq_smul_one
    (hcentre : ∀ z : M, (∀ a : M, a * z = z * a) → ∃ c : ℂ, z = c • (1 : M))
    (hspan : ∀ x ∈ Subalgebra.centralizer ℂ (N : Set M),
      x ∈ Submodule.span ℂ {p : M | p ∈ Subalgebra.centralizer ℂ (N : Set M) ∧ p * p = p})
    {x : M} (hx : x ∈ Subalgebra.centralizer ℂ (N : Set M)) :
    ∑ j, b j * x * bs j = ((r : ℂ) * tr x) • (1 : M) := by
  have hx' : ∀ n ∈ N, n * x = x * n := fun n hn => (Subalgebra.mem_centralizer_iff ℂ).mp hx n hn
  obtain ⟨c, hc⟩ := hcentre _ (fun a => sum_mul_mul_comm_of_commute hEN b bs hb hbs hx' a)
  have htrx : tr (∑ j, b j * x * bs j) = r * tr x := by
    refine Submodule.span_induction (p := fun y _ => tr (∑ j, b j * y * bs j) = r * tr y)
      ?_ ?_ ?_ ?_ (hspan x hx)
    · rintro p ⟨hpc, hpp⟩
      exact trace_sum_mul_mul_of_idempotent hEN hEl hEr b bs hb hbs hbr tr htr htrE htr1 hX hfus
        hpp (fun n hn => (Subalgebra.mem_centralizer_iff ℂ).mp hpc n hn)
    · simp
    · intro y z _ _ hy hz
      simp only [mul_add, add_mul, Finset.sum_add_distrib, map_add, hy, hz]
    · intro a y _ hy
      simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, map_smul, hy, smul_eq_mul]
      ring
  rw [hc] at htrx ⊢
  rw [map_smul, htr1, smul_eq_mul, mul_one] at htrx
  rw [htrx]

end Subfactor
