/-
The sum over all parameters of the ordered product of monomial operators along a strand is, on a
singular vector, a multisum of a `q`-proper function.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.StrandProd
import Canon.Lemmas.QHolonomic.SimpleLie.Vev

/-!
# The sum of the ordered products along a strand

Let `A l κ`, `B l κ` be monomial operators (`QuantumGroup.monoOp`) on a module of a quantum group
of finite type, for `l` in `Fin L` and parameters `κ : V → ℤ`, and let a strand visit the first
and the second legs `A l`, `B l` of the letters `l` and the operator `G` of `K_{-2ρ}` in some
order, every leg at least once.  Suppose that the sum over all families of parameters, one for
each `l`, of the ordered product of the operators met along the strand is a scalar `J'`.  Then
`J'` is the sum over the lattice of all parameters of a function of the highest weight and of the
parameters that does not depend on the module and is a multisum of a `q`-proper function
(`QuantumGroup.exists_strandSum`).

The proof multiplies the monomial operators along the strand (`QuantumGroup.prod_map_monoOp`),
applies the product to a singular vector of the highest weight and reads off the coefficient of
that vector (`QuantumGroup.exists_vev`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QuantumGroup

open QHolonomic

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
variable {V : Type*} {L : ℕ}

variable {C s ρ} in
/-- The weight projection of `μ` kills the sums of vectors of the other weights. -/
theorem weightProj_mulVec_of_mem_iSup (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ ⨆ ν : {ν : I → ℤ // ν ≠ μ}, weightVectors C s ρ ν) :
    (weightProj C s ρ μ).mulVec x = 0 := by
  rw [weightProj_eq_toMatrix' hq hW, LinearMap.toMatrix'_mulVec]
  exact Submodule.projection_apply_of_mem_right _ hx

/-- The scalar function and the word, in the parameters of all the letters, of the operator met
at a visit of the strand: `none` is the operator of `K_{-2ρ}`, `some (l, true)` the first leg of
the letter `l` and `some (l, false)` its second leg. -/
def visitFactor (gA gB : Fin L → (I ⊕ V → ℤ) → K) (wA wB : Fin L → PWord I V) :
    Option (Fin L × Bool) → ((I ⊕ Fin L × V → ℤ) → K) × PWord I (Fin L × V)
  | none => (twoRhoCoeff C s, [])
  | some (l, true) => (fun z => gA l (Sum.elim (z ∘ Sum.inl) (paramSlice l (z ∘ Sum.inr))),
      (wA l).comap (paramSlice l))
  | some (l, false) => (fun z => gB l (Sum.elim (z ∘ Sum.inl) (paramSlice l (z ∘ Sum.inr))),
      (wB l).comap (paramSlice l))

variable {C s ρ} in
/-- The monomial operator of `visitFactor` is the operator met at the visit, at the parameters of
its letter. -/
theorem monoOp_visitFactor (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (gA gB : Fin L → (I ⊕ V → ℤ) → K)
    (wA wB : Fin L → PWord I V) (x : Option (Fin L × Bool)) (κ : Fin L × V → ℤ) :
    monoOp C s ρ (visitFactor C s gA gB wA wB x).1 (visitFactor C s gA gB wA wB x).2 κ =
      x.elim (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) fun y =>
        if y.2 then monoOp C s ρ (gA y.1) (wA y.1) (paramSlice y.1 κ)
        else monoOp C s ρ (gB y.1) (wB y.1) (paramSlice y.1 κ) := by
  rcases x with _ | ⟨l, _ | _⟩
  · exact (map_K_neg_twoRho_eq_monoOp hq hW κ).symm
  · exact monoOp_comap (gB l) (wB l) (paramSlice l) κ
  · exact monoOp_comap (gA l) (wA l) (paramSlice l) κ

/-- **The sum along a strand is a multisum.**  Let `gA l`, `gB l` be `q`-proper scalar functions
and `wA l`, `wB l` words with affine exponents in parameters `κ : V → ℤ`, for `l` in `Fin L`, and
let `visits` be a list in which every `some (l, b)` occurs.  There is a multisum `Ψ` of a
`q`-proper function, of a weight and of parameters indexed by `Fin L × V`, with the following
property.  In every module in matrix form which is the sum of its weight spaces and has a
non-zero singular vector of weight `λ`, if the monomial operators `A l κ`, `B l κ` of these data
are such that for every `κ` outside a finite set `S` one of `A l κ`, `B l κ` vanishes, and if
the sum over the families `κ : Fin L → V → ℤ` with values in `S` of the ordered products along
`visits` of the operators `A l (κ l)` (at `some (l, true)`), `B l (κ l)` (at `some (l, false)`)
and `K_{-2ρ}` (at `none`) is the scalar `J'`, then `Ψ (λ, ·)` has finite support and `J'` is its
sum over the lattice of parameters. -/
theorem exists_strandSum (hs : ¬ IsOfFinOrder s) (hC : C.IsFiniteType) {V : Type} [Fintype V]
    [DecidableEq V] {L : ℕ} (gA gB : Fin L → (I ⊕ V → ℤ) → K) (wA wB : Fin L → PWord I V)
    (hg : ∀ l, IsQProper s (gA l) ∧ IsQProper s (gB l))
    (hw : ∀ l, (wA l).IsAff ∧ (wB l).IsAff) (visits : List (Option (Fin L × Bool)))
    (hvis : ∀ l b, some (l, b) ∈ visits) :
    ∃ Ψ : (I ⊕ (Fin L × V) → ℤ) → K, IsQMultisum s Ψ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K),
        (⨆ μ, weightVectors C s ρ μ = ⊤) → ∀ (lam : I → ℤ) (η : ι → K), η ≠ 0 →
        IsWeightVector C s ρ lam η → IsSingular C s ρ η → ∀ (J' : K) (S : Finset (V → ℤ)),
        (∀ l κ, κ ∉ S →
          monoOp C s ρ (gA l) (wA l) κ = 0 ∨ monoOp C s ρ (gB l) (wB l) κ = 0) →
        ∑ κ ∈ Fintype.piFinset (fun _ : Fin L => S),
          (visits.map fun x =>
            x.elim (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) fun y =>
              if y.2 then monoOp C s ρ (gA y.1) (wA y.1) (κ y.1)
              else monoOp C s ρ (gB y.1) (wB y.1) (κ y.1)).prod = J' • (1 : Matrix ι ι K) →
        (Function.support fun k : Fin L × V → ℤ => Ψ (Sum.elim lam k)).Finite ∧
          J' = ∑ᶠ k : Fin L × V → ℤ, Ψ (Sum.elim lam k) := by
  classical
  have hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1 := by
    intro n hn
    rw [← zpow_natCast, ← zpow_mul]
    exact zpow_ne_one_of_not_isOfFinOrder hs _
      (mul_ne_zero (C.index_pos hC).ne' (by exact_mod_cast hn))
  obtain ⟨fs, hfs⟩ : ∃ fs, fs = visits.map (visitFactor C s gA gB wA wB) := ⟨_, rfl⟩
  have hfs' : ∀ f ∈ fs, IsQProper s f.1 ∧ f.2.IsAff := by
    intro f hf
    rw [hfs] at hf
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hf
    rcases x with _ | ⟨l, _ | _⟩
    · exact ⟨isQProper_twoRhoCoeff C s, fun _ h => absurd h List.not_mem_nil⟩
    · exact ⟨isQProper_comp_paramSlice l (hg l).2, isAff_comap_paramSlice l (hw l).2⟩
    · exact ⟨isQProper_comp_paramSlice l (hg l).1, isAff_comap_paramSlice l (hw l).1⟩
  obtain ⟨Φ, hΦ, hvev⟩ := exists_vev C s hs hC (fs.map Prod.snd).flatten
    (isAff_flatten fs fun f hf => (hfs' f hf).2)
  refine ⟨fun z => Φ z * prodCoeff C fs z,
    hΦ.mul_isQProper (isQProper_prodCoeff C s fs hfs'), ?_⟩
  intro ι _ _ ρ hW lam η hη hwt hsing J' S hS hsum
  -- the ordered product along the strand is one monomial operator
  have hprod : ∀ κ : Fin L × V → ℤ,
      (visits.map fun x =>
        x.elim (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) fun y =>
          if y.2 then monoOp C s ρ (gA y.1) (wA y.1) (paramSlice y.1 κ)
          else monoOp C s ρ (gB y.1) (wB y.1) (paramSlice y.1 κ)).prod =
        monoOp C s ρ (prodCoeff C fs) (fs.map Prod.snd).flatten κ := by
    intro κ
    rw [← prod_map_monoOp hq hW, hfs, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    exact (monoOp_visitFactor hq hW gA gB wA wB x κ).symm
  -- the coefficient of the singular vector in its image
  have hcoef : ∀ κ : Fin L × V → ℤ,
      (weightProj C s ρ lam).mulVec
          ((monoOp C s ρ (prodCoeff C fs) (fs.map Prod.snd).flatten κ).mulVec η) =
        (Φ (Sum.elim lam κ) * prodCoeff C fs (Sum.elim lam κ)) • η := by
    intro κ
    obtain ⟨r, hr, e⟩ := hvev ρ lam η hwt hsing κ
    rw [monoOp_mulVec hq hW _ _ _ hwt, e, Matrix.mulVec_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, weightProj_mulVec_of_mem hq hW hwt,
      weightProj_mulVec_of_mem_iSup hq hW hr, add_zero, smul_smul, mul_comm]
  -- outside of the families with values in `S` the operator vanishes
  have hT : ∀ κ : Fin L × V → ℤ,
      κ ∉ (Fintype.piFinset fun _ : Fin L => S).map
        (Equiv.curry (Fin L) V ℤ).symm.toEmbedding →
      monoOp C s ρ (prodCoeff C fs) (fs.map Prod.snd).flatten κ = 0 := by
    intro κ hκ
    rw [← hprod]
    have hl : ∃ l, paramSlice l κ ∉ S := by
      by_contra hcon
      push Not at hcon
      exact hκ (Finset.mem_map.2 ⟨fun l => paramSlice l κ, Fintype.mem_piFinset.2 hcon, rfl⟩)
    obtain ⟨l, hl⟩ := hl
    apply List.prod_eq_zero
    rcases hS l _ hl with h0 | h0
    · exact List.mem_map.2 ⟨some (l, true), hvis l true, by simp [h0]⟩
    · exact List.mem_map.2 ⟨some (l, false), hvis l false, by simp [h0]⟩
  have hsub : (Function.support fun k : Fin L × V → ℤ =>
      Φ (Sum.elim lam k) * prodCoeff C fs (Sum.elim lam k)) ⊆
      ↑((Fintype.piFinset fun _ : Fin L => S).map
        (Equiv.curry (Fin L) V ℤ).symm.toEmbedding) := by
    intro κ hκ
    by_contra h
    have h1 := hcoef κ
    rw [hT κ h, Matrix.zero_mulVec, Matrix.mulVec_zero] at h1
    exact hκ ((smul_eq_zero.1 h1.symm).resolve_right hη)
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_map]
  -- apply the hypothesis to the singular vector and take the component of its weight
  have h1 := congrArg (fun M : Matrix ι ι K => (weightProj C s ρ lam).mulVec (M.mulVec η)) hsum
  simp only [Matrix.sum_mulVec, Matrix.mulVec_sum, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, weightProj_mulVec_of_mem hq hW hwt] at h1
  have h2 : ∀ κ ∈ Fintype.piFinset fun _ : Fin L => S,
      (weightProj C s ρ lam).mulVec
          ((visits.map fun x : Option (Fin L × Bool) =>
            x.elim (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) fun y =>
              if y.2 then monoOp C s ρ (gA y.1) (wA y.1) (κ y.1)
              else monoOp C s ρ (gB y.1) (wB y.1) (κ y.1)).prod.mulVec η) =
        (Φ (Sum.elim lam ((Equiv.curry (Fin L) V ℤ).symm κ)) *
          prodCoeff C fs (Sum.elim lam ((Equiv.curry (Fin L) V ℤ).symm κ))) • η := by
    intro κ _
    rw [← hcoef, ← hprod]
    rfl
  rw [Finset.sum_congr rfl h2, ← Finset.sum_smul] at h1
  exact (smul_left_injective K hη h1).symm

end QuantumGroup

end
