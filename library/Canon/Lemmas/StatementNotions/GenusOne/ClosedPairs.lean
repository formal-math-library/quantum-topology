/-
Commuting pairs of points of a reductive group with a closed orbit.
-/
import Canon.Lemmas.LanglandsSpectral.LS.JacobsonMorozovTriple
import Canon.Lemmas.StatementNotions.CommutingPairs.Jordan
import Canon.Lemmas.StatementNotions.CommutingPairs.TangentBracket
import Canon.Lemmas.StatementNotions.CommutingPairs.TraceForm
import Canon.Lemmas.StatementNotions.GenusOne.OrbitLimit
import Canon.Lemmas.StatementNotions.GenusOne.PointExponential

/-!
# Commuting pairs with a closed orbit are semisimple

Let `x = s exp a` and `y = t exp b` be commuting points of a connected reductive group over `ℂ`,
with `s` and `t` semisimple and `a` and `b` nilpotent tangent vectors that `s` and `t` fix.  The Lie
algebra of these vectors has a non-degenerate trace form, so `a` is an eigenvector of eigenvalue `2`
of the bracket with some `h = ⁅a, f⁆`, and the eigenvalues on the centraliser of `a` are natural.
The conjugates with `exp (-n h)` converge, those of `x` to `s`.  If the orbit of the pair is closed,
`x` is therefore conjugate to `s`.

## Main results

* `StatementNotions.GenusOne.exists_tendsto_conj`: the conjugates that converge.
* `StatementNotions.GenusOne.isSemisimple_of_isClosedOrbit`: closed orbits are semisimple.
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety Filter ShortProofs.GoodLocus
  StatementNotions.CommutingPairs Topology
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]

section Matrix

variable {N : ℕ} {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := ℂ) c)
  (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)

include hc hgen

/-- A tangent vector with a nilpotent matrix is nilpotent. -/
theorem mem_nilpotentCone_of_isNilpotent {ξ : PointDerivation ℂ H}
    (h : IsNilpotent (derivationMatrix c ξ)) : ξ ∈ nilpotentCone ℂ H := by
  refine (mem_nilpotentCone_iff_isNilpotent_action (M := FDComod.ofMatrix c hc)
    (top_le_iff.1 (hgen.ge.trans (Algebra.adjoin_mono ?_))) ξ).2 ?_
  · rw [FDComod.coeffSpan_eq_span_of_basis _ (Pi.basisFun ℂ (Fin N)) c fun j ↦ by
      simpa only [Pi.basisFun_apply] using FDComod.ofMatrix_coact_single c hc j]
    exact Submodule.subset_span
  · suffices (FDComod.ofMatrix c hc).lieAction ξ = Matrix.toLinAlgEquiv' (derivationMatrix c ξ) from
      this ▸ h.map Matrix.toLinAlgEquiv'
    refine (Pi.basisFun ℂ (Fin N)).ext fun j ↦ ?_
    rw [Pi.basisFun_apply]
    change TensorProduct.rid ℂ (Fin N → ℂ) ((PointDerivation.toForm ℂ H ξ).lTensor (Fin N → ℂ)
        ((FDComod.ofMatrix c hc).coact (Pi.single j 1))) = _
    rw [FDComod.ofMatrix_coact_single, map_sum, map_sum]
    ext i
    simp [derivationMatrix, Pi.single_apply]

variable [ConnectedSpace (PrimeSpectrum H)]

/-- A nilpotent tangent vector that two commuting semisimple points fix is an eigenvector of the
bracket with another such vector. -/
theorem exists_lie_lie_eq (hH : IsReductive ℂ H) {s t : Points ℂ H ℂ} (hst : Commute s t)
    (hs : IsSemisimpleMatrix (pointMatrix c s)) (ht : IsSemisimpleMatrix (pointMatrix c t))
    {a : fixedLie s t} (ha : a.1 ∈ nilpotentCone ℂ H) :
    ∃ f : fixedLie s t, ⁅⁅a, f⁆, a⁆ = (2 : ℂ) • a := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := ℂ) (H := H)
  have : FiniteDimensional ℂ (PointDerivation ℂ H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  refine LieModule.exists_lie_lie_eq_two_smul ℂ (M := M) ?_ (ha M)
  refine (LieModule.traceForm_isSymm ..).isRefl.nondegenerate_iff_separatingLeft.2 fun x hx ↦
    Subtype.ext (eq_zero_of_forall_traceForm hH hst (isSemisimple_adjoint hc hgen hs)
      (isSemisimple_adjoint hc hgen ht) hM x.2 fun y hy ↦ hx ⟨y, hy⟩)

/-- Two commuting points have conjugates that converge, those of the first to a semisimple one. -/
theorem exists_tendsto_conj (hH : IsReductive ℂ H) {x y : Points ℂ H ℂ} (hxy : Commute x y) :
    ∃ (g : ℕ → Points ℂ H ℂ) (S T : Matrix (Fin N) (Fin N) ℂ), IsSemisimpleMatrix S ∧
      Tendsto (fun n ↦ pointMatrix c (g n * x * (g n)⁻¹)) atTop (𝓝 S) ∧
      Tendsto (fun n ↦ pointMatrix c (g n * y * (g n)⁻¹)) atTop (𝓝 T) := by
  obtain ⟨s, u, rfl, hs, hu, hsu⟩ := exists_jordan hc hgen x
  obtain ⟨t, v, rfl, ht, hv, htv⟩ := exists_jordan hc hgen y
  obtain ⟨h1, h2⟩ := hsu _ hxy.symm
  obtain ⟨h3, h4⟩ := htv s h1.symm
  obtain ⟨h5, h6⟩ := htv u h2.symm
  have h7 := (hsu s (hsu _ (.refl _)).1.symm).2
  have h8 := (htv t (htv _ (.refl _)).1.symm).2
  obtain ⟨a, ha, hua, ha'⟩ := exists_pointMatrix_eq_exp_of_isNilpotent hc hgen hu
  obtain ⟨b, -, hvb, hb'⟩ := exists_pointMatrix_eq_exp_of_isNilpotent hc hgen hv
  have hmat {p q : Points ℂ H ℂ} (h : Commute p q) :
      Commute (pointMatrix c p) (pointMatrix c q) := by
    rw [Commute, SemiconjBy, ← pointMatrix_mul hc, h.eq, pointMatrix_mul hc]
  have hfix {p : Points ℂ H ℂ} {ξ : PointDerivation ℂ H}
      (h : Commute (pointMatrix c p) (derivationMatrix c ξ)) :
      PointDerivation.adjoint p.hom ξ = ξ :=
    derivationMatrix_injective hgen (by rw [derivationMatrix_adjoint hc, h.eq, mul_assoc,
      ← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc, mul_one])
  let e : fixedLie s t := ⟨a, hfix (ha' _ (hmat h7)), hfix (ha' _ (hmat h5.symm))⟩
  let z : fixedLie s t := ⟨b, hfix (hb' _ (hmat h4)), hfix (hb' _ (hmat h8))⟩
  have hez : ⁅e, z⁆ = 0 := Subtype.ext (derivationMatrix_injective hgen (by
    rw [show (⁅e, z⁆ : fixedLie s t).1 = ⁅a, b⁆ from rfl, derivationMatrix_lie hc,
      (hb' _ (ha' _ (hmat h6.symm)).symm).eq, sub_self]
    exact (map_zero _).symm))
  have ha0 := mem_nilpotentCone_of_isNilpotent hc hgen ha
  obtain ⟨f, hf⟩ := exists_lie_lie_eq hc hgen hH h3 hs ht (a := e) ha0
  obtain ⟨m, hm⟩ := LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (fixedLie s t) (x := e)
    (isNilpotent_ad_of_mem_nilpotentCone ha0)
  -- conjugate with the flow of the bracket of `e` and `f`
  let w : fixedLie s t := ⁅e, f⁆
  choose g hg using fun n : ℕ ↦ exists_pointMatrix_eq_exp hc hgen (-(n : ℂ) • w.1)
  have hgp {p : Points ℂ H ℂ} (hp : PointDerivation.adjoint p.hom w.1 = w.1) (n : ℕ) :
      p * g n = g n * p :=
    mul_inv_eq_iff_eq_mul.1 (pointMatrix_injective hgen
      ((pointMatrix_conj_eq_exp hc (hg n) p).trans (by rw [map_smul, hp, hg])))
  have key (b : fixedLie s t) (k : ℕ) (hb : ⁅w, b⁆ = (k : ℂ) • b) (n : ℕ) :
      derivationMatrix c (PointDerivation.adjoint (g n).hom b.1) =
        Complex.exp (-k) ^ n • derivationMatrix c b.1 := by
    have h := derivationMatrix_lie hc w.1 b.1
    rw [show ⁅w.1, b.1⁆ = (k : ℂ) • b.1 from congrArg Subtype.val hb, map_smul] at h
    have h' := open scoped Matrix.Norms.Operator in exp_mul_eq_smul (b := derivationMatrix c b.1)
      (x := derivationMatrix c (-(n : ℂ) • w.1)) (μ := n * -k) (by
        rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← h, smul_smul, neg_mul_comm])
    rw [Complex.exp_nat_mul] at h'
    rw [derivationMatrix_adjoint hc, hg]
    refine (congrArg (· * _) h').trans ?_
    rw [smul_mul_assoc, mul_assoc]
    change _ • (_ * (NormedSpace.exp (derivationMatrix c _) * _)) = _
    rw [← hg, ← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc, mul_one]
  have hpow (k : ℕ) (hk : k ≠ 0) : Tendsto (fun n ↦ Complex.exp (-k) ^ n) atTop (𝓝 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using Nat.pos_of_ne_zero hk
  let W : Submodule ℂ (fixedLie s t) :=
    { carrier := {b | ∃ l, Tendsto (fun n ↦
        derivationMatrix c (PointDerivation.adjoint (g n).hom b.1)) atTop (𝓝 l)}
      add_mem' := fun ⟨l, hl⟩ ⟨l', hl'⟩ ↦ ⟨l + l', by simpa using hl.add hl'⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun r _ ⟨l, hl⟩ ↦ ⟨r • l, by simpa using hl.const_smul r⟩ }
  obtain ⟨l, hl⟩ : z ∈ W := by
    refine (iSup₂_le fun k hk b hb ↦ ?_ : _ ≤ W)
      (LanglandsSpectral.mem_iSup_eigenspace_of_lie_eq_zero hf hm (i := 0) ⟨z, rfl⟩ hez)
    have hb' := key b k (Module.End.mem_eigenspace_iff.1 hb.1)
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨derivationMatrix c b.1, by simp [hb']⟩
    · exact ⟨_, by simpa only [hb'] using (hpow k hk).smul_const _⟩
  have hexp : Continuous (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → _) := by
    open scoped Matrix.Norms.Operator in
    let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℂ _
    exact NormedSpace.exp_continuous
  have hlim {p v : Points ℂ H ℂ} {b : PointDerivation ℂ H} {l : Matrix (Fin N) (Fin N) ℂ}
      (hp : PointDerivation.adjoint p.hom w.1 = w.1)
      (hv : pointMatrix c v = NormedSpace.exp (derivationMatrix c b)) (hl : Tendsto (fun n ↦
        derivationMatrix c (PointDerivation.adjoint (g n).hom b)) atTop (𝓝 l)) :
      Tendsto (fun n ↦ pointMatrix c (g n * (p * v) * (g n)⁻¹)) atTop
        (𝓝 (pointMatrix c p * NormedSpace.exp l)) := by
    have h (n) : pointMatrix c (g n * (p * v) * (g n)⁻¹) = pointMatrix c p *
        NormedSpace.exp (derivationMatrix c (PointDerivation.adjoint (g n).hom b)) := by
      rw [← pointMatrix_conj_eq_exp hc hv, ← pointMatrix_mul hc, ← mul_assoc, ← hgp hp, mul_assoc,
        mul_assoc, mul_assoc]
    simp only [h]
    exact ((hexp.tendsto l).comp hl).const_mul (pointMatrix c p)
  refine ⟨g, pointMatrix c s, pointMatrix c t * NormedSpace.exp l, hs, ?_,
    hlim w.2.2 hvb hl⟩
  have h0 := (hpow 2 two_ne_zero).smul_const (derivationMatrix c a)
  rw [zero_smul] at h0
  have h1 := hlim w.2.1 hua (h0.congr fun n ↦ (key e 2 (by exact_mod_cast hf) n).symm)
  rwa [NormedSpace.exp_zero, mul_one] at h1

end Matrix

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Commuting pairs with a closed orbit are semisimple.** -/
theorem isSemisimple_of_isClosedOrbit (hH : IsReductive ℂ H)
    {ρ : ChainFactorization.ClassicalCharacterVariety.Representation H 1}
    (hρ : IsClosedOrbit (isAlgebraCoaction_repComodule (H := H) (g := 1)) ρ.eval) (i : Loops 1) :
    Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) (ρ.1 i).hom) := by
  obtain ⟨N, c, hc, hgen⟩ := exists_comatrix_adjoin_eq_top ℂ H
  have h : Commute (ρ.1 (.inl 0)) (ρ.1 (.inr 0)) :=
    commutatorElement_eq_one_iff_commute.1 (by simpa [commutatorProduct] using ρ.2)
  have hi : Commute (ρ.1 i) (ρ.1 i.swap) := by
    rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0
    exacts [h, h.symm]
  obtain ⟨g, S, T, hS, hx, hy⟩ := exists_tendsto_conj hc hgen hH hi
  obtain ⟨v, hv⟩ := exists_conj_of_tendsto hgen hρ fun j ↦ by
    obtain rfl | hj := eq_or_ne j i
    · exact ⟨S, hx⟩
    · exact ⟨T, (by decide : ∀ i j : Loops 1, j ≠ i → j = i.swap) i j hj ▸ hy⟩
  have h1 := isSemisimpleMatrix_conj hc (tendsto_nhds_unique hx (hv i) ▸ hS) v⁻¹
  rw [show v⁻¹ * (v * ρ.1 i * v⁻¹) * v⁻¹⁻¹ = ρ.1 i by group] at h1
  exact isSemisimple_adjoint hc hgen h1

end StatementNotions.GenusOne

end
