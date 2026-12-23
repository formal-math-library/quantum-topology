/-
Two-cocycles of the small quantum group become coboundaries on the De Concini–Kac form.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.SmallQuotient
import Canon.Lemmas.StatementNotions.SmallHopf.Torus
import Canon.Lemmas.StatementNotions.Thickening.Lifting
import Canon.Lemmas.StatementNotions.Thickening.Weights

/-!
# Two-cocycles of the small quantum group

## Main results

* `StatementNotions.Thickening.exists_normalized_smallHopf`: a coboundary makes a cocycle of the small
  quantum group with trivial coefficients vanish on the torus.
* `StatementNotions.Thickening.exists_cochain`: the cocycle becomes a coboundary on the De Concini–Kac
  form.
-/

open Coalgebra QuantumGroup

noncomputable section

namespace StatementNotions.Thickening

open SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]
  {D : RibbonDatum G ℂ q} {N : Type*} [AddCommGroup N] [Module ℂ N]
  {τ : SmallHopf G q →ₗ[ℂ] SmallHopf G q →ₗ[ℂ] N}

/-- **A coboundary makes a cocycle vanish on the torus.** -/
theorem exists_normalized_smallHopf
    (hτ : ∀ a b d, counit (R := ℂ) a • τ b d + τ a (b * d) =
      τ (a * b) d + counit (R := ℂ) d • τ a b) :
    ∃ (c : SmallHopf G q →ₗ[ℂ] N) (τ' : SmallHopf G q →ₗ[ℂ] SmallHopf G q →ₗ[ℂ] N),
      (∀ a b, τ' a b = τ a b + c (a * b) - counit (R := ℂ) a • c b - counit (R := ℂ) b • c a) ∧
      (∀ a b d, counit (R := ℂ) a • τ' b d + τ' a (b * d) =
        τ' (a * b) d + counit (R := ℂ) d • τ' a b) ∧
      ∀ μ a, τ' (K G q μ) a = 0 ∧ τ' a (K G q μ) = 0 := by
  obtain ⟨T, _, _, g, hg⟩ := exists_torus (G := G) (q := q) (Nat.zero_lt_one.trans hq.1.one_lt)
  obtain ⟨c, τ', h1, h2, h3⟩ := exists_normalized (ε := Bialgebra.counitAlgHom ℂ (SmallHopf G q))
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (g := g) (fun t => by
      obtain ⟨μ, hμ⟩ := hg.le ⟨t, rfl⟩
      rw [← hμ]
      exact counit_K μ) hτ
  refine ⟨c, τ', h1, h2, fun μ a => ?_⟩
  obtain ⟨t, ht⟩ := hg.ge ⟨μ, rfl⟩
  exact ht ▸ h3 t a

/-- **A two-cocycle of the small quantum group with trivial coefficients is a coboundary on the De
Concini–Kac form.** -/
theorem exists_cochain [DecidableEq I] (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hτ : ∀ a b c, counit (R := ℂ) a • τ b c + τ a (b * c) =
      τ (a * b) c + counit (R := ℂ) c • τ a b) :
    ∃ κ : Uq.deConciniKacSpecialization ℂ G.cartan q →ₗ[ℂ] N, ∀ a b, κ (a * b) =
      Uq.counitSpec ℂ G.cartan q a • κ b + Uq.counitSpec ℂ G.cartan q b • κ a +
        τ (specToSmallHopf G q a) (specToSmallHopf G q b) := by
  obtain ⟨c, τ', h1, h2, h3⟩ := exists_normalized_smallHopf hτ
  let R : (I →₀ ℤ) →+ Λ := (Finsupp.linearCombination ℤ G.root).toAddMonoidHom
  have hR (i) : R (Finsupp.single i 1) = G.root i := by simp [R]
  have hc (i) : (G.coroot i).comp R = G.cartan.simpleCoroot i := by
    ext j
    simp [hR, G.coroot_root, G.cartan.simpleCoroot_single]
  have hs (i : I) (μ : Λ →+ ℤ) (ν : I →₀ ℤ) :
      (μ - μ (G.root i) • G.coroot i) (R (G.cartan.rootLatticeReflection i ν)) = μ (R ν) := by
    have h4 : G.cartan.simpleCoroot i ν = G.coroot i (R ν) := DFunLike.congr_fun (hc i).symm ν
    rw [CartanDatum.rootLatticeReflection_apply, map_sub, ← Finsupp.smul_single_one, map_zsmul, hR,
      h4]
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, map_sub, map_zsmul, smul_eq_mul,
      G.coroot_root, G.cartan.cartan_diag]
    ring
  obtain ⟨κ, hκ⟩ := exists_cochain_of_weights (ε := Bialgebra.counitAlgHom ℂ (SmallHopf G q))
    G.isFiniteType isGoodValue two_ne_zero h2 (φ := specToSmallHopf G q) counit_specToSmallHopf
    (g := K G q) counit_K h3 (fun μ ν => by rw [← K_add, ← K_add, add_comm])
    (fun μ => ⟨_, (specToSmallHopf_K μ).symm⟩) (m := fun μ => μ.comp R)
    (fun μ i => by
      rw [specToSmallHopf_E, AddMonoidHom.comp_apply, hR]
      exact K_mul_E μ i)
    (fun μ i => by
      rw [specToSmallHopf_F, AddMonoidHom.comp_apply, map_neg, map_neg, hR]
      exact K_mul_F μ i)
    (fun i ν ⟨μ, hμ⟩ => ⟨μ - μ (G.root i) • G.coroot i, by
      rwa [AddMonoidHom.comp_apply, hs]⟩)
    (fun i j hij => (exists_coweight hD hij).1.imp fun μ hμ => by simpa [hR] using hμ)
    (fun i j hij => (exists_coweight hD hij).2.imp fun μ hμ => by
      rw [AddMonoidHom.comp_apply, map_add, map_nsmul, hR, hR, ← natCast_zsmul,
        CartanDatum.serreExp, Int.toNat_of_nonneg (by
          have := G.cartan.cartan_nonpos i j hij
          omega), ← G.coroot_root]
      exact hμ)
  refine ⟨κ - c ∘ₗ (specToSmallHopf G q).toLinearMap, fun a b => ?_⟩
  have h4 := hκ a b
  rw [h1] at h4
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, h4,
    counit_specToSmallHopf, smul_sub]
  abel

end StatementNotions.Thickening
