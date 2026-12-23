/-
The average over the normaliser of a torus.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrder
import Canon.Lemmas.StatementNotions.GenusOne.TorusNormaliser

/-!
# The average over the normaliser of a torus

The coefficient of the trivial character is a linear form on the functions on a torus that is
invariant under translations.  If the torus has finitely many cosets in its normaliser, the average
of the translates of this form is an invariant linear form for the normaliser.

## Main result

* `StatementNotions.GenusOne.exists_average`
-/

noncomputable section

open AffineGroup StatementNotions.CommutingPairs WithConv

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **The average over the normaliser of a torus.** -/
theorem exists_average {s : Finset (Points ℂ H ℂ)}
    (hs : (s : Set (Points ℂ H ℂ)) ⊆ torusNormaliser φ₀)
    (hs' : ∀ n ∈ torusNormaliser φ₀, ∃! m, m ∈ s ∧ ∃ τ, n = m * torusPoints φ₀ τ) :
    ∃ ω : WithConv (H →ₗ[ℂ] ℂ), ω.ofConv 1 = 1 ∧
      (∀ a : H, (∀ n ∈ torusNormaliser φ₀, n.hom a = 0) → ω.ofConv a = 0) ∧
      ∀ n ∈ torusNormaliser φ₀, toConv n.hom.toLinearMap * ω = ω := by
  let c (n : Points ℂ H ℂ) : WithConv (H →ₗ[ℂ] ℂ) := toConv n.hom.toLinearMap
  have hc (n n') : c (n * n') = c n * c n' := AlgHom.toLinearMap_convMul n n'
  have hT (τ) : torusPoints φ₀ τ ∈ torusNormaliser φ₀ := Subgroup.le_normalizer ⟨τ, rfl⟩
  -- the invariant form of the torus
  let ω₀ : AddMonoidAlgebra ℂ Λ →ₗ[ℂ] ℂ :=
    Finsupp.lapply 0 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  let ω₁ : WithConv (H →ₗ[ℂ] ℂ) := toConv (ω₀ ∘ₗ φ₀.toCoalgHom.toLinearMap)
  have h1 (τ) : c (torusPoints φ₀ τ) * ω₁ = ω₁ := by
    have h : toConv τ.hom.toLinearMap * toConv ω₀ = toConv ω₀ := by
      refine ofConv_injective (AddMonoidAlgebra.lhom_ext' fun χ ↦ LinearMap.ext_ring ?_)
      obtain rfl | hχ := eq_or_ne χ 0
      · simp [ω₀, ← AddMonoidAlgebra.one_def, Algebra.TensorProduct.one_def]
      · simp [ω₀, hχ]
    exact ofConv_injective ((LinearMap.convMul_comp_coalgHom_distrib (toConv τ.hom.toLinearMap)
      (toConv ω₀) φ₀.toCoalgHom).symm.trans (congrArg (fun ω ↦ ω.ofConv ∘ₗ _) h))
  have h2 {m} (hm : m ∈ torusNormaliser φ₀) {a : H} (ha : ∀ n ∈ torusNormaliser φ₀, n.hom a = 0) :
      (c m * ω₁).ofConv a = 0 := by
    let b : AddMonoidAlgebra ℂ Λ :=
      (Points.map (Algebra.ofId ℂ _) m * torusPoints φ₀ (.of (AlgHom.id ℂ _))).hom a
    have hb : b = 0 := eq_zero_of_forall_torsion one_pos fun τ _ ↦ by
      refine Eq.trans ?_ (ha (m * torusPoints φ₀ τ) (mul_mem hm (hT τ)))
      have h : Points.map τ.hom (Points.map (Algebra.ofId ℂ _) m * torusPoints φ₀ (.of (.id ℂ _))) =
          m * torusPoints φ₀ τ := by
        rw [map_mul]
        exact congrArg (· * torusPoints φ₀ τ) (Points.ext fun a ↦ τ.hom.commutes (m.hom a))
      exact DFunLike.congr_fun (congrArg Points.hom h) a
    refine Eq.trans ?_ (congrArg ω₀ hb)
    refine LinearMap.congr_fun (f := (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map m.hom.toLinearMap
      ω₁.ofConv)) (g := ω₀ ∘ₗ (Algebra.TensorProduct.lmul' ℂ).toLinearMap ∘ₗ
      (Algebra.TensorProduct.map (Points.map (Algebra.ofId ℂ _) m).hom
        (torusPoints φ₀ (.of (.id ℂ _))).hom).toLinearMap)
      (TensorProduct.ext' fun x y ↦ ?_) (Coalgebra.comul a)
    refine (map_smul ω₀ (m.hom x) (φ₀ y)).symm.trans (congrArg ω₀ ?_)
    exact Algebra.smul_def _ _
  have h3 : (s.card : ℂ) ≠ 0 := by
    obtain ⟨m, hm, -⟩ := hs' 1 (one_mem _)
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm.1)
  refine ⟨(s.card : ℂ)⁻¹ • ∑ m ∈ s, c m * ω₁, ?_, fun a ha ↦ ?_, fun n hn ↦ ?_⟩
  · have h (m) : (c m * ω₁).ofConv 1 = 1 := by
      have h : (φ₀.toCoalgHom 1).coeff 0 = 1 :=
        (congrArg (fun b ↦ b.coeff 0) (map_one φ₀)).trans (by simp [AddMonoidAlgebra.one_def])
      simp [c, ω₁, ω₀, Algebra.TensorProduct.one_def, h]
    simp [h, h3]
  · rw [ofConv_smul, ofConv_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.sum_eq_zero fun m hm ↦ h2 (hs hm) ha, smul_zero]
  · choose! σ hσ using fun m (hm : m ∈ s) ↦ (hs' (n * m) (mul_mem hn (hs hm))).exists
    have h4 : Set.InjOn σ s := fun m hm m' hm' h ↦ by
      obtain ⟨τ, hτ⟩ := (hσ m hm).2
      obtain ⟨τ', hτ'⟩ := (hσ m' hm').2
      refine (hs' m (hs hm)).unique ⟨hm, 1, by simp⟩ ⟨hm', τ'⁻¹ * τ, ?_⟩
      rw [← mul_right_inj n, ← mul_assoc, hτ, hτ', h, map_mul, map_inv]
      group
    have h5 : ∑ m ∈ s, c n * (c m * ω₁) = ∑ m ∈ s, c m * ω₁ :=
      Finset.sum_nbij σ (fun m hm ↦ (hσ m hm).1) h4
        (Finset.surjOn_of_injOn_of_card_le σ (fun m hm ↦ (hσ m hm).1) h4 le_rfl) fun m hm ↦ by
          obtain ⟨τ, hτ⟩ := (hσ m hm).2
          rw [← mul_assoc, ← hc, hτ, hc, mul_assoc, h1]
    change c n * _ = _
    rw [mul_smul_comm, Finset.mul_sum, h5]

end StatementNotions.GenusOne

end
