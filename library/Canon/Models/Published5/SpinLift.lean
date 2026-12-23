import Canon.Models.Published5.SpinLiftCusp
import Canon.Models.Published5.SpinLiftSign
import Canon.Published5.SpinLift

/-!
# Spin lifts and spin structures

On a hyperbolic surface a spin structure has exactly one spin lift, formed by the matrices of sign
`1` (`Published5.SpinLiftModel.HasSign`), and a lift of the Fuchsian group without `-1` is the spin
lift of exactly one spin structure.
-/

open UpperHalfPlane Manifold Manifold.PuncturedTangentBundle FundamentalGroup
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Published5.SpinLiftModel

attribute [local instance] Complex.finrank_real_complex_fact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {p : ℍ → S}

section Unique

variable [Fact (Module.finrank ℝ E = 2)] [IsManifold I 1 S] [ConnectedSpace S]
  {Γ₀ : Subgroup SL(2, ℝ)}

/-- The matrices of a group without `-1` that lie over the covering transformations and have the
sign `1` form the spin lift. -/
theorem isSpinLift_of_hasSign {hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p} {w : Vec}
    {ξ : Surface.SpinStructureB I S (push hp w)} {Γ : Subgroup SL(2, ℝ)}
    (h : Teichmuller.IsUniformization Γ p) (hε : ∀ A ∈ Γ, HasSign hp w ξ A 1) :
    IsSpinLift ξ p Γ := by
  have hdeck := Teichmuller.UniformizationSanity.apply_smul Γ p h
  have hneg (A : SL(2, ℝ)) (hA : HasSign hp w ξ A (-1)) : HasSign hp w ξ (-A) 1 := by
    simpa using (hasSign_neg_one (hp := hp) (w := w) (ξ := ξ)).mul
      (fun z => by rw [Teichmuller.neg_one_smul_eq]) hA
  refine ⟨h, hp, fun h1 => ?_, fun γ hγ hreg x M hx hM => ?_⟩
  · exact absurd ((hε _ h1).unique (hdeck _ h1) hasSign_neg_one) (by decide)
  have hM1 := Teichmuller.HolonomyLiftSanity.isHolonomyLift_mem Γ p h _ M hM
  have hM' (z : ℍ) : p (M • z) = p z := by
    rcases hM1 with h1 | h1
    · exact hdeck M h1 z
    · have h2 := hdeck _ h1 z
      rwa [Teichmuller.neg_smul_eq] at h2
  obtain ⟨-, hper, κ, -, hκγ, hsm, hκ, hT⟩ := hM
  have h1 : HasSign hp w ξ M (ξ.toMonoidHom x) := hasSign_of_curve γ hγ hreg hM' hκγ hsm hκ
    (Teichmuller.HolonomyLiftSanity.isTangentLift_deck Γ p h
      (fun t => γ (Circle.exp (2 * Real.pi * t))) hper κ hκγ hsm hκ M hT) hT hx
  refine ⟨fun h2 => hM1.resolve_right fun h3 => ?_, fun h2 => hM1.resolve_left fun h3 => ?_⟩
  · have h4 : HasSign hp w ξ M (-1) := by
      have h5 := (hasSign_neg_one (hp := hp) (w := w) (ξ := ξ)).mul
        (fun z => by rw [Teichmuller.neg_one_smul_eq]) (hε _ h3)
      simpa using h5
    exact absurd (h2.symm.trans (h1.unique hM' h4)) (by decide)
  · exact absurd (h2.symm.trans (h1.unique hM' (hε _ h3))) (by decide)

/-- The matrices over the covering transformations that have the sign `1` form the spin lift. -/
theorem isSpinLift_signGroup {hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p} {w : Vec}
    {ξ : Surface.SpinStructureB I S (push hp w)} (h : Teichmuller.IsUniformization Γ₀ p) :
    IsSpinLift ξ p (signGroup hp w ξ) := by
  refine isSpinLift_of_hasSign ?_ fun A hA => hA.2
  have hfib (z z' : ℍ) : p z = p z' ↔ ∃ A ∈ signGroup hp w ξ, A • z = z' := by
    constructor
    · intro hz
      obtain ⟨A, hA, rfl⟩ := (h.2.2.2 z z').1 hz
      have hA' := Teichmuller.UniformizationSanity.apply_smul Γ₀ p h A hA
      obtain ⟨ε, hε⟩ := exists_hasSign (hp := hp) (w := w) (ξ := ξ) hA'
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨A, ⟨hA', hε⟩, rfl⟩
      · refine ⟨-A, ⟨fun z => by rw [Teichmuller.neg_smul_eq, hA'], ?_⟩,
          Teichmuller.neg_smul_eq A z⟩
        simpa using (hasSign_neg_one (hp := hp) (w := w) (ξ := ξ)).mul
          (fun z => by rw [Teichmuller.neg_one_smul_eq]) hε
    · rintro ⟨A, hA, rfl⟩
      exact (hA.1 z).symm
  exact ⟨Teichmuller.UniformizationSanity.discreteTopology_of_fibres _ p h.2.2.1 hfib, h.2.1,
    h.2.2.1, hfib⟩

/-- Two spin lifts for the same spin structure have the same matrices. -/
theorem le_of_isSpinLift {v₀ : PuncturedTangentBundle I S} {ξ : Surface.SpinStructureB I S v₀}
    {Γ Γ' : Subgroup SL(2, ℝ)} (h : IsSpinLift ξ p Γ) (h' : IsSpinLift ξ p Γ') : Γ ≤ Γ' := by
  intro A hA
  have hA' := Teichmuller.UniformizationSanity.apply_smul Γ p h.isUniformization A hA
  by_cases hfix : ∃ z : ℍ, A • z = z
  · obtain ⟨z, hz⟩ := hfix
    rcases Teichmuller.UniformizationSanity.free Γ p h.isUniformization A hA z hz with rfl | rfl
    · exact one_mem _
    · exact absurd hA h.neg_one_notMem
  push Not at hfix
  -- a matrix over the same covering transformation that lies in both groups
  suffices hC : ∃ C, (C = A ∨ C = -A) ∧ C ∈ Γ ∧ C ∈ Γ' by
    obtain ⟨C, rfl | rfl, h1, h2⟩ := hC
    · exact h2
    · refine absurd (mul_mem h1 (inv_mem hA)) ?_
      rw [neg_mul, mul_inv_cancel]
      exact h.neg_one_notMem
  have key (B : SL(2, ℝ)) (hB : ∀ z, p (B • z) = p z) (hBf : ∀ z : ℍ, B • z ≠ z)
      (hτ : 0 < B 0 0 + B 1 1) : ∃ C, (C = B ∨ C = -B) ∧ C ∈ Γ ∧ C ∈ Γ' := by
    obtain ⟨γ, hγ, hreg, hM⟩ := exists_isHolonomyLift h.isUniformization h.isLocalDiffeomorph hB
      hBf hτ
    have := pathConnectedSpace_tangent h.isLocalDiffeomorph h.isUniformization.2.1.surjective
    obtain ⟨x, hx⟩ := exists_representsLoop v₀ (tangentLift γ hγ hreg)
    rcases Int.units_eq_one_or (ξ.toMonoidHom x) with h1 | h1
    · exact ⟨B, Or.inl rfl, (h.mem_of_curve γ hγ hreg x B hx hM).1 h1,
        (h'.mem_of_curve γ hγ hreg x B hx hM).1 h1⟩
    · exact ⟨-B, Or.inr rfl, (h.mem_of_curve γ hγ hreg x B hx hM).2 h1,
        (h'.mem_of_curve γ hγ hreg x B hx hM).2 h1⟩
  rcases lt_trichotomy (A 0 0 + A 1 1) 0 with hτ | hτ | hτ
  · obtain ⟨C, hC, h1⟩ := key (-A) (fun z => by rw [Teichmuller.neg_smul_eq, hA'])
      (fun z => by rw [Teichmuller.neg_smul_eq]; exact hfix z) (by
        simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        linarith)
    exact ⟨C, by rwa [neg_neg, or_comm] at hC, h1⟩
  · obtain ⟨z, hz⟩ := Teichmuller.exists_fix_of_trace_sq_lt A (by rw [hτ]; norm_num)
    exact absurd hz (hfix z)
  · exact key A hA' hfix hτ

/-- The matrices of the spin lift are those over the covering transformations that have the sign
`1`. -/
theorem eq_signGroup {hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p} {w : Vec}
    {ξ : Surface.SpinStructureB I S (push hp w)} {Γ : Subgroup SL(2, ℝ)} (h : IsSpinLift ξ p Γ) :
    Γ = signGroup hp w ξ :=
  have h' := isSpinLift_signGroup (hp := hp) (w := w) (ξ := ξ) h.isUniformization
  le_antisymm (le_of_isSpinLift h h') (le_of_isSpinLift h' h)

/-- **Every spin structure on a hyperbolic surface has exactly one spin lift.** -/
theorem existsUnique_isSpinLift {v₀ : PuncturedTangentBundle I S}
    (ξ : Surface.SpinStructureB I S v₀) (h : Teichmuller.IsUniformization Γ₀ p)
    (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) : ∃! Γ, IsSpinLift ξ p Γ := by
  obtain ⟨w, rfl⟩ := push_surjective hp h.2.1.surjective v₀
  exact ⟨_, isSpinLift_signGroup h, fun Γ' hΓ' => eq_signGroup hΓ'⟩

/-- **Every lift of the Fuchsian group is the spin lift of exactly one spin structure.** -/
theorem existsUnique_spinStructure {v₀ : PuncturedTangentBundle I S}
    (ξ₀ : Surface.SpinStructureB I S v₀) {Γ : Subgroup SL(2, ℝ)}
    (h : Teichmuller.IsUniformization Γ p) (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p)
    (hneg : -1 ∉ Γ) : ∃! ξ : Surface.SpinStructureB I S v₀, IsSpinLift ξ p Γ := by
  obtain ⟨w, rfl⟩ := push_surjective hp h.2.1.surjective v₀
  have hq : IsQuotientCoveringMap p Γ :=
    (Teichmuller.UniformizationSanity.isUniformization_iff_isQuotientCoveringMap Γ hneg p).1 h
  have hΓ := Teichmuller.UniformizationSanity.apply_smul Γ p h
  let δ : FundamentalGroup S (proj (push hp w)) →* Γ := hq.deckHom w.1.1
  have hδ : Function.Injective δ := hq.deckHom_injective w.1.1
  -- the closed path of the surface below a path that a matrix closes up
  have hloop (A : Γ) : ∃ (c : Path w.1.1 ((A : SL(2, ℝ)) • w.1.1))
      (ℓ : Path (proj (push hp w)) (proj (push hp w))), (∀ t, p (c t) = ℓ t) ∧
      δ (fromPath (Path.Homotopic.Quotient.mk ℓ)) = A⁻¹ := by
    let c : Path w.1.1 (A • w.1.1) := PathConnectedSpace.somePath _ _
    let ℓ : Path (p w.1.1) (p w.1.1) := (c.map hp.contMDiff.continuous).cast rfl (hΓ A A.2 _).symm
    exact ⟨c, ℓ, fun t => rfl, hq.deckHom_mk c ℓ fun t => rfl⟩
  refine ⟨ξ₀.twist ((signHom hp w ξ₀ hΓ).comp δ), isSpinLift_of_hasSign h fun A hA => ?_,
    fun ξ hξ => ?_⟩
  · obtain ⟨c, ℓ, hℓ, hA'⟩ := hloop ⟨A, hA⟩
    have h1 := (hasSign_signHom (hp := hp) (w := w) (ξ := ξ₀) hΓ ⟨A, hA⟩).twist
      ((signHom hp w ξ₀ hΓ).comp δ) c ℓ hℓ
    rwa [MonoidHom.comp_apply, hA', map_inv, mul_inv_cancel] at h1
  · obtain ⟨α, rfl⟩ := Surface.SpinStructureB.exists_twist_eq ξ₀ ξ
    congr 1
    refine MonoidHom.ext fun y => ?_
    obtain ⟨c, ℓ, hℓ, hA⟩ := hloop (δ y)⁻¹
    rw [inv_inv] at hA
    have h1 := (hasSign_signHom (hp := hp) (w := w) (ξ := ξ₀) hΓ _).twist α c ℓ hℓ
    have h2 := (eq_signGroup (hp := hp) (w := w) hξ).le (δ y)⁻¹.2
    have h3 := h1.unique h2.1 h2.2
    rw [hδ hA, map_inv, inv_mul_eq_one] at h3
    exact h3.symm

end Unique

variable {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) puncturedDisc}

/-- A spin lift on the punctured disc is generated by one of the two matrices over the
translation. -/
theorem eq_zpowers {ξ : Surface.SpinStructureB 𝓘(ℝ, ℂ) puncturedDisc v₀} {Γ : Subgroup SL(2, ℝ)}
    (h : IsSpinLift ξ cuspProj Γ) {C : SL(2, ℝ)}
    (hC : C = Teichmuller.trans 1 ∨ C = -Teichmuller.trans 1) (hCΓ : C ∈ Γ) :
    Γ = Subgroup.zpowers C := by
  refine le_antisymm (fun A hA => ?_) (Subgroup.zpowers_le.2 hCΓ)
  have hA' := Teichmuller.UniformizationSanity.apply_smul Γ _ h.isUniformization A hA
  -- the matrix is a power of the generator up to sign
  have key : ∃ n : ℤ, A = C ^ n ∨ A = -C ^ n := by
    have h1 (n : ℤ) : Teichmuller.trans 1 ^ n = C ^ n ∨ Teichmuller.trans 1 ^ n = -C ^ n := by
      rcases hC with rfl | rfl
      · exact Or.inl rfl
      · rcases Int.even_or_odd n with hn | hn
        · exact Or.inl (hn.neg_zpow _).symm
        · exact Or.inr (by rw [hn.neg_zpow, neg_neg])
    rcases Teichmuller.UniformizationSanity.mem_or_neg_mem _ _ isUniformization_cuspProj A hA' with
      ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, (h1 n).imp hn.symm.trans hn.symm.trans⟩
    · refine ⟨n, (h1 n).symm.imp (fun h2 => ?_) fun h2 => ?_⟩
      · exact neg_injective (hn.symm.trans h2)
      · exact neg_eq_iff_eq_neg.1 (hn.symm.trans h2)
  obtain ⟨n, rfl | rfl⟩ := key
  · exact zpow_mem (Subgroup.mem_zpowers C) n
  · refine absurd (mul_mem hA (inv_mem (zpow_mem hCΓ n))) ?_
    rw [neg_mul, mul_inv_cancel]
    exact h.neg_one_notMem

end Published5.SpinLiftModel
