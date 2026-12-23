import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Sections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleCovers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionResolution

/-!
# Cohomology of charts from torsion elements

The torsion sheaves of a flasque complex have no higher cohomology on the charts of a quotient
stack. So the torsion elements of a resolution of the units compute the cohomology of the sheaf of
the torsion units on each chart.

## Main definitions

* `WebsterWilliamson.QuotientStack.torsionResolution`: the resolution by torsion sheaves.

## Main results

* `WebsterWilliamson.QuotientStack.hasRetractions_torsionSheaf`: natural retractions for étale
  covers.
* `WebsterWilliamson.QuotientStack.ext_freeYoneda_torsionSheaf_eq_zero`: the vanishing of the
  cohomology.
-/

universe w

open CategoryTheory TensorProduct Opposite StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson

open Abelian (Ext)

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

section Retraction

variable {p : Chart S F} {ι : Type} {q : ι → Chart S F} {f : ∀ i, q i ⟶ p}
  (hf : ∀ i, Chart.IsEtale (f i))

/-- The torsion presheaf has natural retractions for the base changes of an étale cover. -/
theorem nonempty_retraction_torsionPresheaf [Finite ι]
    (hcov : ∀ P, ∃ i, P ∈ Set.range (PrimeSpectrum.comap (f i).algHom.toRingHom))
    (Z : Set (SemiInvariant S)) (J : FlasqueComplex.{0, 0} k) (n : ℕ) {ℓ : ℕ} [Fact ℓ.Prime]
    (u : ℤ_[ℓ]ˣ) : Nonempty ((etaleCoverFunctor hf).Retraction (torsionPresheaf S F Z J n u)) := by
  let (i : ι) : Algebra p.ring (q i).ring := (f i).algHom.toRingHom.toAlgebra
  have (i : ι) : Algebra.Etale p.ring (q i).ring := (hf i).etale
  have (i : ι) : IsScalarTower k p.ring (q i).ring :=
    .of_algebraMap_eq fun c ↦ ((f i).algHom.commutes c).symm
  obtain ⟨ρ, h₁, h₂⟩ := J.exists_retraction_family n p.ring (fun i ↦ (q i).ring) hcov
  let (E : Over p) : Algebra p.ring (E.left.locusRing Z) :=
    ((Ideal.Quotient.mk (E.left.locusIdeal Z)).comp E.hom.algHom.toRingHom).toAlgebra
  have (E : Over p) : IsScalarTower k p.ring (E.left.locusRing Z) :=
    .of_algebraMap_eq fun c ↦ congr_arg (Ideal.Quotient.mk _) (E.hom.algHom.commutes c).symm
  let β (E : Over p) (i : ι) : (q i).ring →ₐ[k] E.left.locusRing Z ⊗[p.ring] (q i).ring :=
    (Algebra.TensorProduct.includeRight (R := p.ring)).restrictScalars k
  choose α hα hα' using fun (E : Over p) i => exists_locusRing_baseChange ((hf i).isBaseChange E)
    (Algebra.TensorProduct.includeLeft :
      E.left.locusRing Z →ₐ[k] E.left.locusRing Z ⊗[p.ring] (q i).ring) (β E i)
    (AlgHom.ext fun a ↦ Algebra.TensorProduct.tmul_one_eq_one_tmul a)
  let φ {E E' : Over p} (g : E ⟶ E') : E'.left.locusRing Z →ₐ[p.ring] E.left.locusRing Z :=
    { (Chart.locusAlgHom Z g.left).toRingHom with
      commutes' a := congr_arg (Ideal.Quotient.mk _) congr(($(Over.w g)).algHom a) }
  have hφ {E E' : Over p} (g : E ⟶ E') (i : ι) :
      (α E i).comp (Chart.locusAlgHom Z ((hf i).baseChangeMap g)) =
        ((Algebra.TensorProduct.map (φ g) (AlgHom.id p.ring (q i).ring)).restrictScalars k).comp
          (α E' i) := by
    have h (a : E'.left.ring) : α E i (Ideal.Quotient.mk _ (((hf i).baseChangeMap g).algHom
        (((hf i).projection E').algHom a))) = Ideal.Quotient.mk _ (g.left.algHom a) ⊗ₜ 1 := by
      have h1 := congr(($((hf i).baseChangeMap_projection g)).algHom a)
      have h2 := congr($(hα E i) (Ideal.Quotient.mk _ (g.left.algHom a)))
      exact (congrArg (fun t => α E i (Ideal.Quotient.mk _ t)) h1).trans h2
    have h' (b : (q i).ring) : α E i (Ideal.Quotient.mk _ (((hf i).baseChangeMap g).algHom
        (((hf i).toSource E').algHom b))) = 1 ⊗ₜ b := by
      have h1 := congr(($((hf i).baseChangeMap_toSource g)).algHom b)
      exact (congrArg (fun t => α E i (Ideal.Quotient.mk _ t)) h1).trans congr($(hα' E i) b)
    let a₀ : E'.left.ring →ₐ[k] E.left.locusRing Z ⊗[p.ring] (q i).ring :=
      (Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ k _)).comp g.left.algHom
    refine Ideal.Quotient.algHom_ext _ ((((hf i).isBaseChange E').2 _ a₀ (β E i) ?_).unique
      ⟨AlgHom.ext h, AlgHom.ext h'⟩ ⟨AlgHom.ext fun a => ?_, AlgHom.ext fun b => ?_⟩)
    · refine AlgHom.ext fun a ↦ Eq.trans ?_ (Algebra.TensorProduct.tmul_one_eq_one_tmul a)
      exact congrArg (fun t => Ideal.Quotient.mk _ t ⊗ₜ 1) congr(($(Over.w g)).algHom a)
    · refine (congrArg (Algebra.TensorProduct.map (φ g) (AlgHom.id p.ring (q i).ring))
        congr($(hα E' i) (Ideal.Quotient.mk _ a))).trans ?_
      exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg _ (map_one _))
    · refine (congrArg (Algebra.TensorProduct.map (φ g) (AlgHom.id p.ring (q i).ring))
        congr($(hα' E' i) b)).trans ?_
      exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg (· ⊗ₜ b) (map_one _))
  have hl (E : Over p) (i : ι) : ((hf i).baseChange E).level = E.left.level :=
    ((hf i).isEtale_projection E).level_eq
  let r (E : Over p) : (∀ i, PowerTorsion ℓ ((hf i).baseChange E).level
      (J.obj n (((hf i).baseChange E).locusRing Z))) →ₗ[ℤ_[ℓ]]
        PowerTorsion ℓ E.left.level (J.obj n (E.left.locusRing Z)) :=
    { toFun x := .mk (ρ _ fun i => J.map n (α E i) (x i).val) (by
        rw [← map_nsmul]
        refine (congr_arg (ρ _) (funext fun i ↦ ?_)).trans (map_zero (ρ _))
        change ℓ ^ E.left.level • J.map n (α E i) (x i).val = 0
        rw [← map_nsmul, ← hl E i, PowerTorsion.pow_smul_val, map_zero])
      map_add' x y := PowerTorsion.ext <| (congr_arg (ρ _) (funext fun i ↦ by
        rw [Pi.add_apply, map_add, map_add]; rfl)).trans (map_add (ρ _) _ _)
      map_smul' a x := PowerTorsion.ext <| by
        rw [RingHom.id_apply, PowerTorsion.val_smul, PowerTorsion.val_mk, PowerTorsion.val_mk,
          ← map_nsmul]
        refine congr_arg (ρ _) (funext fun i ↦ ?_)
        rw [Pi.smul_apply, PowerTorsion.val_smul, map_nsmul]
        exact congr_arg (fun m => a.appr m • J.map n (α E i) (x i).val) (hl E i) }
  exact ⟨{
    toLinearMap := r
    map {E E'} g x := PowerTorsion.ext <| by
      let x' (i : ι) : PowerTorsion ℓ ((hf i).baseChange E').level
        (J.obj n (((hf i).baseChange E').locusRing Z)) := x i
      refine Eq.trans ?_ (val_torsionRestriction Z J n u g.left (r E' x')).symm
      refine Eq.trans ?_
        (congr_arg (_ • ·) (h₂ _ _ (φ g) fun i => J.map n (α E' i) (x' i).val)).symm
      rw [← map_nsmul]
      refine congr_arg (ρ _) (funext fun i ↦ ?_)
      refine (congr_arg (J.map n (α E i)) (val_torsionRestriction Z J n u
        ((hf i).baseChangeMap g) (x' i))).trans ?_
      rw [map_nsmul, ← J.map_comp, hφ, (hf i).power_baseChangeMap, J.map_comp, hl E i]
      exact congr_arg (fun m ↦ (((u ^ g.left.power : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).appr E.left.level *
        ℓ ^ (m - E.left.level)) • J.map n _ (J.map n (α E' i) (x' i).val)) (hl E' i)
    restrict E x := PowerTorsion.ext <| by
      refine (congr_arg (ρ _) (funext fun i ↦ ?_)).trans
        (h₁ _ (PowerTorsion.val (m := E.left.level) x))
      refine (congr_arg (J.map n (α E i)) (val_torsionRestriction_of_isEtale Z J n u
        ((hf i).isEtale_projection E) x)).trans ?_
      rw [← J.map_comp, hα] }⟩

end Retraction

variable (Z : Set (SemiInvariant S)) {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)

section Flasque

variable (J : FlasqueComplex.{0, 0} k) (n : ℕ)

variable (S F) in
/-- The torsion sheaves have natural retractions for étale covers. -/
theorem hasRetractions_torsionSheaf :
    HasRetractions (etaleCovers S F) (torsionSheaf S F Z J n u).obj := by
  rintro p _ ⟨ι, _, q, f, hf, hcov, rfl⟩
  exact nonempty_retraction_torsionPresheaf hf hcov Z J n u

variable {Z u J n} in
/-- **The torsion sheaves have no higher cohomology** on the charts. -/
theorem ext_freeYoneda_torsionSheaf_eq_zero
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {p : Chart S F} {i : ℕ}
    (x : Ext (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))
      (torsionSheaf S F Z J n u) (i + 1)) : x = 0 :=
  ext_freeYoneda_eq_zero (enoughCovers_etaleCovers _) (hasRetractions_torsionSheaf S F Z u J n) x

end Flasque

variable [NeZero (ℓ : k)] (J : UnitsResolution.{0, 0} k)

variable (S F) in
/-- The resolution of the sheaf of torsion units by the torsion sheaves of a resolution of the
units. -/
def torsionResolution : RightResolution (torsionCycles S F Z u J.toFlasqueComplex 0) where
  X n := torsionSheaf S F Z J.toFlasqueComplex n u
  d n := torsionDifferential S F Z u J.toFlasqueComplex n
  ι := kernelSheafι _
  ι_d := kernelSheafι_comp _
  d_d n := torsionDifferential_comp Z u J.toFlasqueComplex n
  mono_ι := inferInstance
  exact_ι := exact_kernelSheafι _
  exact_d n := by
    let d := torsionDifferential S F Z u J.toFlasqueComplex
    have h : d n ≫ d (n + 1) = 0 := torsionDifferential_comp Z u J.toFlasqueComplex n
    let φ : ShortComplex.mk _ _ h ⟶ ShortComplex.mk _ _ (kernelSheafι_comp (d (n + 1))) :=
      { τ₁ := kernelSheafLift h, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
    have : Epi φ.τ₁ := (shortExact_torsionCycles S F Z u J n).epi_g
    have : IsIso φ.τ₂ := IsIso.id _
    have : Mono φ.τ₃ := instMonoId _
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (exact_kernelSheafι _)

end WebsterWilliamson.QuotientStack
