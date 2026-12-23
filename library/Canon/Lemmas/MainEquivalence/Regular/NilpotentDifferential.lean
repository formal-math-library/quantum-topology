import Canon.Lemmas.ClassicalLanglands.CurveField.DivisorClass
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpReduction
import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.Regular.DifferentialExpansion
import Canon.Lemmas.MainEquivalence.Separated.EquivariantTangent
import Canon.Lemmas.MainEquivalence.Torsors.FormExpansions
import Canon.Lemmas.MainEquivalence.Torsors.RationalPlaces

/-!
# Nilpotent covectors in rational frames

In a rational frame a covector of the stack of bundles is a linear form on the Lie algebra with
values in the rational differentials. If the covector is nilpotent at all points of the curve, this
form is nilpotent over the function field: the value of an invariant polynomial of degree `n > 0` is
an `n`-fold differential that vanishes at all points, so it is zero.

## Main results

* `HopfAlgebra.exists_translate`: translates of a linear form have the same invariants.
* `SatakeTheory.MainEquivalence.IsDifferential.order_lift_pos`: invariants vanish at a point where the
  covector is nilpotent.
* `SatakeTheory.MainEquivalence.IsDifferential.isNilpotentCoadjoint`: covectors that are nilpotent at
  all points are nilpotent over the function field.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra CurveField KaehlerDifferential
  Opposite TensorProduct
open DerivedGeometry.ClassicalPrestack
open scoped LaurentSeries PowerSeries

namespace HopfAlgebra

section

variable {k H A B : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B]

/-- Images of the values of polynomials. -/
theorem lift_eq_of_forall (j : A →ₐ[k] B) {L : PointDerivation k H →ₗ[k] A}
    {M : PointDerivation k H →ₗ[k] B} (h : ∀ v, j (L v) = M v)
    (f : SymmetricAlgebra k (PointDerivation k H)) :
    SymmetricAlgebra.lift M f = j (SymmetricAlgebra.lift L f) :=
  AlgHom.congr_fun (SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => by simp [h]) :
    SymmetricAlgebra.lift M = j.comp (SymmetricAlgebra.lift L)) f

/-- Linear forms with values in a subalgebra. -/
theorem exists_linearMap_of_injective {j : A →ₐ[k] B} (hj : Function.Injective j)
    {M : PointDerivation k H →ₗ[k] B} (h : ∀ v, ∃ a, j a = M v) :
    ∃ M' : PointDerivation k H →ₗ[k] A, ∀ v, j (M' v) = M v := by
  choose m hm using h
  exact ⟨⟨⟨m, fun v w => hj (by simp [hm])⟩, fun a v => hj (by simp [hm])⟩, hm⟩

/-- Values of homogeneous polynomials at multiples. -/
theorem lift_smul_of_mem {L M : PointDerivation k H →ₗ[k] B} {h : B} (hM : ∀ v, M v = h * L v)
    {n : ℕ} {f : SymmetricAlgebra k (PointDerivation k H)}
    (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n) :
    SymmetricAlgebra.lift M f = h ^ n * SymmetricAlgebra.lift L f := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i hx hy hx' hy' => rw [map_add, map_add, hx', hy', mul_add]
  | mem_mul m hm i x hx h' =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, map_mul, h', SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, hM,
      Nat.succ_eq_add_one]
    ring

end

/-- **Translates of a linear form** on the Lie algebra: they have the same invariants. -/
theorem exists_translate {k H B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing B] [Algebra k B]
    (L : PointDerivation k H →ₗ[k] B) (g : Points k H B) : ∃ M : PointDerivation k H →ₗ[k] B,
      (∀ f, (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) →
        SymmetricAlgebra.lift M f = SymmetricAlgebra.lift L f) ∧
      ∀ {N : Type u} [AddCommGroup N] (θ : tangentSpace k H B →+ N) (F : B →+ N),
        (∀ ξ b, θ (tangentAdjoint g (b • tangentBaseChange (Algebra.ofId k B) (toTangent ξ))) =
          F (b * L ξ)) → ∀ ξ b,
            θ (b • tangentBaseChange (Algebra.ofId k B) (toTangent ξ)) = F (b * M ξ) := by
  let γ : H →ₐ[k] B := (g⁻¹).val.ofConv
  let μ := TensorProduct.lift ((LinearMap.mul k B).compl₁₂ L γ.toLinearMap)
  refine ⟨μ ∘ₗ adjointCoact k H, fun f hf => ?_, fun θ F hF ξ b => ?_⟩
  · let Φ := Algebra.TensorProduct.lift (SymmetricAlgebra.lift L) γ fun _ _ => Commute.all _ _
    have hΦ : SymmetricAlgebra.lift (μ ∘ₗ adjointCoact k H) =
        Φ.comp (adjointPolynomialCoact k H) :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by
        change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ ξ) =
          Φ (adjointPolynomialCoact k H (SymmetricAlgebra.ι k _ ξ))
        rw [SymmetricAlgebra.lift_ι_apply, adjointPolynomialCoact, SymmetricAlgebra.lift_ι_apply]
        change μ (adjointCoact k H ξ) = Φ ((SymmetricAlgebra.ι k
          (PointDerivation k H)).rTensor H (adjointCoact k H ξ))
        induction adjointCoact k H ξ with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul η b => simp [Φ, μ])
    rw [hΦ, AlgHom.comp_apply, adjointPolynomialCoact_eq_tmul_one hf]
    simp [Φ]
  · have h (z : PointDerivation k H ⊗[k] H) : ∃ v : tangentSpace k H B,
        (∀ a, (v : H →ₗ[k] B) a = γ (evalTensor k H H z a)) ∧
          θ (tangentAdjoint g (b • v)) = F (b * μ z) := by
      induction z with
      | zero => exact ⟨0, fun a => by simp, by simp⟩
      | add x y hx hy =>
        obtain ⟨v, hv, hv'⟩ := hx
        obtain ⟨w, hw, hw'⟩ := hy
        exact ⟨v + w, fun a => by simp [hv, hw], by
          rw [smul_add, map_add, map_add, hv', hw', map_add μ, mul_add, map_add]⟩
      | tmul η c =>
        refine ⟨γ c • tangentBaseChange (Algebra.ofId k B) (toTangent η), fun a => ?_, ?_⟩
        · simp [Algebra.smul_def, mul_comm]
          rfl
        · rw [smul_smul, hF, mul_assoc]
          exact congrArg (fun z => F (b * z)) (mul_comm _ _)
    obtain ⟨v, hv, hv'⟩ := h (adjointCoact k H ξ)
    have hg : Points.ofAlgHom k H γ = g⁻¹ := Units.ext rfl
    have hv : v = tangentAdjoint g⁻¹ (tangentBaseChange (Algebra.ofId k B) (toTangent ξ)) :=
      Subtype.ext (LinearMap.ext fun a =>
        (hv a).trans (hg ▸ tangentAdjoint_toTangent (g⁻¹).val ξ a).symm)
    refine Eq.trans (congrArg θ ?_) hv'
    rw [hv, map_smul, ← tangentAdjoint_mul_apply, mul_inv_cancel, tangentAdjoint_one]
    rfl

end HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

/-- Bundles over the ground field have frames on discs. -/
theorem nonempty_discFrame (ht : IsUniformizerAt x t) :
    Nonempty (DiscFrame ht (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))) := by
  obtain ⟨s, hs⟩ := LanglandsTheory.exists_torsor_section (AlgEquiv.refl (R := k) (A₁ := k⟦X⟧))
    (T.pullback (discMapOver ht k))
  exact ⟨⟨s ≫ T.pullbackFst _, (Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
    (T.pullbackFst_proj _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hs).trans (Category.id_comp _))))⟩⟩

variable [IsSmoothProjectiveCurve X.hom] {ht : IsUniformizerAt x t}
  {s : RationalFrame X ⟨.of k k, T⟩}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
  {φ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] Ω[FunctionField X⁄k]}

/-- **Invariant polynomials vanish** at a point where a covector is nilpotent. -/
theorem IsDifferential.order_lift_pos (hφ : IsDifferential s ξ φ) (hξ : IsNilpotentAt ht ξ)
    {L : PointDerivation k H →ₗ[k] FunctionField X}
    (hL : ∀ v, L v • D k (FunctionField X) (FunctionField.ofGerm t) =
      φ (tangentBaseChange (Algebra.ofId k (FunctionField X)) (toTangent v))) {n : ℕ} (hn : 0 < n)
    {f : SymmetricAlgebra k (PointDerivation k H)}
    (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n)
    (hinv : ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f)
    (h0 : SymmetricAlgebra.lift L f ≠ 0) :
    0 < (FunctionField.expansion ht (SymmetricAlgebra.lift L f)).order := by
  obtain ⟨r⟩ := nonempty_discFrame (T := T) ht
  obtain ⟨g, hg, -⟩ := existsUnique_isLoop s r
  let ψ := FunctionField.expansion ht
  let θ : tangentSpace k H k⸨X⸩ →+ k := loopForm r ξ
  let c (v : PointDerivation k H) := tangentBaseChange (Algebra.ofId k k⸨X⸩) (toTangent v)
  have hc (v) : tangentBaseChange ψ (tangentBaseChange (Algebra.ofId k (FunctionField X))
      (toTangent v)) = c v := by
    rw [tangentBaseChange_comp, Subsingleton.elim (AlgHom.comp _ _) (Algebra.ofId k k⸨X⸩)]
  obtain ⟨M, hMf, hM⟩ := exists_translate (ψ.toLinearMap ∘ₗ L) g
  have h₁ : ∀ v a, θ (a • c v) = (a * M v).coeff (-1) :=
    hM θ (HahnSeries.coeff.addMonoidHom (-1)) fun v b =>
      (congrArg (fun z => θ (tangentAdjoint g (b • z))) (hc v)).symm.trans (hφ hg _ _ (hL v) b)
  -- the form in the frame on the disc is integral
  have hcoeff (a b : ℤ) (v) : (HahnSeries.single b 1 * M v).coeff (a + b) = (M v).coeff a := by
    rw [HahnSeries.coeff_single_mul_add, one_mul]
  have h₂ (v) : ∃ p, LaurentSeries.ofPowerSeriesAlgHom k k p = M v :=
    LaurentSeries.mem_degreeGE_zero_iff.1 fun m hm => by
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -1 - n := ⟨(-1 - m).toNat, by omega⟩
      rw [← hcoeff _ n, sub_add_cancel, ← h₁, ← HahnSeries.ofPowerSeries_X_pow,
        ← integral_smul_ofId]
      exact loopForm_integral r ξ _
  obtain ⟨M', hM'⟩ := exists_linearMap_of_injective HahnSeries.ofPowerSeries_injective h₂
  -- its value at the point is nilpotent
  have h₃ (v) : PowerSeries.constantCoeff (M' v) =
      loopForm r ξ (pole (tangentBaseChange (Algebra.ofId k k) (toTangent v))) := by
    have h := hcoeff 0 (-1) v
    rw [zero_add, ← h₁, ← hM'] at h
    have h' : (HahnSeries.ofPowerSeries ℤ k (M' v)).coeff 0 = PowerSeries.constantCoeff (M' v) := by
      simpa using HahnSeries.ofPowerSeries_apply_coeff (M' v) 0
    rw [← h', pole, integral, tangentBaseChange_comp, tangentBaseChange_comp]
    refine h.symm.trans ?_
    congr!
  let ε : k⟦X⟧ →ₐ[k] k := AlgHom.mk PowerSeries.constantCoeff fun a => by simp
  have hv : coadjointValue (1 ⊗ₜ (ε.toLinearMap ∘ₗ M')) = ε.toLinearMap ∘ₗ M' :=
    LinearMap.ext fun v => by simp [coadjointValue]
  have h₄ : ε (SymmetricAlgebra.lift M' f) = 0 := by
    have h := hξ (𝟙 _) ξ ξ.isMap_id r (1 ⊗ₜ (ε.toLinearMap ∘ₗ M')) (fun v => by rw [hv, ← h₃]; rfl)
      n hn f hf (adjointPolynomialCoact_eq_tmul_one hinv)
    rw [hv] at h
    exact (lift_eq_of_forall ε (fun _ => rfl) f).symm.trans h
  have h₅ : ψ (SymmetricAlgebra.lift L f) =
      HahnSeries.ofPowerSeries ℤ k (SymmetricAlgebra.lift M' f) :=
    (lift_eq_of_forall ψ (fun _ => rfl) f).symm.trans
      ((hMf f hinv).symm.trans (lift_eq_of_forall _ hM' f))
  change 0 < (ψ (SymmetricAlgebra.lift L f)).order
  by_contra h
  refine HahnSeries.coeff_order_eq_zero.not.2 ((map_ne_zero ψ).2 h0) ?_
  rw [h₅, PowerSeries.coeff_coe, ← h₅]
  split_ifs with h'
  · rfl
  · rw [le_antisymm (not_lt.1 h) (not_lt.1 h')]
    exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans h₄

/-- **Covectors that are nilpotent at all points** of the curve are nilpotent over the function
field. -/
theorem IsDifferential.isNilpotentCoadjoint (hφ : IsDifferential s ξ φ)
    (hnil : ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t), IsNilpotentAt ht ξ)
    {η : Ω[FunctionField X⁄k]} (hη : η ≠ 0)
    {σ : FunctionField X ⊗[k] Module.Dual k (PointDerivation k H)}
    (hσ : ∀ v, coadjointValue σ v • η =
      φ (tangentBaseChange (Algebra.ofId k (FunctionField X)) (toTangent v))) :
    IsNilpotentCoadjoint σ := by
  intro n hn f hf hinv
  by_contra h0
  let D : Place k (FunctionField X) →₀ ℤ :=
    principal (SymmetricAlgebra.lift (coadjointValue σ) f) + n • formDivisor η
  have key (y) : 0 < D y := by
    obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq y
    have := CurveBridge.isDomain_stalk X.hom (ratPointImage x)
    have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
    obtain ⟨t, ht⟩ := exists_isUniformizerAt x
    have hD := D_ne_zero_of_ord_eq_one _ (FunctionField.ord_ofGerm ht)
    obtain ⟨h, rfl⟩ := exists_smul_eq_of_ne_zero hD η
    have hh : h ≠ 0 := fun h' => hη (by rw [h', zero_smul])
    let L : PointDerivation k H →ₗ[k] FunctionField X := LinearMap.mulLeft k h ∘ₗ coadjointValue σ
    have hL := lift_smul_of_mem (L := coadjointValue σ) (M := L) (h := h) (fun _ => rfl) hf
    have h₁ := hφ.order_lift_pos (hnil x t ht) (L := L) (fun v => by
      rw [← hσ, smul_smul, mul_comm]; rfl) hn hf (adjointOnPolynomials_eq_self hinv)
      (hL ▸ mul_ne_zero (pow_ne_zero _ hh) h0)
    rw [FunctionField.order_expansion ht (hL ▸ mul_ne_zero (pow_ne_zero _ hh) h0), hL,
      ord_mul _ (pow_ne_zero _ hh) h0, ← zpow_natCast, ord_zpow] at h₁
    rwa [Finsupp.add_apply, principal_apply, Finsupp.smul_apply, formDivisor_apply,
      FunctionField.formOrder_smul_D ht hh, FunctionField.order_expansion ht hh, nsmul_eq_mul,
      add_comm]
  have := infinite_place (k := k) (K := FunctionField X)
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset D.support
  exact (key y).ne' (Finsupp.notMem_support_iff.1 hy)

end SatakeTheory.MainEquivalence

end
