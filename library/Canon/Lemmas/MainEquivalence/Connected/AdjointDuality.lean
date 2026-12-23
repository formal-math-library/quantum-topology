import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.MainEquivalence.Connected.AdjointKilling
import Canon.Lemmas.MainEquivalence.CurveBundle.CanonicalTwist
import Canon.Lemmas.MainEquivalence.Higgs.Derivations

/-!
# Serre duality for the adjoint bundle

The differentials with values in a bundle on a curve with two charts are computed by the Čech
complex scaled by the ratio of the coordinate fields.  For the adjoint bundle of a torsor under a
semisimple group, which is its own dual, the cokernel has the dimension of the space of sections.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_form`: the coordinate forms.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_coker_scaledCech_equiv_H1`
* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_coker_scaledCech`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField

open BunG.TwoChartTorsor (exists_eq_div_of_pow)

variable {k K F : Type u} [Field k] [CharZero k] [IsAlgClosed k] {C : TwoChartCurve k} [Field K]
  [Algebra k K] [IsAlgClosed K] [Field F] [Algebra K F] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)] {ψ : K ⊗[k] C.A →ₐ[K] F} [IsCurveField K F]

/-- **The coordinate forms.** The differential of the coordinate of the second chart generates the
regular forms there, and its multiple by the ratio of the fields those on the first chart. -/
theorem exists_form (hψ : IsFunctionField ψ) {E : C.CoordinateFields} {y₀ : C.A₀} {y₁ : C.A₁}
    (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) : ∃ η : Ω[F⁄K], η ≠ 0 ∧ ∀ (x : Place K F) (f : F),
      ((ψ (C.coord K))⁻¹ ∈ x.ring → (f • η ∈ regularForms x ↔ f ∈ x.ring)) ∧
      (ψ (C.coord K) ∈ x.ring →
        ((f * ψ (1 ⊗ₜ E.g)) • η ∈ regularForms x ↔ f ∈ x.ring)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨δ, hδ⟩ := ψ.exists_derivation_extend
    (ψ.toLinearMap ∘ₗ (E.D : C.A →ₗ[k] C.A).baseChange K)
    (fun s t ↦ (congrArg ψ ((baseDerivation K E.D).leibniz s t)).trans
      ((map_add ψ _ _).trans (congrArg₂ (· + ·) (map_mul ψ _ _) (map_mul ψ _ _))))
    fun s hs ↦ by
      have : s = 0 := hψ.injective (hs.trans (map_zero ψ).symm)
      rw [this, map_zero]
  have hg : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  have hδ₁ (b : K ⊗[k] C.A₁) : δ (ψ (C.res₁ K b)) = ψ (C.res₁ K (baseDerivation K E.D₁ b)) :=
    (hδ _).trans (congrArg ψ ((E.baseDerivation_res₁ K b).trans (one_mul _)))
  let δ₀ : Derivation K F F := (ψ (1 ⊗ₜ E.g))⁻¹ • δ
  have hδ₀ (b : K ⊗[k] C.A₀) : δ₀ (ψ (C.res₀ K b)) = ψ (C.res₀ K (baseDerivation K E.D₀ b)) :=
    (inv_mul_eq_iff_eq_mul₀ hg).2 ((hδ _).trans
      ((congrArg ψ (E.baseDerivation_res₀ K b)).trans (map_mul ψ _ _)))
  have h₀ : δ₀ (ψ (C.res₀ K (1 ⊗ₜ y₀))) = 1 := by
    rw [hδ₀, baseDerivation_tmul, hy₀]
    exact (congrArg ψ (map_one (C.res₀ K))).trans (map_one ψ)
  have h₁ : δ (ψ (C.res₁ K (1 ⊗ₜ y₁))) = 1 := by
    rw [hδ₁, baseDerivation_tmul, hy₁]
    exact (congrArg ψ (map_one (C.res₁ K))).trans (map_one ψ)
  refine ⟨_, D_ne_zero_of_derivation h₁, fun x f ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hO (b) : ψ (C.res₁ K b) ∈ x.ring := (hψ.mem_range_iff₁ _).1 ⟨b, rfl⟩ x hx
    refine smul_D_mem_regularForms_iff_of_derivation (δ := δ) (fun z hz ↦ ?_) (hO _) h₁ f
    refine x.ring.derivation_mem (φ := (ψ.comp (C.res₁ K)).toRingHom) (δ := δ.restrictScalars ℤ)
      (hψ.injective.comp (C.res₁_injective K)) (fun z ↦ ?_) hO (fun b ↦ (hδ₁ b).symm ▸ hO _) hz
    obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
    exact exists_eq_div_of_pow (C.res₁ K).toRingHom ψ.toRingHom (C.coord K)⁻¹
      ⟨_, C.res₁_tmul_s K⟩ (C.exists_pow_res₁ K) a b
  · have hO (b) : ψ (C.res₀ K b) ∈ x.ring := (hψ.mem_range_iff₀ _).1 ⟨b, rfl⟩ x hx
    have h₂ : δ (ψ (C.res₀ K (1 ⊗ₜ y₀))) = ψ (1 ⊗ₜ E.g) := ((inv_mul_eq_one₀ hg).1 h₀).symm
    rw [mul_smul, ← h₂, derivation_smul_D h₁]
    refine smul_D_mem_regularForms_iff_of_derivation (δ := δ₀) (fun z hz ↦ ?_) (hO _) h₀ f
    refine x.ring.derivation_mem (φ := (ψ.comp (C.res₀ K)).toRingHom) (δ := δ₀.restrictScalars ℤ)
      (hψ.injective.comp (C.res₀_injective K)) (fun z ↦ ?_) hO (fun b ↦ (hδ₀ b).symm ▸ hO _) hz
    obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
    exact exists_eq_div_of_pow (C.res₀ K).toRingHom ψ.toRingHom (C.coord K)
      ⟨_, C.res₀_tmul_t K⟩ (C.exists_pow_res₀ K) a b

end ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} [Field K]
  [Algebra k K] [Field F] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
  {ψ : K ⊗[k] C.A →ₐ[K] F} [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- **The cokernel of the scaled Čech map** is the first cohomology of a twist. -/
theorem exists_coker_scaledCech_equiv_H1 (T : TwoChartTorsor H C K) {n : ℕ}
    {c : Fin n → Fin n → H} (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) (g : C.Aˣ) : ∃ P : Place K F →₀ ℤ,
      (∀ x, ψ (C.coord K) ∈ x.ring → P x = -ord x (ψ (1 ⊗ₜ g))) ∧
      (∀ x, (ψ (C.coord K))⁻¹ ∈ x.ring → P x = 0) ∧
      Nonempty ((T.P.rows c ⧸ LinearMap.range (T.scaledCech c g)) ≃ₗ[K]
        H1 (twist (T.lattice ψ c) ((1 : ℤ) • P))) := by
  classical
  have := hψ.isCurveField
  let P : Place K F →₀ ℤ := Finsupp.ofSupportFinite
    (fun x ↦ if (ψ (C.coord K))⁻¹ ∈ x.ring then 0 else -ord x (ψ (1 ⊗ₜ g)))
    ((finite_setOf_ord_ne_zero (k := K) (ψ (1 ⊗ₜ g))).subset fun x hx h ↦ hx (by simp [h]))
  have hP (x) : P x = if (ψ (C.coord K))⁻¹ ∈ x.ring then 0 else -ord x (ψ (1 ⊗ₜ g)) := rfl
  have hP₁ (x) (hx : (ψ (C.coord K))⁻¹ ∈ x.ring) : P x = 0 := (hP x).trans (if_pos hx)
  have hP₀ (x) (hx : ψ (C.coord K) ∈ x.ring) : P x = -ord x (ψ (1 ⊗ₜ g)) := by
    by_cases hx' : (ψ (C.coord K))⁻¹ ∈ x.ring
    · have h : ψ (1 ⊗ₜ g) * ψ (1 ⊗ₜ ↑g⁻¹) = 1 := by
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, g.mul_inv, mul_one]
        exact map_one ψ
      have h₁ := (mem_ring_iff x (left_ne_zero_of_mul_eq_one h)).1
        ((hψ.mem_range_iff _).1 ⟨_, rfl⟩ x hx hx')
      have h₂ := (mem_ring_iff x (right_ne_zero_of_mul_eq_one h)).1
        ((hψ.mem_range_iff _).1 ⟨_, rfl⟩ x hx hx')
      have h₃ := ord_mul x (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h)
      rw [h, ord_one] at h₃
      rw [hP₁ x hx']
      omega
    · exact (hP x).trans (if_neg hx')
  refine ⟨P, hP₀, hP₁, ?_⟩
  have hL := T.isLatticeFamily_lattice hψ hc
  have hg : ψ (1 ⊗ₜ g) ≠ 0 := ((g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  let M := twist (T.lattice ψ c) ((1 : ℤ) • P)
  let t := ψ (C.coord K)
  let E₀ : Submodule K (T.Fibre ψ c) := ⨅ x ∈ {x : Place K F | t ∈ x.ring}, M x
  let E₁ : Submodule K (T.Fibre ψ c) := ⨅ x ∈ {x : Place K F | t⁻¹ ∈ x.ring}, M x
  let E : Submodule K (T.Fibre ψ c) := ⨅ x ∈ {x : Place K F | t ∈ x.ring ∧ t⁻¹ ∈ x.ring}, M x
  have hE₀ (e) : e ∈ E₀ ↔ ∃ w, ψ (1 ⊗ₜ g) • T.toFibre₀ ψ c w = e := by
    have h : (∃ w, ψ (1 ⊗ₜ g) • T.toFibre₀ ψ c w = e) ↔
        (ψ (1 ⊗ₜ g))⁻¹ • e ∈ Set.range (T.toFibre₀ ψ c) :=
      exists_congr fun w ↦ (eq_inv_smul_iff₀ hg).symm
    rw [h, T.mem_range_toFibre₀_iff hψ hc]
    simp only [E₀, Submodule.mem_iInf, Set.mem_ofPred_eq]
    exact forall₂_congr fun x hx ↦ by
      rw [mem_twist_iff_zpow_inv_smul_mem hL hg (hP₀ x hx), zpow_one]
  have hE₁ (e) : e ∈ E₁ ↔ e ∈ Set.range (T.toFibre₁ ψ c) := by
    rw [T.mem_range_toFibre₁_iff hψ hc]
    simp only [E₁, Submodule.mem_iInf, Set.mem_ofPred_eq]
    exact forall₂_congr fun x hx ↦ iff_of_eq (congrArg (e ∈ ·) (twist_smul_eq hL (hP₁ x hx) 1))
  have hE (e) : e ∈ E ↔ e ∈ Set.range (T.toFibre ψ c) := by
    rw [T.mem_range_toFibre_iff hψ hc]
    simp only [E, Submodule.mem_iInf, Set.mem_ofPred_eq, and_imp]
    exact forall₂_congr fun x _ ↦ forall_congr' fun hx ↦
      iff_of_eq (congrArg (e ∈ ·) (twist_smul_eq hL (hP₁ x hx) 1))
  obtain ⟨e⟩ := nonempty_quotient_equiv_H1 (hL.twist ((1 : ℤ) • P))
    hψ.transcendental (E := E) (E₀ := E₀) (E₁ := E₁) (by simp [E, M, t]) (by simp [E₀, M, t])
    (by simp [E₁, M, t])
  let τ : T.P.rows c →ₗ[K] E :=
    { toFun v := ⟨T.toFibre ψ c v, (hE _).2 ⟨v, rfl⟩⟩
      map_add' v w := Subtype.ext (map_add _ v w)
      map_smul' r v := Subtype.ext ((T.toFibre_smul ψ (algebraMap K _ r) v).trans
        ((congrArg (· • T.toFibre ψ c v) (ψ.commutes r)).trans (algebraMap_smul F r _))) }
  let τ' : T.P.rows c ≃ₗ[K] E := LinearEquiv.ofBijective τ
    ⟨fun v w h ↦ T.toFibre_injective hψ hc (congrArg Subtype.val h), fun v ↦ by
      obtain ⟨w, hw⟩ := (hE _).1 v.2
      exact ⟨w, Subtype.ext hw⟩⟩
  refine ⟨Submodule.Quotient.equiv _ _ τ' (Submodule.ext fun v ↦ ?_) ≪≫ₗ e⟩
  rw [Submodule.mem_comap, Submodule.mem_sup]
  have hτ (v₀ v₁) : T.toFibre ψ c (T.scaledCech c g (v₀, v₁)) =
      ψ (1 ⊗ₜ g) • T.toFibre₀ ψ c v₀ - T.toFibre₁ ψ c v₁ := by
    rw [scaledCech_apply, map_sub, toFibre_smul]
    rfl
  constructor
  · rintro ⟨_, ⟨⟨v₀, v₁⟩, rfl⟩, rfl⟩
    exact ⟨_, (hE₀ _).2 ⟨v₀, rfl⟩, _, neg_mem ((hE₁ _).2 ⟨v₁, rfl⟩),
      (sub_eq_add_neg _ _).symm.trans (hτ v₀ v₁).symm⟩
  · rintro ⟨_, h₀, _, h₁, h⟩
    obtain ⟨v₀, rfl⟩ := (hE₀ _).1 h₀
    obtain ⟨v₁, rfl⟩ := (hE₁ _).1 h₁
    refine ⟨_, ⟨(v₀, -v₁), rfl⟩, Subtype.ext ((hτ _ _).trans ?_)⟩
    rw [map_neg, sub_neg_eq_add]
    exact h

/-- **Serre duality for the adjoint bundle.** -/
theorem finrank_coker_scaledCech [CharZero k] [Algebra.FiniteType k H]
    [LieAlgebra.IsKilling k (PointDerivation k H)] {d : ℕ}
    {e : Basis (Fin d) k (adjointComodule k H)} {T : TwoChartTorsor H C K}
    (hψ : TwoChartCurve.IsFunctionField ψ)
    (hdet : (Matrix.of (FDComod.coeff (adjointComodule k H) e)).det = 1) {E : C.CoordinateFields}
    {y₀ : C.A₀} {y₁ : C.A₁} (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) :
    finrank K (T.P.rows (adjointCoeff e) ⧸ LinearMap.range (T.scaledCech (adjointCoeff e) E.g)) =
      finrank K (H0 (T.lattice ψ (adjointCoeff e))) := by
  classical
  have := hψ.isCurveField
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := isKilling_fibre (T := T) (ψ := ψ) (e := e)
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have hL := T.isLatticeFamily_lattice hψ hc
  have hg : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  obtain ⟨η, hη, h⟩ := hψ.exists_form hy₀ hy₁
  obtain ⟨P, hP₀, hP₁, ⟨ε⟩⟩ := T.exists_coker_scaledCech_equiv_H1 hψ hc E.g
  rw [ε.finrank_eq]
  refine (isSelfDual_lattice hψ hdet).finrank_H1
    (LieAlgebra.IsKilling.killingForm_nondegenerate F _) (hL.twist _) hη
    (u := fun x ↦ if (ψ (C.coord K))⁻¹ ∈ x.ring then 1 else ψ (1 ⊗ₜ E.g)) (fun x ↦ ?_)
    (fun x v ↦ ?_) fun x f ↦ ?_
  · split <;> [exact one_ne_zero; exact hg]
  · split
    · next hx =>
      rw [one_smul F v]
      exact iff_of_eq (congrArg (v ∈ ·) (twist_smul_eq hL (hP₁ x hx) 1))
    · next hx =>
      have hx' := (x.ring.mem_or_inv_mem (ψ (C.coord K))).resolve_right hx
      rw [mem_twist_iff_zpow_inv_smul_mem hL hg (hP₀ x hx'), zpow_one, inv_smul_smul₀ hg]
  · split
    · next hx => rw [mul_one, (h x f).1 hx]
    · next hx => exact (h x f).2 ((x.ring.mem_or_inv_mem _).resolve_right hx)

end ClassicalLanglands.BunG.TwoChartTorsor

end
