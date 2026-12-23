import Canon.Lemmas.MainEquivalence.GenusOne.FlatBundle
import Canon.Lemmas.MainEquivalence.Reduced.Evaluation
import Canon.Lemmas.MainEquivalence.Slice.ConnectionValues

/-!
# Forms with values in an associated bundle that are not exact

On a curve of genus at least two let a torsor have a connection, and let an associated bundle have
no horizontal sections over the field of functions.  Then some form with values in the bundle is not
the derivative of a section over the field of functions.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.smul_D_mem_regularForms`: the forms that
  the coordinates generate.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_rows_of_form`: forms as pairs of rows.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_rows_forall_ne`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct TrivSqZeroExt
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve (IsFunctionField)
open KaehlerDifferential (D)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open MainEquivalence PositiveGradedBialgebra

universe u

namespace CurveField

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] {L : Place k K → Submodule k V}

/-- A vector lies in a lattice if the linear functions that are regular on the lattice are regular
at the vector. -/
theorem IsLatticeFamily.mem_of_forall_dual (hL : IsLatticeFamily L) {x : Place k K} {v : V}
    (hv : ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → φ v ∈ x.ring) : v ∈ L x := by
  obtain ⟨b, hb⟩ := hL.exists_basis x
  rw [hb, mem_basisLattice]
  exact fun i ↦ hv (b.coord i) fun w hw ↦ mem_basisLattice.1 (hb ▸ hw) i

end CurveField

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k F : Type u} [Field k] {C : TwoChartCurve k} [Field F] [Algebra k F]
  {ψ : k ⊗[k] C.A →ₐ[k] F} {E : C.CoordinateFields} (hψ : IsFunctionField ψ) {d : Derivation k F F}
  (hd : ∀ a, d (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))

include hd

/-- The values of the derivation on the overlap. -/
theorem CoordinateFields.derivation_apply (s : k ⊗[k] C.A) :
    d (ψ s) = ψ (baseDerivation k E.D s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
  | tmul r a =>
    have h1 : r ⊗ₜ[k] a = r • (1 : k) ⊗ₜ[k] a := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, d.map_smul, Derivation.map_smul, map_smul, hd, baseDerivation_tmul]

/-- The derivation of the coordinate of the second chart. -/
theorem CoordinateFields.derivation_res₁ {y₁ : C.A₁} (hy₁ : E.D₁ y₁ = 1) :
    d (ψ (C.res₁ k (1 ⊗ₜ y₁))) = 1 := by
  refine (CoordinateFields.derivation_apply hd _).trans
    ((congrArg ψ ((E.baseDerivation_res₁ k _).trans (one_mul _))).trans ?_)
  rw [baseDerivation_tmul, hy₁]
  exact (congrArg ψ (map_one (C.res₁ k))).trans (map_one ψ)

/-- The derivation of the coordinate of the first chart. -/
theorem CoordinateFields.derivation_res₀ {y₀ : C.A₀} (hy₀ : E.D₀ y₀ = 1) :
    d (ψ (C.res₀ k (1 ⊗ₜ y₀))) = ψ (1 ⊗ₜ E.g) := by
  refine (CoordinateFields.derivation_apply hd _).trans
    ((congrArg ψ (E.baseDerivation_res₀ k _)).trans ?_)
  rw [baseDerivation_tmul, hy₀]
  exact congrArg ψ ((congrArg (_ * ·) (map_one (C.res₀ k))).trans (mul_one _))

include hψ

/-- The derivation of the field of functions is determined by its values on the overlap. -/
theorem IsFunctionField.derivation_eq {δ : Derivation k F F}
    (hδ : ∀ s, δ (ψ s) = ψ (baseDerivation k E.D s)) : d = δ := by
  refine Derivation.ext fun z ↦ ?_
  obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
  rw [Derivation.leibniz_div, Derivation.leibniz_div, CoordinateFields.derivation_apply hd,
    CoordinateFields.derivation_apply hd, hδ, hδ]

variable [CharZero k] [IsAlgClosed k] [IsCurveField k F] {y₀ : C.A₀} {y₁ : C.A₁}

/-- The forms that the coordinates of the charts generate. -/
theorem IsFunctionField.smul_D_mem_regularForms (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) {y : F}
    (hy : d y = 1) (x : Place k F) (f : F) :
    ((ψ (C.coord k))⁻¹ ∈ x.ring → (f • D k F y ∈ regularForms x ↔ f ∈ x.ring)) ∧
      (ψ (C.coord k) ∈ x.ring →
        ((f * ψ (1 ⊗ₜ E.g)) • D k F y ∈ regularForms x ↔ f ∈ x.ring)) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨δ, hδ, hδ'⟩ := hψ.exists_derivation E
  obtain rfl := hψ.derivation_eq hd hδ
  have hg : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A)).map ψ).ne_zero
  have hδ₁ := CoordinateFields.derivation_res₁ hd hy₁
  have hδ₀ := CoordinateFields.derivation_res₀ hd hy₀
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← derivation_smul_D hδ₁ y, hy, one_smul, smul_D_mem_regularForms_iff_of_derivation
      ((hδ' x).1 hx) ((hψ.mem_range_iff₁ _).1 ⟨_, rfl⟩ x hx) hδ₁]
  · rw [mul_smul, ← hδ₀, derivation_smul_D hy,
      smul_D_mem_regularForms_iff_of_derivation (δ := (ψ (1 ⊗ₜ E.g))⁻¹ • d) ((hδ' x).2 hx)
      ((hψ.mem_range_iff₀ _).1 ⟨_, rfl⟩ x hx)]
    exact (congrArg _ hδ₀).trans (inv_mul_cancel₀ hg)

end ClassicalLanglands.Picard.TwoChartCurve

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} [Field F]
  [Algebra k F] {ψ : k ⊗[k] C.A →ₐ[k] F} {E : C.CoordinateFields} [CharZero k] [IsAlgClosed k]
  [IsCurveField k F] {m : ℕ} {e : Fin m → Fin m → H} {T : TwoChartTorsor H C k}

/-- **A form with values in an associated bundle** is a pair of rows over the charts. -/
theorem exists_rows_of_form (hψ : IsFunctionField ψ) (he : FDComod.IsComatrix (k := k) e)
    {η : Ω[F⁄k]} (hη : η ≠ 0) (h₁ : ∀ x : Place k F, (ψ (C.coord k))⁻¹ ∈ x.ring → ∀ f,
      f • η ∈ regularForms x ↔ f ∈ x.ring)
    (h₀ : ∀ x : Place k F, ψ (C.coord k) ∈ x.ring → ∀ f,
      (f * ψ (1 ⊗ₜ E.g)) • η ∈ regularForms x ↔ f ∈ x.ring)
    {A : Dual F (T.Fibre ψ e) →ₗ[F] Ω[F⁄k]} (hA : ∀ x, ∀ φ : Dual F (T.Fibre ψ e),
      (∀ w ∈ T.lattice ψ e x, φ w ∈ x.ring) → A φ ∈ regularForms x) :
    ∃ v : T.P₀.rows e × T.P₁.rows e, T.scaledCech e E.g v = 0 ∧
      ∀ φ, A φ = φ (T.toFibre₁ ψ e v.2) • η := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have hL := T.isLatticeFamily_lattice hψ he
  have := T.finiteDimensional_fibre ψ he
  have hg : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A)).map ψ).ne_zero
  have hinj := smul_left_injective F hη
  choose s hs using fun φ ↦ exists_smul_eq_of_ne_zero hη (A φ)
  let s' : Dual F (Dual F (T.Fibre ψ e)) :=
    { toFun := s
      map_add' φ χ := hinj (by simp [add_smul, hs])
      map_smul' c φ := hinj (by simp [hs, mul_smul]) }
  obtain ⟨a, ha⟩ := (Module.evalEquiv F (T.Fibre ψ e)).surjective s'
  have ha' (φ : Dual F (T.Fibre ψ e)) : A φ = φ a • η := by
    rw [← hs]
    exact congrArg (· • η) (LinearMap.congr_fun ha φ).symm
  obtain ⟨v₁, hv₁⟩ := (T.mem_range_toFibre₁_iff hψ he a).2 fun x hx ↦
    hL.mem_of_forall_dual fun φ hφ ↦ (h₁ x hx _).1 (ha' φ ▸ hA x φ hφ)
  obtain ⟨v₀, hv₀⟩ := (T.mem_range_toFibre₀_iff hψ he ((ψ (1 ⊗ₜ E.g))⁻¹ • a)).2 fun x hx ↦
    hL.mem_of_forall_dual fun φ hφ ↦ (h₀ x hx _).1 (by
      rw [map_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hg, one_mul, ← ha']
      exact hA x φ hφ)
  refine ⟨(v₀, v₁), T.toFibre_injective hψ he ?_, fun φ ↦ by rw [hv₁, ha']⟩
  rw [scaledCech_apply, map_sub, toFibre_smul]
  change ψ (1 ⊗ₜ E.g) • T.toFibre₀ ψ e v₀ - T.toFibre₁ ψ e v₁ = T.toFibre ψ e 0
  rw [hv₀, hv₁, smul_inv_smul₀ hg, sub_self, map_zero]

omit [IsAlgClosed k] [IsCurveField k F] [CharZero k] in
/-- The rows over the overlap at a rational point are coordinates of the generic fibre. -/
theorem RationalPoint.exists_toFibre_equiv (p : T.RationalPoint ψ)
    (he : FDComod.IsComatrix (k := k) e) : ∃ Φ : T.Fibre ψ e ≃ₗ[F] Fin m → F,
      ∀ (v : T.P.rows e) j, Φ (T.toFibre ψ e v) j = p.eval ((v : Fin m → T.P) j) := by
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := (T.genericHom ψ).existsUnique_algHom p.eval (AlgHom.id k F)
    p.eval_algebraMap
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : T.Fibre ψ e ≃ₗ[F] Fin m → F,
      ∀ r : (T.generic ψ).rows e, Φ r = v ∘ (r : Fin m → (T.generic ψ).A) :=
    AffineTorsor.exists_rows_equiv (DFunLike.congr_fun hv') he
  refine ⟨Φ, fun r j ↦ (congrFun (hΦ _) j).trans ?_⟩
  rw [← hv]
  rfl

omit [IsCurveField k F] in
/-- The connection on an associated bundle in the coordinates of a rational point. -/
theorem RationalPoint.exists_connection_coord (hψ : IsFunctionField ψ) {d : Derivation k F F}
    (hd : ∀ a, d (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a)) (K : FamilyConnection E T) (p : T.RationalPoint ψ)
    {c : Points k H (DualNumber F)} (hc : IsConnectionAt T.P.isAlgebraCoaction K.conn d p.eval c)
    (he : FDComod.IsComatrix (k := k) e) :
    ∃ (N : T.Fibre ψ e →+ T.Fibre ψ e) (Φ : T.Fibre ψ e ≃ₗ[F] Fin m → F),
      (∀ (f : F) w, N (f • w) = d f • w + f • N w) ∧
      (∀ v j, Φ (N v) j = d (Φ v j) + ∑ i, Φ v i * (pointHom c (e i j)).snd) ∧
      (∀ (v : T.P.rows e) j, Φ (T.toFibre ψ e v) j = p.eval ((v : Fin m → T.P) j)) ∧
      ∀ x : Place k F,
        ((ψ (C.coord k))⁻¹ ∈ x.ring → ∀ w ∈ T.lattice ψ e x, N w ∈ T.lattice ψ e x) ∧
        (ψ (C.coord k) ∈ x.ring → ∀ w ∈ T.lattice ψ e x,
          (ψ (1 ⊗ₜ E.g))⁻¹ • N w ∈ T.lattice ψ e x) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨δ, hδ, hδ'⟩ := hψ.exists_derivation E
  obtain rfl := hψ.derivation_eq hd hδ
  obtain ⟨N, hN, -, hrow, hNL⟩ := K.exists_connection_rows hψ he hδ hδ'
  obtain ⟨Φ, hΦ⟩ := p.exists_toFibre_equiv he
  refine ⟨N, Φ, hN, fun v j ↦ ?_, hΦ, hNL⟩
  have key (u : Fin m → F) : ∀ j, Φ (N (Φ.symm u)) j =
      d (u j) + ∑ i, u i * (pointHom c (e i j)).snd := by
    have hu := T.P.span_range_comp_rows p.eval he ▸ Submodule.mem_top (x := u)
    induction hu using Submodule.span_induction with
    | zero => simp
    | add u u' _ _ hu hu' =>
      intro j
      simp only [map_add, Pi.add_apply, hu j, hu' j, add_mul, Finset.sum_add_distrib]
      ring
    | smul f u _ hu =>
      intro j
      simp only [map_smul, hN, map_add, Pi.add_apply, Pi.smul_apply, hu j, smul_eq_mul,
        Derivation.leibniz, LinearEquiv.apply_symm_apply, mul_add, Finset.mul_sum, mul_assoc]
      ring
    | mem u hu =>
      obtain ⟨r, rfl⟩ := hu
      intro j
      obtain ⟨r', hr', h⟩ := hrow r
      have h1 : Φ.symm (p.eval ∘ (r : Fin m → T.P)) = T.toFibre ψ e r :=
        (LinearEquiv.symm_apply_eq Φ).2 (funext fun j ↦ (hΦ r j).symm)
      rw [h1, h, hΦ, hr']
      exact hc.apply_row T.P.isTorsor
        ((RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 r.2) j
  simpa using key (Φ v) j

/-- **Forms that are not exact**, at a rational point. -/
theorem exists_rows_forall_ne (hψ : IsFunctionField ψ) {y₀ : C.A₀} {y₁ : C.A₁} (hy₀ : E.D₀ y₀ = 1)
    (hy₁ : E.D₁ y₁ = 1) {d : Derivation k F F} (hd : ∀ a, d (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
    (hg : 2 ≤ genus k F) {T : TwoChartTorsor H C k} (K : FamilyConnection E T)
    (p : T.RationalPoint ψ) {c : Points k H (DualNumber F)}
    (hc : IsConnectionAt T.P.isAlgebraCoaction K.conn d p.eval c) {m : ℕ} [NeZero m]
    {e : Fin m → Fin m → H} (he : FDComod.IsComatrix (k := k) e)
    (h0 : ∀ w : Fin m → F, (∀ j, d (w j) + ∑ i, w i * (pointHom c (e i j)).snd = 0) → w = 0) :
    ∃ v : T.P₀.rows e × T.P₁.rows e, T.scaledCech e E.g v = 0 ∧ ∀ w : Fin m → F,
      ∃ j, d (w j) + ∑ i, w i * (pointHom c (e i j)).snd ≠
        p.eval (T.ι₁.toAlgHom ((v.2 : Fin m → T.P₁) j)) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have hL := T.isLatticeFamily_lattice hψ he
  have := T.finiteDimensional_fibre ψ he
  obtain ⟨N, Φ, hN, hNΦ, hΦ, hNL⟩ := p.exists_connection_coord hψ hd K hc he
  have hg' : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A)).map ψ).ne_zero
  obtain ⟨y, hy⟩ : ∃ y, d y = 1 := ⟨_, TwoChartCurve.CoordinateFields.derivation_res₁ hd hy₁⟩
  have hη := hψ.smul_D_mem_regularForms hd hy₀ hy₁ hy
  have hη0 := D_ne_zero_of_derivation hy
  have : Nontrivial (T.Fibre ψ e) := Φ.toEquiv.nontrivial
  let N' : T.Fibre ψ e →ₗ[k] Dual F (T.Fibre ψ e) →ₗ[F] Ω[F⁄k] :=
    LinearMap.mk₂' k F (fun v φ ↦ φ (N v) • D k F y)
      (fun v w φ ↦ by rw [map_add, map_add, add_smul]) (fun r v φ ↦ by
        rw [← algebraMap_smul F r, hN, d.map_algebraMap, zero_smul, zero_add, map_smul, smul_assoc,
          algebraMap_smul])
      (fun v φ φ' ↦ add_smul _ _ _) fun a v φ ↦ smul_assoc a (φ (N v)) (D k F y)
  obtain ⟨A, hA, hA'⟩ := hL.exists_form_forall_ne (N := N') hg (fun f v φ ↦ by
      change φ (N (f • v)) • D k F y = φ v • D k F f + f • φ (N v) • D k F y
      rw [hN, map_add, map_smul, map_smul, add_smul, ← derivation_smul_D hy f, smul_assoc,
        smul_assoc, smul_comm])
    (fun x v hv φ hφ ↦ by
      change φ (N v) • D k F y ∈ regularForms x
      rcases x.ring.mem_or_inv_mem (ψ (C.coord k)) with hx | hx
      · have h1 := ((hη x _).2 hx).2 (hφ _ ((hNL x).2 hx v hv))
        rwa [map_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hg', one_mul] at h1
      · exact ((hη x _).1 hx).2 (hφ _ ((hNL x).1 hx v hv)))
    (fun v hv ↦ by
      have h1 : N v = 0 := (Module.forall_dual_apply_eq_zero_iff F _).1 fun φ ↦
        (smul_eq_zero.1 (LinearMap.congr_fun hv φ)).resolve_right hη0
      exact Φ.map_eq_zero_iff.1 (h0 _ fun j ↦ by rw [← hNΦ, h1, map_zero, Pi.zero_apply]))
  obtain ⟨v, hv, hv'⟩ := exists_rows_of_form hψ he hη0 (fun x hx f ↦ (hη x f).1 hx)
    (fun x hx f ↦ (hη x f).2 hx) hA
  refine ⟨v, hv, fun w ↦ ?_⟩
  by_contra! hcon
  refine hA' (Φ.symm w) (LinearMap.ext fun φ ↦ ?_)
  rw [hv']
  refine congrArg (φ · • D k F y) (Φ.injective (funext fun j ↦ ?_))
  rw [hNΦ, ← T.toFibre_mapRows₁, hΦ, LinearEquiv.apply_symm_apply]
  exact hcon j

end ClassicalLanglands.BunG.TwoChartTorsor
