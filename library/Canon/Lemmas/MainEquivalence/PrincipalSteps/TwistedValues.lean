import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.Lemmas.MainEquivalence.PrincipalSteps.AttractorCoefficients
import Canon.Lemmas.MainEquivalence.PrincipalSteps.JetValues
import Canon.Lemmas.MainEquivalence.PrincipalSteps.TestSubspaces
import Canon.MainEquivalence.DivisorTwist
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Sections of a twisted family near a point

Let a family of torsors under the centraliser of a cocharacter be twisted by the cocharacter along
the zeros of the coordinate. The values near these zeros of the sections of the bundles of the
twisted family are compared with the cohomology of the bundles of the family.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.cech_twist_eq_zero_iff`: sections of twists.
* `MainEquivalence.torsorHom_apply`: the action of the cocharacter on rows.
* `MainEquivalence.values_divisorTwist`: the values of the sections.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra PositiveGradedBialgebra LanglandsSpectral SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCurve)

/-- The powers of the two coordinates over the overlap. -/
theorem ClassicalLanglands.Picard.TwoChartCurve.includeRight_coordinatePowers {k R : Type u}
    [Field k] [CommRing R] [Algebra k R] (C : TwoChartCurve k) (a : ℤ) :
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] R ⊗[k] C.A)
      (C.coordinatePowers (LaurentPolynomial.T a)) = ↑(C.coord R ^ (-a)) := by
  let u : C.Aˣ := ⟨C.i₁ C.s, C.i₀ C.t, (mul_comm _ _).trans C.mul_eq_one, C.mul_eq_one⟩
  have h : Units.map (Algebra.TensorProduct.includeRight : C.A →ₐ[k] R ⊗[k] C.A).toMonoidHom u =
      (C.coord R)⁻¹ := Units.ext rfl
  rw [zpow_neg, ← inv_zpow, ← h, ← map_zpow]
  exact congrArg _ ((AddMonoidAlgebra.lift_single ..).trans (one_smul _ _))

namespace ClassicalLanglands.BunG.TwoChartTorsor

section Cohomology

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {T : TwoChartTorsor H C k} {m : ℤ} {b : ℕ}

/-- A bound for the first cohomology over the ground field. -/
theorem CohomologyLE.exists_addMonoidHom (h : T.CohomologyLE c m b) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (p : T.P.rows c →+ M),
      FiniteDimensional k M ∧ Module.finrank k M ≤ b ∧
        (∀ (r : k) y, p (algebraMap k (k ⊗[k] C.A) r • y) = r • p y) ∧
          ∀ y, p y = 0 → ∃ x, T.cech c m x = y := by
  have h1 := h ⊥
  rw [Module.rank_baseChange, Cardinal.lift_id] at h1
  let N := LinearMap.range (T.cechBase c m)
  refine ⟨T.P.rows c ⧸ N, inferInstance, inferInstance, N.mkQ.toAddMonoidHom, ?_,
    Module.finrank_le_of_rank_le h1, fun r y ↦ N.mkQ.map_smul r y, fun y hy ↦ ?_⟩
  · exact Module.rank_lt_aleph0_iff.1 (h1.trans_lt Cardinal.natCast_lt_aleph0)
  · obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero N).1 hy
    exact ⟨x, (T.cechBase_apply x).symm.trans hx⟩

end Cohomology

variable {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L] {C : TwoChartCurve k}

/-- Powers of the coordinates of the two charts on functions over the second chart. -/
theorem coord_zpow_smul {R : Type u} [CommRing R] [Algebra k R] (T : TwoChartTorsor L C R) (w : ℤ)
    (d : ℕ) (y : T.P₁.A) :
    (↑(C.coord R ^ w) : R ⊗[k] C.A) • T.ι₁.toAlgHom (((1 : R) ⊗ₜ[k] C.s) ^ d • y) =
      (↑(C.coord R ^ (w - d)) : R ⊗[k] C.A) • T.ι₁.toAlgHom y := by
  rw [zpow_sub, Units.val_mul, mul_smul]
  congr 1
  rw [Algebra.smul_def, map_mul, T.ι₁.map_algebraMap, Algebra.smul_def, map_pow, zpow_natCast,
    ← inv_pow, Units.val_pow_eq_pow_val, ← C.res₁_tmul_s]
  rfl

/-- Sections of a twist by powers of the coordinate. -/
theorem cech_twist_eq_zero_iff {n : ℕ} {c : Fin n → Fin n → L} {a : Fin n → ℤ} {R : Type u}
    [CommRing R] [Algebra k R] {T : TwoChartTorsor L C R}
    {θ : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] C.A)) T.P T.P}
    (hθ : ∀ (r : T.P.rows c) j, θ.toAlgHom (r.1 j) =
      (↑(C.coord R ^ (-a j)) : R ⊗[k] C.A) • r.1 j) {m : ℤ} {x : T.P₀.rows c × T.P₁.rows c} :
    (T.twist θ).cech c m x = 0 ↔ ∀ j, T.ι₀.toAlgHom (x.1.1 j) =
      (↑(C.coord R ^ (m - a j)) : R ⊗[k] C.A) • T.ι₁.toAlgHom (x.2.1 j) := by
  have h (j) : ((T.twist θ).cech c m x).1 j = T.ι₀.toAlgHom (x.1.1 j) -
      (↑(C.coord R ^ (m - a j)) : R ⊗[k] C.A) • T.ι₁.toAlgHom (x.2.1 j) := by
    rw [sub_eq_add_neg m, zpow_add, Units.val_mul, mul_smul]
    exact congrArg (fun z ↦ T.ι₀.toAlgHom (x.1.1 j) - (↑(C.coord R ^ m) : R ⊗[k] C.A) • z)
      (hθ (T.ι₁.mapRows x.2) j)
  refine ⟨fun h1 j ↦ ?_, fun h1 ↦ Subtype.ext (funext fun j ↦ ?_)⟩
  · exact sub_eq_zero.1 ((h j).symm.trans (congrFun (congrArg Subtype.val h1) j))
  · exact (h j).trans (sub_eq_zero.2 (h1 j))

section Twist

variable {n e : ℕ} {c : Fin n → Fin n → L} {a : Fin n → ℤ} {T : TwoChartTorsor L C k} {m : ℤ}
  {f : T.JetFrame e} {Γ : Submodule k (Fin n → C.Jets e)}
  (hΓ : ∀ v, v ∈ Γ ↔ ∃ (p : T.P₀.rows c) (q : T.P₁.rows c), (∀ j, T.ι₀.toAlgHom (p.1 j) =
    (↑(C.coord k ^ (m - a j)) : k ⊗[k] C.A) • T.ι₁.toAlgHom (q.1 j)) ∧
      ∀ j, f.eval (q.1 j) = 1 ⊗ₜ v j)
  (ha : ∀ i j, a i ≠ a j → c i j = 0)

include hΓ ha

/-- The parts of a section where the weights are equal. -/
theorem ite_mem_of_forall_mem_iff {v : Fin n → C.Jets e} (hv : v ∈ Γ) (α : ℤ) :
    (fun i ↦ if a i = α then v i else 0) ∈ Γ := by
  obtain ⟨p, q, hpq, hq⟩ := (hΓ v).1 hv
  have hb {B : Type u} [CommRing B] (i j) (hij : (if a i = α then (1 : B) else 0) ≠
      if a j = α then 1 else 0) : c i j = 0 := ha i j fun h ↦ hij (by rw [h])
  refine (hΓ _).2 ⟨⟨_, T.P₀.smul_mem_rows hb p.2⟩, ⟨_, T.P₁.smul_mem_rows hb q.2⟩, fun j ↦ ?_,
    fun j ↦ ?_⟩ <;> dsimp only <;> split_ifs
  · rw [one_smul, one_smul, hpq]
  · rw [zero_smul, zero_smul, map_zero, map_zero, smul_zero]
  · rw [one_smul, hq]
  · rw [zero_smul, map_zero, tmul_zero]

/-- Values of rows that are sections up to a smaller twist. -/
theorem mem_sup_multiples {A : ℤ} (hA : ∀ i, A + a i ≤ m) {q : T.P₁.rows c} {v : Fin n → C.Jets e}
    (hq : ∀ j, f.eval (q.1 j) = 1 ⊗ₜ v j) {x : T.P₀.rows c × T.P₁.rows c}
    (hx : ∀ j, (T.cech c A x).1 j =
      (↑(C.coord k ^ (m - a j)) : k ⊗[k] C.A) • T.ι₁.toAlgHom (q.1 j)) :
    v ∈ Γ ⊔ C.multiples e fun i ↦ (m - a i - A).toNat := by
  let d (i) := (m - a i - A).toNat
  have hd (i) : (d i : ℤ) = m - a i - A := Int.toNat_of_nonneg (by linarith [hA i])
  let r : T.P₁.rows c := ⟨fun j ↦ ((1 : k) ⊗ₜ[k] C.s) ^ d j • x.2.1 j,
    T.P₁.smul_mem_rows (fun i j hij ↦ ha i j fun h ↦ hij (by simp only [d, h])) x.2.2⟩
  let w : Fin n → C.Jets e := fun i ↦
    Ideal.Quotient.mk _ (C.s ^ d i) * TensorProduct.lid k _ (f.eval (x.2.1 i))
  have h : v + w ∈ Γ := by
    refine (hΓ _).2 ⟨x.1, q + r, fun j ↦ ?_, fun j ↦ ?_⟩
    · have h1 := T.coord_zpow_smul (m - a j) (d j) (x.2.1 j)
      rw [hd, sub_sub_cancel] at h1
      change _ = (↑(C.coord k ^ (m - a j)) : k ⊗[k] C.A) •
        T.ι₁.toAlgHom (q.1 j + ((1 : k) ⊗ₜ[k] C.s) ^ d j • x.2.1 j)
      rw [map_add, smul_add, h1, ← hx]
      exact (sub_add_cancel _ _).symm
    · have h1 : f.eval (x.2.1 j) = 1 ⊗ₜ TensorProduct.lid k _ (f.eval (x.2.1 j)) :=
        ((TensorProduct.lid k _).symm_apply_apply _).symm
      change f.eval (q.1 j + ((1 : k) ⊗ₜ[k] C.s) ^ d j • x.2.1 j) = _
      rw [map_add, hq, Algebra.smul_def, map_mul, f.eval_algebraMap, h1]
      simp [w, tmul_add]
  exact add_sub_cancel_right v w ▸ Submodule.sub_mem _ (Submodule.mem_sup_left h)
    (Submodule.mem_sup_right fun i ↦ dvd_mul_right _ _)

variable (hc : FDComod.IsComatrix (k := k) c)

include hc

/-- If the first cohomology of a smaller twist vanishes, then all tuples are sections up to
multiples. -/
theorem sup_multiples_eq_top {A : ℤ} (hA : ∀ i, A + a i ≤ m)
    (hT : Function.Surjective (T.cech c A)) :
    Γ ⊔ C.multiples e (fun i ↦ (m - a i - A).toNat) = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨q, hq⟩ := f.exists_row hc fun j ↦ 1 ⊗ₜ v j
  obtain ⟨x, hx⟩ := hT ⟨_, T.P.smul_mem_rows (b := fun j ↦ ↑(C.coord k ^ (m - a j)))
    (fun i j hij ↦ ha i j fun h ↦ hij (by simp only [h])) (T.ι₁.mapRows q).2⟩
  exact mem_sup_multiples hΓ ha hA hq fun j ↦ congrFun (congrArg Subtype.val hx) j

omit hΓ in
/-- If a smaller twist has no sections, then no section is a multiple. -/
theorem eq_zero_of_mem_multiples {B : ℤ} (hB : ∀ i, 0 ≤ m - a i + B ∧ m - a i + B ≤ e)
    (hT : T.sections c (-B) = ⊥) {p : T.P₀.rows c} {q : T.P₁.rows c}
    (hpq : ∀ j, T.ι₀.toAlgHom (p.1 j) =
      (↑(C.coord k ^ (m - a j)) : k ⊗[k] C.A) • T.ι₁.toAlgHom (q.1 j))
    {v : Fin n → C.Jets e} (hq : ∀ j, f.eval (q.1 j) = 1 ⊗ₜ v j)
    (hv : v ∈ C.multiples e fun i ↦ (m - a i + B).toNat) : (p, q) = 0 := by
  have hd (i) : ((m - a i + B).toNat : ℤ) = m - a i + B := Int.toNat_of_nonneg (hB i).1
  obtain ⟨r, hr⟩ := f.exists_row_of_dvd hc (d := fun i ↦ (m - a i + B).toNat)
    (fun i ↦ Int.toNat_le.2 (hB i).2) (fun i j hij ↦ ha i j fun h ↦ hij (by simp only [h]))
    (q := q) fun j ↦ hq j ▸ (hv j).elim fun x hx ↦ ⟨1 ⊗ₜ x, by simp [hx]⟩
  have h : (p, r) ∈ T.sections c (-B) := by
    refine Subtype.ext (funext fun j ↦ sub_eq_zero.2 ?_)
    have h1 := T.coord_zpow_smul (m - a j) (m - a j + B).toNat (r.1 j)
    rw [← hr, ← hpq, hd, sub_add_cancel_left] at h1
    exact h1
  rw [hT, Submodule.mem_bot, Prod.mk_eq_zero] at h
  refine Prod.ext h.1 (Subtype.ext (funext fun j ↦ ?_))
  rw [hr, h.2]
  exact smul_zero _

/-- The first cohomology of a smaller twist bounds the number of tuples modulo sections and
multiples. -/
theorem finrank_sup_multiples_le {A : ℤ} {b : ℕ} (hA : ∀ i, A + a i ≤ m)
    (hT : T.CohomologyLE c A b) :
    Module.finrank k (_ ⧸ Γ ⊔ C.multiples e fun i ↦ (m - a i - A).toNat) ≤ b := by
  obtain ⟨M, _, _, p, _, hb, hp, hp'⟩ := hT.exists_addMonoidHom
  let D (q : T.P₁.rows c) : T.P.rows c := ⟨_, T.P.smul_mem_rows
    (b := fun j ↦ ↑(C.coord k ^ (m - a j))) (fun i j hij ↦ ha i j fun h ↦ hij (by simp only [h]))
      (T.ι₁.mapRows q).2⟩
  let μ : T.P₁.rows c →ₗ[k] M :=
    { toFun q := p (D q)
      map_add' q q' := (congrArg p (Subtype.ext (funext fun j ↦
        (congrArg _ (map_add T.ι₁.toAlgHom (q.1 j) (q'.1 j))).trans (smul_add _ _ _)))).trans
          (map_add p (D q) (D q'))
      map_smul' r q := (congrArg p (Subtype.ext (funext fun j ↦ by
        change (↑(C.coord k ^ (m - a j)) : k ⊗[k] C.A) • T.ι₁.toAlgHom (r • q.1 j) =
          algebraMap k (k ⊗[k] C.A) r •
            (↑(C.coord k ^ (m - a j)) : k ⊗[k] C.A) • T.ι₁.toAlgHom (q.1 j)
        rw [map_smul, smul_comm]
        exact (algebraMap_smul (k ⊗[k] C.A) r (_ : T.P.A)).symm))).trans (hp r (D q)) }
  let v : T.P₁.rows c →ₗ[k] Fin n → C.Jets e :=
    { toFun q j := TensorProduct.lid k _ (f.eval (q.1 j))
      map_add' q q' := funext fun j ↦ by simp
      map_smul' r q := funext fun j ↦ by simp }
  let N := Γ ⊔ C.multiples e fun i ↦ (m - a i - A).toNat
  have h := MainEquivalence.finrank_range_le_of_ker_le (p := μ) (τ := N.mkQ ∘ₗ v) fun q hq ↦ by
    obtain ⟨x, hx⟩ := hp' (D q) hq
    exact (Submodule.Quotient.mk_eq_zero N).2 (mem_sup_multiples hΓ ha hA
      (fun j ↦ ((TensorProduct.lid k _).symm_apply_apply _).symm)
        fun j ↦ congrFun (congrArg Subtype.val hx) j)
  have hv : Function.Surjective v := fun w ↦ (f.exists_row hc fun j ↦ 1 ⊗ₜ w j).imp fun q hq ↦
    funext fun j ↦ (congrArg (TensorProduct.lid k _) (hq j)).trans
      ((TensorProduct.lid k _).apply_symm_apply _)
  have hN : Function.Surjective (N.mkQ ∘ₗ v) := N.mkQ_surjective.comp hv
  rw [LinearMap.range_eq_top.2 hN, finrank_top] at h
  exact h.trans ((Submodule.finrank_le _).trans hb)

end Twist

end ClassicalLanglands.BunG.TwoChartTorsor

open ClassicalLanglands.BunG

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}
  {χ : Fin n → X}

/-- The cocharacter acts on the rows by its values on the weights. -/
theorem torsorHom_apply
    (hχ : ∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) {ν : X →+ ℤ}
    {A : Type u} [CommRing A] [Algebra k A]
    (P : AffineTorsor k (H ⧸ fixedIdeal (innerAction φ) ν) A) (ψ : LaurentPolynomial k →ₐ[k] A)
    (r : P.rows fun i j ↦ Ideal.Quotient.mk (fixedIdeal (innerAction φ) ν) (c i j)) (j : Fin n) :
    ((isCentralPoint_torusPoint φ ν k).torsorHom P ψ).toAlgHom (r.1 j) =
      ψ (LaurentPolynomial.T (ν (χ j))) • r.1 j := by
  refine (congrFun (P.act_comp_row (AlgHom.id k P.A) _ r) j).trans ?_
  have h (i) : AddMonoidAlgebra.lift k (LaurentPolynomial k) X
      (SatakeTheory.Parabolic.cocharacterPoint ν k) (φ (c i j)) =
        if i = j then LaurentPolynomial.T (ν (χ j)) else 0 := by
    rw [hχ]
    split_ifs with hij
    · subst hij
      exact (AddMonoidAlgebra.lift_single ..).trans (one_smul _ _)
    · exact map_zero _
  refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) fun h ↦ (h (Finset.mem_univ j)).elim).trans ?_
  · have h1 := congrArg (fun z ↦ algebraMap A P.A (ψ z)) ((h i).trans (if_neg hij))
    rw [map_zero, map_zero] at h1
    exact (congrArg (r.1 i * ·) h1).trans (mul_zero _)
  · have h1 := congrArg (fun z ↦ algebraMap A P.A (ψ z)) ((h j).trans (if_pos rfl))
    rw [Algebra.smul_def]
    exact (congrArg (r.1 j * ·) h1).trans (mul_comm _ _)

/-- **Sections of a twisted family** near the zeros of the coordinate. -/
theorem values_divisorTwist (hc : FDComod.IsComatrix (k := k) c)
    (hχ : ∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) {ν : X →+ ℤ}
    (F : TwoChartTorsor (H ⧸ fixedIdeal (innerAction φ) ν) C k) {e : ℕ}
    (σ : F.divisorTwist.JetFrame e) (m : ℤ) :
    let c' := fun i j ↦ Ideal.Quotient.mk (fixedIdeal (innerAction φ) ν) (c i j)
    let Γ := LinearMap.range (σ.values c' m)
    (∀ v ∈ Γ, ∀ α, (fun i ↦ if ν (χ i) = α then v i else 0) ∈ Γ) ∧
      (∀ A : ℤ, (∀ i, A + ν (χ i) ≤ m) → Function.Surjective (F.cech c' A) →
        Γ ⊔ C.multiples e (fun i ↦ (m - ν (χ i) - A).toNat) = ⊤) ∧
      (∀ B : ℤ, (∀ i, 0 ≤ m - ν (χ i) + B ∧ m - ν (χ i) + B ≤ e) → F.sections c' (-B) = ⊥ →
        Function.Injective (σ.values c' m) ∧
          Disjoint Γ (C.multiples e fun i ↦ (m - ν (χ i) + B).toNat)) ∧
      ∀ (m₀ : ℤ) (b : ℕ), (∀ i, 0 ≤ m - ν (χ i) - m₀ ∧ m - ν (χ i) - m₀ ≤ e) →
        F.CohomologyLE c' m₀ b →
        Module.finrank k (_ ⧸ Γ ⊔ C.multiples e fun i ↦ (m - ν (χ i) - m₀).toNat) ≤ b := by
  intro c' Γ
  have hc' : FDComod.IsComatrix (k := k) c' :=
    hc.map (i := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction φ) ν))
  have ha (i j) (h : ν (χ i) ≠ ν (χ j)) : c' i j = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨χ i - χ j,
      (map_sub ν _ _).trans_ne (sub_ne_zero.2 h), comatrix_mem_grading hc hχ i j⟩)
  let f : F.JetFrame e := ⟨σ.eval, σ.eval_algebraMap⟩
  have h {x : F.P₀.rows c' × F.P₁.rows c'} := TwoChartTorsor.cech_twist_eq_zero_iff
    (θ := (isCentralPoint_torusPoint φ ν k).torsorHom F.P
      ((Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A).comp C.coordinatePowers))
    (a := fun j ↦ ν (χ j)) (x := x) (m := m) fun r j ↦ by
      rw [torsorHom_apply hχ, AlgHom.comp_apply, C.includeRight_coordinatePowers]
  have hf (q : F.P₁.rows c') (j) : f.eval (q.1 j) = 1 ⊗ₜ TensorProduct.lid k _ (f.eval (q.1 j)) :=
    ((TensorProduct.lid k _).symm_apply_apply _).symm
  have hΓ (v) : v ∈ Γ ↔ ∃ (p : F.P₀.rows c') (q : F.P₁.rows c'), (∀ j, F.ι₀.toAlgHom (p.1 j) =
      (↑(C.coord k ^ (m - ν (χ j))) : k ⊗[k] C.A) • F.ι₁.toAlgHom (q.1 j)) ∧
        ∀ j, f.eval (q.1 j) = 1 ⊗ₜ v j := by
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x.1, x.2, h.1 hx, hf x.2⟩
    · rintro ⟨p, q, hpq, hq⟩
      exact ⟨⟨(p, q), h.2 hpq⟩, funext fun j ↦ (congrArg (TensorProduct.lid k _) (hq j)).trans
        ((TensorProduct.lid k _).apply_symm_apply _)⟩
  refine ⟨fun v ↦ TwoChartTorsor.ite_mem_of_forall_mem_iff hΓ ha,
    fun A ↦ TwoChartTorsor.sup_multiples_eq_top hΓ ha hc', fun B hB hF ↦ ⟨?_, ?_⟩, fun m₀ b h ↦
      TwoChartTorsor.finrank_sup_multiples_le hΓ ha hc' fun i ↦ by linarith [(h i).1]⟩
  · refine (injective_iff_map_eq_zero _).2 fun ⟨x, hx⟩ hv ↦ Subtype.ext ?_
    exact TwoChartTorsor.eq_zero_of_mem_multiples ha hc' hB hF (h.1 hx) (hf x.2)
      (Eq.mpr (congrArg (· ∈ C.multiples e _) hv) (Submodule.zero_mem _))
  · refine Submodule.disjoint_def.2 fun v hv hv' ↦ ?_
    obtain ⟨p, q, hpq, hq⟩ := (hΓ v).1 hv
    have h1 := TwoChartTorsor.eq_zero_of_mem_multiples ha hc' hB hF hpq hq hv'
    ext j
    have h2 := hq j
    rw [(Prod.mk_eq_zero.1 h1).2] at h2
    exact (TensorProduct.lid k _).symm.injective
      (h2.symm.trans ((map_zero f.eval).trans (map_zero _).symm))

end MainEquivalence

end
