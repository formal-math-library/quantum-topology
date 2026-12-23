import Canon.Lemmas.Soergel.Yified.ExtendAction
import Canon.Lemmas.Soergel.TwistedCoordinates
import Canon.Lemmas.Soergel.Yified.Lefschetz.ClassEquiv
import Canon.Lemmas.Soergel.Yified.Lefschetz.CrossingLift
import Canon.Lemmas.Soergel.Yified.Lefschetz.ExtendComponents
import Canon.Lemmas.Soergel.Yified.Lefschetz.SymmetricPower
import Canon.Lemmas.Soergel.Yified.StabilisationModel

/-!
# The Lefschetz property of a split strand

The homology of a twisted action with a strand added is the sum of copies of that of the action,
one for every product of a power of the new variable `x`, one of the new `y` and `1` or the new
exterior generator. Up to homotopy the second tautological operator acts on it as
`F + 2 x ∂/∂y`, so it has the Lefschetz property when `F` has it.

## Main results

* `Soergel.TwistedAction.IsLefschetz.extend`: the action with a strand added.
* `Soergel.isLefschetz_rouquierAction_nil`, `Soergel.isLefschetz_rouquierAction_add`: the same for
  braid words.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

section Extension

variable {k : Type} [CommRing k] {ι ι' : Type} {V W : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A map that carries the monomials of the pieces into pieces carries the pieces. -/
theorem map_mem_extensionPiece {P : ℤ → ℤ → Submodule k V} {Q : ℤ → ℤ → Submodule k W}
    {g : MvPolynomial ι k →ₗ[k] MvPolynomial ι' k} {f : V →ₗ[k] W} {p q : ℤ}
    (h : ∀ (m : ι →₀ ℕ) a b v, v ∈ P (a + 2 * m.degree) (b - 2 * m.degree) →
      g (MvPolynomial.monomial m 1) ⊗ₜ[k] f v ∈ extensionPiece Q (a + p) (b + q))
    {a b : ℤ} {t : MvPolynomial ι k ⊗[k] V} (ht : t ∈ extensionPiece P a b) :
    TensorProduct.map g f t ∈ extensionPiece Q (a + p) (b + q) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, v, hv, rfl⟩ := ht
    exact h m a b v hv
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The degree of an exponent is that away from `c₀` and the value at `c₀`. -/
theorem degree_subtypeDomain_add (c₀ : ι) (m : ι →₀ ℕ) :
    (m.subtypeDomain fun c => c ≠ c₀).degree + m c₀ = m.degree := by
  conv_rhs => rw [← mapDomain_val_add_single (c₀ := c₀) m]
  rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]

end Extension

namespace OperatorHomology

variable {R U V κ : Type*} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup V]
  [Module R V] [DecidableEq κ] {D : Module.End R U} {E : Module.End R V}

/-- When a module is the sum of components that the operators respect, so is the homology. -/
theorem mem_iSup_range_map {β : κ → U →ₗ[R] V} {α : κ → V →ₗ[R] U}
    (hβ : ∀ i, E ∘ₗ β i = β i ∘ₗ D) (hα : ∀ i, D ∘ₗ α i = α i ∘ₗ E)
    (hαβ : ∀ i j u, α i (β j u) = if i = j then u else 0)
    (hspan : ∀ t, t ∈ ⨆ i, LinearMap.range (β i)) (z : OperatorHomology E) :
    z ∈ ⨆ i, LinearMap.range (map (β i) (hβ i)) := by
  have key : ∀ t, ∃ s : Finset κ, ∀ s', s ⊆ s' → ∑ i ∈ s', β i (α i t) = t := fun t => by
    refine Submodule.iSup_induction _ (motive := fun t => ∃ s : Finset κ, ∀ s', s ⊆ s' →
      ∑ i ∈ s', β i (α i t) = t) (hspan t) ?_ ⟨∅, fun _ _ => by simp⟩ ?_
    · rintro j _ ⟨u, rfl⟩
      refine ⟨{j}, fun s' hs => (Finset.sum_eq_single j (fun i _ hi => ?_)
        fun hj => absurd (hs (Finset.mem_singleton_self j)) hj).trans ?_⟩
      · rw [hαβ, if_neg hi, map_zero]
      · rw [hαβ, if_pos rfl]
    · rintro x y ⟨s, hs⟩ ⟨s₂, hs₂⟩
      exact ⟨s ∪ s₂, fun s' h => by
        simp only [map_add, Finset.sum_add_distrib, hs s' (Finset.union_subset_left h),
          hs₂ s' (Finset.union_subset_right h)]⟩
  obtain ⟨⟨t, ht⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨s, hs⟩ := key t
  have hker : ∀ i, α i t ∈ LinearMap.ker D := fun i => by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hα, LinearMap.comp_apply,
      LinearMap.mem_ker.mp ht, map_zero]
  have hsum : (Submodule.Quotient.mk ⟨t, ht⟩ : OperatorHomology E) =
      ∑ i ∈ s, map (β i) (hβ i) (Submodule.Quotient.mk ⟨α i t, hker i⟩) := by
    simp only [map_mk]
    simp only [← Submodule.mkQ_apply, ← map_sum]
    refine congrArg _ (Subtype.ext ?_)
    simpa only [AddSubmonoidClass.coe_finsetSum] using (hs s subset_rfl).symm
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩

omit [DecidableEq κ] in
/-- Operators that a map intertwines up to a multiple of another map and a boundary. -/
theorem act_map_eq {P : Module.End R U} {Q : Module.End R V} (hP : Commute D P) (hQ : Commute E Q)
    {f g : U →ₗ[R] V} (hf : E ∘ₗ f = f ∘ₗ D) (hg : E ∘ₗ g = g ∘ₗ D) {c : R}
    (h : ∀ u, D u = 0 → ∃ w, Q (f u) = f (P u) + c • g u + E w) (z : OperatorHomology D) :
    act Q hQ (map f hf z) = map f hf (act P hP z) + c • map g hg z := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨w, hw⟩ := h u (LinearMap.mem_ker.mp hu)
  simp only [map_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
  exact (Submodule.Quotient.eq _).mpr ⟨w, eq_sub_of_add_eq' hw.symm⟩

end OperatorHomology

namespace TwistedAction

open BimoduleComplex

section Components

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  (T : TwistedAction M σ) {τ : Equiv.Perm (Fin (n + 1))}
  (hτ : ∀ i, τ i.castSucc = (σ i).castSucc) (hlast : τ (Fin.last n) = Fin.last n)

theorem hochschildXi_extend_last :
    (T.extend τ hτ hlast).hochschildXi Finset.univ (Fin.last n) = 0 := by
  rw [hochschildXi, ← map_zero (M.extend.hochschildEnd Finset.univ)]
  exact congrArg _ (Subtype.ext (T.extend_ξ_last τ hτ hlast))

theorem extend_d_comp_hhInclusion (e : Bool) (p : ℕ) :
    M.extend.hochschildDifferential Finset.univ ∘ₗ M.hhInclusion e p =
      M.hhInclusion e p ∘ₗ M.hochschildDifferential Finset.univ :=
  M.hochschildEnd_comp_hhInclusion (fun _ => Finsupp.mapRange_single (hf := map_zero _)) e

theorem d_comp_hhProj (e : Bool) (p : ℕ) :
    M.hochschildDifferential Finset.univ ∘ₗ M.hhProj e p =
      M.hhProj e p ∘ₗ M.extend.hochschildDifferential Finset.univ :=
  M.hochschildEnd_comp_hhProj (fun _ => rfl) e

theorem extend_hochschildXi_comp_hhInclusion (i : Fin n) (e : Bool) (p : ℕ) :
    (T.extend τ hτ hlast).hochschildXi Finset.univ i.castSucc ∘ₗ M.hhInclusion e p =
      M.hhInclusion e p ∘ₗ T.hochschildXi Finset.univ i :=
  M.hochschildEnd_comp_hhInclusion (fun _ =>
    (LinearMap.congr_fun (T.extend_ξ_castSucc τ hτ hlast i) _).trans
      (Finsupp.mapRange_single (hf := map_zero _))) e

theorem hochschildXi_comp_hhProj (i : Fin n) (e : Bool) (p : ℕ) :
    T.hochschildXi Finset.univ i ∘ₗ M.hhProj e p =
      M.hhProj e p ∘ₗ (T.extend τ hτ hlast).hochschildXi Finset.univ i.castSucc :=
  M.hochschildEnd_comp_hhProj (fun v =>
    congrArg (M.coeffExtend p) (LinearMap.congr_fun (T.extend_ξ_castSucc τ hτ hlast i) v)) e

theorem extend_hochschildU_comp_hhInclusion (e : Bool) (p : ℕ) :
    (T.extend τ hτ hlast).hochschildU Finset.univ 2 ∘ₗ M.hhInclusion e p =
      M.hhInclusion e p ∘ₗ T.hochschildU Finset.univ 2 :=
  M.hochschildEnd_comp_hhInclusion (fun _ => Finsupp.mapRange_single (hf := map_zero _)) e

theorem extend_hochschildX_castSucc_comp_hhInclusion (i : Fin n) (e : Bool) (p : ℕ) :
    hochschildX M.extend Finset.univ i.castSucc ∘ₗ M.hhInclusion e p =
      M.hhInclusion e p ∘ₗ hochschildX M Finset.univ i :=
  M.hochschildEnd_comp_hhInclusion (fun _ =>
    (LinearMap.congr_fun (M.extend_xl_castSucc i) _).trans
      (Finsupp.mapRange_single (hf := map_zero _))) e

theorem extend_hochschildX_last_comp_hhInclusion (e : Bool) (p : ℕ) :
    hochschildX M.extend Finset.univ (Fin.last n) ∘ₗ M.hhInclusion e p =
      M.hhInclusion e (p + 1) := by
  have h := M.hochschildEnd_comp_hhInclusion (f := 1)
    (g := ⟨M.extend.xl (Fin.last n), xl_mem_biCentralizer M.extend _⟩) (p := p) (p' := p + 1)
    (fun v => (LinearMap.congr_fun M.extend_xl_last _).trans (mulVar_single p v)) e
  rw [map_one] at h
  exact h

variable {ι : Type} {c₀ : ι} {lab : Fin (n + 1) → ι} {lab' : Fin n → {c // c ≠ c₀}}

/-- The differential on the components. -/
theorem extend_labelledD_comp_map (hl : ∀ i, (lab' i).1 = lab i.castSucc) (e : Bool) (p q : ℕ) :
    (T.extend τ hτ hlast).labelledD lab ∘ₗ
        TensorProduct.map (yInclusion k c₀ q) (M.hhInclusion e p) =
      TensorProduct.map (yInclusion k c₀ q) (M.hhInclusion e p) ∘ₗ T.labelledD lab' := by
  refine TensorProduct.ext' fun P v => ?_
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, extensionDifferential,
    LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, map_add, map_sum,
    scalarEnd_tmul, coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, Fin.sum_univ_castSucc,
    hochschildXi_extend_last, LinearMap.zero_apply, map_zero, add_zero]
  refine congrArg₂ (· + ·) (congrArg _ (LinearMap.congr_fun (extend_d_comp_hhInclusion e p) v))
    (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg₂ (· ⊗ₜ[k] ·) (by rw [yInclusion_X_mul, hl])
    (LinearMap.congr_fun (T.extend_hochschildXi_comp_hhInclusion hτ hlast i e p) v)

/-- The differential on the projections to the components. -/
theorem labelledD_comp_map (hl : ∀ i, (lab' i).1 = lab i.castSucc) (e : Bool) (p q : ℕ) :
    T.labelledD lab' ∘ₗ TensorProduct.map (yProj k c₀ q) (M.hhProj e p) =
      TensorProduct.map (yProj k c₀ q) (M.hhProj e p) ∘ₗ
        (T.extend τ hτ hlast).labelledD lab := by
  refine TensorProduct.ext' fun P v => ?_
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, extensionDifferential,
    LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, map_add, map_sum,
    scalarEnd_tmul, coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, Fin.sum_univ_castSucc,
    hochschildXi_extend_last, LinearMap.zero_apply, map_zero, add_zero]
  refine congrArg₂ (· + ·) (congrArg _ (LinearMap.congr_fun (d_comp_hhProj e p) v))
    (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg₂ (· ⊗ₜ[k] ·) (by rw [← hl i, yProj_X_mul])
    (LinearMap.congr_fun (T.hochschildXi_comp_hhProj hτ hlast i e p) v)

variable [Fintype ι] [DecidableEq ι]

/-- The second tautological operator on the components, when the form of the new label is twice
the new variable and a form `R`. -/
theorem extend_labelledClass_map {G : ι → Fin (n + 1) → k} {A : Fin (n + 1) → Fin (n + 1) → k}
    (hG : ∀ c, c ≠ c₀ → G c (Fin.last n) = 0)
    {R : Module.End k (M.extend.HochschildTotal Finset.univ)}
    (hR : Fintype.linearCombination k (hochschildX M.extend Finset.univ) (G c₀) =
      hochschildX M.extend Finset.univ (Fin.last n) +
        hochschildX M.extend Finset.univ (Fin.last n) + R)
    (e : Bool) (p q : ℕ) (t : MvPolynomial {c // c ≠ c₀} k ⊗[k] M.HochschildTotal Finset.univ) :
    (T.extend τ hτ hlast).labelledClass G A
        (TensorProduct.map (yInclusion k c₀ q) (M.hhInclusion e p) t) =
      TensorProduct.map (yInclusion k c₀ q) (M.hhInclusion e p)
          (T.labelledClass (fun c i => G c.1 i.castSucc) (fun a b => A a.castSucc b.castSucc) t) +
        (2 * (q : k)) • TensorProduct.map (yInclusion k c₀ (q - 1)) (M.hhInclusion e (p + 1)) t +
        coeffDeriv (M.extend.HochschildTotal Finset.univ) c₀ (scalarEnd ι R
          (TensorProduct.map (yInclusion k c₀ q) (M.hhInclusion e p) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]; abel
  | tmul P v =>
    have hx := fun i => LinearMap.congr_fun
      (extend_hochschildX_castSucc_comp_hhInclusion (M := M) i e p) v
    have hx₁ := LinearMap.congr_fun (extend_hochschildX_last_comp_hhInclusion (M := M) e p) v
    have hξ := fun i w => LinearMap.congr_fun
      (T.extend_hochschildXi_comp_hhInclusion hτ hlast i e p) w
    have hu := LinearMap.congr_fun (T.extend_hochschildU_comp_hhInclusion hτ hlast e p) v
    simp only [LinearMap.comp_apply] at hx hx₁ hξ hu
    have hquad : quadraticPart ((T.extend τ hτ hlast).hochschildXi Finset.univ) A
        (M.hhInclusion e p v) = M.hhInclusion e p (quadraticPart (T.hochschildXi Finset.univ)
          (fun a b => A a.castSucc b.castSucc) v) := by
      simp [quadraticPart, Fin.sum_univ_castSucc, hochschildXi_extend_last, hξ]
    have hL : ∀ c : {c // c ≠ c₀}, Fintype.linearCombination k
        (hochschildX M.extend Finset.univ) (G c.1) (M.hhInclusion e p v) = M.hhInclusion e p
          (Fintype.linearCombination k (hochschildX M Finset.univ)
            (fun i => G c.1 i.castSucc) v) := fun c => by
      simp [Fintype.linearCombination_apply, Fin.sum_univ_castSucc, hG c.1 c.2, hx]
    simp only [classOperator, extensionClass, id_eq, TensorProduct.map_tmul,
      LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, scalarEnd_tmul, coeffDeriv,
      coeffEnd_tmul, Derivation.coeFn_coe, map_add, map_sum, Fintype.sum_eq_add_sum_subtype_ne _ c₀,
      hR, pderiv_yInclusion_self, pderiv_yInclusion_val, hx₁, hu, hquad, hL,
      ← smul_tmul']
    module

omit [Fintype ι] in
/-- The form of a new label gives a homotopy for the part of it in the old variables. -/
theorem coeffDeriv_mul_scalarEnd_eq_homotopy (hc : lab (Fin.last n) = c₀)
    (hne : ∀ i : Fin n, lab i.castSucc ≠ c₀) (w : Fin (n + 1) → k) :
    coeffDeriv (M.extend.HochschildTotal Finset.univ) c₀ * scalarEnd ι (∑ a, w a •
        (hochschildX M.extend Finset.univ a - hochschildX M.extend Finset.univ (τ a))) =
      (T.extend τ hτ hlast).labelledD lab * (coeffDeriv (M.extend.HochschildTotal Finset.univ) c₀ *
          scalarEnd ι (∑ a, w a • (T.extend τ hτ hlast).hochschildXi Finset.univ a)) +
        coeffDeriv (M.extend.HochschildTotal Finset.univ) c₀ *
            scalarEnd ι (∑ a, w a • (T.extend τ hτ hlast).hochschildXi Finset.univ a) *
          (T.extend τ hτ hlast).labelledD lab := by
  have hT := (T.extend τ hτ hlast).isTwistedAction_hochschild Finset.univ (r := Fin.last n)
    (Finset.erase_subset _ _)
  have hD : coeffDeriv (M.extend.HochschildTotal Finset.univ) c₀ *
      (T.extend τ hτ hlast).labelledD lab =
      (T.extend τ hτ hlast).labelledD lab *
        coeffDeriv (M.extend.HochschildTotal Finset.univ) c₀ := by
    rw [coeffDeriv_mul_extensionDifferential, Fintype.sum_eq_single (Fin.last n) fun i hi => ?_]
    · rw [if_pos hc, hochschildXi_extend_last, map_zero, add_zero]
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      rw [if_neg (hne i)]
  rw [extensionDifferential_add_anticomm lab (h := ∑ a, w a •
    (T.extend τ hτ hlast).hochschildXi Finset.univ a) ?_ fun i => ?_, mul_add, ← mul_assoc, hD,
    mul_assoc, mul_assoc]
  · simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_add_distrib, ← smul_add, hT.d_ξ]
  · simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_add_distrib, ← smul_add, hT.ξ_ξ i, neg_add_cancel, smul_zero,
      Finset.sum_const_zero]

end Components

section Sum

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {ι : Type} {c₀ : ι}

theorem map_proj_map_inclusion [DecidableEq ι] (i i' : Bool × ℕ × ℕ)
    (t : MvPolynomial {c // c ≠ c₀} k ⊗[k] M.HochschildTotal Finset.univ) :
    TensorProduct.map (yProj k c₀ i.2.2) (M.hhProj i.1 i.2.1)
      (TensorProduct.map (yInclusion k c₀ i'.2.2) (M.hhInclusion i'.1 i'.2.1) t) =
        if i = i' then t else 0 := by
  obtain ⟨e, p, q⟩ := i
  obtain ⟨e', p', q'⟩ := i'
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; split_ifs <;> simp
  | tmul P v =>
    simp only [TensorProduct.map_tmul, yProj_yInclusion, hhProj_hhInclusion, Prod.mk.injEq]
    split_ifs <;> simp_all

theorem mem_iSup_range_map_inclusion [DecidableEq ι]
    (t : MvPolynomial ι k ⊗[k] M.extend.HochschildTotal Finset.univ) :
    t ∈ ⨆ i : Bool × ℕ × ℕ,
      LinearMap.range (TensorProduct.map (yInclusion k c₀ i.2.2) (M.hhInclusion i.1 i.2.1)) := by
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul P v =>
    induction P using MvPolynomial.induction_on' with
    | add P Q hP hQ => rw [TensorProduct.add_tmul]; exact add_mem hP hQ
    | monomial m r =>
      rw [show MvPolynomial.monomial m r = r • MvPolynomial.monomial m (1 : k) by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], ← smul_tmul']
      refine Submodule.smul_mem _ r ?_
      obtain ⟨s, hs⟩ := M.exists_sum_hhInclusion_hhProj v
      rw [monomial_eq_yInclusion (c₀ := c₀) m, hs, TensorProduct.tmul_sum]
      refine sum_mem fun p _ => ?_
      rw [TensorProduct.tmul_sum]
      exact sum_mem fun e _ => Submodule.mem_iSup_of_mem (e, p, m c₀)
        ⟨_ ⊗ₜ[k] M.hhProj e p v, TensorProduct.map_tmul _ _ _ _⟩

theorem map_inclusion_mem_extensionPiece (e : Bool) (p q : ℕ) {a j b : ℤ}
    {t : MvPolynomial {c // c ≠ c₀} k ⊗[k] M.HochschildTotal Finset.univ}
    (ht : t ∈ extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b) :
    TensorProduct.map (yInclusion k c₀ q) (M.hhInclusion e p) t ∈
      extensionPiece (fun a b => M.extend.hochschildPiece Finset.univ a (j + componentDegree e) b)
        (a + 2 * p - 2 * q - 2 * componentDegree e) (b + 2 * q) := by
  rw [show a + 2 * (p : ℤ) - 2 * q - 2 * componentDegree e =
    a + (2 * p - 2 * q - 2 * componentDegree e) by ring]
  refine map_mem_extensionPiece (fun m a b v hv => ?_) ht
  rw [yInclusion_monomial]
  refine monomial_tmul_mem_extensionPiece _ ?_
  rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
  have := M.hhInclusion_mem_hochschildPiece e p hv
  convert this using 2 <;> push_cast <;> ring

theorem map_proj_mem_extensionPiece [DecidableEq ι] (e : Bool) (p q : ℕ) {a j b : ℤ}
    {t : MvPolynomial ι k ⊗[k] M.extend.HochschildTotal Finset.univ}
    (ht : t ∈ extensionPiece (fun a b => M.extend.hochschildPiece Finset.univ a j b) a b) :
    TensorProduct.map (yProj k c₀ q) (M.hhProj e p) t ∈
      extensionPiece (fun a b => M.hochschildPiece Finset.univ a (j - componentDegree e) b)
        (a - 2 * p + 2 * q + 2 * componentDegree e) (b - 2 * q) := by
  rw [show a - 2 * (p : ℤ) + 2 * q + 2 * componentDegree e =
    a + (-2 * p + 2 * q + 2 * componentDegree e) by ring, sub_eq_add_neg b]
  refine map_mem_extensionPiece (fun m a b v hv => ?_) ht
  rw [yProj_monomial]
  split_ifs with hm
  · refine monomial_tmul_mem_extensionPiece _ ?_
    rw [← degree_subtypeDomain_add c₀ m, hm] at hv
    have := M.hhProj_mem_hochschildPiece e p hv
    convert this using 2 <;> push_cast <;> ring
  · rw [TensorProduct.zero_tmul]
    exact zero_mem _

end Sum

section Cycles

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {τ : Equiv.Perm (Fin (n + 1))}

theorem sameCycle_castSucc_iff (hτ : ∀ i, τ i.castSucc = (σ i).castSucc) (i j : Fin n) :
    τ.SameCycle i.castSucc j.castSucc ↔ σ.SameCycle i j := by
  have hpow : ∀ (m : ℕ) (i : Fin n), (τ ^ m) i.castSucc = ((σ ^ m) i).castSucc := fun m => by
    induction m with
    | zero => exact fun i => rfl
    | succ m ih =>
      intro i
      rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, hτ, ih, Equiv.Perm.mul_apply]
  constructor <;> intro hc <;> obtain ⟨m, hm⟩ := hc.exists_nat_pow_eq
  · rw [hpow, Fin.castSucc_inj] at hm
    exact ⟨m, by rwa [zpow_natCast]⟩
  · exact ⟨m, by rw [zpow_natCast, hpow, hm]⟩

end Cycles

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {M : BimoduleComplex k n}
  {σ : Equiv.Perm (Fin n)}

/-- A twisted action with the Lefschetz property has it with a strand added. -/
theorem IsLefschetz.extend {T : TwistedAction M σ} (h : T.IsLefschetz)
    (τ : Equiv.Perm (Fin (n + 1))) (hτ : ∀ i, τ i.castSucc = (σ i).castSucc)
    (hlast : τ (Fin.last n) = Fin.last n) : (T.extend τ hτ hlast).IsLefschetz := by
  classical
  intro ι _ lab hsur hlab G A hA
  set c₀ := lab (Fin.last n) with hc₀
  have hne : ∀ i : Fin n, lab i.castSucc ≠ c₀ := fun i he =>
    Fin.castSucc_ne_last i (((hlab _ _).mp he).eq_of_right hlast)
  let lab' : Fin n → {c // c ≠ c₀} := fun i => ⟨lab i.castSucc, hne i⟩
  have hl : ∀ i, (lab' i).1 = lab i.castSucc := fun _ => rfl
  have hsur' : Function.Surjective lab' := fun c => by
    obtain ⟨i, hi⟩ := hsur c.1
    induction i using Fin.lastCases with
    | last => exact absurd hi.symm c.2
    | cast i => exact ⟨i, Subtype.ext hi⟩
  have hlab' : ∀ i j, lab' i = lab' j ↔ σ.SameCycle i j := fun i j =>
    Subtype.ext_iff.trans ((hlab _ _).trans (sameCycle_castSucc_iff hτ i j))
  have hG : ∀ c, c ≠ c₀ → G c (Fin.last n) = 0 := fun c hc => by
    obtain ⟨i, hi⟩ := hsur' ⟨c, hc⟩
    have hi' : lab i.castSucc = c := congrArg Subtype.val hi
    rw [← hi', ← hA i.castSucc]
    simp [Fin.sum_univ_castSucc, stepForm, hτ, hlast, Fin.castSucc_ne_last]
  have hA' : IsClassDatum σ lab' (fun c i => G c.1 i.castSucc)
      (fun a b => A a.castSucc b.castSucc) := fun j => funext fun i => by
    change _ = G (lab j.castSucc) i.castSucc
    rw [← hA j.castSucc]
    simp [Fin.sum_univ_castSucc, stepForm, hτ, hlast, Pi.single_apply, Fin.castSucc_inj]
  have hcard : (Fintype.card ι : ℤ) - (n + 1 : ℕ) = (Fintype.card {c // c ≠ c₀} : ℤ) - n := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨c₀⟩
    omega
  have hR : Fintype.linearCombination k (hochschildX M.extend Finset.univ) (G c₀) =
      hochschildX M.extend Finset.univ (Fin.last n) +
        hochschildX M.extend Finset.univ (Fin.last n) +
        ∑ a, (A a (Fin.last n) - A (Fin.last n) a) •
          (hochschildX M.extend Finset.univ a - hochschildX M.extend Finset.univ (τ a)) := by
    rw [hc₀, ← hA (Fin.last n)]
    simp only [map_add, map_sum, map_smul, linearCombination_stepForm,
      Fintype.linearCombination_apply_single, one_smul, hlast]
  rw [hcard]
  have hF : ∀ a j b z, z ∈ T.labelledPiece lab' a j b →
      T.labelledClassAct hA' z ∈ T.labelledPiece lab' (a + 4) j (b - 2) :=
    OperatorHomology.act_mem_piece
      (P := fun a j b => extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b)
      _ fun a j b t ht => T.labelledClass_mem _ _ ht
  have hh : Soergel.IsLefschetz (T.labelledClassAct hA') (T.labelledPiece lab')
      ((Fintype.card {c // c ≠ c₀} : ℤ) - n) := h _ lab' hsur' hlab' _ _ hA'
  let β : Bool → ℕ × ℕ → T.LabelledHomology lab' →ₗ[k] (T.extend τ hτ hlast).LabelledHomology lab :=
    fun e pq => OperatorHomology.map
      (TensorProduct.map (yInclusion k c₀ pq.2) (M.hhInclusion e pq.1))
      (T.extend_labelledD_comp_map hτ hlast hl e pq.1 pq.2)
  let α : Bool → ℕ × ℕ → (T.extend τ hτ hlast).LabelledHomology lab →ₗ[k] T.LabelledHomology lab' :=
    fun e pq => OperatorHomology.map (TensorProduct.map (yProj k c₀ pq.2) (M.hhProj e pq.1))
      (T.labelledD_comp_map hτ hlast hl e pq.1 pq.2)
  refine Soergel.IsLefschetz.of_components hh hF componentDegree β α ?_ ?_ ?_ ?_ ?_
  · intro e i e' i' z
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp only [α, β, OperatorHomology.map_mk, map_proj_map_inclusion (e, i) (e', i'), Prod.mk.injEq]
    split_ifs
    · rfl
    · exact Submodule.Quotient.mk_zero _
  · intro z
    rw [← iSup_prod (f := fun i : Bool × ℕ × ℕ => LinearMap.range (β i.1 i.2))]
    exact OperatorHomology.mem_iSup_range_map
      (β := fun i : Bool × ℕ × ℕ => TensorProduct.map (yInclusion k c₀ i.2.2)
        (M.hhInclusion i.1 i.2.1))
      (α := fun i : Bool × ℕ × ℕ => TensorProduct.map (yProj k c₀ i.2.2) (M.hhProj i.1 i.2.1))
      (fun i => T.extend_labelledD_comp_map hτ hlast hl i.1 i.2.1 i.2.2)
      (fun i => T.labelledD_comp_map hτ hlast hl i.1 i.2.1 i.2.2)
      (fun i j u => map_proj_map_inclusion (M := M) i j u)
      (fun t => mem_iSup_range_map_inclusion (M := M) t) z
  · intro e p q a j b z hz
    exact OperatorHomology.map_mem_piece
      (P := fun a j b => extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b)
      (Q := fun a j b => extensionPiece (fun a b => M.extend.hochschildPiece Finset.univ a j b) a b)
      _ (fun t ht => map_inclusion_mem_extensionPiece e p q ht) ⟨z, hz, rfl⟩
  · intro e p q a j b z hz
    exact OperatorHomology.map_mem_piece
      (P := fun a j b => extensionPiece (fun a b => M.extend.hochschildPiece Finset.univ a j b) a b)
      (Q := fun a j b => extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b)
      _ (fun t ht => map_proj_mem_extensionPiece e p q ht) ⟨z, hz, rfl⟩
  · intro e p q z
    refine OperatorHomology.act_map_eq (P := T.labelledClass (fun c i => G c.1 i.castSucc)
        fun a b => A a.castSucc b.castSucc)
      (Q := (T.extend τ hτ hlast).labelledClass G A) (c := 2 * (q : k))
      (f := TensorProduct.map (yInclusion k c₀ q) (M.hhInclusion e p))
      (g := TensorProduct.map (yInclusion k c₀ (q - 1)) (M.hhInclusion e (p + 1)))
      (T.commute_labelledD_labelledClass hA')
      ((T.extend τ hτ hlast).commute_labelledD_labelledClass hA)
      (T.extend_labelledD_comp_map hτ hlast hl e p q)
      (T.extend_labelledD_comp_map hτ hlast hl e (p + 1) (q - 1)) (fun u hu => ?_) z
    refine ⟨coeffDeriv (M.extend.HochschildTotal Finset.univ) c₀ (scalarEnd ι
      (∑ a, (A a (Fin.last n) - A (Fin.last n) a) •
        (T.extend τ hτ hlast).hochschildXi Finset.univ a)
      (TensorProduct.map (yInclusion k c₀ q) (M.hhInclusion e p) u)), ?_⟩
    have hv : (T.extend τ hτ hlast).labelledD lab
        (TensorProduct.map (yInclusion k c₀ q) (M.hhInclusion e p) u) = 0 := by
      rw [← LinearMap.comp_apply, T.extend_labelledD_comp_map hτ hlast hl, LinearMap.comp_apply,
        hu, map_zero]
    have hE := LinearMap.congr_fun (T.coeffDeriv_mul_scalarEnd_eq_homotopy hτ hlast hc₀.symm hne
      fun a => A a (Fin.last n) - A (Fin.last n) a)
      (TensorProduct.map (yInclusion k c₀ q) (M.hhInclusion e p) u)
    simp only [LinearMap.add_apply, Module.End.mul_apply, hv, map_zero, add_zero] at hE
    rw [← hE]
    exact T.extend_labelledClass_map hτ hlast hG hR e p q u

end TwistedAction

section Word

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
/-- Without strands the y-ified complex lives in weight zero. -/
theorem extensionPiece_rouquierEH_nil_eq_bot {ι : Type} [IsEmpty ι] {a j b : ℤ}
    (h : a + 2 * j ≠ 0) :
    extensionPiece (ι := ι)
      (fun a b => (rouquierEH k 0 []).hochschildPiece Finset.univ a j b) a b = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun t ht => ?_
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, v, hv, rfl⟩ := ht
    obtain ⟨φ, hφ, rfl⟩ := BimoduleComplex.mem_hochschildPiece_totalClass hv
    rw [show φ = 0 from Subtype.ext (funext fun I => ?_), map_zero, TensorProduct.tmul_zero]
    have hI := ((BimoduleComplex.TCoords.mem_regular_piece_iff _ _ _).mp (hφ I).1).2
    refine MvPolynomial.ext _ _ fun d => by_contra fun hd => h ?_
    have := hI hd
    rw [Subsingleton.elim d 0, map_zero] at this
    simpa [Subsingleton.elim m 0] using this.symm
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul r x _ hx => rw [hx, smul_zero]

omit [CharZero k] in
/-- No strands: the homology is in tridegrees of weight zero. -/
theorem isLefschetz_rouquierAction_nil : (rouquierAction k 0 []).IsLefschetz := by
  intro ι _ lab hsur _ G A hA a j b m hw
  have : IsEmpty ι := ⟨fun c => (hsur c).choose.elim0⟩
  rw [Fintype.card_eq_zero, Nat.cast_zero, sub_zero] at hw
  rcases m.eq_zero_or_pos with rfl | hm
  · simp only [pow_zero, Nat.cast_zero, mul_zero, add_zero, sub_zero]
    exact Set.bijOn_id _
  have hbot : ∀ {a b : ℤ}, a + 2 * j ≠ 0 →
      (rouquierAction k 0 []).labelledPiece lab a j b = ⊥ := fun {a b} h => by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv0 : v = 0 := Subtype.ext
      ((Submodule.eq_bot_iff _).mp (extensionPiece_rouquierEH_nil_eq_bot h) v.1 hv)
    rw [hv0, map_zero]
  rw [hbot (by omega), hbot (by omega)]
  simp

/-- A strand added to a braid word keeps the Lefschetz property. -/
theorem isLefschetz_rouquierAction_add (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (h : (rouquierAction k n w).IsLefschetz) :
    (rouquierAction k (n + 1)
      (w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))).IsLefschetz := by
  set w' := w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2) with hw'
  have hmap : w' = w.map (Braid.shiftLetter 0 (show 0 + n ≤ n + 1 by omega)) := by
    rw [hw']
    refine List.map_congr_left fun x _ => Prod.ext (Fin.ext ?_) rfl
    simp [Braid.shiftLetter]
  have hτ : ∀ i : Fin n, (Braid.BraidGroup.toPerm (n + 1)
      (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w')))⁻¹ i.castSucc =
        ((Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ i).castSucc :=
    fun i => by
      rw [← Braid.strandPerm_eq_toPerm_inv, ← Braid.strandPerm_eq_toPerm_inv, hmap]
      refine Fin.ext ?_
      simpa using Braid.strandPerm_map_shiftLetter_val 0 _ w (a := i.castSucc) (j := i) (by simp)
  have hlast : (Braid.BraidGroup.toPerm (n + 1)
      (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w')))⁻¹ (Fin.last n) = Fin.last n := by
    rw [← Braid.strandPerm_eq_toPerm_inv, hmap]
    exact Braid.strandPerm_map_shiftLetter_of_notMem 0 _ w (Or.inr (by simp))
  intro ι _ lab hsur hlab G A hA
  classical
  obtain ⟨e, hp, hF⟩ := ((rouquierAction k n w).extend _ hτ hlast).exists_classEquiv_of_htpyEquiv
    (rouquierAction k (n + 1) w') lab (isHomBounded_rouquierEH w).extend
    (isHomBounded_rouquierEH w')
    ((htpyEquiv_rouquierBraid_mk k (n + 1) w').trans (htpyEquiv_rouquierEH_map_extend k n w))
    (htpyEquiv_rouquierBraid_mk k (n + 1) w')
  exact (h.extend _ hτ hlast ι lab hsur hlab G A hA).congr e (hF G A hA) hp

end Word

end Soergel
