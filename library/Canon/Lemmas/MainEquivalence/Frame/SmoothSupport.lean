/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GenericConnection
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SmoothInverseImage
import Mathlib.RingTheory.LocalRing.Module

/-!
# The characteristic variety of an inverse image along a smooth map

Let `M` be a module over a ring `D` with a frame over `R`, let `B` be a flat `R`-algebra and let
`N = B ⊗ M` carry the action of a ring `E` with a frame over `B` by the chain rule, with a
Jacobian that has a left inverse. Then the characteristic variety of `N` is the whole preimage of
the one of `M`: a covector of the source belongs to it if and only if it vanishes on the vertical
fields and its restriction to the horizontal ones is a covector in the variety of `M`.

## Main results

* `Module.exists_linearMap_ne_zero_of_mem_support`: a finitely generated module has a nonzero map
  to the residue field of each point of its support.
* `DifferentialFrame.Filtration.mem_support_pullback_iff`: the characteristic variety of the
  inverse image.
-/

noncomputable section

open MvPolynomial TensorProduct

universe u

/-- A finitely generated module has a nonzero map to the residue field of each point over its
support. -/
theorem Module.exists_linearMap_ne_zero_of_mem_support {S T G : Type*} [CommRing S] [CommRing T]
    [AddCommGroup G] [Module S G] [Module.Finite S G] [Algebra S T] (q : PrimeSpectrum T)
    (hq : PrimeSpectrum.comap (algebraMap S T) q ∈ Module.support S G) :
    ∃ φ : G →ₗ[S] q.asIdeal.ResidueField, φ ≠ 0 := by
  let p := PrimeSpectrum.comap (algebraMap S T) q
  let κ := p.asIdeal.ResidueField
  have : Nontrivial (κ ⊗[S] G) :=
    (Module.mem_support_iff_nontrivial_residueField_tensorProduct p).1 hq
  obtain ⟨z, hz⟩ := exists_ne (0 : κ ⊗[S] G)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual κ (κ ⊗[S] G), f z ≠ 0 := by
    by_contra! h
    exact hz ((Module.forall_dual_apply_eq_zero_iff κ z).1 h)
  let j : κ →+* q.asIdeal.ResidueField :=
    Ideal.ResidueField.map p.asIdeal q.asIdeal (algebraMap S T) rfl
  let i : κ →ₗ[S] q.asIdeal.ResidueField :=
    { j with
      map_smul' := fun s x => by
        have h : j (algebraMap S κ s) = algebraMap T q.asIdeal.ResidueField (algebraMap S T s) :=
          Ideal.ResidueField.map_algebraMap _ _ _ _ s
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply S T q.asIdeal.ResidueField, h] }
  refine ⟨i ∘ₗ f.restrictScalars S ∘ₗ TensorProduct.mk S κ G 1, fun h => hf ?_⟩
  have h1 : ∀ g, f (1 ⊗ₜ g) = 0 := fun g =>
    (map_eq_zero_iff j j.injective).1 (LinearMap.congr_fun h g)
  have h0 : f = 0 := TensorProduct.AlgebraTensorModule.curry_injective (by ext g; simpa using h1 g)
  rw [h0, LinearMap.zero_apply]

/-- A linear map on a submodule extends to the submodule that it generates in a flat base
change. -/
theorem IsBaseChange.exists_linearMap_span {R B M N κ : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Module.Flat R B] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module B N] [IsScalarTower R B N] [AddCommGroup κ] [Module R κ] [Module B κ]
    [IsScalarTower R B κ] {ℓ : M →ₗ[R] N} (hℓ : IsBaseChange B ℓ) (s : Submodule R M)
    (φ : s →ₗ[R] κ) :
    ∃ f : Submodule.span B (ℓ '' s) →ₗ[B] κ,
      ∀ x : s, f ⟨ℓ x, Submodule.subset_span ⟨x, x.2, rfl⟩⟩ = φ x := by
  let i : B ⊗[R] s →ₗ[B] N := hℓ.equiv.toLinearMap ∘ₗ s.subtype.baseChange B
  have hi : ∀ b x, i (b ⊗ₜ x) = b • ℓ x := fun b x => hℓ.equiv_tmul b x
  have hinj : Function.Injective i := hℓ.equiv.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ s.injective_subtype)
  have hle : Submodule.span B (ℓ '' s) ≤ LinearMap.range i := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨1 ⊗ₜ ⟨x, hx⟩, by rw [hi, one_smul]⟩
  refine ⟨(TensorProduct.isBaseChange R s B).lift φ ∘ₗ
    (LinearEquiv.ofInjective i hinj).symm.toLinearMap ∘ₗ Submodule.inclusion hle, fun x => ?_⟩
  have h : (LinearEquiv.ofInjective i hinj).symm ⟨ℓ x, hle (Submodule.subset_span ⟨x, x.2, rfl⟩)⟩ =
      1 ⊗ₜ x := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by rw [LinearEquiv.ofInjective_apply, hi, one_smul])
  exact (congrArg _ h).trans ((TensorProduct.isBaseChange R s B).lift_eq φ x)

namespace DifferentialFrame.Filtration

variable {R B : Type u} {D E M N : Type*} [CommRing R] [CommRing B] [Ring D] [Ring E]
  [AddCommGroup M] [Module D M] [AddCommGroup N] [Module E N] {n m : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame B E m} {c : Fin m → Fin n → B}

/-- The action of a variable on the classes of images is given by the Jacobian. -/
theorem X_smul_grPullback {ℓ : M →+ N}
    (hop : ∀ i x, Ψ.op i • ℓ x = ∑ l, Ψ.coeff (c i l) • ℓ (Φ.op l • x))
    (hgen : AddSubgroup.closure (Set.range fun p : B × M => Ψ.coeff p.1 • ℓ p.2) = ⊤)
    (G : Φ.Filtration M) (i : Fin m) (y : G.Gr) :
    (X i : MvPolynomial (Fin m) B) • G.grPullback hop hgen y =
      ∑ l, (C (c i l) : MvPolynomial (Fin m) B) •
        G.grPullback hop hgen ((X l : MvPolynomial (Fin n) R) • y) := by
  induction y using G.gr_induction with
  | zero => simp
  | add p q hp hq => simp only [smul_add, map_add, hp, hq, Finset.sum_add_distrib]
  | cls j x =>
    have h (l : Fin n) : (C (c i l) : MvPolynomial (Fin m) B) •
        G.grPullback hop hgen ((X l : MvPolynomial (Fin n) R) • G.cls j x) =
        (G.pullback hop hgen).cls (1 + j) ⟨Ψ.coeff (c i l) • ℓ (Φ.op l • (x : M)), by
          have h := G.apply_mem_pullback_level hop hgen
            (G.smul_mem_succ (Φ.op_mem_orderLT l) x.2)
          exact coeff_mul_smul_mem_pullbackSpan _ h⟩ := by
      rw [G.smul_cls (isHomogeneous_X R l), grPullback_cls,
        (G.pullback hop hgen).smul_cls (isHomogeneous_C _ _)]
      exact (G.pullback hop hgen).cls_congr (zero_add _) (by simp)
    rw [grPullback_cls, (G.pullback hop hgen).smul_cls (isHomogeneous_X B i),
      Finset.sum_congr rfl fun l _ => h l, ← map_sum]
    exact (G.pullback hop hgen).cls_congr rfl (by simp [hop])

variable [Module R M] [Module R N] [Module B N]

/-- The combinations of the images of a step are the submodule that they generate. -/
theorem pullbackSpan_eq (hN : ∀ (b : B) (y : N), b • y = Ψ.coeff b • y) (ℓ : M →ₗ[R] N)
    (s : Submodule R M) :
    pullbackSpan Ψ ℓ.toAddMonoidHom s.toAddSubgroup =
      (Submodule.span B (ℓ '' s)).toAddSubgroup := by
  refine le_antisymm ?_ fun y hy => ?_
  · rw [pullbackSpan, AddSubgroup.closure_le]
    rintro _ ⟨⟨b, x⟩, ⟨-, hx⟩, rfl⟩
    show Ψ.coeff b • ℓ x ∈ Submodule.span B (ℓ '' s)
    rw [← hN]
    exact Submodule.smul_mem _ b (Submodule.subset_span ⟨x, hx, rfl⟩)
  · replace hy : y ∈ Submodule.span B (ℓ '' s) := hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      simpa using coeff_smul_mem_pullbackSpan (Ψ := Ψ) (ℓ := ℓ.toAddMonoidHom) (1 : B) hx
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul b y _ hy => rw [hN]; exact coeff_mul_smul_mem_pullbackSpan b hy

variable [Algebra R B] [IsScalarTower R B N]

/-- A functional on the graded module of `M` extends to the graded module of the inverse image
along a flat map. -/
theorem exists_addMonoidHom_grPullback [Module.Flat R B]
    (hM : ∀ (r : R) (x : M), r • x = Φ.coeff r • x)
    (hN : ∀ (b : B) (y : N), b • y = Ψ.coeff b • y) {ℓ : M →ₗ[R] N} (hℓ : IsBaseChange B ℓ)
    (hop : ∀ i x, Ψ.op i • ℓ.toAddMonoidHom x =
      ∑ l, Ψ.coeff (c i l) • ℓ.toAddMonoidHom (Φ.op l • x))
    (hgen : AddSubgroup.closure
      (Set.range fun p : B × M => Ψ.coeff p.1 • ℓ.toAddMonoidHom p.2) = ⊤)
    (G : Φ.Filtration M) {κ : Type*} [AddCommGroup κ] [Module R κ] [Module B κ]
    [IsScalarTower R B κ] (φ : G.Gr →+ κ)
    (hφ : ∀ (r : R) y, φ ((C r : MvPolynomial (Fin n) R) • y) = r • φ y) :
    ∃ f : (G.pullback hop hgen).Gr →+ κ,
      (∀ (b : B) z, f ((C b : MvPolynomial (Fin m) B) • z) = b • f z) ∧
        ∀ y, f (G.grPullback hop hgen y) = φ y := by
  let H := G.pullback hop hgen
  have hH : ∀ j, H.level j =
      (Submodule.span B (ℓ '' G.levelSubmodule hM j)).toAddSubgroup := fun j =>
    pullbackSpan_eq hN ℓ (G.levelSubmodule hM j)
  let φ' (j : ℕ) : G.levelSubmodule hM (j + 1) →ₗ[R] κ :=
    { toFun := fun x => φ (G.cls j ⟨x.1, x.2⟩)
      map_add' := fun x y => by
        rw [← map_add, ← map_add]
        exact congrArg φ (G.cls_congr rfl rfl)
      map_smul' := fun r x => by
        refine Eq.trans (congrArg φ ?_) (hφ r _)
        rw [G.smul_cls (isHomogeneous_C _ r)]
        exact G.cls_congr (zero_add j).symm (by simp [hM]) }
  choose f hf using fun j => hℓ.exists_linearMap_span _ (φ' j)
  let f' (j : ℕ) : H.level (j + 1) →+ κ := (f j).toAddMonoidHom.comp
    (AddSubgroup.inclusion (hH (j + 1)).le)
  have hf' : ∀ j (x : H.level (j + 1)), (x : N) ∈ H.level j → f' j x = 0 := by
    intro j x hx
    have h : ∀ y (hy : y ∈ Submodule.span B (ℓ '' G.levelSubmodule hM j)),
        f j ⟨y, Submodule.span_mono (Set.image_mono (G.levelSubmodule_mono hM j.le_succ)) hy⟩ =
          0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        refine (hf j ⟨x, G.levelSubmodule_mono hM j.le_succ hx⟩).trans ?_
        exact (congrArg φ ((G.cls_eq_zero_iff ⟨x, G.mono' j.le_succ hx⟩).2 hx)).trans (map_zero φ)
      | zero => exact map_zero (f j)
      | add y z hy hz h1 h2 => exact (map_add (f j) ⟨y, _⟩ ⟨z, _⟩).trans (by rw [h1, h2, add_zero])
      | smul b y hy h1 => exact (map_smul (f j) b ⟨y, _⟩).trans (by rw [h1, smul_zero])
    exact h x ((hH j).le hx)
  let F : H.Gr →+ κ := DirectSum.toAddMonoid fun j => QuotientAddGroup.lift _ (f' j) fun x hx =>
    hf' j x (AddSubgroup.mem_addSubgroupOf.1 hx)
  have hF : ∀ j x, F (H.cls j x) = f' j x := fun j x => DirectSum.toAddMonoid_of _ _ _
  refine ⟨F, fun b z => ?_, fun y => ?_⟩
  · induction z using H.gr_induction with
    | zero => simp
    | add p q hp hq => simp only [smul_add, map_add, hp, hq]
    | cls j x =>
      have hb : b • (x : N) ∈ H.level (j + 1) := by
        rw [hN]
        exact coeff_mul_smul_mem_pullbackSpan b x.2
      have h : (C b : MvPolynomial (Fin m) B) • H.cls j x = H.cls j ⟨b • (x : N), hb⟩ := by
        rw [H.smul_cls (isHomogeneous_C _ b)]
        exact H.cls_congr (zero_add j) (by simp [hN])
      rw [h, hF, hF]
      exact map_smul (f j) b ⟨x, (hH (j + 1)).le x.2⟩
  · induction y using G.gr_induction with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | cls j x =>
      rw [grPullback_cls, hF]
      exact hf j x

/-- **The characteristic variety of the inverse image along a smooth map** is the whole preimage:
a prime belongs to it if and only if it contains the symbols of the vertical fields and its
preimage belongs to the characteristic variety of the module. -/
theorem mem_support_pullback_iff [Module.Flat R B]
    (hM : ∀ (r : R) (x : M), r • x = Φ.coeff r • x)
    (hN : ∀ (b : B) (y : N), b • y = Ψ.coeff b • y) {ℓ : M →ₗ[R] N} (hℓ : IsBaseChange B ℓ)
    (hop : ∀ i x, Ψ.op i • ℓ.toAddMonoidHom x =
      ∑ l, Ψ.coeff (c i l) • ℓ.toAddMonoidHom (Φ.op l • x))
    (hgen : AddSubgroup.closure
      (Set.range fun p : B × M => Ψ.coeff p.1 • ℓ.toAddMonoidHom p.2) = ⊤)
    {a : Fin n → Fin m → B} (hac : ∀ l l', ∑ i, a l i * c i l' = if l = l' then 1 else 0)
    {G : Φ.Filtration M} (hG : G.IsGood) (P : PrimeSpectrum (MvPolynomial (Fin m) B)) :
    P ∈ Module.support (MvPolynomial (Fin m) B) (G.pullback hop hgen).Gr ↔
      (∀ v : Fin m → B, (∀ l, ∑ i, v i * c i l = 0) → ∑ i, C (v i) * X i ∈ P.asIdeal) ∧
        PrimeSpectrum.comap (symbolPullback a) P ∈
          Module.support (MvPolynomial (Fin n) R) G.Gr := by
  have hcoeff : ∀ (r : R) x, ℓ.toAddMonoidHom (Φ.coeff r • x) =
      Ψ.coeff (algebraMap R B r) • ℓ.toAddMonoidHom x := fun r x => by
    rw [← hM, ← hN]
    exact (map_smul ℓ r x).trans (algebraMap_smul B r (ℓ x)).symm
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  have : Module.Finite (MvPolynomial (Fin m) B) (G.pullback hop hgen).Gr :=
    hG.pullback hcoeff hop hgen hac
  constructor
  · intro hP
    have hle := Module.annihilator_le_of_mem_support hP
    refine ⟨fun v hv => hle (G.sum_C_mul_X_mem_annihilator_pullback hop hgen hv), ?_⟩
    rw [Module.support_eq_zeroLocus]
    exact fun s hs => hle (G.symbolPullback_mem_annihilator hcoeff hop hgen hac hs)
  · rintro ⟨hv, hP⟩
    let _ : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin m) B) :=
      (symbolPullback a).toAlgebra
    obtain ⟨φ, hφ⟩ := Module.exists_linearMap_ne_zero_of_mem_support (G := G.Gr) P hP
    let ev : MvPolynomial (Fin m) B →+* P.asIdeal.ResidueField := algebraMap _ _
    have hφs : ∀ s y, φ (s • y) = ev (symbolPullback a s) * φ y := fun s y => by
      rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply _ (MvPolynomial (Fin m) B)]
      rfl
    have hB : ∀ (b : B) (x : P.asIdeal.ResidueField), b • x = ev (C b) * x := fun b x => by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply B (MvPolynomial (Fin m) B)]
      rfl
    obtain ⟨f, hf, hfφ⟩ := exists_addMonoidHom_grPullback hM hN hℓ hop hgen G φ.toAddMonoidHom
      fun r y => by
        refine (hφs (C r) y).trans ?_
        rw [symbolPullback_C, ← hB, algebraMap_smul]
        rfl
    have hX : ∀ i, ev (X i) =
        ∑ l, ev (C (c i l)) * ev (symbolPullback a (X l : MvPolynomial (Fin n) R)) := fun i => by
      classical
      have h := hv (fun i' => (if i' = i then 1 else 0) - ∑ l, c i l * a l i') fun l => by
        simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum, hac]
      rw [← Ideal.algebraMap_residueField_eq_zero (I := P.asIdeal)] at h
      rw [← sub_eq_zero, ← h]
      change _ = ev _
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite (C (σ := Fin m)), map_one,
        map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        map_sum, map_mul, Finset.sum_mul, symbolPullback_X, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    have key : ∀ s y, f (s • G.grPullback hop hgen y) = ev s * φ y := fun s => by
      induction s using MvPolynomial.induction_on with
      | C b => exact fun y => by rw [hf, hfφ, hB]; rfl
      | add p q hp hq => exact fun y => by rw [add_smul, map_add, hp, hq, map_add, add_mul]
      | mul_X p i hp =>
        intro y
        rw [mul_smul, X_smul_grPullback, Finset.smul_sum, map_sum, map_mul, hX, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_comm, hf, hB, hp, hφs]
        ring
    rw [Module.support_eq_zeroLocus]
    intro s hs
    obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by
      by_contra! h
      exact hφ (LinearMap.ext h)
    have h := key s y
    rw [Module.mem_annihilator.1 hs, map_zero] at h
    exact (Ideal.algebraMap_residueField_eq_zero (I := P.asIdeal)).1
      ((mul_eq_zero.1 h.symm).resolve_right hy)

end DifferentialFrame.Filtration

end
