import Canon.Lemmas.RingTheory.Azumaya
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Base change of Azumaya algebras, and the endomorphisms of a vector bundle

For a finite projective module `M` over `R` the endomorphisms commute with base change, and if `M`
is faithful, so of positive rank everywhere, they are an Azumaya algebra.

## Main results

* `IsAzumaya.tensorProduct`: Azumaya algebras are stable under base change.
* `IsAzumaya.moduleEnd`: the endomorphisms of a vector bundle of positive rank.
* `IsAzumaya.exists_algEquiv_matrix_of_end`: an algebra that becomes the endomorphism algebra of a
  vector bundle has matrix algebras as fibres.
-/

open scoped TensorProduct

namespace IsAzumaya

section Module

variable (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- A finite projective module that is faithful stays so after base change. -/
theorem faithfulSMul_tensorProduct [FaithfulSMul R M] : FaithfulSMul S (S ⊗[R] M) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let T : Ideal R := Ideal.span (Set.range fun p : M × Fin n => g p.1 p.2)
  have hx (x : M) : x ∈ T • (⊤ : Submodule R M) := by
    rw [← LinearMap.id_apply (R := R) x, ← hfg, LinearMap.comp_apply,
      ← Finset.univ_sum_single (g x), map_sum]
    refine sum_mem fun l _ => ?_
    rw [← mul_one (g x l), ← smul_eq_mul, Pi.single_smul, map_smul]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨(x, l), rfl⟩) trivial
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul T ⊤
    Module.Finite.fg_top fun x _ => hx x
  have hr0 : r = 0 := FaithfulSMul.eq_of_smul_eq_smul fun a : M => by rw [hr' a trivial, zero_smul]
  have h1 : (1 : R) ∈ T := by simpa [hr0] using hr
  refine ⟨fun {s s'} h => ?_⟩
  have key (t : R) (ht : t ∈ T) : t • s = t • s' := by
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨⟨x, l⟩, rfl⟩ := ht
      simpa [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm] using
        congrArg (TensorProduct.AlgebraTensorModule.rid R S S ∘
          (LinearMap.proj l ∘ₗ g).baseChange S) (h (1 ⊗ₜ x))
    | zero => simp
    | add t t' _ _ ht ht' => rw [add_smul, add_smul, ht, ht']
    | smul r t _ ht => rw [smul_assoc, ht, smul_assoc]
  simpa using key 1 h1

/-- The endomorphisms of a finite projective module commute with base change. -/
theorem bijective_tensorProductEnd : Function.Bijective (LinearMap.tensorProductEnd R S M) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let F := Fin n → R
  have hF : Function.Bijective (LinearMap.tensorProductEnd R S F) := by
    have h := (TensorProduct.isBaseChange R F S).end
    refine (show ⇑(LinearMap.tensorProductEnd R S F) = h.equiv from funext fun t => ?_) ▸
      h.equiv.bijective
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s u =>
      rw [h.equiv_tmul]
      change s • u.baseChange S = _
      congr 1
      refine LinearMap.ext fun y => ?_
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul t x =>
        have h1 := (TensorProduct.isBaseChange R F S).endHom_comp_apply u x
        rw [show t ⊗ₜ[R] x = t • (TensorProduct.mk R S F 1) x by simp [TensorProduct.smul_tmul'],
          map_smul, map_smul, h1]
        rfl
      | add y z hy hz => rw [map_add, hy, hz, map_add]
    | add t t' ht ht' => rw [map_add, ht, ht', map_add]
  let L : Module.End R M →ₗ[R] Module.End R F :=
    { toFun u := g ∘ₗ u ∘ₗ f
      map_add' u v := by ext; simp
      map_smul' r u := by ext; simp }
  let L' : Module.End R F →ₗ[R] Module.End R M :=
    { toFun u := f ∘ₗ u ∘ₗ g
      map_add' u v := by ext; simp
      map_smul' r u := by ext; simp }
  have hL (t : S ⊗[R] Module.End R M) : L'.baseChange S (L.baseChange S t) = t := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, show L' ∘ₗ L = LinearMap.id from
      LinearMap.ext fun u => LinearMap.ext fun x => ?_, LinearMap.baseChange_id, LinearMap.id_apply]
    exact (LinearMap.congr_fun hfg _).trans (congrArg u (LinearMap.congr_fun hfg x))
  have h1 (t : S ⊗[R] Module.End R M) : LinearMap.tensorProductEnd R S F (L.baseChange S t) =
      g.baseChange S ∘ₗ LinearMap.tensorProductEnd R S M t ∘ₗ f.baseChange S := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s u =>
      change s • (g ∘ₗ u ∘ₗ f).baseChange S =
        g.baseChange S ∘ₗ (s • u.baseChange S) ∘ₗ f.baseChange S
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.smul_comp,
        LinearMap.comp_smul]
    | add t t' ht ht' =>
      rw [map_add, map_add, ht, ht', map_add, LinearMap.add_comp, LinearMap.comp_add]
  have h2 (t : S ⊗[R] Module.End R F) : LinearMap.tensorProductEnd R S M (L'.baseChange S t) =
      f.baseChange S ∘ₗ LinearMap.tensorProductEnd R S F t ∘ₗ g.baseChange S := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s u =>
      change s • (f ∘ₗ u ∘ₗ g).baseChange S =
        f.baseChange S ∘ₗ (s • u.baseChange S) ∘ₗ g.baseChange S
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.smul_comp,
        LinearMap.comp_smul]
    | add t t' ht ht' =>
      rw [map_add, map_add, ht, ht', map_add, LinearMap.add_comp, LinearMap.comp_add]
  have hfg' : f.baseChange S ∘ₗ g.baseChange S = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hfg, LinearMap.baseChange_id]
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun v => ?_⟩
  · have h3 := h1 t
    rw [ht, LinearMap.zero_comp, LinearMap.comp_zero] at h3
    rw [← hL t, (injective_iff_map_eq_zero _).1 hF.1 _ h3, map_zero]
  · obtain ⟨t, ht⟩ := hF.2 (g.baseChange S ∘ₗ v ∘ₗ f.baseChange S)
    refine ⟨L'.baseChange S t, ?_⟩
    rw [h2, ht, LinearMap.comp_assoc, LinearMap.comp_assoc, hfg', LinearMap.comp_id,
      ← LinearMap.comp_assoc, hfg', LinearMap.id_comp]

/-- **The endomorphisms of a vector bundle of positive rank are an Azumaya algebra.** -/
theorem moduleEnd [FaithfulSMul R M] : IsAzumaya R (Module.End R M) := by
  let D := dualTensorHomEquiv R M M
  have hT : Function.Bijective (Module.Dual.transpose : (M →ₗ[R] M) →ₗ[R] _) := by
    refine ⟨fun f g h => LinearMap.ext fun x => (Module.evalEquiv R M).injective
      (LinearMap.ext fun φ => LinearMap.congr_fun (LinearMap.congr_fun h φ) x), fun h =>
      ⟨(Module.evalEquiv R M).symm ∘ₗ Module.Dual.transpose h ∘ₗ Module.evalEquiv R M,
        LinearMap.ext fun φ => LinearMap.ext fun x => ?_⟩⟩
    change φ ((Module.evalEquiv R M).symm _) = _
    rw [Module.apply_evalEquiv_symm_apply]
    rfl
  let Λ : Module.End R M ⊗[R] (Module.End R M)ᵐᵒᵖ ≃ₗ[R] Module.End R (Module.Dual R M ⊗[R] M) :=
    TensorProduct.comm R _ _ ≪≫ₗ TensorProduct.congr
      ((MulOpposite.opLinearEquiv R).symm ≪≫ₗ LinearEquiv.ofBijective _ hT) (.refl R _) ≪≫ₗ
        homTensorHomEquiv R _ _ _ _
  have h (t : Module.End R M ⊗[R] (Module.End R M)ᵐᵒᵖ) :
      AlgHom.mulLeftRight R (Module.End R M) t = D.conj (Λ t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      refine LinearMap.ext fun x => ?_
      obtain ⟨y, rfl⟩ := D.surjective x
      rw [LinearEquiv.conj_apply_apply, D.symm_apply_apply, AlgHom.mulLeftRight_apply]
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul φ p =>
        refine LinearMap.ext fun z => ?_
        simp [D, Λ]
        rfl
      | add y z hy hz => rw [map_add, mul_add, add_mul, hy, hz, map_add, map_add]
    | add t t' ht ht' => rw [map_add, ht, ht', map_add, map_add]
  have : Module.Projective R (Module.End R M) := .of_equiv D
  have : Module.Finite R (Module.End R M) := .equiv D
  have : FaithfulSMul R (Module.End R M) := ⟨fun {r s} h => FaithfulSMul.eq_of_smul_eq_smul
    fun x : M => LinearMap.congr_fun (h LinearMap.id) x⟩
  exact { bij := (show ⇑(AlgHom.mulLeftRight R (Module.End R M)) = Λ ≪≫ₗ D.conj from funext h) ▸
            (Λ ≪≫ₗ D.conj).bijective }

end Module

section Algebra

variable (R S A : Type*) [CommRing R] [CommRing S] [Algebra R S] [Ring A] [Algebra R A]

/-- **Azumaya algebras are stable under base change.** -/
theorem tensorProduct [IsAzumaya R A] : IsAzumaya S (S ⊗[R] A) := by
  let σ : S ⊗[R] (A ⊗[R] Aᵐᵒᵖ) →ₗ[S] (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ :=
    LinearMap.liftBaseChange S (TensorProduct.lift (LinearMap.mk₂ R
      (fun a b => (1 ⊗ₜ a) ⊗ₜ[S] .op (1 ⊗ₜ b.unop))
      (fun a a' b => by rw [TensorProduct.tmul_add, TensorProduct.add_tmul])
      (fun r a b => by rw [TensorProduct.tmul_smul]; rfl)
      (fun a b b' => by
        rw [MulOpposite.unop_add, TensorProduct.tmul_add, MulOpposite.op_add,
          TensorProduct.tmul_add])
      (fun r a b => by
        rw [MulOpposite.unop_smul, TensorProduct.tmul_smul, MulOpposite.op_smul,
          TensorProduct.tmul_smul])))
  have hσt (s : S) (a : A) (b : Aᵐᵒᵖ) :
      σ (s ⊗ₜ (a ⊗ₜ b)) = s • ((1 ⊗ₜ a) ⊗ₜ[S] .op (1 ⊗ₜ b.unop)) := by
    simp [σ]
  have hσ : Function.Surjective σ := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero σ⟩
    | tmul u v =>
      obtain ⟨v, rfl⟩ := MulOpposite.op_surjective v
      induction u using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul s a =>
        induction v using TensorProduct.induction_on with
        | zero => exact ⟨0, by simp⟩
        | tmul t b =>
          refine ⟨(t * s) ⊗ₜ (a ⊗ₜ .op b), ?_⟩
          have h₁ : s ⊗ₜ[R] a = s • (1 ⊗ₜ a) := by simp [TensorProduct.smul_tmul']
          have h₂ : t ⊗ₜ[R] b = t • (1 ⊗ₜ b) := by simp [TensorProduct.smul_tmul']
          rw [hσt, h₁, h₂, MulOpposite.op_smul, TensorProduct.tmul_smul, mul_smul]
          rfl
        | add v w hv hw =>
          obtain ⟨x, hx⟩ := hv
          obtain ⟨y, hy⟩ := hw
          exact ⟨x + y, by rw [map_add, hx, hy, MulOpposite.op_add, TensorProduct.tmul_add]⟩
      | add u w hu hw =>
        obtain ⟨x, hx⟩ := hu
        obtain ⟨y, hy⟩ := hw
        exact ⟨x + y, by rw [map_add, hx, hy, TensorProduct.add_tmul]⟩
    | add y z hy hz =>
      obtain ⟨y, rfl⟩ := hy
      obtain ⟨z, rfl⟩ := hz
      exact ⟨y + z, map_add σ y z⟩
  have h (t) : AlgHom.mulLeftRight S (S ⊗[R] A) (σ t) = LinearMap.tensorProductEnd R S A
      ((AlgHom.mulLeftRight R A).toLinearMap.baseChange S t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [hσt, map_smul]
        change _ = s • (AlgHom.mulLeftRight R A (a ⊗ₜ b)).baseChange S
        congr 1
        refine LinearMap.ext fun z => ?_
        rw [baseChange_mulLeftRight_tmul, AlgHom.mulLeftRight_apply, MulOpposite.unop_op]
      | add t t' ht ht' =>
        rw [TensorProduct.tmul_add, map_add, map_add, ht, ht', map_add, map_add]
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]
  have hb : Function.Bijective (AlgHom.mulLeftRight S (S ⊗[R] A) ∘ σ) := by
    rw [show _ ∘ σ = _ from funext h]
    let E := LinearEquiv.ofBijective (AlgHom.mulLeftRight R A).toLinearMap
      (AlgHom.mulLeftRight_bij R A)
    exact (bijective_tensorProductEnd R S A).comp (E.baseChange R S _ _).bijective
  have := faithfulSMul_tensorProduct R S A
  exact { bij := ⟨fun x y hxy => by
            obtain ⟨x, rfl⟩ := hσ x
            obtain ⟨y, rfl⟩ := hσ y
            rw [hb.1 hxy], hb.2.of_comp⟩ }

end Algebra

section Fibre

variable {R S A P K : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring A] [Algebra R A]
  [AddCommGroup P] [Module S P] [Module.Finite S P] [Module.Projective S P] [FaithfulSMul S P]
  [Field K] [Algebra R K] [Algebra S K] [IsScalarTower R S K]

/-- An algebra that becomes over `S` the endomorphism algebra of a vector bundle of positive rank
has matrix algebras as fibres at the points of `S`. -/
theorem exists_algEquiv_matrix_of_end (f : S ⊗[R] A ≃ₐ[S] Module.End S P) :
    ∃ n : ℕ, n ≠ 0 ∧ Nonempty (K ⊗[R] A ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  let e₁ : K ⊗[R] A ≃ₐ[K] K ⊗[S] (S ⊗[R] A) := AlgEquiv.ofLinearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K A).symm
    (by simp [Algebra.TensorProduct.one_def]) <|
      LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ ↦ by simp)
  let e₂ : K ⊗[S] (S ⊗[R] A) ≃ₐ[K] K ⊗[S] Module.End S P :=
    Algebra.TensorProduct.congr AlgEquiv.refl f
  let e₃ := AlgEquiv.ofBijective _ (bijective_tensorProductEnd S K P)
  have := faithfulSMul_tensorProduct S K P
  have : Nontrivial (K ⊗[S] P) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact one_ne_zero (α := K)
      (FaithfulSMul.eq_of_smul_eq_smul fun _ : K ⊗[S] P => Subsingleton.elim _ _)
  exact ⟨_, (Module.finrank_pos (R := K) (M := K ⊗[S] P)).ne',
    ⟨e₁.trans (e₂.trans (e₃.trans (LinearMap.toMatrixAlgEquiv (Module.finBasis K (K ⊗[S] P)))))⟩⟩

end Fibre

end IsAzumaya
