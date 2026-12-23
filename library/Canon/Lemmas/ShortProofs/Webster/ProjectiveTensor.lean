/-
The tensor product of a projective module A e with a bimodule is e P.
-/
import Canon.KLR.TensorProductK0
import Canon.Lemmas.FloerLinks.Webster.FiniteResolution
import Canon.Lemmas.FoamCategories.Webster.ScalarTensor
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# Tensoring the projective of an idempotent with a bimodule

For an idempotent `e` that the reflection fixes, the projective left module `A e` is read as the
right module `e A`, so tensoring it with a bimodule `P` gives `e P`, degree by degree and with the
right action of the second algebra read through its reflection. For the bimodule `B_w` of any
permutation `w` and the idempotent of an arrangement this is `B_w(P_κ) = e(i, κ) B_w`.

## Main results

* `ShortProofs.Webster.bijective_tensorOf_generator`: `M ⊗ P` for a module `M` like `A e`.
* `ShortProofs.Webster.bijective_tensorOf_projModule`: the projective of an arrangement.
* `ShortProofs.Webster.not_nonempty_tensorWith_iso_id`: a bimodule with an element in a degree
  that the projective does not have is not the identity.
-/

universe u v

open CategoryTheory MulOpposite

noncomputable section

namespace ShortProofs.Webster

open FoamCat.Webster
open RightGradedModuleCat.GradedBimodule (tmulHom_smul balanced_ext rightAct_tmul)

section Generator

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) (M : GradedModuleCatB 𝒜)

/-- A tensor has the sum of the degrees of its factors. -/
theorem tensorOf_mem_deg_add {a b : ℤ} {m : M} (hm : m ∈ M.deg a) {p : P.carrier}
    (hp : p ∈ P.deg b) :
    tensorOf φ hφ ψ hψ P M m p ∈ ((bimoduleFunctor φ hφ ψ hψ P).obj M).deg (a + b) :=
  AddSubgroup.subset_closure ⟨a, b, asRight φ hφ M m, hm, p, hp, rfl, rfl⟩

/-- If a module has a vector `g` and a coordinate map onto `A e` with inverse `a ↦ a • g`, then
`p ↦ g ⊗ p` is a bijection from `e P` onto its tensor product with `P`, and the second algebra
acts on the values through its reflection on the right of `p`. -/
theorem bijective_tensorOf_generator (hinv : ∀ a, unop (φ (unop (φ a))) = a) {e : A}
    (he : unop (φ e) = e) {g : M} (c : M →ₗ[A] A) (hcg : c g = e) (hc : ∀ m, c m • g = m) :
    (Function.Bijective fun p : {p : P.carrier // e • p = p} =>
        tensorOf φ hφ ψ hψ P M g p.1) ∧
      ∀ (b : B) (p : P.carrier),
        b • tensorOf φ hφ ψ hψ P M g p = tensorOf φ hφ ψ hψ P M g (ψ b • p) := by
  let back : (bimoduleFunctor φ hφ ψ hψ P).obj M →+ P.carrier :=
    BalancedTensorProduct.lift (R := A) (M := ((toRight φ hφ).obj M : Type u)) (N := P.carrier)
      (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun p : P.carrier =>
          unop (φ (c (show M from m))) • p) fun p q => smul_add _ _ _)
        fun m n => AddMonoidHom.ext fun p => (congrArg (· • p)
          ((congrArg unop ((congrArg φ (map_add c (show M from m) (show M from n))).trans
            (map_add φ _ _))).trans (unop_add _ _))).trans (add_smul _ _ _))
      fun m a p => by
        show unop (φ (c (unop (φ a) • (show M from m)))) • p =
          unop (φ (c (show M from m))) • a • p
        rw [map_smul, smul_eq_mul, map_mul, unop_mul, hinv, mul_smul]
  have heg : e • g = g := by rw [← hcg]; exact hc g
  have hfix : ∀ m : M, e * unop (φ (c m)) = unop (φ (c m)) := fun m => by
    have h : c m * e = c m := by
      conv_rhs => rw [← hc m, map_smul, hcg, smul_eq_mul]
    conv_rhs => rw [← h, map_mul, unop_mul, he]
  -- a tensor with an arbitrary vector is one with the generator
  have hmove : ∀ (m : M) (p : P.carrier),
      tensorOf φ hφ ψ hψ P M m p = tensorOf φ hφ ψ hψ P M g (unop (φ (c m)) • p) := fun m p => by
    refine Eq.trans ?_ (tmulHom_smul (asRight φ hφ M g) (unop (φ (c m))) p)
    refine congrArg (fun x : M => tensorOf φ hφ ψ hψ P M x p) ?_
    show m = unop (φ (unop (φ (c m)))) • g
    rw [hinv, hc]
  refine ⟨⟨fun p q h => ?_, fun x => ?_⟩, fun b p => rightAct_tmul _ _ _⟩
  · have hb : ∀ p : {p : P.carrier // e • p = p},
        back (tensorOf φ hφ ψ hψ P M g p.1) = p.1 := fun p => by
      show unop (φ (c g)) • p.1 = p.1
      rw [hcg, he, p.2]
    exact Subtype.ext ((hb p).symm.trans ((congrArg back h).trans (hb q)))
  · have hback : ∀ x, e • back x = back x := fun x => DFunLike.congr_fun (balanced_ext
      (f := (DistribSMul.toAddMonoidHom P.carrier e).comp back) (g := back) fun m p => by
        show e • unop (φ (c (show M from m))) • p = unop (φ (c (show M from m))) • p
        rw [← mul_smul, hfix]) x
    refine ⟨⟨back x, hback x⟩, DFunLike.congr_fun (balanced_ext
      (f := (tensorOf φ hφ ψ hψ P M g).comp back) (g := AddMonoidHom.id _) fun m p => ?_) x⟩
    exact (hmove (show M from m) p).symm

end Generator

section Blocks

open KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- The projective of an arrangement has finite dimension. -/
theorem isFiniteDimensional_projModule (t : StendhalTriple ls ν) :
    GradedModuleCatB.isFiniteDimensional k (grading C Q D ls ν)
      (TensorProductAlgebra.projModule (form C D) (symmetrizer C D) Q ls t).obj :=
  (FloerLinks.Webster.finiteModules_iff_finite C Q D ls ν _).2
    (TensorProductAlgebra.projModule (form C D) (symmetrizer C D) Q ls t).property.1

/-- Tensoring the projective of an arrangement `t` with a bimodule `P` gives `e(t) P`: there is a
vector `g` of degree `0` for which `p ↦ g ⊗ p` is bijective from `e(t) P`, keeps the degree and
carries the right action, read through the reflection, to the left one. -/
theorem bijective_tensorOf_projModule
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    (t : StendhalTriple ls ν) :
    let M : Mod C Q D ls ν := ⟨_, isFiniteDimensional_projModule t⟩
    ∃ f : P.carrier → ((tensorWith P).obj M).obj,
      (Function.Bijective fun p : {p : P.carrier // TensorProductAlgebra.idem Q ls t • p = p} =>
          f p.1) ∧
        (∀ z, ∀ p ∈ P.deg z, f p ∈ ((tensorWith P).obj M).obj.deg z) ∧
        (∀ p q, f (p + q) = f p + f q) ∧
        ∀ (b : TensorProductAlgebra Q ls' ν') (p : P.carrier),
          b • f p = f (TensorProductAlgebra.flipHom Q ls' b • p) := by
  intro M
  let e := TensorProductAlgebra.idem Q ls t
  let g : M.obj := (⟨fun _ => e, IdemModule.mem_carrier.2 (funext fun _ =>
    (Fintype.sum_unique (ι := Unit) fun _ => e * e).trans
      (TensorProductAlgebra.idem_mul_idem Q ls t))⟩ :
    IdemModule.carrier (Matrix.of fun _ _ : Unit => e))
  let c : M.obj →ₗ[TensorProductAlgebra Q ls ν] TensorProductAlgebra Q ls ν :=
    { toFun := fun m => (show IdemModule.carrier (Matrix.of fun _ _ : Unit => e) from m).1 ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : ∀ m, c m • g = m := fun m => Subtype.ext (funext fun u =>
    (Fintype.sum_unique (ι := Unit) fun v =>
        (show IdemModule.carrier (Matrix.of fun _ _ : Unit => e) from m).1 v * e).symm.trans
      (congrFun (IdemModule.mem_carrier.1
        (show IdemModule.carrier (Matrix.of fun _ _ : Unit => e) from m).2) u))
  have hg : g ∈ M.obj.deg 0 := fun u => by
    show e ∈ grading C Q D ls ν (0 - 0)
    rw [sub_zero]
    exact TensorProductAlgebra.mk_mem_grading Q ls (form C D) (symmetrizer C D)
      (StendhalAlgebra.idem_mem_grading Q ls (form C D) (symmetrizer C D) t)
  obtain ⟨h₁, h₂⟩ := bijective_tensorOf_generator (TensorProductAlgebra.flipHom Q ls)
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P
    M.obj (TensorProductAlgebra.flip_flip Q ls) (e := e) (TensorProductAlgebra.flip_idem Q ls t)
    c (g := g) rfl hc
  refine ⟨fun p => tensorOf (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P M.obj g p, h₁,
    fun z p hp => ?_, fun p q => map_add _ p q, h₂⟩
  have h := tensorOf_mem_deg_add (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P M.obj hg hp
  rwa [zero_add] at h

/-- A bimodule over one block with an element of `e(t) P` in a degree in which the projective of
`t` vanishes does not tensor as the identity. -/
theorem not_nonempty_tensorWith_iso_id
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls ν) ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    (t : StendhalTriple ls ν) {z : ℤ} {p : P.carrier}
    (hp : TensorProductAlgebra.idem Q ls t • p = p) (hp0 : p ≠ 0) (hpz : p ∈ P.deg z)
    (hz : (TensorProductAlgebra.projModule (form C D) (symmetrizer C D) Q ls t).obj.deg z = ⊥) :
    ¬ Nonempty (tensorWith P ≅ 𝟭 (Mod C Q D ls ν)) := by
  rintro ⟨ε⟩
  let M : Mod C Q D ls ν := ⟨_, isFiniteDimensional_projModule t⟩
  obtain ⟨f, hf, hdeg, hadd, -⟩ := bijective_tensorOf_projModule P t
  have hinv : Function.LeftInverse (ε.inv.app M).hom.1 (ε.hom.app M).hom.1 := fun y =>
    congrArg (fun φ : (tensorWith P).obj M ⟶ (tensorWith P).obj M => φ.hom.1 y)
      (ε.hom_inv_id_app M)
  have h0 : f p = 0 := by
    refine hinv.injective (Eq.trans ?_ (map_zero _).symm)
    have h : (ε.hom.app M).hom.1 (f p) ∈ M.obj.deg z := (ε.hom.app M).hom.2 z _ (hdeg z p hpz)
    exact (AddSubgroup.eq_bot_iff_forall _).1 hz _ h
  have hf0 : f 0 = 0 := by simpa using hadd 0 0
  exact hp0 (congrArg Subtype.val (hf.1 (a₁ := ⟨p, hp⟩) (a₂ := ⟨0, smul_zero _⟩)
    (h0.trans hf0.symm)))

end Blocks

end ShortProofs.Webster

end
