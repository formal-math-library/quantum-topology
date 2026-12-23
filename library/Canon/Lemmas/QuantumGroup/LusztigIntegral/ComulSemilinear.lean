/-
Semilinear maps out of Lusztig's integral form of `f` that respect the comultiplication on the
monomials.
-/
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.LusztigDenominators
import Canon.Lemmas.QuantumGroup.LusztigIntegral.Tensor
import Canon.Lemmas.QuantumGroup.LusztigIntegralWords
import Canon.Lemmas.QuantumGroup.LusztigShuffle

/-!
# Semilinear maps out of the integral form of `f` and the comultiplication

Let `γ` be an additive map from Lusztig's integral form `A_f` of the algebra `f` to a module `K`
over a commutative ring `L`, semilinear along an injective ring homomorphism
`σ : ℤ[q, q⁻¹] → L`, and let `Δ : K → K ⊗ K` be a linear map.  If `K ⊗ K` has no torsion and
`Δ (γ θ_w)` is given, for every monomial `θ_w = θ_{i₁} ⋯ θ_{iₘ}`, by the formula for Lusztig's
comultiplication `r (θ_w) = ∑_s q ^ (-e_s) θ_{w|s} ⊗ θ_{w|sᶜ}`, then `γ` carries `r` to `Δ` on all
of `A_f`: whenever `r (x) = ∑ y ⊗ z` in `f ⊗ f` with `y`, `z` in `A_f`, then
`Δ (γ x) = ∑ γ y ⊗ γ z`.

The proof clears denominators: every element of `A_f` has a nonzero multiple in the span over
`ℤ[q, q⁻¹]` of the monomials, and `A_f ⊗ A_f → f ⊗ f` is injective.

## Main definitions and results

* `TensorProduct.exists_addMonoidHom_tmul_of_semilinear`: an additive map `γ : M → K` that is
  semilinear along `σ : R → L` induces `M ⊗[R] M → K ⊗[L] K`, `a ⊗ b ↦ γ a ⊗ γ b`.
* `Submodule.apply_eq_apply_of_smul_mem_span`: clearing denominators for semilinear maps into a
  module without torsion.
* `QuantumGroup.LusztigAlgebraB.integralWord C w`: the monomial `θ_w` as an element of `A_f`.
* `QuantumGroup.LusztigAlgebraB.comul_eq_of_forall_integralWord`: the statement above.
-/

open scoped TensorProduct

/-- An additive map `γ : M → K` that is semilinear along a ring homomorphism `σ : R → L` induces
an additive map `M ⊗[R] M → K ⊗[L] K` with `a ⊗ b ↦ γ a ⊗ γ b`, semilinear along `σ`. -/
theorem TensorProduct.exists_addMonoidHom_tmul_of_semilinear {R L : Type*} [CommSemiring R]
    [CommSemiring L] (σ : R →+* L) {M K : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid K]
    [Module L K] (γ : M →+ K) (hγ : ∀ (r : R) (x : M), γ (r • x) = σ r • γ x) :
    ∃ Φ : M ⊗[R] M →+ K ⊗[L] K, (∀ a b, Φ (a ⊗ₜ[R] b) = γ a ⊗ₜ[L] γ b) ∧
      ∀ (r : R) (t : M ⊗[R] M), Φ (r • t) = σ r • Φ t := by
  let f : M →+ M →+ K ⊗[L] K :=
    { toFun := fun a =>
        { toFun := fun b => γ a ⊗ₜ[L] γ b
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun b b' => by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := AddMonoidHom.ext fun b => by
        show γ 0 ⊗ₜ[L] γ b = 0
        rw [map_zero, TensorProduct.zero_tmul]
      map_add' := fun a a' => AddMonoidHom.ext fun b => by
        show γ (a + a') ⊗ₜ[L] γ b = γ a ⊗ₜ[L] γ b + γ a' ⊗ₜ[L] γ b
        rw [map_add, TensorProduct.add_tmul] }
  have hf : ∀ (r : R) (a b : M), f (r • a) b = f a (r • b) := fun r a b => by
    show γ (r • a) ⊗ₜ[L] γ b = γ a ⊗ₜ[L] γ (r • b)
    rw [hγ, hγ, TensorProduct.smul_tmul]
  refine ⟨TensorProduct.liftAddHom f hf, fun a b => rfl, fun r t => ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul a b =>
    rw [TensorProduct.smul_tmul', TensorProduct.liftAddHom_tmul, TensorProduct.liftAddHom_tmul]
    show γ (r • a) ⊗ₜ[L] γ b = σ r • γ a ⊗ₜ[L] γ b
    rw [hγ, TensorProduct.smul_tmul']
  | add t u ht hu => rw [smul_add, map_add, ht, hu, map_add, smul_add]

/-- **Clearing denominators.**  Let `Φ : T → N` and `δ : A → N` be additive maps, semilinear
along an injective ring homomorphism `σ : S → L`, into a module `N` without torsion, and let
`ι : T → U` (injective) and `r : A → U` be additive maps that commute with the scalars of `S`.
Suppose that every `x` of a set `W` has a `t` with `ι t = r x` and `Φ t = δ x`.  Then for every
`x` with a nonzero multiple in the span of `W`, every `t` with `ι t = r x` has `Φ t = δ x`. -/
theorem Submodule.apply_eq_apply_of_smul_mem_span {S L : Type*} [Semiring S] [Semiring L]
    (σ : S →+* L) (hσ : Function.Injective σ) {A T U N : Type*} [AddCommMonoid A] [Module S A]
    [AddCommMonoid T] [Module S T] [AddCommMonoid U] [Module S U] [AddCommGroup N] [Module L N]
    (htf : ∀ (c : L) (n : N), c ≠ 0 → c • n = 0 → n = 0)
    (r : A →+ U) (hr : ∀ (s : S) (x : A), r (s • x) = s • r x)
    (ι : T →+ U) (hι : Function.Injective ι) (hιs : ∀ (s : S) (t : T), ι (s • t) = s • ι t)
    (Φ : T →+ N) (hΦ : ∀ (s : S) (t : T), Φ (s • t) = σ s • Φ t)
    (δ : A →+ N) (hδ : ∀ (s : S) (x : A), δ (s • x) = σ s • δ x)
    {W : Set A} (hW : ∀ x ∈ W, ∃ t, ι t = r x ∧ Φ t = δ x)
    {x : A} {s : S} (hs : s ≠ 0) (hx : s • x ∈ Submodule.span S W) {t : T} (ht : ι t = r x) :
    Φ t = δ x := by
  have key : ∀ y ∈ Submodule.span S W, ∃ u, ι u = r y ∧ Φ u = δ y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hW y hy
    | zero => exact ⟨0, by rw [map_zero, map_zero], by rw [map_zero, map_zero]⟩
    | add y z _ _ hy hz =>
      obtain ⟨u, h1, h2⟩ := hy
      obtain ⟨v, h1', h2'⟩ := hz
      exact ⟨u + v, by rw [map_add, map_add, h1, h1'], by rw [map_add, map_add, h2, h2']⟩
    | smul c y _ hy =>
      obtain ⟨u, h1, h2⟩ := hy
      exact ⟨c • u, by rw [hιs, hr, h1], by rw [hΦ, hδ, h2]⟩
  obtain ⟨u, h1, h2⟩ := key _ hx
  have hu : u = s • t := hι (by rw [h1, hιs, ht, hr])
  rw [hu, hΦ, hδ] at h2
  have hσs : σ s ≠ 0 := fun h => hs (hσ (h.trans (map_zero σ).symm))
  exact sub_eq_zero.1 (htf (σ s) (Φ t - δ x) hσs (by rw [smul_sub, h2, sub_self]))

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The monomial `θ_w = θ_{i₁} ⋯ θ_{iₘ}` of a word `w` in the generators, as an element of the
integral form `A_f`. -/
noncomputable def integralWord (w : List I) : integralForm C :=
  ⟨mk C (LusztigFree.word w), mk_word_mem_integralForm C _ w⟩

/-- The element of the algebra under `integralWord C w` is the class of the word `w`. -/
@[simp]
theorem coe_integralWord (w : List I) :
    (integralWord C w : LusztigAlgebraB C) = mk C (LusztigFree.word w) :=
  rfl

/-- Every element of the integral form `A_f` has a nonzero multiple in the span over
`ℤ[q, q⁻¹]` of the monomials `θ_w`. -/
theorem exists_smul_mem_span_integralWord (x : integralForm C) :
    ∃ s : laurentSubalgebra ℤ ℚ, s ≠ 0 ∧
      s • x ∈ Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range (integralWord C)) := by
  obtain ⟨s, hs, hsx⟩ := KLRAlgebra.exists_smul_mem_span_word C (x : LusztigAlgebraB C)
  refine ⟨s, hs, ?_⟩
  have h : (Set.range fun w : List I => mk C (LusztigFree.word w)) =
      (integralForm C).val.toLinearMap '' Set.range (integralWord C) := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← Submodule.map_span] at hsx
  obtain ⟨z, hz, hzx⟩ := hsx
  have hzx' : z = s • x := Subtype.ext hzx
  rwa [hzx'] at hz

/-- The image in `f ⊗ f` of the tensor `∑_s q ^ (-e_s) θ_{w|s} ⊗ θ_{w|sᶜ}` of `A_f ⊗ A_f`, the
sum over the markings `s` of the positions of a word `w`, is `r (θ_w)`. -/
theorem tensorVal_sum_integralWord {m : ℕ} (i : Fin m → I) :
    (integralForm C).tensorVal (K := RatFunc ℚ) (∑ s : Fin m → Bool,
      (⟨(RatFunc.X : RatFunc ℚ) ^ (-LusztigFree.splitPairing C i s),
          X_zpow_mem_laurentSubalgebra_int _⟩ : laurentSubalgebra ℤ ℚ) •
        (integralWord C (LusztigFree.subword i s true) ⊗ₜ[laurentSubalgebra ℤ ℚ]
          integralWord C (LusztigFree.subword i s false))) =
      comul C (integralWord C (List.ofFn i) : LusztigAlgebraB C) := by
  rw [map_sum, coe_integralWord, comul_mk_word_ofFn]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul]
  rfl

/-- **A semilinear map out of `A_f` that carries `r` to `Δ` on the monomials does so on `A_f`.**
Let `γ : A_f → K` be additive and semilinear along an injective ring homomorphism
`σ : ℤ[q, q⁻¹] → L`, let `Δ : K → K ⊗ K` be linear over `L` and let `K ⊗ K` have no torsion.
If `Δ (γ θ_w) = ∑_s σ (q ^ (-e_s)) γ θ_{w|s} ⊗ γ θ_{w|sᶜ}` for every word `w`, the sum over the
markings `s` of its positions, then `Δ (γ x) = ∑ γ y ⊗ γ z` for every `x` in `A_f` and every list
of pairs `(y, z)` of elements of `A_f` with `r (x) = ∑ y ⊗ z` in `f ⊗ f`. -/
theorem comul_eq_of_forall_integralWord {L : Type*} [CommRing L]
    (σ : laurentSubalgebra ℤ ℚ →+* L) (hσ : Function.Injective σ)
    {K : Type*} [AddCommGroup K] [Module L K]
    (htf : ∀ (r : L) (t : K ⊗[L] K), r ≠ 0 → r • t = 0 → t = 0)
    (γ : integralForm C →+ K)
    (hγ : ∀ (s : laurentSubalgebra ℤ ℚ) (x : integralForm C), γ (s • x) = σ s • γ x)
    (Δ : K →ₗ[L] K ⊗[L] K)
    (hΔ : ∀ {m : ℕ} (i : Fin m → I), Δ (γ (integralWord C (List.ofFn i))) =
      ∑ s : Fin m → Bool,
        σ ⟨(RatFunc.X : RatFunc ℚ) ^ (-LusztigFree.splitPairing C i s),
            X_zpow_mem_laurentSubalgebra_int _⟩ •
          (γ (integralWord C (LusztigFree.subword i s true)) ⊗ₜ[L]
            γ (integralWord C (LusztigFree.subword i s false))))
    (x : integralForm C) (l : List (integralForm C × integralForm C))
    (hl : comul C (x : LusztigAlgebraB C) = (l.map fun p =>
      (p.1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (p.2 : LusztigAlgebraB C)).sum) :
    Δ (γ x) = (l.map fun p => γ p.1 ⊗ₜ[L] γ p.2).sum := by
  obtain ⟨Φ, hΦ, hΦs⟩ := TensorProduct.exists_addMonoidHom_tmul_of_semilinear σ γ hγ
  obtain ⟨s, hs, hsx⟩ := exists_smul_mem_span_integralWord C x
  have hT : (integralForm C).tensorVal (K := RatFunc ℚ)
      (l.map fun p => p.1 ⊗ₜ[laurentSubalgebra ℤ ℚ] p.2).sum = comul C (x : LusztigAlgebraB C) := by
    rw [hl, map_list_sum, List.map_map]
    rfl
  have key := Submodule.apply_eq_apply_of_smul_mem_span σ hσ htf
    (((comul C).restrictScalars (laurentSubalgebra ℤ ℚ)).comp
      (integralForm C).val.toLinearMap).toAddMonoidHom
    (fun s x => map_smul (((comul C).restrictScalars (laurentSubalgebra ℤ ℚ)).comp
      (integralForm C).val.toLinearMap) s x)
    ((integralForm C).tensorVal (K := RatFunc ℚ)).toLinearMap.toAddMonoidHom
    (tensorVal_integralForm_injective C)
    (fun s t => map_smul ((integralForm C).tensorVal (K := RatFunc ℚ)) s t) Φ hΦs
    (Δ.toAddMonoidHom.comp γ) (fun s x => by
      show Δ (γ (s • x)) = σ s • Δ (γ x)
      rw [hγ, map_smul])
    (W := Set.range (integralWord C)) (fun y hy => by
      obtain ⟨w, rfl⟩ := hy
      obtain ⟨m, i, rfl⟩ : ∃ (m : ℕ) (i : Fin m → I), w = List.ofFn i :=
        ⟨w.length, w.get, (List.ofFn_get w).symm⟩
      refine ⟨_, tensorVal_sum_integralWord C i, ?_⟩
      show _ = Δ (γ (integralWord C (List.ofFn i)))
      rw [map_sum, hΔ i]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hΦs, hΦ]) hs hsx hT
  rw [← show Φ (l.map fun p => p.1 ⊗ₜ[laurentSubalgebra ℤ ℚ] p.2).sum = Δ (γ x) from key,
    map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p _ => hΦ p.1 p.2)

end LusztigAlgebraB

end QuantumGroup
