/-
Extension of scalars for the idempotented quantum group.
-/
import Canon.Lemmas.QuantumGroup.Idempotented
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic

/-!
# Extension of scalars for the idempotented quantum group

The idempotented quantum group over a field `k` at `q` becomes the one over a larger field when its
scalars are extended.

## Main result

* `QuantumGroup.UdotOver.exists_baseChange`.
-/

open TensorProduct

namespace QuantumGroup.UdotOver

open Udot (wtDiv)

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) {k : Type*} (k' : Type*) [Field k] [Field k'] [Algebra k k'] (q : kˣ)

/-- The combinations of words with coefficients in `k` as combinations with coefficients in `k'`. -/
private noncomputable def extend : FreeAlgebra k (ℤˣ × I) →ₐ[k] FreeAlgebra k' (ℤˣ × I) :=
  FreeAlgebra.lift k (FreeAlgebra.ι k')

/-- The image of `q` in the larger field. -/
private abbrev extendUnit : k'ˣ :=
  Units.map (algebraMap k k' : k →* k') q

@[simp]
private theorem extend_ι (s : ℤˣ × I) : extend k' (FreeAlgebra.ι k s) = FreeAlgebra.ι k' s :=
  FreeAlgebra.lift_ι_apply _ _

@[simp]
private theorem extend_word (w : List (ℤˣ × I)) : extend k' (word k w) = word k' w := by
  rw [word, map_list_prod, List.map_map, word]
  congr 1
  exact List.map_congr_left fun s _ => extend_ι k' s

private theorem extend_algebraMap (c : k) : extend k' (algebraMap k (FreeAlgebra k (ℤˣ × I)) c) =
    algebraMap k' (FreeAlgebra k' (ℤˣ × I)) (algebraMap k k' c) := by
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

/-- Quantum Serre elements over `k` are those over `k'`. -/
private theorem extend_qSerre (d n : ℕ) (s t : ℤˣ × I) :
    extend k' (qSerre k (q ^ d) n (FreeAlgebra.ι k s) (FreeAlgebra.ι k t)) =
      qSerre k' ((extendUnit k' q) ^ d) n (FreeAlgebra.ι k' s) (FreeAlgebra.ι k' t) := by
  simp only [qSerre, map_sum, map_smul, map_mul, map_pow, extend_ι]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_pow, ← map_qBinomial, ← algebraMap_smul k' ((-1 : k) ^ l * _), map_mul, map_pow,
    map_neg, map_one]

/-- The relations over `k` hold over `k'`. -/
private theorem extend_mem_relIdeal (lam : X) {a : FreeAlgebra k (ℤˣ × I)}
    (ha : a ∈ relIdeal C α h k q lam) : extend k' a ∈ relIdeal C α h k' (extendUnit k' q) lam := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    refine Submodule.subset_span ?_
    rcases hx with ((⟨i, w, rfl⟩ | ⟨i, j, w, hij, rfl⟩) | ⟨e, i, j, w, hij, rfl⟩) | hx
    · refine Or.inl (Or.inl (Or.inl ⟨i, w, ?_⟩))
      simp only [map_mul, map_sub, extend_ι, extend_word, extend_algebraMap, map_qInt, map_pow]
    · exact Or.inl (Or.inl (Or.inr ⟨i, j, w, hij, by simp⟩))
    · exact Or.inl (Or.inr ⟨e, i, j, w, hij, by rw [map_mul, extend_qSerre, extend_word]⟩)
    · exact Or.inr hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ hx

/-- The words over `k'` act on the space `U̇ 1_lam` over `k` with extended scalars. -/
private noncomputable def rep (lam : X) : FreeAlgebra k' (ℤˣ × I) →ₐ[k']
    Module.End k' (k' ⊗[k] From C α h k q lam) :=
  FreeAlgebra.lift k' fun s => Module.End.baseChangeHom k k' _
    (Algebra.lsmul k k (From C α h k q lam) (FreeAlgebra.ι k s))

private theorem rep_extend (lam : X) (a : FreeAlgebra k (ℤˣ × I)) :
    rep C α h k' q lam (extend k' a) =
      Module.End.baseChangeHom k k' _ (Algebra.lsmul k k (From C α h k q lam) a) := by
  have : ((rep C α h k' q lam).restrictScalars k).comp (extend k') =
      (Module.End.baseChangeHom k k' _).comp (Algebra.lsmul k k (From C α h k q lam)) :=
    FreeAlgebra.hom_ext (funext fun s => by simp [rep])
  exact AlgHom.congr_fun this a

/-- The words over `k` act as on the space over `k`. -/
private theorem rep_apply (lam : X) (a : FreeAlgebra k (ℤˣ × I)) :
    rep C α h k' q lam (extend k' a) (1 ⊗ₜ mkFrom C α h k q lam 1) =
      1 ⊗ₜ mkFrom C α h k q lam a := by
  rw [rep_extend]
  change (1 : k') ⊗ₜ[k] (a • mkFrom C α h k q lam 1) = _
  rw [smul_mkFrom, mul_one]

/-- The relations over `k'` hold in this action. -/
private theorem rep_apply_eq_zero (lam : X) {a : FreeAlgebra k' (ℤˣ × I)}
    (ha : a ∈ relIdeal C α h k' (extendUnit k' q) lam) :
    rep C α h k' q lam a (1 ⊗ₜ mkFrom C α h k q lam 1) = 0 := by
  have key : ∀ b ∈ relIdeal C α h k q lam,
      rep C α h k' q lam (extend k' b) (1 ⊗ₜ mkFrom C α h k q lam 1) = 0 := fun b hb => by
    rw [rep_apply, (mkFrom_eq_zero_iff C α h k q lam b).2 hb, tmul_zero]
  refine apply_eq_zero_of_mem_span _ _ _ ?_ ha
  rintro s (((⟨i, w, rfl⟩ | ⟨i, j, w, hij, rfl⟩) | ⟨e, i, j, w, hij, rfl⟩) | hs)
  · convert key _ (Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨i, w, rfl⟩))))
    simp only [map_mul, map_sub, extend_ι, extend_word, extend_algebraMap, map_qInt, map_pow]
  · convert key _ (Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨i, j, w, hij, rfl⟩))))
    simp
  · convert key _ (Submodule.subset_span (Or.inl (Or.inr ⟨e, i, j, w, hij, rfl⟩)))
    rw [map_mul, extend_qSerre, extend_word]
  · rw [(mkFrom_eq_zero_iff C α h k q lam 1).2 (Submodule.subset_span (Or.inr hs)), tmul_zero,
      map_zero]

section Scalars

variable (r : k'ˣ)

noncomputable local instance (priority := 10) moduleFrom (lam : X) :
    Module k (From C α h k' r lam) :=
  Module.compHom _ (algebraMap k k')

noncomputable local instance (priority := 10) moduleHom (lam mu : X) :
    Module k (Hom C α h k' r lam mu) :=
  Module.compHom _ (algebraMap k k')

local instance (lam : X) : IsScalarTower k k' (From C α h k' r lam) :=
  ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩

local instance (lam mu : X) : IsScalarTower k k' (Hom C α h k' r lam mu) :=
  ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩

/-- Classes of words over `k` as classes of words over `k'`. -/
private noncomputable def fromLarger (lam : X) :
    From C α h k q lam →ₗ[k] From C α h k' (extendUnit k' q) lam :=
  ((relIdeal C α h k q lam).restrictScalars k).liftQ
    { toFun := fun a => mkFrom C α h k' (extendUnit k' q) lam (extend k' a)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by
        rw [map_smul, ← algebraMap_smul k' c (extend k' a), mkFrom_smul]
        rfl }
    fun a ha => (mkFrom_eq_zero_iff C α h k' (extendUnit k' q) lam _).2
      (extend_mem_relIdeal C α h k' q lam ha)

private theorem fromLarger_mkFrom (lam : X) (a : FreeAlgebra k (ℤˣ × I)) :
    fromLarger C α h k' q lam (mkFrom C α h k q lam a) =
      mkFrom C α h k' (extendUnit k' q) lam (extend k' a) :=
  rfl

private theorem fromLarger_mem (lam mu : X) (x : Hom C α h k q lam mu) :
    fromLarger C α h k' q lam x.1 ∈ homSubmodule C α h k' (extendUnit k' q) lam mu := by
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact Submodule.subset_span ⟨v, hv, by rw [fromLarger_mkFrom, extend_word]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ (algebraMap k k' c) ha

/-- Elements over `k` as elements over `k'`. -/
private noncomputable def toLarger (lam mu : X) :
    Hom C α h k q lam mu →ₗ[k] Hom C α h k' (extendUnit k' q) lam mu where
  toFun x := ⟨fromLarger C α h k' q lam x.1, fromLarger_mem C α h k' q lam mu x⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

/-- The elements over `k'` are the combinations of elements over `k` with coefficients in `k'`. -/
private theorem bijective_toLarger (lam mu : X) :
    Function.Bijective ((toLarger C α h k' q lam mu).liftBaseChange k') := by
  constructor
  · -- the action on the space over `k` with extended scalars gives the elements back
    have key : (evalFrom (rep C α h k' q lam) lam _ fun a ha =>
          rep_apply_eq_zero C α h k' q lam ha) ∘ₗ valₗ C α h k' (extendUnit k' q) lam mu ∘ₗ
        (toLarger C α h k' q lam mu).liftBaseChange k' = (valₗ C α h k q lam mu).baseChange k' := by
      refine AlgebraTensorModule.ext fun c x => ?_
      obtain ⟨a, ha⟩ := mkFrom_surjective C α h k q lam x.1
      have hx : (toLarger C α h k' q lam mu x).1 =
          mkFrom C α h k' (extendUnit k' q) lam (extend k' a) := by
        rw [← fromLarger_mkFrom, ha]
        rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, map_smul,
        map_smul, LinearMap.baseChange_tmul]
      change c • evalFrom _ lam _ _ (toLarger C α h k' q lam mu x).1 = c ⊗ₜ x.1
      rw [hx, evalFrom_mkFrom, rep_apply, ha, smul_tmul', smul_eq_mul, mul_one]
    have hinj : Function.Injective ((valₗ C α h k q lam mu).baseChange k') :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (valₗ_injective C α h k q lam mu)
    refine fun z w hzw => hinj ?_
    simp only [← key, LinearMap.comp_apply, hzw]
  · rintro ⟨x, hx⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      let y : Hom C α h k q lam mu :=
        ⟨mkFrom C α h k q lam (word k v), Submodule.subset_span ⟨v, hv, rfl⟩⟩
      refine ⟨1 ⊗ₜ y, ((toLarger C α h k' q lam mu).liftBaseChange_tmul k' 1 y).trans ?_⟩
      rw [one_smul]
      exact Subtype.ext (congrArg (mkFrom C α h k' (extendUnit k' q) lam) (extend_word k' v))
    | zero => exact ⟨0, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha'⟩ := ha
      obtain ⟨b', hb'⟩ := hb
      exact ⟨a' + b', by rw [map_add, ha', hb']; rfl⟩
    | smul c a _ ha =>
      obtain ⟨a', ha'⟩ := ha
      exact ⟨c • a', by rw [map_smul, ha']; rfl⟩

end Scalars

private theorem extend_divWordFree (w : List (ℤˣ × I × ℕ)) :
    extend k' (divWordFree C k q w) = divWordFree C k' (extendUnit k' q) w := by
  rw [divWordFree, map_list_prod, List.map_map, divWordFree]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, dividedPowerB, map_smul, map_pow, extend_ι, Ring.inverse_eq_inv']
  rw [← map_pow, ← map_qFactorial, ← map_inv₀, algebraMap_smul]

/-- **Extension of scalars.**  The idempotented quantum group over a field `k'` at an element `q` of
a smaller field `k` is the one over `k` with its scalars extended to `k'`: the products, the
idempotents and the products of divided powers are the same. -/
theorem exists_baseChange : ∃ e : ∀ lam mu : X, k' ⊗[k] Hom C α h k q lam mu ≃ₗ[k']
      Hom C α h k' (Units.map (algebraMap k k' : k →* k') q) lam mu,
    (∀ lam, e lam lam (1 ⊗ₜ one C α h k q lam) = one C α h k' _ lam) ∧
    (∀ lam mu nu x y, e lam nu (1 ⊗ₜ comp C α h k q lam mu nu x y) =
      comp C α h k' _ lam mu nu (e mu nu (1 ⊗ₜ x)) (e lam mu (1 ⊗ₜ y))) ∧
    ∀ w lam mu hw, e lam mu (1 ⊗ₜ divWord C α h k q w lam mu hw) =
      divWord C α h k' _ w lam mu hw := by
  have h1 : ∀ lam mu (x : Hom C α h k q lam mu), LinearEquiv.ofBijective _
      (bijective_toLarger C α h k' q lam mu) (1 ⊗ₜ x) = toLarger C α h k' q lam mu x :=
    fun lam mu x => by
      rw [LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul, one_smul]
  refine ⟨fun lam mu => LinearEquiv.ofBijective _ (bijective_toLarger C α h k' q lam mu),
    fun lam => ?_, fun lam mu nu x y => ?_, fun w lam mu hw => ?_⟩
  · rw [h1]
    exact Subtype.ext (congrArg (mkFrom C α h k' (extendUnit k' q) lam) (map_one (extend k')))
  · rw [h1, h1, h1]
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain ⟨a, rfl⟩ := mkFrom_surjective C α h k q mu x
    obtain ⟨b, rfl⟩ := mkFrom_surjective C α h k q lam y
    refine Subtype.ext ?_
    change fromLarger C α h k' q lam (a • mkFrom C α h k q lam b) =
      extend k' a • mkFrom C α h k' (extendUnit k' q) lam (extend k' b)
    rw [smul_mkFrom, fromLarger_mkFrom, smul_mkFrom, map_mul]
  · rw [h1]
    exact Subtype.ext (congrArg (mkFrom C α h k' (extendUnit k' q) lam)
      (extend_divWordFree C k' q w))

end QuantumGroup.UdotOver
