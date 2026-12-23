import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Representation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PartOfWeight
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Weights after an extension of scalars

Let `r` be a square root of `q`. The extension of scalars for representations of the Weil group,
with the Frobenius automorphism multiplied by `r ^ (-m)`, lowers all weights by `m`.

## Main results

* `StatementNotions.WebsterWilliamson.isWeilNumber_zpow_mul`: a Weil number times a power of `r`.
* `StatementNotions.WebsterWilliamson.isWeilNumber_algebraMap_zpow`: the powers of `r`.
* `StatementNotions.WebsterWilliamson.exists_repExtension_equiv`: the extension of scalars in two
  steps.
* `StatementNotions.WebsterWilliamson.nonempty_repExtension_partOfWeight_iso`: the part of weight `v`
  of an extension of scalars is the part of weight `v + m`.
-/

universe v

open CategoryTheory ModuleCat TensorProduct Polynomial WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Weil

variable {K : Type} [Field K] [CharZero K] {q : ℕ} {v : ℤ}

/-- A Weil number has the same absolute value in all embeddings. -/
theorem isWeilNumber_coe_iff {α : algebraicClosure ℚ K} : IsWeilNumber q v (α : K) ↔
    ∀ ψ : algebraicClosure ℚ K →ₐ[ℚ] ℂ, ‖ψ α‖ = (q : ℝ) ^ ((v : ℝ) / 2) := by
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) := algebraicClosure.isAlgebraic ℚ K
  have hα : minpoly ℚ (α : K) = minpoly ℚ α := minpoly.algHom_eq (algebraicClosure ℚ K).val
    (algebraicClosure ℚ K).val.injective α
  have h := this.range_eval_eq_rootSet_minpoly ℂ α
  have h' (β : ℂ) : aeval β (minpoly ℚ α) = 0 ↔ ∃ ψ : algebraicClosure ℚ K →ₐ[ℚ] ℂ, ψ α = β := by
    rw [← Set.mem_range, h, mem_rootSet_of_ne (minpoly.ne_zero (this.isAlgebraic α).isIntegral)]
  rw [IsWeilNumber, and_iff_right (mem_algebraicClosure_iff.1 α.2), hα]
  simp [h']

/-- A number has at most one weight. -/
theorem eq_of_isWeilNumber (hq : 1 < q) {α : K} (h : IsWeilNumber q v α) {v' : ℤ}
    (h' : IsWeilNumber q v' α) : v = v' := by
  lift α to algebraicClosure ℚ K using mem_algebraicClosure_iff.2 h.1
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) := algebraicClosure.isAlgebraic ℚ K
  have h₁ := (isWeilNumber_coe_iff.1 h IsAlgClosed.lift).symm.trans
    (isWeilNumber_coe_iff.1 h' IsAlgClosed.lift)
  rw [Real.rpow_right_inj (by positivity) (by exact_mod_cast hq.ne'),
    div_left_inj' two_ne_zero] at h₁
  exact_mod_cast h₁

variable (hq : 0 < q) {r : K} (hr : r ^ 2 = q)

include hq hr

theorem isWeilNumber_zpow_mul {α : K} (h : IsWeilNumber q v α) (m : ℤ) :
    IsWeilNumber q (v + m) (r ^ m * α) := by
  lift α to algebraicClosure ℚ K using mem_algebraicClosure_iff.2 h.1
  lift r to algebraicClosure ℚ K using
    mem_algebraicClosure_iff.2 (.of_pow two_pos (hr ▸ isAlgebraic_natCast q))
  refine (isWeilNumber_coe_iff (α := r ^ m * α)).2 fun ψ ↦ ?_
  have hψ : ‖ψ r‖ = (q : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, eq_comm, Real.sqrt_eq_iff_eq_sq q.cast_nonneg (norm_nonneg _),
      ← norm_pow, ← map_pow, show r ^ 2 = q from Subtype.ext hr, map_natCast, Complex.norm_natCast]
  rw [map_mul, map_zpow₀, norm_mul, norm_zpow, isWeilNumber_coe_iff.1 h ψ, hψ,
    ← Real.rpow_intCast, ← Real.rpow_mul q.cast_nonneg, ← Real.rpow_add (by exact_mod_cast hq)]
  congr 1
  push_cast
  ring

theorem isWeilNumber_zpow (m : ℤ) : IsWeilNumber q m (r ^ m) := by
  have h : IsWeilNumber q 0 (1 : K) := (isWeilNumber_coe_iff (α := 1)).2 fun ψ ↦ by simp
  simpa using isWeilNumber_zpow_mul hq hr h m

variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R K] [Algebra R' K]
  {V : Rep.{1} R (Multiplicative ℤ)} {V' : Rep.{1} R' (Multiplicative ℤ)}

/-- A map that commutes with the Frobenius automorphisms up to a power of `r` shifts the weights. -/
theorem apply_mem_weightSubspace (m : ℤ) (e : K ⊗[R] V →ₗ[K] K ⊗[R'] V')
    (h : ∀ x, frobeniusEnd K V' (e x) = e (r ^ m • frobeniusEnd K V x)) :
    ∀ x ∈ weightSubspace K q v V, e x ∈ weightSubspace K q (v + m) V' := by
  suffices weightSubspace K q v V ≤ (weightSubspace K q (v + m) V').comap e from this
  refine iSup₂_le fun α hα x hx ↦ Submodule.mem_iSup_of_mem (r ^ m * α)
    (Submodule.mem_iSup_of_mem (isWeilNumber_zpow_mul hq hr hα m) ?_)
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  have h₁ : (frobeniusEnd K V' - (r ^ m * α) • 1) ∘ₗ e =
      e ∘ₗ (r ^ m • (frobeniusEnd K V - α • 1)) :=
    LinearMap.ext fun y ↦ by simp [h, smul_sub, mul_smul]
  have h₂ := Module.End.commute_pow_left_of_commute h₁ n
  rw [smul_pow] at h₂
  exact ⟨n, congr($h₂ x).trans ((congrArg (fun y ↦ e ((r ^ m) ^ n • y)) hn).trans (by simp))⟩

end Weil

section Units

variable (K : Type) [Field K] {O : Type} [CommRing O] [Algebra O K]

theorem algebraMap_units_zpow (r : Oˣ) (m : ℤ) :
    algebraMap O K (r ^ m : Oˣ) = algebraMap O K r ^ m :=
  congr(($(map_zpow (Units.map (algebraMap O K).toMonoidHom) r m)).1).trans
    (Units.val_zpow_eq_zpow_val _ m)

variable [CharZero K] {q : ℕ} {r : Oˣ} (hr : (r : O) ^ 2 = q)

include hr

theorem pos_and_algebraMap_sq_eq : 0 < q ∧ algebraMap O K r ^ 2 = q := by
  have h : algebraMap O K r ^ 2 = q := by rw [← map_pow, hr, map_natCast]
  refine ⟨Nat.pos_of_ne_zero fun h' ↦ (r.isUnit.map (algebraMap O K)).ne_zero ?_, h⟩
  simpa [h'] using h

/-- The powers of a square root of `q` are Weil numbers. -/
theorem isWeilNumber_algebraMap_zpow (m : ℤ) :
    IsWeilNumber q m (algebraMap O K (r ^ m : Oˣ)) := by
  obtain ⟨hq, hr'⟩ := pos_and_algebraMap_sq_eq K hr
  rw [algebraMap_units_zpow]
  exact isWeilNumber_zpow hq hr' m

end Units

section

variable (R K : Type) [CommRing R] [CommRing K]

/-- The tensor product with an algebra, as a functor. -/
def baseChangeFunctor [Algebra R K] : ModuleCat.{v} R ⥤ ModuleCat.{v} K where
  obj M := .of K (K ⊗[R] M)
  map f := ModuleCat.ofHom (LinearMap.baseChange K f.hom)
  map_id _ := ModuleCat.hom_ext LinearMap.baseChange_id
  map_comp f g := ModuleCat.hom_ext (LinearMap.baseChange_comp (f := f.hom) (g := g.hom))

theorem nonempty_baseChangeFunctor_iso [i : Algebra R K] :
    Nonempty (baseChangeFunctor.{v} R K ≅ extendScalars.{0, 0, v} (algebraMap R K)) := by
  obtain ⟨f, rfl⟩ : ∃ f : R →+* K, i = f.toAlgebra :=
    ⟨algebraMap R K, Algebra.algebra_ext _ _ fun _ ↦ rfl⟩
  exact ⟨Iso.refl _⟩

end

variable (A O K : Type) [CommRing A] [CommRing O] [Algebra A O] [Module.Finite A O]
  [Module.Projective A O] [HasFrobeniusForm A O]

/-- The tensor product with the linear maps from a Frobenius algebra to a module. -/
theorem exists_tensor_coextendScalars_equiv [CommRing K] [Algebra A K] [Algebra O K]
    [IsScalarTower A O K] :
    ∃ e : ∀ M : ModuleCat.{v} A,
      K ⊗[O] (coextendScalars.{0, 0, v} (algebraMap A O)).obj M ≃ₗ[K] K ⊗[A] M,
        ∀ {M N : ModuleCat.{v} A} (f : M ⟶ N) (x), e N (LinearMap.baseChange K
          ((coextendScalars.{0, 0, v} (algebraMap A O)).map f).hom x) =
            LinearMap.baseChange K f.hom (e M x) := by
  obtain ⟨e⟩ := nonempty_extendScalars_iso.{v} A O
  obtain ⟨f⟩ := nonempty_baseChangeFunctor_iso.{v} O K
  obtain ⟨g⟩ := nonempty_baseChangeFunctor_iso.{v} A K
  rw [IsScalarTower.algebraMap_eq A O K] at g
  let i : coextendScalars.{0, 0, v} (algebraMap A O) ⋙ baseChangeFunctor O K ≅
      baseChangeFunctor A K :=
    Functor.isoWhiskerRight e.symm _ ≪≫ Functor.isoWhiskerLeft _ f ≪≫
      (extendScalarsComp _ _).symm ≪≫ g.symm
  exact ⟨fun M ↦ (i.app M).toLinearEquiv, fun f x ↦ congr($(i.hom.naturality f) x)⟩

variable {O} [Field K] [Algebra A K] [Algebra O K] [IsScalarTower A O K]

/-- The extension of scalars in two steps, with the Frobenius automorphism multiplied by a unit. -/
theorem exists_repExtension_equiv (u : Oˣ) :
    ∃ e : ∀ V : Rep.{1} A (Multiplicative ℤ), K ⊗[O] (repExtension A u).obj V ≃ₗ[K] K ⊗[A] V,
      (∀ V x, e V (frobeniusEnd K ((repExtension A u).obj V) x) =
        algebraMap O K u • frobeniusEnd K V (e V x)) ∧
      ∀ {V W : Rep.{1} A (Multiplicative ℤ)} (f : V ⟶ W) x,
        e W (LinearMap.baseChange K ((repExtension A u).map f).hom.toLinearMap x) =
          LinearMap.baseChange K f.hom.toLinearMap (e V x) := by
  obtain ⟨e, he⟩ := exists_tensor_coextendScalars_equiv.{1} A O K
  let E (V : Rep.{1} A (Multiplicative ℤ)) :
    K ⊗[O] (repExtension A u).obj V ≃ₗ[K] K ⊗[A] V := e (.of A V)
  refine ⟨E, fun V x ↦ ?_, fun f x ↦ he (ModuleCat.ofHom f.hom.toLinearMap) x⟩
  have h : frobeniusEnd K ((repExtension A u).obj V) x =
      algebraMap O K u • LinearMap.baseChange K ((coextendScalars (algebraMap A O)).map
        (ModuleCat.ofHom (V.ρ (.ofAdd 1)))).hom x := by
    rw [algebraMap_smul]
    exact congr($(LinearMap.baseChange_smul _ _) x).trans (by rw [toAdd_ofAdd, zpow_one]; rfl)
  exact (congrArg (E V) h).trans ((map_smul (E V) _ _).trans (congrArg _ (he _ x)))

variable [CharZero K]

/-- The weights of an extension of scalars, with the Frobenius automorphism multiplied by a power of
a square root of `q`. -/
theorem nonempty_repExtension_partOfWeight_iso {q : ℕ} {r : Oˣ} (hr : (r : O) ^ 2 = q) (m v : ℤ) :
    Nonempty (repExtension A (r ^ (-m)) ⋙ partOfWeight K q v ≅ partOfWeight K q (v + m)) := by
  obtain ⟨E, h, he⟩ := exists_repExtension_equiv A K (r ^ (-m))
  simp_rw [algebraMap_units_zpow] at h
  obtain ⟨hq, hr'⟩ := pos_and_algebraMap_sq_eq K hr
  have hE (V : Rep.{1} A (Multiplicative ℤ)) :
      (weightSubspace K q v ((repExtension A (r ^ (-m))).obj V)).map (E V).toLinearMap =
        weightSubspace K q (v + m) V := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (apply_mem_weightSubspace hq hr' m _
      fun x ↦ ?_)) fun y hy ↦ ⟨(E V).symm y, ?_, (E V).apply_symm_apply y⟩
    · simp [h, smul_inv_smul₀ (zpow_ne_zero m (r.isUnit.map (algebraMap O K)).ne_zero)]
    · rw [← add_neg_cancel_right v m]
      exact apply_mem_weightSubspace hq hr' (-m) (E V).symm.toLinearMap
        (fun y ↦ (E V).injective (by simp [h])) y hy
  refine ⟨NatIso.ofComponents (fun V ↦ ((E V).ofSubmodules _ _ (hE V)).toModuleIso) fun f ↦ ?_⟩
  exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext (he f x.1)

end StatementNotions.WebsterWilliamson
